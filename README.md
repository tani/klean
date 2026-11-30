# klean

A native Koka checker for Lean 4 declarations in the lean4export 3.1.0 NDJSON
format. It reads one record at a time, checks each declaration against earlier
declarations, and prints the number accepted. Axioms are assumptions. Errors
include the input line and, when available, the declaration name.

```sh
git submodule update --init reference/nano-lean
nix run path:. -- Init.ndjson
nix build path:.
python3 tests/check.py ./result/bin/klean
```

## Parallel verification

Build with `nix build path:.` and run `./result/bin/klean-parallel 8 Init.ndjson`.
The launcher copies the export to a private snapshot and starts the requested
number of processes. Every process checks the declaration signatures and
the non-theorem declarations. A theorem proof is checked by the process
selected by its declaration ordinal modulo the number of processes. The
launcher reports success after all processes accept the snapshot.

Each proof is checked against the same prefix of declarations as in the
serial checker. A worker can register a theorem with a checked signature
before its proof has passed on another worker. A declaration never sees
itself or a later declaration in its environment. Since the launcher
requires every proof to pass, acceptance establishes validity in declaration
order. The worker command reports how many declarations it scanned.

The process implementation repeats decoding and environment construction
in each worker. To scale to more cores, use a single ordered reader and
pass batches of proof obligations with their persistent environment
prefixes to a bounded thread pool. Per-thread reduction state stays local.
On systems with multiple NUMA nodes, processes can own local environment
copies and divide proof work among their thread pools. The batch and pool
sizes can then follow the machine's topology and the export's workload.

To reproduce the integration input, run these commands in the
[lean4export checkout used for the test](https://github.com/leanprover/lean4export/tree/df81913eee5519d5a88ae5b0fd701b5298cc29ab).

```sh
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
lake build lean4export
lake env .lake/build/bin/lean4export Init > Init.ndjson
```

The packaged checker verified all 59,979 declarations in this 347,772,063-byte
export, counting constructors and recursors individually. To repeat the
integration test, pass the export as the second argument to `tests/check.py`.

```sh
python3 tests/check.py ./result/bin/klean Init.ndjson
```

On AArch64 Linux, three runs pinned to the same performance core with a warm
file cache gave the following median wall times. Each run started a fresh
process and included both reading and checking the complete export.

| Checker | Median |
| --- | ---: |
| klean at `8fd0a6b` | 23.69 s |
| klean at `193679b` | 26.57 s |
| Lean 4.36.0 `leanchecker --from-export` | 34.47 s |
| nano-lean at `a9f57bb`, `nl-fast -j 1 --import-threads 1 --no-cache --no-reorder` | 3.90 s |
| sokonanoda at `15f5eaa`, `-j 1 --nat-extension --string-extension` | 3.44 s |

All five runs in each round used the same file and CPU affinity. Nano-lean
reported zero fallbacks. Sokonanoda accepted all 59,979 declarations and
reported its default axiom-policy warning for `sorryAx`.

Three single-core experiments on the same export compared each candidate
with `8fd0a6b` on the same pinned core. Each cell is the median wall time
of three fresh processes. All runs checked 59,979 declarations.

| Experiment | Core | Baseline | With change |
| --- | ---: | ---: | ---: |
| Index declarations by their low eight ID bits before the sparse lookup | 19 | 23.95 s | 24.29 s |
| Refresh a dense declaration index after every 512 registrations | 19 | 24.04 s | 24.29 s |
| Reuse proven conversions after comparing both operands and their typed captures | 7 | 24.59 s | 24.65 s |

The conversion cache reduced full conversions from 602,175 to 578,788
while median wall time increased by 0.06 s. The release keeps the sparse
declaration table and the existing conversion strategy.

The [release performance audit](docs/release-performance.md) records the
Init comparisons used to simplify the checker.

To profile a successful check, run:

```sh
./result/bin/klean --profile Init.ndjson 2> init-profile.tsv
```

The report on stderr uses process CPU microseconds from opening the export
through EOF. `declaration_us` measures validation and registration of
declaration records. `other_us` includes reading, decoding, building the
expression tables, and profiler bookkeeping. Each `kind` row gives a tag,
record count and CPU time. An inductive block counts as one record here.
The ten `slow` rows with the highest CPU times give the time, tag and quoted
declaration name. Each is followed by a `slow-conversion` row with the
number of full conversions, their total elapsed nanoseconds, and the same
name. These rows distinguish many short conversions from a few expensive
ones within a declaration. Small exports can have fewer rows. Combine `--profile`
with `--theory` to measure the direct rules on a terminating input.

Each `comparison` row gives the phase, call count and elapsed nanoseconds
from a monotonic clock. The phases cover the outermost definitional equality
judgment. Guided checking tries structural equality, then a common reduct of
transparent definitions, then full conversion. Subtract successive counts to
find how often each shortcut settled the judgment. Full conversion includes
recursive comparisons and retries. In theory mode only full conversion runs.
Use the ordinary invocation to benchmark verification speed.

At `8fd0a6b`, the full `Init` run reached structural comparison 16,182,110
times and full conversion 602,175 times. Full conversion took 11.99 s of
elapsed time. The surrogate UTF-8 proof
`String.fromUTF8Lossy_surrogate_append._proof_1_10` spent 0.86 s in four
full conversions. `WellFounded.partialExtrinsicFix₃_eq_partialExtrinsicFix`
spent 0.70 s in 14,913. The two declarations exercise different costs
despite their similar total conversion time.

At `3baa823`, three profiled runs of the complete `Init` export had a
median of 27.01 CPU seconds. The 42,451 theorem records accounted for
24.02 seconds (89%). Reading, building tables and other work outside
declaration records accounted for 1.97 seconds. On the same core the
median wall time was 26.84 seconds normally and 27.19 seconds with profiling.

At `2f57b03`, the phase profiler measured the following medians over three
checks of the same `Init` export on one core. Each run checked all 59,979
declarations. Counts agreed across runs.

| Comparison phase | Calls | Elapsed time |
| --- | ---: | ---: |
| Structural equality | 22,924,753 | 3.62 s |
| Common reduct of transparent definitions | 1,638,935 | 0.38 s |
| Full conversion | 745,459 | 14.02 s |

Structural equality settled 92.85% of the judgments. Full conversion took
most of the measured comparison time despite running on just 3.25% of them.
Declaration checking took 27.01 CPU seconds, including 25.83 seconds for
theorems. The alternating runs took 27.07 seconds normally and 29.14 seconds
with profiling (median wall time).

In a separate single-core comparison, klean took 26.89 seconds, the official
Lean 4.36 checker took 35.12 seconds, and nano-lean took 4.22 seconds with
the options above. Sharing one lexical environment for typing and evaluation
reduced klean's median from 27.47 seconds at `4fdb186`. Before phase
instrumentation, the same comparison measured 26.82 seconds at `e738e99`.

The two pinned reference checkers can be fetched together with
`git submodule update --init`. Nano-lean checks whether two contexts agree
on the variables read by an expression. Sokonanoda uses those variables
to prune the environment in its type cache and also compares closures
before opening their bodies. These mechanisms inform klean's guided
comparison of typed captures.
[nano-lean inference](reference/nano-lean/src/value_checker/infer.rs) ·
[sokonanoda inference](reference/sokonanoda/src/checker/infer.rs) ·
[sokonanoda conversion](reference/sokonanoda/src/checker/conv.rs)

The evaluator represents binders as closures and open variables as de Bruijn
levels. A binder captures one lexical environment for its annotation and body.
Reading the domain evaluates the annotation in that environment. Applying the
binder extends the environment with its argument. Conversion compares semantic
values and unfolds definitions on demand.
Both execution modes use the same typing and conversion rules, including
proof irrelevance, function and structure eta, and recursor reduction.

The NbE values and evaluator live in `src/nbe.kk`, the typing and conversion
rules in `src/kernel.kk`, and their optional algorithms in `src/shortcuts.kk`.
For example, the application rule reads:

```koka
App(f,x,id,slots) ->
  with shared-type(id,slots==0.int64)
  with shared-open-type(id,slots,env,depth)
  with implementation { infer-application(premises(),g,e,env,depth,s,local-infer,fn(t,a){check-here(g,t,a,env,depth,s)}) }
  val (dom,cod) = product-of(g,local-infer(f),depth)
  check-here(g,x,dom,env,depth,s)
  open-body(cod,suspend(x,env,s))
```

Koka's `with` passes the rest of the block as a delayed final argument. The
`search` handler in `src/strategy.kk` selects the execution plan.
`implementation` offers a complete alternative. `known` offers an answer
when it returns `Just`, including `Just(False)`. `proven` offers a sufficient
proof, and `first-step` offers an optional reduction. A miss resumes the rule
below the annotation. The direct plan skips every candidate.
`checkpoint()` marks a conversion or unfolding step.

* `klean FILE.ndjson` uses shallow comparison, certified arithmetic and
  demand-driven universe splitting. Conversion tries height-ordered unfolding
  with 4,096 checkpoints. At a budget boundary it suspends that computation
  while trying three other unfolding orders. Their budgets start at 512
  checkpoints each and double on each round. If every alternative exhausts
  its budget, the height-ordered computation resumes with a larger budget.
  A completed judgment, including inequality, ends the search.
* `klean --theory FILE.ndjson` uses unbounded, left-first conversion.
  It skips optional shortcuts, unfolds arithmetic definitions and considers
  the zero and positive cases of each universe parameter. This mode can
  diverge or exhaust resources on large inputs. It is useful for examining
  the rules on small examples.

During guided checking, repeated references to an exported application can
share its inferred type and delayed NbE value. Within a declaration, a
bounded probe can reuse an inferred type at the same binder depth when the
two contexts agree on every free variable read by the application. It checks
the types of captured locals recursively. For exported closures it compares
the source ID, universe substitution and variables read by the domain and
body. Generated binders have no source ID. Conversion can also compare
transparent definitions by unfolding the higher-ranked head, or both heads
at equal rank. A common
reduct proves equality. If the bounded comparison misses, the ordinary
conversion rule continues.

When both values are lambdas, conversion opens their bodies with the same
fresh variable once. When both are products, it also compares their domains.
Either judgment can decide inequality. A lambda paired with a neutral
function still uses function eta.

The guided handler compares arguments along a dependent telescope in one
pass. Its bounded `probe` can establish higher-order equality by composing
counts of repeated function applications, or recognize a record rebuilt from
its own projections. An unsuccessful probe resumes ordinary conversion.
Natural-number folds with a successor step use the checked constructor
identities. Forwarding definitions retain their original bodies and gain a
direct target when applied to an argument.

To compare the two release checkers on the same microbenchmark input, export
the case once. Both commands include reading and checking the NDJSON.

```sh
nl-ref --emit reference/nano-lean/benches/micro/church.ltc > /tmp/klean-church.ndjson
./result/bin/klean /tmp/klean-church.ndjson
nl-fast -j 1 --import-threads 1 --no-cache --no-reorder -q /tmp/klean-church.ndjson
```

The inductive checker derives recursor types and computation rules from the
constructors. It supports indexed families and closed, unindexed nested
families such as `Lean.Syntax`. It reports an error for mutual inductives
and for nested families with parameters or indices.

Natural-number arithmetic uses Koka integers for operations whose defining
equations the checker can establish. Division, modulo, GCD, and bitwise
operations use a fast path when the SHA-256 fingerprint of the reachable
declaration graph matches its Lean 4.36.0 implementation. Other definitions
reduce through their checked bodies.

The kernel and universe rules are functional Koka. The file reader uses
yyjson to decode one physical line at a time in a reusable buffer. Both modes
reject duplicate keys, invalid UTF-8 and malformed trailing data. The final
record may end at EOF. A producer using yyjson can append the NDJSON line
separator with `YYJSON_WRITE_NEWLINE_AT_END`. Koka computes SHA-256 over
the UTF-8 bytes of the canonical declaration encoding. Three alternating
single-core runs of the complete export had a median of 23.65 s with
OpenSSL at `3aa21e6` and 24.32 s with Koka SHA-256 at `39ddfef`.
The regression suite reads fixtures from the nano-lean checkout.

Enter the development shell with `nix develop path:.`. Inside it, build with
`(cd src && koka --builddir=../.koka --cclib=yyjson -o ../klean klean.kk)`.

On Linux, `nix build path:.` trains Clang's profile-guided optimizer on the
reference checkout's small NDJSON fixtures and uses the profile for the
release executable. This adds a compiler pass to a clean build. Without
the reference checkout the Linux package uses ThinLTO alone.
