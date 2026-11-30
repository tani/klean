# klean

A native Koka checker for Lean 4 declarations in the lean4export 3.1.0 NDJSON
format. It reads one record at a time, checks each declaration against earlier
declarations, and prints the number accepted. Axioms are assumptions. Errors
during import include the input line. Proof errors identify the theorem.

```sh
git submodule update --init reference/nano-lean
make
./build/bin/klean Init.ndjson
make check
```

## Parallel verification

Run `klean [-J N] [--] FILE.ndjson...` to check files in argument order.
The default is one worker (`-J 1`).
The parent reads the export once and checks declaration signatures and
non-theorem declarations in order. It records each theorem proof with the
environment preceding that theorem. After closing the input, it distributes
the proofs round-robin. With one worker, the parent checks the proofs itself.
With multiple workers, each forked process uses the inherited heap. The parent
reports success after all proofs pass.

Linux initially shares inherited memory through copy-on-write. The reader
and the forking parent run on one thread. Each worker maintains its own
evaluation state.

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
python3 tests/check.py ./build/bin/klean Init.ndjson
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

The strategy tests exercise the direct rules on terminating inputs.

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
./build/bin/klean /tmp/klean-church.ndjson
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

Build with GNU Make, Koka, and a C compiler. Koka builds the bundled
yyjson 0.13.0 source through the NDJSON reader's C integration. [Upstream release](https://github.com/ibireme/yyjson/tree/0.13.0)
The regression suite also requires Python 3.

Set `CC`, `CPPFLAGS`, `CFLAGS`, and `LDFLAGS` to customize the C build.
Use `KOKAFLAGS` for additional Koka options.
For example, enable GCC's native tuning and link-time optimization with

```sh
CC=gcc CFLAGS='-O3 -march=native -mtune=native -flto' LDFLAGS='-flto' make
```

Use `make clean` before changing build flags. Run `make install` to install
into `/usr/local/bin`. Set `prefix` or `bindir` to choose the destination and
`DESTDIR` to stage an installation.
