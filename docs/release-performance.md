# Release performance audit

The baseline is `5394019`. Its source matches `943b3db`, the yyjson
reader revision before the theorem dictionary and batch CLI. The two
explicit reverts are `4cd34ec` and `5394019`.

The benchmark uses the complete Lean 4.36.0 `Init` export described in the
README. It contains 347,772,063 bytes and the checker reports 59,979 checked
declarations. The file's SHA-256 is
`93b61a432ed4241b1d2184de65354e0b98333bf4403a8d63922da18e10b430ba`.

Each comparison uses the same input with a warm filesystem cache on one
AArch64 Linux performance core. Each command starts a new process.
Record wall time and process CPU time as `user + system`.

```sh
taskset -c 19 /usr/bin/time -f '%e %U %S %M' ./result/bin/klean Init.ndjson
```

The timing columns show the median with the optimization present and with
it removed. A positive delta indicates extra process CPU time when the
optimization is removed. The improvement rate divides that delta by the
time with the optimization removed. The cutoff for individual reverts is
1.00 s of median CPU time. Comparisons switch the execution order between
rounds. Use the complete release build, with the same fixture
training and link options on both sides unless those are under test.

## Removed features and superseded changes

The repository contained 83 commits through the two explicit reverts.
The review covered the source changes in 58 performance revisions, 10
documentation, reference and test revisions, nine feature and architectural
revisions, and six reader or dictionary revisions already resolved by the
current source. A historical change is measured against the current
implementation where it still has a corresponding execution path.
Some changes share a path and have one combined ablation. The combined
release comparison includes every accepted revert.

The reader switch to synchronous Koka in `a002cf5` was superseded by
`943b3db`. The original yyjson reader in `8997200` is represented by
the current yyjson path. The diagnostic change in `e5c7201` is now part
of the variable lookup in `6f0dfb7`. The cached-value removal in
`3b8a799` eliminated a field from the cache added in `03b3d8e`.
The open and closed application cache variants test today's cache.

The regression suite exercises the guided and theory entry points,
rejection of invalid declarations, profiling, and SHA-256.

## Release result

The final source at `d86874e` includes the reverts to page ordering,
unfolding search, the sparse table, constructor comparison, projected beta
reduction, the previous theorem cache, and import handler placement.
Three alternating pairs on performance core 19 gave these medians.

| Build | Wall time | CPU time |
| --- | ---: | ---: |
| After the dictionary and batch CLI reverts | 23.69 s | 23.67 s |
| After release cleanup | 25.72 s | 25.69 s |
| Change | +2.02 s | +2.02 s |

The combined CPU time changed by +8.53%. The
cleanup removes 110 net lines across the source and regression test changes
after the two initial reverts. All runs checked 59,979 declarations and
`nix flake check path:.` passed on AArch64 Linux.

## Comparisons

Most pairs use `5394019` on the same core as the variant. The combined
variants described as cleaned source use the corresponding revision
before that change. The GCC test compares with Clang using the same
non-PGO, non-LTO build options. Initial screening ran alongside other
builds. The recorded CPU times vary with processor load, so close
screening results were rechecked where they affected a revert decision.
The group comparisons help account for interactions between shortcuts.

| Disabled optimization | Pairs | Baseline CPU | Without CPU | Delta | Improvement |
| --- | ---: | ---: | ---: | ---: | ---: |
| `13fb430` | 1 | 24.47 s | 30.71 s | +6.24 s | +20.32% |
| `146aad8` | 1 | 32.11 s | 33.64 s | +1.53 s | +4.55% |
| `17952fb` | 3 | 32.43 s | 31.33 s | -1.10 s | -3.51% |
| `1ac4342` | 2 | 28.11 s | 29.38 s | +1.28 s | +4.36% |
| `1e2887e` | 2 | 32.65 s | 31.63 s | -1.02 s | -3.22% |
| `2f57b03` | 1 | 27.81 s | 29.65 s | +1.84 s | +6.21% |
| `31c6c62` | 2 | 30.41 s | 32.42 s | +2.01 s | +6.20% |
| `31e4248` | 2 | 29.48 s | 36.16 s | +6.67 s | +18.46% |
| `3aa21e6` | 2 | 28.28 s | 28.03 s | -0.25 s | -0.91% |
| `3bd6bfa` | 2 | 30.21 s | 28.43 s | -1.79 s | -6.28% |
| `3c5e093` | 2 | 29.13 s | 29.34 s | +0.21 s | +0.70% |
| `483ee21` | 2 | 30.53 s | 32.46 s | +1.93 s | +5.95% |
| `56ab717` | 2 | 35.94 s | 38.08 s | +2.14 s | +5.61% |
| `5c3cfae` | 2 | 26.77 s | 26.95 s | +0.18 s | +0.69% |
| `66486d6` | 2 | 29.72 s | 32.51 s | +2.79 s | +8.58% |
| `69823d5` | 2 | 29.04 s | 28.95 s | -0.09 s | -0.31% |
| `7487590` | 1 | 27.48 s | 28.08 s | +0.60 s | +2.14% |
| `76d5c84` | 2 | 28.31 s | 31.07 s | +2.76 s | +8.88% |
| `826b896` | 2 | 27.06 s | 28.70 s | +1.63 s | +5.68% |
| `85d9db3` | 2 | 29.65 s | 31.67 s | +2.02 s | +6.38% |
| `8997200` | 1 | 29.59 s | 38.12 s | +8.53 s | +22.38% |
| `8a6c8c2` | 1 | 29.68 s | 34.76 s | +5.08 s | +14.61% |
| `8f4f561` | 2 | 27.09 s | 29.63 s | +2.54 s | +8.56% |
| `92e308a` | 2 | 28.98 s | 28.20 s | -0.78 s | -2.77% |
| `98a1b8d` | 3 | 29.91 s | 28.23 s | -1.68 s | -5.95% |
| `9952ec7` | 1 | 27.33 s | 28.10 s | +0.77 s | +2.74% |
| `997c774` | 2 | 29.20 s | 28.69 s | -0.51 s | -1.76% |
| `af2c272` | 1 | 47.72 s | 47.84 s | +0.12 s | +0.25% |
| Application-spine inference | 1 | 27.72 s | 31.10 s | +3.38 s | +10.87% |
| `b3a4082` | 3 | 29.87 s | 28.37 s | -1.50 s | -5.29% |
| `c0af8be` | 2 | 30.31 s | 32.70 s | +2.39 s | +7.29% |
| `c4211f8` | 1 | 29.43 s | 32.49 s | +3.06 s | +9.42% |
| `c9b90a9` | 2 | 29.54 s | 56.54 s | +27.00 s | +47.75% |
| `cd99a0d` | 1 | 29.91 s | 33.36 s | +3.45 s | +10.34% |
| Six Option, List and Omega shortcuts, with tidy? enabled | 2 | 30.41 s | 36.79 s | +6.38 s | +17.33% |
| All seven Option, List and Omega shortcuts | 3 | 29.58 s | 40.93 s | +11.35 s | +27.73% |
| Clang build with LTO and PGO disabled | 2 | 29.10 s | 34.38 s | +5.28 s | +15.37% |
| Definition meeting, shared spines, argument proofs and iteration | 1 | 33.52 s | 31.42 s | -2.10 s | -6.68% |
| Binary table on the cleaned source | 2 | 26.11 s | 27.07 s | +0.95 s | +3.51% |
| `d077282` | 3 | 36.76 s | 36.31 s | -0.45 s | -1.24% |
| `d334449` | 1 | 30.71 s | 31.94 s | +1.23 s | +3.85% |
| `da363df` | 2 | 29.09 s | 28.68 s | -0.40 s | -1.39% |
| `e33f0e9` | 2 | 30.69 s | 28.53 s | -2.16 s | -7.57% |
| `eb382b7` | 1 | 24.81 s | 24.83 s | +0.02 s | +0.08% |
| `eb9a415` | 3 | 28.84 s | 27.24 s | -1.60 s | -5.87% |
| Ready suspensions, binder domains and environment lookup | 1 | 30.31 s | 36.60 s | +6.29 s | +17.19% |
| `f3ef01f` | 2 | 28.07 s | 32.64 s | +4.57 s | +13.99% |
| `f538009` | 2 | 26.96 s | 27.22 s | +0.25 s | +0.94% |
| Typing caches, projection types, proposition detection and WHNF | 1 | 29.82 s | 132.84 s | +103.02 s | +77.55% |
| Open application cache, cached binders and repeated lambda checks | 1 | 27.47 s | 30.67 s | +3.20 s | +10.43% |
| Previous theorem lookup alone | 2 | 26.85 s | 29.25 s | +2.40 s | +8.21% |
| Stuck operands and the successor comparison shortcut | 1 | 28.50 s | 28.97 s | +0.47 s | +1.62% |
| Omega constraint combination on the cleaned source | 3 | 28.22 s | 31.37 s | +3.15 s | +10.04% |
| Constructor comparison and projected beta (`3bd6bfa`, `e33f0e9`) | 2 | 30.33 s | 28.88 s | -1.45 s | -5.00% |
| Compressed leaves in the binary sparse table on the cleaned source | 2 | 24.94 s | 25.41 s | +0.48 s | +1.87% |
| List.map, List.foldr and zipWithAll on the cleaned source | 2 | 28.74 s | 30.76 s | +2.02 s | +6.55% |
| Closed-type cache, saturated projection comparison and omit-frame-pointer flag | 3 | 26.92 s | 28.45 s | +1.53 s | +5.38% |
| Option.getD and integer list queries on the cleaned source | 3 | 28.25 s | 31.14 s | +2.89 s | +9.28% |
| Dense expression and name pools on the cleaned source | 2 | 24.93 s | 26.80 s | +1.87 s | +6.98% |
| Previous theorem cache on the cleaned source | 3 | 25.13 s | 25.13 s | +0.00 s | +0.00% |
| Handler scoped to general export rows on the cleaned source | 3 | 25.49 s | 25.55 s | +0.06 s | +0.23% |
| Typed closure comparison and source IDs on the cleaned source | 3 | 29.63 s | 31.13 s | +1.50 s | +4.82% |
| Page order, retry rotation and unfolding scores (`d077282`, `5c3cfae`, `eb9a415`) | 3 | 26.48 s | 27.40 s | +0.92 s | +3.36% |
| Compressed sparse trie leaves | 1 | 31.64 s | 27.72 s | -3.92 s | -14.14% |
| Application prefixes, lambda opening, structural budget and borrowing | 1 | 33.62 s | 35.53 s | +1.91 s | +5.38% |

The grouped alternative without certified natural arithmetic, literal folds,
forwarding, previous-theorem reuse and direct ready-argument comparison
failed during training on `primitives.ndjson`. It has no timing.

## Historical coverage

The earliest guided revisions span several current rules. The probes for
`9f42c9d` cover structural equality, proposition and projection shortcuts,
the alternative application inference, argument comparisons and iteration,
and the certified reductions. The probes for `03b3d8e` cover definition
meeting, the typing cache family, and shared binder comparison. Later
changes define the current implementations of those paths.

- Term comparison combines `28cf306`, `712fbe5`, `221bc47`, and
  `a0b5e1f`. The application-suspension representation in `1e2887e`
  is measured using the current closure shape.
- Environment representation combines `3246dcc`, `b8aede1`, and
  `6f0dfb7`. The shared lexical environment in `2f57b03` has a
  separate comparison.
- Priority state covers `c2b52b7` and the matching-stage successor
  cancellation from `7a38ae7`.
- The cache group combines `f48b098`, `adcb420`, and `c0af8be`.
  The closed-cache path from `17952fb` and the closure comparison from
  `3aa21e6` also have separate comparisons.
- The table layout comparison with compressed leaves disabled covers
  `a22819d`. The cleaned-source binary table comparison covers `14b569d`.
- The definition-meeting and proof groups cover the current paths of the
  original guided revisions. The saturated projection comparison and direct
  projection reduction have distinct comparisons because they share the same selector metadata.

Each full Init comparison checks the declaration count on every invocation.
