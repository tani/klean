# klean

A Lean 4 kernel checker written in Koka using normalization by evaluation.
It accepts lean4export 3.1.0 NDJSON files and assumes object keys are unique.

Use exports from trusted Lean libraries. Six reserved `Nat` operations use
built-in reduction once their declared types match. Their bodies are assumed
to agree with those reductions.

## Build and run

Requires GNU Make, Koka, and a C compiler.

```sh
make
./build/bin/klean Init.ndjson
./build/bin/klean -J 8 Init.ndjson
```

Pass multiple files to check them in order. `-J N` sets the number of
proof-checking workers and defaults to 1. Workers pull proofs from a shared
queue after the export has been read.

Use `CC`, `CPPFLAGS`, `CFLAGS`, `LDFLAGS`, and `KOKAFLAGS` to configure
the build. Run `make clean` before changing the compiler, flags, or
the `PGO_INPUT` path.

Build with profile-guided optimization using a representative Lean export.
Training uses one worker and defaults to `Init.ndjson`.

```sh
make build/bin/kleanopt CC=gcc PGO_INPUT=Init.ndjson
make build/bin/kleanopt CC=clang PGO_INPUT=Init.ndjson
```

The profile targets are `build/.pgo/gcc/profile.stamp` and
`build/.pgo/clang/default.profdata`. Changes to source files or the
training export trigger a rebuild.

For Clang, put a matching `llvm-profdata` on `PATH` or set `LLVM_PROFDATA`.

## Benchmark

Full Lean 4.36.0 `Init` export (59,979 declarations, including input time).
Single runs on AArch64 Linux (Cortex-X925), built with GCC using
`-O3 -march=native -mtune=native -flto`.

| Workers | Available CPUs | Wall time |
| ---: | ---: | ---: |
| 1 | 1 | 33.60 s |
| 8 | 10 | 10.91 s |
| 16 | 16 | 9.13 s |
| 16 | 20 | 9.94 s |
| 24 | 20 | 9.60 s |

## Install

`make install` installs to `/usr/local/bin` by default. Use `prefix` or
`bindir` to change the destination and `DESTDIR` to stage the install.

## Test

Requires Python 3 and the nano-lean fixtures.

```sh
git submodule update --init reference/nano-lean
make check
```
