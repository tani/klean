# klean

A native Koka checker for Lean 4 declarations in the lean4export 3.1.0 NDJSON
format. It reads one record at a time, checks each declaration against earlier
declarations, and prints the number accepted. Axioms are assumptions. Errors
include the input line and, when available, the declaration name.

```sh
nix run path:. -- Init.ndjson
nix build path:.
python3 tests/check.py ./result/bin/klean
```

To reproduce the integration input, run these commands in the
[lean4export checkout used for the test](https://github.com/leanprover/lean4export/tree/df81913eee5519d5a88ae5b0fd701b5298cc29ab).

```sh
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
lake build lean4export
lake env .lake/build/bin/lean4export Init > Init.ndjson
```

The packaged checker verified all 59,979 declarations in this export,
counting constructors and recursors individually. The run on AArch64 Linux
took 29 min 14 s and peaked at 474 MiB of resident memory. To repeat the
integration test, pass the export as the second argument to `tests/check.py`.

```sh
python3 tests/check.py ./result/bin/klean Init.ndjson
```

The evaluator represents binders as closures and open variables as de Bruijn
levels. Conversion compares semantic values and unfolds definitions on demand.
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
Jansson to decode each JSON record, and OpenSSL supplies SHA-256. The
regression suite reads fixtures from the nano-lean checkout.

Enter the development shell with `nix develop path:.`. Inside it, build with
`(cd src && koka --builddir=../.koka --cclib='jansson;crypto' -o ../klean klean.kk)`.
