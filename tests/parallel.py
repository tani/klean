"""Check that every proof is covered by the worker group."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

bin_dir = Path(sys.argv[1])
fixture = Path(__file__).resolve().parents[1] / "reference/nano-lean/tests/fixtures/theorem-reduction.ndjson"

def run(executable, *args):
    return subprocess.run([bin_dir / executable, *args], capture_output=True, text=True, timeout=30)

serial = run("klean", fixture)
assert serial.returncode == 0, serial.stderr
for workers in ("1", "2", "4", "16"):
    parallel = run("klean", "-J", workers, fixture)
    assert (parallel.returncode, parallel.stdout) == (0, serial.stdout), parallel.stderr

records = [json.loads(row) for row in fixture.read_text().splitlines()]
theorem = next(row["thm"] for row in records if "thm" in row and not row["thm"]["levelParams"])
theorem["value"] = theorem["type"]
with tempfile.TemporaryDirectory() as directory:
    broken = Path(directory) / "invalid proof.ndjson"
    broken.write_text("".join(json.dumps(row) + "\n" for row in records))
    for workers in ("1", "2", "4", "16"):
        parallel = run("klean", "-J", workers, broken)
        assert parallel.returncode == 1 and parallel.stdout == "", parallel

assert run("klean", "--proof-shard", "0", "2", fixture).returncode == 1

with tempfile.TemporaryDirectory() as directory:
    copy = Path(directory) / "proof's $copy.ndjson"
    copy.write_bytes(fixture.read_bytes())
    for flags in ((), ("-J", "2")):
        result = run("klean", *flags, fixture, copy)
        assert (result.returncode, result.stdout) == (0, serial.stdout * 2), result
        missing = run("klean", *flags, copy, copy.with_suffix(".missing"), fixture)
        assert (missing.returncode, missing.stdout) == (1, serial.stdout), missing

for flags in (("-J",), ("-J", "2"), ("-J", "0", fixture), ("-J", "bad", fixture)):
    assert run("klean", *flags).returncode == 1

# The proof sees the environment before its own declaration is registered.
records = [json.loads(row) for row in fixture.read_text().splitlines()]
position = max(i for i, row in enumerate(records) if "thm" in row and not row["thm"]["levelParams"])
theorem = records[position]["thm"]
fresh = max(row.get("ie", 0) for row in records) + 1
records.insert(position, {"ie": fresh, "const": {"name": theorem["name"], "us": []}})
theorem["value"] = fresh
with tempfile.TemporaryDirectory() as directory:
    circular = Path(directory) / "circular-proof.ndjson"
    circular.write_text("".join(json.dumps(row) + "\n" for row in records))
    for workers in ("1", "2", "4", "16"):
        parallel = run("klean", "-J", workers, circular)
        assert parallel.returncode == 1 and parallel.stdout == "", parallel
