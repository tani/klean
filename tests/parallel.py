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
for workers in ("1", "2", "4"):
    parallel = run("klean-parallel", workers, fixture)
    assert (parallel.returncode, parallel.stdout) == (0, serial.stdout), parallel.stderr

records = [json.loads(row) for row in fixture.read_text().splitlines()]
theorem = next(row["thm"] for row in records if "thm" in row)
theorem["value"] = theorem["type"]
with tempfile.TemporaryDirectory() as directory:
    broken = Path(directory) / "invalid proof.ndjson"
    broken.write_text("".join(json.dumps(row) + "\n" for row in records))
    results = [run("klean", "--proof-shard", str(index), "2", broken) for index in range(2)]
    assert sorted(result.returncode for result in results) == [0, 1], results
    assert all(not result.stdout.startswith("checked ") for result in results)
    parallel = run("klean-parallel", "2", broken)
    assert parallel.returncode == 1 and parallel.stdout == "", parallel

assert run("klean-parallel", "0", fixture).returncode == 1
assert run("klean", "--proof-shard", "2", "2", fixture).returncode == 1
