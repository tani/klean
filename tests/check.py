"""Exercise the native executable against lean4export files from the reference checkout."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

fixtures = Path(__file__).resolve().parents[1] / "reference/nano-lean/tests/fixtures"
binary = sys.argv[1] if len(sys.argv) > 1 else "klean"


def check(path, accepted, count=None, diagnostic=None):
    result = subprocess.run([binary, str(path)], capture_output=True, text=True)
    if result.returncode != (0 if accepted else 1):
        raise AssertionError(f"{path.name}: exit {result.returncode}\n{result.stderr}")
    if count is not None:
        assert result.stdout.strip() == f"checked {count} declarations", result.stdout
    elif accepted:
        assert result.stdout.startswith("checked ")
    else:
        assert result.stderr.startswith("klean: ")
    if diagnostic:
        assert diagnostic in result.stderr, result.stderr


for name, count in (("foundations", 24), ("nested-minimal", 8), ("primitives", 35), ("smoke", 6)):
    check(fixtures / (name + ".ndjson"), True, count)
for name in ("frame-valid-70", "neutral", "ordinary", "inductive-boundaries",
             "nat-log2-not-native", "valid-deep-sparse-scope", "reduction", "theorem-reduction"):
    check(fixtures / (name + ".ndjson"), True)
for name in ("frame-wrong-value-70", "frame-missing-binder-70", "session-universe-scope",
             "session-universe-subset", "projection-prop", "invalid-unlisted-constructor",
             "invalid-loose-bvar", "nat-log2-not-native-bad", "forged-nat-add"):
    check(fixtures / (name + ".ndjson"), False)

with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp) / "bad.ndjson"
    records = []
    for line in (fixtures / "foundations.ndjson").read_text().splitlines():
        record = json.loads(line)
        records.append(record)
        if "inductive" in record:
            rec = record["inductive"]["recs"][0]
            rec["rules"][0]["rhs"] = rec["type"]
            break
    path.write_text("".join(json.dumps(r) + "\n" for r in records))
    check(path, False)

    # Change the first family's successor from Nat → Nat to (Nat → Nat) → Nat.
    records = []
    for line in (fixtures / "neutral.ndjson").read_text().splitlines():
        record = json.loads(line)
        if "inductive" in record:
            zero, succ = record["inductive"]["ctors"]
            function = succ["type"]
            fresh = max(r["ie"] for r in records if "ie" in r) + 1
            records.append({"ie": fresh, "forallE": {
                "binderInfo": "default", "name": 0, "type": function, "body": zero["type"]}})
            succ["type"] = fresh
            records.append(record)
            break
        records.append(record)
    path.write_text("".join(json.dumps(r) + "\n" for r in records))
    check(path, False, diagnostic="negative inductive occurrence")
    path.write_text('{"meta":')
    check(path, False)
if len(sys.argv) == 3:
    # lean4export 3.1.0, Lean 4.36.0, full Init including constructors and recursors.
    check(Path(sys.argv[2]), True, 59979)
print("kernel regression checks passed")
