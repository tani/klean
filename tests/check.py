"""Exercise the native executable against lean4export files from the reference checkout."""
import json
from collections import Counter
from pathlib import Path
import subprocess
import sys
import tempfile

fixtures = Path(__file__).resolve().parents[1] / "reference/nano-lean/tests/fixtures"
binary = sys.argv[1] if len(sys.argv) > 1 else "klean"


def check(path, accepted, count=None, diagnostic=None, theory=False):
    args = [binary, "--theory", str(path)] if theory else [binary, str(path)]
    result = subprocess.run(args, capture_output=True, text=True, timeout=30 if theory else None)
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


def check_profile(path, *flags):
    plain_args = [flag for flag in flags if flag != "--profile"]
    plain = subprocess.run([binary, *plain_args, str(path)], capture_output=True, text=True, timeout=30)
    traced = subprocess.run([binary, *flags, str(path)], capture_output=True, text=True, timeout=30)
    assert (traced.returncode, traced.stdout) == (plain.returncode, plain.stdout)
    if plain.returncode:
        assert traced.stderr == plain.stderr
        return
    assert plain.stderr == ""
    rows = [line.split("\t") for line in traced.stderr.splitlines()]
    totals = {row[1]: int(row[2]) for row in rows if row[0] == "profile"}
    groups = {row[1]: (int(row[2]), int(row[3])) for row in rows if row[0] == "kind"}
    records = [json.loads(line) for line in path.read_text().splitlines()]
    kinds = Counter(next(iter(row)) for row in records if len(row) == 1 and "meta" not in row)
    assert {k: n for k, (n, _) in groups.items()} == kinds
    assert sum(us for _, us in groups.values()) == totals["declaration_us"]
    assert totals["process_cpu_us"] == totals["other_us"] + totals["declaration_us"]
    phases = {row[1]: (int(row[2]), int(row[3])) for row in rows if row[0] == "comparison"}
    assert set(phases) == {"structural", "definitions", "full-conversion"}
    assert all(n >= 0 and ns >= 0 and (n or ns == 0) for n, ns in phases.values())
    structural, definitions, full = (phases[name][0] for name in ("structural", "definitions", "full-conversion"))
    if not kinds:
        assert not (structural or definitions or full)
    elif "--theory" in flags:
        assert structural == definitions == 0 and full > 0
    else:
        assert structural > 0 and full <= definitions <= structural
    slow = [row for row in rows if row[0] == "slow"]
    assert len(slow) == min(10, sum(kinds.values()))
    times = [int(row[1]) for row in slow]
    assert times == sorted(times, reverse=True)
    assert all(len(row) == 4 and row[2] in kinds and row[3] for row in slow)
    conversions = [row for row in rows if row[0] == "slow-conversion"]
    assert [row[3] for row in conversions] == [row[3] for row in slow]
    costs = [(int(n), int(ns)) for _, n, ns, _ in conversions]
    assert all(n >= 0 and ns >= 0 and (n or ns == 0) for n, ns in costs)
    total_calls, total_ns = phases["full-conversion"]
    sums = sum(n for n, _ in costs), sum(ns for _, ns in costs)
    if len(slow) == sum(kinds.values()):
        assert sums == (total_calls, total_ns)
    else:
        assert sums[0] <= total_calls and sums[1] <= total_ns
    if path.stem == "foundations":
        assert ("inductive", '"Nat"') in {(row[2], row[3]) for row in slow}


check_profile(fixtures / "primitives.ndjson", "--profile")
check_profile(fixtures / "foundations.ndjson", "--profile", "--theory")
check_profile(fixtures / "projection-prop.ndjson", "--theory", "--profile")
for flags in (["--profile"], ["--theory", "--profile"]):
    result = subprocess.run([binary, *flags], capture_output=True, text=True)
    assert result.returncode == 1 and "usage: klean" in result.stderr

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
    # Preserve physical line boundaries and the first failing line.
    meta = b'{"meta":{"format":{"version":"3.1.0"}}}'
    path.write_bytes(meta)
    check_profile(path, "--profile")
    # Resolve a parent after following a symbolic link in the input path.
    root = Path(tmp)
    (root / "exports" / "nested").mkdir(parents=True)
    (root / "link").symlink_to(root / "exports" / "nested")
    (root / "exports" / "input.ndjson").write_bytes(meta)
    check(root / "link" / ".." / "input.ndjson", True, 0)
    for invalid in (b'', b'{', b'{} {}', b'{} trailing', b'{"ie":0,"sort":0,"sort":0}',
                    b'{"unknown":{"k":0,"k":1}}', b'{"bad":"\xff"}',
                    b'{"ie":9223372036854775808,"sort":0}', b'{"ie":1.5,"sort":0}'):
        path.write_bytes(meta + b"\r\n" + invalid + b"\n")
        check(path, False, diagnostic="line 2")
    path.write_bytes(meta + b'\n{"ie":0,\n"sort":0}\n')
    check(path, False, diagnostic="line 2")
    path.write_bytes(meta + b'\n{"ie":0,"sort":999}\n{"bad":"unterminated')
    check(path, False, diagnostic="line 2")
    # A long line can grow the read buffer. The last record has no newline.
    large = json.dumps({"in": 1, "str": {"pre": 0, "str": "x" * 300000}}).encode()
    path.write_bytes(b"  " + meta + b"\r\n" + large + b'\n{"ie":0,"sort":0}')
    check(path, True, 0)

    # The duplicate key is escaped and occurs in a wide, ignored metadata object.
    fields = ",".join(f'"x{i}":0' for i in range(16))
    path.write_text('{"meta":{"format":{"version":"3.1.0"},"extra":{' + fields
                    + r',"\u00780":1}}}' + "\n")
    check(path, False, diagnostic="line 1")

    # Extra metadata still obeys the export's integer range and Unicode grammar.
    def metadata(value):
        return b'{"meta":{"format":{"version":"3.1.0"},"extra":' + value + b'}}'

    for value in (b'-9223372036854775808', b'9223372036854775807', b'-0',
                  br'["\u0000\b\f\n\r\t\/\\\"",null,true,false]',
                  b'[' * 2046 + b'0' + b']' * 2046):
        path.write_bytes(metadata(value))
        for theory in (False, True):
            check(path, True, 0, theory=theory)
    for value in (b'-9223372036854775809', b'9223372036854775808', b'01', b'-01', b'1e0',
                  br'{"\u0000":0}', br'{"\uD83D\uDE00":0,' + '"😀":1}'.encode(),
                  br'"\uD800"', br'"\uDC00"', br'"\uD800\u0041"', br'"\u12xz"', br'"\q"',
                  b'"\xc0\x80"', b'"\xed\xa0\x80"', b'"\xf4\x90\x80\x80"', b'"\xe2\x82"',
                  b'"raw\tcontrol"', b'[true,]', b'{"x":null,}', b'false\x00',
                  b'[' * 2047 + b'0' + b']' * 2047):
        path.write_bytes(metadata(value))
        for theory in (False, True):
            check(path, False, diagnostic="invalid JSON record", theory=theory)

    # Escaped and literal names agree, including supplementary Unicode scalars.
    label = 'α中😀/"\\\U000ed800\U000ee080\U000ee0ff'
    rows = [meta, b'{"ie":0,"sort":0}']
    for i, escaped in ((1, True), (2, False)):
        rows.append(json.dumps({"in": i, "str": {"pre": 0, "str": label}},
                               ensure_ascii=escaped).encode())
    rows.extend([b'{"axiom":{"name":1,"type":0,"levelParams":[],"isUnsafe":false}}',
                 b'{"ie":1,"const":{"name":2,"us":[]}}',
                 b'{"in":3,"str":{"pre":0,"str":"h"}}',
                 b'{"axiom":{"name":3,"type":1,"levelParams":[],"isUnsafe":false}}'])
    path.write_bytes(b"\n".join(rows))
    for theory in (False, True):
        check(path, True, 2, theory=theory)

    # Growing the dense page directory preserves earlier pages and sparse IDs.
    sparse = 2**63 - 1
    rows = [json.loads(meta), *({"ie": i, "sort": 0} for i in [sparse, *range(129)])]
    rows.append({"ie": 129, "app": {"fn": 31, "arg": 128}})
    rows.append({"ie": 130, "app": {"arg": sparse, "fn": 129}})
    rows.append({"ie": 131, "app": {"fn": 130, "arg": 0, "extra": True}})
    for duplicate in (None, 31, sparse):
        extra = [] if duplicate is None else [{"ie": duplicate, "sort": 0}]
        path.write_text("".join(json.dumps(r) + "\n" for r in rows + extra))
        for theory in (False, True):
            check(path, duplicate is None, theory=theory)

    path.write_text("".join(json.dumps(r) + "\n" for r in rows)
                    + r'{"ie":132,"app":{"fn":0,"arg":1,"\u0061rg":2}}' + "\n")
    for theory in (False, True):
        check(path, False, diagnostic="invalid JSON record", theory=theory)

    # These sparse keys share their low bits and differ at the end of a long trie path.
    sparse_ids = [(n << 60) - 1 for n in (1, 2, 3, 8)]
    rows = [json.loads(meta), {"ie": 0, "sort": 0}]
    rows.extend({"ie": key, "sort": 0} for key in sparse_ids)
    rows.extend({"ie": i, "app": {"fn": key, "arg": key}}
                for i, key in enumerate(sparse_ids, 1))
    for extra in ([], [{"ie": sparse_ids[1], "sort": 0}]):
        path.write_text("".join(json.dumps(r) + "\n" for r in rows + extra))
        for theory in (False, True):
            check(path, not extra, diagnostic="duplicate table entry" if extra else None,
                  theory=theory)

    # Distinct 63-bit declaration IDs share their low eight bits.
    prop, proof, witness = sparse - 512, sparse - 256, sparse
    rows = [json.loads(meta), {"ie": 0, "sort": 0}]
    for i, label in ((prop, "P"), (proof, "h"), (witness, "w")):
        rows.append({"in": i, "str": {"pre": 0, "str": label}})
    for expr_id, name in enumerate((prop, proof), 1):
        rows.append({"axiom": {"name": name, "type": expr_id - 1, "levelParams": [], "isUnsafe": False}})
        rows.append({"ie": expr_id, "const": {"name": name, "us": []}})
    for name, value, diagnostic in ((witness, 2, None), (witness, 1, "type mismatch"),
                                    (proof, 2, "duplicate table entry")):
        decl = {"thm": {"name": name, "type": 1, "value": value, "levelParams": []}}
        path.write_text("".join(json.dumps(r) + "\n" for r in [*rows, decl]))
        for theory in (False, True):
            check(path, diagnostic is None, 3 if diagnostic is None else None,
                  diagnostic=diagnostic, theory=theory)

    # Compact and general decoding preserve binder metadata and references.
    for binder in ("lam", "forallE"):
        fields = {"name": 0, "type": 0, "body": 0, "binderInfo": "strictImplicit"}
        for updates, diagnostic in (({}, None),
                                    ({"binderInfo": "unknown"}, "invalid binder information"),
                                    ({"name": 1}, "undefined index")):
            record = {binder: {**fields, **updates}, "ie": 1}
            for row in (json.dumps(record), json.dumps(record, sort_keys=True, separators=(",", ":"))):
                path.write_bytes(meta + b'\n{"ie":0,"sort":0}\n' + row.encode() + b'\n')
                for theory in (False, True):
                    check(path, diagnostic is None, diagnostic=diagnostic, theory=theory)

    application = b'{"app":{"arg":0,"fn":0},"ie":1}'
    for row, accepted in ((application, True), (application + b'trailing', False),
                          (application.replace(b'"arg":0', b'"arg":00'), False),
                          (application.replace(b'"arg":0', b'"arg":9223372036854775808'), False)):
        path.write_bytes(meta + b'\n{"ie":0,"sort":0}\n' + row)
        for theory in (False, True):
            check(path, accepted, 0 if accepted else None,
                  diagnostic=None if accepted else "line 3: invalid JSON record", theory=theory)

    # Use small operands so the actual recursive Nat.add body can finish.
    small = Path(tmp) / "small-primitives.ndjson"
    source = (fixtures / "primitives.ndjson").read_text()
    huge = 2**128 + 1
    small.write_text(source.replace(f'"{huge}"', '"3"').replace(f'"{2*huge}"', '"6"'))
    for theory in (False, True):
        check(small, True, 35, theory=theory)

    # Renaming add exercises the recursor equations without native arithmetic.
    # Both kernels must notice an off-by-one result for that same fold.
    for actual, accepted in ((6, True), (7, False)):
        small.write_text(source.replace('"str":"add"', '"str":"plus"')
                         .replace(f'"{huge}"', '"3"').replace(f'"{2*huge}"', f'"{actual}"'))
        for theory in (False, True):
            check(small, accepted, theory=theory)

    # Compare an open addition with a constructor chain and with another
    # addition of the same offset. Both forms must reject an off-by-one proof.
    base = [json.loads(line) for line in source.replace(f'"{huge}"', '"3"')
            .replace(f'"{2*huge}"', '"6"').splitlines()]
    names = {(r["str"]["pre"], r["str"]["str"]): r["in"] for r in base if "str" in r}
    nat_name, eq_name = names[0, "Nat"], names[0, "Eq"]
    one = next(r["il"] for r in base if r.get("succ") == 0 and "il" in r)
    name = max(r["in"] for r in base if "in" in r) + 1
    first_expr = max(r["ie"] for r in base if "ie" in r) + 1
    for use_addition in (False, True):
        for count in (4, 5):
            rows = [*base, {"in": name, "str": {"pre": 0, "str": "offset_agrees"}}]
            start = len(rows)

            def term(tag, value):
                index = first_expr + len(rows) - start
                rows.append({"ie": index, tag: value})
                return index

            def const(symbol, levels=()):
                return term("const", {"name": symbol, "us": list(levels)})

            def app(fn, arg):
                return term("app", {"fn": fn, "arg": arg})

            nat = const(nat_name)
            add = const(names[nat_name, "add"])
            succ = const(names[nat_name, "succ"])
            x = term("bvar", 0)
            lhs = app(app(add, app(app(add, x), term("natVal", "2"))), term("natVal", "3"))
            rhs = x
            if use_addition:
                rhs = app(app(add, x), term("natVal", str(count)))
            else:
                for _ in range(count):
                    rhs = app(succ, rhs)
            eq = app(app(app(const(eq_name, (one,)), nat), lhs), rhs)
            refl = app(app(const(names[eq_name, "refl"], (one,)), nat), rhs)
            binder = {"name": 0, "binderInfo": "default", "type": nat}
            ty = term("forallE", dict(binder, body=eq))
            value = term("lam", dict(binder, body=refl))
            rows.append({"thm": {"name": name, "levelParams": [], "type": ty, "value": value}})
            path.write_text("".join(json.dumps(r) + "\n" for r in rows))
            for theory in (False, True):
                check(path, count == 5, theory=theory)

    # Reusing checked DAG nodes still requires the original universe binders
    # and a fresh declaration name.
    rows = []
    for line in (fixtures / "foundations.ndjson").read_text().splitlines():
        row = json.loads(line)
        rows.append(row)
        if "thm" in row and row["thm"]["levelParams"]:
            break
    original = rows[-1]["thm"]
    fresh = max(r["in"] for r in rows if "in" in r) + 1
    rows.append({"in": fresh, "str": {"pre": 0, "str": "copyProof"}})
    # Put a different theorem between the original and the copy.
    bound = max(r["ie"] for r in rows if "ie" in r) + 1
    rows.extend([
        {"in": fresh + 1, "str": {"pre": 0, "str": "letProof"}},
        {"ie": bound, "bvar": 0},
        {"ie": bound + 1, "letE": {"name": 0, "type": original["type"],
                                  "value": original["value"], "body": bound, "nondep": False}},
        {"thm": dict(original, name=fresh + 1, all=[fresh + 1], value=bound + 1)},
    ])
    for name, params, accepted in ((fresh, original["levelParams"], True),
                                   (fresh, [], False),
                                   (original["name"], original["levelParams"], False)):
        decl = {"thm": dict(original, name=name, levelParams=params, all=[name])}
        path.write_text("".join(json.dumps(r) + "\n" for r in [*rows, decl]))
        for theory in (False, True):
            check(path, accepted, theory=theory)

    # Neither a matching type nor a matching proof is enough on its own.
    prop = next(r["ie"] for r in rows if r.get("sort") == 0)
    for changes in ({"value": original["type"]}, {"type": prop}):
        bad = {"thm": dict(original, name=fresh, all=[fresh], **changes)}
        path.write_text("".join(json.dumps(r) + "\n" for r in [*rows, bad]))
        for theory in (False, True):
            check(path, False, theory=theory)

    # Converting A600 to P requires more than one 512-step attempt in every
    # unfolding order. Both agreement and disagreement must survive the retry.
    chain = Path(tmp) / "aliases.ndjson"
    records = [{"meta": {"format": {"version": "3.1.0"}}}, {"ie": 0, "sort": 0}]
    def symbol(i, name):
        records.append({"in": i, "str": {"pre": 0, "str": name}})
        records.append({"ie": i, "const": {"name": i, "us": []}})
    symbol(1, "P")
    symbol(2, "proof")
    for i in (1, 2):
        records.append({"axiom": {"name": i, "levelParams": [], "type": i-1, "isUnsafe": False}})
    prev = 1
    for i in range(3, 603):
        symbol(i, f"A{i-2}")
        records.append({"def": {"name": i, "levelParams": [], "type": 0, "value": prev,
                                "safety": "safe", "hints": {"regular": 1}}})
        prev = i
    symbol(603, "witness")
    for value, accepted in ((2, True), (1, False)):
        witness = {"thm": {"name": 603, "levelParams": [], "type": prev, "value": value}}
        chain.write_text("".join(json.dumps(r) + "\n" for r in [*records, witness]))
        for theory in (False, True):
            check(chain, accepted, 603 if accepted else None, theory=theory)

    # Fork from a shared prefix inside the first file, then reuse a fully
    # checked file. The two branches deliberately reuse the same name ID.
    common = meta + b"\n" + b"".join(
        b'{"ie":%d,"sort":0}\n' % i for i in range(65535)
    )
    axiom = b'{"axiom":{"name":1,"type":0,"levelParams":[],"isUnsafe":false}}\n'
    base = Path(tmp) / "base.ndjson"
    sibling = Path(tmp) / "sibling.ndjson"
    base.write_bytes(common + b'{"in":1,"str":{"pre":0,"str":"P"}}\n' + axiom)
    sibling.write_bytes(common + b'{"in":1,"str":{"pre":0,"str":"Q"}}\n' + axiom)
    batch = subprocess.run([binary, "--batch", base, sibling, sibling], capture_output=True, text=True)
    assert batch.returncode == 0, batch.stderr
    assert batch.stdout.splitlines() == [
        "checked 1 declarations (reused 0 records)",
        "checked 1 declarations (reused 65536 records)",
        "checked 1 declarations (reused 65538 records)",
    ]

    # Bytes appended to an unterminated final row belong to that row.
    base.write_bytes(meta + b'\n{"ie":0,"sort":0}')
    sibling.write_bytes(base.read_bytes() + b'trailing\n')
    batch = subprocess.run([binary, "--batch", base, sibling], capture_output=True, text=True)
    assert batch.returncode == 1 and "line 2: invalid JSON record" in batch.stderr, batch.stderr

for name, accepted in (("smoke", True), ("foundations", True), ("nested-minimal", True),
                       ("reduction", True), ("projection-prop", False), ("forged-nat-add", False)):
    check(fixtures / (name + ".ndjson"), accepted, theory=True)
if len(sys.argv) == 3:
    # lean4export 3.1.0, Lean 4.36.0, full Init including constructors and recursors.
    check(Path(sys.argv[2]), True, 59979)
print("kernel regression checks passed")
