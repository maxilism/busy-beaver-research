# maxilism | CC BY 4.0
"""Check the named LCB axiom, worker, canonical reader, observer and physical table."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import sys
from types import FunctionType

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from axiom import PARSED, compile_formula

TABLE_SHA = "329af94555b38cf90012481f973b316e3ca49dadc25f000f3aafa1ffb1e403e1"
FORMULA_SHA = "6d5d827ac8242c8f8fcff981aae4428bbddfb1c792549d30f20e5568c5e427c4"
BASE_FILES = {
    "zfc-diagonal/worker.lam": "0ca62e04081caf31a1b1502b3e3a07197121f464d8096a1ef296dfb0b7a3e466",
    "zfc-diagonal/verify.py": "4c34de2138815f4cfbbfe002ab6463336216a74caa3a73e8882e8e764a13c1e5",
    "zfc-diagonal/reader.py": "905a2663303c5275289ef92f68460d73470cd1543e6077686224bd2e96278f86",
    "zfc-diagonal/receiver.json": "767c01f189cd6449c0edf10e3c5ce460da9b451dd0256536030e0a80cc8eaee8",
    "zfc-diagonal/observer.py": "d75adbbfa1b59487252b82bfb03bdbdcbb862913144db83e718cef706d5fa1b5",
    "zfc-diagonal/conversion.py": "4c56292c427bad1b1abca64fe21ad39d7e7bffb6cc783a435a89c6df915e48e2",
    "diagonal/machine.py": "79d21f29557b3cccef95b5532b3484d347ed0578c8f63fcd3021002aeb6a0e4b",
}


def module_at(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def app(f, *args):
    for a in args:
        f = ("a", f, a)
    return f


def formula_term(code):
    pos = 0

    def numeral(n):
        value = ("l", "s", ("l", "z", "z"))
        for _ in range(n):
            value = ("l", "s", ("l", "z", app("s", value)))
        return value

    def consume():
        nonlocal pos
        tag = code[pos]
        pos += 1
        if tag == "b":
            return "Bt"
        if tag == "a":
            return app("Al", consume())
        if tag == "i":
            return app("Im", consume(), consume())
        assert tag == "m"
        end = code.index(";", pos)
        coords = [numeral(int(x)) for x in code[pos:end].split(",")]
        assert len(coords) == 2
        pos = end + 1
        return app("In", *coords)

    result = consume()
    assert pos == len(code)
    return result


def extend(worker, formula):
    insertions = 0

    def visit(t):
        nonlocal insertions
        if isinstance(t, str):
            return t
        tag, left, right = t
        if tag == "a" and left[:2] == ("l", "ef"):
            assert right[:2] == ("l", "c") and right[2][:2] == ("l", "a")
            ext = right[2][2]
            found = ext[2]
            assert ext[0] == found[0] == "a"
            assert ext[1][:2] == found[1][:2] == ("a", "c") and found[2] == "a"
            insertions += 1
            base = app(ext[1], app(found[1], app("c", formula, "a")))
            return app(left, ("l", "c", ("l", "a", base)))
        return (tag, visit(left) if tag == "a" else left, visit(right))

    result = visit(worker)
    assert insertions == 1
    return result


def source_and_observer(shared, record, model):
    base = module_at("base_verifier", shared / "verify.py")
    definitions = {name: base.named(body) for name, body in
                   (line.split(" = ", 1) for line in (shared / "worker.lam").read_text().splitlines() if line)}
    formula = compile_formula(PARSED["lcb"][1], {}, 0)
    assert base.digest(formula) == FORMULA_SHA
    assert sum(formula.count(tag) for tag in "abim") == 1552
    definitions["D"] = extend(definitions["D"], formula_term(formula))
    count = definitions["count661"]
    numeric = app(count, "D", definitions["zero"])
    for name in reversed(("Y", "eq", "gN", "g2", "e2", "D")):
        numeric = app(("l", name, numeric), definitions[name])

    bits = record["blc_source"]
    assert base.digest(bits) == "4f38f6bee73828c2295d7cb2f58a9ebb801e3fbe6fb02aca1e1933c748e91268"
    tree = base.decode(bits)
    assert base.encode(tree) == bits
    y = base.debruijn(definitions["Y"])
    assert tree[0] == "a" and tree[1][0] == "l" and tree[2] == y
    body = tree[1][1]
    walk = base.debruijn(base.named("(lam w (lam n (n w (lam x x))))"))
    assert body[:2] == ("a", ("a", ("v", 0), walk))
    operand = app(("l", body[2]), y)
    opaque = [base.encode(y), base.encode(base.debruijn(count))]
    assert base.Conversion().equal(base.encode(base.debruijn(numeric)), base.encode(operand), opaque)
    packet = base.encode(tree, True)
    assert len(packet) == 10957
    assert base.digest(packet) == "cc2c2b59c59965bbb847f658713a6abbe6a6d431d0c544f336e0c766d02dc79c"
    reader = model["reader"]
    assert reader == base.interpreter()
    probe = base.debruijn(base.named("(lam w (lam n (lam h n)))"))
    projected = app(("l", app(("v", 0), probe, body[2])), y)
    check = base.check_observer
    # This input needs more parser returns than the original verifier's 500,000 limit.
    # All transition rules, observations and successful exit checks come from that verifier.
    class Graph(check.__globals__["OpenWords"]):
        def trace(self, head, stack, packet="", until=None, cap=500000):
            return super().trace(head, stack, packet, until, max(cap, 200 * len(packet)))

    scoped = FunctionType(check.__code__, dict(check.__globals__, OpenWords=Graph))
    assert scoped(reader, packet, base.encode(projected, True)) == (1826299, 547)
    word = "11" + reader + "".join(base.BIT_WORDS[int(x)] for x in packet)
    tape = base.cells(word)
    assert base.digest(tape) == "4d67d8cf79a01884a736a85ebcc0079f6e27e2c0b44826b0507e1df64cb9eec5"
    base.check_receiver(record["full_table"], 1320, model)
    return tape


def main(root):
    # The pinned release uses the original directory names.
    legacy = not (root / "zfc-diagonal").exists() and (root / "zfc-diagonal-milestones").is_dir()
    suffix = "-milestones" if legacy else ""
    shared = root / ("zfc-diagonal" + suffix)
    diagonal = root / ("diagonal" + suffix)
    for name, digest in BASE_FILES.items():
        package, filename = name.split("/", 1)
        path = {"zfc-diagonal": shared, "diagonal": diagonal}[package] / filename
        if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Missing or mismatched shared dependency {path}. See README.md for --shared.")

    (record,) = json.loads((HERE / "champions.json").read_bytes())
    rows = record["full_table"]
    assert record["states"] == len(rows) == 1371
    canonical = json.dumps(rows, separators=(",", ":")).encode("ascii")
    assert hashlib.sha256(canonical).hexdigest() == record["table_sha256"] == TABLE_SHA
    transitions = []
    for row in rows:
        assert len(row) == 2
        pair = []
        for write, move, dest in row:
            assert type(write) is int and write in (0, 1) and move in ("L", "R")
            assert dest == "Z" or type(dest) is int and 0 <= dest < len(rows)
            pair.append((write, 1 if move == "R" else -1, -1 if dest == "Z" else dest))
        transitions.append(pair)
    assert rows[0][0] == [1, "R", 1]
    model = json.loads((shared / "receiver.json").read_bytes())
    tape = source_and_observer(shared, record, model)
    replay = module_at("binary_replay", diagonal / "machine.py").replay
    steps_expected = 8609691098
    q, steps, head, actual = replay(transitions, {-1, *range(1320, 1371)}, steps_expected, level=13)
    assert (q, steps, head) == (1326, steps_expected, -130746)
    assert len(tape) == 130736
    expected = {}
    for position, bit in enumerate(tape, head):
        if bit == "1":
            block, cell = divmod(position, 8192)
            expected[block] = expected.get(block, 0) | (1 << cell)
    assert actual == expected
    print(f"1,371 states, 1,552 axiom nodes, {steps:,} moves to state {q} at {head:,}, exact tape")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--shared", type=Path, default=HERE.parent, help="directory containing both shared packages")
    main(parser.parse_args().shared.resolve())
