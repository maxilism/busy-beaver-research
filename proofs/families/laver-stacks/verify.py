# maxilism | CC BY 4.0
"""Check the ordered-stack data and run the width-8 probes.
Supply OUTPUT to compile the proof and replay every module with leanchecker.
The build and replay checks adapt maxilism's loader-397/build.py.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parent
PIN = "ae205063c0ad0cc447d77c42e4061364731334adef99e7afd9ba6345f6d2627b"
VERSION = "4.36.0"
COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
DEFAULT_LEAN = Path.home() / f".elan/toolchains/leanprover--lean4---v{VERSION}/bin/lean"
FLAGS = ["-j1", "-M3072", "-DwarningAsError=true", "-Dpp.fullNames=true"]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CLAIMS = {
    ("Main", "LaverStacks.literal74"): set(),
    ("Main", "LaverStacks.literal103"): set(),
    ("Results", "LaverStacks.detects74"): AXIOMS,
    ("Results", "LaverStacks.detects103"): AXIOMS,
    ("Results", "LaverStacks.bound74"): AXIOMS,
    ("Results", "LaverStacks.bound103"): AXIOMS,
    ("Results", "LaverStacks.halt103_forces"): AXIOMS,
    ("LaverEnd", "LaverStacks.seven_period"): AXIOMS,
    ("LaverEnd", "LaverStacks.ten_forces_gap"): AXIOMS,
    ("LaverEnd", "LaverStacks.ten_exists_row"): AXIOMS,
    ("LaverEnd", "LaverStacks.first_row_suffices"): AXIOMS,
    ("LaverEnd", "LaverStacks.ten_row"): {"propext", "Quot.sound"},
    ("Clock", "LaverStacks.Spec.winLong"): AXIOMS,
    ("TenWitness", "LaverStacks.ten_criterion"): AXIOMS,
}


def check(ok, message):
    if not ok:
        raise SystemExit(f"FAILED: {message}")


# The last four numbers are the measured checkpoints from blank:
# time at width 8, stack moves to empty, time there, time at width 16.
CASES = [
    (7, 4, [6, 6, 6, 6, 5, 4], (95, 101, 2427, 2644)),
    (10, 3, [5, 5, 5, 5, 5, 4], (141, 125, 3849, 4188)),
]


def parse(table, n, k):
    rows = table.split("_")
    check(len(rows) == n, "row count")
    cmds = {}
    for i, row in enumerate(rows):
        check(len(row) == 3 * k, "row length")
        for j in range(k):
            w, d, q = row[3 * j:3 * j + 3]
            check("0" <= w < str(k) and d in "LR", "write or move")
            check(0 <= ord(q) - 65 < n or q == "Z", "target state")
            check((q == "Z") == (i == 1 and j == 0), "expected B0 as the sole halt")
            cmds[chr(65 + i), int(j)] = int(w), 1 if d == "R" else -1, q
    return cmds


def probe(n, k, root, expected, cmds):
    """Run the literal table through the first retry, using a sparse tape."""
    state, pos, steps = "A", 0, 0
    tape = {}

    def advance(width, stack):
        nonlocal state, pos, steps
        # Compare all nonzero cells relative to the head, including the
        # marker just to the left in the seven-state machine.
        word = []
        for a in stack:
            word.extend([1] * (width - a) + [2])
            width = a
        word.extend([1] * (width - (3 if n == 7 else 2)))
        target = dict(enumerate(word))
        if n == 7:
            target[-1] = 3
        while steps < expected[-1] and state != "Z":
            write, move, state = cmds[state, tape.get(pos, 0)]
            if write:
                tape[pos] = write
            else:
                tape.pop(pos, None)
            pos += move
            steps += 1
            if state == ("A" if n == 7 else "E") and len(tape) == len(target):
                if all(tape.get(pos + i) == v for i, v in target.items()):
                    return steps
        raise SystemExit(f"FAILED: {n}x{k} missed stack boundary by step {steps}")

    start = advance(8, root)
    stack, moves = root, 0
    while stack:
        a, *rest = stack
        if a == 8:
            stack = rest
        else:
            check(rest, "unexpected success at width 8")
            b, *tail = rest
            stack = [a + 1] * b + tail
        moves += 1
        advance(8, stack)
    empty = steps
    retry = advance(16, root)
    check((start, moves, empty, retry) == expected, f"{n}x{k} checkpoints")
    print(f"{n}x{k}: width 8 at {start}, empty at {empty} ({moves} stack moves), width 16 at {retry}")


SEVEN_SOURCE = (
    "https://raw.githubusercontent.com/hzyhhzy/busy-beaver-results/"
    "444038aace8ad50e75fd4ed40e65d110322aedd8/multicolor-laver/ordered/triple-7x4/machine.txt"
)
SEVEN_SHA = "6b2b40aa7b1f1ec54c10c1e93680806d2660ba1821a168180d57d08e4c815732"
CHANGES = {"A0": "1LC", "B3": "1RF", "C3": "0RE", "D0": "1RG"}


def seven(source):
    """Apply four edits to the pinned triple-7x4 machine."""
    try:
        with (source.open("rb") if source else urlopen(SEVEN_SOURCE, timeout=20)) as f:
            raw = f.read(92)
    except OSError as e:
        raise SystemExit(f"Could not read triple-7x4. Use --source machine.txt. {e}") from e
    check(sha256(raw).hexdigest() == SEVEN_SHA, "triple-7x4 source digest")
    rows = raw.decode("ascii").strip().split("_")
    for (state, symbol), action in CHANGES.items():
        i, j = ord(state) - 65, 3 * int(symbol)
        rows[i] = rows[i][:j] + action + rows[i][j+3:]
    return "_".join(rows)


def lean_rows(table):
    cmds = parse(table, 7, 4)
    lines = []
    for i in range(7):
        row = []
        for j in range(4):
            w, d, q = cmds[chr(65+i), j]
            right = "true" if d == 1 else "false"
            row.append(f"| {i}, {j} => ({w},{right},{q})")
        row[0] = row[0].ljust(21)
        lines.append("  " + " ".join(row))
    return "\n".join(lines).encode()


def tables(main, table74):
    # Main is already pinned. Check the exact string equations that Lean replays.
    records = []
    for n, k, stack, checkpoints in CASES:
        label = f"{n}x{k}"
        raw = (table74 + "\n").encode() if n == 7 else (ROOT / "10x3.tm").read_bytes()
        table = raw.decode("ascii").removesuffix("\n")
        check(raw == (table + "\n").encode(), label + " line ending")
        cmds = parse(table, n, k)

        def bound(text):
            equation = (f'theorem literal{n}{k} : showTable machine{n}{k} =\n'
                        f'  "{text}" := by decide +kernel\n')
            return main.count(equation.encode()) == 1

        check(bound(table), label + " Lean equation")
        # Alter the write on the halt transition. This leaves step counts alone.
        check(not bound(table.replace("1RZ", "0RZ")), label + " halt-write control")
        probe(n, k, stack, checkpoints, cmds)
        records.append(dict(name="LaverStack" + label, states=n, symbols=k, table=table))
    catalog = (ROOT / "champions.json.in").read_bytes().replace(b"@TABLE74@", table74.encode())
    check(catalog == (json.dumps(records, indent=2) + "\n").encode(), "champions.json")
    readme = (ROOT / "README.md").read_text(encoding="utf-8")
    check(readme.count("~~~text\n" + records[1]["table"] + "\n~~~") == 1, "README 10x3")
    for arm, action in CHANGES.items():
        check(f"`{arm} = {action}`" in readme, "README edit " + arm)
    print("7x4", table74)
    print("Both tables match the Lean equations and catalog.")
    return records


def sources(table74):
    folder = ROOT / "lean"
    check(not folder.is_symlink(), folder)
    data = {}
    for f in folder.iterdir():
        check(not f.is_symlink() and f.is_file(), f)
        if f.name in ("Main.lean.in", "SevenHead.lean.in"):
            src = f.read_bytes().replace(b"@TABLE74@", table74.encode())
            data[f.name.split(".")[0]] = src.replace(b"@ROWS74@", lean_rows(table74))
        else:
            check(re.fullmatch(r"[A-Z][A-Za-z0-9]*\.lean", f.name), f)
            check(f.stem not in ("Main", "SevenHead"), f)
            data[f.stem] = f.read_bytes()
    manifest = "".join(f"{sha256(data[m]).hexdigest()}  lean/{m}.lean\n" for m in sorted(data)).encode()
    check(sha256(manifest).hexdigest() == PIN and manifest == (ROOT / "lean.sha256").read_bytes(),
          "Lean source digests")
    check((ROOT / "lean-toolchain").read_bytes() == f"leanprover/lean4:v{VERSION}\n".encode(), "toolchain pin")

    # These pinned files use one simple import per line. Check Lean's resolution below.
    plan, active = {}, set()

    def visit(m):
        if m in plan:
            return
        check(m in data and m not in active, f"missing or cyclic import: {m}")
        active.add(m)
        code = re.sub(r"/-.*?-/|--[^\n]*", " ", data[m].decode(), flags=re.S)
        # A hygiene check for these sources, not a general Lean parser.
        bad = re.search(r"\b(axiom|axioms|sorry|sorryAx|admit|unsafe|partial|native_decide|implemented_by|extern|ofReduceBool|trustCompiler)\b",
                        code.replace("#print axioms ", ""))
        if bad:
            raise SystemExit(f"FAILED: {m}.lean contains {bad[0]}")
        imports = re.findall(r"^import (\w+) *$", code, re.M)
        for dep in imports:
            visit(dep)
        active.remove(m)
        plan[m] = imports

    visit("Main")
    check(plan.keys() == data.keys(), f"outside Main's import closure: {data.keys() - plan.keys()}")
    check((ROOT / "modules.txt").read_bytes() == "".join(m + "\n" for m in plan).encode(),
          "module order")
    records = tables(data["Main"], table74)
    print(f"Verified {len(data)} Lean source digests and module order.", flush=True)
    return data, plan, records


def axiom_reports(module, src, log):
    requested = re.findall(r"^#print axioms (\S+) *$", src.decode(), re.M)
    check(len(set(requested)) == len(requested), f"{module} duplicate axiom request")
    lines = log.splitlines()
    check(len(lines) == len(requested), f"unexpected {module} output: {log}")
    for short, line in zip(requested, lines):
        hit = re.fullmatch(r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])", line)
        check(hit and hit[1] == short, (module, short, line))
        axioms = set(hit[2].split(", ")) if hit[2] else set()
        check(axioms <= AXIOMS, (module, line))
        yield (module, hit[1]), axioms, line


class Build:
    def __init__(self, data, plan, output, lean):
        self.data, self.plan = data, plan
        check(lean.is_absolute(), "provide an absolute path to bin/lean")
        self.lean = lean.resolve(strict=True)
        self.checker = self.lean.with_name("leanchecker")
        self.lib = self.lean.parent.parent / "lib/lean"
        check(self.lean.name == "lean" and self.checker.is_file() and (self.lib / "Init.olean").is_file(),
              "expected a Lean installation, not a launcher")
        self.folder = d = output.resolve()
        check(not output.is_symlink() and os.pathsep not in str(d), "invalid output path")
        self.logs = d / "logs"
        self.env = {"LEAN_PATH": str(d), "PATH": str(self.lean.parent), "LEAN_NUM_THREADS": "1",
                    "HOME": str(d), "TMPDIR": str(d), "LANG": "C.UTF-8"}

    def run(self, name, *args):
        p = subprocess.run(args, cwd=self.folder, env=self.env, stdin=subprocess.DEVNULL,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (self.logs / name).write_bytes(p.stdout)
        output = p.stdout.decode()
        check(p.returncode == 0, f"{name} (exit {p.returncode})\n{output}")
        return output

    def start(self):
        check(not self.folder.exists(), f"output already exists: {self.folder}")
        self.folder.mkdir()
        self.logs.mkdir()
        version = self.run("version", self.lean, *FLAGS, "--version").strip()
        check(version.startswith(f"Lean (version {VERSION},") and f"commit {COMMIT}," in version, version)
        print(version, flush=True)
        for m, data in self.data.items():
            (self.folder / f"{m}.lean").write_bytes(data)

    def module(self, m):
        src, obj = f"{m}.lean", f"{m}.olean"
        deps = self.run(m + ".deps", self.lean, *FLAGS, "--deps", src)
        # Lean 4.36 lists two implicit Init imports. Only Init comes from the toolchain.
        expected = [str((self.lib if x == "Init" else self.folder) / f"{x}.olean")
                    for x in ["Init", "Init", *self.plan[m]]]
        check(deps.splitlines() == expected, f"{m} import paths: {deps}, expected {expected}")
        self.run(m + ".log", self.lean, *FLAGS, "-o", obj, src)
        check((self.folder / obj).stat().st_size, obj)
        replay = self.run(m + ".replay", self.checker, "-v", m)
        check(replay.splitlines() == [f"replaying {m}"], f"{m} replay: {replay}")

    def finish(self):
        rows, claims = [], {}
        for m in self.plan:
            check((self.folder / f"{m}.lean").read_bytes() == self.data[m], m)
            log = (self.logs / f"{m}.log").read_text(encoding="utf-8")
            for key, axioms, line in axiom_reports(m, self.data[m], log):
                rows.append(f"{m}\t{line}\n")
                if key in CLAIMS:
                    check(key not in claims and axioms == CLAIMS[key], line)
                    claims[key] = line
        check(len(rows) == 314, "theorem count")
        check(claims.keys() == CLAIMS.keys(), f"missing reports: {CLAIMS.keys() - claims.keys()}")
        (self.folder / "axioms.tsv").write_text("".join(rows), encoding="utf-8")
        report = "\n".join([
            (self.logs / "version").read_text().strip(), f"SHA-256 of lean.sha256: {PIN}",
            f"{len(self.plan)} modules, {sum(map(len, self.data.values()))} source bytes, "
            f"{sum(map(len, self.plan.values()))} explicit imports, {len(rows)} axiom reports",
            *claims.values(), "PASS: compiled and replayed every module with Lean and leanchecker.", ""])
        (self.folder / "report").write_text(report, encoding="utf-8")
        print(report, end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, nargs="?", help="new directory for Lean sources, objects and logs")
    parser.add_argument("--lean", type=Path, help="absolute path to the installed bin/lean")
    parser.add_argument("--source", type=Path, help="local copy of triple-7x4/machine.txt")
    parser.add_argument("--export", type=Path, help="new directory for the two .tm files and champions.json")
    args = parser.parse_args()
    os.umask(0o077)
    if args.lean and not args.output:
        parser.error("--lean requires an output directory")
    data, plan, records = sources(seven(args.source))
    if args.export:
        args.export.mkdir()
        for r in records:
            name = f"{r['states']}x{r['symbols']}.tm"
            (args.export / name).write_bytes((r["table"] + "\n").encode())
        (args.export / "champions.json").write_bytes((json.dumps(records, indent=2) + "\n").encode())
    if not args.output:
        print("Quick checks passed. Supply an output directory to run Lean and leanchecker.")
        raise SystemExit(0)
    build = Build(data, plan, args.output, args.lean or DEFAULT_LEAN)
    build.start()
    for i, name in enumerate(build.plan, 1):
        build.module(name)
        if i % 10 == 0:
            print(f"{i}/{len(build.plan)} {name}", flush=True)
    build.finish()
