# maxilism | CC BY 4.0
"""Compile the expanded 155-state proof offline. Replay each module with Lean's own kernel."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
PIN = "e19ee65a172a92d5ba7df28deaf8bc27ee4a2fe8bc5c4e3a1f0da69115ce5d96"
VERSION = "4.36.0"
COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
DEFAULT_LEAN = Path.home() / f".elan/toolchains/leanprover--lean4---v{VERSION}/bin/lean"
FLAGS = ["-j1", "-M3072", "-DwarningAsError=true", "-Dpp.fullNames=true"]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CLAIMS = {
    ("Raw397", "BBZ.DOne.T397.source"): set(),
    ("Result397", "BBZ.DOne.T397.result397"): AXIOMS,
    ("Contest", "CSource.C_number"): AXIOMS,
    ("Startup155", "Writer155.boot"): {"propext", "Quot.sound"},
    ("Transfer155", "Writer155.same_table"): {"propext", "Quot.sound"},
    ("Transfer155", "Writer155.same_word"): set(),
    ("Bound155", "Binary155.witness"): AXIOMS,
    ("Bound155", "Binary155.value155"): AXIOMS,
    ("Bound155", "Binary155.bound155"): AXIOMS,
    ("Bound155", "Binary155.loader155"): AXIOMS,
}


def check(ok, message):
    if not ok:
        raise SystemExit(f"FAILED: {message}")


def sources():
    folder = ROOT / "lean"
    check(not folder.is_symlink(), folder)
    data = {}
    for f in folder.iterdir():
        check(not f.is_symlink() and f.is_file() and re.fullmatch(r"[A-Z][A-Za-z0-9]*\.lean", f.name), f)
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
        bad = re.search(r"\b(axiom|axioms|sorry|sorryAx|admit|unsafe|partial|native_decide|implemented_by)\b",
                        code.replace("#print axioms ", ""))
        if bad:
            raise SystemExit(f"FAILED: {m}.lean contains {bad[0]}")
        imports = re.findall(r"^import (\w+) *$", code, re.M)
        for dep in imports:
            visit(dep)
        active.remove(m)
        plan[m] = imports

    visit("Bound155")
    check(plan.keys() == data.keys(), f"outside Bound155's import closure: {data.keys() - plan.keys()}")
    check((ROOT / "modules.txt").read_bytes() == "".join(m + "\n" for m in plan).encode(),
          "module order")
    return data, plan


def axiom_reports(module, src, log):
    requested = re.findall(r"^#print axioms (\S+) *$", src.decode(), re.M)
    lines = log.splitlines()
    check(len(lines) == len(requested), f"unexpected {module} output: {log}")
    for short, line in zip(requested, lines):
        hit = re.fullmatch(r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])", line)
        check(hit and (hit[1] == short or hit[1].endswith("." + short)), (module, short, line))
        axioms = set(hit[2].split(", ")) if hit[2] else set()
        check(axioms <= AXIOMS, (module, line))
        yield (module, hit[1]), axioms, line


class Build:
    def __init__(self, output, lean=DEFAULT_LEAN):
        self.data, self.plan = sources()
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
    parser.add_argument("output", type=Path, help="new directory to hold sources, objects and logs")
    parser.add_argument("--lean", type=Path, default=DEFAULT_LEAN, help="absolute path to the installed bin/lean")
    args = parser.parse_args()
    os.umask(0o077)
    build = Build(args.output, args.lean)
    build.start()
    for i, name in enumerate(build.plan, 1):
        build.module(name)
        if i % 25 == 0:
            print(f"{i}/{len(build.plan)} {name}", flush=True)
    build.finish()
