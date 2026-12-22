# maxilism | CC BY 4.0
"""Check the 519-bit term. With --lean, build and check the proof. With --contest, compare the C program."""
import argparse
import concurrent.futures
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import urllib.request

ROOT = Path(__file__).resolve().parent
COMMIT = "35942391f7851d460f493f8730b5b4e7d8ca0319"
SOURCE = f"https://raw.githubusercontent.com/hzyhhzy/busy-beaver-results/{COMMIT}/"
VERSION = "Lean (version 4.36.0,"
# Lean 4.36.0 renamed these core lemmas. The downloaded modules use the old names.
RENAMED = {"if_pos": "ite_eq_left", "if_neg": "ite_eq_right", "dif_pos": "dite_eq_left",
           "if_true": "ite_true", "if_false": "ite_false"}
FULL = {"propext", "Classical.choice", "Quot.sound"}
SMALL = {"propext", "Quot.sound"}
THEOREMS = {
    "BLC.loader519": FULL, "BLC.claim": FULL, "BLC.step_iff": SMALL, "BLC.normal_iff": SMALL,
    "CSource.C_number": FULL, "FiniteTypes.loader_lt12": FULL, "BBZ.Free.small_witness_ext": FULL,
    "BBZ.Code.term519": FULL, "BBZ.Code.normal519": FULL, "BBZ.Code.beats_loader": FULL,
    "BBZ.Code.program_closed": set(), "BBZ.Code.program_size": set(),
}


def need(condition, message):
    if not condition:
        sys.exit("FAILED: " + message)


# Terms are ("v", i) with i counted from 0, ("l", body) and ("a", function, argument).

def decode(bits):
    def term(i):
        need(i + 1 < len(bits), "the bit string ends inside a term")
        if bits[i] == "1":
            j = bits.index("0", i)
            return ("v", j - i - 1), j + 1
        if bits[i + 1] == "0":
            body, j = term(i + 2)
            return ("l", body), j
        fun, j = term(i + 2)
        arg, j = term(j)
        return ("a", fun, arg), j
    result, end = term(0)
    need(end == len(bits), "bits are left over after the term")
    return result


def encode(t):
    if t[0] == "v":
        return "1" * (t[1] + 1) + "0"
    return "00" + encode(t[1]) if t[0] == "l" else "01" + encode(t[1]) + encode(t[2])


def closed(t, depth=0):
    if t[0] == "v":
        return t[1] < depth
    return closed(t[1], depth + 1) if t[0] == "l" else closed(t[1], depth) and closed(t[2], depth)


def compile_named(text):
    text = re.sub(r"--[^\n]*", "", text)
    tokens = re.findall(r"\\|\.|\(|\)|=|\w+", text)
    need("".join(tokens) == re.sub(r"\s", "", text), "unknown character in the named listing")
    at = 0

    def take(expected=None):
        nonlocal at
        need(at < len(tokens) and expected in (None, tokens[at]), f"syntax error near token {at}")
        at += 1
        return tokens[at - 1]

    def expression(names):
        if tokens[at] == "\\":
            take()
            name = take()
            take(".")
            return ("l", expression((name,) + names))
        if tokens[at] == "let":
            take()
            name = take()
            take("=")
            value = expression(names)
            take("in")
            return ("a", ("l", expression((name,) + names)), value)
        result = None
        while at < len(tokens) and tokens[at] not in (")", "in"):
            if tokens[at] in ("\\", "let"):
                part = expression(names)
            elif tokens[at] == "(":
                take()
                part = expression(names)
                take(")")
            else:
                part = ("v", names.index(take()))
            result = part if result is None else ("a", result, part)
        return result

    result = expression(())
    need(at == len(tokens), "text is left over after the named term")
    return result


# Normal forms by evaluation. A value is a Python function or a neutral pair (head, arguments).

def value(t, env):
    while True:
        if t[0] == "v":
            cell = env[t[1]]
            if len(cell) == 2:
                cell[:] = [value(*cell)]
            return cell[0]
        if t[0] == "l":
            return lambda cell, body=t[1], env=env: value(body, (cell,) + env)
        fun = value(t[1], env)
        arg = [t[2], env]
        if not callable(fun):
            return (fun[0], fun[1] + (arg,))
        return fun(arg)


def read(v, depth):
    if callable(v):
        return ("l", read(v([(depth, ())]), depth + 1))
    result = ("v", depth - 1 - v[0]) if isinstance(v[0], int) else v[0]
    for cell in v[1]:
        if len(cell) == 2:
            cell[:] = [value(*cell)]
        result = ("a", result, read(cell[0], depth))
    return result


def church(n):
    body = ("v", 0)
    for _ in range(n):
        body = ("a", ("v", 1), body)
    return ("l", ("l", body))


def check_term():
    text = (ROOT / "loader-519.blc").read_text(encoding="ascii")
    bits = text.removesuffix("\n")
    need(len(bits) == 519 and set(bits) == {"0", "1"}, "the file does not hold 519 bits")
    program = decode(bits)
    need(encode(program) == bits and closed(program), "the term is not closed")
    print("loader-519.blc: 519 bits, one closed term")
    need(compile_named((ROOT / "loader-519.lam").read_text()) == program, "the named listing differs")
    print("loader-519.lam compiles to the same bits")
    lean = re.search(r"def text : List Nat :=(.*?)\]", (ROOT / "lean/Bits.lean").read_text(), re.S)
    need("".join(re.findall(r"\b[01]\b", lean[1])) == bits, "Bits.lean has other bits")
    print("lean/Bits.lean has the same bits")
    stated = re.search(r"```lean\n(.*?)```", (ROOT / "README.md").read_text(encoding="utf-8"), re.S)[1].rstrip()
    need(stated + " := by\n" in (ROOT / "lean/Main.lean").read_text(encoding="utf-8"), "Main.lean has another statement")
    print("lean/Main.lean has the statement printed in README.md")

    two = church(2)
    need(program[2] == two and program[1][0] == "l", "unexpected outer form")
    r = ("v", 0)
    body = program[1][1]
    driver = body[1][2]
    need(body == ("a", ("a", ("a", ("a", r, r), r), driver), r) and closed(driver), "unexpected driver")
    held = ("a", ("a", ("a", ("a", two, two), two), ("v", 0)), two)
    expected = two
    for _ in range(16):
        expected = ("a", ("v", 0), expected)
    need(read(value(held, ([(0, ())],)), 1) == expected, "the outer iteration is wrong")
    print("the driver is applied 16 times to 2")
    for n, result in ((0, 0), (1, 1), (2, 256)):
        got = read(value(("a", driver, church(n)), ()), 0)
        need(got == church(result), f"the driver is wrong at {n}")
    print("the driver sends 0, 1, 2 to 0, 1, 256 (full beta reduction)")


def fetch(url, digest):
    request = urllib.request.Request(url, headers={"User-Agent": "proof-verifier"})
    with urllib.request.urlopen(request, timeout=60) as reply:
        data = reply.read()
    need(hashlib.sha256(data).hexdigest() == digest, "SHA-256 mismatch for " + url)
    return data


def upstream(local):
    pins = [line.split() for line in (ROOT / "upstream.sha256").read_text().splitlines()]

    def one(pin):
        digest, path = pin
        if local is None:
            data = fetch(SOURCE + path, digest)
        else:
            data = (Path(local) / path).read_bytes()
            need(hashlib.sha256(data).hexdigest() == digest, "SHA-256 mismatch for " + path)
        old = r"(?<![\w.])(" + "|".join(RENAMED) + r")\b"
        return Path(path).stem, re.sub(old, lambda m: RENAMED[m[1]], data.decode())

    with concurrent.futures.ThreadPoolExecutor(8) as pool:
        modules = dict(pool.map(one, pins))
    print(f"{len(modules)} modules by hzyhhzy have the pinned digests")
    return modules


def assemble(modules):
    """Our modules with every line `-- @use M a b` replaced by lines a to b of M, and the modules of hzyhhzy they import."""
    ours = {p.stem: p.read_text() for p in (ROOT / "lean").glob("*.lean")}
    for p in (ROOT / "lean").glob("*.lean.in"):
        lines = []
        for line in p.read_text().splitlines():
            use = re.fullmatch(r"-- @use (\w+) (\d+) (\d+)", line)
            lines += modules[use[1]].splitlines()[int(use[2]) - 1:int(use[3])] if use else [line]
        ours[p.name.removesuffix(".lean.in")] = "\n".join(lines) + "\n"
    sources, todo = {}, ["Main"]
    while todo:
        name = todo.pop()
        if name in sources or name == "Std":
            continue
        need((name in ours) != (name in modules and name not in ours), "no source for module " + name)
        sources[name] = ours.get(name) or modules[name]
        todo += imports(sources[name])
    need(set(ours) <= set(sources), f"unused modules {set(ours) - set(sources)}")
    return sources, len(ours)


def imports(text):
    return re.findall(r"^import (\w+)", text, re.M)


def find_lean(build):
    names = [os.environ.get("LEAN"), shutil.which("lean"), str(Path.home() / ".elan/bin/lean")]
    for name in filter(None, names):
        if Path(name).is_file():
            out = subprocess.run([name, "--version"], cwd=build, capture_output=True, text=True).stdout
            if out.startswith(VERSION):
                return name, out.strip()
    sys.exit("Expected Lean 4.36.0 on PATH, or LEAN=/path/to/lean.")


def check_lean(local, jobs, replay):
    sources, count = assemble(upstream(local))
    with tempfile.TemporaryDirectory() as folder:
        build = Path(folder)
        (build / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
        lean, version = find_lean(build)
        print(version)
        for name, text in sources.items():
            (build / f"{name}.lean").write_text(text)
        env = {**os.environ, "LEAN_PATH": folder}
        output = {}

        def compile_one(name):
            command = [lean, "-j1", "-M", "3072", "-DwarningAsError=true", "-o", f"{name}.olean", f"{name}.lean"]
            run = subprocess.run(command, cwd=build, env=env, capture_output=True, text=True)
            return name, run.returncode, run.stdout + run.stderr

        with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
            waiting, running = set(sources), set()
            while waiting or running:
                ready = [n for n in sorted(waiting) if all(i in output or i == "Std" for i in imports(sources[n]))]
                waiting -= set(ready)
                running |= {pool.submit(compile_one, n) for n in ready}
                need(running, "the imports form a cycle")
                done, running = concurrent.futures.wait(running, return_when=concurrent.futures.FIRST_COMPLETED)
                for name, code, text in (f.result() for f in done):
                    if code:
                        for f in running:
                            f.cancel()
                        sys.exit(f"FAILED: {name}.lean\n{text[:2000]}")
                    output[name] = text
        print(f"{len(sources)} modules compiled, {count} from this folder")
        found = {}
        for m in re.finditer(r"^'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
                             "\n".join(output.values()), re.M):
            found[m[1]] = {a.strip() for a in (m[2] or "").split(",") if a.strip()}
        for name, allowed in THEOREMS.items():
            need(name in found, "no axiom report for " + name)
            need(found[name] <= allowed, f"{name} uses {found[name] - allowed}")
        print(f"{len(THEOREMS)} theorem reports, axioms within propext, Classical.choice, Quot.sound")
        if replay:
            prefix = subprocess.run([lean, "--print-prefix"], cwd=build, capture_output=True, text=True).stdout.strip()

            path = {**env, "PATH": str(Path(prefix) / "bin") + os.pathsep + env.get("PATH", "")}

            def replay_one(name):
                command = [str(Path(prefix) / "bin/leanchecker"), name]
                run = subprocess.run(command, cwd=build, env=path, capture_output=True, text=True)
                return name, run.returncode, run.stdout + run.stderr

            with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
                for name, code, text in pool.map(replay_one, sorted(sources)):
                    need(code == 0, f"leanchecker rejects {name}\n{text[:2000]}")
            print("leanchecker accepts all modules")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="download the pinned modules, build and check the proof")
    parser.add_argument("--replay", action="store_true", help="with --lean, also run leanchecker on every module")
    parser.add_argument("--jobs", type=int, default=2, help="Lean processes at a time (default 2)")
    parser.add_argument("--upstream", metavar="DIR", help="use a local copy of hzyhhzy/busy-beaver-results")
    parser.add_argument("--contest", action="store_true", help="compare the C program with the contest page")
    options = parser.parse_args()
    sys.setrecursionlimit(20000)
    check_term()
    if options.contest:
        sys.path.insert(0, str(ROOT))
        import contest
        contest.check(fetch, ROOT / "lean/CSource.lean")
    if options.lean or options.replay:
        check_lean(options.upstream, max(1, options.jobs), options.replay)


if __name__ == "__main__":
    main()
