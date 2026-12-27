# maxilism | CC BY 4.0
"""Check the 397-bit term and its certificate inputs offline. Adapted from verify.py for the 473-bit term."""
import argparse
import hashlib
import importlib.util
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TERM_SHA256 = "11a42b6b5af92fb4ee2a4a450bef42222cc045d1ff2b8367def923369722bcfd"


def need(condition, message):
    if not condition:
        raise SystemExit("FAILED: " + message)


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
        if at < len(tokens) and tokens[at] == "\\":
            take()
            bound = []
            while at < len(tokens) and tokens[at] != ".":
                name = take()
                need(name.isalpha(), "bad binder")
                bound.insert(0, name)
            need(bound, "missing binder")
            take(".")
            body = expression(tuple(bound) + names)
            for _ in bound:
                body = ("l", body)
            return body
        result = None
        while at < len(tokens) and tokens[at] != ")":
            if at < len(tokens) and tokens[at] == "\\":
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
    bits = (ROOT / "loader-397.blc").read_bytes().decode("ascii")
    need(len(bits) == 397 and set(bits) == {"0", "1"}, "the file does not hold 397 bits")
    need(hashlib.sha256(bits.encode("ascii")).hexdigest() == TERM_SHA256, "unexpected term digest")
    program = decode(bits)
    need(encode(program) == bits and closed(program), "the term is not closed")
    print("loader-397.blc: 397 bits, one closed term")
    need(compile_named((ROOT / "loader-397.lam").read_text()) == program, "the named listing differs")
    print("loader-397.lam compiles to the same bits")
    lean = re.findall(r"^def bits : List Nat := \[([^\]]*)\]", (ROOT / "lean/Raw397.lean").read_text(), re.M)
    need(len(lean) == 1 and re.fullmatch(r"\s*[01](?:\s*,\s*[01]){396}\s*", lean[0]), "bad Lean bit list")
    need("".join(re.findall(r"[01]", lean[0])) == bits, "Lean has other bits")
    print("lean/Raw397.lean has the same bits")
    readme = (ROOT / "README.md").read_text(encoding="utf-8")
    printed = re.findall(r"```text\n([01\n]+)```", readme)
    need(len(printed) == 1 and "".join(printed[0].split()) == bits, "README bit string differs")
    stated = re.findall(r"```lean\n(.*?)```", readme, re.S)
    main = (ROOT / "lean/Main.lean").read_text(encoding="utf-8")
    need(len(stated) == 1 and stated[0].rstrip() + " := by\n" in main, "Main.lean has another statement")
    print("README.md matches the bits and the Lean statement")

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
    need(len(encode(driver)) == 361, "unexpected driver size")
    expected = [("l", ("v", 0)), church(1), church(256)]
    for n, wanted in enumerate(expected):
        got = read(value(("a", driver, church(n)), ()), 0)
        need(got == wanted, f"unexpected driver result at {n}")
    print("driver on 0, 1, 2 gives the identity, Church 1 and Church 256 by beta reduction")


def check_contest(page):
    spec = importlib.util.spec_from_file_location("contest", ROOT / "contest.py")
    contest = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(contest)

    def local(url, digest):
        data = page.read_bytes()
        need(hashlib.sha256(data).hexdigest() == digest, "SHA-256 mismatch for " + url)
        return data
    contest.check(local, ROOT / "lean/CSource.lean")


def check_sources():
    pinned = "9e64df3a6c6e59c613add9aa7ee423ceeed3ec63e49688218ff61ce8c8fb0be3"
    manifest = (ROOT / "lean.sha256").read_bytes()
    need(hashlib.sha256(manifest).hexdigest() == pinned, "altered hash list")
    if any((ROOT / "lean").glob("*.lean.in")):
        actual = hashlib.sha256()
        for f in sorted((ROOT / "lean").iterdir()):
            need(f.is_file() and not f.is_symlink(), f.name + " missing or linked")
            actual.update((hashlib.sha256(f.read_bytes()).hexdigest() + "  " + f.name + "\n").encode())
        need(actual.hexdigest() == "313e1244d7f56861264638382fc3a51ac333500ea0854d58daef8ddca24d788a",
             "altered module or template")
        print("Local sources and templates match. Expand the references before running Lean.")
        return
    known = set()
    for line in manifest.decode("ascii").splitlines():
        digest, name = line.split()
        path = ROOT / name
        need(path.is_file() and not path.is_symlink(), name + " missing or linked")
        need(hashlib.sha256(path.read_bytes()).hexdigest() == digest, "altered file " + name)
        known.add(path)
    need(known == set((ROOT / "lean").iterdir()), "unexpected proof input")
    print(f"{len(known)} Lean module digests match")


def main():
    need(__debug__, "run without Python optimization flags")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--contest", type=Path, metavar="FILE", help="local bignum-results.txt")
    args = parser.parse_args()
    check_term()
    if args.contest is not None:
        check_contest(args.contest.expanduser().resolve())
    check_sources()


if __name__ == "__main__":
    main()
