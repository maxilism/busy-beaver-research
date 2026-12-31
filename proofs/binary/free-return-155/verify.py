# maxilism | CC BY 4.0
import argparse
from hashlib import sha256
import importlib.util
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
BASE = ROOT.parents[1] / "lambda/loader-397"
STACKS = ROOT.parents[1] / "families/laver-stacks"
LABELS = "ABCDEFGHIJKLMNOPQRSTUVWXYabcdefghijklmnopqrstuvwxyz"
LEAN = "e19ee65a172a92d5ba7df28deaf8bc27ee4a2fe8bc5c4e3a1f0da69115ce5d96"
UPSTREAM = "ee107ba2815272581f7870aa0ea8bc1f64eccc1cd0b04914950cd538bd90ca05"
INPUTS = "0f469e832a8025d4a5a97229172785f84e5c588fb20b088fc00cdae4e5e17fe3"
REVISION = "35942391f7851d460f493f8730b5b4e7d8ca0319"


def need(ok, message):
    if not ok:
        raise SystemExit("FAILED: " + str(message))


def read(path, digest):
    need(path.is_file() and not path.is_symlink(), path)
    data = path.read_bytes()
    need(sha256(data).hexdigest() == digest, f"unexpected digest for {path.name}")
    return data


def helper(name, digest):
    path = BASE / (name + ".py")
    read(path, digest)
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def label(q):
    if q == 155:
        return "Z"
    return LABELS[q] if q < len(LABELS) else f"[{q}]"


def table():
    """Read the stream evaluator's table and compare all actions with the packed writer and .tm."""
    source = (ROOT / "lean/Tape155.lean").read_text()
    rows = source.split("def rows : List (Act × Act) := [", 1)[1].split("]", 1)[0]
    entries = re.findall(r"\((true|false),(true|false),(\d+)\)", rows)
    need(len(entries) == 310, "expected two actions in each of 155 states")
    source = (ROOT / "lean/Startup155.lean").read_text()
    packed, = re.findall(r"^def code155 : Nat := (0x[0-9a-f]+)$", source, re.M)
    code = int(packed, 16)
    rules, text = [], []
    for i, (write, right, dest) in enumerate(entries):
        w, r, q = int(write == "true"), int(right == "true"), int(dest)
        code, action = divmod(code, 1024)
        need(q <= 155 and action == w + 2*r + 4*q, f"bad action at {i//2} on {i%2}")
        rules.append((w, 1 if r else -1, q))
        text.append(f"{w}{'LR'[r]}{label(q)}")
    need(code == 0, "excess packed bits")
    line = "_".join(a + b for a, b in zip(text[::2], text[1::2]))
    need((ROOT / "free-return-155.tm").read_bytes() == (line + "\n").encode(), "table mismatch")
    need([i for i, (_, _, q) in enumerate(rules) if q == 155] == [208], "halt slot")
    print("155 states. All 310 actions agree across the table and both Lean encodings.")
    return rules


def letters(t):
    if t[0] == "v":
        return "10" * t[1] + "100"
    if t[0] == "l":
        return "1100" + letters(t[1])
    return "11100" + letters(t[1]) + letters(t[2])


def startup(rules, program):
    need(program[0] == "a", "the entry proof requires an application")
    word = letters(program) + "0"
    cells = "".join("10" if c == "1" else "11" for c in word)
    need(len(cells) == 1588, "wrong word length")
    ones = set()
    q = x = 0
    for _ in range(1309085):
        w, d, q = rules[2*q + (x in ones)]
        need(q < 155, "early halt")
        if w:
            ones.add(x)
        else:
            ones.discard(x)
        x += d
    need((q, x) == (104, 7), "wrong entry state or head position")
    need(ones == {7+i for i, b in enumerate(cells) if b == "1"}, "wrong tape at entry")
    print("After 1,309,085 steps the head is in state 104 at cell 7. The full tape agrees.")


def sources(restore):
    manifest = restore.manifest(read(ROOT / "lean.sha256", LEAN), "lean")
    local = set((ROOT / "lean").iterdir())
    paths = {}
    for name in manifest:
        candidates = [folder / "lean" / (name + ext)
                      for folder in (ROOT, BASE, STACKS) for ext in (".lean", ".lean.in")]
        path = next((p for p in candidates if p.exists()), None)
        need(path and path.is_file() and not path.is_symlink(), f"missing or linked input {name}")
        paths[name] = path
    need(local == {p for p in paths.values() if p.parent == ROOT / "lean"}, "extra local proof input")
    files = [*paths.values(), ROOT / "build.py", ROOT / "modules.txt", ROOT / "lean-toolchain"]
    digest = sha256()
    for path in sorted(files):
        need(path.is_file() and not path.is_symlink(), path)
        row = f"{sha256(path.read_bytes()).hexdigest()}  {path.relative_to(ROOT.parents[1]).as_posix()}\n"
        digest.update(row.encode("ascii"))
    need(digest.hexdigest() == INPUTS, "source or template digest mismatch")
    print(f"Verified {len(local)} local and {len(paths) - len(local)} shared proof inputs.")
    return paths, manifest


def expand(restore, paths, manifest, directory, out):
    pins = restore.manifest(read(BASE / "upstream.sha256", UPSTREAM), "bb208/lean")
    upstream = {}
    for name, digest in pins.items():
        path = f"bb208/lean/{name}.lean"
        if directory is None:
            from urllib.request import urlopen
            url = f"https://raw.githubusercontent.com/hzyhhzy/busy-beaver-results/{REVISION}/{path}"
            with urlopen(url, timeout=30) as response:
                data = response.read()
        else:
            data = (directory / path).read_bytes()
        upstream[name] = restore.checked(data, digest, path).splitlines(keepends=True)

    used, modules = set(), {}
    for name, path in paths.items():
        data = restore.expand(path, upstream, used)
        modules[name] = restore.checked(data, manifest[name], name)
    need(used == pins.keys(), "unexpected upstream file set")
    out.mkdir()
    (out / "lean").mkdir()
    for name, data in modules.items():
        (out / "lean" / (name + ".lean")).write_bytes(data)
    for name in ("build.py", "lean-toolchain", "lean.sha256", "modules.txt"):
        (out / name).write_bytes((ROOT / name).read_bytes())
    print(f"Verified {len(used)} upstream files and restored {len(modules)} Lean modules in {out}.")


def main():
    parser = argparse.ArgumentParser(description="Check the 155-state machine and prepare its Lean proof.")
    parser.add_argument("--contest", type=Path, help="local bignum-results.txt")
    parser.add_argument("--restore", type=Path, help="new directory for the Lean build inputs")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--upstream", type=Path, help="local busy-beaver-results tree")
    group.add_argument("--github", action="store_true", help="download pinned upstream files")
    args = parser.parse_args()
    if bool(args.restore) != bool(args.upstream or args.github):
        parser.error("use --restore DIR with either --upstream PATH or --github")
    need(__debug__, "run without Python optimization flags")
    term = helper("verify", "62fc971243f3614cb0cae0df35a69eb69fdfa4f3cc9eba739489ac33d743f51a")
    term.check_term()
    startup(table(), term.decode((BASE / "loader-397.blc").read_text(encoding="ascii")))
    restore = helper("restore", "d17d31a2a22f6c38bb63d59eaa137e19b718be2e2d88ea8fd903e00848af72c2")
    paths, manifest = sources(restore)
    if args.contest:
        contest = helper("contest", "1e81bd0fba7598c3e53d95015fe13d0c922febc1f301a192497e5b3635a3dd4b")
        contest.check(lambda url, digest: read(args.contest, digest), paths["CSource"])
    if args.restore:
        expand(restore, paths, manifest, args.upstream, args.restore)


if __name__ == "__main__":
    main()
