# maxilism | CC BY 4.0
import argparse
from hashlib import sha256
import importlib.util
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
BASE = ROOT.parent / "loader-397"
BITS = "9cf9903c68809b54345dcfd9b6b70b654b2e60bff894ff660b050ffd590295c6"
LEAN = "0cc4e0ad5f5ffd8b0bf1252a9f5b5ea017ff567a761e68046cd2e211797f43de"
UPSTREAM = "ee107ba2815272581f7870aa0ea8bc1f64eccc1cd0b04914950cd538bd90ca05"
INPUTS = "75dbe09f07c7db3abb3d9911ef52a4132e01cba3836d68ee3a135645ff29a9d7"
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


def check_term():
    blc = helper("verify", "62fc971243f3614cb0cae0df35a69eb69fdfa4f3cc9eba739489ac33d743f51a")
    bits = read(ROOT / "loader-384.blc", BITS).decode("ascii")
    program = blc.decode(bits)
    need(len(bits) == 384 and blc.closed(program) and blc.encode(program) == bits, "BLC round trip")
    listing = (ROOT / "loader-384.lam").read_text(encoding="utf-8")
    need(blc.compile_named(listing) == program, "named term differs")
    reader = (ROOT / "lean/ColdReader.lean.in").read_text(encoding="utf-8")
    raw = re.findall(r"^def bits : List Nat := \[([^\]]*)\]", reader, re.M)
    need(len(raw) == 1 and [x.strip() for x in raw[0].split(",")] == list(bits), "Lean bits differ")
    print("384 closed bits. The named term, raw bits and Lean literal agree.")

    two, r = blc.church(2), ("v", 0)
    driver = program[1][1][1][2]
    body = ("a", ("a", ("a", ("a", r, r), r), driver), r)
    need(program == ("a", ("l", body), two), "unexpected outer iteration")
    need(blc.closed(driver) and len(blc.encode(driver)) == 348, "unexpected driver")
    held = ("a", ("a", ("a", ("a", two, two), two), r), two)
    expected = two
    for _ in range(16):
        expected = ("a", r, expected)
    need(blc.read(blc.value(held, ([(0, ())],)), 1) == expected, "iteration count")
    for i, result in enumerate([("l", r), blc.church(1), blc.church(256)]):
        got = blc.read(blc.value(("a", driver, blc.church(i)), ()), 0)
        need(got == result, f"driver at {i}")
    print("16 applications of the 348-bit driver to Church 2. Driver probes at 0, 1 and 2 passed.")


def sources(restore):
    manifest = restore.manifest(read(ROOT / "lean.sha256", LEAN), "lean")
    local = set((ROOT / "lean").iterdir())
    paths = {}
    for name in manifest:
        candidates = [folder / "lean" / (name + ext)
                      for folder in (ROOT, BASE) for ext in (".lean", ".lean.in")]
        path = next((p for p in candidates if p.exists()), None)
        need(path and path.is_file() and not path.is_symlink(), f"missing or linked input {name}")
        paths[name] = path
    need(local == {p for p in paths.values() if p.parent == ROOT / "lean"}, "extra local proof input")
    files = [*paths.values(), ROOT / "build.py", ROOT / "modules.txt", ROOT / "lean-toolchain"]
    digest = sha256()
    for path in sorted(files):
        need(path.is_file() and not path.is_symlink(), path)
        row = f"{sha256(path.read_bytes()).hexdigest()}  {path.relative_to(ROOT.parent).as_posix()}\n"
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
    parser = argparse.ArgumentParser(description="Check the 384-bit Loader term and prepare the Lean proof.")
    parser.add_argument("--contest", type=Path, help="local bignum-results.txt")
    parser.add_argument("--restore", type=Path, help="new directory for the Lean build inputs")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--upstream", type=Path, help="local busy-beaver-results tree")
    group.add_argument("--github", action="store_true", help="download pinned upstream files")
    args = parser.parse_args()
    if bool(args.restore) != bool(args.upstream or args.github):
        parser.error("use --restore DIR with either --upstream PATH or --github")
    check_term()
    restore = helper("restore", "d17d31a2a22f6c38bb63d59eaa137e19b718be2e2d88ea8fd903e00848af72c2")
    paths, manifest = sources(restore)
    if args.contest:
        contest = helper("contest", "1e81bd0fba7598c3e53d95015fe13d0c922febc1f301a192497e5b3635a3dd4b")
        contest.check(lambda url, digest: read(args.contest, digest), paths["CSource"])
    if args.restore:
        expand(restore, paths, manifest, args.upstream, args.restore)


if __name__ == "__main__":
    main()
