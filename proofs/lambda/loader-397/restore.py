# maxilism | CC BY 4.0
"""Expand references to hzyhhzy/busy-beaver-results at
35942391f7851d460f493f8730b5b4e7d8ca0319. Supply a local tree or request the pinned GitHub files.
"""
import hashlib
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent
RENAMED = {"if_pos": "ite_eq_left", "if_neg": "ite_eq_right", "dif_pos": "dite_eq_left",
           "if_true": "ite_true", "if_false": "ite_false"}


def rename(data):
    """Apply the Lean 4.36.0 lemma names to a block of whole lines."""
    old = r"(?<![\w.])(" + "|".join(RENAMED) + r")\b"
    return re.sub(old, lambda m: RENAMED[m[1]], data.decode()).encode()


def need(ok, message):
    if not ok:
        raise SystemExit(message)


def manifest(data, folder):
    entries = {}
    for line in data.decode("ascii").splitlines():
        m = re.fullmatch(r"([0-9a-f]{64})  " + folder + r"/([A-Za-z][A-Za-z0-9_]*)\.lean", line)
        need(m and m[2] not in entries, f"Bad or duplicate digest entry: {line}")
        entries[m[2]] = m[1]
    need(entries and list(entries) == sorted(entries), f"Empty or unsorted manifest for {folder}")
    return entries


def checked(data, digest, name):
    need(hashlib.sha256(data).hexdigest() == digest, f"SHA-256 mismatch: {name}")
    return data



def adapt(name, start, end, block):
    """Four fixed edits to insert bounds, scheduler witnesses or a step count."""
    rows = block.decode().splitlines(keepends=True)
    if name == "ExtCollection" and (start, end) in [(42, 43), (62, 63)]:
        rows[0] = rows[0].replace("atTop", "atTopR' (w:=2*dep a+13+1)")
        rows[1] = rows[1].rstrip("\n") + " (by omega) " + ("z2" if start == 42 else "z1") + "\n"
    elif (name, start, end) == ("Collect", 39, 45):
        rows[0] = rows[0].replace("(v : Sat", "(m : Incl W Y) (v : Sat").replace(" W (pairEnv D e p", " Y (pairEnv D e W")
        rows[2] = rows[2].replace(" D W ", " D Y ")
        rows[3] = rows[3].replace("⟨Y,", "⟨Z,").replace("sv⟩ := W.save", "sv,_⟩ := Y.save")
        rows[4] = rows[4].replace("Bel Y", "Bel Z").replace("D e p", "D e W")
        rows[5] = (rows[5].replace("⟨W,Y.h", "⟨Y,Z.h").replace("y.keeps,b.1,b.2.1,b.2.2", "sv.2.2.1,rfl,b,sv.2.2.2")
                   .replace("rfl,w", "rfl,(seedOk m).2,w"))
        rows[6] = rows[6].replace("A:= ", "A:=")
    elif (name, start, end) == ("Head", 22, 31):
        rows[0] = rows[0].replace("Runs :", "RunK : Nat →")
        rows[1] = rows[1].replace("zero : Runs", "zero {k} : RunK k")
        for i in range(2, len(rows)):
            rows[i] = rows[i].replace("{", "{k ").replace(": Runs ", ": RunK k ").replace("Runs ", "RunK (k+1) ")
    else:
        raise SystemExit(f"Unexpected adaptation: {name} {start} {end}")
    return "".join(rows).encode()


def expand(path, upstream, used):
    # -- @use M a b selects upstream lines a through b inclusive, starting at 1.
    # -- @useLean does the same, then renames the lemmas above.
    parts = []
    template = path.suffix == ".in"
    refs = 0
    for line in path.read_bytes().splitlines(keepends=True):
        if not line.startswith((b"-- @use", b"-- @adapt")):
            parts.append(line)
            continue
        m = re.fullmatch(rb"-- @(use|useLean|adapt) ([A-Za-z][A-Za-z0-9_]*) ([1-9][0-9]*) ([1-9][0-9]*)\n", line)
        need(template and m, f"Bad reference in {path.name}: {line!r}")
        name, a, b = m[2].decode(), int(m[3]), int(m[4])
        need(name in upstream and a <= b <= len(upstream[name]),
             f"Unknown module or bad range in {path.name}: {line!r}")
        block = b"".join(upstream[name][a-1:b])
        if m[1] == b"adapt":
            block = adapt(name, a, b, block)
        elif m[1] == b"useLean":
            block = rename(block)
        parts.append(block)
        used.add(name)
        refs += 1
    need(not template or refs, f"Empty template: {path.name}")
    return b"".join(parts)


def restore(local, out):
    pins = manifest(checked((ROOT / "upstream.sha256").read_bytes(),
                            "ee107ba2815272581f7870aa0ea8bc1f64eccc1cd0b04914950cd538bd90ca05",
                            "upstream.sha256"), "bb208/lean")
    upstream = {}
    for name, digest in pins.items():
        path = "bb208/lean/" + name + ".lean"
        if local is None:
            from urllib.request import urlopen
            base = "https://raw.githubusercontent.com/hzyhhzy/busy-beaver-results/35942391f7851d460f493f8730b5b4e7d8ca0319/"
            with urlopen(base + path, timeout=30) as response:
                data = response.read()
        else:
            data = (local / path).read_bytes()
        upstream[name] = checked(data, digest, path).splitlines(keepends=True)

    hashes = checked((ROOT / "lean.sha256").read_bytes(),
                     "9e64df3a6c6e59c613add9aa7ee423ceeed3ec63e49688218ff61ce8c8fb0be3",
                     "lean.sha256")
    expected = manifest(hashes, "lean")
    used, modules = set(), {}
    for path in sorted((ROOT / "lean").iterdir()):
        m = re.fullmatch(r"([A-Za-z][A-Za-z0-9_]*)\.lean(?:\.in)?", path.name)
        need(m and m[1] in expected and m[1] not in modules and path.is_file(),
             f"Unexpected or duplicate source: {path.name}")
        modules[m[1]] = checked(expand(path, upstream, used), expected[m[1]], path.name)
    need(modules.keys() == expected.keys(), f"Missing modules: {expected.keys() - modules.keys()}")
    need(used == pins.keys(), f"Unused upstream files: {pins.keys() - used}")

    out.mkdir()
    (out / "lean").mkdir()
    for name, data in modules.items():
        (out / "lean" / (name + ".lean")).write_bytes(data)
    (out / "lean.sha256").write_bytes(hashes)
    for file in ("build.py", "modules.txt", "lean-toolchain", "README.md", "PROOF.md", "verify.py", "contest.py",
                 "verify.sh", "loader-397.blc", "loader-397.lam"):
        (out / file).write_bytes((ROOT / file).read_bytes())
    (out / "verify.sh").chmod(0o755)
    print(f"Verified {len(pins)} upstream files and restored {len(modules)} Lean modules in {out}")


if __name__ == "__main__":
    need(len(sys.argv) == 3, "Usage: python3 -IBS restore.py UPSTREAM_DIR|--github NEW_DIR")
    try:
        restore(None if sys.argv[1] == "--github" else Path(sys.argv[1]), Path(sys.argv[2]))
    except (OSError, ValueError) as error:
        raise SystemExit(str(error))
