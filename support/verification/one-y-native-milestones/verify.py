"""Verify file identities and exercise the finite native and radix-card comparisons."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def check_files():
    seen = set()
    for line in (HERE / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split("  ", 1)
        local = Path(name)
        if local.is_absolute() or ".." in local.parts or name in seen:
            raise ValueError("Invalid relative name in SHA256SUMS")
        if hashlib.sha256((HERE / local).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Incorrect SHA-256 for {name}")
        seen.add(name)
    print(f"{len(seen)} file hashes verified.", flush=True)


def run(name, *args):
    interpreter = ["node"] if name.endswith(".cjs") else [sys.executable, "-IB"]
    subprocess.run([*interpreter, str(HERE / name), *args], cwd=HERE, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="also exercise the larger finite suites")
    opts = parser.parse_args()
    check_files()
    run("components.py")
    run("examples/trace.cjs", "1", "2")
    run("cards/play.py", "0", "--turns", "4")
    run("cards/check.py")
    run("native/check.cjs")
    if opts.full:
        run("native/check-carry.cjs")
        run("native/check-forest.cjs")
        run("lift/check.cjs")
        run("lift/check-epsilon.cjs")
        run("higher/check.cjs")
        run("higher/check-paid-leaf.cjs")
        run("higher/check-clock.cjs")
        run("higher/check-relative.py")
        run("higher/check_game.py")
        run("forest-game/check.py")
        run("drawing/check.py")
