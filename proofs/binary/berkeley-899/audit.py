"""Run the offline physical, axiom, finite-witness and historical checks."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--quick", action="store_true", help="omit the long physical replay (default)")
    mode.add_argument("--full", action="store_true", help="also replay the physical table from blank")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    for line in (root / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split("  ", 1)
        if sha256((root / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"SHA-256 mismatch for {name}")
    checks = [
        (root / "verify.py", ["--full" if args.full else "--quick"]),
        (root / "evidence" / "finite-witness" / "check.py", []),
        (root / "evidence" / "historical" / "comparison.py", []),
    ]
    for script, options in checks:
        subprocess.run([sys.executable, "-IB", str(script), *options], check=True)


if __name__ == "__main__":
    main()
