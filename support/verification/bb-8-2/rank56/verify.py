# Copyright 2026 maxilism
# SPDX-License-Identifier: CC-BY-4.0

"""Build the BB(8) proof from source with the local Lean toolchain."""
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

SOURCE = Path(__file__).resolve().parent / "lean"
MODULE = re.compile(r"[A-Za-z][A-Za-z0-9_]*")
SYSTEM = {"Init", "Lean", "Std"}


def dependencies(target):
    ordered = []
    visiting = set()
    complete = set()

    def visit(name):
        if name in complete or name.split(".")[0] in SYSTEM:
            return
        if name in visiting:
            raise ValueError(f"Cyclic Lean import at {name}")
        if MODULE.fullmatch(name) is None:
            raise ValueError(f"Unexpected local module name {name}")
        visiting.add(name)
        path = SOURCE / f"{name}.lean"
        for line in path.read_text().splitlines():
            words = line.split("--", 1)[0].strip().split()
            if words[:1] == ["import"]:
                for dependency in words[1:]:
                    visit(dependency)
        visiting.remove(name)
        complete.add(name)
        ordered.append(name)

    visit(target)
    return ordered


def main():
    target = sys.argv[1] if len(sys.argv) == 2 else "Main"
    modules = dependencies(target)
    subprocess.run(["lean", "--version"], check=True)
    if "Seed56" in modules:
        generated = subprocess.check_output(
            [sys.executable, "-B", str(SOURCE / "generate_seed.py")], cwd=SOURCE
        )
        if generated != (SOURCE / "Seed56.lean").read_bytes():
            raise SystemExit("The generated checkpoint source differs from Seed56.lean")
    with TemporaryDirectory(prefix="bb8-rank56-") as directory:
        environment = dict(os.environ, LEAN_PATH=directory)
        for name in modules:
            print(f"Checking {name}", flush=True)
            output = subprocess.run(
                ["lean", "-j", "2", "-s", "65536", "-o",
                 str(Path(directory) / f"{name}.olean"), f"{name}.lean"],
                cwd=SOURCE, env=environment, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, text=True, check=False,
            )
            print(output.stdout, end="", flush=True)
            if output.returncode:
                raise SystemExit(output.returncode)
            if "sorryAx" in output.stdout or "declaration uses 'sorry'" in output.stdout:
                raise SystemExit(f"Incomplete proof in {name}")
    print(f"Verified {target} from {len(modules)} source modules.")


if __name__ == "__main__":
    main()
