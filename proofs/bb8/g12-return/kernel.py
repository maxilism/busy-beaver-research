# maxilism | CC BY 4.0
"""Check the conditional bound with Coq 8.20.1 and the prepared G12 sources."""
from pathlib import Path
import os
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
SPACES = ("BusyCoq", "BB7", "G12", "GCert", "Branch")
REPORTS = {"Branch/Tape.v": 2, "Branch/Pulses.v": 13, "Branch/Bound.v": 2}


def check(work, table=None):
    """Compile the import closure in a fresh prepared directory and check its objects."""
    work = Path(work)
    version = subprocess.check_output(["coqc", "--version"], text=True)
    if not re.search(r"\bversion 8\.20\.1\b", version):
        raise SystemExit("Use Coq 8.20.1")
    env = os.environ.copy()
    env.pop("COQPATH", None)
    (work / "Branch").mkdir()
    for name in REPORTS:
        shutil.copyfile(HERE / Path(name).name, work / name)
    source = (work / "Branch/Tape.v").read_text(encoding="utf-8")
    literal, = re.findall(r'Definition table1RB :=\s*"([01LR_A-HZ]+)"%string\.', source)
    if table is not None and literal != table:
        raise ValueError("Tape.v and the machine table differ")

    flags = [arg for ns in SPACES for arg in ("-Q", ns, ns)]
    order = subprocess.check_output(
        ["coqdep", *flags, "-sort", "Branch/Bound.v"], cwd=work, env=env, text=True
    ).split()
    if not REPORTS.keys() <= set(order) or order[-1] != "Branch/Bound.v":
        raise ValueError("Incomplete dependency list")
    for i, name in enumerate(order, 1):
        print(f"[{i}/{len(order)}] {name}", flush=True)
        result = subprocess.run(
            ["coqc", "-q", *flags, name], cwd=work, env=env, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT
        )
        if result.returncode or name in REPORTS:
            print(result.stdout, flush=True)
        result.check_returncode()
        if name in REPORTS:
            lines = result.stdout.splitlines()
            if lines.count("Closed under the global context") != REPORTS[name] or "Axioms:" in lines:
                raise ValueError(f"Unexpected assumptions in {name}")
            if name == "Branch/Bound.v":
                if "conditional_bound" not in lines or f'"{literal}"' not in result.stdout:
                    raise ValueError("Expected the literal table and conditional_bound")

    print("Checking Branch.Bound and all imports with coqchk", flush=True)
    subprocess.run(
        ["coqchk", "-bytecode-compiler", "yes", "-silent", *flags, "Branch.Bound"],
        cwd=work, env=env, check=True
    )
    print("Verified the implication from middle_segment to the blank-tape bound.")
