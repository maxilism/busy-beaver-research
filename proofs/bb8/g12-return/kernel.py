# maxilism | CC BY 4.0
"""Compile and check the blank-tape proof with Coq 8.20.1."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path
import os
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
SPACES = ("BusyCoq", "BB7", "G12", "GCert", "Branch", "Residue", "Physical")
FLAGS = [arg for ns in SPACES for arg in ("-Q", ns, ns)]
REPORTS = {"Branch/Tape.v": 2, "Branch/Pulses.v": 13, "Branch/Bound.v": 2,
           "Physical/Halt.v": 5, "Physical/Score.v": 2}
TARGET = "Physical/Score.v"


def stage(work, table, expand):
    """Use only the pinned inputs for line ranges in the local templates."""
    upstream = {p.relative_to(work).as_posix(): p.read_text(encoding="utf-8").splitlines(True)
                for p in work.glob("*/*.v")}
    (work / "Branch").mkdir()
    for name in ("Tape.v", "Pulses.v", "Bound.v"):
        shutil.copyfile(HERE / name, work / "Branch" / name)
    for group in ("Physical", "Residue"):
        (work / group).mkdir()
        for path in sorted((HERE / "rocq" / group).iterdir()):
            if not re.fullmatch(r"\w+\.v(?:\.in)?", path.name):
                continue
            dest = work / group / path.name.removesuffix(".in")
            lines = path.read_text(encoding="utf-8").splitlines(True)
            with dest.open("x", encoding="utf-8") as out:
                out.writelines(expand(line, upstream) if path.suffix == ".in" else line
                               for line in lines)
    source = (work / "Branch/Tape.v").read_text(encoding="utf-8")
    literal, = re.findall(r'Definition table1RB :=\s*"([01LR_A-HZ]+)"%string\.', source)
    if literal != table:
        raise ValueError("Tape.v and the machine table differ")


def dependencies(work, env):
    files = {f.relative_to(work).as_posix() for f in work.glob("*/*.v")}
    text = subprocess.check_output(["coqdep", *FLAGS, *sorted(files)],
                                   cwd=work, env=env, text=True)
    graph = {}
    for line in text.splitlines():
        targets, _, inputs = line.partition(":")
        name = targets.split()[0]
        if name.endswith(".vo"):
            graph[name[:-1]] = {x[:-1] for x in inputs.split() if x.endswith(".vo")}
    used = set()
    pending = [TARGET]
    while pending:
        name = pending.pop()
        if name not in used:
            used.add(name)
            pending.extend(graph[name])
    if used != files or not REPORTS.keys() <= used:
        raise ValueError(f"Check the import closure of {TARGET}: {sorted(files ^ used)}")
    return graph


def check(work, table, expand, jobs):
    env = os.environ.copy()
    env.pop("COQPATH", None)
    version = subprocess.check_output(["coqc", "--version"], env=env, text=True)
    if not re.search(r"\bversion 8\.20\.1\b", version):
        raise SystemExit("Use Coq 8.20.1")
    stage(work, table, expand)
    graph = dependencies(work, env)

    def compile_source(name):
        result = subprocess.run(["coqc", "-q", *FLAGS, name], cwd=work, env=env,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode or name in REPORTS:
            print(result.stdout, flush=True)
        result.check_returncode()
        if name in REPORTS:
            lines = result.stdout.splitlines()
            if lines.count("Closed under the global context") != REPORTS[name] or "Axioms:" in lines:
                raise ValueError(f"Unexpected assumptions in {name}")
            if name == TARGET and ("score_bound" not in lines or f'"{table}"' not in result.stdout):
                raise ValueError("Expected score_bound for the literal machine")

    def recheck(name):
        # Every local import gets its own kernel check, including the prepared sources.
        module = name[:-2].replace("/", ".")
        subprocess.run(["coqchk", "-silent", "-bytecode-compiler", "yes", *FLAGS,
                        "-norec", module], cwd=work, env=env, check=True)

    order = TopologicalSorter(graph)
    order.prepare()
    tasks = {}
    checked = 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while order.is_active() or tasks:
            for name in order.get_ready():
                tasks[pool.submit(compile_source, name)] = (name, False)
            for task in wait(tasks, return_when=FIRST_COMPLETED).done:
                name, replay = tasks.pop(task)
                task.result()
                if replay:
                    checked += 1
                    print(f"[{checked}/{len(graph)}] Checked {name}", flush=True)
                else:
                    order.done(name)
                    tasks[pool.submit(recheck, name)] = (name, True)
    print("Verified the blank-tape halt and score bound.")
