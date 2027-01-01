# maxilism | CC BY 4.0
"""Rebuild Thirteen.comparison from source with Lean 4.11.0."""
import argparse
import os
import re
import resource
import shutil
import subprocess
import sys
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
LIBRARY = {"Init"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BASIC = {"propext", "Quot.sound"}
EXPECTED = {
    "Tables": {"Thirteen.tables": set()},
    "ThirteenCore": {"Thirteen.checked": set(), "Thirteen.compatible": set(),
                     "Thirteen.lift": BASIC, "Thirteen.binary": BASIC},
    "ThirteenCold": {"Thirteen.startup": BASIC},
    "ThirteenFirst": {"Thirteen.first": ALLOWED, "Thirteen.legal": ALLOWED,
                      "Thirteen.widths": set()},
    "ThirteenSweep": {"Thirteen.sweep": BASIC},
    "ThirteenHot": {"Thirteen.hotRun": ALLOWED},
    "ThirteenJoin": {"Thirteen.complete": ALLOWED},
    "Clock": {"Clock.power": BASIC},
    "OddPrice": {"OddPrice.next": ALLOWED, "OddPrice.tall": ALLOWED},
    "Proof33b": {"SafeL.HotB.Transfer33b.halt33b": ALLOWED},
    "Comparison": {"Thirteen.comparison": ALLOWED},
}
REPORT = re.compile(
    r"^'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", re.M
)
FORBIDDEN = re.compile(
    r"\b(sorry|admit|axiom|unsafe|partial|native_decide|implemented_by|extern|"
    r"sorryAx|ofReduceBool|trustCompiler)\b"
)


def check_reports(name, output, count):
    reports = REPORT.findall(output)
    if len(reports) != count or "sorryAx" in output or "uses 'sorry'" in output:
        raise ValueError(f"{name}: check the axiom reports\n{output}")
    expected = EXPECTED.get(name, {})
    found = set()
    for theorem, names in reports:
        axioms = set(names.split(", ")) if names else set()
        if axioms - ALLOWED or axioms != expected.get(theorem, axioms):
            raise ValueError(f"Unexpected axioms for {theorem}: {names}")
        if theorem in expected:
            found.add(theorem)
            print(f"{theorem}  [{names}]", flush=True)
    if expected.keys() - found:
        raise ValueError(f"{name}: missing reports for {expected.keys() - found}")


def rebuild(args, lean, src, build):
    env = dict(HOME=str(build), LEAN_PATH=str(build), LANG="C.UTF-8", PATH=os.defpath)

    def run(*flags, env=env):
        result = subprocess.run([lean, *flags], cwd=build, env=env, encoding="utf-8",
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            raise ValueError(f"Lean failed ({result.returncode}) on {flags[-1]}\n{result.stdout}")
        return result.stdout.strip()

    version = run("--version")
    if not re.match(r"Lean \(version 4\.11\.0, .*, commit ec3042d94bd1[,)]", version):
        raise ValueError(f"Expected Lean 4.11.0 ec3042d94bd1, got {version}")
    print(version, flush=True)
    lib = Path(run("--print-prefix")) / "lib/lean"
    external = {lib / f"{name}.olean" for name in LIBRARY}
    counts = {}
    for path in sorted(src.glob("*.lean")):
        text = path.read_text(encoding="utf-8-sig")
        bad = FORBIDDEN.search(text)
        if bad or path.stem in LIBRARY:
            raise ValueError(f"{path.name}: forbidden {bad[0] if bad else 'library override'}")
        counts[path.stem] = text.count("#print axioms")
        shutil.copyfile(path, build / path.name)
    if len(counts) != 106 or not EXPECTED.keys() <= counts.keys():
        raise ValueError("Expected 106 Thirteen modules.")

    # Lean --deps resolves file names without opening objects. Keep the empty
    # names used for discovery separate from the actual compiler search path.
    graph = {}
    with TemporaryDirectory() as directory:
        index = Path(directory).resolve()
        local = {index / f"{name}.olean": name for name in counts}
        for path in local:
            path.touch()
        for name in counts:
            deps = run("--deps", f"{name}.lean", env=dict(env, LEAN_PATH=str(index)))
            paths = set(map(Path, deps.splitlines())) - external
            if paths - local.keys():
                raise ValueError(f"{name}: unexpected imports {paths - local.keys()}")
            graph[name] = {local[path] for path in paths}
    order = TopologicalSorter(graph)
    order.prepare()
    if graph.keys() - set().union(*graph.values()) != {"Comparison"}:
        raise ValueError("Comparison must import all other modules transitively")
    print("Comparison and its 105 dependencies are ready.", flush=True)
    if args.plan:
        return

    def compile_one(name):
        flags = ["-j1", "-s65536", "-M", "3072", "-DwarningAsError=true"]
        if name in {"Cap33b", "DReflect", "Orbit", "TowerSweep", "TowerZeroShift"}:
            flags.append("-Dlinter.unusedVariables=false")
        output = run(*flags, "-o", f"{name}.olean", f"{name}.lean")
        check_reports(name, output, counts[name])

    active = {}
    done = 0
    with ThreadPoolExecutor(args.j) as pool:
        while order.is_active():
            for name in order.get_ready():
                active[pool.submit(compile_one, name)] = name
            for job in wait(active, return_when=FIRST_COMPLETED).done:
                job.result()
                name = active.pop(job)
                order.done(name)
                done += 1
                print(f"{done}/{len(graph)} {name}", flush=True)
    print(f"Verified {done} modules and {sum(counts.values())} axiom reports.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True, help="local ZIP archive of the upstream proof")
    parser.add_argument("--lean", default=os.getenv("LEAN") or "lean", help="Lean 4.11.0 executable")
    parser.add_argument("-j", type=int, default=1, help="concurrent modules (default 1)")
    parser.add_argument("--plan", action="store_true", help="check sources and imports without compiling")
    args = parser.parse_args()
    if args.j < 1:
        parser.error("-j must be positive")
    executable = shutil.which(args.lean)
    if not executable:
        parser.error("Set LEAN or use --lean PATH to select Lean 4.11.0 ec3042d94bd1")
    # Resolve the toolchain before isolating HOME, including when lean is an elan proxy.
    prefix = subprocess.check_output([executable, "--print-prefix"], text=True).strip()
    lean = Path(prefix).resolve() / "bin/lean"
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    limit = 64 * 1024 * 1024
    if 0 < soft < limit and (hard == resource.RLIM_INFINITY or hard >= limit):
        resource.setrlimit(resource.RLIMIT_STACK, (limit, hard))
    sys.path.insert(0, str(ROOT))
    from restore import restore

    with TemporaryDirectory(prefix="thirteen-") as directory:
        build = Path(directory).resolve()
        src = build / "source"
        src.mkdir()
        restore(args.upstream, src)
        rebuild(args, lean, src, build)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
