"""Read the original Lean component sources and optionally compile them with their pinned dependencies."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
ONE_Y = "03d794fc667b094a9d86a082beaf04c113cfd368"
LAVER = "99963e702ed4b898f28d936dbc9dcb78439af918"
TOOLCHAIN = "leanprover/lean4:v4.33.1"


def read_sources():
    digests = json.loads((HERE / "component-hashes.json").read_text())
    with ZipFile(HERE / "lean-components.zip") as data:
        if sorted(data.namelist()) != sorted(digests) or len(digests) != 24:
            raise ValueError("Incorrect component inventory")
        sources = {}
        for name, digest in digests.items():
            if not name.endswith(".lean") or not name[:-5].isidentifier():
                raise ValueError(f"Invalid component name {name!r}")
            blob = data.read(name)
            if hashlib.sha256(blob).hexdigest() != digest:
                raise ValueError(f"Incorrect source hash for {name}")
            sources[name[:-5]] = blob
    return sources


def dependencies(sources):
    local = {}
    external = set()
    for module, source in sources.items():
        imports = set()
        for line in source.decode().splitlines():
            if line.startswith("import "):
                imports.update(line.split("--", 1)[0].split()[1:])
        local[module] = imports.intersection(sources)
        external.update(imports.difference(sources))
    return local, external


def check_revision(repo, expected):
    actual = subprocess.check_output(["git", "-C", repo, "rev-parse", "HEAD"], text=True).strip()
    if expected != actual:
        raise ValueError(f"Expected {repo.name} at {expected}, found {actual}")
    subprocess.run(["git", "-C", repo, "diff", "--quiet", "HEAD", "--"], check=True)


def build(sources, one_y, laver):
    from graphlib import TopologicalSorter

    check_revision(one_y, ONE_Y)
    check_revision(laver, LAVER)
    base_environment = dict(os.environ, LEAN_NUM_THREADS="1")
    for var in ("LEAN_PATH", "LEAN_SRC_PATH"):
        base_environment.pop(var, None)
    lean = ["elan", "run", TOOLCHAIN, "lean", "-j1", "-DwarningAsError=true"]
    lake = ["elan", "run", TOOLCHAIN, "lake"]
    core = one_y / "formalization"
    concrete = core / "Concrete"
    atlas = laver / "laver_table_lower_bounds" / "lean"
    local, upstream = dependencies(sources)
    targets = {core: [], concrete: [], atlas: []}
    for module in sorted(upstream):
        if module == "Std":
            continue
        if module.startswith(("ZeroY.", "OneY.")):
            pkg = core
        elif module.startswith("OneYTruth."):
            pkg = concrete
        elif module.startswith("LaverLowerBounds."):
            pkg = atlas
        else:
            raise ValueError(f"Unexpected upstream import {module}")
        targets[pkg].append(f"+{module}:olean")
    for package, modules in targets.items():
        subprocess.run(lake + ["--quiet", "--keep-toolchain", "--no-cache", "build", *modules],
                       cwd=package, env=base_environment, check=True)
    search = []
    for package in (concrete, atlas):
        paths = subprocess.check_output(lake + ["env", "printenv", "LEAN_PATH"], cwd=package,
                                        env=base_environment, text=True).strip()
        search.extend(str((package / p).resolve()) for p in paths.split(os.pathsep) if p)
    with TemporaryDirectory(prefix="one-y-lean-") as name:
        directory = Path(name)
        environment = dict(base_environment, LEAN_PATH=os.pathsep.join([name, *search]))
        order = list(TopologicalSorter(local).static_order())
        for module in order:
            (directory / (module + ".lean")).write_bytes(sources[module])
            subprocess.run(lean + ["-o", module + ".olean", module + ".lean"],
                           cwd=directory, env=environment, check=True)
        audit = ["import Lean", "import Lean.Util.CollectAxioms", *["import " + m for m in order],
                 "open Lean in", "run_cmd do", "  let env ← getEnv",
                 "  let modules : List Name := [" + ", ".join("`" + m for m in order) + "]",
                 "  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]",
                 "  let mut count : Nat := 0", "  for m in modules do",
                 '    let some idx := env.getModuleIdx? m | throwError "missing {m}"',
                 "    for n in env.header.moduleData[idx]!.constNames do",
                 "      let ax ← collectAxioms n", "      unless ax.all (fun a => allowed.contains a) do",
                 '        throwError "{n} depends on {ax}"', "      count := count + 1",
                 '  logInfo m!"Checked {count} declarations in {modules.length} local modules."']
        (directory / "CheckAxioms.lean").write_text("\n".join(audit) + "\n")
        subprocess.run(lean + ["CheckAxioms.lean"], cwd=directory, env=environment, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", nargs=2, metavar=("ONE_Y_CHECKOUT", "LAVER_CHECKOUT"), type=Path)
    args = parser.parse_args()
    sources = read_sources()
    dependencies(sources)
    print(f"{len(sources)} Lean component source hashes verified.", flush=True)
    if args.build:
        build(sources, *(p.resolve() for p in args.build))
