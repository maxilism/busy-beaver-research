# Copyright 2026 maxilism
# SPDX-License-Identifier: CC-BY-4.0

"""Replay the M8 runtime corollary using local, pinned Git checkouts."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

KETCHERSID = "b272f40957556e4f201038e18ba1aa89650bc447"
BUSYCOQ = "bd2e36f6aa204eb011742d2ca6c8741102b2e59e"
KIT = Path(__file__).resolve().parent
C04 = {"lib": "BB8", "dev": "Dev", "k31": "K31", "score": "Score", "fgh": "Fgh"}
PROOFS = {
    "Density": ["C04Density", "M8Density"],
    "TimeCount": ["M8StreamCount", "M8ReachedTime"],
    "Margin": ["RuntimeMargin"],
}


def stage_checkout(repo, commit, mappings):
    """Stage .v files from the pinned Git tree, regardless of working-tree edits."""
    git = ["git", "-C", repo]
    head = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
    if head != commit:
        raise SystemExit(f"{repo}: expected HEAD {commit}, got {head}")
    for source_dir, dest in mappings:
        Path(dest).mkdir(parents=True)
        tree = subprocess.check_output([*git, "ls-tree", f"{commit}:{source_dir}"], text=True)
        for line in tree.splitlines():
            entry, name = line.split("\t", 1)
            if name.endswith(".v"):
                blob = subprocess.check_output([*git, "cat-file", "blob", entry.split()[2]])
                (Path(dest) / name).write_bytes(blob)
    print(f"Staged Git sources from {commit}", flush=True)


def coqc(options, flags, source, capture=False):
    args = ["coqc", "-q", *options, *flags, str(source)]
    print("coqc", *options, source, flush=True)
    result = subprocess.run(args, check=True, stdout=subprocess.PIPE if capture else None, text=True)
    if capture:
        print(result.stdout, end="", flush=True)
    return result.stdout


def import_object(source, cached_source, suffix):
    if cached_source.read_bytes() != source.read_bytes():
        raise SystemExit(f"Object companion source differs from the pin: {cached_source}")
    obj = cached_source.with_suffix(suffix)
    if not obj.is_file() or not obj.stat().st_size:
        raise SystemExit(f"Expected a nonempty {suffix} file: {obj}")
    shutil.copyfile(obj, source.with_suffix(suffix))


def replay(args):
    version = subprocess.check_output(["coqc", "-print-version"], text=True).strip()
    print(f"Coq and OCaml versions: {version}", flush=True)
    if version.split()[0] != "8.20.1":
        raise SystemExit("This replay uses Coq 8.20.1.")
    stage_checkout(args.busycoq, BUSYCOQ, [("verify", "BusyCoq")])
    c04_dirs = [(f"BB9/verify_c04/{d}", f"C04/{d}") for d in C04]
    stage_checkout(args.ketchersid, KETCHERSID, [("BB8/verify_m8", "M8"), *c04_dirs])
    checkout_dirs = {"BusyCoq": args.busycoq / "verify", "M8": args.ketchersid / "BB8/verify_m8",
                     "C04": args.ketchersid / "BB9/verify_c04"}
    paths = {"BusyCoq": "BusyCoq", "M8": "M8", **{f"C04/{d}": name for d, name in C04.items()}}
    new_sources = []
    for library, modules in PROOFS.items():
        Path(library).mkdir()
        paths[library] = library
        for module in modules:
            v = Path(library) / (module + ".v")
            shutil.copyfile(KIT / v.name, v)
            new_sources.append(v)
            print(f"{hashlib.sha256(v.read_bytes()).hexdigest()}  {v}", flush=True)
    flags = [arg for path, library in paths.items() for arg in ("-Q", path, library)]
    order = subprocess.check_output(["coqdep", *flags, "-sort", *new_sources], text=True)
    sources = list(map(Path, order.split()))
    if not set(new_sources).issubset(sources):
        raise SystemExit("coqdep omitted a kit module")
    staged = args.mode == "interfaces"
    for source in sources:
        if source not in new_sources and args.interfaces_from is not None:
            import_object(source, args.interfaces_from / source, ".vos" if staged else ".vo")
        elif source not in new_sources and args.mode == "objects":
            cached_source = checkout_dirs[source.parts[0]].joinpath(*source.parts[1:])
            import_object(source, cached_source, ".vo")
        elif staged:
            coqc(["-vos"], flags, source)
            if source in new_sources:
                coqc(["-vok"], flags, source)
        else:
            coqc([], flags, source)
    print(f"{len(sources) - len(new_sources)} upstream modules; {len(new_sources)} kit modules", flush=True)
    theorems = ["M8ReachedTime.m8_reached_time", "M8ReachedTime.m8_time_upper"]
    probe = ["From TimeCount Require M8ReachedTime."] + [f"Check {thm}." for thm in theorems]
    if not staged:
        probe += [f"Print Assumptions {thm}." for thm in theorems]
    Path("Audit.v").write_text("\n".join(probe) + "\n")
    output = coqc(["-vok"] if staged else [], flags, "Audit.v", capture=True)
    if not staged:
        if output.splitlines().count("Closed under the global context") != len(theorems):
            raise SystemExit("Linked theorem assumption audit did not close")
        print(f"PASS ({args.mode}): ordinary kit .vo files and linked theorem assumption audit.")
    else:
        print("PASS: all kit proof bodies checked against upstream .vos interfaces.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["interfaces", "full", "objects"])
    parser.add_argument("--ketchersid", required=True, type=Path)
    parser.add_argument("--busycoq", required=True, type=Path)
    parser.add_argument("--interfaces-from", type=Path,
                        help="reuse a cache laid out as BusyCoq/, C04/ and M8/ (see README)")
    args = parser.parse_args()
    args.ketchersid = args.ketchersid.resolve()
    args.busycoq = args.busycoq.resolve()
    if args.interfaces_from is not None:
        if args.mode == "full":
            parser.error("full mode rebuilds upstream proofs and cannot take --interfaces-from")
        args.interfaces_from = args.interfaces_from.resolve()
    # Only the supplied snapshots, installed standard library and plugins are inputs.
    os.environ["GIT_NO_LAZY_FETCH"] = "1"
    os.environ["GIT_NO_REPLACE_OBJECTS"] = "1"
    os.environ.pop("COQPATH", None)
    previous = Path.cwd()
    with tempfile.TemporaryDirectory(prefix="m8-runtime-") as build:
        print(f"Temporary build: {build}", flush=True)
        os.chdir(build)
        try:
            replay(args)
        finally:
            os.chdir(previous)


if __name__ == "__main__":
    main()
