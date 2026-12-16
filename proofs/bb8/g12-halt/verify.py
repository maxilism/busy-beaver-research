# maxilism | CC BY 4.0
"""Reconstruct and check the eight-state lower bound using Coq 8.20.1."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import argparse
import os
import re
import subprocess
import tempfile
import time
import urllib.error
import urllib.request

HERE = Path(__file__).resolve().parent
RAW = "https://raw.githubusercontent.com/"
G12 = "jeff8765/busy-beaver/8061fb9ca7c7ac5968e122c34b5eebc597d36f0b/BB7/"
BUSYCOQ = "meithecatte/busycoq/bd2e36f6aa204eb011742d2ca6c8741102b2e59e/verify/"
NAMESPACES = ("BusyCoq", "BB7", "G12", "GCert")


def url(name):
    namespace, file = name.split("/")
    if namespace == "BusyCoq":
        return RAW + BUSYCOQ + file
    if namespace == "BB7":
        return RAW + G12 + "verify/" + file
    return RAW + G12 + "verify_g12/" + name


def fetch(item):
    name, expected = item
    for attempt in range(3):
        try:
            with urllib.request.urlopen(url(name), timeout=30) as response:
                data = response.read(4_000_000)
            break
        except (urllib.error.URLError, TimeoutError):
            if attempt == 2:
                raise
            time.sleep(2 ** attempt)
    if sha256(data).hexdigest() != expected:
        raise ValueError(f"Unexpected upstream file at {url(name)}")
    return name, data.decode("utf-8").splitlines(keepends=True)


def sections():
    """Read the source order and the hashes of the external inputs."""
    proof = (HERE / "Proof.v.in").read_text(encoding="utf-8").split("\n", 1)[1]
    route = (HERE / "Route.v").read_text(encoding="utf-8").split("\n", 1)[1]
    route = re.sub(r"^\(\* @@ (.+) \*\)$", r"@@ \1", route, flags=re.M)
    files, pins = {}, {}
    for line in proof.replace("@route\n", route).splitlines(keepends=True):
        if line.startswith("@@ "):
            _, name, *pin = line.split()
            if not re.fullmatch(r"(BusyCoq|BB7|G12|GCert)/\w+\.v", name) or name in files:
                raise ValueError(f"Invalid or repeated module {name}")
            if pin:
                pins[name], = pin
            files[name] = []
        else:
            files[name].append(line)
    files["G12/BB8.v"] = [(HERE / "BB8.v").read_text(encoding="utf-8")]
    if len(files) != 96 or len(pins) != 75:
        raise ValueError("Incomplete proof or upstream dependency list")
    return files, pins


def expand(line, originals):
    """Use a closed range of source lines, optionally renaming identifiers."""
    if not line.startswith("@use "):
        return line
    _, name, first, last, *changes = line.split()
    start, stop = int(first), int(last)
    source = originals[name]
    if not 1 <= start <= stop <= len(source):
        raise ValueError(line)
    text = "".join(source[start - 1:stop])
    if not changes:
        return text
    names = dict(pair.split("=") for pair in changes)
    return re.sub(r"\b\w+\b", lambda m: names.get(m[0], m[0]), text)


def check_table():
    statement = (HERE / "BB8.v").read_text(encoding="utf-8")
    readme = (HERE / "README.md").read_text(encoding="utf-8")
    table, = re.findall(r'run_Z "([^"]+)"', statement)
    rows = table.split("_")
    if len(rows) != 8 or any(not re.fullmatch(r"([01][LR][A-HZ]){2}", row) for row in rows):
        raise ValueError("Expected a complete eight-state binary table")
    if table.count("Z") != 1 or rows[7][:3] != "1RZ" or rows[0][:3] != "1RB":
        raise ValueError("Unexpected initial or halting transition")
    if readme.split("```text\n")[1].split("\n```")[0] != table:
        raise ValueError("The README and bb8_bound tables differ")
    return table


def prepare(work):
    check_table()
    files, pins = sections()
    print(f"Fetching and hashing {len(pins)} pinned sources", flush=True)
    with ThreadPoolExecutor(max_workers=4) as pool:
        originals = dict(pool.map(fetch, pins.items()))
    for name, body in files.items():
        output = work / name
        output.parent.mkdir(exist_ok=True)
        if body:
            text = "".join(expand(line, originals) for line in body)
        else:
            text = "".join(originals[name])
        output.write_bytes(text.encode("utf-8"))
    return list(files)


def check(work):
    version = subprocess.check_output(["coqc", "--version"], text=True)
    if not re.search(r"\bversion 8\.20\.1\b", version):
        raise SystemExit("Use Coq 8.20.1")
    os.environ.pop("COQPATH", None)
    modules = prepare(work)
    flags = [arg for name in NAMESPACES for arg in ("-Q", name, name)]
    reports = {"G12/TapeCheck8.v", "G12/CounterCheck8.v", "G12/BB8.v"}
    for i, name in enumerate(modules, 1):
        print(f"[{i}/{len(modules)}] {name}", flush=True)
        result = subprocess.run(["coqc", "-q", *flags, name], cwd=work, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode or name in reports:
            print(result.stdout, flush=True)
        result.check_returncode()
        if name in reports:
            lines = result.stdout.splitlines()
            if name == "G12/BB8.v":
                if "bb8_bound" not in lines or f'run_Z "{check_table()}"' not in result.stdout:
                    raise SystemExit("Expected the literal machine in bb8_bound")
            if lines.count("Closed under the global context") != 1 or "Axioms:" in lines:
                raise SystemExit(f"Check the assumptions for {name}")
    print("Checking G12.BB8 and its dependencies with coqchk", flush=True)
    subprocess.run(["coqchk", "-bytecode-compiler", "yes", "-silent", *flags, "G12.BB8"],
                   cwd=work, check=True)
    print("Verified bb8_bound with coqchk.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prepare", type=Path, metavar="DIR",
                        help="write the Coq sources to a new directory for inspection and stop")
    args = parser.parse_args()
    if args.prepare:
        args.prepare.mkdir()
        modules = prepare(args.prepare)
        print(f"Wrote {len(modules)} sources. No proofs checked.")
    else:
        with tempfile.TemporaryDirectory() as tmp:
            check(Path(tmp))


if __name__ == "__main__":
    main()
