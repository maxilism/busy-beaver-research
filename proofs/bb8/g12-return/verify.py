# maxilism | CC BY 4.0
"""Check the finite parts of the eight-state return argument."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import argparse
import re
import sys
import tempfile
import time
import urllib.error
import urllib.request

HERE = Path(__file__).resolve().parent
RAW = "https://raw.githubusercontent.com/"
G12 = "jeff8765/busy-beaver/8061fb9ca7c7ac5968e122c34b5eebc597d36f0b/BB7/"
BUSYCOQ = "meithecatte/busycoq/bd2e36f6aa204eb011742d2ca6c8741102b2e59e/verify/"
PRIOR = ("maxilism/busy-beaver-research/0f60de57bc420694ba8298fca1fd091290aa82d7/"
         "support/verification/bb-x-2/g12-8/Proof.v.in")
RECIPE = "e0e47bd83046021b63cb92c48d2c487de2feeefd2fa6704a79212429bbcf048d"
ROUTE = "G12/GRouteData.v"
ROUTE_HASH = "68bcb6f3e4b1beab26d55a7ac86fac0168aff31419aa2315eb21998fe8ab8dd2"


def read_source(location, expected):
    for attempt in range(3):
        try:
            with urllib.request.urlopen(RAW + location, timeout=30) as response:
                data = response.read(4_000_000)
            break
        except (urllib.error.URLError, TimeoutError):
            if attempt == 2:
                raise
            time.sleep(2 ** attempt)
    if sha256(data).hexdigest() != expected:
        raise ValueError(f"Unexpected SHA-256 for {location}")
    return data.decode("utf-8")


def fetch(item):
    name, expected = item
    namespace, file = name.split("/")
    if namespace == "BusyCoq":
        location = BUSYCOQ + file
    elif namespace == "BB7":
        location = G12 + "verify/" + file
    else:
        location = G12 + "verify_g12/" + name
    return name, read_source(location, expected).splitlines(keepends=True)


def expand(line, sources):
    """Expand a closed line range from an upstream proof, with optional renamings."""
    if not line.startswith("@use "):
        return line
    _, name, a, b, *changes = line.split()
    start, stop = int(a), int(b)
    if not 1 <= start <= stop <= len(sources[name]):
        raise ValueError(line)
    text = "".join(sources[name][start - 1:stop])
    if not changes:
        return text
    names = dict(pair.split("=") for pair in changes)
    return re.sub(r"\b\w+\b", lambda m: names.get(m[0], m[0]), text)


def prepare(work, formal):
    """Fetch just the route for Python, or the common proof through Driver0LC."""
    files, pins = {ROUTE: []}, {ROUTE: ROUTE_HASH}
    if formal:
        files, pins = {}, {}
        recipe = read_source(PRIOR, RECIPE).split("\n", 1)[1]
        for line in recipe.splitlines(keepends=True):
            if line == "@route\n":
                break
            if line.startswith("@@ "):
                _, name, *pin = line.split()
                if not re.fullmatch(r"(BusyCoq|BB7|G12|GCert)/\w+\.v", name) or name in files:
                    raise ValueError(f"Invalid module {name}")
                files[name] = []
                if pin:
                    pins[name], = pin
            else:
                files[name].append(line)
        if (len(files), len(pins), pins.get(ROUTE)) != (87, 75, ROUTE_HASH):
            raise ValueError("Unexpected source list")
    print(f"Fetching and checking {len(pins)} pinned source file(s)", flush=True)
    with ThreadPoolExecutor(max_workers=4) as pool:
        sources = dict(pool.map(fetch, pins.items()))
    for name, body in files.items():
        path = work / name
        path.parent.mkdir(exist_ok=True)
        content = "".join(expand(row, sources) for row in body) if body else "".join(sources[name])
        path.write_bytes(content.encode("utf-8"))
    route = work / ROUTE
    if sha256(route.read_bytes()).hexdigest() != ROUTE_HASH:
        raise ValueError("Unexpected route input")
    return route


def main():
    if not __debug__ or sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10 or later with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--coq", action="store_true", help="also check the blank-tape proof with Coq 8.20.1")
    parser.add_argument("-j", type=int, default=2, metavar="JOBS", help="parallel Coq jobs (default 2)")
    args = parser.parse_args()
    if args.j < 1:
        parser.error("JOBS must be positive")
    sys.path.insert(0, str(HERE))
    import joined
    import replay
    import phase
    readme = (HERE / 'README.md').read_text(encoding='utf-8')
    table, = re.findall(r'^```text\n([01LR_A-HZ]+)\n```$', readme, re.M)
    rows = table.split('_')
    if len(rows) != 8 or not all(re.fullmatch(r'([01][LR][A-HZ]){2}', row) for row in rows):
        raise ValueError("Expected an eight-state binary table")
    if table.count("Z") != 1 or rows[7][3:] != "1RZ" or rows[4][:3] != "1RB":
        raise ValueError("Unexpected halt or branch")
    if phase.table != table or replay.table != table:
        raise ValueError("The tape and counter tables must match the README")
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        route = prepare(work, args.coq)
        joined.run(route)
        print("Finite checks passed.", flush=True)
        if args.coq:
            import kernel
            kernel.check(work, table, expand, args.j)


if __name__ == "__main__":
    main()
