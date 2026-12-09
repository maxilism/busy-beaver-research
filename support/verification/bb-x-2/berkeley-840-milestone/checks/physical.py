# maxilism | CC BY 4.0
"""Build expected words mathematically, then run the physical table independently from blank."""
from hashlib import sha256
from pathlib import Path
import os
import subprocess
import tempfile
from reader_base import cells, contract


def expected(initial):
    for index in range(133):
        if index:
            initial = contract(initial)
        yield cells(initial)


def run(rows, initial):
    source = Path(__file__).with_name("replay.cpp")
    with tempfile.TemporaryDirectory(prefix="berkeley-840-") as t:
        exe = Path(t) / "replay"
        subprocess.run(
            [os.environ.get("CXX", "c++"), "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror", str(source), "-o", str(exe)],
            check=True,
        )
        tags = []
        with tempfile.TemporaryFile(mode="w+") as stream:
            print(len(rows), 795, 768, 830, 133, file=stream)
            for row in rows:
                for bit, d, q in row:
                    print(bit, 1 if d == "R" else -1, -1 if q == "Z" else q, file=stream)
            for w in expected(initial):
                print(w, file=stream)
                tags.append(sha256(w.encode("ascii")).hexdigest())
            stream.seek(0)
            lines = subprocess.check_output([exe], stdin=stream, text=True).splitlines()
    assert len(lines) == 133
    result = []
    for line, tag in zip(lines, tags):
        index, moves, st, head, size, ones = map(int, line.split())
        assert index == len(result) and st == 795
        result.append(dict(checkpoint=index, moves=moves, state=st, head=head, cells=size, ones=ones, physical_sha256=tag))
    return result
