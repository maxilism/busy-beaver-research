# maxilism | CC BY 4.0
"""Reconstruct the Lean modules from the December 31 B33b archive."""

from hashlib import sha256
from io import BytesIO
from pathlib import Path
import re
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
ARCHIVE = "292cb400c087c97e2b2d81e732b6ee13ba45c8c16a4b98de1d34fbdf9defdff2"
SOURCES = "20a1eff5090c48fb6a296e53c7de222f5de61e166eeab8b080f4b692dd35853c"
BASES = {
    "BudSquare": "BitLift",
    "BudDecode33b": "Decode33b", "BudSelect33b": "Select33b",
    "BudHeat33b": "Heat33b", "BudTherm33b": "Therm33b",
}


def base(archive, name):
    def read(module):
        path = f"busy-beaver-20261231/Proof/{module}.lean"
        return archive.read(path).decode("utf-8").replace("\r\n", "\n")

    if name == "Board33b":
        # The tape, movement and scoring lemmas are independent of B33b's table.
        board = read("Absolute33b").splitlines(keepends=True)
        sections = [(133, 162), (173, 211), (345, 368), (385, 404), (414, 439),
                    (508, 565), (711, 721), (796, 808)]
        tape = "".join("".join(board[a-1:b]) for a, b in sections)
        names = "".join(read("Feed33b").splitlines(keepends=True)[79:114])
        return "import BinaryWords\n" + tape + names + "end SafeL.HotB.Transfer33b\n"

    text = read(BASES.get(name, name))
    if name.startswith("Bud") and name.endswith("33b"):
        text = text.replace("SafeL.HotB", "SafeL.Bud")
        text = re.sub(r"import ((?:Therm|Select|Decode)33b)", r"import Bud\1", text)
    if name == "B33Path":
        initial = read("BitUnified").splitlines(keepends=True)[33:35]
        lines = text.splitlines(keepends=True)
        lines[56:57] = [initial[0].replace("have c", "have q"), initial[1].replace("at c", "at q")]
        text = "".join(lines)
    return re.sub(r"^import (Init|Lean|Std)\n", "", text)


def apply(lines, edits):
    # diff -n uses line numbers in the original file. Each insertion carries its length.
    offset = 0
    commands = iter(edits)
    for item in commands:
        line, count = map(int, item[1:].split())
        i = line + offset
        if item.startswith("d"):
            del lines[i-1:i-1+count]
            offset -= count
        elif item.startswith("a"):
            try:
                lines[i:i] = [next(commands) for _ in range(count)]
            except StopIteration:
                raise ValueError("Truncated line edit") from None
            offset += count
        else:
            raise ValueError("Invalid line edit")
    return "".join(lines)


def restore(archive, src):
    data = archive.read_bytes()
    if sha256(data).hexdigest() != ARCHIVE:
        raise ValueError("Expected busy-beaver-20261231.zip from ctpoyo")
    changes = {}
    for line in (ROOT / "changes").read_text(encoding="utf-8").splitlines(keepends=True):
        if line.startswith("@ "):
            name = line.strip()[2:]
            if name in changes:
                raise ValueError(f"Repeated edits for {name}")
            changes[name] = []
        elif changes:
            changes[name].append(line)
        else:
            raise ValueError("Missing module name in changes")

    pending = {"NewJoin"}
    modules = {}
    with ZipFile(BytesIO(data)) as upstream:
        while pending:
            name = pending.pop()
            path = ROOT / "source" / f"{name}.lean"
            if path.is_file():
                text = path.read_text(encoding="utf-8")
            else:
                lines = base(upstream, name).splitlines(keepends=True)
                text = apply(lines, changes.pop(name, ()))
            modules[name] = text.encode("utf-8")
            imports = re.findall(r"^import (\w+)", text, re.M)
            pending.update(set(imports) - modules.keys())

    digest = sha256()
    for name, data in sorted(modules.items()):
        digest.update(f"{name} {sha256(data).hexdigest()}\n".encode())
    if changes or digest.hexdigest() != SOURCES:
        raise ValueError("Restored proof sources differ from the reviewed modules")
    for name, data in modules.items():
        (src / f"{name}.lean").write_bytes(data)
