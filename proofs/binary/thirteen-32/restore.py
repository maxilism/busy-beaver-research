# maxilism | CC BY 4.0
"""Reconstruct the Lean sources for the Thirteen comparison."""

from hashlib import sha256
from io import BytesIO
from pathlib import Path
import re
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
ARCHIVE = "292cb400c087c97e2b2d81e732b6ee13ba45c8c16a4b98de1d34fbdf9defdff2"
SOURCES = "9fb71940b422cbf1fdd3ef6ca0ea1275d674c5bdb1eab87f60ab63ed97c279f7"


def upstream(archive, name):
    def read(module):
        path = f"busy-beaver-20261231/Proof/{module}.lean"
        return archive.read(path).decode("utf-8").replace("\r\n", "\n")

    text = read(name)
    if name == "B33Path":
        # Inline Fixed.initial from BitUnified to avoid unrelated growth hierarchies.
        initial = read("BitUnified").splitlines(keepends=True)[33:35]
        lines = text.splitlines(keepends=True)
        lines[56:57] = [initial[0].replace("have c", "have q"), initial[1].replace("at c", "at q")]
        lines[1:4] = ["import GateRaw\n", "import GateAdjacent\n"]
        text = "".join(lines)
    if name == "B33Price":
        # Only terminal uniqueness and the height-ten trace are needed.
        text = ("import B33Path\n\nnamespace B33Price\n"
                "open TLM TLM.Mirror TLM.Guard TLM.Link.Triad BEntry F17.Gate F17.Track SinglePath\n"
                "set_option autoImplicit false\n" +
                text[text.index("private theorem ends"):text.index("def mass")] +
                "end B33Price\n")
    return re.sub(r"^import (Init|Lean|Std)\n", "", text)


def table_checks(archive):
    current = (ROOT / "Thirteen.tm").read_text(encoding="ascii").strip()
    previous = archive.read("busy-beaver-20261231/Machines/B33b-compact.tm").decode("ascii").strip()
    for value in (current, previous):
        if not re.fullmatch(r"[01A-Za-z_]+", value):
            raise ValueError("Invalid machine text")
    return f"""import ThirteenCore

namespace Thirteen
open SafeL.HotB.Transfer33b (physicalLong)
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

theorem tables :
    render physical 32 = "{current}" ∧
    render physicalLong 33 = "{previous}" ∧
    physical 32 0 = none ∧ physical 32 1 = none ∧
    physicalLong 33 0 = none ∧ physicalLong 33 1 = none := by decide

#print axioms tables
end Thirteen
"""


def sources(archive):
    data = archive.read_bytes()
    if sha256(data).hexdigest() != ARCHIVE:
        raise ValueError("Expected busy-beaver-20261231.zip from ctpoyo")
    pending = {"Comparison"}
    modules = {}
    with ZipFile(BytesIO(data)) as original:
        while pending:
            name = pending.pop()
            path = ROOT / "source" / f"{name}.lean"
            if name == "Tables":
                text = table_checks(original)
            elif path.is_file():
                text = path.read_text(encoding="utf-8")
            else:
                text = upstream(original, name)
            modules[name] = text.encode("utf-8")
            imports = re.findall(r"^import (\w+)", text, re.M)
            pending.update(set(imports) - modules.keys())
    return modules


def restore(archive, src):
    modules = sources(archive)
    digest = sha256()
    for name, data in sorted(modules.items()):
        digest.update(f"{name} {sha256(data).hexdigest()}\n".encode())
    if digest.hexdigest() != SOURCES:
        raise ValueError("Restored proof sources differ from the reviewed modules")
    for name, data in modules.items():
        (src / f"{name}.lean").write_bytes(data)
