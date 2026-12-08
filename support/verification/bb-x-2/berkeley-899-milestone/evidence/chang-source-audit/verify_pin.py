"""Verify pinned source blobs, local imports and the declared axiom-audit scope."""
from collections import Counter
from hashlib import sha1, sha256
import io
import json
from pathlib import Path
import re
import sys
import tarfile
from urllib.request import urlopen

COMMIT = "88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc"
REPO = "jamesyc/BusyBeaver"
BASE = "I0-451/"
ROOT = "I0451.Logic.BerkeleyTheory"
HERE = Path(__file__).resolve().parent

def fetch(url):
    with urlopen(url, timeout=45) as res:
        return res.read()

def code_only(text):
    """Ignore Lean line comments and nested block comments."""
    result = []
    depth = 0
    i = 0
    while i < len(text):
        if text.startswith("/-",i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/",i):
            depth -= 1
            i += 2
        elif not depth and text.startswith("--",i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        else:
            if not depth or text[i] == "\n":
                result.append(text[i])
            i += 1
    assert depth == 0
    return "".join(result)

def main():
    tree = json.loads(fetch(f"https://api.github.com/repos/{REPO}/git/trees/{COMMIT}?recursive=1"))
    assert not tree["truncated"]
    index = {n["path"][len(BASE):]:n["sha"] for n in tree["tree"]
             if n["type"] == "blob" and n["path"].startswith(BASE)}
    archive = fetch(f"https://codeload.github.com/{REPO}/tar.gz/{COMMIT}")
    sources = {}
    with tarfile.open(fileobj=io.BytesIO(archive),mode="r:gz") as tar:
        for entry in tar:
            prefix = f"BusyBeaver-{COMMIT}/{BASE}"
            if not entry.isfile() or not entry.name.startswith(prefix):
                continue
            path = entry.name[len(prefix):]
            data = tar.extractfile(entry).read()
            assert sha1(f"blob {len(data)}\0".encode()+data).hexdigest() == index[path]
            sources[path] = data
    modules = {}
    for path in sources:
        for prefix in ("ProofSources/", "Vendor/"):
            if path.startswith(prefix) and path.endswith(".lean"):
                modules[path[len(prefix):-5].replace("/",".")] = path
    pending = [ROOT]
    visited = set()
    external = set()
    findings = []
    classical = set()
    while pending:
        module = pending.pop()
        if module in visited:
            continue
        if module not in modules:
            external.add(module)
            continue
        visited.add(module)
        src = code_only(sources[modules[module]].decode())
        for line in src.splitlines():
            match = re.match(r"^\s*(?:(?:public|meta)\s+)*import\s+(.+)", line)
            if match:
                pending.extend(match[1].split())
        if re.search(r"\bclassical\b|Classical\.", src):
            classical.add(module)
        for m in re.finditer(r"\b(sorry|admit|sorryAx)\b|^\s*(?:(?:private|public|protected|noncomputable)\s+)*(axiom|opaque)\s+(\w+)",
                             src, flags=re.M):
            findings.append([module, src[:m.start()].count("\n")+1, m.group().strip()])
    assert not any(m.startswith(("I0451.", "Foundation.")) for m in external), external
    relevant = ["Audit.lean","scripts/check_audit.py","scripts/check.sh","docs/provenance.md",
                "lake-manifest.json","lean-toolchain","ProofSources/I0451/Logic/SetSentences.lean",
                "ProofSources/I0451/Logic/BerkeleyTheory.lean","ProofSources/I0451/Logic/BerkeleyCardinal.lean",
                "ProofSources/I0451/Logic/BerkeleyOrdinals.lean","ProofSources/I0451/Logic/CompressedTheory.lean",
                "ProofSources/I0451/Logic/CodedElementarity.lean","ProofSources/I0451/Logic/TruthRepresentation.lean",
                "ProofSources/I0451/Logic/TruthDefinability.lean","Vendor/Foundation/FirstOrder/SetTheory/ZF/Basic.lean"]
    audits = re.findall(r"^#print axioms (\S+)", sources["Audit.lean"].decode(), re.M)
    checked = ["I0451.Logic."+n for n in ("compressed_provable_in_berkeley","berkeley_provable_in_compressed")]
    assert all(n in audits for n in checked)
    report = dict(commit=COMMIT, root_module=ROOT, source_blob_git_sha1_verified=len(sources),
                  imported_project_and_vendor_modules=len(visited),
                  visited_by_namespace=dict(Counter(m.split(".")[0] for m in visited)),
                  direct_unscanned_external_imports=sorted(external), explicit_classical_modules=len(classical),
                  source_token_findings=findings, audit_lists_both=checked,
                  selected_sha256={p:sha256(sources[p]).hexdigest() for p in relevant})
    out = HERE/"pin.json"
    data = json.dumps(report,indent=2,sort_keys=True)+"\n"
    if "--write" in sys.argv:
        out.write_text(data)
    assert json.loads(out.read_text()) == report
    print(report["visited_by_namespace"], len(external), "external modules;", findings)

if __name__ == "__main__":
    main()
