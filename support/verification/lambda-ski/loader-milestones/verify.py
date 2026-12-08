"""Check the scored BLC files, iteration schedules and finite CoC outputs."""
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
PROOF = HERE.parents[1] / "bb-x-2" / "diagonal-milestones"
sys.path.insert(0, str(PROOF))
import syntax


def read_bits(size, digest):
    text = (HERE / f"coc-{size}.blc").read_text(encoding="ascii")
    bits = text.removesuffix("\n")
    assert len(bits) == size and set(bits) == {"0", "1"}
    assert hashlib.sha256(bits.encode("ascii")).hexdigest() == digest
    return bits


def main():
    small = read_bits(1508, "45e706ee6e9935991bee9cbe57fc36a583dbc6b85faa17a008a528c829f32dbf")
    large = read_bits(1542, "83a15679b02e3ac22896ef9b768df754a454fe9ef58b2f041798c2dd345c2dad")
    certificates = json.loads((PROOF / "certificates.json").read_text())["coc"]
    assert certificates["sixteen"] == small and certificates["boosted"] == large
    worker = syntax.parse_bits(certificates["worker"], variables_start_at_zero=True)
    named = syntax.read_named(json.loads((PROOF / "coc-source.json").read_text()))
    syntax.check_source("coc", named, worker)

    original = syntax.parse_bits(small)
    template = syntax.replace(original, worker, "delta")
    assert template != original and syntax.replace(template, "delta", worker) == original
    two = syntax.numeral(2)
    assert syntax.beta_normal(template) == syntax.iterate("delta", 16, two)

    (clock, selected), seed = syntax.parse_bits(large)
    assert selected == worker and seed == two
    m = syntax.lam(syntax.app(0, 0))
    step = syntax.lam(syntax.apply(0, m, 0))
    held = syntax.replace(clock, step, "step")
    assert held != clock and syntax.replace(held, "step", step) == clock
    assert syntax.beta_normal(held) == syntax.iterate("step", 4, two)
    assert syntax.beta_normal(syntax.apply(step, two)) == syntax.numeral(256)

    for n, leaves in enumerate((0, 1, 7, 97)):
        term = syntax.apply(worker, syntax.numeral(n), "f", "x")
        assert syntax.beta_normal(term) == syntax.iterate("f", leaves, "x")
    print("Verified closed 1508- and 1542-bit BLC terms, both schedules, and stage 0–3 outputs.")


if __name__ == "__main__":
    main()
