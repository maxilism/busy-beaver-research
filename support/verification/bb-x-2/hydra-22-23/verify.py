#!/usr/bin/env python3
"""Independent pure-Python verifier for the BB(22) (M22_NAT_TNF) & BB(23) (M23_F3_TNF) bundle.

Zero third-party dependencies (Python 3.10+ standard library only).

What this script checks:
  1. Table well-formedness & exact transition-by-transition agreement between
     tables/*.bbchallenge.txt and lean/BB22_23_Proofs.lean.
  2. Strict 1RB-TNF first-occurrence state order & spotless blank-tape A@0 boots
     (t=142 for M22_NAT_TNF; t=196 for M23_F3_TNF; zero left marks).
  3. Full 29-transition 2-bit block bisimulation (all 28 block-to-block rules +
     rule 29 G:# -> L0) and 14-step framed base-boundary law on both *_TNF tables.
  4. All framed reflection-counter windows (2 visits on M22_NAT_TNF; 4 visits on
     M23_F3_TNF) plus end-to-end binary halts (t=342 and t=343) and exact N+2 ones.
  5. Exhaustive Dyck-Hydra strict Hessenberg descent, zero left-crossing, and
     Exact Parity over all 1,764 (Dyck, n) pairs (1..6 pairs x n=0..8) plus
     adversarial large trees; Tower Law 2 for m=3..12; exact G(110100, n) formula;
     Turn 1-5 shared-suffix comparison with BB(21)'s seed; and 1^m 0^m step-3 check.
  6. Lean 4 source hygiene (zero sorry / axiom / native_decide outside comments)
     and optional Lean 4.36.0 cold-start compilation + #print axioms audit (50/50
     theorems using only subsets of {propext, Classical.choice, Quot.sound}).

Usage:
  python3 -B verify.py                       # Fast Python audit + Lean hygiene
  python3 -B verify.py --with-lean           # Full Python + Lean 4.36.0 build & axiom audit
  python3 -B verify.py --audit-lean-stdout F # Python audit + parse #print axioms from file F

Original verification script © 2026 maxilism (CC BY 4.0).
"""
from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TABLES_DIR = ROOT / "tables"
LEAN_DIR = ROOT / "lean"

EXPECTED_AXIOM_COUNT = 50
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

SYM_TO_BITS = {".": (0, 0), "0": (0, 1), "#": (1, 0), "1": (1, 1)}
BITS_TO_SYM = {v: k for k, v in SYM_TO_BITS.items()}

MACRO = {
    "G": {".": None, "0": (".", 1, "F"), "#": ("1", 1, "L0"), "1": ("#", 1, "P")},
    "P": {".": ("#", -1, "S"), "0": ("1", 1, "P"), "#": ("1", -1, "R"), "1": ("0", 1, "P")},
    "R": {".": (".", 1, "G"),  "0": ("1", -1, "R"), "#": ("#", 1, "G"), "1": ("0", -1, "R")},
    "S": {".": ("#", -1, "B"), "0": (".", -1, "E"), "#": (".", -1, "B"), "1": ("#", -1, "S")},
    "B": {".": ("1", 1, "G"),  "0": ("1", -1, "B"), "#": ("1", -1, "E"), "1": ("0", -1, "B")},
    "E": {".": (".", 1, "P"),  "0": ("#", 1, "F"),  "#": ("#", 1, "F"),  "1": ("#", -1, "E")},
    "F": {".": ("1", 1, "M"),  "0": ("1", 1, "F"),  "#": ("0", -1, "B"), "1": ("0", 1, "F")},
    "M": {".": (".", -1, "B"), "0": None, "#": ("1", -1, "R"), "1": None},
}

M22_PORTS = {
    "G": (9, 0), "P": (0, 0), "R": (13, 1), "S": (3, 1),
    "B": (6, 1), "E": (15, 1), "F": (18, 0), "M": (20, 0),
}
M23_PORTS = {
    "G": (3, 0), "P": (8, 0), "R": (2, 1), "S": (10, 1),
    "B": (13, 1), "E": (5, 1), "F": (19, 0), "M": (21, 0),
}


def parse_bbchallenge(code: str) -> list[list[tuple[int, int, int]]]:
    rows = code.strip().split("_")
    tm: list[list[tuple[int, int, int]]] = []
    for r in rows:
        assert len(r) == 6, f"Malformed row: {r!r}"
        row: list[tuple[int, int, int]] = []
        for s in (0, 1):
            tri = r[3 * s : 3 * s + 3]
            w = int(tri[0])
            assert w in (0, 1)
            d = 1 if tri[1] == "R" else (-1 if tri[1] == "L" else 0)
            assert d in (-1, 1)
            nxt = -1 if tri[2] == "Z" else (ord(tri[2]) - 65)
            assert nxt == -1 or 0 <= nxt < len(rows)
            row.append((w, d, nxt))
        tm.append(row)
    return tm


def parse_lean_tm(lean_src: str, def_name: str) -> list[list[tuple[int, int, int]]]:
    m = re.search(rf"def {re.escape(def_name)} : TM := (\[[^\n]+\])", lean_src)
    assert m is not None, f"Could not find `def {def_name} : TM` in Lean source"
    body = m.group(1)
    row_strs = re.findall(r"\[some ⟨[^\[\]]+\]", body)
    tm: list[list[tuple[int, int, int]]] = []
    for rs in row_strs:
        acts = re.findall(r"some ⟨([01]),(true|false),(none|some \d+)⟩", rs)
        assert len(acts) == 2, f"Expected 2 actions in row {rs!r}"
        row = []
        for w_s, r_s, n_s in acts:
            w = int(w_s)
            d = 1 if r_s == "true" else -1
            nxt = -1 if n_s == "none" else int(n_s.split()[1])
            row.append((w, d, nxt))
        tm.append(row)
    return tm


def dycks(pairs: int) -> list[str]:
    if pairs == 0:
        return [""]
    out: list[str] = []
    for i in range(pairs):
        for a in dycks(i):
            for b in dycks(pairs - 1 - i):
                out.append("1" + a + "0" + b)
    return out


def dyck_cnf(w: str) -> tuple:
    """Exact Hessenberg-orderable Cantor Normal Form tuple for a balanced Dyck word (< eps_0)."""
    def parse(i: int) -> tuple[list, int]:
        terms = []
        while i < len(w) and w[i] == "1":
            sub, i = parse(i + 1)
            assert i < len(w) and w[i] == "0", f"Unbalanced Dyck word: {w!r}"
            i += 1
            terms.append(tuple(sorted(sub, reverse=True)))
        return terms, i

    terms, end = parse(0)
    assert end == len(w), f"Unbalanced Dyck word: {w!r}"
    return tuple(sorted(terms, reverse=True))


def step_macro(w: str, n: int, max_steps: int = 500000):
    tape: dict[int, str] = {i: ch for i, ch in enumerate(w, 1)}
    for i in range(n):
        tape[len(w) + 2 + i] = "#"
    q, h, min_h = "E", 0, 0
    for t in range(1, max_steps + 1):
        tr = MACRO[q][tape.get(h, ".")]
        assert tr is not None, f"Hit unused macro slot ({q}, {tape.get(h, '.')})"
        nw, d, nq = tr
        if nw == ".":
            tape.pop(h, None)
        else:
            tape[h] = nw
        h += d
        min_h = min(min_h, h)
        q = nq
        if q == "L0":
            return ("EXIT", "L0", t, min_h)
        if q == "E" and h == 0 and tape.get(0, ".") == ".":
            hi = max(tape.keys(), default=0)
            sr = "".join(tape.get(i, ".") for i in range(1, hi + 1)).rstrip(".")
            if "#" in sr:
                idx = sr.index("#")
                w2 = sr[:idx].rstrip(".")
                gap = idx - len(w2)
                tail = sr[idx:]
                assert set(tail) == {"#"}
                m = len(tail)
            else:
                w2, gap, m = sr, 0, 0
            return ("E0", w2, gap, m, t, min_h)
    raise AssertionError(f"Macro timeout on ({w!r}, {n})")


def eval_dyck(w: str, n: int, max_turns: int = 100000) -> int:
    cw, cn = w, n
    for _ in range(max_turns):
        if not cw:
            return cn
        res = step_macro(cw, cn)
        assert res[0] == "E0" and res[2] == 1 and res[5] == 0
        cw, cn = res[1], res[3]
    raise AssertionError(f"eval_dyck exceeded {max_turns} turns on ({w!r}, {n})")


def run_framed_window(
    tm: list[list[tuple[int, int, int]]],
    q0: int,
    h0: int,
    bits: str,
    target_q: int,
    target_h: int | None,
    max_steps: int = 100,
    target_sym: str | None = None,
) -> tuple[int, str, int, tuple[int, int]]:
    cells = list(bits)
    q, h = q0, h0
    lo, hi = h, h
    for step in range(1, max_steps + 1):
        assert 0 <= h < len(cells), f"Escaped frame at step {step}, h={h}"
        lo, hi = min(lo, h), max(hi, h)
        w, d, nq = tm[q][int(cells[h])]
        cells[h] = str(w)
        h += d
        if nq == -1:
            assert target_q == -1, f"Unexpected halt at step {step}"
            return step, "".join(cells), h, (lo, hi)
        q = nq
        if q == target_q and (target_h is None or h == target_h) and (target_sym is None or cells[h] == target_sym):
            return step, "".join(cells), h, (lo, hi)
    raise AssertionError("Framed window did not reach target")


def run_binary_from_syms(
    tm: list[list[tuple[int, int, int]]],
    q_e: int,
    syms: str,
    e_blk: int,
    max_steps: int = 50000,
) -> tuple[str, int, int]:
    tape: dict[int, int] = {}
    for b, ch in enumerate(syms):
        x, y = SYM_TO_BITS[ch]
        if x:
            tape[2 * b] = 1
        if y:
            tape[2 * b + 1] = 1
    q, h = q_e, 2 * e_blk + 1
    for t in range(1, max_steps + 1):
        w, d, nq = tm[q][tape.get(h, 0)]
        if w:
            tape[h] = 1
        else:
            tape.pop(h, None)
        h += d
        if nq == -1:
            return ("HALT", t, sum(tape.values()))
        q = nq
    return ("LIMIT", max_steps, sum(tape.values()))


def verify_29_rules(
    name: str,
    tm: list[list[tuple[int, int, int]]],
    ports: dict[str, tuple[int, int]],
    l0_state: int,
) -> None:
    by_port = {v: k for k, v in ports.items()}
    checked = 0
    for m, (q0, p0) in ports.items():
        for sym, bits in SYM_TO_BITS.items():
            tr = MACRO[m][sym]
            if tr is None:
                continue
            exp_sym, exp_dir, exp_next = tr
            tape = {0: bits[0], 1: bits[1]}
            q, h = q0, p0
            if (m, sym) == ("G", "#"):
                # Rule 29: G@0 on [1, 0] enters L0 (l0_state@1) in 1 binary step leaving [1, 0].
                w, d, nq = tm[q][tape[h]]
                tape[h] = w
                h += d
                assert (nq, h, tape[0], tape[1]) == (l0_state, 1, 1, 0), (
                    f"{name}: rule 29 (G,#) mismatch: got {(nq, h, tape[0], tape[1])}"
                )
                checked += 1
                continue
            for _ in range(40):
                w, d, nq = tm[q][tape[h]]
                assert nq != -1, f"{name}: unexpected halt in macro ({m}, {sym})"
                tape[h] = w
                h += d
                q = nq
                if h < 0 or h >= 2:
                    got_dir = 1 if h >= 2 else -1
                    got_sym = BITS_TO_SYM[(tape[0], tape[1])]
                    got_next = by_port.get((q, h & 1))
                    assert (got_sym, got_dir, got_next) == (exp_sym, exp_dir, exp_next), (
                        f"{name}: rule ({m},{sym}) mismatch: got {(got_sym, got_dir, got_next)}, "
                        f"expected {(exp_sym, exp_dir, exp_next)}"
                    )
                    checked += 1
                    break
            else:
                raise AssertionError(f"{name}: macro ({m},{sym}) did not exit 2-bit block")
    assert checked == 29, f"{name}: expected 29 active macro rules, checked {checked}"


def check_stage1_python() -> None:
    print("[1/3] Checking tables, 1RB-TNF order, spotless boots, 29 macro rules, hooks & halts...")
    m22_code = (TABLES_DIR / "m22_nat_tnf.bbchallenge.txt").read_text(encoding="utf-8").strip()
    m23_code = (TABLES_DIR / "m23_f3_tnf.bbchallenge.txt").read_text(encoding="utf-8").strip()
    lean_main = (LEAN_DIR / "BB22_23_Proofs.lean").read_text(encoding="utf-8")

    m22 = parse_bbchallenge(m22_code)
    m23 = parse_bbchallenge(m23_code)
    assert len(m22) == 22 and m22_code.startswith("1RB")
    assert len(m23) == 23 and m23_code.startswith("1RB")
    assert m22 == parse_lean_tm(lean_main, "m22_nat_tnf"), "M22_NAT_TNF mismatch vs Lean!"
    assert m23 == parse_lean_tm(lean_main, "m23_f3_tnf"), "M23_F3_TNF mismatch vs Lean!"

    for name, tm, q_exp, halt_slot, tnf_by, boot_t, e_q, exp_h, exp_min, exp_ones, exp_right in [
        ("M22_NAT_TNF", m22, 22, (11, 0, (1, 1, -1)), 50, 142, 15, -6, -5, 12, "11110000"),
        ("M23_F3_TNF",  m23, 23, (17, 0, (1, 1, -1)), 58, 196,  5, -2, -1, 15, "1111100000"),
    ]:
        halts = [(q, s, tm[q][s]) for q in range(q_exp) for s in (0, 1) if tm[q][s][2] == -1]
        assert halts == [halt_slot], f"{name}: unexpected halts {halts}"
        q, h, tape = 0, 0, {}
        seen = [0]
        seen_set = {0}
        first_all_t = None
        boot_snap = None
        for t in range(1, max(boot_t, 250) + 1):
            w, d, nq = tm[q][tape.get(h, 0)]
            assert nq != -1, f"{name}: halted early at t={t}"
            if w:
                tape[h] = 1
            else:
                tape.pop(h, None)
            h += d
            q = nq
            if q not in seen_set:
                seen_set.add(q)
                seen.append(q)
                if len(seen) == q_exp:
                    first_all_t = t
            if t == boot_t:
                boot_snap = (q, h, dict(tape))
        assert seen == list(range(q_exp)), f"{name}: not strict 1RB-TNF order: {seen}"
        assert first_all_t == tnf_by, f"{name}: all states reached at t={first_all_t} != {tnf_by}"
        assert boot_snap is not None
        bq, bh, btape = boot_snap
        assert bq == e_q and bh == exp_h
        keys = sorted(btape.keys())
        assert min(keys) == exp_min and min(keys) > bh, f"{name}: stray left mark!"
        assert len(keys) == exp_ones
        hi = max(keys) + (1 if ((max(keys) - (bh + 1)) % 2 == 0) else 0)
        decoded = "".join(
            BITS_TO_SYM[(btape.get(p, 0), btape.get(p + 1, 0))]
            for p in range(bh + 1, hi + 1, 2)
        )
        assert decoded == exp_right, f"{name}: boot decoded {decoded!r} != {exp_right!r}"

    # 29-rule macro bisimulation + 14-step base boundary on both *_TNF tables
    verify_29_rules("M22_NAT_TNF", m22, M22_PORTS, l0_state=10)
    verify_29_rules("M23_F3_TNF", m23, M23_PORTS, l0_state=7)
    for name, tm, q_e, q_l in [("M22_NAT_TNF", m22, 15, 10), ("M23_F3_TNF", m23, 5, 7)]:
        for N in range(9):
            bits = "00000000" + "10" * N + "00"
            st, out, h, (lo, hi) = run_framed_window(tm, q_e, 5, bits, q_l, 5, target_sym="0")
            assert st == 14 and out == "001110" + "10" * (N + 1) + "00" and lo == 2 and hi == 7

    # M22_NAT_TNF framed reflection counter (Visit 1: 8st, Visit 2 HALT: 6st) & end-to-end halts
    st1, out1, _, (lo1, hi1) = run_framed_window(m22, 10, 7, "00001110", 15, 7)
    assert (st1, out1, lo1, hi1) == (8, "00010000", 3, 7)
    st2, out2, h2, (lo2, hi2) = run_framed_window(m22, 10, 7, "00011110", -1, None)
    assert (st2, out2, h2, lo2, hi2) == (6, "00100000", 3, 2, 7)
    assert run_binary_from_syms(m22, 15, ".....##", 3) == ("HALT", 342, 8)
    for N2 in (0, 2, 4, 6, 8, 10):
        assert run_binary_from_syms(m22, 15, ".0..." + "#" * N2, 3) == ("HALT", 20, N2 + 2)

    # M23_F3_TNF framed 2-bit counter (Visits 1..4: 8, 10, 8, 7st) & end-to-end halts
    assert run_framed_window(m23, 7, 7, "00001110", 5, 7) == (8, "00010000", 7, (3, 7))
    assert run_framed_window(m23, 7, 7, "00011110", 5, 7) == (10, "00100000", 7, (2, 7))
    assert run_framed_window(m23, 7, 7, "00101110", 5, 7) == (8, "00110000", 7, (3, 7))
    assert run_framed_window(m23, 7, 7, "00111110", -1, None) == (7, "01000000", 2, (1, 7))
    assert run_binary_from_syms(m23, 5, ".#...##", 3) == ("HALT", 343, 8)
    for N4 in (0, 2, 4, 6, 8, 10):
        assert run_binary_from_syms(m23, 5, ".1..." + "#" * N4, 3) == ("HALT", 21, N4 + 2)
    print("      PASS (M22_NAT_TNF & M23_F3_TNF tables, TNF, boots, 29 rules, hooks, halts).")

    print("[2/3] Checking exhaustive Dyck-Hydra descent, Parity, Tower Law 2 & Turn 1-5 traces...")
    checked = 0
    for pairs in range(1, 7):
        for w in dycks(pairs):
            o1 = dyck_cnf(w)
            is_succ = w.endswith("10")
            is_base_omega = (not is_succ) and w.endswith("1100") and ("11" not in w[:-4])
            for n in range(9):
                res = step_macro(w, n)
                assert res[0] == "E0" and res[2] == 1 and res[5] == 0
                w2, m = res[1], res[3]
                o2 = dyck_cnf(w2)
                assert o2 < o1
                if is_succ:
                    assert w2 == w[:-2] and m == n + 2
                else:
                    assert m in (1, 2)
                    assert ("11" not in w2) == is_base_omega
                    if is_base_omega:
                        a = (len(w) - 4) // 2
                        assert w2 == "10" * (a + n // 2 + 2) and m == 2
                checked += 1
    for w in ["1" + "10" * 10 + "10" + "0", "1" * 10 + "0" * 10, "11" + "10" * 8 + "10" + "00"]:
        o1 = dyck_cnf(w)
        for n in range(6):
            res = step_macro(w, n)
            assert res[0] == "E0" and res[2] == 1 and res[5] == 0 and "11" in res[1]
            assert dyck_cnf(res[1]) < o1

    # Tower Law 2 for m = 3..12
    for m in range(3, 13):
        res = step_macro("#" * m, 0)
        assert res[0] == "E0" and res[2] == 1 and res[5] == 0
        assert res[1] == "1" * (m - 1) + "0" * (m - 1) and res[3] == 1

    # Exact formula G(110100, n) = 6 * (floor((n + 1) / 4) + 2) for n = 0..15
    for n in range(16):
        assert eval_dyck("110100", n) == 6 * ((n + 1) // 4 + 2)

    # Exact Turn 1-5 comparison: M22_NAT_TNF Turn 5 shares exact suffix `111001010010 . ##` with BB(21) Turn 2
    cw, cn = "111010010010", 2
    for _ in range(2):
        _, cw, _, cn, _, _ = step_macro(cw, cn)
    bb21_t2 = (cw, cn)
    assert bb21_t2 == ("11101000" + "111001010010", 2)

    cw, cn = "11110000", 0
    for k in range(1, 6):
        _, cw, _, cn, _, _ = step_macro(cw, cn)
        if k == 1:
            assert (cw, cn) == ("11101010010010", 2)
        elif k == 3:
            assert (cw, cn) == ("1110101000" + "111010011001010010", 2)
        elif k == 5:
            assert (cw, cn) == ("1110101000" + "11101001100100" + "111001010010", 2)
    assert cw.endswith("111001010010") and bb21_t2[0].endswith("111001010010")

    # M23_F3_TNF Turn 1-3 check
    cw, cn = "1111100000", 0
    for k in range(1, 4):
        _, cw, _, cn, _, _ = step_macro(cw, cn)
        if k == 1:
            assert (cw, cn) == ("111101010010010010", 2)
        elif k == 3:
            assert (cw, cn) == ("11110101001000" + "1111001010010010", 2)

    # 1^m 0^m . # step-3 constant depth-6 tail check for m = 8, 10, 12
    const_tail = "1111110010100100100100" + "10"
    for m in (8, 10, 12):
        cw, cn = "1" * m + "0" * m, 1
        for _ in range(3):
            _, cw, _, cn, _, _ = step_macro(cw, cn)
        assert cn == 2 and cw.endswith(const_tail)

    print(f"      PASS ({checked} exhaustive (Dyck,n) pairs + adversarial, Tower Law 2, shared-suffix Turn 5, G calibration).")


def check_lean_hygiene() -> None:
    for fname in ("MacroReturnKernel.lean", "HydraMacro.lean", "BB22_23_Proofs.lean"):
        src = (LEAN_DIR / fname).read_text(encoding="utf-8")
        no_block = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
        no_comm = re.sub(r"--[^\n]*", "", no_block)
        for bad in (r"\bsorry\b", r"\baxiom\b", r"\bnative_decide\b"):
            assert not re.search(bad, no_comm), f"Forbidden token {bad} found in {fname}"


def audit_axioms_text(stdout_text: str) -> int:
    audited = 0
    for raw in stdout_text.splitlines():
        line = raw.strip()
        if not line:
            continue
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", line)
        m_some = re.match(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", line)
        assert m_none or m_some, f"Unexpected Lean output line: {line!r}"
        if m_some:
            thm, ax_str = m_some.group(1), m_some.group(2)
            axs = {a.strip() for a in ax_str.split(",")}
            bad = axs - ALLOWED_AXIOMS
            assert not bad, f"Disallowed axioms on {thm}: {bad}"
        audited += 1
    assert audited == EXPECTED_AXIOM_COUNT, f"Expected {EXPECTED_AXIOM_COUNT} audited theorems, got {audited}"
    return audited


def run_lean_cold(lean_bin: str) -> int:
    ver = subprocess.run([lean_bin, "--version"], capture_output=True, text=True, check=True).stdout.strip()
    assert ver.startswith("Lean (version 4.36.0,"), f"Expected Lean 4.36.0, got: {ver!r}"
    with tempfile.TemporaryDirectory(prefix="bb22_23_lean_") as build_dir:
        env = dict(os.environ, LEAN_PATH=build_dir)
        for mod in ("MacroReturnKernel", "HydraMacro"):
            r = subprocess.run(
                [lean_bin, "-DwarningAsError=true", "-o", os.path.join(build_dir, f"{mod}.olean"), str(LEAN_DIR / f"{mod}.lean")],
                cwd=str(LEAN_DIR), env=env, capture_output=True, text=True, timeout=180,
            )
            assert r.returncode == 0, f"Lean failed on {mod}.lean:\n{r.stdout}\n{r.stderr}"
            assert r.stderr.strip() == "", f"Unexpected stderr on {mod}.lean:\n{r.stderr}"
        r_main = subprocess.run(
            [lean_bin, "-DwarningAsError=true", str(LEAN_DIR / "BB22_23_Proofs.lean")],
            cwd=str(LEAN_DIR), env=env, capture_output=True, text=True, timeout=180,
        )
        assert r_main.returncode == 0, f"Lean failed on BB22_23_Proofs.lean:\n{r_main.stdout}\n{r_main.stderr}"
        assert r_main.stderr.strip() == "", f"Unexpected stderr on BB22_23_Proofs.lean:\n{r_main.stderr}"
        return audit_axioms_text(r_main.stdout)


def main() -> None:
    parser = argparse.ArgumentParser(description="Verify BB(22) & BB(23) release bundle.")
    parser.add_argument("--with-lean", action="store_true", help="Compile all Lean 4.36.0 modules in a temp dir and audit #print axioms.")
    parser.add_argument("--lean", default=os.environ.get("LEAN", "lean"), help="Path to Lean 4.36.0 executable (default: $LEAN or 'lean').")
    parser.add_argument("--audit-lean-stdout", type=Path, default=None, help="Audit #print axioms from captured Lean stdout file.")
    args = parser.parse_args()

    t0 = time.perf_counter()
    check_stage1_python()
    print("[3/3] Checking Lean 4 source hygiene & axiom audit...")
    check_lean_hygiene()
    if args.audit_lean_stdout is not None:
        audited = audit_axioms_text(args.audit_lean_stdout.read_text(encoding="utf-8"))
        print(f"      PASS (0 sorry/axiom/native_decide; {audited}/{EXPECTED_AXIOM_COUNT} Lean theorems audited, standard axioms only).")
    elif args.with_lean:
        audited = run_lean_cold(args.lean)
        print(f"      PASS (Lean 4.36.0 cold build 0 warnings; {audited}/{EXPECTED_AXIOM_COUNT} theorems audited, standard axioms only).")
    else:
        print("      PASS (Lean source hygiene OK; pass --with-lean or run ./verify.sh for full Lean 4.36.0 kernel check).")
    dt = time.perf_counter() - t0
    print(f"Verification passed in {dt:.2f}s (EXIT 0).")


if __name__ == "__main__":
    main()
