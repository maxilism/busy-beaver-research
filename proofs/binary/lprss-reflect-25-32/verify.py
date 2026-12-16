#!/usr/bin/env python3
"""Standalone pure-Python verifier for the BB(25, 26, 28, 29, 31, 32) LPrSS self-reflection bundle.

Zero third-party dependencies (Python 3.10+ standard library only).

What this script checks:
  1. Table well-formedness, bit-for-bit equality between tables/*.bbchallenge.txt and both
     the verbatim strings and TM definitions in lean/BB25_32_Proofs.lean, strict 1RB-TNF
     first-visit state ordering, unique halt slot (0RZ for F2, 0LZ for F4), full 23+4d
     local(d) 2-bit block bisimulation, static left-wall invariance (min_pos >= -2), and
     exhaustive small(d) one-round LPrSS verification (1,485 / 3,651 / 7,293 cases) directly
     on all 6 canonical 1RB-TNF tables.
  2. Closed-form symbolic all-K (K >= 2) left-to-right J=9 portal sweep (10 + 8*(K-2) + 5 =
     8K - 1 steps, including the phase(d)+1 -> F transition), counter increment prefixes
     (8K + 3 / 8K + 5 steps), framed halt (2t / 3t, exact Sigma = h_final + 1), and
     end-to-end literal binary halting traces directly on all 6 canonical 1RB-TNF tables.
  3. Literal blank-tape (0^infinity, A@0) binary execution directly on all 6 canonical
     1RB-TNF tables through boot and 400 rounds (including full literal Pass 1 + Visit 1 +
     400 rounds of Pass 2 on LPRSS26_F4, and exact lprss_advance replay to round 20,000 on
     LPRSS29_F4 and LPRSS32_F4).
  4. Exact rational (fractions.Fraction) audit of every 4-Vertex Lemma inequality, Section
     6.3 invariant preservation, Pass 1/2 bounds, Reflected-Pass Amplification Lemma for all
     K >= 1500 (d in {2,3,4}, plus exhaustive check over K = 1500..3000), and the d = 5
     companion extension (BB(34), BB(35): d+1=6, c5=13/12, h>=11304, K>=2400, floor(K/36)).
  5. Lean 4 source hygiene (zero sorry/axiom/native_decide/admit/unsafe/implemented_by
     outside comments) and #print axioms audit across all 87/87 audited theorems
     (standard axioms only: subsets of {propext, Classical.choice, Quot.sound}), with
     optional cold-start Lean 4.36.0 compilation inside a temporary directory.

Usage:
  python3 -IB verify.py                       # Fast Python audit + Lean source hygiene
  python3 -IB verify.py --with-lean           # Full Python + Lean 4.36.0 build & axiom audit
  python3 -IB verify.py --audit-lean-stdout F # Python audit + parse #print axioms from file F

Original verification script © 2026 maxilism (CC BY 4.0).
"""
from __future__ import annotations

import argparse
import os
import re
import subprocess
import tempfile
import time
from fractions import Fraction
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O so all assertions execute.")

ROOT = Path(__file__).resolve().parent
TABLES_DIR = ROOT / "tables"
LEAN_DIR = ROOT / "lean"

HALT = -1
Q_S, Q_B, Q_R, Q_K, Q_A, Q_F, Q_T = range(7)
LEFT_ENTRY = {Q_S, Q_B, Q_R, Q_T}
CODE = {"Z": 0, "G": 1, "O": 2, "C": 3, "X": 2}

EXPECTED_AXIOM_COUNT = 87
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LEAN_FILES = ("MacroReturnKernel.lean", "LPrSSMacro.lean", "BB25_32_Proofs.lean")

# Champion specifications:
#   (name, file_stem, lean_def, Q, d, mir, q_exit, q_j, q_top1, ports, boot_t, v0, h0, cp_exp)
# ports maps macro state index (0=S, 1=B, 2=R, 3=K, 4=A, 5=F, 6=T, 7..6+d = P_1..P_d)
# to (tnf_state, entry_bit_offset).
CHAMPIONS = [
    (
        "LPRSS25_F2", "lprss25_f2", "lprss25_f2", 25, 2, False, 19, 2, 20,
        {0: (16, 1), 1: (7, 1), 2: (18, 1), 3: (8, 0), 4: (13, 0), 5: (11, 0), 6: (15, 1),
         7: (9, 0), 8: (21, 0)},
        91, [0, 2, 4, 6, 8, 10], 8, (99, 333, [0, 2, 4, 6, 8, 9, 8]),
    ),
    (
        "LPRSS28_F2", "lprss28_f2", "lprss28_f2", 28, 3, False, 19, 2, 20,
        {0: (16, 1), 1: (7, 1), 2: (18, 1), 3: (8, 0), 4: (13, 0), 5: (11, 0), 6: (15, 1),
         7: (9, 0), 8: (24, 0), 9: (21, 0)},
        91, [0, 3, 6, 9, 12, 15], 8, (280, 1109, [0, 3, 6, 9, 12, 14, 13]),
    ),
    (
        "LPRSS31_F2", "lprss31_f2", "lprss31_f2", 31, 4, False, 19, 2, 20,
        {0: (16, 1), 1: (7, 1), 2: (18, 1), 3: (8, 0), 4: (13, 0), 5: (11, 0), 6: (15, 1),
         7: (9, 0), 8: (27, 0), 9: (24, 0), 10: (21, 0)},
        91, [0, 4, 8, 12, 16, 20], 8, (283, 1393, [0, 4, 8, 12, 16, 19, 18]),
    ),
    (
        "LPRSS26_F4", "lprss26_f4", "lprss26_f4", 26, 2, True, 22, 8, 13,
        {0: (6, 1), 1: (0, 1), 2: (12, 1), 3: (3, 0), 4: (10, 0), 5: (18, 0), 6: (21, 1),
         7: (16, 0), 8: (14, 0)},
        53, [0, 2], 4, (323, 964, [2 * i for i in range(18)] + [33]),
    ),
    (
        "LPRSS29_F4", "lprss29_f4", "lprss29_f4", 29, 3, True, 22, 8, 13,
        {0: (6, 1), 1: (0, 1), 2: (12, 1), 3: (3, 0), 4: (10, 0), 5: (18, 0), 6: (21, 1),
         7: (24, 0), 8: (16, 0), 9: (14, 0)},
        53, [0, 3], 4, (75, 312, 1848),
    ),
    (
        "LPRSS32_F4", "lprss32_f4", "lprss32_f4", 32, 4, True, 22, 8, 13,
        {0: (6, 1), 1: (0, 1), 2: (12, 1), 3: (3, 0), 4: (10, 0), 5: (18, 0), 6: (21, 1),
         7: (24, 0), 8: (27, 0), 9: (16, 0), 10: (14, 0)},
        53, [0, 4], 4, (71, 445, 2370),
    ),
]


# ---------------------------------------------------------------------------
# 1. Table parsing & Lean cross-checking
# ---------------------------------------------------------------------------
def label_to_idx(ch: str) -> int:
    if ch == "Z":
        return HALT
    if "A" <= ch <= "Y":
        return ord(ch) - ord("A")
    if "a" <= ch <= "z":
        return 25 + (ord(ch) - ord("a"))
    raise ValueError(f"Invalid state label: {ch!r}")


def parse_tnf(code: str) -> list[list[tuple[int, int, int]]]:
    parts = code.strip().split("_")
    tm: list[list[tuple[int, int, int]]] = []
    for p in parts:
        assert len(p) == 6, f"Bad TNF row: {p!r}"
        row = []
        for s in (0, 1):
            tri = p[3 * s : 3 * s + 3]
            w = int(tri[0])
            assert w in (0, 1)
            d = 1 if tri[1] == "R" else (-1 if tri[1] == "L" else 0)
            assert d in (-1, 1)
            nxt = label_to_idx(tri[2])
            assert nxt == HALT or 0 <= nxt < len(parts)
            row.append((w, d, nxt))
        tm.append(row)
    return tm


def extract_lean_str_def(src: str, def_name: str) -> str:
    m = re.search(
        rf"def\s+{re.escape(def_name)}\s*:\s*String\s*:=\s*((?:\"[^\"]*\"\s*(?:\+\+\s*)?)+)",
        src,
        flags=re.MULTILINE,
    )
    assert m is not None, f"Could not find `def {def_name} : String` in Lean source"
    parts = re.findall(r"\"([^\"]*)\"", m.group(1))
    assert parts, f"Empty string literal for {def_name}"
    return "".join(parts)


def extract_lean_tm_def(src: str, def_name: str) -> list[list[tuple[int, int, int]]]:
    m = re.search(rf"def\s+{re.escape(def_name)}\s*:\s*TM\s*:=\s*\n?(.*?)\n\nabbrev", src, flags=re.S)
    assert m is not None, f"Could not find `def {def_name} : TM` in Lean source"
    body = m.group(1)
    row_strs = re.findall(r"\[some ⟨[^\[\]]+\]", body)
    tm: list[list[tuple[int, int, int]]] = []
    for rs in row_strs:
        acts = re.findall(r"some ⟨([01]),\s*(true|false),\s*(none|some \d+)⟩", rs)
        assert len(acts) == 2, f"Expected 2 actions in row {rs!r}"
        row = []
        for w_s, r_s, n_s in acts:
            w = int(w_s)
            d = 1 if r_s == "true" else -1
            nxt = HALT if n_s == "none" else int(n_s.split()[1])
            row.append((w, d, nxt))
        tm.append(row)
    return tm


# ---------------------------------------------------------------------------
# 2. LPrSS_d specification & local(d) macro rules
# ---------------------------------------------------------------------------
def lprss_word(v: list[int], d: int) -> str:
    assert v and v[0] == 0
    for u, w in zip(v, v[1:]):
        assert 0 <= w <= u + d, f"Invalid sequence jump {u} -> {w} (d={d})"
    return "".join("O" + "C" * (d + u - w) for u, w in zip(v, v[1:]))


def lprss_advance(v: list[int], h: int, d: int) -> tuple[list[int], int]:
    """Bounded-width LPrSS_d one-round update."""
    n = len(v) - 1
    x = v[-1]
    assert 0 <= x <= d * n and (d + 1) * n - x < h
    if x == 0:
        return v[:-1], h
    p = n - 1
    while v[p] >= x:
        p -= 1
    delta = x - v[p] - 1
    assert 0 <= delta < d
    out = list(v[:-1])
    block = v[p:-1]
    k = 1
    while True:
        for val in block:
            nv = val + k * delta
            pos = (d + 1) * len(out) - nv
            if pos > h:
                return out, pos
            out.append(nv)
        k += 1


def cells(letters: str) -> set[int]:
    return {
        j
        for i, ch in enumerate(letters)
        for j in (2 * i, 2 * i + 1)
        if (CODE[ch] >> (1 - j % 2)) & 1
    }


def macro_specs(d: int) -> dict[int, list[tuple[int, int] | None]]:
    top = 6 + d
    specs: dict[int, list[tuple[int, int] | None]] = {
        Q_S: [(0, Q_A), (1, top), (1, top), (2, Q_S)],
        Q_B: [(3, Q_K), (3, Q_S), (3, Q_B), (1, Q_B)],
        Q_R: [None, (1, Q_K), (3, Q_R), (1, Q_R)],
        Q_K: [None, (0, 7), None, (1, Q_A)],
        Q_A: [(2, Q_T), (3, Q_A), (3, Q_R), (2, Q_A)],
        Q_F: [(0, Q_B), None, (3, Q_R), None],
        Q_T: [None, (0, Q_S), (0, Q_S), (2, Q_T)],
        7: [(3, Q_F), (3, 7), (1, Q_B), (2, 7)],
    }
    for j in range(2, d + 1):
        rj = 6 + j
        specs[rj] = [(3, Q_F), (3, rj), (3, 6 + j - 1), (2, rj)]
    return specs


# ---------------------------------------------------------------------------
# 3. Direct TNF verification: strict TNF, local(d), left-guard, small(d),
#    symbolic all-K J=9 reflection, framed halts, and literal blank-tape runs
# ---------------------------------------------------------------------------
def verify_strict_tnf(name: str, code: str, tm: list[list[tuple[int, int, int]]], d: int, mir: bool) -> None:
    Q = len(tm)
    assert code.startswith("1RB"), f"{name}: must start with 1RB"
    halts = [(q, s, tm[q][s]) for q in range(Q) for s in (0, 1) if tm[q][s][2] == HALT]
    exp_dir = -1 if mir else 1
    assert halts == [(Q - 1, 1, (0, exp_dir, HALT))], f"{name}: unexpected halts {halts}"

    q, pos, tape = 0, 0, set()
    seen = {0}
    order = [0]
    for _ in range(50_000):
        w, dr, nq = tm[q][int(pos in tape)]
        assert nq != HALT, f"{name}: unexpected halt during first 50,000 blank-tape steps"
        if w:
            tape.add(pos)
        else:
            tape.discard(pos)
        pos += dr
        q = nq
        if q not in seen:
            seen.add(q)
            order.append(q)
    assert order == list(range(len(order))), f"{name}: non-TNF first-visit order {order}"
    if not mir:
        # F2 visits 0..Q-2 during Pass 1; Q-1 is the 1-bit counter hook state entered on Visit 1.
        assert len(order) == Q - 1
    else:
        # F4 (d=2) finishes Pass 1 at t=1474 and enters Visit 1 hook Q-2; Visit 2 enters Q-1.
        # F4 (d=3,4) remains in Pass 1 at t=50,000 visiting 0..Q-3; Visit 1 enters Q-2 before Visit 2 enters Q-1.
        assert len(order) == (Q - 1 if d == 2 else Q - 2)


def verify_local_and_left_guard_tnf(
    name: str,
    tm: list[list[tuple[int, int, int]]],
    d: int,
    mir: bool,
    q_exit: int,
    ports: dict[int, tuple[int, int]],
) -> int:
    """Verify all 23+4d local(d) pair actions and static min_pos >= -2 directly on the TNF table."""
    specs = macro_specs(d)
    count = 0
    for mq, acts in specs.items():
        q0, off0 = ports[mq]
        for sym, act in enumerate(acts):
            if act is None:
                continue
            w_exp, dst_mq = act
            dst_q, dst_off = ports[dst_mq]
            if not mir:
                tape = {0: (sym >> 1) & 1, 1: sym & 1}
                pos = off0
                exp_exit_pos = -1 if dst_mq in LEFT_ENTRY else 2
                exp_bits = ((w_exp >> 1) & 1, w_exp & 1)
            else:
                tape = {0: sym & 1, 1: (sym >> 1) & 1}
                pos = 1 - off0
                exp_exit_pos = 2 if dst_mq in LEFT_ENTRY else -1
                exp_bits = (w_exp & 1, (w_exp >> 1) & 1)
            q = q0
            for _ in range(12):
                assert pos in (0, 1), f"{name}: rule ({mq},{sym}) escaped block before exit"
                w, dr, q = tm[q][tape[pos]]
                assert q != HALT
                tape[pos] = w
                pos += dr
                if pos not in (0, 1):
                    break
            else:
                raise AssertionError(f"{name}: rule ({mq},{sym}) did not exit 2-bit block")
            assert (tape[0], tape[1]) == exp_bits and q == dst_q and pos == exp_exit_pos
            exp_land_off = (1 - dst_off) if mir else dst_off
            assert (pos & 1) == exp_land_off
            count += 1

    # Static sentinel check: S(Z) on block -1 (logical -2, -1) never steps to logical <= -3
    q_s, off_s = ports[Q_S]
    q_a, _ = ports[Q_A]
    assert off_s == 1
    q = q_s
    cpos = -1  # logical coordinate
    ctape: dict[int, int] = {-2: 0, -1: 0}
    min_cpos = cpos
    for _ in range(12):
        w, dr, q = tm[q][ctape[cpos]]
        assert q != HALT
        ctape[cpos] = w
        cpos += (-dr if mir else dr)
        min_cpos = min(min_cpos, cpos)
        if cpos == 0 and q == q_a:
            break
    else:
        raise AssertionError(f"{name}: S(Z) sentinel check failed")
    assert min_cpos == -2 and ctape[-2] == 0 and ctape[-1] == 0

    # Rule 23+4d: T(Z) at logical pos -1 exits in 1 step to q_exit at logical pos -2 leaving 0
    q_t, off_t = ports[Q_T]
    assert off_t == 1
    w, dr, nq = tm[q_t][0]
    cdr = -dr if mir else dr
    assert (w, cdr, nq) == (0, -1, q_exit), f"{name}: T(Z) mismatch {(w, cdr, nq)}"
    count += 1
    assert count == 23 + 4 * d
    return count


def check_tnf_shape(
    tape: set[int], head: int, origin: int, mir: bool, v: list[int], h: int, d: int, left_guard: set[int]
) -> None:
    canon_tape = {(origin - p if mir else p - origin) for p in tape}
    canon_head = (origin - head) if mir else (head - origin)
    w = lprss_word(v, d)
    assert canon_head == 2 * len(w) - 1 and h > len(w), (canon_head, len(w), h)
    neg = {p for p in canon_tape if p < 0}
    assert neg == left_guard, f"Left bits mismatch: {sorted(neg)} vs {sorted(left_guard)}"
    pos = {p for p in canon_tape if p >= 0}
    assert pos and max(pos) <= 2 * h + 1
    for j, ch in enumerate(w + "Z" + "X" * (h - len(w))):
        z = 2 * (2 * j in pos) + (2 * j + 1 in pos)
        assert z == CODE[ch] or (ch == "O" and z == 1), (v, h, j, ch, z)


def run_tnf_one_round(
    tm: list[list[tuple[int, int, int]]],
    q_s: int,
    q_t: int,
    q_exit: int,
    tape: set[int],
    head: int,
    origin: int,
    mir: bool,
    v: list[int],
    h: int,
    d: int,
    left_guard: set[int],
) -> tuple[int, list[int], int, int]:
    res, new_h = lprss_advance(v, h, d)
    q = q_s
    steps = 0
    step_sign = -1 if mir else 1
    min_canon = (origin - head) if mir else (head - origin)
    for _ in range(5_000_000):
        if q == q_t and ((head not in tape) or ((head - step_sign) not in tape)):
            break
        w, dr, nq = tm[q][int(head in tape)]
        assert nq != HALT
        if w:
            tape.add(head)
        else:
            tape.discard(head)
        head += dr
        q = nq
        steps += 1
        cpos = (origin - head) if mir else (head - origin)
        if cpos < min_canon:
            min_canon = cpos
    else:
        raise AssertionError("TNF round exceeded 5M steps")
    assert min_canon >= -2, f"Left guard breached: min_canon={min_canon}"
    if res:
        for _ in range(2):
            w, dr, q = tm[q][int(head in tape)]
            if w:
                tape.add(head)
            else:
                tape.discard(head)
            head += dr
            steps += 1
        assert q == q_s
        check_tnf_shape(tape, head, origin, mir, res, new_h, d, left_guard)
        return head, res, new_h, steps
    cpos = (origin - head) if mir else (head - origin)
    assert cpos == -1
    w, dr, q = tm[q][int(head in tape)]
    assert w == 0 and q == q_exit
    head += dr
    steps += 1
    cpos = (origin - head) if mir else (head - origin)
    assert cpos == -2
    canon_tape = {(origin - p if mir else p - origin) for p in tape}
    assert {p for p in canon_tape if p < 0} == left_guard
    assert {p for p in canon_tape if p >= 0} == {2 * j for j in range(h + 1)}
    return head, [], new_h, steps


def verify_small_rounds_tnf(
    tm: list[list[tuple[int, int, int]]],
    d: int,
    mir: bool,
    q_exit: int,
    ports: dict[int, tuple[int, int]],
) -> int:
    """Exhaustive small(d) one-round verification (1,485 / 3,651 / 7,293 cases) directly on TNF."""
    q_s, q_t = ports[Q_S][0], ports[Q_T][0]
    batch = [[0]]
    cases = 0
    for n in range(1, 5):
        for v in batch:
            w = lprss_word(v, d)
            for patt in product("OG", repeat=n - 1):
                it = iter(patt)
                z = "".join(next(it) if c == "O" else c for c in w)
                for extra in (1, 2, 5):
                    canon_tp = cells(z + "Z" + "X" * extra)
                    tp = {(-p if mir else p) for p in canon_tp}
                    head0 = -(2 * len(z) - 1) if mir else (2 * len(z) - 1)
                    run_tnf_one_round(tm, q_s, q_t, q_exit, tp, head0, 0, mir, v, len(z) + extra, d, set())
                    cases += 1
        batch = [v + [b] for v in batch for b in range(v[-1] + d + 1)]
    assert cases == {2: 1485, 3: 3651, 4: 7293}[d]
    return cases


def verify_symbolic_j9_and_hooks_tnf(
    name: str,
    tm: list[list[tuple[int, int, int]]],
    mir: bool,
    q_exit: int,
    q_j: int,
    q_top1: int,
    ports: dict[int, tuple[int, int]],
) -> None:
    """Closed-form all-K (K >= 2) symbolic proof directly on the canonical 1RB-TNF table."""
    q_s, q_a, q_f = ports[Q_S][0], ports[Q_A][0], ports[Q_F][0]

    def run_canon_segment(q0: int, cpos0: int, init_bits: dict[int, int], steps: int):
        tape = dict(init_bits)
        q, cpos = q0, cpos0
        used = []
        for _ in range(steps):
            assert cpos in tape, f"{name}: read unspecified symbolic cell {cpos}!"
            b = tape[cpos]
            w, dr, nq = tm[q][b]
            used.append((q, b, cpos))
            tape[cpos] = w
            cpos += (-dr if mir else dr)
            q = nq
            if q == HALT:
                break
        return q, cpos, tape, used

    # (A) J=9 left-to-right preamble (10 steps): (qJ, 0) on 1010 -> (qA, 4) on 0101
    q, cpos, tape, used_pre = run_canon_segment(q_j, 0, {0: 1, 1: 0, 2: 1, 3: 0}, 10)
    assert (q, cpos) == (q_a, 4) and [tape[i] for i in range(4)] == [0, 1, 0, 1]
    assert used_pre[0] == (q_j, 1, 0) and used_pre[1] == (q_top1, 0, 1)
    assert used_pre[2][0] == q_f  # Confirms universal (phase(d)+1, 0) -> 1R6 (F) invariance

    # (B) Inductive block loop (8 steps per block j = 2..K-1): (qA, 2) on 0110 -> (qA, 4) on 0101
    q, cpos, tape, used_loop = run_canon_segment(q_a, 2, {0: 0, 1: 1, 2: 1, 3: 0}, 8)
    assert (q, cpos) == (q_a, 4) and [tape[i] for i in range(4)] == [0, 1, 0, 1]
    assert all(0 <= p <= 3 for _, _, p in used_loop)

    # (C) Right-end epilogue (5 steps at j = K): (qA, 2) on 0100 -> (qS, -1) on 0010
    q, cpos, tape, _ = run_canon_segment(q_a, 2, {0: 0, 1: 1, 2: 0, 3: 0}, 5)
    assert (q, cpos) == (q_s, -1) and [tape[i] for i in range(4)] == [0, 0, 1, 0]
    # Total J=9 sweep steps for all K >= 2: 10 + 8*(K - 2) + 5 = 8K - 1.

    # (D) Counter-increment prefixes and framed halts (exact Sigma = K = h_final + 1)
    if not mir:
        # F2 Visit 1 (0 -> 1): 4 steps -> total 8K + 3
        q, cpos, tape, _ = run_canon_segment(q_exit, -2, {-3: 0, -2: 0, -1: 0}, 4)
        assert (q, cpos) == (q_j, 0) and [tape[-3], tape[-2], tape[-1]] == [1, 0, 0]
        # F2 Visit 2 (1 -> HALT): 2 steps, clears bit -3 -> 0 -> exact Sigma = K = h_final + 1
        q, cpos, tape, _ = run_canon_segment(q_exit, -2, {-3: 1, -2: 0, -1: 0}, 2)
        assert (q, cpos) == (HALT, -2) and [tape[-3], tape[-2], tape[-1]] == [0, 0, 0]
    else:
        # F4 Visit 1 (00 -> 01) & Visit 3 (10 -> 11): 4 steps (never reads -4) -> total 8K + 3
        q, cpos, tape, _ = run_canon_segment(q_exit, -2, {-3: 0, -2: 0, -1: 0}, 4)
        assert (q, cpos) == (q_j, 0) and [tape[-3], tape[-2], tape[-1]] == [1, 0, 0]
        # F4 Visit 2 (01 -> 10): 6 steps -> total 8K + 5
        q, cpos, tape, _ = run_canon_segment(q_exit, -2, {-4: 0, -3: 1, -2: 0, -1: 0}, 6)
        assert (q, cpos) == (q_j, 0) and [tape[-4], tape[-3], tape[-2], tape[-1]] == [1, 0, 0, 0]
        # F4 Visit 4 (11 -> HALT): 3 steps, clears -4 and -3 -> 0 -> exact Sigma = K = h_final + 1
        q, cpos, tape, _ = run_canon_segment(q_exit, -2, {-4: 1, -3: 1, -2: 0, -1: 0}, 3)
        assert (q, cpos) == (HALT, -3) and [tape[-4], tape[-3], tape[-2], tape[-1]] == [0, 0, 0, 0]


def verify_e2e_halt_tnf(
    name: str,
    tm: list[list[tuple[int, int, int]]],
    mir: bool,
    q_exit: int,
    ports: dict[int, tuple[int, int]],
) -> tuple[int, int]:
    """Literal end-to-end halting trace directly on the canonical TNF table from [0], h = 1."""
    canon_init = {-4, 2} if mir else {2}
    tape = {(-p if mir else p) for p in canon_init}
    head = 1 if mir else -1
    q = ports[Q_S][0]
    visits = 0
    for step in range(1, 10_000):
        b = int(head in tape)
        if q == q_exit and b == 0:
            visits += 1
        w, dr, nq = tm[q][b]
        if w:
            tape.add(head)
        else:
            tape.discard(head)
        head += dr
        if nq == HALT:
            assert visits == 2
            canon_final = {(-p if mir else p) for p in tape}
            pos_bits = sorted(p for p in canon_final if p >= 0)
            K = len(pos_bits)
            assert pos_bits == [2 * j for j in range(K)]
            assert len(canon_final) == K  # Exact Sigma = K = h_final + 1 (0 left bits remain)
            return step, K
        q = nq
    raise AssertionError(f"{name}: end-to-end halt test did not halt")


# ---------------------------------------------------------------------------
# 4. Exact rational arithmetic audit (d = 2, 3, 4 and d = 5 companion extension)
# ---------------------------------------------------------------------------
def check_rational_bounds() -> None:
    c = Fraction(11, 10)
    f4v = lambda k: 165 * (c**k - 1)

    # hzyhhzy Sec. 4 h^3 threshold (d in {2,3,4}: d+1 <= 5, h >= 8192, k = floor(8192/30) = 273)
    k_hzy = 8192 // 30
    assert k_hzy == 273
    assert 15 * c**k_hzy > (30 * (k_hzy + 1)) ** 3
    assert c > Fraction(k_hzy + 2, k_hzy + 1) ** 3

    # hzyhhzy Sec. 6.3 invariant preservation (b >= 4 => m = b^2 >= 16 => m+2 <= (9/8)*b^2)
    assert 5 * Fraction(18, 16) < 16
    assert Fraction(18, 16) < 2

    # Family 1 (F2) Pass 1 (x0 = 4, s = 5, h >= 333)
    assert 5 * (4 * 5 + 4) <= 333
    k1 = (333 - 5 * 20) // 15
    h1 = int(f4v(k1))
    assert k1 == 15 and h1 == 524 and 5 * (3 * 5 + 4) <= h1
    k2 = (h1 - 5 * 15) // 15
    h2 = int(f4v(k2))
    assert k2 == 29 and h2 == 2452 and 5 * (2 * 5 + 4) <= h2
    k3 = (h2 - 5 * 10) // 15
    h3 = int(f4v(k3))
    assert k3 == 160 and h3 > max(8192, 32 * 11 * 11 * 14)

    # Family 2 LPRSS26_F4 Pass 2 (x0 = 17, s = 18, h = 964)
    assert 5 * (4 * 18 + 4) <= 964
    k1 = (964 - 5 * 72) // 15
    h1 = int(f4v(k1))
    assert k1 == 40 and h1 == 7302 and 5 * (3 * 18 + 4) <= h1
    k2 = (h1 - 5 * 54) // 15
    h2 = int(f4v(k2))
    assert k2 == 468 and h2 > max(8192, 32 * 37 * 37 * 58) > 32 * 37 * 37 * 40

    # Reflected-Pass Amplification Lemma (all K >= 1500, d in {2,3,4})
    assert f4v(32) > 90 * (32 + 3)
    step1_delta = Fraction(165, 10) * c**32
    assert Fraction(34837, 100) < step1_delta < Fraction(34838, 100)
    assert step1_delta > 90
    assert f4v(100) > 15000 * (100 + 1)
    assert Fraction(165, 10) * c**100 > 15000
    assert f4v(1000) > 1500**3
    assert Fraction(90001, 90000) ** 3 < Fraction(1001, 1000) ** 3 < c
    assert 32 * (Fraction(1, 15) + Fraction(6, 1500)) ** 3 < 1
    assert 1500**3 > 8192

    for K in range(1500, 3001):
        x0 = K // 30
        s = x0 + 1
        assert 5 * (4 * s + 4) <= K
        z1 = K - 20 * s
        k1 = z1 // 15
        assert z1 >= 480 and k1 >= 32 and k1 > Fraction(K, 45) - 3 and f4v(k1) > 2 * K
        z2_lo = 2 * K - 15 * s
        k2_lo = z2_lo // 15
        assert z2_lo > K and k2_lo >= K // 15 >= 100 and f4v(k2_lo) > 1000 * K
        z3_lo = 1000 * K - 10 * s
        k3_lo = z3_lo // 15
        assert z3_lo > 999 * K and k3_lo >= 60 * K >= 90000
        assert 32 * (2 * x0 + 3) ** 2 * (2 * s + 4) < K**3

    # d = 5 companion extension (BB(34), BB(35): d+1 = 6, c5 = 13/12, h >= 11304, K >= 2400, floor(K/36))
    c5 = Fraction(13, 12)
    f4v5 = lambda k: 234 * (c5**k - 1)
    assert 18 * c5**314 > (36 * 315) ** 3 and c5 > Fraction(316, 315) ** 3
    assert 6 * Fraction(18, 16) < 16
    assert f4v5(43) > 108 * (43 + 3) and Fraction(234, 12) * c5**43 > 108
    assert f4v5(133) > 18000 * (133 + 1) and Fraction(234, 12) * c5**133 > 18000
    assert f4v5(1200) > 2400**3 and Fraction(1201, 1200) ** 3 < c5
    assert 32 * (Fraction(1, 18) + Fraction(6, 2400)) ** 3 < 1 and 2400**3 > 11304

    v5_f2, h5_f2 = [5 * i for i in range(6)], 8
    for _ in range(400):
        v5_f2, h5_f2 = lprss_advance(v5_f2, h5_f2, 5)
    assert h5_f2 == 1464 and v5_f2[:6] == [0, 5, 10, 15, 20, 24]
    k1_5 = (1464 - 6 * 20) // 18
    h1_5 = int(f4v5(k1_5))
    k2_5 = (h1_5 - 6 * 15) // 18
    assert k1_5 == 74 and k2_5 == 4838 and int(f4v5(600)) > max(11304, 32 * 11 * 11 * 14)

    v5_f4, h5_f4 = [0, 5], 4
    for _ in range(20_000):
        v5_f4, h5_f4 = lprss_advance(v5_f4, h5_f4, 5)
        assert v5_f4
    assert h5_f4 == 5436 and (h5_f4 + 1) // 36 == 151


# ---------------------------------------------------------------------------
# 5. Lean 4 source hygiene & #print axioms auditing
# ---------------------------------------------------------------------------
def strip_lean_comments(src: str) -> str:
    no_block = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    return re.sub(r"--[^\n]*", "", no_block)


def check_lean_hygiene() -> None:
    forbidden = (
        r"\bsorry\b",
        r"\baxiom\b",
        r"\bnative_decide\b",
        r"\badmit\b",
        r"\bunsafe\b",
        r"\bimplemented_by\b",
    )
    for fname in LEAN_FILES:
        cleaned = strip_lean_comments((LEAN_DIR / fname).read_text(encoding="utf-8"))
        for pat in forbidden:
            assert not re.search(pat, cleaned), f"Forbidden token {pat!r} found in {fname}"


def parse_axiom_records(stdout: str) -> list[tuple[str, set[str]]]:
    records: list[str] = []
    for raw_line in stdout.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        if line.startswith("'"):
            records.append(line)
        else:
            assert records, f"Unexpected non-record Lean output line: {raw_line!r}"
            records[-1] += " " + line

    parsed: list[tuple[str, set[str]]] = []
    for rec in records:
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", rec)
        m_some = re.match(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", rec)
        assert m_none or m_some, f"Unrecognized Lean output record: {rec!r}"
        if m_none:
            parsed.append((m_none.group(1), set()))
        else:
            thm = m_some.group(1)
            axs = {a.strip() for a in m_some.group(2).split(",") if a.strip()}
            parsed.append((thm, axs))
    return parsed


def audit_axioms_text(stdout_text: str) -> tuple[int, int]:
    proofs_clean = strip_lean_comments((LEAN_DIR / "BB25_32_Proofs.lean").read_text(encoding="utf-8"))
    expected = re.findall(r"^\s*#print\s+axioms\s+(\S+)\s*$", proofs_clean, flags=re.MULTILINE)
    records = parse_axiom_records(stdout_text)
    assert len(expected) == EXPECTED_AXIOM_COUNT, f"Expected {EXPECTED_AXIOM_COUNT} directives, got {len(expected)}"
    assert len(records) == EXPECTED_AXIOM_COUNT, f"Expected {EXPECTED_AXIOM_COUNT} axiom records, got {len(records)}"

    zero_axiom = 0
    for exp_thm, (act_thm, axs) in zip(expected, records):
        assert exp_thm == act_thm, f"Theorem order mismatch: {exp_thm} vs {act_thm}"
        bad = axs - ALLOWED_AXIOMS
        assert not bad, f"Disallowed axioms on {act_thm}: {bad}"
        if not axs:
            zero_axiom += 1
    return len(records), zero_axiom


def run_lean_cold(lean_bin: str) -> tuple[int, int]:
    ver = subprocess.run([lean_bin, "--version"], capture_output=True, text=True, check=True).stdout.strip()
    assert ver.startswith("Lean (version 4.36.0,"), f"Expected Lean 4.36.0, got: {ver!r}"
    with tempfile.TemporaryDirectory(prefix="bb25_32_lean_") as build_dir:
        env = dict(os.environ, LEAN_PATH=build_dir)
        for mod in ("MacroReturnKernel", "LPrSSMacro"):
            r = subprocess.run(
                [lean_bin, "-DwarningAsError=true", "-o", os.path.join(build_dir, f"{mod}.olean"), str(LEAN_DIR / f"{mod}.lean")],
                cwd=str(LEAN_DIR), env=env, capture_output=True, text=True, timeout=180,
            )
            assert r.returncode == 0, f"Lean failed on {mod}.lean:\n{r.stdout}\n{r.stderr}"
            assert r.stderr.strip() == "", f"Unexpected stderr on {mod}.lean:\n{r.stderr}"
            assert r.stdout.strip() == "", f"Unexpected stdout on {mod}.lean:\n{r.stdout}"
        r_main = subprocess.run(
            [lean_bin, "-DwarningAsError=true", str(LEAN_DIR / "BB25_32_Proofs.lean")],
            cwd=str(LEAN_DIR), env=env, capture_output=True, text=True, timeout=300,
        )
        assert r_main.returncode == 0, f"Lean failed on BB25_32_Proofs.lean:\n{r_main.stdout}\n{r_main.stderr}"
        assert r_main.stderr.strip() == "", f"Unexpected stderr on BB25_32_Proofs.lean:\n{r_main.stderr}"
        return audit_axioms_text(r_main.stdout)


def main() -> None:
    parser = argparse.ArgumentParser(description="Verify BB(25, 26, 28, 29, 31, 32) LPrSS self-reflection bundle.")
    parser.add_argument("--with-lean", action="store_true", help="Compile all Lean 4.36.0 modules in a temp dir and audit #print axioms.")
    parser.add_argument("--lean", default=os.environ.get("LEAN", "lean"), help="Path to Lean 4.36.0 executable (default: $LEAN or 'lean').")
    parser.add_argument("--audit-lean-stdout", type=Path, default=None, help="Audit #print axioms from captured Lean stdout file.")
    args = parser.parse_args()

    t0 = time.perf_counter()
    lean_main = (LEAN_DIR / "BB25_32_Proofs.lean").read_text(encoding="utf-8")

    print("[1/5] Checking tables, Lean agreement, strict 1RB-TNF, 23+4d local(d), left-wall & small(d)...")
    parsed_tms: dict[str, list[list[tuple[int, int, int]]]] = {}
    total_small = 0
    for name, stem, lean_def, Q, d, mir, q_exit, _q_j, _q_top1, ports, _bt, _v0, _h0, _cp in CHAMPIONS:
        code = (TABLES_DIR / f"{stem}.bbchallenge.txt").read_text(encoding="utf-8").strip()
        assert code == extract_lean_str_def(lean_main, f"{lean_def}_str"), f"{name}: string mismatch vs Lean"
        tm = parse_tnf(code)
        assert len(tm) == Q
        assert tm == extract_lean_tm_def(lean_main, lean_def), f"{name}: TM mismatch vs Lean"
        verify_strict_tnf(name, code, tm, d, mir)
        n_loc = verify_local_and_left_guard_tnf(name, tm, d, mir, q_exit, ports)
        assert n_loc == 23 + 4 * d
        total_small += verify_small_rounds_tnf(tm, d, mir, q_exit, ports)
        parsed_tms[name] = tm
    print(f"      PASS (6/6 tables match Lean verbatim, strict 1RB-TNF, local(d), min_pos>=-2, {total_small:,} small(d) rounds).")

    print("[2/5] Checking all-K (K >= 2) symbolic J=9 reflection, framed halts (Sigma = h+1) & E2E halts...")
    for name, _stem, _ld, _Q, _d, mir, q_exit, q_j, q_top1, ports, _bt, _v0, _h0, _cp in CHAMPIONS:
        tm = parsed_tms[name]
        verify_symbolic_j9_and_hooks_tnf(name, tm, mir, q_exit, q_j, q_top1, ports)
        _e2e_t, _e2e_ones = verify_e2e_halt_tnf(name, tm, mir, q_exit, ports)
    print("      PASS (6/6 closed-form 8K-1 / 8K+3 / 8K+5 reflection, 2t/3t halts, exact Sigma = h_final + 1).")

    print("[3/5] Running literal blank-tape (0^infinity, A@0) binary simulations on all 6 TNF tables...")
    for name, _stem, _ld, _Q, d, mir, q_exit, _q_j, _q_top1, ports, boot_t, v0, h0, exp in CHAMPIONS:
        tm = parsed_tms[name]
        q_s, q_t = ports[Q_S][0], ports[Q_T][0]
        q, head, tape = 0, 0, set()
        for _ in range(boot_t):
            w, dr, q = tm[q][int(head in tape)]
            assert q != HALT
            if w:
                tape.add(head)
            else:
                tape.discard(head)
            head += dr
        assert q == q_s
        origin = max(tape) if mir else min(tape)
        check_tnf_shape(tape, head, origin, mir, v0, h0, d, left_guard=set())
        tot = boot_t
        v, h = list(v0), h0

        if name == "LPRSS26_F4":
            r1 = 0
            while v:
                head, v, h, stp = run_tnf_one_round(tm, q_s, q_t, q_exit, tape, head, origin, mir, v, h, d, set())
                tot += stp
                r1 += 1
            assert r1 == 14 and h == 18 and tot == 1474
            q = q_exit
            v1_t = 0
            while True:
                w, dr, q = tm[q][int(head in tape)]
                assert q != HALT
                if w:
                    tape.add(head)
                else:
                    tape.discard(head)
                head += dr
                v1_t += 1
                if q == q_s and v1_t >= 5:
                    break
            assert v1_t == 155 and tot + v1_t == 1629
            tot += v1_t
            v, h = [2 * i for i in range(19)], 19
            check_tnf_shape(tape, head, origin, mir, v, h, d, left_guard={-3})
            for _ in range(400):
                head, v, h, stp = run_tnf_one_round(tm, q_s, q_t, q_exit, tape, head, origin, mir, v, h, d, {-3})
                tot += stp
            assert (len(v), h, v[:19]) == exp
            Q17 = [2 * i for i in range(18)]
            grown, hg = lprss_advance(Q17 + [2], h, 2)
            assert grown[:73] == [x + j for j in range(4) for x in Q17] + [4] and hg > h
        else:
            for _ in range(400):
                head, v, h, stp = run_tnf_one_round(tm, q_s, q_t, q_exit, tape, head, origin, mir, v, h, d, set())
                tot += stp
            if mir:
                exp_len, exp_h400, exp_h20k = exp
                assert (len(v), h) == (exp_len, exp_h400)
                va, ha = list(v), h
                for _ in range(400, 20_000):
                    va, ha = lprss_advance(va, ha, d)
                    assert va
                assert ha == exp_h20k
            else:
                exp_len, exp_h, exp_v7 = exp
                assert (len(v), h, v[:7]) == (exp_len, exp_h, exp_v7)
                Q4 = [d * i for i in range(5)]
                assert v[:5] == Q4 and v[5] >= 2
                grown, hg = lprss_advance(Q4 + [2], h, d)
                assert grown[:21] == [x + j for j in range(4) for x in Q4] + [4] and hg > h
    print("      PASS (all 6 blank-tape boots, 400-round binary checkpoints, LPRSS26_F4 Pass 1+V1+Pass 2 & 20k-round replays).")

    print("[4/5] Auditing exact rational proof inequalities (d = 2, 3, 4 for K >= 1500, and d = 5 for K >= 2400)...")
    check_rational_bounds()
    print("      PASS (all 4-Vertex Lemma, Sec. 6.3, Theorem 3 [K=1500..3000 + induction], and d=5 [K>=2400, floor(K/36)] checks).")

    print("[5/5] Checking Lean 4 source hygiene & #print axioms audit...")
    check_lean_hygiene()
    if args.audit_lean_stdout is not None:
        audited, zero_ax = audit_axioms_text(args.audit_lean_stdout.read_text(encoding="utf-8"))
        print(f"      PASS (0 sorry/axiom/native_decide; {audited}/{EXPECTED_AXIOM_COUNT} Lean theorems audited, {zero_ax} axiom-free, standard axioms only).")
    elif args.with_lean:
        audited, zero_ax = run_lean_cold(args.lean)
        print(f"      PASS (Lean 4.36.0 cold build 0 warnings; {audited}/{EXPECTED_AXIOM_COUNT} theorems audited, {zero_ax} axiom-free, standard axioms only).")
    else:
        print("      PASS (Lean source hygiene OK; pass --with-lean or run ./verify.sh for full Lean 4.36.0 kernel check).")

    dt = time.perf_counter() - t0
    print(f"Verification passed in {dt:.2f}s (EXIT 0).")


if __name__ == "__main__":
    main()
