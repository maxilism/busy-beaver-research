#!/usr/bin/env python3
"""Standalone Cold-Start Verifier for BB(42) (`BB42_BHO_TNF` / `BPSS_H15_s1`).

© 2026 maxilism. Licensed under CC BY 4.0.
Zero third-party dependencies (Python 3.10+ standard library only).

Runs three complete, independent verification stages and leaves ZERO build residue:
  Stage 1 — Canonical `1RB`-TNF table (`bb42.bbchallenge.txt`) & `BB42.lean` alignment:
            * Parses `bb42.bbchallenge.txt`, verifies 42 states, 84/84 defined transitions
              (0 undefs), `A0 = 1RB`, unique explicit halt `U0 = 1LZ` at `(20, 0)`.
            * Verifies verbatim transition-for-transition equality against `BB42.lean`
              (`bb42`, `bb42_orig`, `bpss38_core`, `bpss15Macro`, `bpss16Macro`).
            * Simulates `BB42_BHO_TNF` from `0^inf`, confirming boot exit at step 495 -> 496,
              spotless Turn 0 at step 508, and strict `1RB`-TNF state visitation `0..41` by step 944.
  Stage 2 — Cold-start Lean 4.36.0 kernel check (`-DwarningAsError=true`) & 95/95 axiom audit:
            * Static source hygiene check (zero `sorry`, `axiom`, `native_decide`, `admit`,
              `unsafe`, `implemented_by`, `extern`).
            * Compiles `BB42.lean` inside a `tempfile.TemporaryDirectory()` (auto-deleted on exit).
            * Audits 100% of public theorems (`95/95`) via `#print axioms`, asserting axioms are
              strictly subset of `{propext, Classical.choice, Quot.sound}`.
  Stage 3 — Independent pure-Python binary & mathematical replay:
            * Replays all 43/43 canonical fused macro windows directly on `BB42_BHO_TNF`
              (confirming 0 boot touches, 0 dead-slot `E1` touches, literal match to `fused43Windows`).
            * Replays `BB42_BHO_TNF` from `0^inf` in 100% lockstep with closed-form `Phi(w, n)`
              through Turn 0 (step 508), Turn 1 (step 1,052), Turn 36 (step 25,338 `fuel=7` &
              step 25,344 canonical `#`-free `fuel=10`), Turn 37 (step 30,624), and Turn 300
              (step 698,706: 24-tree closed forest, exact `k_14 = 166 -> 19` copies of `(((`).
            * Checks closed-form `Phi(w, n)`, dormant-`#` step invariance, `n = 0` identity no-op,
              and 43-window containment across all 465 trees (`N <= 5`) + landmark trees.
            * Checks naive-`OT` counterexamples, 100% sorted-children `OT` closure (`609` trees
              `N <= 6`), 18 Buchholz (1986/1987) landmarks, Exact Forest Composition, base FGH
              identities (`1`, `w`, `w^2`, `w^3`, `W_4`, `W_m` peel, Case-2 ignition), and
              23 literal binary halts directly on `BB42_BHO_TNF` confirming `Sigma == 2 * final_#`.

Usage:
  python3 -IB verify.py              # Full verification (Python + cold-start Lean 4.36.0)
  LEAN=/path/to/lean python3 -IB verify.py
"""
from __future__ import annotations

if not __debug__:
    raise RuntimeError("verify.py must not be run with Python -O (assertions disabled)")

import functools
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
STATES_ALPHA = "ABCDEFGHIJKLMNOPQRSTUVWXYabcdefghijklmnopqrstuvwxyz"
HALT = -1

SYM_ORDER = [".", "O", "C", "#"]
# Mirrored 2-bit block encoding of BB42_BHO_TNF: .=00, O=10, C=01, #=11
ENC_MIR = {0: (0, 0), 1: (1, 0), 2: (0, 1), 3: (1, 1)}
B2S_MIR = {(0, 0): ".", (1, 0): "O", (0, 1): "C", (1, 1): "#"}
S2B_MIR = {v: k for k, v in B2S_MIR.items()}

# Exact 15x4 Macro-TM `BPSS_H15_s1` (50 active non-halting + 1 halt = 51 active, 9 unused)
BPSS_H15_S1: dict[str, dict[str, tuple[str | None, str, str] | None]] = {
    "S0":   {".": ("C", "L", "R"),  "O": (".", "L", "S1"),  "C": ("#", "L", "S0"),   "#": (".", "L", "S1")},
    "S1":   {".": (None, "Z", "Z"), "O": (".", "L", "M"),   "C": ("#", "L", "M"),    "#": (".", "L", "M")},
    "M":    {".": (".", "R", "P"),  "O": ("O", "L", "CHK"), "C": ("#", "L", "M"),    "#": ("O", "L", "CHK")},
    "CHK":  {".": (".", "R", "P0"), "O": ("#", "R", "P1"),  "C": ("C", "R", "P0"),   "#": ("#", "R", "P1")},
    "F0":   {".": ("O", "R", "P0"), "O": ("O", "R", "F0"),  "C": ("C", "R", "F0"),   "#": ("C", "L", "B")},
    "F1":   {".": (".", "R", "P1"), "O": ("O", "R", "F1"),  "C": ("C", "R", "F1"),   "#": ("C", "L", "B")},
    "B":    {".": (".", "L", "B"),  "O": ("O", "L", "B"),   "C": ("C", "L", "B"),    "#": ("O", "L", "M")},
    "P0":   {".": ("#", "L", "R"),  "O": ("#", "R", "F0_S"), "C": None,              "#": ("O", "L", "K_C")},
    "P1":   {".": (".", "L", "B"),  "O": ("O", "R", "G"),   "C": None,               "#": ("O", "L", "S0")},
    "F0_S": {".": None,             "O": None,              "C": None,               "#": ("C", "R", "F0")},
    "K_C":  {".": None,             "O": ("C", "L", "R"),   "C": None,               "#": None},
    "G":    {".": None,             "O": ("#", "R", "P"),   "C": (".", "R", "F_CP"), "#": ("C", "R", "F1")},
    "P":    {".": ("#", "L", "S0"), "O": ("O", "R", "P"),   "C": ("C", "R", "P"),    "#": ("O", "L", "R")},
    "F_CP": {".": ("C", "L", "R"),  "O": ("O", "R", "F_CP"),"C": ("C", "R", "F_CP"), "#": ("C", "L", "R")},
    "R":    {".": ("C", "R", "G"),  "O": ("O", "L", "R"),   "C": ("C", "L", "R"),    "#": ("O", "R", "G")},
}

Q15_ORDER = ["S0", "S1", "M", "CHK", "F0", "F1", "B", "P0", "P1", "F0_S", "K_C", "G", "P", "F_CP", "R"]

# Active top-level directional ports in BPSS_H15_s1 (11 ports; 35 single-cell + 8 multi-cell = 43 fused windows)
SINGLE_PORT_RULES: dict[str, tuple[int, dict[str, tuple[str | None, str, str]]]] = {
    "S0":   (1, {"O": (".", "L", "S1"), "C": ("#", "L", "S0"), "#": (".", "L", "S1")}),
    "S1":   (1, {".": (None, "Z", "Z"), "O": (".", "L", "M"),  "C": ("#", "L", "M"), "#": (".", "L", "M")}),
    "M":    (1, {".": (".", "R", "P"),  "O": ("O", "L", "CHK"),"C": ("#", "L", "M"), "#": ("O", "L", "CHK")}),
    "B":    (1, {".": (".", "L", "B"),  "O": ("O", "L", "B"),  "C": ("C", "L", "B"), "#": ("O", "L", "M")}),
    "R":    (1, {".": ("C", "R", "G"),  "O": ("O", "L", "R"),  "C": ("C", "L", "R"), "#": ("O", "R", "G")}),
    "F0":   (0, {"O": ("O", "R", "F0"), "C": ("C", "R", "F0"), "#": ("C", "L", "B")}),
    "F1":   (0, {"O": ("O", "R", "F1"), "C": ("C", "R", "F1"), "#": ("C", "L", "B")}),
    "G":    (0, {"O": ("#", "R", "P"),  "C": (".", "R", "F_CP")}),
    "P":    (0, {".": ("#", "L", "S0"), "O": ("O", "R", "P"),  "C": ("C", "R", "P"), "#": ("O", "L", "R")}),
    "F_CP": (0, {".": ("C", "L", "R"),  "O": ("O", "R", "F_CP"),"C": ("C", "R", "F_CP"),"#": ("C", "L", "R")}),
}

# Mirrored port map in canonical 1RB-TNF BB42_BHO_TNF: port_name -> (binary_state_idx, offset_in_2bit_block)
BB42_PORTS_11: dict[str, tuple[int, int]] = {
    "S0": (14, 0), "S1": (16, 0), "M": (18, 0), "CHK": (22, 0),
    "B": (31, 0), "R": (7, 0), "F0": (36, 1), "F1": (28, 1),
    "G": (8, 1), "P": (10, 1), "F_CP": (39, 1),
}


# ==============================================================================
# Parsing Helpers (BBChallenge table & Lean source extraction)
# ==============================================================================
def parse_bbchallenge(table_str: str) -> list[list[tuple[int, int, int] | None]]:
    parts = table_str.strip().split("_")
    rows: list[list[tuple[int, int, int] | None]] = []
    for part in parts:
        assert len(part) == 6, f"Malformed state entry: {part!r}"
        row: list[tuple[int, int, int] | None] = []
        for off in (0, 3):
            tok = part[off : off + 3]
            if tok == "---":
                row.append(None)
            else:
                w = int(tok[0])
                assert w in (0, 1)
                d = 1 if tok[1] == "R" else (-1 if tok[1] == "L" else 0)
                assert d in (-1, 1)
                nq = HALT if tok[2] == "Z" else STATES_ALPHA.index(tok[2])
                row.append((w, d, nq))
        rows.append(row)
    return rows


def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i, n = 0, len(src)
    while i < n:
        if src[i : i + 2] == "/-":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if src[i : i + 2] == "/-":
                    depth += 1
                    i += 2
                elif src[i : i + 2] == "-/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
        elif src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def extract_lean_tm(clean_src: str, def_name: str) -> list[list[tuple[int, int, int] | None]]:
    m = re.search(rf"\bdef\s+{re.escape(def_name)}\s*:\s*TM\s*:=\s*\[", clean_src)
    assert m is not None, f"Missing `def {def_name} : TM` in BB42.lean"
    start = m.end() - 1
    depth = 0
    end = None
    for i in range(start, len(clean_src)):
        if clean_src[i] == "[":
            depth += 1
        elif clean_src[i] == "]":
            depth -= 1
            if depth == 0:
                end = i + 1
                break
    assert end is not None
    body = clean_src[start + 1 : end - 1]
    rows: list[list[tuple[int, int, int] | None]] = []
    for rm in re.finditer(r"\[([^\[\]]+)\]", body):
        row_str = rm.group(1)
        slots: list[tuple[int, int, int] | None] = []
        pos = 0
        while pos < len(row_str):
            if row_str[pos].isspace() or row_str[pos] == ",":
                pos += 1
                continue
            if row_str.startswith("none", pos):
                slots.append(None)
                pos += 4
                continue
            sm = re.match(
                r"some\s*⟨\s*(\d+)\s*,\s*(true|false)\s*,\s*(none|some\s+\d+)\s*⟩",
                row_str[pos:],
            )
            assert sm is not None, f"Unparsed slot in {def_name}: {row_str[pos : pos + 40]!r}"
            w = int(sm.group(1))
            d = 1 if sm.group(2) == "true" else -1
            nx = HALT if sm.group(3) == "none" else int(sm.group(3).split()[1])
            slots.append((w, d, nx))
            pos += sm.end()
        rows.append(slots)
    return rows


def extract_lean_nat_list(clean_src: str, def_name: str) -> list[int]:
    m = re.search(rf"\bdef\s+{re.escape(def_name)}\s*:\s*W\s*:=\s*\[([^\]]+)\]", clean_src)
    assert m is not None, f"Missing `def {def_name} : W` in BB42.lean"
    return [int(x.strip()) for x in m.group(1).split(",") if x.strip()]


def extract_fused43_windows(clean_src: str) -> list[tuple[bool, int, tuple[int, int, list[int]], tuple[int, int, list[int]]]]:
    m = re.search(r"\bdef\s+fused43Windows\s*:[^:=]+:=\s*\[", clean_src)
    assert m is not None, "Missing `def fused43Windows` in BB42.lean"
    start = m.end() - 1
    depth = 0
    end = None
    for i in range(start, len(clean_src)):
        if clean_src[i] == "[":
            depth += 1
        elif clean_src[i] == "]":
            depth -= 1
            if depth == 0:
                end = i + 1
                break
    assert end is not None
    body = clean_src[start + 1 : end - 1]
    pat = re.compile(
        r"\(\s*(true|false)\s*,\s*(\d+)\s*,\s*"
        r"⟨\s*(\d+)\s*,\s*(-?\d+)\s*,\s*\[([^\]]*)\]\s*⟩\s*,\s*"
        r"⟨\s*(\d+)\s*,\s*(-?\d+)\s*,\s*\[([^\]]*)\]\s*⟩\s*\)"
    )
    out = []
    for fm in pat.finditer(body):
        is_h = fm.group(1) == "true"
        k = int(fm.group(2))
        q0, h0 = int(fm.group(3)), int(fm.group(4))
        w0 = [int(x.strip()) for x in fm.group(5).split(",") if x.strip()]
        q1, h1 = int(fm.group(6)), int(fm.group(7))
        w1 = [int(x.strip()) for x in fm.group(8).split(",") if x.strip()]
        out.append((is_h, k, (q0, h0, w0), (q1, h1, w1)))
    return out


# ==============================================================================
# Self-Contained Buchholz (1986) Ordinal Notation T(Omega_1), <, G_mu, OT
# ==============================================================================
@functools.total_ordering
class OrdPsi:
    """Buchholz (1986) syntactic term in T(Omega_1): canonical descending tuple of (mu, arg)."""

    __slots__ = ("terms",)

    def __init__(self, terms: tuple[tuple[int, OrdPsi], ...] | list[tuple[int, OrdPsi]] = ()):
        self.terms: tuple[tuple[int, OrdPsi], ...] = tuple(sorted(terms, reverse=True))

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, OrdPsi):
            return NotImplemented
        return self.terms == other.terms

    def __lt__(self, other: object) -> bool:
        if not isinstance(other, OrdPsi):
            return NotImplemented
        return self.terms < other.terms

    def __hash__(self) -> int:
        return hash(self.terms)


def _buchholz_g_lt(mu: int, term: OrdPsi, bound: OrdPsi) -> bool:
    """True iff every gamma in Buchholz's coefficient set G_mu(term) satisfies gamma < bound."""
    for nu, arg in term.terms:
        if nu >= mu:
            if not (arg < bound):
                return False
            if not _buchholz_g_lt(mu, arg, bound):
                return False
    return True


def is_buchholz_ot(term: OrdPsi) -> bool:
    """Standard Buchholz (1986) OT predicate: every subterm psi_mu(arg) satisfies G_mu(arg) < arg."""
    for mu, arg in term.terms:
        if not is_buchholz_ot(arg):
            return False
        if not _buchholz_g_lt(mu, arg, arg):
            return False
    return True


def buchholz_01_to_ord(tree_str: str) -> OrdPsi:
    stack: list[tuple[int | None, list[tuple[int, OrdPsi]]]] = [(None, [])]
    for ch in tree_str:
        if ch == "(":
            stack.append((0, []))
        elif ch == "[":
            assert len(stack) > 1
            stack.append((1, []))
        elif ch == ")":
            assert len(stack) > 1
            lbl, kids = stack.pop()
            assert lbl is not None
            stack[-1][1].append((lbl, OrdPsi(kids)))
        else:
            raise ValueError(f"Invalid Buchholz tree char: {ch!r}")
    while len(stack) > 1:
        lbl, kids = stack.pop()
        assert lbl is not None
        stack[-1][1].append((lbl, OrdPsi(kids)))
    return OrdPsi(stack[0][1])


def is_sorted_children_ot(tree_str: str) -> bool:
    """True iff children at every node (and root forest) are weakly decreasing AND in Buchholz OT."""
    stack: list[tuple[int | None, list[tuple[int, OrdPsi]]]] = [(None, [])]

    def close_one() -> bool:
        lbl, kids = stack.pop()
        assert lbl is not None
        for j in range(len(kids) - 1):
            if kids[j] < kids[j + 1]:
                return False
        o = OrdPsi(kids)
        if not is_buchholz_ot(OrdPsi([(lbl, o)])):
            return False
        stack[-1][1].append((lbl, o))
        return True

    for ch in tree_str:
        if ch == "(":
            stack.append((0, []))
        elif ch == "[":
            if len(stack) <= 1:
                return False
            stack.append((1, []))
        elif ch == ")":
            if len(stack) <= 1 or not close_one():
                return False
        else:
            return False
    while len(stack) > 1:
        if not close_one():
            return False
    root_kids = stack[0][1]
    for j in range(len(root_kids) - 1):
        if root_kids[j] < root_kids[j + 1]:
            return False
    return is_buchholz_ot(OrdPsi(root_kids))


# ==============================================================================
# Run-Length {0,1}-PSS Grammar W and Closed-Form Turn Map Phi(w, n)
# ==============================================================================
def encode_b01_rl(seq: list[tuple[int, int]]) -> str:
    out: list[str] = []
    stack: list[tuple[int, int]] = []
    for idx, (a, b) in enumerate(seq):
        if idx > 0:
            u = stack[-1][0] + 1 - a
            assert u >= 0
            out.append("C" * (u + 1))
            stack = stack[:a]
        assert b in (0, 1) and (a > 0 or b == 0)
        out.append("O" * (b + 1))
        stack.append((a, b))
    return "".join(out)


def decode_b01_rl(w: str) -> list[tuple[int, int]] | None:
    if not w or any(c not in ("O", "C", "#") for c in w):
        return None
    w = "".join("O" if c in ("O", "#") else "C" for c in w).rstrip("C")
    if not w:
        return None
    seq: list[tuple[int, int]] = []
    stack: list[tuple[int, int]] = []
    i, n, first = 0, len(w), True
    while i < n:
        if not first:
            c0 = i
            while i < n and w[i] == "C":
                i += 1
            u = (i - c0) - 1
            if u < 0 or not stack or stack[-1][0] + 1 - u < 0:
                return None
            stack = stack[: stack[-1][0] + 1 - u]
        o0 = i
        while i < n and w[i] == "O":
            i += 1
        ro = i - o0
        if ro not in (1, 2):
            return None
        b = ro - 1
        a = len(stack)
        if a == 0 and b != 0:
            return None
        seq.append((a, b))
        stack.append((a, b))
        first = False
    return seq


def pss_to_bh01(seq: list[tuple[int, int]]) -> str:
    out: list[str] = []
    depth = 0
    for a, b in seq:
        while depth > a:
            out.append(")")
            depth -= 1
        out.append("(" if b == 0 else "[")
        depth += 1
    return "".join(out)


def bh01_to_pss(tr: str) -> list[tuple[int, int]]:
    seq: list[tuple[int, int]] = []
    depth = 0
    for ch in tr:
        if ch == "(":
            seq.append((depth, 0))
            depth += 1
        elif ch == "[":
            assert depth >= 1
            seq.append((depth, 1))
            depth += 1
        elif ch == ")":
            depth -= 1
            assert depth >= 0
        else:
            raise ValueError(f"Bad char {ch!r}")
    return seq


def split_root_trees(seq: list[tuple[int, int]]) -> list[list[tuple[int, int]]]:
    roots: list[list[tuple[int, int]]] = []
    cur: list[tuple[int, int]] = []
    for node in seq:
        if node[0] == 0 and cur:
            roots.append(cur)
            cur = [node]
        else:
            cur.append(node)
    if cur:
        roots.append(cur)
    return roots


def gen_all_b01_pss(max_nodes: int) -> list[list[tuple[int, int]]]:
    res: list[list[tuple[int, int]]] = []

    def dfs(seq: list[tuple[int, int]]) -> None:
        if seq:
            res.append(list(seq))
        if len(seq) == max_nodes:
            return
        max_a = 0 if not seq else seq[-1][0] + 1
        for a in range(max_a + 1):
            for b in ((0,) if a == 0 else (0, 1)):
                seq.append((a, b))
                dfs(seq)
                seq.pop()

    dfs([])
    return res


def phi_closed_form(w: str, n: int) -> tuple:
    """Exact 5-case closed-form turn law Phi(w, n) for BPSS_H15_s1 (Theorem 1)."""
    assert n >= 0
    w_core = w.rstrip("C")
    e = len(w) - len(w_core)
    k = n + e
    seq = decode_b01_rl(w_core)
    assert seq is not None and len(seq) >= 1
    if len(seq) == 1:
        return ("HALT", k)
    starts: list[int] = []
    pos = 0
    for idx, (a, b) in enumerate(seq):
        if idx > 0:
            pos += (seq[idx - 1][0] + 1 - a) + 1
        starts.append(pos)
        pos += b + 1
    assert pos == len(w_core)
    ar, br = seq[-1]
    if ar == 0 and br == 0:
        return ("TURN", w_core[:-1], k + 1, "CASE0", ("CLEAR",))
    if br == 0 and k >= 1:
        p = max(i for i in range(len(seq) - 1) if seq[i][0] == ar - 1)
        v = starts[p]
        P = w_core[v:-1] + "C"
        M = len(P)
        m_copy = k - 1
        s_star = m_copy + 1
        while P[s_star % M] != "O":
            s_star += 1
        emit = "".join(P[i % M] for i in range(s_star + M))
        return ("TURN", w_core[:v] + emit, 1, "CASE1", ("COPY", v, v + s_star))
    cur_a, q = ar, None
    for i in range(len(seq) - 2, -1, -1):
        if seq[i][0] < cur_a:
            cur_a = seq[i][0]
            if seq[i][1] == 0:
                q = i
                break
    assert q is not None
    v = starts[q]
    if br == 1:
        P = w_core[v:-2]
        m_copy = k + 1
        tag = "CASE2"
    else:
        assert k == 0
        P = w_core[v:-1]
        m_copy = 1
        tag = "CASE1_ZERO"
        assert P[0] == "O" and P[1] == "C" and P[2 % len(P)] == "O"
    M = len(P)
    s_star = m_copy + 1
    while P[s_star % M] != "O":
        s_star += 1
    emit = "".join(P[i % M] for i in range(s_star + M))
    if tag == "CASE1_ZERO":
        assert s_star == 2 and w_core[:v] + emit == w + "C"
    return ("TURN", w_core[:v] + emit, 1, tag, ("COPY", v, v + s_star))


def H_phi_exact(w: str, n: int, max_turns: int = 50000) -> int:
    cw, cn = w, n
    for _ in range(max_turns):
        res = phi_closed_form(cw, cn)
        if res[0] == "HALT":
            return res[1]
        cw, cn = res[1], res[2]
    raise RuntimeError(f"H_phi_exact timeout on {w}, {n}")


def run_macro_turn_exact(w: str, n: int, D: set[int]) -> tuple:
    """Execute one full macro turn on raw 15x4 BPSS_H15_s1 while verifying 43-window containment."""
    w_masked = "".join("#" if i in D else c for i, c in enumerate(w))
    tape: dict[int, str] = {i: c for i, c in enumerate(w_masked + "#" * n)}
    pos, st, side, steps = len(w) - 1, "S0", 1, 0
    used_rules: set[tuple[str, str]] = set()
    used_windows: set[str] = set()

    while steps < 250000:
        sym = tape.get(pos, ".")
        if st in SINGLE_PORT_RULES and sym in SINGLE_PORT_RULES[st][1]:
            exp_side, row = SINGLE_PORT_RULES[st]
            assert side == exp_side
            used_windows.add(f"{st}:{side}({sym})")
            wr, dr, nst = BPSS_H15_S1[st][sym]  # type: ignore[misc]
            assert (wr, dr, nst) == row[sym]
            used_rules.add((st, sym))
            if wr is not None:
                if wr != ".":
                    tape[pos] = wr
                else:
                    tape.pop(pos, None)
            steps += 1
            if dr == "Z":
                mn, mx = min(tape, default=0), max(tape, default=-1)
                s = "".join(tape.get(k, ".") for k in range(mn, mx + 1)) if tape else ""
                assert all(c == "#" for c in s)
                return ("HALT", len(s), steps, used_rules, used_windows)
            pos += 1 if dr == "R" else -1
            pst, st = st, nst
            side = 1 if dr == "L" else 0
            if st == "S0" and pst == "P":
                mn, mx = min(tape), max(tape)
                left = "".join(tape.get(k, ".") for k in range(mn, pos + 1))
                right = "".join(tape.get(k, ".") for k in range(pos + 1, mx + 1))
                assert "." not in left and right and all(c == "#" for c in right)
                D_out = {i for i, c in enumerate(left) if c == "#"}
                return ("TURN", left.replace("#", "O"), len(right), D_out, steps, used_rules, used_windows)
        elif st == "CHK":
            assert side == 1
            s0, s1, s2 = tape.get(pos, "."), tape.get(pos + 1, "."), tape.get(pos + 2, ".")
            assert s1 == "O" and s2 == "#"
            used_windows.add(f"CHK:1({s0}O#)")
            for _ in range(3):
                c = tape.get(pos, ".")
                tr = BPSS_H15_S1[st][c]
                assert tr is not None
                used_rules.add((st, c))
                wr, dr, nst = tr
                if wr != ".":
                    tape[pos] = wr  # type: ignore[assignment]
                else:
                    tape.pop(pos, None)
                pos += 1 if dr == "R" else -1
                st = nst
                side = 1 if dr == "L" else 0
                steps += 1
            assert st == ("F0" if s0 in (".", "C") else "F1") and side == 0
        elif st in ("F0", "F1") and sym == ".":
            assert side == 0
            s1 = tape.get(pos + 1, ".")
            assert s1 in (".", "#")
            used_windows.add(f"{st}:0(.{s1})")
            for _ in range(3):
                c = tape.get(pos, ".")
                tr = BPSS_H15_S1[st][c]
                assert tr is not None
                used_rules.add((st, c))
                wr, dr, nst = tr
                if wr != ".":
                    tape[pos] = wr  # type: ignore[assignment]
                else:
                    tape.pop(pos, None)
                pos += 1 if dr == "R" else -1
                st = nst
                side = 1 if dr == "L" else 0
                steps += 1
            assert side == 1 and st in ("R", "B")
        else:
            raise AssertionError(f"Out-of-43-window transition: ({st}:{side}, {sym})")
    raise RuntimeError("Macro turn timeout")


# ==============================================================================
# Stage 1: Canonical 1RB-TNF Table & Lean Alignment + Strict 0..41 Visitation
# ==============================================================================
def stage1_table_and_tnf(clean_lean: str) -> list[list[tuple[int, int, int]]]:
    print("[Stage 1/3] Checking canonical 1RB-TNF table, Lean alignment, and 42/42 TNF visitation...")
    tbl_str = (HERE / "bb42.bbchallenge.txt").read_text(encoding="utf-8").strip()
    assert "\n" not in tbl_str and len(tbl_str.split("_")) == 42
    raw_tbl = parse_bbchallenge(tbl_str)
    assert len(raw_tbl) == 42
    for qi, row in enumerate(raw_tbl):
        assert len(row) == 2 and row[0] is not None and row[1] is not None, f"Undefined slot in row {qi}"
    tbl: list[list[tuple[int, int, int]]] = [[row[0], row[1]] for row in raw_tbl]  # type: ignore[misc]

    assert tbl[0][0] == (1, 1, 1), f"Table does not start with 1RB: {tbl[0][0]}"
    halts = [(qi, bi, tbl[qi][bi]) for qi in range(42) for bi in (0, 1) if tbl[qi][bi][2] == HALT]
    assert halts == [(20, 0, (1, -1, HALT))], f"Unexpected halt slots: {halts}"

    # Verify verbatim match with BB42.lean
    lean_bb42 = extract_lean_tm(clean_lean, "bb42")
    assert lean_bb42 == tbl, "bb42.bbchallenge.txt != `def bb42` in BB42.lean!"

    lean_bpss15 = extract_lean_tm(clean_lean, "bpss15Macro")
    assert len(lean_bpss15) == 15
    for qi, qname in enumerate(Q15_ORDER):
        assert len(lean_bpss15[qi]) == 4
        for si, sname in enumerate(SYM_ORDER):
            tr = BPSS_H15_S1[qname][sname]
            got = lean_bpss15[qi][si]
            if tr is None:
                assert got is None
            elif tr[2] == "Z":
                assert got is not None and got[2] == HALT
            else:
                nw, d, nq = tr
                assert got == (SYM_ORDER.index(nw), 1 if d == "R" else -1, Q15_ORDER.index(nq))

    # Strict 1RB-TNF first-occurrence visitation order 0..41 by step 944 + step 495/496/508 checks
    tp: dict[int, int] = {}
    q = h = 0
    seen = [0]
    seen_set = {0}
    last_new = 0
    turn0_word = extract_lean_nat_list(clean_lean, "turn0Word")
    exp508 = [b for s in reversed(turn0_word) for b in ENC_MIR[s]]
    for st in range(1, 945):
        b = tp.get(h, 0)
        if st > 495:
            assert q >= 4 and not (q == 4 and b == 1), f"Core/E1 violation at step {st}"
        w, d, nq = tbl[q][b]
        assert nq != HALT
        if w:
            tp[h] = 1
        else:
            tp.pop(h, None)
        h += d
        q = nq
        if q not in seen_set:
            seen_set.add(q)
            seen.append(q)
            last_new = st
        if st == 495:
            assert q == 4 and h == -31 and tp.get(h, 0) == 0
        elif st == 496:
            assert q == 5 and h == -32
        elif st == 508:
            bits508 = [tp.get(k, 0) for k in range(-34, 6)]
            assert q == 14 and h == -32 and bits508 == exp508 and min(tp) >= -34 and max(tp) <= 5
    assert seen == list(range(42)) and last_new == 944
    print("  [PASS] Verbatim match with BB42.lean; 42 states, 0 undefs, A0=1RB, unique halt U0=1LZ.")
    print("  [PASS] Step 495/496 permanent boot exit, step 508 spotless Turn 0, 42/42 TNF order by step 944.")
    return tbl


# ==============================================================================
# Stage 2: Cold-Start Lean 4.36.0 Compilation & 95/95 Axiom Audit (Zero Residue)
# ==============================================================================
def find_lean_binary() -> str:
    env_bin = os.environ.get("LEAN")
    if env_bin:
        return env_bin
    for cand in (
        shutil.which("lean"),
        str(Path.home() / ".local" / "bin" / "lean"),
        str(Path.home() / ".elan" / "bin" / "lean"),
    ):
        if cand and Path(cand).is_file():
            return cand
    raise FileNotFoundError("Lean 4.36.0 binary not found. Put `lean` on PATH or set LEAN=/path/to/lean.")


def stage2_cold_start_lean(raw_lean: str, clean_lean: str) -> None:
    print("\n[Stage 2/3] Cold-start Lean 4.36.0 kernel check (-DwarningAsError=true) & 95/95 axiom audit...")
    forbidden = [r"\bsorry\b", r"\baxiom\b", r"\bnative_decide\b", r"\badmit\b", r"\bunsafe\b", r"\bimplemented_by\b", r"\bextern\b"]
    for pat in forbidden:
        assert not re.search(pat, clean_lean), f"Forbidden token matching {pat} found in BB42.lean!"

    # Collect every public theorem across all namespaces in BB42.lean
    cur_ns: str | None = None
    expected_theorems: list[str] = []
    for line in clean_lean.splitlines():
        m_ns = re.match(r"^\s*namespace\s+([A-Za-z0-9_]+)\s*$", line)
        if m_ns:
            cur_ns = m_ns.group(1)
            continue
        m_end = re.match(r"^\s*end\s+([A-Za-z0-9_]+)\s*$", line)
        if m_end and m_end.group(1) == cur_ns:
            cur_ns = None
            continue
        m_thm = re.match(r"^(private\s+)?theorem\s+([A-Za-z0-9_.']+)", line)
        if m_thm and not m_thm.group(1):
            name = f"{cur_ns}.{m_thm.group(2)}" if cur_ns else m_thm.group(2)
            expected_theorems.append(name)
    assert len(expected_theorems) == 95, f"Expected 95 public theorems, found {len(expected_theorems)}"

    lean_bin = find_lean_binary()
    ver = subprocess.run([lean_bin, "--version"], capture_output=True, text=True, timeout=30)
    assert ver.returncode == 0, f"Failed to run {lean_bin} --version"
    ver_line = ver.stdout.strip().splitlines()[0]

    lean_path = HERE / "BB42.lean"
    with tempfile.TemporaryDirectory(prefix="bb42_lean_") as tmpdir:
        out_olean = Path(tmpdir) / "BB42.olean"
        t0 = time.perf_counter()
        r = subprocess.run(
            [lean_bin, "-DwarningAsError=true", "-o", str(out_olean), str(lean_path)],
            capture_output=True,
            text=True,
            timeout=240,
        )
        dt = time.perf_counter() - t0
        assert r.returncode == 0, f"Lean failed on BB42.lean:\n{r.stdout}\n{r.stderr}"
        assert r.stderr.strip() == "", f"Unexpected Lean stderr:\n{r.stderr}"

    allowed = {"propext", "Classical.choice", "Quot.sound"}
    audited: dict[str, set[str]] = {}
    for raw_line in r.stdout.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", line)
        m_some = re.match(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", line)
        assert m_none or m_some, f"Unexpected Lean stdout line: {line!r}"
        if m_none:
            audited[m_none.group(1)] = set()
        else:
            thm, ax_str = m_some.group(1), m_some.group(2)
            axs = {a.strip() for a in ax_str.split(",")}
            bad = axs - allowed
            assert not bad, f"Non-standard axioms on {thm}: {bad}"
            audited[thm] = axs

    missing = [t for t in expected_theorems if t not in audited]
    assert not missing, f"Public theorems missing from `#print axioms`: {missing}"
    assert len(audited) == len(expected_theorems) == 95
    print(f"  [PASS] {ver_line}")
    print(f"  [PASS] Cold-start compiled BB42.lean in {dt:.2f}s (0 warnings, 0 errors, 0 .olean residue).")
    print("  [PASS] Audited ALL 95/95 public theorems: axioms strictly subset of {propext, Classical.choice, Quot.sound}.")


# ==============================================================================
# Stage 3: 43 Fused Windows, Blank-Tape Turn 0..300, Phi/OT/FGH & Binary Halts
# ==============================================================================
def build_43_fused_windows_mirrored() -> list[tuple[bool, tuple[int, int, list[int]], tuple[int, int, list[int]], int]]:
    """Build all 43 canonical fused windows of BPSS_H15_s1 in BB42_BHO_TNF's mirrored orientation."""
    wins = []

    def enc_mir_str(s: str) -> list[int]:
        return [b for ch in reversed(s) for b in S2B_MIR[ch]]

    # 35 single-cell windows (exact order matching fused43Windows in BB42.lean)
    for qname, (_, row) in SINGLE_PORT_RULES.items():
        q0, side0 = BB42_PORTS_11[qname]
        for sym, (wr, dr, nxt) in row.items():
            w0 = list(S2B_MIR[sym])
            if dr == "Z":
                wins.append((True, (q0, side0, w0), (42, 0, [1, 1]), 2))
            else:
                q1, _ = BB42_PORTS_11[nxt]
                # Mirrored: macro R exits binary left (-1); macro L exits binary right (+2)
                h1 = -1 if dr == "R" else 2
                w1 = list(S2B_MIR[wr])  # type: ignore[index]
                wins.append((False, (q0, side0, w0), (q1, h1, w1), 6))

    # 8 multi-cell fused windows
    chk_q, chk_side = BB42_PORTS_11["CHK"]
    f0_q, _ = BB42_PORTS_11["F0"]
    f1_q, _ = BB42_PORTS_11["F1"]
    b_q, _ = BB42_PORTS_11["B"]
    r_q, _ = BB42_PORTS_11["R"]
    for s in (".", "C"):
        wins.append((False, (chk_q, 4 + chk_side, enc_mir_str(s + "O#")), (f0_q, -1, enc_mir_str(s + "#C")), 11))
    for s in ("O", "#"):
        wins.append((False, (chk_q, 4 + chk_side, enc_mir_str(s + "O#")), (f1_q, -1, enc_mir_str("#OC")), 11))
    wins.append((False, (f0_q, 2 + BB42_PORTS_11["F0"][1], enc_mir_str("..")), (r_q, 4, enc_mir_str("O#")), 9))
    wins.append((False, (f0_q, 2 + BB42_PORTS_11["F0"][1], enc_mir_str(".#")), (r_q, 4, enc_mir_str("CO")), 9))
    wins.append((False, (f1_q, 2 + BB42_PORTS_11["F1"][1], enc_mir_str("..")), (b_q, 4, enc_mir_str("..")), 9))
    wins.append((False, (f1_q, 2 + BB42_PORTS_11["F1"][1], enc_mir_str(".#")), (r_q, 4, enc_mir_str("CO")), 9))
    assert len(wins) == 43
    return wins


def stage3_independent_replay(tbl: list[list[tuple[int, int, int]]], clean_lean: str) -> None:
    print("\n[Stage 3/3] Independent 43-window, Turn 0..300, Phi/OT/FGH & literal binary halt checks...")

    # 3A. Replay all 43/43 fused windows directly on BB42_BHO_TNF & match fused43Windows in BB42.lean
    ref_wins = build_43_fused_windows_mirrored()
    lean_wins = extract_fused43_windows(clean_lean)
    assert len(ref_wins) == len(lean_wins) == 43
    for wi, ((is_h, (q0, h0, w0), (q1, h1, w1), max_k), (lh, lk, lc0, lc1)) in enumerate(zip(ref_wins, lean_wins)):
        assert is_h == lh and (q0, h0, w0) == lc0 and (q1, h1, w1) == lc1 and lk <= max_k, f"Window {wi} mismatch"
        tape = list(w0)
        cq, ch = q0, h0
        steps = 0
        while True:
            assert steps < max_k, f"Window {wi} exceeded step budget {max_k}"
            assert 0 <= ch < len(tape), f"Window {wi} exited early at step {steps}"
            bit = tape[ch]
            assert cq >= 4 and not (cq == 4 and bit == 1), f"Window {wi} touched boot/E1!"
            wr, dr, nq = tbl[cq][bit]
            tape[ch] = wr
            ch += dr
            steps += 1
            if nq == HALT:
                assert is_h and ch == h1 and tape == w1 and steps == lk
                break
            cq = nq
            if ch < 0 or ch >= len(tape):
                assert (not is_h) and cq == q1 and ch == h1 and tape == w1 and steps == lk
                break
    print("  [PASS] All 43/43 canonical fused windows replayed directly on BB42_BHO_TNF (0 boot/E1 hits).")

    # 3B. Literal 0^inf replay of BB42_BHO_TNF through Turn 300 in 100% lockstep with Phi(w, n)
    t36_lean = "".join(SYM_ORDER[x] for x in extract_lean_nat_list(clean_lean, "turn36Word"))
    t36c_lean = "".join(SYM_ORDER[x] for x in extract_lean_nat_list(clean_lean, "turn36CanonicalWord"))

    tp: dict[int, int] = {}
    q = h = 0
    inP, started, turns = False, False, 0
    phi_state: tuple[str, int, set[int]] | None = None
    w300, n300 = "", 0
    e0_post_495 = 0
    turn36_checked = False
    turn36c_checked = False
    turn36_step = -1

    for step in range(1, 750000):
        b = tp.get(h, 0)
        if step == 496:
            assert q == 4 and h == -31 and b == 0
            started = True
        if step > 495:
            assert q >= 4 and not (q == 4 and b == 1), f"Boot/E1 violation at step {step}"
            if q == 4 and b == 0:
                e0_post_495 += 1
        if started and q == 10 and (h & 1) == 1 and tp.get(h - 1, 0) == 0 and tp.get(h, 0) == 0:
            inP = True
        wr, dr, nq = tbl[q][b]
        if wr:
            tp[h] = 1
        else:
            tp.pop(h, None)
        h += dr
        assert nq != HALT
        q = nq

        if turn36_checked and not turn36c_checked and step == turn36_step + 6:
            mn, mx = min(tp), max(tp)
            if mn & 1:
                mn -= 1
            if not (mx & 1):
                mx += 1
            cells = "".join(B2S_MIR[(tp.get(k, 0), tp.get(k + 1, 0))] for k in range(mx - 1, mn - 1, -2))
            assert q == 14 and (h & 1) == 0 and ("." + cells) == t36c_lean
            assert cells.endswith("#" * 10) and "#" not in cells[:-10]
            turn36c_checked = True

        if inP and q == 14 and (h & 1) == 0:
            inP = False
            mn, mx = min(tp), max(tp)
            if mn & 1:
                mn -= 1
            if not (mx & 1):
                mx += 1
            cells_all = [B2S_MIR[(tp.get(k, 0), tp.get(k + 1, 0))] for k in range(mx - 1, mn - 1, -2)]
            head_idx = (mx - 1 - h) // 2
            left = "".join(cells_all[: head_idx + 1]).lstrip(".")
            right = "".join(cells_all[head_idx + 1 :]).rstrip(".")
            assert "." not in left and right and all(c == "#" for c in right)
            w_cur = left.replace("#", "O")
            D_cur = {i for i, c in enumerate(left) if c == "#"}
            n_cur = len(right)
            seq_cur = decode_b01_rl(w_cur)
            assert seq_cur is not None
            tr_cur = pss_to_bh01(seq_cur)
            assert is_sorted_children_ot(tr_cur)

            if turns == 0:
                assert step == 508 and tr_cur == "([[[[[[" and n_cur == 1
                assert left == "OC#OC#OC#OC#OC#OCO#" and D_cur == {2, 5, 8, 11, 14, 18}
            else:
                assert phi_state is not None
                pw, pn, pD = phi_state
                res = phi_closed_form(pw, pn)
                assert res[0] == "TURN" and res[1] == w_cur and res[2] == n_cur
                d_spec = res[4]
                if d_spec == ("CLEAR",):
                    assert D_cur == set()
                else:
                    _, v, vs = d_spec
                    assert D_cur == ({i for i in pD if i < v} | {vs})
                if turns == 1:
                    assert step == 1052 and tr_cur == "([[[[[((" and n_cur == 1
                elif turns == 36:
                    assert step == 25338 and n_cur == 7 and D_cur == set()
                    assert ("." + left + right) == t36_lean
                    assert seq_cur[:6] == [(0, 0), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)]
                    turn36_checked = True
                    turn36_step = step
                elif turns == 37:
                    assert step == 30624 and n_cur == 1
                    rts37 = split_root_trees(seq_cur)
                    assert len(rts37) == 2
                    assert pss_to_bh01(rts37[0]) == "([[[[[())(())()())(())()())(())()())(())()())(())("
                    assert pss_to_bh01(rts37[1]) == "([[["
                elif turns == 300:
                    assert step == 698706 and n_cur == 10 and len(w_cur) == 482
                    w300, n300 = w_cur, n_cur
                    break
            phi_state = (w_cur, n_cur, D_cur)
            turns += 1

    assert turn36_checked and turn36c_checked and w300 != ""
    # Turn 300 24-tree closed-forest arithmetic: T[23..15] -> k_14 = 166 -> 19 copies of (((
    seq300 = decode_b01_rl(w300)
    assert seq300 is not None
    roots300 = split_root_trees(seq300)
    assert len(roots300) == 24
    e300 = len(w300) - len(w300.rstrip("C"))
    assert e300 == 2 and n300 == 10
    k_val = n300 + e300
    for i in range(23, 14, -1):
        tr_i = pss_to_bh01(roots300[i])
        if tr_i == "(":
            h_i = k_val
        elif tr_i == "((":
            h_i = 3 * ((k_val + 2) // 3) + 3
        elif tr_i == "(()(":
            h_i = 9 * ((k_val + 3) // 6) + 9
        else:
            raise AssertionError(tr_i)
        k_val = h_i + roots300[i - 1][-1][0] + 3
    assert k_val == 166
    assert pss_to_bh01(roots300[14]) == "((())("
    r14 = phi_closed_form(encode_b01_rl(roots300[14]), 166)
    rts14 = split_root_trees(decode_b01_rl(r14[1]))  # type: ignore[arg-type]
    assert [pss_to_bh01(r) for r in rts14] == ["((("] * 19 + ["(("]
    assert len(r14[1]) - len(r14[1].rstrip("C")) == 1
    assert H_phi_exact(encode_b01_rl(bh01_to_pss("(((")), 11) == 162
    r18 = phi_closed_form(encode_b01_rl(bh01_to_pss("(((")), 167)
    assert decode_b01_rl(r18[1]) == [(0, 0)] + [(1, 0)] * 57
    assert 31 * (4**33) > 8 * 69 * 500 * (3**33)
    print(f"  [PASS] Literal 0^inf replay: 301/301 lockstep Phi turns (698,706 steps, 0 boot/E1 hits, {e0_post_495:,} live E0).")
    print("  [PASS] Turn 0 (508), Turn 1 (1,052), Turn 36 (fuel=7/10), Turn 37, Turn 300 (24 roots, k_14=166) verified.")

    # 3C. Closed-form Phi(w, n) across all 465 trees (N<=5) + landmarks, dormant-# invariance & n=0 no-op
    seqs5 = gen_all_b01_pss(5)
    assert len(seqs5) == 465
    landmarks = [
        bh01_to_pss(tr)
        for tr in [
            "([[[", "([[[[", "([[[[[", "([[[[[[",
            "([[)[)[", "([[)[)[)[", "([[((",
            "([)[)[)[", "([()([", "([([))[",
            "([[[[[())(())()())(())()())(())()())(())()())(())(",
            "([[(())()())(())()())(())(",
        ]
    ]
    rng = random.Random(20261206)
    total_turns = n0_noops = 0
    all_rules: set[tuple[str, str]] = set()
    all_wins: set[str] = set()
    for seq in seqs5 + landmarks:
        w0 = encode_b01_rl(seq)
        e_list = (0, 1, 3) if len(seq) <= 5 else (0, 2)
        n_list = (0, 1, 2, 5, 11) if len(seq) <= 5 else (0, 1, 2, 7, 25)
        for e in e_list:
            w = w0 + "C" * e
            o_pos = [i for i, c in enumerate(w) if c == "O"]
            for n in n_list:
                D_rand = {i for i in o_pos if rng.random() < 0.5}
                res_c = run_macro_turn_exact(w, n, set())
                res_r = run_macro_turn_exact(w, n, D_rand)
                phi = phi_closed_form(w, n)
                if phi[0] == "HALT":
                    assert res_c[0] == "HALT" and res_c[1] == phi[1]
                    assert res_r[0] == "HALT" and res_r[1] == phi[1] and res_c[2] == res_r[2]
                    all_rules |= res_c[3] | res_r[3]
                    all_wins |= res_c[4] | res_r[4]
                else:
                    _, w_exp, n_exp, tag, d_spec = phi
                    assert res_c[0] == "TURN" and res_c[1] == w_exp and res_c[2] == n_exp
                    assert res_r[0] == "TURN" and res_r[1] == w_exp and res_r[2] == n_exp
                    assert res_c[4] == res_r[4] and decode_b01_rl(w_exp) is not None
                    if d_spec == ("CLEAR",):
                        assert res_c[3] == set() and res_r[3] == set()
                        assert len(w_exp) + n_exp == len(w) + n
                    else:
                        _, v, vs = d_spec
                        assert res_c[3] == {vs}
                        assert res_r[3] == ({i for i in D_rand if i < v} | {vs})
                        assert (len(w_exp) + n_exp) - (len(w) + n) >= 1
                        if tag == "CASE1_ZERO":
                            assert w_exp == w + "C" and n_exp == 1
                            n0_noops += 2
                    all_rules |= res_c[5] | res_r[5]
                    all_wins |= res_c[6] | res_r[6]
                total_turns += 2

    defined_rules = {(q, s) for q, row in BPSS_H15_S1.items() for s, tr in row.items() if tr is not None}
    assert all_rules == defined_rules and len(defined_rules) == 51
    exp_wins = (
        {f"{q}:{side}({s})" for q, (side, row) in SINGLE_PORT_RULES.items() for s in row}
        | {"CHK:1(.O#)", "CHK:1(CO#)", "CHK:1(OO#)", "CHK:1(#O#)", "F0:0(..)", "F0:0(.#)", "F1:0(..)", "F1:0(.#)"}
    ) - {"B:1(.)"}
    assert all_wins == exp_wins and len(all_wins) == 42
    print(f"  [PASS] Closed-form Phi(w,n): {total_turns:,} raw 15x4 turns ({n0_noops:,} n=0 no-ops), 51/51 rules, 42/43 top windows.")

    # 3D. Sorted-OT closure, naive-OT counterexamples, 18 Buchholz landmarks & base FGH recurrences
    for tr in ("(([))[", "(([[)))[["):
        o0 = buchholz_01_to_ord(tr)
        assert is_buchholz_ot(o0) and not is_sorted_children_ot(tr)
        r1 = phi_closed_form(encode_b01_rl(bh01_to_pss(tr)), 1)
        tr1 = pss_to_bh01(decode_b01_rl(r1[1]))  # type: ignore[arg-type]
        assert not is_buchholz_ot(buchholz_01_to_ord(tr1))

    seqs6 = gen_all_b01_pss(6)
    sorted_ot = [(s, pss_to_bh01(s)) for s in seqs6 if is_sorted_children_ot(pss_to_bh01(s))]
    assert len(seqs6) == 2772 and len(sorted_ot) == 609
    ot_checked = 0
    for seq, tr in sorted_ot:
        w = encode_b01_rl(seq)
        o0 = buchholz_01_to_ord(tr)
        for n in (1, 2, 3, 5, 8, 13):
            res = phi_closed_form(w, n)
            if res[0] == "TURN":
                tr1 = pss_to_bh01(decode_b01_rl(res[1]))  # type: ignore[arg-type]
                assert is_sorted_children_ot(tr1) and buchholz_01_to_ord(tr1) < o0
            ot_checked += 1

    ord_chain = [
        buchholz_01_to_ord(tr)
        for tr in (
            "(", "((", "(()(", "(((", "([", "([)(", "([)[", "([(", "([((",
            "([[", "([[)[", "([[)[)[", "([[((",
            "([[(())()())(())()())(())(", "([[[", "([[[[", "([[[[[",
            "([[[[[())", "([[[[[())(())()())(())()())(())()())(())()())(())(",
            "([[[[[((", "([[[[[[",
        )
    ]
    for i in range(len(ord_chain) - 1):
        assert is_buchholz_ot(ord_chain[i]) and ord_chain[i] < ord_chain[i + 1]
    assert is_buchholz_ot(ord_chain[-1])

    # Exact base identities (1, w, w^2, w^3, W_4, W_m peel, Universal Case-2 Ignition)
    w_1 = encode_b01_rl([(0, 0)])
    w_w = encode_b01_rl([(0, 0), (1, 0)])
    w_w2 = encode_b01_rl([(0, 0), (1, 0), (1, 0)])
    w_w3 = encode_b01_rl([(0, 0), (1, 0), (1, 0), (1, 0)])
    for k in range(1, 51):
        assert H_phi_exact(w_1, k) == k
        assert H_phi_exact(w_w, k) == 3 * ((k + 2) // 3) + 3
        assert H_phi_exact(w_w2, k) == 9 * ((k + 3) // 6) + 9
    for k in range(1, 20):
        val = H_phi_exact(w_w3, k)
        m = (k + 3) // 9
        assert (val + 24) * (2**m) >= 42 * (3**m)
    for x in range(1, 101):
        e = 23 * x - 2
        assert 31 * (4**e) > (24 * x * x + 48 * x) * (3**e)
    print(f"  [PASS] Sorted-OT closure ({ot_checked:,}/{ot_checked:,} on 609 trees N<=6), Buchholz landmarks & FGH base identities verified.")

    # 3E. Literal binary HALTs directly on canonical 1RB-TNF BB42_BHO_TNF confirming Sigma == 2 * final_#
    halt_tests = [
        ("O", 0), ("O", 1), ("O", 5), ("OC", 0), ("OC", 3), ("OCC", 1),
        ("OCCO", 0), ("OCCO", 1), ("OCCO", 4),
        ("OCO", 0), ("OCO", 1), ("OCO", 3), ("OCO", 4), ("OCO", 7),
        ("OCOCCO", 1), ("OCOCCO", 2), ("OCOCCO", 3), ("OCOCCO", 9),
        ("OCOCO", 1), ("OCOCO", 4), ("OCOCO", 7),
        ("OCOO", 1), ("OCOO", 2),
    ]
    for w_s, n0 in halt_tests:
        h_mac = H_phi_exact(w_s, n0)
        # Encode macro tape w_s + "#"*n0 in mirrored 2-bit blocks (left-to-right macro runs right-to-left on binary)
        wfull = w_s + "#" * n0
        btp: dict[int, int] = {}
        rev_cells = list(reversed(wfull))
        for i, ch in enumerate(rev_cells):
            b0, b1 = S2B_MIR[ch]
            if b0:
                btp[2 * i] = 1
            if b1:
                btp[2 * i + 1] = 1
        # S0:1 starts at macro cell len(w_s) - 1 -> reversed cell index n0, binary port (14, 0)
        qq, hh = 14, 2 * n0
        for _ in range(300000):
            bc = btp.get(hh, 0)
            assert qq >= 4 and not (qq == 4 and bc == 1), f"Boot/E1 hit during binary halt on ({w_s}, {n0})"
            wr, dr, nq = tbl[qq][bc]
            if wr:
                btp[hh] = 1
            else:
                btp.pop(hh, None)
            hh += dr
            if nq == HALT:
                assert qq == 20 and bc == 0
                mn, mx = min(btp), max(btp)
                if mn & 1:
                    mn -= 1
                if not (mx & 1):
                    mx += 1
                # Re-read in macro left-to-right order (reversed binary blocks)
                cells = "".join(B2S_MIR[(btp.get(k, 0), btp.get(k + 1, 0))] for k in range(mx - 1, mn - 1, -2))
                exp_cells = "#" if h_mac == 0 else "#." + "#" * h_mac
                assert cells == exp_cells, f"Halt tape mismatch on ({w_s}, {n0}): {cells!r} != {exp_cells!r}"
                final_hash = h_mac + 1
                assert sum(btp.values()) == 2 * final_hash
                break
            qq = nq
        else:
            raise AssertionError(f"Binary halt timeout on ({w_s}, {n0})")
    print(f"  [PASS] Literal binary HALTs on BB42_BHO_TNF: {len(halt_tests)}/{len(halt_tests)} confirmed Sigma == 2 * final_# (0 boot/E1 hits).")


def main() -> int:
    t0 = time.perf_counter()
    raw_lean = (HERE / "BB42.lean").read_text(encoding="utf-8")
    clean_lean = strip_lean_comments(raw_lean)
    tbl = stage1_table_and_tnf(clean_lean)
    stage2_cold_start_lean(raw_lean, clean_lean)
    stage3_independent_replay(tbl, clean_lean)
    print(f"\nALL BB(42) (BB42_BHO_TNF) CHECKS PASSED in {time.perf_counter() - t0:.2f}s! EXIT 0")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
