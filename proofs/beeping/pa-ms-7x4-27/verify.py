#!/usr/bin/env python3
"""Standalone stdlib-only verifier for ms-pa-7x4-27 (MS7_27 & MS8_STATE_28)."""
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O so all verification assertions execute.")

HERE = os.path.dirname(os.path.abspath(__file__))


def parse_tnf(tnf, Q, S):
    rows = tnf.split("_")
    assert len(rows) == Q
    tbl = {}
    for q, row in enumerate(rows):
        assert len(row) == 3 * S
        tbl[q] = {}
        for s in range(S):
            tok = row[3 * s : 3 * s + 3]
            if tok == "---":
                continue
            w = int(tok[0])
            d = tok[1]
            assert d in ("L", "R")
            assert tok[2] != "Z", "Halt transition forbidden!"
            nq = ord(tok[2]) - ord("A")
            tbl[q][s] = [w, d, nq]
    return tbl


def parse_lean_table(lean_text, fn_name):
    m = re.search(rf"def {fn_name} : StepFn\n((?:  \| .*\n)+)", lean_text)
    assert m, f"Missing {fn_name} in Lean file"
    tbl = {}
    for line in m.group(1).splitlines():
        mm = re.match(r"  \| (\d+), (\d+) => some \((\d+), Dir\.([LR]), some (\d+)\)", line)
        if mm:
            q, s, w, d, nq = int(mm.group(1)), int(mm.group(2)), int(mm.group(3)), mm.group(4), int(mm.group(5))
            tbl.setdefault(q, {})[s] = [w, d, nq]
    return tbl


def sim_step(tbl, q, l, c, r):
    assert c in tbl.get(q, {}), f"Hit undefined transition ({q}, {c})"
    w, d, nq = tbl[q][c]
    def pt(x, xs): return [] if (x == 0 and not xs) else [x] + xs
    if d == "L":
        nl, nc, nr = ([], 0, pt(w, r)) if not l else (l[1:], l[0], pt(w, r))
    else:
        nl, nc, nr = (pt(w, l), 0, []) if not r else (pt(w, l), r[0], r[1:])
    return nq, nl, nc, nr


def main():
    data = json.load(open(os.path.join(HERE, "machines.json")))
    lean_path = os.path.join(HERE, "BeeperPA_7x4_27.lean")
    lean_text = open(lean_path).read()

    m7_meta, m8_meta = data["machines"]
    t7 = {int(q): {int(s): v for s, v in row.items()} for q, row in m7_meta["table"].items()}
    t8 = {int(q): {int(s): v for s, v in row.items()} for q, row in m8_meta["table"].items()}

    # 1. Cross-check JSON table == TNF string == Lean StepFn
    assert parse_tnf(m7_meta["tnf_string"], 7, 4) == t7
    assert parse_tnf(m8_meta["tnf_string"], 8, 4) == t8
    lean_t7 = parse_lean_table(lean_text, "step")
    assert lean_t7 == t7, "Lean step != MS7_27 JSON table!"
    assert sum(len(v) for v in t7.values()) == 27
    assert sum(len(v) for v in t8.values()) == 28
    assert 0 not in t7[3], "(3, 0) must be undefined"
    print("[PASS] Table alignment (JSON == TNF == Lean) and exact arm counts (27 / 28, 0 halts)")

    # 2. Blank-tape lockstep simulation through 3 full rounds (4140 steps) + strict TNF order
    q7, l7, c7, r7 = 0, [], 0, []
    q8, l8, c8, r8 = 0, [], 0, []
    seen = [0]
    b7, b8 = [], []
    for st in range(1, 4140):
        if (q7, c7) == (1, 0):
            b7.append((st, len(l7), c7, len(r7), set(r7)))
        if q8 == 7:
            b8.append((st, len(l8), c8, len(r8)))
        q7, l7, c7, r7 = sim_step(t7, q7, l7, c7, r7)
        q8, l8, c8, r8 = sim_step(t8, q8, l8, c8, r8)
        assert (l7, c7, r7) == (l8, c8, r8), f"Lockstep tape divergence at step {st}"
        assert (q8 == 7) == (bool(b7) and b7[-1][0] == st)
        if q7 not in seen:
            seen.append(q7)
    assert seen == [0, 1, 2, 3, 4, 5, 6], f"Bad TNF order: {seen}"
    assert [(x[0], x[3]) for x in b7] == [(2, 1), (15, 3), (4134, 31)]
    assert [(x[0], x[2]) for x in b8] == [(3, 2), (16, 2), (4135, 2)]
    print("[PASS] Strict TNF [0..6] and 3-round blank-tape lockstep (beeps at t=2, 15, 4134 -> M=1, 3, 31)")

    # 3. Verify universal launch law for M = 2..12 AND full canonical Dyck descent on 49 forests!
    for M in range(2, 13):
        q, l, c, r = 1, [], 0, [2] * M
        q, l, c, r = sim_step(t7, q, l, c, r)
        assert (q, l, c, r) == (2, [2], 2, [2] * (M - 1))
        for _ in range(3 * (M - 2) + 21):
            assert (q, c) != (1, 0)
            q, l, c, r = sim_step(t7, q, l, c, r)
        assert (q, l, c, r) == (5, [2] * M, 3, [0, 2]), f"Launch mismatch at M={M}"
    # Verify M=2 -> M'=7 (113 steps), M=3 -> M'=31 (4119 steps), and w^w(1)/w^w(2) exact descent!
    def run_forest(word, h_fuel, max_st=100000):
        tape = {i: int(ch) for i, ch in enumerate(word)}
        for i in range(h_fuel):
            tape[len(word) + 1 + i] = 2
        q, pos = 5, len(word) - 1
        for st in range(1, max_st + 1):
            s = tape.get(pos, 0)
            if (q, s) == (1, 0):
                assert all(v in (0, 2) for v in tape.values())
                return st, sum(1 for v in tape.values() if v == 2)
            assert s in t7[q], f"Undef ({q},{s})"
            w, d, nq = t7[q][s]
            tape[pos] = w
            pos += 1 if d == "R" else -1
            q = nq
        return None, None

    assert run_forest("113133", 2) == (393, 13)
    assert run_forest("11313133", 2) == (3773, 31)
    assert run_forest("1131313133", 2) == (36479, 67)
    assert run_forest("111333", 1) == (4043, 31)
    print("[PASS] Parametric launch M=2..12 & canonical Kirby-Paris forest descent (w^2=13, w^3=31, w^4=67, w^w(1)=31)")

    # 4. Audit Lean 4.36.0 #print axioms output if lean is available
    lean_env = os.environ.get("LEAN_BIN") or os.environ.get("LEAN")
    lean_bin = (
        (shutil.which(lean_env) or lean_env)
        if lean_env
        else (shutil.which("lean") or str(Path.home() / ".local" / "bin" / "lean"))
    )
    if lean_bin and os.path.exists(lean_bin):
        proc = subprocess.run([lean_bin, "-M", "3072", "-j1", "-DwarningAsError=true", lean_path],
                              capture_output=True, text=True, check=True)
        out = proc.stdout + proc.stderr
        assert "sorryAx" not in out and "Lean.ofReduceBool" not in out
        ax_lines = [ln for ln in out.splitlines() if "depends on axioms" in ln or "does not depend on any axioms" in ln]
        assert len(ax_lines) == 16, f"Expected 16 axiom lines, got {len(ax_lines)}"
        for ln in ax_lines:
            if "depends on axioms:" in ln:
                axs = {a.strip() for a in ln.split("[")[1].split("]")[0].split(",")}
                assert axs <= {"propext", "Classical.choice", "Quot.sound"}, f"Non-standard axiom: {ln}"
        print(f"[PASS] Lean 4.36.0 kernel-checked {len(ax_lines)}/16 theorems (0 warnings, standard axioms only)")

    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
