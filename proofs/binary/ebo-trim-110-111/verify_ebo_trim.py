#!/usr/bin/env python3
# maxilism | CC BY 4.0
"""Standalone zero-dependency verifier for BB(110) and BB(111) EBO-TRIM machines.

Verifies with zero external imports (Python 3 stdlib only):
  (A) Canonical 1RB-TNF format, totality (2Q/2Q slots), and unique halt transition.
  (B) Physical window bisimulation (133/133) and static dead-slot isolation.
  (C) Exact binary-to-Extended-Buchholz (efs(x, 2)) bisimulation on 13 milestones,
      6 full multi-round binary halts, and 200 random reachable EBO normal forms.
  (D) Literal blank-tape execution from A@0 on 0^inf through permanent boot exit
      and 6 consecutive exact EBO-TRIM rounds with zero boot/dead-slot re-entry.
  (E) Exact L_2 slow-growing catch-up lower-bound audit.
  (F) Lean 4.36.0 axiom audit across EboBin.lean and EboTrimProof.lean when supplied.
"""
from __future__ import annotations

import argparse
from functools import lru_cache
import json
from pathlib import Path
import random
import re
from typing import Dict, List, Optional, Tuple

HERE = Path(__file__).resolve().parent
HALT = -1
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_LEAN_THEOREMS = [
    "EboBin.ebo_bin_order_iso",
    "EboBin.ebo_bin_injective",
    "EboBin.ebo_bin_balanced",
    "EboBin.zero_uM_lockstep_compare",
] + [
    f"{prefix}_{suffix}"
    for prefix in ("BB110_OCOOOCOO", "BB111_OCOOOOOO", "BB111_Disjoint_OCOOOOCOOO")
    for suffix in (
        "canonical_1RB", "total", "unique_halt", "halt_slot",
        "wins_0_ok", "wins_1_ok", "wins_2_ok", "wins_3_ok",
        "boot_strict_ok", "round1_ok", "round2_ok",
    )
]


def parse_state_token(tok: str) -> int:
    if tok == "Z":
        return HALT
    if len(tok) == 1:
        if "A" <= tok <= "Y":
            return ord(tok) - ord("A")
        if "a" <= tok <= "z":
            return 25 + (ord(tok) - ord("a"))
    if tok.startswith("[") and tok.endswith("]"):
        return int(tok[1:-1])
    raise ValueError(f"Bad state token: {tok!r}")


def parse_tnf_table(table_str: str) -> List[List[Optional[Tuple[int, int, int]]]]:
    s = table_str.strip()
    rows = []
    for row_s in s.split("_"):
        slots = []
        i = 0
        while i < len(row_s):
            if row_s[i:i + 3] == "---":
                slots.append(None)
                i += 3
            else:
                w = int(row_s[i])
                d = 1 if row_s[i + 1] == "R" else -1
                if row_s[i + 2] == "[":
                    j = row_s.index("]", i + 2)
                    tok = row_s[i + 2:j + 1]
                    i = j + 1
                else:
                    tok = row_s[i + 2]
                    i += 3
                slots.append((w, d, parse_state_token(tok)))
        assert len(slots) == 2
        rows.append(slots)
    return rows


EZERO = ()
EONE = ((EZERO, EZERO),)
EW = ((EZERO, EONE),)


@lru_cache(maxsize=None)
def ecmp_term(x, y) -> int:
    if x == y:
        return 0
    c = ecmp(x[0], y[0])
    return c if c != 0 else ecmp(x[1], y[1])


@lru_cache(maxsize=None)
def ecmp(x, y) -> int:
    if x == y:
        return 0
    for tx, ty in zip(x, y):
        c = ecmp_term(tx, ty)
        if c != 0:
            return c
    return -1 if len(x) < len(y) else 1


def eadd(x, y):
    if not x:
        return y
    if not y:
        return x
    y0 = y[0]
    i = len(x)
    while i > 0 and ecmp_term(x[i - 1], y0) < 0:
        i -= 1
    return x[:i] + y


@lru_cache(maxsize=None)
def in_C(u, alpha, x) -> bool:
    for v, b in x:
        if ecmp(v, u) < 0:
            continue
        if ecmp(b, alpha) >= 0:
            return False
        if not in_C(u, alpha, v) or not in_C(u, alpha, b):
            return False
    return True


@lru_cache(maxsize=None)
def is_nf(x) -> bool:
    for i, (u, a) in enumerate(x):
        if i > 0 and ecmp_term(x[i - 1], (u, a)) < 0:
            return False
        if not is_nf(u) or not is_nf(a):
            return False
        if not in_C(u, a, u) or not in_C(u, a, a):
            return False
    return True


@lru_cache(maxsize=None)
def edom(x):
    if not x:
        return EZERO
    u, a = x[-1]
    if not a:
        if not u:
            return EONE
        du = edom(u)
        return ((u, EZERO),) if du == EONE else du
    da = edom(a)
    if da == EONE or da == EW:
        return EW
    v = da[0][0]
    return EW if ecmp(u, v) < 0 else da


def efs(x, arg):
    assert x
    prefix, (u, a) = x[:-1], x[-1]
    if not a and not u:
        return prefix
    if not a:
        du = edom(u)
        if du == EONE:
            return eadd(prefix, arg)
        return eadd(prefix, ((efs(u, arg), EZERO),))
    da = edom(a)
    if da == EONE:
        k = len(arg)
        return eadd(prefix, ((u, a[:-1]),) * k)
    if da == EW:
        return eadd(prefix, ((u, efs(a, arg)),))
    v = da[0][0]
    if ecmp(u, v) >= 0:
        return eadd(prefix, ((u, efs(a, arg)),))
    v_prev = v[:-1]
    k = len(arg)
    h = EZERO
    if u == v_prev:
        for _ in range(k):
            h = ((u, efs(a, h)),)
        return eadd(prefix, h)
    for _ in range(k):
        h = ((v_prev, efs(a, h)),)
    return eadd(prefix, ((u, efs(a, h)),))


def ebo_to_bin(x) -> str:
    return "".join("O" + ebo_to_bin(u) + "C" + ebo_to_bin(a) + "C" for u, a in x)


def bin_to_ebo(s: str):
    def parse_sum(pos: int):
        terms = []
        while pos < len(s) and s[pos] == "O":
            pos += 1
            u, pos = parse_sum(pos)
            assert s[pos] == "C"
            pos += 1
            a, pos = parse_sum(pos)
            assert s[pos] == "C"
            pos += 1
            terms.append((u, a))
        return tuple(terms), pos

    res, pos = parse_sum(0)
    assert pos == len(s)
    return res


def ebo_to_trim(x) -> str:
    return ebo_to_bin(x).rstrip("C")


def trim_to_ebo(s: str):
    if not s:
        return EZERO
    rem = 2 * s.count("O") - s.count("C")
    assert rem >= 0
    return bin_to_ebo(s + "C" * rem)


def efmt(x) -> str:
    if not x:
        return "0"
    parts = []
    for u, a in x:
        if not u and not a:
            parts.append("1")
        elif not u and a == EONE:
            parts.append("w")
        elif not a:
            parts.append(f"W_{{{efmt(u)}}}")
        else:
            parts.append(f"D({efmt(u)},{efmt(a)})")
    return "+".join(parts)


def step_ebo_trim(s: str, k: int = 2) -> str:
    x = trim_to_ebo(s)
    assert is_nf(x)
    x2 = efs(x, EONE * k)
    assert is_nf(x2) and ecmp(x2, x) < 0
    return ebo_to_trim(x2)


def verify_champion(champ: dict):
    Q = champ["states"]
    tbl = parse_tnf_table(champ["tnf_bracketed"])
    assert len(tbl) == Q
    assert tbl[0][0] == (1, 1, 1)
    assert all(tr is not None for row in tbl for tr in row)
    halts = [(q, b) for q, row in enumerate(tbl) for b, tr in enumerate(row) if tr[2] == HALT]
    assert len(halts) == 1 and list(halts[0]) == list(champ["halt_slot"])
    print(f"\nVerifying {champ['name']} (Q={Q}, core={champ['core_states']}, +{champ['extra_boot_states']} boot)")
    print(f"  (A) Canonical 1RB-TNF, total ({2 * Q}/{2 * Q}), unique halt {halts[0]}: PASS")

    avoid_slots = set(map(tuple, champ["boot_slots"])) | set(map(tuple, champ["unused_filled_slots"]))
    visited_core_slots = set()
    for w in champ["phys_windows"]:
        tp = [int(ch) for ch in w["in_bits"]]
        q, h = w["start"], w["head"]
        got_out, got_eq = None, None
        for _ in range(w["steps"]):
            sym = tp[h]
            assert (q, sym) not in avoid_slots
            visited_core_slots.add((q, sym))
            wr, dr, nq = tbl[q][sym]
            tp[h] = wr
            if nq == HALT:
                got_out = "halt"
                break
            nh = h + dr
            if nh < 0:
                got_out, got_eq = "left", nq
                break
            if nh >= len(tp):
                got_out, got_eq = "right", nq
                break
            h, q = nh, nq
        assert got_out == w["out"] and got_eq == w["end"]
        if w["want_bits"] is not None:
            assert "".join(str(x) for x in tp) == w["want_bits"]
    assert visited_core_slots.isdisjoint(avoid_slots)
    print(f"  (B) Physical windows ({len(champ['phys_windows'])}/{len(champ['phys_windows'])}) and static isolation ({len(visited_core_slots)} core slots disjoint from {len(avoid_slots)} avoid slots): PASS")

    mir = champ["mirrored_core"]
    codes = {champ["symbols"][int(k)]: v for k, v in champ["codes"].items()}
    inv = {v: k for k, v in codes.items()}
    trim_q = champ["ports_idx"]["TRIM:1"]

    def run_core_round(s0: str, max_steps: int = 10_000_000):
        tape: Dict[int, int] = {}
        if not mir:
            for idx, ch in enumerate(s0, start=1):
                b0, b1 = map(int, codes[ch])
                if b0:
                    tape[2 * idx] = 1
                if b1:
                    tape[2 * idx + 1] = 1
            q, h = trim_q, 2 * len(s0) + 1
        else:
            for idx, ch in enumerate(s0, start=1):
                b0, b1 = map(int, codes[ch])
                if b0:
                    tape[-2 * idx + 1] = 1
                if b1:
                    tape[-2 * idx] = 1
            q, h = trim_q, -2 * len(s0)
        left_trim = False
        for step in range(1, max_steps + 1):
            sym = tape.get(h, 0)
            assert (q, sym) not in avoid_slots
            wr, dr, nq = tbl[q][sym]
            if wr:
                tape[h] = 1
            else:
                tape.pop(h, None)
            if nq == HALT:
                assert not tape
                return "", step, "HALT"
            if q != trim_q:
                left_trim = True
            h += dr
            q = nq
            if left_trim and q == trim_q:
                if not mir and h % 2 == 1:
                    if inv.get(f"{tape.get(h - 1, 0)}{tape.get(h, 0)}") == "O":
                        lo, hi = min(tape) // 2, max(tape) // 2
                        assert lo == 1 and hi == h // 2
                        out = "".join(inv[f"{tape.get(2 * i, 0)}{tape.get(2 * i + 1, 0)}"] for i in range(1, hi + 1))
                        return out, step, "ROUND"
                elif mir and h % 2 == 0:
                    if inv.get(f"{tape.get(h + 1, 0)}{tape.get(h, 0)}") == "O":
                        hi_bit = max(tape)
                        sb = hi_bit if (hi_bit % 2 == 1) else hi_bit + 1
                        nc = (sb - h + 1) // 2
                        out = "".join(inv[f"{tape.get(sb - 2 * i, 0)}{tape.get(sb - 2 * i - 1, 0)}"] for i in range(nc)).lstrip("Z")
                        return out, step, "ROUND"
        raise AssertionError(f"Timeout on {s0}")

    W1 = ((EONE, EZERO),)
    W2 = ((EONE + EONE, EZERO),)
    WW = ((EW, EZERO),)
    WW1 = ((W1, EZERO),)
    WWW1 = ((WW1, EZERO),)
    WWWW1 = ((WWW1, EZERO),)
    milestones = [
        ("1", "O"), ("2", "OCCO"), ("w", "OCO"), ("w^2", "OCOCCO"), ("w^w", "OCOCO"),
        ("eps_0", "OCOO"), ("BHO", "OCOOCCO"), ("BO", "OCOOCO"),
        ("psi_0(W_2+W_2)", ebo_to_trim(((EZERO, W2 + W2),))),
        ("psi_0(W_{W_1})", "OCOOO"),
        ("psi_0(W_{W_2})", ebo_to_trim(((EZERO, ((W2, EZERO),)),))),
        ("psi_0(W_{W_{W_1}})", "OCOOOO"),
        ("psi_0(W_{W_{W_{W_1}}})", "OCOOOOO"),
    ]
    for _, s0 in milestones:
        got, _, _ = run_core_round(s0)
        assert got == step_ebo_trim(s0, k=2)

    for _, s0 in [("1", "O"), ("2", "OCCO"), ("w", "OCO"), ("w^2", "OCOCCO"), ("w^w", "OCOCO"), ("eps_0", "OCOO")]:
        cur = s0
        while True:
            nxt, _, kind = run_core_round(cur)
            assert nxt == step_ebo_trim(cur, k=2)
            if kind == "HALT":
                break
            cur = nxt

    pool = [
        EONE, EW, ((EZERO, W1),), ((EZERO, W2),), ((EZERO, WW),),
        ((EZERO, W2 + W2),), ((EZERO, WW1),), ((EZERO, ((W2, EZERO),)),),
        ((EZERO, WWW1),), ((EZERO, WWWW1),),
    ]
    rng = random.Random(20261207)
    tested = 0
    while tested < 200:
        t = rng.choice(pool)
        if not t:
            continue
        s0 = ebo_to_trim(t)
        if len(s0) > 36:
            continue
        got, _, _ = run_core_round(s0)
        assert got == step_ebo_trim(s0, k=2)
        tested += 1
        t2 = efs(t, EONE * 2)
        if t2 and len(ebo_to_trim(t2)) <= 36 and len(pool) < 400:
            pool.append(t2)
    print(f"  (C) Binary-to-EBO bisimulation (13 milestones, 6 halts, {tested} random terms): PASS")

    tp: Dict[int, int] = {}
    q, h = 0, 0
    bslots = set(map(tuple, champ["boot_slots"]))
    portal_q = champ["ports_idx"][champ["portal"]]
    exited = False
    exit_step = None
    found_rounds = []
    for step in range(1, 500000):
        sym = tp.get(h, 0)
        if not exited:
            assert (q, sym) in bslots
        else:
            assert (q, sym) not in avoid_slots
        wr, dr, nq = tbl[q][sym]
        if wr:
            tp[h] = 1
        else:
            tp.pop(h, None)
        assert nq != HALT
        if not exited and nq == portal_q:
            exited = True
            exit_step = step
        h += dr
        q = nq
        if exited and q == trim_q:
            if mir:
                if inv.get(f"{tp.get(h + 1, 0)}{tp.get(h, 0)}") == "O":
                    hi = max(tp)
                    par = (h + 1) & 1
                    sb = hi if (hi & 1) == par else hi + 1
                    nc = (sb - h + 1) // 2
                    s = "".join(inv[f"{tp.get(sb - 2 * i, 0)}{tp.get(sb - 2 * i - 1, 0)}"] for i in range(nc)).lstrip("Z")
                    if s and set(s) <= {"O", "C"} and s.endswith("O"):
                        found_rounds.append((step, s))
                        if len(found_rounds) >= 6:
                            break
            else:
                if inv.get(f"{tp.get(h - 1, 0)}{tp.get(h, 0)}") == "O":
                    lo = min(tp)
                    par = (h - 1) & 1
                    sb = lo if (lo & 1) == par else lo - 1
                    nc = (h - sb + 1) // 2
                    s = "".join(inv[f"{tp.get(sb + 2 * i, 0)}{tp.get(sb + 2 * i + 1, 0)}"] for i in range(nc)).lstrip("Z")
                    if s and set(s) <= {"O", "C"} and s.endswith("O"):
                        found_rounds.append((step, s))
                        if len(found_rounds) >= 6:
                            break

    assert exit_step == champ["boot_exit_step"] and len(found_rounds) == 6
    assert found_rounds[0][1] == champ["target_s"]
    for i in range(5):
        assert found_rounds[i + 1][1] == step_ebo_trim(found_rounds[i][1], k=2)
    print(f"  (D) Blank-tape boot (exit@{exit_step} {champ['portal']}, R1@{found_rounds[0][0]}={found_rounds[0][1]}, 6 rounds): PASS")


def verify_lower_bound_audit():
    def exact_L2(s0):
        cur, r, L = s0, 0, 0
        while cur:
            cnt, hit = 1, False
            for i in range(len(cur) - 2, -1, -1):
                cnt += 1 if cur[i] == "C" else -2
                if cnt <= 0:
                    hit = True
                    break
            if not hit:
                L += 1
            cur = step_ebo_trim(cur, k=2)
            r += 1
        return r, L

    W1 = ((EONE, EZERO),)
    assert exact_L2(ebo_to_trim(((EZERO, ((EONE, EONE),)),))) == (23, 8)
    assert exact_L2(ebo_to_trim(((EZERO, ((EONE, EONE),) + W1),))) == (6336, 2048)

    cur = "OCOOO"
    for _ in range(8):
        cur = step_ebo_trim(cur, k=2)
    assert trim_to_ebo(cur) == ((EZERO, ((EONE, EONE),) + W1 + W1),)

    assert step_ebo_trim("OCOOOO", k=2) == "OCOOOCOO"
    assert step_ebo_trim("OCOOOOO", k=2) == "OCOOOOCOOO"
    assert step_ebo_trim("OCOOOOOO", k=2) == "OCOOOOOCOOOO"

    cur_p1 = ebo_to_trim(((EZERO, ((W1 + EONE, EZERO),)),))
    for _ in range(4):
        cur_p1 = step_ebo_trim(cur_p1, k=2)
    assert efmt(trim_to_ebo(cur_p1)) == "D(0,D(W_{1},W_{D(0,W_{W_{1}}+W_{D(0,W_{W_{1}}+1)})}))"

    cur_110 = "OCOOOCOO"
    for _ in range(8):
        cur_110 = step_ebo_trim(cur_110, k=2)
    assert efmt(trim_to_ebo(cur_110)) == "D(0,W_{D(1,W_{W_{1}+D(0,W_{D(1,W_{D(0,W_{W_{1}+D(0,W_{W_{1}})})})})})})"

    cur_111d = "OCOOOOCOOO"
    for _ in range(8):
        cur_111d = step_ebo_trim(cur_111d, k=2)
    assert efmt(trim_to_ebo(cur_111d)) == "D(0,W_{W_{W_{D(0,D(1,1)+W_{1}+W_{1})}}})"
    print("\n(E) Exact L_2 slow-growing catch-up lower-bound audit: PASS")


def audit_lean_axioms(path: Path):
    txt = path.read_text()
    found = {}
    for line in txt.splitlines():
        line = line.strip()
        m0 = re.match(r"^'([^']+)' does not depend on any axioms$", line)
        if m0:
            found[m0.group(1)] = set()
            continue
        m1 = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line)
        if m1:
            found[m1.group(1)] = {a.strip() for a in m1.group(2).split(",") if a.strip()}
    for thm in EXPECTED_LEAN_THEOREMS:
        assert thm in found, f"Missing Lean theorem: {thm}"
        bad = found[thm] - ALLOWED_AXIOMS
        assert not bad, f"Disallowed axioms in {thm}: {bad}"
    print(f"(F) Lean 4.36.0 axiom audit ({len(EXPECTED_LEAN_THEOREMS)}/{len(EXPECTED_LEAN_THEOREMS)} theorems, standard axioms only): PASS")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--audit-lean-stdout", type=Path, default=None)
    args = ap.parse_args()

    champs = json.loads((HERE / "champions.json").read_text())
    for c in champs:
        verify_champion(c)
    verify_lower_bound_audit()
    if args.audit_lean_stdout is not None:
        audit_lean_axioms(args.audit_lean_stdout)
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
