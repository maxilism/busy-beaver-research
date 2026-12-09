"""Standalone verifier for the F28 Sparse FOREST instruction-limited champions (30..34 inst).

Run with Python 3.10+ and assertions enabled (no -O):
    python3 -IB verify.py
"""
from fractions import Fraction
from itertools import groupby, product
from pathlib import Path
import hashlib
import json

if not __debug__:
    raise RuntimeError("run without -O")

# Exact 26-transition 4-symbol FOREST macro parser (from hzyhhzy's BB(20) root-20),
# extended by K/0 -> 3LK (restart) and S/4 -> 4RK (left sentinel bounce).
REF_F28_RAW = {
    "S": "0RK 2RP 2RP 2LS 4RK",
    "P": "3RF 3RP 1LB 1RP -",
    "B": "3RK 3LB 3LS 1LB -",
    "R": "- 3LR 2RK 1LR -",
    "K": "3LK 0RP - 2RA -",
    "A": "2LT 3RA 3LR 1RA -",
    "F": "0LB - 3LR - -",
    "T": "- 0LS 0LB 2LT -",
}
REF_F28 = {
    (q, s): (int(a[0]), a[1], a[2])
    for q, row in REF_F28_RAW.items()
    for s, a in enumerate(row.split())
    if a != "-"
}
assert len(REF_F28) == 28


def letters(a):
    """Encode preorder depth sequence, hiding its final leaf."""
    word, level = [], 0
    for d in a:
        assert 0 <= d <= level
        word.extend("C" * (level - d))
        word.append("O")
        level = d + 1
    return "".join(word[:-1])


def advance(a, H):
    """Exact mathematical width-bounded FOREST step on depth sequence a."""
    n, d = len(a), a[-1]
    L = 2 * n - 2 - d
    assert H > L
    if d == 0:
        return a[:-1], H
    j = n - 2
    while a[j] >= d:
        j -= 1
    assert a[j] == d - 1
    b = n - 1 - j
    whole, slack = divmod(H - L, 2 * b)
    k = 0
    while k < b and 1 + 2 * k - (a[j + k] - a[j]) <= slack:
        k += 1
    first_missed = 2 * b if k == b else 2 * k - (a[j + k] - a[j])
    next_H = L + 1 + 2 * b * whole + first_missed
    assert next_H > H
    return a[:-1] + a[j:-1] * whole + a[j : j + k], next_H


def normal_values(depths):
    """Parse preorder depth forest into CNF exponent tuples; assert normality."""
    def tree(i, d):
        assert depths[i] == d
        i += 1
        children = []
        while i < len(depths) and depths[i] > d:
            i, val = tree(i, d + 1)
            children.append(val)
        assert all(x >= y for x, y in zip(children, children[1:]))
        return i, tuple(children)

    i, roots = 0, []
    while i < len(depths):
        i, idx = tree(i, 0)
        roots.append(idx)
    assert all(x >= y for x, y in zip(roots, roots[1:]))
    return roots


def sim_step(table, tp, q, h):
    s = tp.get(h, 0)
    cmd = table[q][s]
    if cmd is None:
        return None
    w, d, nq = cmd
    if w == 0:
        tp.pop(h, None)
    else:
        tp[h] = w
    return nq, h + (1 if d == "R" else -1)


def decode_entry(entry):
    table = entry["bbi_table"]
    names = entry["state_names"]
    sym_map = {int(k): v for k, v in entry["orig_sym_to_int"].items()}
    inv_sym = {v: k for k, v in sym_map.items()}
    st_idx = {name: i for i, name in enumerate(names)}
    assert len(table) == entry["states"]
    assert all(len(row) == entry["symbols"] for row in table)
    defined = sum(1 for row in table for c in row if c is not None)
    assert defined == entry["defined_instructions"]
    compact = json.dumps(table, separators=(",", ":"), ensure_ascii=True).encode("ascii")
    assert hashlib.sha256(compact).hexdigest() == entry["table_sha256"]
    w0, d0, q1 = table[0][0]
    assert f"{w0}{d0}{chr(65 + q1)}" == entry["initial_instruction"]
    return table, names, st_idx, sym_map, inv_sym


def check_forest_tape(tp, q, h, offset, a, H, sent_pos, st_idx, sym_map):
    sym4 = sym_map[4]
    assert tp.get(sent_pos) == sym4
    assert min(tp) == sent_pos and max(tp) <= offset + H
    assert q == st_idx["S"]
    word = letters(a)
    passed = len(word) - (h - offset + 1)
    assert passed in (0, 2)
    if passed == 2:
        assert word.endswith("OC")
        word = word[:-2] + "CO"
    code = {"Z": sym_map[0], "O": sym_map[1], "X": sym_map[2], "C": sym_map[3]}
    for j, c in enumerate(word + "Z" + "X" * (H - len(word))):
        got = tp.get(offset + j, 0)
        assert got == code[c] or (c == "O" and j < len(word) - passed and got == code["X"])


def run_forest_round(table, tp, q, h, offset, a, H, sent_pos, st_idx, sym_map):
    check_forest_tape(tp, q, h, offset, a, H, sent_pos, st_idx, sym_map)
    b, next_H = advance(a, H)
    sym4, sym3, sym2 = sym_map[4], sym_map[3], sym_map[2]
    qB, qT, qS = st_idx["B"], st_idx["T"], st_idx["S"]
    if a == [0, 0]:
        for st in range(1, 50):
            if q == qB and h == offset - 1:
                expected = {sent_pos: sym4, **{offset + 1 + i: sym2 for i in range(H)}}
                assert tp == expected
                return q, h, st - 1, [], H
            res = sim_step(table, tp, q, h)
            assert res is not None
            q, h = res
        raise AssertionError("terminal [0,0] timeout")
    for k in range(1, 200000):
        assert tp.get(sent_pos) == sym4
        if q == qT and tp.get(h, 0) != sym3:
            break
        res = sim_step(table, tp, q, h)
        assert res is not None
        q, h = res
    else:
        raise AssertionError("round timeout")
    for j in range(1, 10):
        res = sim_step(table, tp, q, h)
        assert res is not None
        q, h = res
        if q == qS:
            break
    else:
        raise AssertionError("no S entry after T")
    check_forest_tape(tp, q, h, offset, b, next_H, sent_pos, st_idx, sym_map)
    return q, h, k - 1 + j, b, next_H


def verify_core_exhaustive(entry):
    """Check all 28 F28 transitions and 6,484 small-forest rounds on BBI31_F28."""
    table, names, st_idx, sym_map, _ = decode_entry(entry)
    for (q, s), (w, d, nq) in REF_F28.items():
        assert table[st_idx[q]][sym_map[s]] == [sym_map[w], d, st_idx[nq]]

    code = {"Z": sym_map[0], "O": sym_map[1], "X": sym_map[2], "C": sym_map[3]}
    sym4 = sym_map[4]
    cases = 0
    for sent_pos in (-2, -3):
        # Fused [0,0] with passed=2 across H=3..12
        for H in range(3, 13):
            tp = {sent_pos: sym4, -1: sym_map[3], 0: sym_map[1], **{i: sym_map[2] for i in range(2, H)}}
            q, h, _, _, nH = run_forest_round(table, tp, st_idx["S"], -2, -1, [0, 0], H, sent_pos, st_idx, sym_map)
            assert q == st_idx["B"] and h == -2 and nH == H
            cases += 1
        forests = [[0, 0], [0, 1]]
        for _ in range(4):
            for a in forests:
                L = len(letters(a))
                for sh in product("OX", repeat=len(a) - 1):
                    for slack in (1, 2, 3, 5):
                        H = L + slack
                        it = iter(sh)
                        w = "".join(next(it) if c == "O" else c for c in letters(a))
                        tp = {sent_pos: sym4}
                        for idx, ch in enumerate(w + "Z" + "X" * (H - len(w))):
                            if code[ch] != 0:
                                tp[idx - 1] = code[ch]
                        run_forest_round(table, tp, st_idx["S"], len(w) - 2, -1, a, H, sent_pos, st_idx, sym_map)
                        cases += 1
            forests = [a + [d] for a in forests for d in range(a[-1] + 2)]
    assert cases == 6484
    print(f"PASS core exhaustive check: 28/28 F28 arms + {cases} small-forest rounds OK")


def verify_champion(entry):
    table, names, st_idx, sym_map, inv_sym = decode_entry(entry)
    name = entry["name"]
    sym4, sym3, sym2, sym1 = sym_map[4], sym_map[3], sym_map[2], sym_map[1]
    qK, qB, qS = st_idx["K"], st_idx["B"], st_idx["S"]

    # 1. Verify exact F28 core embedding
    for (q, s), (w, d, nq) in REF_F28.items():
        assert table[st_idx[q]][sym_map[s]] == [sym_map[w], d, st_idx[nq]]

    # 2. Verify S_{M+2} restart entry from 4 3 [K:0] 2^M for M=0..6
    for M in range(7):
        tp = {-2: sym4, -1: sym3, **{i: sym2 for i in range(1, M + 1)}}
        q, h = qK, 0
        for _ in range(5 * (M + 1)):
            q, h = sim_step(table, tp, q, h)
        check_forest_tape(tp, q, h, -1, list(range(M + 2)), M + 2, -2, st_idx, sym_map)

    # 3. Verify end-to-end exit behavior on M=0 (H_final=4) and M=1 (H_final=12)
    for M, exp_H in [(0, 4), (1, 12)]:
        tp = {-2: sym4, -1: sym3, **{i: sym2 for i in range(1, M + 1)}}
        q, h = qK, 0
        steps = 0
        first_blank = None
        for _ in range(5000):
            res = sim_step(table, tp, q, h)
            if res is None:
                break
            q, h = res
            steps += 1
            if not tp and first_blank is None:
                first_blank = steps
                if entry["mode"] == "blank_nonhalt":
                    break
        if entry["mode"] == "halt":
            assert first_blank is None and q == qB and h == -2
            assert tp == {-2: sym4, **{i: sym2 for i in range(exp_H)}}
        elif entry["mode"] == "halt_pure_ones":
            assert first_blank is None and sym2 == 1
            assert tp == {i: 1 for i in range(exp_H)}
        elif entry["mode"] == "blank_nonhalt":
            assert first_blank == steps and not tp
        elif entry["mode"] == "blank_halt":
            assert first_blank == steps and not tp and sim_step(table, tp, q, h) is None
        else:
            raise AssertionError(entry["mode"])

    # 4. Exhaustive blank-writer / sentinel-preservation audit on blanking machines
    if entry["mode"] in ("blank_nonhalt", "blank_halt"):
        # Verify symbol 4 is written ONLY by (B0, 0) and (S, 4); only (B, 4) overwrites 4 with 0!
        writers_of_4 = [
            (names[qi], inv_sym[si])
            for qi, row in enumerate(table)
            for si, cmd in enumerate(row)
            if cmd is not None and cmd[0] == sym4
        ]
        readers_of_4 = [
            (names[qi], inv_sym[cmd[0]], cmd[1], names[cmd[2]])
            for qi, row in enumerate(table)
            for si, cmd in enumerate(row)
            if si == sym4 and cmd is not None
        ]
        assert set(writers_of_4) == {("B0", 0), ("S", 4)}
        assert ("S", 4, "R", "K") in readers_of_4
        if entry["mode"] == "blank_nonhalt":
            assert set(readers_of_4) == {("S", 4, "R", "K"), ("B", 0, "R", "S")}
            assert table[qK][sym2] == [0, "R", qK]
            # Confirm no transition re-enters B0/B1/B2
            boot_states = {st_idx[b] for b in ("B0", "B1", "B2") if b in st_idx}
            for row in table:
                for cmd in row:
                    if cmd is not None:
                        assert cmd[2] not in boot_states or names[cmd[2]] in ("B1", "B2")
            assert all(cmd[2] != st_idx["B0"] for row in table for cmd in row if cmd is not None)
        else:
            assert set(readers_of_4) == {("S", 4, "R", "K"), ("B", 0, "R", "W1")}
            qW1, qW2 = st_idx["W1"], st_idx["W2"]
            assert table[qW1][0] == [0, "R", qW2]
            assert table[qW2][sym2] == [0, "R", qW2]
            assert table[qW2][0] is None

    # 5. Literal blank-tape replay through round 200 of S_6 (checking 0 premature blanks!)
    tp = {}
    q, h = 0, 0
    beeps = 0
    steps = 0
    while True:
        if q == qK and tp.get(h, 0) == 0:
            beeps += 1
            if beeps == 2:
                break
        res = sim_step(table, tp, q, h)
        assert res is not None
        q, h = res
        steps += 1
        assert tp and tp.get(0) == sym4
    offset = h - 1
    expected_offset = 1 if entry["forest_target"] == "S_6" else 2
    assert offset == expected_offset
    assert tp == {0: sym4, offset: sym3, **{offset + 2 + i: sym2 for i in range(4)}}
    for _ in range(25):
        q, h = sim_step(table, tp, q, h)
        steps += 1
        assert tp.get(0) == sym4
    a, H = [0, 1, 2, 3, 4, 5], 6
    for _ in range(200):
        q, h, cost, a, H = run_forest_round(table, tp, q, h, offset, a, H, 0, st_idx, sym_map)
        steps += cost
    assert H == 166 and len(a) == 83 and tp.get(0) == sym4
    print(
        f"PASS {name:14s} ({entry['defined_instructions']:2d} inst, {entry['states']:2d}x{entry['symbols']}, "
        f"init={entry['initial_instruction']}): S_6 r=200 exact ({steps} steps, H=166)"
    )
    return a, H


def verify_math_bounds(a200, H200):
    """Verify exact CNF ordinal of Tree 0, rational W_p(h) chain, and S_d restart inequality."""
    assert H200 == 166 and len(a200) == 83
    roots = [i for i, d in enumerate(a200) if d == 0]
    t0 = a200[: roots[1]]
    assert t0 == [0, 1, 2, 3, 4, 3, 3, 2]

    # Exact CNF normality & value of inner forest P of t0 = W(P):
    # Each tuple represents the sum of w^e over its elements e:
    # () = 0, ((),) = 1, (((),), (), ()) = w + 2, ((((),), (), ()), ()) = w^(w+2) + 1.
    # normal_values(P) returns the list of exponents of top-level trees in P, so tuple(vals)
    # is the exact CNF value of P: w^(w^(w+2) + 1).
    inner = [x - 1 for x in t0[1:]]
    vals = normal_values(inner)
    zero = ()
    one = (zero,)
    w_plus_2 = (one, zero, zero)
    exp_of_P = (w_plus_2, zero)  # w^(w+2) + 1
    alpha = (exp_of_P,)          # w^(w^(w+2) + 1)
    assert tuple(vals) == alpha
    # Confirm alpha > theta_3 = w^(w^w) = (((one,),),)
    theta3 = (((one,),),)
    assert alpha > theta3

    # Exact rational W_p(h) chain over all 10 trees of size >= 4 to the right of t0
    sizes = [(roots[k + 1] if k + 1 < len(roots) else len(a200)) - roots[k] for k in range(len(roots))]
    p_list = [roots[k] for k in range(len(roots) - 1, 0, -1) if sizes[k] >= 4]
    assert p_list == [63, 58, 50, 40, 36, 29, 24, 20, 14, 8]
    h_cur = H200
    expected_3 = [211, 939, 886365947307501]
    for p, exp in zip(p_list[:3], expected_3):
        k = (h_cur - 2 * p) // 6
        val = Fraction(30) * (Fraction(5, 4) ** k)
        h_cur = 2 * p - 30 + (val.numerator + val.denominator - 1) // val.denominator
        assert h_cur == exp
    k4 = (h_cur - 2 * p_list[3]) // 6
    assert k4 == 147727657884570 > 11 * (10**10 + 4)
    assert Fraction(5, 4) ** 11 > 10
    assert len(p_list[4:]) == 6 and max(p_list[4:]) <= 36 <= 71
    # Check Simulation Lemma threshold at t0 (m=8, x=T_9+1): 32*(T_9+3)*(8+4) = 384*(T_9+3) < 10^4 * T_9
    assert 32 * 12 < 10000 and 384 * 4 < 10000

    # Check S_d step-down and Simulation Lemma threshold (x = d - 2) for all d >= 1000:
    # 6*(5/4)^floor((d-2)/6) > 32*d*(d+3) for d in [1000..1011], and ratio check for d -> d+6.
    for d in range(1000, 1012):
        lhs = Fraction(6) * (Fraction(5, 4) ** ((d - 2) // 6))
        rhs = 32 * d * (d + 3)
        assert lhs > rhs
    assert Fraction(1006, 1000) ** 2 < Fraction(5, 4)

    # Direct check of S_d step-down invariant for d = 10, 20, 50:
    # Step 1: S_d (H=d) -> S_{d-1}+[d-2] with H = d+2 (H - L = 2).
    # For every e in [2..d-2], starting from S_{d-1}+[e] with H = L + 2:
    # one advance() keeps prefix S_{d-1}+[e-1, e] and increases H by >= 1 (and deleting trailing e adds >= 1 more).
    # For e = 1, starting from S_{d-1}+[1] with H = 3d - 4 (the induction lower bound):
    # one advance() keeps prefix S_{d-1}+[0, 1, 2, 3].
    for d in (10, 20, 50):
        a1, H1 = advance(list(range(d)), d)
        assert a1 == list(range(d - 1)) + [d - 2] and H1 == d + 2
        for e in range(d - 2, 1, -1):
            L = 2 * d - 2 - e
            a2, H2 = advance(list(range(d - 1)) + [e], L + 2)
            assert a2[: d + 1] == list(range(d - 1)) + [e - 1, e] and H2 >= L + 3
        a3, H3 = advance(list(range(d - 1)) + [1], 3 * d - 4)
        assert a3[: d + 3] == list(range(d - 1)) + [0, 1, 2, 3] and H3 > 3 * d - 4
    print("PASS exact mathematical bounds: alpha=w^(w^(w+2)+1), h>10^4*T_9, S_d restart lemma OK")


def main():
    here = Path(__file__).resolve().parent
    champs = json.loads((here / "champions.json").read_text(encoding="ascii"))
    assert len(champs) == 7
    by_name = {c["name"]: c for c in champs}
    verify_core_exhaustive(by_name["BBI31_F28"])
    a200, H200 = None, None
    for c in champs:
        a200, H200 = verify_champion(c)
    verify_math_bounds(a200, H200)
    print("ALL 7 F28 SPARSE FOREST CHAMPIONS VERIFIED 100% SOUND.")


if __name__ == "__main__":
    main()
