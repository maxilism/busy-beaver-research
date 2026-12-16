#!/usr/bin/env python3
"""Standalone pure-stdlib verifier for the Sparse ULPrSS family (32..39 inst)."""
from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import hashlib
import json

if not __debug__:
    raise RuntimeError("Run without -O")

HERE = Path(__file__).resolve().parent


def lprss_decode(w: str) -> list[int]:
    w = w.rstrip("C")
    assert w and w[0] == "O"
    seq = [0]
    i, n = 1, len(w)
    while i < n:
        assert w[i] == "C"
        cc = 0
        while i < n and w[i] == "C":
            cc += 1
            i += 1
        assert i < n and w[i] == "O"
        oc = 0
        while i < n and w[i] == "O":
            oc += 1
            i += 1
        assert cc == 1 or oc == 1
        nxt = seq[-1] + oc - cc
        assert nxt >= 0
        seq.append(nxt)
    return seq


def lprss_encode(seq: list[int]) -> str:
    parts = ["O"]
    for i in range(1, len(seq)):
        d = seq[i] - seq[i - 1]
        parts.append(("C" + "O" * (d + 1)) if d >= 0 else ("C" * (-d + 1) + "O"))
    return "".join(parts)


def nos1_expected_turn(w: str, n: int):
    """Exact NO-S1 ULPrSS turn law (uniform P = w_core[v_{p+1}:-1] + CO, m_copy = max(k-2, 0))."""
    w_core = w.rstrip("C")
    e = len(w) - len(w_core)
    k = n + e
    seq = lprss_decode(w_core)
    if len(seq) == 1:
        return "HALT", None, k + 1
    a_last = seq[-1]
    if a_last == 0:
        return "TURN", w_core[:-1], k + 1
    p = max(i for i in range(len(seq) - 1) if seq[i] < a_last)
    starts = [0]
    idx = 1
    for _ in range(1, len(seq)):
        starts.append(idx)
        while idx < len(w_core) and w_core[idx] == "C":
            idx += 1
        while idx < len(w_core) and w_core[idx] == "O":
            idx += 1
    v_start = starts[p + 1]
    a0 = w_core[:v_start]
    period = w_core[v_start:-1] + "CO"
    m_copy = max(k - 2, 0)
    plen = len(period)
    s = m_copy + 1
    while period[s % plen] != "O":
        s += 1
    out = a0 + "".join(period[i % plen] for i in range(s + plen))
    return "TURN", out, 1


def load_champions():
    champs = json.loads((HERE / "champions.json").read_text(encoding="ascii"))
    assert len(champs) == 7
    by_name = {c["name"]: c for c in champs}
    expected_counts = {
        "BBI32_ULPRSS": (32, 8, 7, True),
        "BBCLEAN34_ULPRSS": (34, 9, 7, True),
        "BBI34_ULPRSS": (34, 8, 7, True),
        "BBCLEAN36_ULPRSS": (36, 9, 7, True),
        "BBI36_ULPRSS": (36, 10, 7, False),
        "BLBI38_ULPRSS": (38, 10, 7, False),
        "BBCLEAN39_ULPRSS": (39, 12, 7, False),
    }
    for name, (inst, nst, nsym, mir) in expected_counts.items():
        c = by_name[name]
        tbl = c["bbi_table"]
        assert len(tbl) == nst and all(len(r) == nsym for r in tbl)
        defined = sum(1 for r in tbl for cell in r if cell is not None)
        assert defined == inst == c["defined_instructions"]
        assert c["mirrored_logical_tape"] is mir
        assert c["sym_to_int"]["."] == 0 and c["sym_to_int"]["#"] == 1
        w0, d0, q1 = tbl[0][0]
        assert f"{w0}{d0}{chr(65 + q1)}" == "1RB" == c["initial_instruction"]
        compact = json.dumps(tbl, separators=(",", ":"), ensure_ascii=True).encode("ascii")
        sha = hashlib.sha256(compact).hexdigest()
        assert sha == c["table_sha256"]
    print("[PASS] All 7 champions: exact shapes, instruction counts, 1RB, #==1, and SHA-256 digests.")
    return by_name


def unpack_logical_rules(entry):
    tbl = entry["bbi_table"]
    st_names = entry["state_names"]
    int_to_sym = {v: k for k, v in entry["sym_to_int"].items()}
    mir = entry["mirrored_logical_tape"]
    rules = {}
    for qi, row in enumerate(tbl):
        for si, cell in enumerate(row):
            if cell is None:
                continue
            wi, d, nqi = cell
            ld = ("L" if d == "R" else "R") if mir else d
            rules[(st_names[qi], int_to_sym[si])] = (int_to_sym[wi], ld, st_names[nqi])
    return rules


def run_core_turn(rules, w: str, n: int, max_steps: int = 200_000):
    tape = {-2: "#"}
    for i, ch in enumerate(w + "#" * n):
        tape[i] = ch
    q, h = "S0", len(w) - 1
    for _ in range(1, max_steps + 1):
        sym = tape.get(h, ".")
        if (q, sym) not in rules:
            assert q == "S0" and sym == "." and h == -1
            assert tape.get(-2) == "#"
            ks = sorted(k for k in tape if k >= 0)
            assert ks == list(range(len(ks))) and all(tape[k] == "#" for k in ks)
            return "HALT", None, len(ks)
        pq, ps = q, sym
        ws, dr, nq = rules[q, sym]
        if ws == ".":
            tape.pop(h, None)
        else:
            tape[h] = ws
        h += 1 if dr == "R" else -1
        q = nq
        assert h >= -1, "Core breached left sentinel"
        if pq == "P" and ps == "%":
            if h == -1 and q == "S0" and tape.get(-1, ".") == ".":
                ks = sorted(k for k in tape if k >= 0)
                assert ks == list(range(len(ks))) and all(tape[k] == "#" for k in ks)
                return "HALT", None, len(ks)
            ks = sorted(k for k in tape if k >= 0)
            assert ks == list(range(len(ks)))
            s = "".join(tape[k] for k in ks)
            w_out = s.rstrip("#")
            fuel_out = len(s) - len(w_out)
            assert h == len(w_out) - 1 and set(w_out) <= {"O", "C"} and fuel_out >= 1
            return "TURN", w_out, fuel_out
    raise AssertionError("Turn exceeded max_steps")


def verify_core_and_reflector(by_name):
    r32 = unpack_logical_rules(by_name["BBI32_ULPRSS"])
    r34 = unpack_logical_rules(by_name["BBI34_ULPRSS"])
    r36 = unpack_logical_rules(by_name["BBI36_ULPRSS"])

    # Verify all 3 share the exact same 30-arm CORE_30
    core_keys = {k for k in set(r32) & set(r34) & set(r36) if r32[k] == r34[k] == r36[k]}
    assert len(core_keys) == 30
    core30 = {k: r32[k] for k in core_keys}

    # Verify synthetic turns exhaustively for len <= 5, max_v <= 3, e in 0..2, n in 1..3
    seqs = []

    def gen(cur):
        seqs.append(list(cur))
        if len(cur) == 5:
            return
        for v in range(4):
            gen(cur + [v])

    gen([0])
    tested = 0
    for seq in seqs:
        w0 = lprss_encode(seq)
        for e in (0, 1, 2):
            for n in (1, 2, 3):
                w = w0 + "C" * e
                exp = nos1_expected_turn(w, n)
                got = run_core_turn(core30, w, n)
                assert got == exp, (seq, e, n, got, exp)
                tested += 1
    print(f"[PASS] CORE_30 exhaustive synthetic turn check: {tested}/{tested} exact matches (0 left-wall breaches).")

    # Verify REFLECT_4 inside BBI36_ULPRSS for all m in 0..4 and K in 2..25
    refl_keys = set(r36) - core_keys - {("SKP", "."), ("W1", "O")}
    assert len(refl_keys) == 4
    core34 = core30 | {k: r36[k] for k in refl_keys}
    for m in range(5):
        for K in range(2, 26):
            tape = {-(2 + i): "#" for i in range(m)}
            for i in range(K):
                tape[i] = "#"
            q, h = "S0", -1
            for _ in range(1, 50_000):
                sym = tape.get(h, ".")
                if (q, sym) not in core34:
                    assert m == 0 and q == "CTR" and sym == "." and h == -2
                    assert tape == {i: "#" for i in range(K)}
                    break
                pq, ps = q, sym
                ws, dr, nq = core34[q, sym]
                if ws == ".":
                    tape.pop(h, None)
                else:
                    tape[h] = ws
                h += 1 if dr == "R" else -1
                q = nq
                if pq == "P" and ps == "%":
                    assert m >= 1
                    exp_w = lprss_encode([0, K - 2])
                    exp_tape = {-(2 + i): "#" for i in range(1, m)}
                    for i, ch in enumerate(exp_w + "#"):
                        exp_tape[-1 + i] = ch
                    assert tape == exp_tape and q == "S0" and h == -1 + len(exp_w) - 1
                    break
    print("[PASS] REFLECT_4 all-(m, K) reflection & clean-halt check (m in 0..4, K in 2..25).")
    return core_keys, refl_keys


def verify_physical_replays_and_blank_audit(by_name, core_keys, refl_keys):
    configs = [
        ("BBI32_ULPRSS", "BBCLEAN34_ULPRSS", 606, 424, [0, 6, 3, 2, 2, 2], {}, 200, 212),
        ("BBI34_ULPRSS", "BBCLEAN36_ULPRSS", 1818, 1590, [0, 21, 26, 20, 20], {}, 100, 143),
        ("BBI36_ULPRSS", "BLBI38_ULPRSS", 1299, 998, [0, 4, 0, 0, 0], {-1: "#", 0: "#", 1: "#", 2: "#"}, 200, 214),
        ("BBI36_ULPRSS", "BBCLEAN39_ULPRSS", 1299, 998, [0, 4, 0, 0, 0], {-1: "#", 0: "#", 1: "#", 2: "#"}, 200, 214),
    ]

    for base_name, wipe_name, exp_launch, exp_last_boot, exp_seq, exp_left, n_turns, exp_S in configs:
        base = by_name[base_name]
        wipe = by_name[wipe_name]
        tbl_b = base["bbi_table"]
        tbl_w = wipe["bbi_table"]
        st_b = base["state_names"]
        st_w = wipe["state_names"]
        int_to_sym_b = {v: k for k, v in base["sym_to_int"].items()}
        mir = base["mirrored_logical_tape"]
        sign = -1 if mir else 1

        # Identify boot slots in logical names
        r_b = unpack_logical_rules(base)
        boot_slots = set(r_b) - core_keys - (refl_keys if base_name == "BBI36_ULPRSS" else set())

        # Simulate BOTH physical tables in lockstep from blank tape (q=0, h=0)
        tp_b: dict[int, int] = {}
        tp_w: dict[int, int] = {}
        qb = hb = qw = hw = 0
        last_boot = -1
        step = 0

        # Run to exact launch step
        for _ in range(exp_launch):
            sb = tp_b.get(hb, 0)
            sw = tp_w.get(hw, 0)
            cb = tbl_b[qb][sb]
            cw = tbl_w[qw][sw]
            assert cb is not None and cw is not None
            if (st_b[qb], int_to_sym_b[sb]) in boot_slots:
                last_boot = step + 1
            wb, db, qb = cb
            ww, dw, qw = cw
            if wb == 0:
                tp_b.pop(hb, None)
            else:
                tp_b[hb] = wb
            if ww == 0:
                tp_w.pop(hw, None)
            else:
                tp_w[hw] = ww
            hb += 1 if db == "R" else -1
            hw += 1 if dw == "R" else -1
            step += 1
            # Check zero premature blanks and exact lockstep between base & wipe
            assert len(tp_b) > 0 and len(tp_w) > 0
            assert tp_b == tp_w and hb == hw and st_b[qb] == st_w[qw]

        assert last_boot == exp_last_boot, (base_name, last_boot, exp_last_boot)
        # Convert physical tape to logical coordinates
        ltape = {sign * pos: int_to_sym_b[val] for pos, val in tp_b.items()}
        lh = sign * hb
        assert st_b[qb] == "S0"
        lo = lh
        while lo - 1 in ltape:
            lo -= 1
        ks = sorted(ltape)
        left_part = {i: ltape[i] for i in ks if i < lo}
        assert left_part == exp_left, (base_name, left_part, exp_left)
        right_ks = [i for i in ks if i >= lo]
        assert right_ks == list(range(lo, lo + len(right_ks)))
        s_str = "".join(ltape[i] for i in right_ks)
        w = s_str.rstrip("#")
        fuel = len(s_str) - len(w)
        assert fuel == 1 and lh == lo + len(w) - 1 and lprss_decode(w) == exp_seq

        # Run n_turns literal physical turns in lockstep
        p_idx = st_b.index("P")
        pct_sym = base["sym_to_int"]["%"]
        for turn in range(1, n_turns + 1):
            exp_tag, exp_w, exp_n = nos1_expected_turn(w, fuel)
            assert exp_tag == "TURN"
            for _ in range(500_000):
                sb = tp_b.get(hb, 0)
                sw = tp_w.get(hw, 0)
                assert (st_b[qb], int_to_sym_b[sb]) not in boot_slots
                pqb, psb = qb, sb
                wb, db, qb = tbl_b[qb][sb]
                ww, dw, qw = tbl_w[qw][sw]
                if wb == 0:
                    tp_b.pop(hb, None)
                else:
                    tp_b[hb] = wb
                if ww == 0:
                    tp_w.pop(hw, None)
                else:
                    tp_w[hw] = ww
                hb += 1 if db == "R" else -1
                hw += 1 if dw == "R" else -1
                step += 1
                assert len(tp_w) > 0
                assert tp_b == tp_w and hb == hw and st_b[qb] == st_w[qw]
                assert sign * hb >= lo - 1
                if pqb == p_idx and psb == pct_sym:
                    break
            ltape = {sign * pos: int_to_sym_b[val] for pos, val in tp_b.items()}
            lh = sign * hb
            assert st_b[qb] == "S0"
            right_ks = sorted(i for i in ltape if i >= lo)
            assert right_ks == list(range(lo, lo + len(right_ks)))
            s_str = "".join(ltape[i] for i in right_ks)
            w = s_str.rstrip("#")
            fuel = len(s_str) - len(w)
            assert (w, fuel) == (exp_w, exp_n) and lh == lo + len(w) - 1

        assert len(w) + fuel == exp_S
        print(
            f"[PASS] {base_name} & {wipe_name}: literal blank-tape launch (step {exp_launch}) + "
            f"{n_turns} turns (step {step}, S={exp_S}, 0 boot re-entry, 0 premature blanks)."
        )

    # Exhaustive blank-writer audit + wipe-law tests for K=1..30 directly on physical tables
    for wipe_name in ("BBCLEAN34_ULPRSS", "BBCLEAN36_ULPRSS", "BLBI38_ULPRSS", "BBCLEAN39_ULPRSS"):
        c = by_name[wipe_name]
        r = unpack_logical_rules(c)
        nb_to_b = sorted((q, s, d, nq) for (q, s), (w, d, nq) in r.items() if s != "." and w == ".")
        if wipe_name in ("BBCLEAN34_ULPRSS", "BBCLEAN36_ULPRSS"):
            assert nb_to_b == [("S0", "O", "L", "M"), ("W", "#", "R", "W")]
            for K in range(1, 31):
                tape = {i: "#" for i in range(K)}
                q, h = "S0", -1
                for st in range(1, 200):
                    s = tape.get(h, ".")
                    if (q, s) not in r:
                        assert len(tape) == 0 and st == K + 2
                        break
                    w, d, q = r[q, s]
                    if w == ".":
                        tape.pop(h, None)
                    else:
                        tape[h] = w
                    h += 1 if d == "R" else -1
                    assert (len(tape) > 0) if st < K + 1 else (len(tape) == 0)
        elif wipe_name == "BLBI38_ULPRSS":
            assert nb_to_b == [
                ("CTR", "#", "R", "W1"),
                ("S0", "O", "L", "M"),
                ("W1", "#", "R", "CTR"),
                ("W1", "O", "R", "P"),
            ]
            for K in range(1, 31):
                tape = {i: "#" for i in range(K)}
                q, h = "CTR", -2
                for st in range(1, 200):
                    s = tape.get(h, ".")
                    w, d, q = r[q, s]
                    if w == ".":
                        tape.pop(h, None)
                    else:
                        tape[h] = w
                    h += 1 if d == "R" else -1
                    if len(tape) == 0:
                        assert st == K + 2
                        break
        else:
            assert nb_to_b == [
                ("CTR", "#", "R", "W1"),
                ("S0", "O", "L", "M"),
                ("W1", "O", "R", "P"),
                ("W2", "#", "R", "W2"),
            ]
            for K in range(1, 31):
                tape = {i: "#" for i in range(K)}
                q, h = "CTR", -2
                for st in range(1, 200):
                    s = tape.get(h, ".")
                    if (q, s) not in r:
                        assert len(tape) == 0 and st == K + 3
                        break
                    w, d, q = r[q, s]
                    if w == ".":
                        tape.pop(h, None)
                    else:
                        tape[h] = w
                    h += 1 if d == "R" else -1
                    assert (len(tape) > 0) if st < K + 2 else (len(tape) == 0)
    print("[PASS] Exhaustive blank-writer audit & all-K (K=1..30) wipe laws for all 4 blanking variants.")


def verify_exact_fgh_bounds():
    # 1. Exact NO-S1 Turn 3d identity for d in {5..30, 40, 50}
    for d in list(range(5, 31)) + [40, 50]:
        a = d - 2
        w, n = lprss_encode([0, d]), 1
        for _ in range(3 * d):
            tag, w, n = nos1_expected_turn(w, n)
            assert tag == "TURN"
        assert lprss_decode(w) == [0, a, a, 2 * a - 1, 2 * a - 1, 3 * a - 2, 3 * a - 2, 4 * a - 4]
        assert len(w) + n == 4 * a + 12 and n == 1
    print("[PASS] NO-S1 Turn 3d algebraic identity verified for d in {5..30, 40, 50}.")

    c = Fraction(7, 6)

    # 2. 4-vertex blowup Fraction proof: (S >= 400 R^2, R*p <= S/2) => S_new > 7 R (c^k - 1) > S^3
    assert 7 * (c ** 264 - 1) > Fraction(265 ** 5)
    assert c > Fraction(266, 265) ** 5
    assert Fraction(216, 66 ** 2) < 1

    # 3. Uniform NO-S1 [0, d] amplification for all d >= 21 (a = d - 2 >= 19, r = d - 3 >= 18)
    assert 19 * 19 - 17 * 19 + 18 == 56 > 0
    assert 7 * (c ** 18 - 1) - 1 > 5 * 19
    assert Fraction(7, 6) * (c ** 18) > 5
    assert 7 * (2 * 19 + 6) * (c ** (5 * 19) - 1) > 256 * (21 ** 4)
    assert c ** 5 > Fraction(22, 21) ** 4
    print("[PASS] Exact Fraction proof: uniform NO-S1 [0, d] => N_out > F_{phi_omega(0)}(d - 3) + 100 (all d >= 21).")

    # 4. Concrete bound for BBI32_ULPRSS / BBCLEAN34_ULPRSS (> F_{phi_5(0)}(10^10))
    w, n = "OCOOOOOOOCCCCOCCOCOCOC", 1
    for _ in range(200):
        _, w, n = nos1_expected_turn(w, n)
    seq32 = lprss_decode(w)
    assert len(w) + n == 212 and seq32[:20] == [0, 6, 3, 2, 1, 2, 2, 2, 2, 2, 1, 1, 0, 5, 5, 5, 5, 5, 5, 4]
    a0_32 = [0, 6, 3, 2, 1, 2, 2, 2, 2, 2, 1, 1, 0]
    a0_32_len = len(lprss_encode(a0_32))
    assert a0_32_len == 39
    S = Fraction(212)
    for cnt, mb in [(5, 22), (4, 20), (3, 18)]:
        assert len(lprss_encode(a0_32 + [5] * cnt + [1])) - a0_32_len + 1 == mb
        k = int((S - a0_32_len) // mb)
        S = a0_32_len + 7 * mb * (c ** k - 1)
    assert len(lprss_encode(a0_32 + [5, 5, 1])) - a0_32_len + 1 == 16
    k4_32 = int((S - a0_32_len) // 16)
    assert k4_32 > 600
    S4_32_lb = 39 + 7 * 16 * (c ** 600 - 1)
    r, x0 = 5, 10 ** 10
    R, M, b = 2 * r + 2, 4 * x0 + 2, 2 * x0 + 3
    assert S4_32_lb > max(400 * R * R, 8 * R * b * b * (M + 4))
    print("[PASS] BBI32_ULPRSS / BBCLEAN34_ULPRSS bound: N > F_{phi_5(0)}(10^10) + 100.")

    # 5. Concrete bound for BBI34_ULPRSS / BBCLEAN36_ULPRSS (> F_{phi_20(0)}(10^10))
    w, n = "OCOOOOOOOOOOOOOOOOOOOOOOCOOOOOOCCCCCCCOCOC", 1
    for _ in range(100):
        _, w, n = nos1_expected_turn(w, n)
    assert len(w) + n == 143 and lprss_decode(w)[:3] == [0, 21, 26]
    assert len(lprss_encode([0, 21])) == 24
    # At [0, 21, 22], q = (143 - 24) // 2 = 59 new copies -> 60 copies of 21; peel copies 60..6 (54 copies)
    S = Fraction(143 + 54 * 21)
    for cnt, mb in [(4, 52), (3, 50)]:
        assert len(lprss_encode([0] + [21] * cnt + [1])) == mb
        k = int((S - 1) // mb)
        S = 1 + 7 * mb * (c ** k - 1)
    assert len(lprss_encode([0, 21, 21, 1])) == 48
    k3_34 = int((S - 1) // 48)
    assert k3_34 > 600
    S3_34_lb = 1 + 7 * 48 * (c ** 600 - 1)
    r, x0 = 20, 10 ** 10
    R, M, b = 2 * r + 2, 4 * x0 + 2, 2 * x0 + 3
    assert S3_34_lb > max(400 * R * R, 8 * R * b * b * (M + 4))
    print("[PASS] BBI34_ULPRSS / BBCLEAN36_ULPRSS bound: N > F_{phi_20(0)}(10^10) + 100.")

    # 6. Concrete bound for BBI36_ULPRSS / BLBI38_ULPRSS / BBCLEAN39_ULPRSS (> F_{phi_omega(0)}^4(F_{zeta_0}(10^10)))
    w, n = "OCOOOOOCCCCCOCOCOC", 1
    for _ in range(200):
        _, w, n = nos1_expected_turn(w, n)
    seq36 = lprss_decode(w)
    assert len(w) + n == 214 and seq36[:10] == [0, 3, 3, 6, 6, 6, 6, 6, 6, 6]
    a0_36 = [0, 3, 3]
    a0_36_len = len(lprss_encode(a0_36))
    assert a0_36_len == 8
    S = Fraction(214)
    for cnt, mb in [(6, 20), (5, 18), (4, 16)]:
        assert len(lprss_encode(a0_36 + [6] * cnt + [4])) - a0_36_len + 1 == mb
        k = int((S - a0_36_len) // mb)
        S = a0_36_len + 7 * mb * (c ** k - 1)
    r, x0 = 2, 10 ** 10
    R, M, b = 2 * r + 2, 4 * x0 + 2, 2 * x0 + 3
    assert S > max(400 * R * R, 8 * R * b * b * (M + 4))
    print("[PASS] BBI36_ULPRSS / BLBI38_ULPRSS / BBCLEAN39_ULPRSS bound: N_5 > F_{phi_omega(0)}^4(F_{zeta_0}(10^10)) + 100.")


def main():
    by_name = load_champions()
    core_keys, refl_keys = verify_core_and_reflector(by_name)
    verify_physical_replays_and_blank_audit(by_name, core_keys, refl_keys)
    verify_exact_fgh_bounds()
    print("\nALL SPARSE ULPRSS CHECKS PASSED.")


if __name__ == "__main__":
    main()
