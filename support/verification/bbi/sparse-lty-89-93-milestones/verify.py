#!/usr/bin/env python3
"""Standalone pure-stdlib verifier for Sparse LTY champions (BBI89_LTY 20x5 & BBCLEAN93_LTY 21x6)."""
from __future__ import annotations

from pathlib import Path
import hashlib
import json

if not __debug__:
    raise RuntimeError("Run without -O")

HERE = Path(__file__).resolve().parent
HALT = -1


def forward_laver(W: int):
    tbl = [[0] * (W + 1) for _ in range(W + 1)]
    for b in range(1, W + 1):
        tbl[W][b] = b
    for a in range(W - 1, 0, -1):
        tbl[a][1] = a + 1
        for b in range(2, W + 1):
            prev = tbl[a][b - 1]
            tbl[a][b] = tbl[prev][a + 1] if prev != W else a + 1
    return tbl


def halfline_exits(src, domain, side):
    outcomes = [[set() for _ in row] for row in src]
    while True:
        changed = False
        for q, row in enumerate(src):
            for b, (w, d, t) in enumerate(row):
                if not (domain[q] >> b) & 1:
                    continue
                paths = set()
                if t == HALT or d == side:
                    paths.add(t)
                else:
                    for r in set().union(*outcomes[t]):
                        if r == HALT:
                            paths.add(HALT)
                        else:
                            paths.update(outcomes[r][w])
                if not paths <= outcomes[q][b]:
                    outcomes[q][b].update(paths)
                    changed = True
        if not changed:
            return [set().union(*row) for row in outcomes]


def arrivals_closure(src, domain):
    sw = len(src[0])
    virgin = len(src) * sw
    readers = [[set() for _ in row] for row in src]
    readers[0][0].add((virgin, 0))
    persists = {virgin}
    exits = {side: halfline_exits(src, domain, side) for side in (-1, 1)}
    for q, row in enumerate(src):
        for b, (w, d, t) in enumerate(row):
            if not (domain[q] >> b) & 1:
                continue
            idx = q * sw + b
            rets = {HALT} if t == HALT else exits[-d][t]
            if HALT in rets:
                persists.add(idx)
            for r in rets - {HALT}:
                readers[r][w].add((idx, -d))
    for side in (-1, 1):
        pending = [(0, 0)]
        seen = set()
        while pending:
            q, b = pending.pop()
            if (q, b) in seen or not (domain[q] >> b) & 1:
                continue
            seen.add((q, b))
            w, d, t = src[q][b]
            if t == HALT:
                continue
            if d == side:
                readers[t][0].add((virgin, side))
                pending.append((t, 0))
            else:
                for r in exits[side][t] - {HALT}:
                    pending.append((r, w))
    return readers, persists


def serialize_source_tm(src_rows):
    out = []
    for i, row in enumerate(src_rows, 1):
        arms = [f"{w}{'R' if d > 0 else 'L'}{t + 1}" for (w, d, t) in row]
        out.append(" ".join([str(i)] + arms))
    return ("\n".join(out) + "\n").encode("ascii")


def verify_cert(src_rows, src_masks, halt_slot, champ, readers, persists):
    n, sw = len(src_rows), len(src_rows[0])
    blank = n * sw
    tbl = champ["bbi_table"]
    cert = champ["certificate"]
    mp = cert["mapping"]
    wr = cert["writes"]
    decode = cert["decode"]
    Q, K = len(tbl), len(tbl[0])
    core_Q = Q - 1 if champ["has_wipe"] else Q
    assert len(mp) == n and mp[0] == 0 and max(mp) == core_Q - 1
    assert len(wr) == blank + 1 and wr[blank] == 0
    assert len(decode) == K and decode[0] == 0 and decode[1] == 1

    # Terminal writer persistence check
    for w_arm in persists:
        lsym = 0 if w_arm == blank else src_rows[w_arm // sw][w_arm % sw][0]
        assert decode[wr[w_arm]] == lsym, f"terminal writer {w_arm} bad decode"
        if lsym == 0:
            assert wr[w_arm] == 0
        elif lsym == 1:
            assert wr[w_arm] == 1

    # Full writer-coloring bisimulation check
    oblig = 0
    core_hq, core_hb = champ["core_halt_slot"]
    assert core_hq == mp[halt_slot[0]] and core_hb == 0
    for q in range(n):
        for b in range(sw):
            if not (src_masks[q] >> b) & 1:
                continue
            w, d, t = src_rows[q][b]
            u = q * sw + b
            if champ["preserve_nonblank"] and w != 0:
                assert wr[u] != 0, f"nonblank writer {u} mapped to physical blank 0"
            p = mp[q]
            for ru, _ in readers[q][b]:
                a = wr[ru]
                if t == HALT:
                    assert (q, b) == tuple(halt_slot) and a == 0
                    if champ["has_wipe"]:
                        assert tbl[p][a] == [0, "L", core_Q]
                    else:
                        assert tbl[p][a] is None
                else:
                    exp = [wr[u], "R" if d > 0 else "L", mp[t]]
                    assert tbl[p][a] == exp, f"mismatch src {(q, b)} phys {(p, a)}: {tbl[p][a]} vs {exp}"
                oblig += 1

    if champ["has_wipe"]:
        # Verify wipe state W = core_Q has ONLY (W, 1) -> [0, 'L', W] and halts at (W, 0)
        assert tbl[core_Q][1] == [0, "L", core_Q]
        assert all(tbl[core_Q][c] is None for c in range(K) if c != 1)
        assert champ["halt_slot"] == [core_Q, 0]
    else:
        assert champ["halt_slot"] == [core_hq, 0]
    return oblig


def main():
    data = json.loads((HERE / "champions.json").read_text(encoding="ascii"))
    src_obj = data["source"]
    src_rows = [[(w, 1 if d == "R" else -1, t) for (w, d, t) in row] for row in src_obj["rows"]]
    sw = src_obj["symbols"]
    assert len(src_rows) == 77 and sw == 3
    src_bytes = serialize_source_tm(src_rows)
    assert hashlib.sha256(src_bytes).hexdigest() == src_obj["source_sha256"]

    # Independently derive source_masks from raw table + halt slot [20, 0]
    halt_slot = tuple(src_obj["halt_slot"])
    assert halt_slot == (20, 0) and src_rows[20][0] == (0, -1, HALT)
    derived_masks = []
    for q, row in enumerate(src_rows):
        m = 0
        for b, (w, d, t) in enumerate(row):
            if t != HALT or (q, b) == halt_slot:
                m |= 1 << b
            else:
                assert (w, d, t) in ((0, 1, HALT), (b, 1, HALT))
        derived_masks.append(m)
    assert derived_masks == src_obj["source_masks"]
    readers, persists = arrivals_closure(src_rows, derived_masks)
    assert sum(m.bit_count() for m in derived_masks) == 144
    print(f"[PASS] Source lty-35x3-source (77x3, 144 live arms, {len(persists)} terminal writers) authenticated.")

    champs = data["champions"]
    assert len(champs) == 2
    expected_meta = {
        "BBI89_LTY": (89, 20, 5, False, False),
        "BBCLEAN93_LTY": (93, 21, 6, True, True),
    }

    for champ in champs:
        name = champ["name"]
        exp_inst, exp_Q, exp_K, exp_pnb, exp_wipe = expected_meta[name]
        tbl = champ["bbi_table"]
        assert len(tbl) == exp_Q and all(len(r) == exp_K for r in tbl)
        defined = sum(1 for r in tbl for c in r if c is not None)
        assert defined == exp_inst == champ["defined_instructions"]
        assert champ["preserve_nonblank"] is exp_pnb and champ["has_wipe"] is exp_wipe
        assert tbl[0][0] == [1, "R", 1] and champ["initial_instruction"] == "1RB"
        sha = hashlib.sha256(json.dumps(tbl, separators=(",", ":"), ensure_ascii=True).encode("ascii")).hexdigest()
        assert sha == champ["table_sha256"]

        # 1. Certificate check + tamper rejection
        oblig = verify_cert(src_rows, derived_masks, halt_slot, champ, readers, persists)
        assert oblig == 489
        bad = json.loads(json.dumps(champ))
        bad["bbi_table"][0][0] = [0, "R", 0]
        try:
            verify_cert(src_rows, derived_masks, halt_slot, bad, readers, persists)
            raise RuntimeError("SECURITY FAILURE: accepted tampered table")
        except AssertionError:
            pass
        print(f"[PASS] {name:14s}: {exp_inst} inst ({exp_Q}x{exp_K}), 1RB, sha={sha[:16]}..., {oblig} obligations, tamper rejected.")

        # 2. 100,000-step literal blank-tape lockstep replay vs lty-35x3-source (covering R1 W=8, 16, 32 roots!)
        mp = champ["certificate"]["mapping"]
        wr = champ["certificate"]["writes"]
        ts, tp = {}, {}
        qs = hs = qp = hp = 0
        roots = []
        for step in range(100_000):
            ss = ts.get(hs, 0)
            assert (derived_masks[qs] >> ss) & 1
            if qs == 41 and ts.get(hs - 1, 0) == 0 and ss == 2:
                wlen = 0
                while ts.get(hs + wlen, 0) == 2:
                    wlen += 1
                if wlen >= 7 and ts.get(hs + wlen, 0) == 1:
                    roots.append((step, wlen + 1))
            ws, ds, qs = src_rows[qs][ss]
            if ws:
                ts[hs] = ws
            else:
                ts.pop(hs, None)
            hs += ds

            sp = tp.get(hp, 0)
            arm = tbl[qp][sp]
            assert arm is not None
            wp, dp, qp = arm
            if wp:
                tp[hp] = wp
            else:
                tp.pop(hp, None)
            hp += 1 if dp == "R" else -1
            assert hp == hs and qp == mp[qs]
            if exp_pnb:
                assert set(ts.keys()) <= set(tp.keys()) and len(tp) > 0
        assert roots == [(471, 8), (2687, 16), (78717, 32)], (name, roots)
        print(f"[PASS] {name:14s}: 100,000-step literal blank-tape lockstep PASS (roots W=8,16,32 at 471, 2687, 78717).")

        # 3. Direct frozen-packed F_1(1)=4 halt, multi-round M(8,2,1)->1111 halt, and 24/24 all-history differential trials!
        pj = 19
        # 3a. Single-round seed [2, 2, 1, 2, 2, 2] at plantJ -> F_1(1) = 4
        wids_n1 = [48, 50, 40, 33, 34, 30]
        tp = {idx: wr[u] for idx, u in enumerate(wids_n1)}
        qp, hp = mp[pj], -1
        fb = None
        for st in range(1, 50_000):
            sp = tp.get(hp, 0)
            arm = tbl[qp][sp]
            if arm is None:
                if exp_wipe:
                    assert not tp and fb == st - 1 and (qp, sp) == tuple(champ["halt_slot"])
                else:
                    lo, hi = min(tp), max(tp)
                    assert [tp.get(k, 0) for k in range(lo, hi + 1)] == [1, 1, 1, 1]
                    assert (qp, sp) == tuple(champ["halt_slot"])
                break
            wp, dp, qp = arm
            if wp:
                tp[hp] = wp
            else:
                tp.pop(hp, None)
            hp += 1 if dp == "R" else -1
            if not tp and fb is None:
                fb = st
        else:
            raise AssertionError(f"{name} F_1(1)=4 timeout")

        # 3b. Multi-round seed M(8, 2, 1) -> full Retry + Positive Return + kernel + halt on 1111 (5776 core / 5781 wiped steps)
        wids_mr = [48] + [50] * 5 + [40] + [33] + [34] * 5 + [30]
        M_mr = [2] * 6 + [1] + [2] * 7
        ts_mr = {idx: sym for idx, sym in enumerate(M_mr)}
        tp_mr = {idx: wr[u] for idx, u in enumerate(wids_mr)}
        qs_mr, hs_mr = pj, -1
        qp_mr, hp_mr = mp[pj], -1
        fb_mr = None
        for st in range(1, 50_000):
            ss = ts_mr.get(hs_mr, 0)
            if (qs_mr, ss) == halt_slot:
                assert st - 1 == 5776 and tp_mr == ts_mr
                assert sorted(tp_mr.values()) == [1, 1, 1, 1] and max(tp_mr) - min(tp_mr) + 1 == 4
                assert fb_mr is None
                if exp_wipe:
                    for wst in range(1, 20):
                        sp = tp_mr.get(hp_mr, 0)
                        arm = tbl[qp_mr][sp]
                        if arm is None:
                            assert not tp_mr and fb_mr == st - 1 + wst - 1 == 5781 and (qp_mr, sp) == tuple(champ["halt_slot"])
                            break
                        wp, dp, qp_mr = arm
                        if wp:
                            tp_mr[hp_mr] = wp
                        else:
                            tp_mr.pop(hp_mr, None)
                        hp_mr += 1 if dp == "R" else -1
                        if not tp_mr and fb_mr is None:
                            fb_mr = st - 1 + wst
                    else:
                        raise AssertionError(f"{name} wipe timeout")
                else:
                    assert tbl[qp_mr][tp_mr.get(hp_mr, 0)] is None and (qp_mr, 0) == tuple(champ["halt_slot"])
                break
            ws, ds, qs_mr = src_rows[qs_mr][ss]
            if ws:
                ts_mr[hs_mr] = ws
            else:
                ts_mr.pop(hs_mr, None)
            hs_mr += ds
            sp = tp_mr.get(hp_mr, 0)
            wp, dp, qp_mr = tbl[qp_mr][sp]
            if wp:
                tp_mr[hp_mr] = wp
            else:
                tp_mr.pop(hp_mr, None)
            hp_mr += 1 if dp == "R" else -1
            assert hp_mr == hs_mr and qp_mr == mp[qs_mr]
            if exp_pnb:
                assert set(ts_mr.keys()) <= set(tp_mr.keys()) and len(tp_mr) > 0
            if not tp_mr and fb_mr is None:
                fb_mr = st
        else:
            raise AssertionError(f"{name} M(8,2,1) timeout")

        if exp_pnb:
            nb2b = [(p, a, arm[1], arm[2]) for p, row in enumerate(tbl) for a, arm in enumerate(row) if arm is not None and a != 0 and arm[0] == 0]
            assert len(nb2b) == 10 and (20, 1, "L", 20) in nb2b

        trials = 0
        for W in (4, 8, 16):
            ltbl = forward_laver(W)
            for b in (2, 4, 8):
                if 2 * b > W:
                    continue
                for i in range(1, 5):
                    wval = 1
                    for _ in range(i - 1):
                        wval = ltbl[1][wval]
                    ep = ltbl[wval][b] != W
                    wids = [48] + [50] * (W - b - 1) + [40] * i + [33] + [34] * (W - 3) + [30]
                    M_log = [2] * (W - b) + [1] * i + [2] * (W - 1)
                    ts = {idx: sym for idx, sym in enumerate(M_log)}
                    tp = {idx: wr[u] for idx, u in enumerate(wids)}
                    qs, hs = pj, -1
                    qp, hp = mp[pj], -1
                    fb = None
                    saw = None
                    for st in range(1, 400_000):
                        if st > 1 and qs == pj:
                            saw = "NEXT"
                            break
                        ss = ts.get(hs, 0)
                        if (qs, ss) == halt_slot:
                            # Source halts here in 1 step (0, L, HALT); sparse BBI89 halts immediately (0 steps)
                            if exp_wipe:
                                for wst in range(1, i + 10):
                                    sp = tp.get(hp, 0)
                                    arm = tbl[qp][sp]
                                    if arm is None:
                                        assert not tp and fb == st - 1 + wst - 1
                                        saw = "HALT_BLANK"
                                        break
                                    wp, dp, qp = arm
                                    if wp:
                                        tp[hp] = wp
                                    else:
                                        tp.pop(hp, None)
                                    hp += 1 if dp == "R" else -1
                                    if not tp and fb is None:
                                        fb = st - 1 + wst
                            else:
                                assert tbl[qp][tp.get(hp, 0)] is None
                                lo, hi = min(tp), max(tp)
                                assert [tp.get(k, 0) for k in range(lo, hi + 1)] == [1] * (i + 1)
                                saw = "HALT_ONES"
                            break
                        ws, ds, qs = src_rows[qs][ss]
                        if ws:
                            ts[hs] = ws
                        else:
                            ts.pop(hs, None)
                        hs += ds
                        sp = tp.get(hp, 0)
                        wp, dp, qp = tbl[qp][sp]
                        if wp:
                            tp[hp] = wp
                        else:
                            tp.pop(hp, None)
                        hp += 1 if dp == "R" else -1
                        assert hp == hs and qp == mp[qs]
                        if exp_pnb:
                            assert set(ts.keys()) <= set(tp.keys()) and len(tp) > 0
                    if not ep:
                        exp = [2] * (2 * W - b) + [1] * i + [2] * (2 * W - 1)
                        assert saw == "NEXT" and [ts.get(hs + 1 + k, 0) for k in range(len(exp))] == exp and len(ts) == len(exp)
                    elif W == 4:
                        assert saw == ("HALT_BLANK" if exp_wipe else "HALT_ONES")
                    else:
                        exp = [2] * (W // 4) + [1] * (i + 1) + [2] * (W // 2 - 1)
                        assert saw == "NEXT" and [ts.get(hs + 1 + k, 0) for k in range(len(exp))] == exp and len(ts) == len(exp)
                    trials += 1
        print(f"[PASS] {name:14s}: F_1(1)=4 + multi-round M(8,2,1)->1111 + {trials}/{trials} all-history differential trials PASS.")

    print("\nALL SPARSE LTY CHECKS PASSED.")


if __name__ == "__main__":
    main()
