#!/usr/bin/env python3
"""Standalone pure-stdlib verifier for BBI70_BM4_X6 (70 inst, 12x15, first_blank == halt_steps)."""
from __future__ import annotations

from pathlib import Path
import hashlib
import json

if not __debug__:
    raise RuntimeError("Run without -O")

HERE = Path(__file__).resolve().parent
HALT = -1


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


def bm4_recurrence(fields, m):
    f = list(fields)
    while f and f[0] == 0:
        f.pop(0)
    d, *tail = f
    if len(tail) < d:
        tail = tail + [0] * (d - len(tail))
    copied = [tail[i] + d * (tail[i] >= m + d - 1 - i) for i in range(d)]
    out = copied + tail
    while out and out[0] == 0:
        out.pop(0)
    return out


def encode_fields(fields):
    return "".join("1" * v + "S" for v in fields)


def verify_certificate(src_tbl, src_halt, tgt_tbl, cert):
    Q75, sw = len(src_tbl), len(src_tbl[0])
    Q, K = len(tgt_tbl), len(tgt_tbl[0])
    hq, hb = src_halt

    rows, derived_masks = [], []
    for q in range(Q75):
        row, m = [], 0
        for b in range(sw):
            c = src_tbl[q][b]
            if c is not None:
                row.append((c[0], 1 if c[1] == "R" else -1, c[2]))
                m |= 1 << b
            elif (q, b) == (hq, hb):
                row.append((0, 1, HALT))
                m |= 1 << b
            else:
                row.append((0, 1, HALT))
        rows.append(row)
        derived_masks.append(m)
    assert cert["source_masks"] == derived_masks, "TAMPER: source_masks mismatch"

    readers, persists = arrivals_closure(rows, derived_masks)
    blank = Q75 * sw
    mapping = cert["mapping"]
    writes = cert["writes"]
    assert len(mapping) == Q75 and mapping[0] == 0 and max(mapping) == Q - 1
    assert len(writes) == blank + 1 and writes[blank] == 0

    obligations = 0
    for q in range(Q75):
        for b in range(sw):
            if not (derived_masks[q] >> b) & 1:
                continue
            w, d, t = rows[q][b]
            u = q * sw + b
            # Strict nonblank preservation guarantees 0 premature blanks
            if w != 0:
                assert writes[u] != 0, f"nonblank writer {u} colored blank 0"
            if u in persists and w == 0:
                assert writes[u] == 0, f"terminal blank writer {u} colored nonzero"
            p = mapping[q]
            exp = None if t == HALT else [writes[u], "R" if d > 0 else "L", mapping[t]]
            for r_u, _ in readers[q][b]:
                a = writes[r_u]
                if t == HALT:
                    assert a == 0, "halt arm must read physical blank 0"
                assert tgt_tbl[p][a] == exp, f"bisimulation mismatch at src {(q, b)} phys {(p, a)}"
                obligations += 1
    return obligations, len(persists)


def check_cover(H, K, m, x, n_cuts, image):
    assert H <= m <= K - H + 1 and H >= 9
    fields = [K] * H + [0] * 10
    for _ in range(n_cuts):
        fields = bm4_recurrence(fields, m)
    f_full = [K] * H + [0] * K
    for _ in range(n_cuts):
        f_full = bm4_recurrence(f_full, m)
    pad = len(f_full) - len(fields)
    assert pad >= 0 and fields + [0] * pad == f_full
    parents = [[] for _ in range((len(f_full) + K - 1) // K)]
    for slot, v in enumerate(reversed(f_full)):
        col, row = divmod(slot, K)
        if v:
            assert v <= slot and v % K == 0 and len(parents[col]) == row
            parents[col].append(col - v // K)
    source = [(), (0,), (1, 1), (2,) * (x + 2)] + [(j - 1,) for j in range(4, x + 4)]
    assert len(source) == len(image) and image[-1] == len(parents) - 1
    assert all(a < b for a, b in zip(image, image[1:]))
    edges = 0
    for j, src in enumerate(source):
        for row, pred in enumerate(src):
            col = image[j]
            while col > image[pred]:
                assert row < len(parents[col])
                col = parents[col][row]
            assert col == image[pred]
            edges += 1
    return edges


def main():
    data = json.loads((HERE / "champion.json").read_text(encoding="ascii"))
    champ = data["champion"]
    src = data["source"]
    cert = data["certificate"]

    tbl70 = champ["bbi_table"]
    tbl75 = src["bbi_table"]
    Q, K = len(tbl70), len(tbl70[0])
    Q75, sw = len(tbl75), len(tbl75[0])
    assert (Q, K) == (12, 15) and (Q75, sw) == (20, 14)
    assert sum(1 for r in tbl70 for c in r if c is not None) == 70 == champ["defined_instructions"]
    assert sum(1 for r in tbl75 for c in r if c is not None) == 75 == src["defined_instructions"]
    assert tbl70[0][0] == [1, "R", 1] and tbl75[0][0] == [1, "R", 1]
    assert tbl70[champ["halt_slot"][0]][champ["halt_slot"][1]] is None
    assert tbl75[src["halt_slot"][0]][src["halt_slot"][1]] is None

    sha70 = hashlib.sha256(json.dumps(tbl70, separators=(",", ":"), ensure_ascii=True).encode("ascii")).hexdigest()
    sha75 = hashlib.sha256(json.dumps(tbl75, separators=(",", ":"), ensure_ascii=True).encode("ascii")).hexdigest()
    assert sha70 == champ["table_sha256"] and sha75 == src["table_sha256"]
    print(f"[PASS] Shapes, counts (70 & 75), 1RB, and SHA-256 digests ({sha70[:16]}...).")

    # 1. Tamper-resistant writer-coloring bisimulation + nonblank preservation
    obligations, n_pers = verify_certificate(tbl75, src["halt_slot"], tbl70, cert)
    bad_cert = dict(cert, source_masks=[0] * Q75)
    try:
        verify_certificate(tbl75, src["halt_slot"], tbl70, bad_cert)
        raise RuntimeError("SECURITY FAILURE: accepted zeroed-mask tamper")
    except AssertionError:
        pass
    print(f"[PASS] Writer-coloring bisimulation: {obligations} obligations, {n_pers} terminal writers, tamper rejected.")

    # 2. Exhaustive nonblank-to-blank writer audit on RAW 12x15 70-inst table
    nb_to_b = [
        (p, a, c[1], c[2])
        for p in range(Q)
        for a in range(K)
        if (c := tbl70[p][a]) is not None and a != 0 and c[0] == 0
    ]
    assert nb_to_b == [(0, 3, "R", 1), (9, 3, "R", 4), (9, 5, "R", 9)]
    print(f"[PASS] Exhaustive blank-writer audit on raw 70-inst table: exactly 3 nonblank->blank arms {nb_to_b}.")

    # 3. Literal blank-tape lockstep replay of RAW 70-inst vs 75-inst through boot + 4 full live cuts!
    st75 = src["state_to_idx"]
    sym75 = src["sym_to_int"]
    int_to_sym75 = {v: k for k, v in sym75.items()}
    q_next = st75["NEXT"]
    s_one = sym75["1"]
    mp = cert["mapping"]

    boot_state_names = {"B_U"}
    boot_syms = {"E", "u", "U"}
    boot_slots = set()
    for qname, qi in st75.items():
        for sname, si in sym75.items():
            if tbl75[qi][si] is None:
                continue
            if qname in boot_state_names or sname in boot_syms or (qname, sname) in (("R_TO_M", "."), ("COPY1", "D")):
                boot_slots.add((qi, si))
    assert len(boot_slots) == 13

    t75, t70 = {}, {}
    q75 = h75 = q70 = h70 = step = 0
    fields = [19] * 9 + [0] * 10
    m = 11
    for phase in range(5):  # 0 = boot, 1..4 = live cuts
        while True:
            s75 = t75.get(h75, 0)
            s70 = t70.get(h70, 0)
            if phase >= 1:
                assert (q75, s75) not in boot_slots, f"boot slot fired post-boot in cut {phase}"
            w75, d75, q75 = tbl75[q75][s75]
            w70, d70, q70 = tbl70[q70][s70]
            if w75 == 0:
                t75.pop(h75, None)
            else:
                t75[h75] = w75
            if w70 == 0:
                t70.pop(h70, None)
            else:
                t70[h70] = w70
            h75 += 1 if d75 == "R" else -1
            h70 += 1 if d70 == "R" else -1
            step += 1
            assert h70 == h75 and q70 == mp[q75]
            assert set(t75.keys()) <= set(t70.keys()) and len(t70) > 0
            if q75 == q_next and t75.get(h75, 0) == s_one:
                break
        lo, hi = min(t75), max(t75)
        assert h75 == lo
        raw = "".join(int_to_sym75[t75.get(i, 0)] for i in range(lo, hi + 1))
        if phase == 0:
            assert step == 4559 and raw == encode_fields(fields) and len(t70) == len(t75)
        else:
            fields = bm4_recurrence(fields, m)
            assert raw == encode_fields(fields) and len(t70) == len(t75)
    print(f"[PASS] Literal blank-tape lockstep (RAW 70-inst vs 75-inst): boot (4,559) + 4 full cuts ({step:,} steps, 0 premature blanks).")

    # 4. Adversarial single-cut suite + terminating seeds on 75-inst source (lifted by bisimulation to 70-inst)
    passed = 0
    for d in (1, 2, 3, 4, 5, 7, 11, 19):
        cases = []
        for delta in (-1, 0, 1):
            vals = [max(0, m + d - 1 - i + delta) for i in range(d)]
            cases.extend([vals, vals + [0, 1]])
        cases.extend([
            [0] * d,
            [0] * d + [2],
            [(m + d - 1 - i) if i % 2 == 0 else 0 for i in range(d)],
        ])
        for tail in cases:
            out = [tail[i] + d * (tail[i] >= m + d - 1 - i) for i in range(d)] + tail
            while out and out[0] == 0:
                out.pop(0)
            s_in = encode_fields([d, *tail])
            tp = {i: sym75[ch] for i, ch in enumerate(s_in)}
            q, h = q_next, 0
            fb = None
            for st in range(1, 3_000_000):
                s = tp.get(h, 0)
                if tbl75[q][s] is None:
                    assert not out and q == q_next and s == 0 and not tp and fb == st - 1
                    break
                assert (q, s) not in boot_slots
                w, dr, q = tbl75[q][s]
                if w == 0:
                    tp.pop(h, None)
                else:
                    tp[h] = w
                h += 1 if dr == "R" else -1
                if not tp and fb is None:
                    fb = st
                if out and q == q_next and tp.get(h, 0) == s_one:
                    assert fb is None
                    lo, hi = min(tp), max(tp)
                    assert h == lo and "".join(int_to_sym75[tp.get(i, 0)] for i in range(lo, hi + 1)) == encode_fields(out)
                    break
            else:
                raise AssertionError(f"timeout on d={d}")
            passed += 1

    for seed in ([0], [0] * 5, [0] * 19, [19] + [0] * 19, [19, 19] + [0] * 19, [1, 11, 0, 0]):
        s_in = encode_fields(seed)
        tp = {i: sym75[ch] for i, ch in enumerate(s_in)}
        q, h, fb = q_next, 0, None
        for st in range(1, 3_000_000):
            s = tp.get(h, 0)
            if tbl75[q][s] is None:
                assert q == q_next and s == 0 and not tp and fb == st - 1
                break
            assert (q, s) not in boot_slots
            w, dr, q = tbl75[q][s]
            if w == 0:
                tp.pop(h, None)
            else:
                tp[h] = w
            h += 1 if dr == "R" else -1
            if not tp and fb is None:
                fb = st
        else:
            raise AssertionError("seed timeout")
    print(f"[PASS] {passed}/{passed} adversarial cuts + 6/6 terminating blank-halt seeds (first_blank == halt_steps).")

    # 5. Cut 10 Cover of Sigma(W(B_7) Z^6) (H=9, K=19, m=11, x=6)
    edges = check_cover(9, 19, 11, 6, 10, [0, 6, 9, 11, 12, 13, 14, 15, 16, 18])
    assert edges == 17
    print(f"[PASS] Cut 10 Cover of Sigma(W(B_7) Z^6) verified: H=9 <= m=11 <= K-H+1=11, {edges}/17 parent edges.")
    print("\nALL SPARSE BM4 CHECKS PASSED.")


if __name__ == "__main__":
    main()
