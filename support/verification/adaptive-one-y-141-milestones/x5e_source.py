"""Canonical clean source generator for Construction X5e (Unconditional Binary Adaptive 1-Y).

Exact even-height invariant W' = 2W + 4D (W = 0 mod 4, H' = 2H + 2 + 2D even forever, H_0 = 2 -> H_1 = 60).
Architectural upgrades over X5c (237 states / 349 arms -> 221 states / 333 arms, -16 states / -16 arms):
1. Drops dummy R[0] in cursor-W (length W-1 = 2H+3, g_0 = W+4) and starts j=0 at null_L_take:
   - Call B uses cb_p2 -> past_proc (deletes cb_s0, cb_plant, cb_step0)
   - Call C enters null_L_take via cc_q1 (deletes cc_q2, cc_q3, cc_q4, cc_er, null_R_skip0)
   - At j=H, adv_cut1(0) -> cl_L directly (deletes cl_b0 and makes adv_cut2 1-arm)
2. Final null erases cells 2,1,0 -> fm1 -> fm2 -> fill_gap at cell 3 (fills exact g = W+4D ones, deletes fm3):
   - Preserves exact W' = 2W + 4D = 0 mod 4 (even H' forever, matching CORE3's even-S invariant!).
3. Unifies enter_board into west_data/west_zero via west_peek (deletes enter_board, enter_board0, at_out).
4. Loop-compresses seed_s1 (deletes seed_s2, seed_3) and merges trivial 1-arm endings (boot_turn/pl_to0->left_W, to_left->er_proto).
"""
import hashlib
import json
from collections import deque
from pathlib import Path

if not __debug__:
    raise RuntimeError("x5e_source.py must not be run with -O (assertions are load-bearing)")

CORE3_PATH = Path(__file__).resolve().parent / 'core3_source.json'
L, R = -1, 1


def live(t, start):
    names = {start}
    q = deque([start])
    while q:
        p = q.popleft()
        for b in (0, 1):
            if (p, b) not in t:
                continue
            dst = t[p, b][2]
            if dst != 'halt' and dst not in names:
                names.add(dst)
                q.append(dst)
    return {k: v for k, v in t.items() if k[0] in names}


def build_x5e():
    t = {}

    def a(q, b, w, d, nxt):
        if (q, b) in t:
            raise ValueError(f"Duplicate arm ({q}, {b})")
        t[q, b] = (w, d, nxt)

    def z(q, d, nxt):
        a(q, 0, 0, d, nxt)

    def o(q, d, nxt):
        a(q, 1, 1, d, nxt)

    def walk(q, d, nxt):
        o(q, d, q)
        z(q, d, nxt)

    def double(q, d, nxt):
        o(q, d, q)
        z(q, d, q + '0')
        o(q + '0', d, q)
        z(q + '0', d, nxt)

    # 1. Load inherited CORE3 kernel (C6..F8 unmodified)
    upstream = json.loads(CORE3_PATH.read_text())
    for key, val in upstream['rules'].items():
        q, b = key.split()
        t[q, int(b)] = tuple(val)

    del t['next_field', 0]
    t['next_field', 1] = (1, R, 'read2')
    t['read2', 1] = (1, R, 'read_three')
    t['read_three', 1] = (1, R, 'read4')

    # 2. Positive cut threshold copier: seed 5 ones at -3..1 (00 at 2,3),
    # then right-to-left half-read 1^W (odd offsets W-3, W-5, ..., 1 -> W/2 - 1 ones)
    # yielding exact S = W/2 + 4 = H + 6 (even whenever H is even, W = 0 mod 4).
    t['read4', 1] = (0, L, 'seed0')
    a('seed0', 1, 0, L, 'seed_s1')
    o('seed_s1', L, 'seed_s1')
    a('seed_s1', 0, 1, L, 'seed_4')
    a('seed_4', 0, 1, L, 'seed_5')
    a('seed_5', 0, 1, R, 'ret_T')

    walk('ret_T', R, 'ret_T_sep')
    z('ret_T_sep', R, 'seek_mark')
    double('seek_mark', R, 'restore_gap')
    z('restore_gap', R, 'restore_gap')
    o('restore_gap', R, 'restore_T')

    o('restore_T', R, 'restore_T')
    z('restore_T', R, 'rt_peek')
    z('rt_peek', L, 'rt_backW')
    z('rt_backW', L, 'rt_skipW1')
    o('rt_skipW1', L, 'rt_skipW2')
    o('rt_skipW2', L, 'take_T')
    o('rt_peek', L, 'rt_fix')
    a('rt_fix', 0, 1, L, 'rt_skip')
    o('rt_skip', L, 'take_T')

    a('take_T', 1, 0, L, 'back_T')
    z('take_T', L, 'end_T_sep')
    walk('back_T', L, 'back_T_sep')
    z('back_T_sep', L, 'back_T_sep')
    o('back_T_sep', L, 'back_board')
    double('back_board', L, 'emit')
    o('emit', L, 'emit')
    a('emit', 0, 1, R, 'ret_T')

    z('end_T_sep', L, 'end_T_sep')
    o('end_T_sep', L, 'west_data')

    # 3. Null cuts (nonfinal 4-cell left shift + final gap fill W' = 2W + 4D, H' = 2H + 2 + 2D)
    t['read4', 0] = (0, R, 'has_tail')
    o('has_tail', L, 'fill_sep')
    a('fill_sep', 0, 1, R, 'shift_field')
    o('shift_field', R, 'shift_field')
    z('shift_field', R, 'shift_check')
    o('shift_check', L, 'bury_gap')
    a('bury_gap', 0, 1, L, 'prev1')
    o('prev1', L, 'prev2')
    o('prev2', L, 'prev3')
    o('prev3', L, 'prev4')
    a('prev4', 1, 0, R, 'shift_field')
    z('shift_check', L, 'last_gap')
    z('last_gap', L, 'shorten1')
    a('shorten1', 1, 0, L, 'shorten2')
    a('shorten2', 1, 0, L, 'shorten3')
    a('shorten3', 1, 0, L, 'shorten4')
    a('shorten4', 1, 0, L, 'west_data')
    o('west_data', L, 'west_data')
    z('west_data', L, 'west_zero')
    o('west_zero', L, 'west_data')
    z('west_zero', L, 'west_peek')
    z('west_peek', R, 'to_left2')
    z('to_left2', R, 'er_proto')
    o('west_peek', R, 'cross_1')
    z('cross_1', R, 'skip_z2')

    # Final null: erase cells 2,1,0 -> fm1 -> fm2 -> fill_gap at cell 3 (fills exact g = W + 4D ones -> W' = 2W + 4D!)
    z('has_tail', L, 'er_sep')
    z('er_sep', L, 'er2')
    a('er2', 1, 0, L, 'er1')
    a('er1', 1, 0, L, 'er0')
    a('er0', 1, 0, R, 'fm1')
    z('fm1', R, 'fm2')
    z('fm2', R, 'fill_gap')
    a('fill_gap', 0, 1, R, 'fill_gap')
    o('fill_gap', R, 'fuel_east')

    # 4. Gate P: P=1 warmup->2; P=2 precursor->0 (Call A sets P'=W'); P=3 halt; P>=4 batch->P-1
    walk('fuel_east', R, 'fuel_sep')
    z('fuel_sep', R, 'fuel')
    o('fuel', R, 'fuel2')
    a('fuel2', 0, 1, L, 'leftP')
    o('fuel2', R, 'fuel3')
    z('fuel3', L, 'er_p2')
    a('er_p2', 1, 0, L, 'er_p1')
    a('er_p1', 1, 0, L, 'leftP')
    o('fuel3', R, 'fuel4')
    z('fuel4', R, 'halt')
    o('fuel4', R, 'fuel_end')
    o('fuel_end', R, 'fuel_end')
    z('fuel_end', L, 'erase_fuel')
    a('erase_fuel', 1, 0, L, 'leftP')
    walk('leftP', L, 'back_sep')
    z('back_sep', L, 'left_W')
    o('left_W', L, 'left_W')
    z('left_W', R, 'copy_pos')

    # 5. Direct cursor-W (length W-1 = 2H+3, g_0 = W+4) triangle constructor with unified 3-call copy_pos
    a('copy_pos', 1, 0, L, 'past_proc')
    walk('past_proc', L, 'append_pos')
    o('append_pos', L, 'append_pos')
    a('append_pos', 0, 1, R, 'back_pos')
    walk('back_pos', R, 'hole_pos')
    o('hole_pos', R, 'hole_pos')
    a('hole_pos', 0, 1, R, 'copy_pos')
    z('copy_pos', R, 'cp_check')

    o('cp_check', R, 'nr_B')
    z('cp_check', R, 'cp_z')
    z('cp_z', R, 'cp_z2')

    # Call A (00 0 0): shift P' right 1 -> [W'] 00 [P'=W'] -> back_sep -> left_W -> copy_pos
    z('cp_z2', L, 'ca_0')
    z('ca_0', L, 'ca_1')
    z('ca_1', L, 'ca_w')
    a('ca_w', 0, 1, L, 'ca_Y')
    o('ca_Y', L, 'ca_Y')
    z('ca_Y', R, 'ca_er')
    a('ca_er', 1, 0, L, 'back_sep')

    # Call B (00 1): shift cursor-W left 2 (-> 000 gap) and enter past_proc directly!
    o('cp_z', L, 'cb_0')
    z('cb_0', L, 'cb_1')
    z('cb_1', L, 'cb_Y')
    walk('cb_Y', L, 'sh_er1')
    a('sh_er1', 1, 0, L, 'sh_er2')
    a('sh_er2', 1, 0, L, 'cb_X')
    o('cb_X', L, 'cb_X')
    a('cb_X', 0, 1, L, 'cb_p2')
    z('cb_p2', L, 'past_proc')

    # Call C (000 1): erase cursor[0] (00 gap after proto), keep cursor[1]=1 (L), punch cursor[2..3]=00 -> null_L_take!
    o('cp_z2', L, 'cc_0')
    z('cc_0', L, 'cc_1')
    z('cc_1', L, 'cc_2')
    z('cc_2', L, 'cc_C')
    o('cc_C', L, 'cc_C')
    z('cc_C', R, 'cc_p0')
    a('cc_p0', 1, 0, R, 'cc_p1')
    o('cc_p1', R, 'cc_p2')
    a('cc_p2', 1, 0, R, 'cc_p3')
    a('cc_p3', 1, 0, L, 'cc_q1')
    z('cc_q1', L, 'null_L_take')

    # Column j positives (odd offsets 1, 3, ..., 2j-1 of L)
    o('col_start', R, 'L_pos_take')
    z('L_pos_take', L, 'L_rewind')
    o('L_rewind', L, 'L_rewind')
    z('L_rewind', R, 'null_L_skip0')

    a('L_pos_take', 1, 0, L, 'pl_L1')
    walk('pl_L1', L, 'pl_L2')
    z('pl_L2', L, 'pl_board')
    o('pl_board', L, 'pl_board')
    z('pl_board', L, 'pl_boardz')
    o('pl_boardz', L, 'pl_board')
    z('pl_boardz', R, 'left_W')

    # Column j nulls (even offsets 2, 4, ..., 2j of L + all 2(H-j) ones of R)
    o('null_L_skip0', R, 'nr_Lskip')
    a('null_L_take', 1, 0, L, 'ng_L1')
    z('null_c2', R, 'null_R_take')
    a('null_R_take', 1, 0, L, 'ng_R1')
    walk('ng_R1', L, 'ng_R2')
    z('ng_R2', L, 'ng_L1')

    walk('ng_L1', L, 'ng_L2')
    z('ng_L2', L, 'ng_board')
    o('ng_board', L, 'ng_board')
    z('ng_board', L, 'ng_boardz')
    o('ng_boardz', L, 'ng_board')
    z('ng_boardz', R, 'ext0')
    a('ext0', 0, 1, L, 'ext1')
    a('ext1', 0, 1, L, 'ext2')
    a('ext2', 0, 1, L, 'ext3')
    a('ext3', 0, 1, R, 'walk_proto')
    o('walk_proto', R, 'walk_proto')
    z('walk_proto', L, 'last3')
    o('last3', L, 'last2')
    o('last2', L, 'last1')
    o('last1', L, 'last0')
    a('last0', 1, 0, R, 'nr_B')

    # Unified L-parity return loop
    double('nr_B', R, 'nr_ev')
    o('nr_ev', R, 'nr_od')
    o('nr_od', R, 'nr_ev')
    a('nr_ev', 0, 1, R, 'nr_Lskip')
    o('nr_Lskip', R, 'null_L_take')
    z('nr_Lskip', R, 'null_c2')
    z('nr_od', R, 'nr_odz')
    o('nr_odz', L, 'nr_Prest')
    a('nr_Prest', 0, 1, R, 'nr_Pskip')
    o('nr_Pskip', R, 'L_pos_take')
    z('nr_odz', R, 'nr_R')
    o('nr_R', R, 'nr_R')
    a('nr_R', 0, 1, R, 'null_R_take')

    # Cursor advance / final cleanup (adv_cut1(0) -> cl_L directly at j=H!)
    z('null_R_take', L, 'adv_wR')
    o('adv_wR', L, 'adv_wR')
    a('adv_wR', 0, 1, L, 'adv_f1')
    a('adv_f1', 0, 1, R, 'adv_s1')
    o('adv_s1', R, 'adv_cut1')
    a('adv_cut1', 1, 0, R, 'adv_cut2')
    a('adv_cut2', 1, 0, L, 'adv_b0')
    z('adv_b0', L, 'adv_toL')
    o('adv_toL', L, 'adv_toL')
    z('adv_toL', R, 'col_start')

    z('adv_cut1', L, 'cl_L')
    a('cl_L', 1, 0, L, 'cl_L')
    z('cl_L', L, 'cl_b')
    z('cl_b', L, 'cl_board')
    o('cl_board', L, 'cl_board')
    z('cl_board', L, 'cl_boardz')
    o('cl_boardz', L, 'cl_board')
    z('cl_boardz', R, 'cl_to0')
    z('cl_to0', R, 'er_proto')
    a('er_proto', 1, 0, R, 'er_proto')
    z('er_proto', R, 'next_field')

    # 6. Blank warmup boot: writes bits '100' + '1'*8 right-to-left (L),
    # leaving west-to-east logical tape 1^8 00 1 (W_0 = 8, H_0 = 2, P_0 = 1) -> left_W -> copy_pos
    bits = '100' + '1' * 8
    for i, b in enumerate(bits):
        q = 'boot' if i == 0 else f'boot{i}'
        a(q, 0, int(b), L, f'boot{i+1}' if i + 1 < len(bits) else 'left_W')

    return live(t, 'boot')


def apply_expect(f, S):
    if f[0] == 3:
        return f[1:]
    d = f[0] - 4
    tail = f[1:]
    return [tail[i] + (d if tail[i] >= S - 1 + d - 1 - i else 0) for i in range(1, d)] + tail


def audit_and_export(out_path):
    t = build_x5e()
    vis = set()

    def sim(tape, q, h, stop_fn, limit=800000):
        for s in range(1, limit + 1):
            b = tape.get(h, 0)
            vis.add((q, b))
            w, d, q = t[q, b]
            if w:
                tape[h] = 1
            else:
                tape.pop(h, None)
            h += d
            if stop_fn(s, q, h, tape):
                return s, q, h, tape
        raise AssertionError("sim timeout")

    s_t2, _, h_t2, tp_t2 = sim({}, 'boot', 0, lambda s, q, h, tp: q == 'next_field')
    s_w1, _, _, tp_w1 = sim({}, 'boot', 0, lambda s, q, h, tp: q == 'copy_pos' and s > 5000)
    assert sum(tp_w1.values()) == 126, f"Expected W_1=124 + P=2 = 126 ones, got {sum(tp_w1.values())}"
    tp_p2 = dict(tp_t2); tp_p2[1] = 1
    s_p2, _, _, tp_p2_out = sim(tp_p2, 'next_field', h_t2, lambda s, q, h, tp: q == 'copy_pos')
    assert sum(tp_p2_out.values()) == 124
    tp_p3 = dict(tp_t2); tp_p3[1] = 1; tp_p3[2] = 1
    s_p3, _, _, _ = sim(tp_p3, 'next_field', h_t2, lambda s, q, h, tp: q == 'halt')
    tp_p5 = dict(tp_t2); tp_p5[1] = 1; tp_p5[2] = 1; tp_p5[3] = 1; tp_p5[4] = 1
    s_p5, _, _, tp_p5_out = sim(tp_p5, 'next_field', h_t2, lambda s, q, h, tp: q == 'copy_pos')
    assert sum(tp_p5_out.values()) == 128

    # Verify exact mathematical oracle on BOTH even heights H=4 (W=12) and H=6 (W=16) through H nulls + 2 positive cuts!
    for H in (4, 6):
        W = 2 * H + 4
        S = H + 6
        exp = []
        for j in range(H, 0, -1):
            exp += [3] * (2 * H - j) + [W] * j
        exp += [3] * (2 * H + 1)
        cur = list(exp)
        nf = [0]
        def check_fn(s, q, h, tp):
            if q == 'next_field':
                nf[0] += 1
                lo, hi = min(tp), max(tp)
                word = ''.join(str(tp.get(i, 0)) for i in range(lo, hi + 1))
                fields = [len(x) for x in word.split('00')[0].split('0') if x]
                if nf[0] > 1:
                    cur[:] = apply_expect(cur, S)
                assert fields == cur and h == lo, f"H={H} oracle mismatch at nf={nf[0]}"
                return nf[0] == H + 3  # H nulls + 2 positive cuts!
            return False
        sim({i: 1 for i in range(W)}, 'copy_pos', 0, check_fn)

    dead = set(t.keys()) - vis
    assert len(dead) == 0, f"Dead arms found: {dead}"

    names = ['boot'] + sorted({q for q, _ in t} - {'boot'})
    idx = {q: i for i, q in enumerate(names)}
    rows, domain = [], []
    for q in names:
        row = []
        m = 0
        for b in (0, 1):
            if (q, b) in t:
                w, d, nxt = t[q, b]
                row.append([w, d, -1 if nxt == 'halt' else idx[nxt]])
                m |= 1 << b
            else:
                row.append([0, 1, -1])
        rows.append(row)
        domain.append(m)
    payload = {
        'name': 'x5e-adaptive-1y-binary',
        'states': len(names),
        'arms': sum(m.bit_count() for m in domain),
        'start': 0,
        'names': names,
        'domain': domain,
        'rows': rows,
    }
    raw = json.dumps(payload, separators=(',', ':')).encode()
    payload['source_sha256'] = hashlib.sha256(raw).hexdigest()
    Path(out_path).write_text(json.dumps(payload, indent=1) + '\n')
    print(f"AUDIT PASS ({len(vis)}/{len(t)} live arms, 0 dead, H=4 & H=6 oracle 100% EXACT): T_2@{s_t2}, W_1=124(H_1=60)@{s_w1}, HALT(P=3)@{s_p3}, P=5->4@{s_p5}")
    print(f"Exported {out_path}: {len(names)} states, {payload['arms']} arms, sha256={payload['source_sha256']}")
    return payload


if __name__ == '__main__':
    audit_and_export(Path(__file__).resolve().parent / 'x5e_source.json')
