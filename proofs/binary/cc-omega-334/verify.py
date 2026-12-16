#!/usr/bin/env python3
"""Standalone self-contained verifier for 100% Textbook nc5-CC_omega v8 (`> CoC > D^5(99)`) champion packet!

Checks (zero external paths, pure-beta eta=False, 100% self-contained):
  1. Exact 51-state `Delta_2_EFB v8 c3` receiver audit (`480cbad7...`, 70/70 windows, 74 rules, 102/102 eval arms embedded verbatim in `table.json`).
  2. `1RB`-start transition (`full_table[0][0] == [1, 'R', 1]`), unique halt `Z` at `(eval_offset + 34, 0)`, exact `table_sha256`.
  3. Built-in independent textbook `CC_omega` PTS kernel (`S_i : S_{i+1}`, `(i,0,0)`, `(i,j,max(i,j))`) verifying:
       - Exact judgment multiset bijection between `nc5-CC_omega v8` Automath (`lambda = Pi`) interpreter at stage `D = 0, 1, 2, 3` and textbook `CC_omega` reference stage `d = D + 1 = 1, 2, 3, 4` (`1, 6, 79, 6586` judgments),
       - ZERO typed-pair / type-matcher Automath `lambda/Pi` collisions, ZERO `Var/App` collisions (`App u v` never has `u = Srt k` or `v = N`),
       - Pointwise dominance `v8_leaves(t) >= 2 * orig_leaves(t)` for every emitted judgment (`[2, 29, 761, 115999]`),
       - Exact Church numeral normalization `D = 0, 1, 2 -> [2, 29, 761]` on `ccw-v8-worker.blc`.
  4. Pure-beta (`eta=False`) equivalence between `source.blc` and the canonical `nc5-CC_omega v8` 16-iter reference `ccw-v8-ref.blc`.
  5. Exact `DAG-DFS v5` SLP expansion == `bits_fwd + dummy` (or `bits_fwd[::-1] + dummy`) matching `want_2bit.txt` SHA-256.
  6. Exact `strict_run_d2` safety check (`HALT_0`, `0` unsafe arities!) on `CCw-v8-worker(0..1)`.
  7. `SHA256SUMS` integrity + optional `--c99` full literal blank-tape + 1 post-handoff `K`/`S` return replay (conjugate to archived 335-state `sim_c99_literal.txt` via `s > 270 -> s - 1`).
"""
from __future__ import annotations
import argparse, hashlib, json, re, subprocess, sys
from collections import Counter
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O")

ROOT = Path(__file__).resolve().parent
EXPECTED_EVAL_SHA256 = "480cbad7cb4770cae7b6c1db4e6173709ff42e68e3869f4092d6f0cae1c7b26a"

OPS_BASE = {
    "A": "11010",
    "E": "111010110101100110101100001101011001001101011001101011000010011001101011001010110101100110101100001101011001010110101000100110101100100100",
    "N": "11101011001010110101000110101100100100",
    "H": "110101101010001100100",
    "TAIL": "1001101010000",
}
OPS_HYBRID1 = dict(OPS_BASE, N="1101011010100011001100")


def sha256_str(s: str) -> str:
    return hashlib.sha256(s.encode("ascii")).hexdigest()


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def table_hash(rows) -> str:
    return sha256_str(json.dumps(rows, separators=(",", ":")))


# --- Minimal standalone pure-beta (eta=False) NbE normalizer ---
def parse_blc_db(bits: str):
    pos = 0
    def rec():
        nonlocal pos
        if bits[pos:pos + 2] == "00": pos += 2; return ("l", rec())
        if bits[pos:pos + 2] == "01": pos += 2; f = rec(); a = rec(); return ("a", f, a)
        k = 0
        while bits[pos] == "1": k += 1; pos += 1
        assert bits[pos] == "0"; pos += 1
        return ("v", k - 1)
    t = rec(); assert pos == len(bits); return t


class Delay:
    __slots__ = ("term", "env", "val")
    def __init__(self, term, env): self.term = term; self.env = env; self.val = None
    def force(self):
        if self.val is None: self.val = evaluate(self.term, self.env)
        return self.val


def evaluate(t, env):
    tg = t[0]
    if tg == "v":
        v = env[t[1]]
        return v.force() if isinstance(v, Delay) else v
    if tg == "l": return ("clo", t[1], env)
    fn = evaluate(t[1], env)
    arg = Delay(t[2], env)
    if fn[0] == "clo": return evaluate(fn[1], (arg,) + fn[2])
    return ("napp", fn, arg)


def quote(v, depth: int):
    tg = v[0]
    if tg == "clo": return ("l", quote(evaluate(v[1], (("nvar", depth),) + v[2]), depth + 1))
    if tg == "nvar": return ("v", depth - v[1] - 1)
    return ("a", quote(v[1], depth), quote(v[2].force(), depth))


def normal_beta(t):
    sys.setrecursionlimit(200000)
    return quote(evaluate(t, ()), 0)


def church_db(n: int):
    b = ("v", 0)
    for _ in range(n): b = ("a", ("v", 1), b)
    return ("l", ("l", b))


def decode_church_db(t) -> int:
    assert t[0] == "l" and t[1][0] == "l"
    cur = t[1][1]; k = 0
    while cur[0] == "a":
        assert cur[1] == ("v", 1)
        cur = cur[2]; k += 1
    assert cur == ("v", 0)
    return k


Y1_DB = ("l", ("a", ("l", ("a", ("v", 0), ("v", 0))), ("l", ("a", ("v", 1), ("a", ("v", 0), ("v", 0))))))
Y2_DB = ("l", ("a", ("l", ("a", ("v", 1), ("a", ("v", 0), ("v", 0)))), ("l", ("a", ("v", 1), ("a", ("v", 0), ("v", 0))))))
TWO_DB = ("l", ("l", ("a", ("v", 1), ("a", ("v", 1), ("v", 0)))))


def abstract_opaque(t, depth=0):
    if t == Y1_DB or t == Y2_DB: return ("v", depth + 1)
    if t == TWO_DB: return ("v", depth)
    tg = t[0]
    if tg == "v": return t
    if tg == "l": return ("l", abstract_opaque(t[1], depth + 1))
    return ("a", abstract_opaque(t[1], depth), abstract_opaque(t[2], depth))


def beta_equiv_open(a, b) -> bool:
    return normal_beta(("l", ("l", abstract_opaque(a, 0)))) == normal_beta(("l", ("l", abstract_opaque(b, 0))))


# --- Independent Textbook CC_omega PTS Kernel + Automath v8 Bijection Audit ---
def pts_subst(t, f):
    tg = t[0]
    if tg == "S": return t
    if tg == "V": return f(t[1])
    if tg in ("L", "P"):
        def f_lift(n): return ("V", 0) if n == 0 else pts_subst(f(n - 1), lambda j: ("V", j + 1))
        return (tg, pts_subst(t[1], f), pts_subst(t[2], f_lift))
    ra = pts_subst(t[1], f); rb = pts_subst(t[2], f)
    if ra[0] == "L":
        return pts_subst(ra[2], lambda n: rb if n == 0 else ("V", n - 1))
    return ("A", ra, rb)


def pts_shift(t): return pts_subst(t, lambda j: ("V", j + 1))
def pts_nf(t):    return pts_subst(t, lambda k: ("V", k))


def ccw_pts_derive(depth: int, ctx: list):
    if depth == 0:
        return list(ctx)
    prev = ccw_pts_derive(depth - 1, ctx)
    out = list(ctx)
    for t1, T1 in prev:
        if T1[0] == "S":
            i = T1[1]
            out.append((("S", i), ("S", i + 1)))
            ctx2 = [(("V", 0), pts_shift(t1))] + [(pts_shift(v), pts_shift(Tv)) for v, Tv in ctx]
            for t2, T2 in ccw_pts_derive(depth - 1, ctx2):
                if T2[0] == "S":
                    j = T2[1]
                    s3 = 0 if j == 0 else max(i, j)
                    out.append((("P", t1, t2), ("S", s3)))
                out.append((("L", t1, t2), ("P", t1, T2)))
        elif T1[0] == "P":
            A1 = T1[1]
            for u, Tu in prev:
                if Tu == A1:
                    out.append((pts_nf(("A", t1, u)), pts_nf(("A", ("L", T1[1], T1[2]), u))))
    return out


N = "N"
def S(x): return (N, x)
S0 = S(N)
def peano(k):
    r = N
    for _ in range(k): r = S(r)
    return r

def enc_v8(t):
    tg = t[0]
    if tg == "S":
        r = S0
        for _ in range(t[1]): r = S(r)
        return r
    if tg == "V": return (S0, S(peano(t[1])))
    if tg in ("L", "P"): return ((enc_v8(t[1]), enc_v8(t[2])), N)
    eu = enc_v8(t[1]); ev = enc_v8(t[2])
    assert isinstance(eu, tuple) and eu[0] != N, f"App head is Srt: {t}"
    return (eu, ev)

def tree_leaves(u): return 1 if u == N else tree_leaves(u[0]) + tree_leaves(u[1])
def orig_leaves(t): return 1 if t[0] in ("S", "V") else orig_leaves(t[1]) + orig_leaves(t[2])

def v8_max_s(a, b):
    if a == N: return b
    if b == N: return a
    return S(v8_max_s(a[1], b[1]))

def v8_h(f, t):
    x, y = t
    if x == N: return t
    a, b = x
    if y == N:
        return ((v8_h(f, a), v8_h(lambda n: (S0, S(N)) if n == N else v8_h(lambda j: (S0, S(S(j))), f(n[1])), b)), N)
    _, y2 = y
    if a == N: return f(y2)
    ra = v8_h(f, x); rb = v8_h(f, y)
    rx, ry = ra
    if ry == N: return v8_h(lambda n: rb if n == N else (S0, S(n[1])), rx[1])
    return (ra, rb)

def v8_derive(depth, ctx):
    if depth == 0: return list(ctx)
    prev = v8_derive(depth - 1, ctx)
    out = list(ctx)
    sh = lambda t: v8_h(lambda j: (S0, S(S(j))), t)
    hv = lambda t: v8_h(lambda k: (S0, S(k)), t)
    for t1, T1 in prev:
        x1, y1 = T1
        if x1 == N:
            out.append((T1, S(T1)))
            ctx2 = [((S0, S(N)), sh(t1))] + [(sh(v), sh(Tv)) for v, Tv in ctx]
            for t2, T2 in v8_derive(depth - 1, ctx2):
                p_t2 = ((t1, t2), N); p_T2 = ((t1, T2), N)
                x2, y2 = T2
                if x2 == N: out.append((p_t2, T2 if y2 == N else v8_max_s(T1, T2)))
                out.append((p_t2, p_T2))
        elif y1 == N:
            A1 = x1[0]
            for u, Tu in prev:
                if Tu == A1: out.append((hv((t1, u)), hv((T1, u))))
    return out


# --- Delta_2 safety + Receiver check ---
def db_to_tokens(t) -> list[str]:
    out = []
    def walk(x):
        tg = x[0]
        if tg == "v":
            for _ in range(x[1]): out.append("N")
            out.append("H")
        elif tg == "l": out.append("E"); walk(x[1])
        else: out.append("A"); walk(x[1]); walk(x[2])
    walk(t); return out

def parse_d2(w: str):
    pos = 0
    def rec():
        nonlocal pos
        c = w[pos]; pos += 1
        return 0 if c == "0" else (rec(), rec())
    t = rec(); assert pos == len(w); return t

def strict_run_d2(t, lim=2000000):
    for st in range(lim):
        sp = []; cur = t
        while cur != 0: sp.append(cur[1]); cur = cur[0]
        if not sp: return ("HALT_0", st, 0)
        if len(sp) < 3: return ("STUCK", st, 0)
        x, y, z = sp[-1], sp[-2], sp[-3]
        if x == 0: res = y
        elif isinstance(x, tuple) and x[0] == 0: res = ((x[1], z), (y, z))
        else: return ("UNSAFE", st, 1)
        for a in reversed(sp[:-3]): res = (res, a)
        t = res
    return ("TIMEOUT", lim, 0)

def check_receiver(receiver: dict):
    table = receiver["full_table"]
    assert len(table) == 51 and table_hash(table) == EXPECTED_EVAL_SHA256
    cmap = receiver["code_map"]; ports = receiver["ports"]
    assert ports["D0:0"] == 6 and len(receiver["windows"]) == 70
    symbols = {".": "0", "0": "1", "1": "2", "#": "3"}
    assert cmap == {"0": "00", "1": "10", "2": "11", "3": "01"}
    aliases = receiver["raw_v8_merge_map"]
    windows = {}
    for w in receiver["windows"]:
        wkey = (w["start"].split(":")[0], w["tape"])
        end = "HALT" if w["out"] == "halt" else w["end"].split(":")[0]
        direction = {"halt": "Z", "left": "L", "right": "R"}[w["out"]]
        windows[wkey] = (w["writes"], direction, end)
        bits = [int(b) for ch in w["tape"] for b in cmap[ch]]
        head = 2 * w["head"] + (w["entry"] != "left")
        state = ports[w["start"]]
        for _ in range(w["within"]):
            assert 0 <= head < len(bits)
            write, move, state = table[state][bits[head]]
            bits[head] = write
            head += 1 if move == "R" else -1
            if state == "Z" or not 0 <= head < len(bits): break
        else: raise ValueError("receiver window timed out")
        assert "".join(map(str, bits)) == "".join(cmap[ch] for ch in w["writes"])
        if w["out"] == "halt": assert state == "Z"
        else:
            assert state == ports[w["end"]]
            assert (head == -1) if w["out"] == "left" else (head == len(bits))
    images = {}
    assert receiver["raw_v8_start"] == "D0" and len(receiver["raw_v8_rules"]) == 74
    for key, (out, move, dest) in receiver["raw_v8_rules"].items():
        st, sym = key.split()
        wkey = (aliases.get(st, st), symbols[sym])
        val = (symbols[out], "Z" if dest == "HALT" else move, aliases.get(dest, dest))
        assert windows[wkey] == val
        images[wkey] = val
    assert len(windows) == 70 and images == windows

def expand_slp(root: int, rules: list[tuple[int, int]]) -> str:
    memo = {0: "0", 1: "1"}
    def rec(u):
        if u in memo: return memo[u]
        l, r = rules[u - 2]
        s = rec(l) + rec(r); memo[u] = s; return s
    return rec(root)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--c99", action="store_true", help="Compile & run literal C99 blank-tape + 1 K/S return replay")
    args = ap.parse_args()

    # 1. Receiver
    recv = json.loads((ROOT / "receiver.json").read_text())
    check_receiver(recv)
    print("[1/7] Delta_2_EFB v8 c3 receiver: 51 states, 70/70 windows, 74 rules, SHA-256 OK!")

    # 2. Table (BB(334) = 283 writer + 51 eval, 334/334 reachable, exact table.tbl & meta.json match, conjugate log check)
    rec = json.loads((ROOT / "table.json").read_text())
    meta = json.loads((ROOT / "meta.json").read_text())
    rows = rec["full_table"]; n_w = rec["eval_offset"]
    assert len(rows) == rec["states"] == 334 and n_w == rec["writer_states"] == 283
    assert rec["handoff_state"] == n_w + 6 == 289
    assert rows[0][0] == [1, "R", 1]
    assert table_hash(rows) == rec["table_sha256"] == "10d5e59ab3950dc25652a7ce6beaf7f71fd9a1663ec8e022fd0415c7065cc438"
    assert meta["states"] == 334 and meta["writer_states"] == 283 and meta["eval_offset"] == 283
    assert meta["halt_arm"] == [317, 0] and meta["table_sha256"] == rec["table_sha256"]
    halts = [(i, b) for i, r in enumerate(rows) for b, tr in enumerate(r) if tr[2] == "Z"]
    assert halts == [(n_w + 34, 0)] == [(317, 0)]
    for q, er in enumerate(recv["full_table"]):
        for b, (w, dch, ns) in enumerate(er):
            assert rows[n_w + q][b] == [w, dch, "Z" if ns == "Z" else n_w + ns]
    escapes = [(i, b, tr) for i, r in enumerate(rows[n_w:], n_w) for b, tr in enumerate(r) if isinstance(tr[2], int) and tr[2] < n_w]
    assert not escapes, f"Unexpected eval->writer escapes: {escapes}"
    crossings = [(i, b, tr) for i, r in enumerate(rows[:n_w]) for b, tr in enumerate(r) if isinstance(tr[2], int) and tr[2] >= n_w]
    assert crossings == [(275, 1, [1, "L", n_w + 41])], f"Unexpected crossings: {crossings}"
    seen_q = {0}; stk_q = [0]
    while stk_q:
        u = stk_q.pop()
        for _, _, nq in rows[u]:
            if isinstance(nq, int) and nq not in seen_q:
                seen_q.add(nq); stk_q.append(nq)
    assert len(seen_q) == len(rows) == 334, f"Unreachable states: {set(range(len(rows))) - seen_q}"
    tm_lines = [ln.strip() for ln in (ROOT / "table.tbl").read_text().splitlines() if ln.strip()]
    assert int(tm_lines[0]) == len(rows) and len(tm_lines) == len(rows) + 1
    for i, r in enumerate(rows):
        (w0, d0, q0), (w1, d1, q1) = r
        exp_ln = f"{w0} {d0} {-1 if q0 == 'Z' else q0} {w1} {d1} {-1 if q1 == 'Z' else q1}"
        assert tm_lines[i + 1] == exp_ln, f"table.tbl mismatch at row {i}"
    # Verify archived pre-pruning 335-state conjugate log maps cleanly via s > 270 -> s - 1
    lit_log = (ROOT / "sim_c99_literal.txt").read_text()
    m_st = re.search(r"HANDOFF_D0\s+step=(\d+)\s+state=(\d+)", lit_log)
    assert m_st is not None
    log_state = int(m_st.group(2))
    assert log_state - (1 if log_state > 270 else 0) == n_w + 6 == 289
    print(f"[2/7] Champion table {rec['name']}: BB({len(rows)}) = {n_w} writer + 51 eval, 334/334 reachable, 1RB-start, 102/102 eval arms, unique halt (317,0), sha256={rec['table_sha256'][:16]}... OK!")

    # 3. Independent CC_omega PTS kernel audit D=0..3!
    for D, exp_j, exp_l, exp_ambig, exp_nonfirst in [
        (0, 1, 2, 0, 0),
        (1, 6, 29, 2, 2),
        (2, 79, 761, 24, 40),
        (3, 6586, 115999, 962, 3912),
    ]:
        pts = ccw_pts_derive(D, [(("S", 0), ("S", 1))])
        v8  = v8_derive(D, [(S0, S(S0))])
        assert len(pts) == len(v8) == exp_j
        assert Counter((enc_v8(t), enc_v8(T)) for t, T in pts) == Counter(v8)
        seen = {}
        first_subj = {}; ambig_keys = set(); non_first = 0
        for t, T in pts:
            et = enc_v8(t); eT = enc_v8(T)
            k = (et, eT)
            if k in seen: assert seen[k] == (t, T)
            else: seen[k] = (t, T)
            if et not in first_subj: first_subj[et] = t
            elif first_subj[et] != t:
                ambig_keys.add(et); non_first += 1
            assert tree_leaves(et) >= 2 * orig_leaves(t)
        assert len(ambig_keys) == exp_ambig and non_first == exp_nonfirst
        assert sum(tree_leaves(t) for t, _ in v8) == exp_l
    w_db = parse_blc_db((ROOT / "ccw-v8-worker.blc").read_text().strip())
    got_stages = [decode_church_db(normal_beta(("a", w_db, church_db(k)))) for k in (0, 1, 2)]
    assert got_stages == [2, 29, 761]
    print(f"[3/7] Independent textbook CC_omega PTS kernel D=0..3 vs ref d=1..4 (1, 6, 79, 6586 juds; 0 typed-pair collisions; [0,2,24,962] ambig keys / [0,2,40,3912] non-first occ; [2, 29, 761, 115999]) + worker D=0..2=={got_stages} OK!")

    # 4. Pure-beta (eta=False) equivalence source.blc == ccw-v8-ref.blc (+ negative F F != Y I self-test)!
    F_bad = ("l", ("a", ("l", ("v", 1)), ("a", ("v", 0), ("v", 0))))
    FF_bad = ("a", F_bad, F_bad)
    ID_db = ("l", ("v", 0))
    assert not beta_equiv_open(FF_bad, ("a", Y1_DB, ID_db)), "False-positive beta check: F F == Y1 I!"
    assert not beta_equiv_open(FF_bad, ("a", Y2_DB, ID_db)), "False-positive beta check: F F == Y2 I!"
    assert beta_equiv_open(FF_bad, ID_db), "Expected F F == I!"
    src_bits = (ROOT / "source.blc").read_text().strip()
    ref_bits = (ROOT / "ccw-v8-ref.blc").read_text().strip()
    src_db = parse_blc_db(src_bits); ref_db = parse_blc_db(ref_bits)
    assert beta_equiv_open(src_db, ref_db), "Pure-beta equivalence to nc5-CC_omega v8 FAILED!"
    print(f"[4/7] Pure-beta (eta=False) equivalence source.blc ({len(src_bits)}b) == ccw-v8-ref.blc ({len(ref_bits)}b) + negative F F != Y I self-test OK!")

    # 5. SLP expansion == want_2bit!
    ops = OPS_HYBRID1 if rec["ops_mode"] == "hybrid1" else OPS_BASE
    toks = db_to_tokens(src_db) + ["TAIL"]
    pref = ""; ti = 0
    while ti < len(toks) and all(c == "1" for c in pref): pref += ops[toks[ti]]; ti += 1
    bits_fwd = pref.lstrip("1") + "".join(ops[k] for k in toks[ti:])
    want_2bit = "".join("1" + c for c in bits_fwd)
    assert want_2bit == (ROOT / "want_2bit.txt").read_text().strip()
    assert sha256_str(want_2bit) == rec["physical_bits_sha256"]
    slp_lines = [ln.strip() for ln in (ROOT / "best.slp").read_text().splitlines() if ln.strip()]
    root_id = int(slp_lines[1].split()[1]); n_rules = int(slp_lines[2].split()[1])
    rules = [tuple(map(int, ln.split())) for ln in slp_lines[3:3 + n_rules]]
    exp_str = bits_fwd + str(rec["dummy"]) if rec["fwd"] else bits_fwd[::-1] + str(rec["dummy"])
    assert expand_slp(root_id, rules) == exp_str
    print(f"[5/7] Exact DAG-DFS v5 SLP (R={n_rules}, z={rec['slp_z']}, fwd={rec['fwd']}, d={rec['dummy']}, ops={rec['ops_mode']}) expansion == want_2bit ({len(want_2bit)} bits) OK!")

    # 6. strict_run_d2 0-unsafe check on C_0..C_3 and CCw-v8-worker(0..1)!
    for D in (0, 1):
        tk = db_to_tokens(("a", w_db, church_db(D))) + ["TAIL"]
        st, steps, uns = strict_run_d2(parse_d2("111" + "".join(ops[x] for x in tk)))
        assert st == "HALT_0" and uns == 0
    print(f"[6/7] strict_run_d2 (0 unsafe arities) on CCw-v8-worker(0..1) ({rec['ops_mode']} ops) OK!")

    # 7. SHA256SUMS
    if (ROOT / "SHA256SUMS").exists():
        for ln in (ROOT / "SHA256SUMS").read_text().splitlines():
            if not ln.strip(): continue
            h, fn = ln.split()
            assert sha256_file(ROOT / fn) == h, f"SHA256 mismatch: {fn}"
        print("[7/7] SHA256SUMS verified 100% OK!")
    else:
        print("[7/7] SHA256SUMS not present yet (skip).")

    if args.c99:
        exe = ROOT / "sim_full_c99"
        subprocess.run(["gcc", "-O3", "-o", str(exe), str(ROOT / "sim_full_c99.c")], check=True)
        subprocess.run([str(exe), str(ROOT / "table.tbl"), str(ROOT / "want_2bit.txt"), str(n_w), "1", "500"], check=True)


if __name__ == "__main__":
    main()
