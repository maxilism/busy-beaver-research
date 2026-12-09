#!/usr/bin/env python3
# maxilism | CC BY 4.0
"""Standalone self-contained verifier for SRPD-228 (> lim(TBMS)):
  - Compact pure-beta BLC (`srpd.blc`, 653b) + 0-beta compile (`srpd.lam`)
  - 228-state binary TM (`table.tm` / `table.tbl` / `table.json`: 177 writer + 51 Delta_2_EFB v8 c3 eval)
  - 100% static reachability (228/228), 0 static eval escapes, unique halt (211, 0) = 0LZ
  - Pure-beta (eta=False, U opaque) equivalence: srpd.textbook.lam == srpd.blc == tm_source.blc
  - Exact DAG-DFS v5 SLP expansion == want_2bit.txt
  - strict_run_d2 (0 unsafe arities) on C_0..C_3 + live SRPD engine inputs
  - Bit-for-bit agreement against hzyhhzy's reference ref/srpd.py across 29 distinct graphs (97 expand tests) + live H''_S(0,1,2)
  - Package SHA256SUMS verification (refuses execution under python3 -O)
"""
from __future__ import annotations
import sys
sys.dont_write_bytecode = True

if not __debug__:
    raise RuntimeError("Run without -O")

import hashlib
import json
import re
from collections import deque
from pathlib import Path

sys.setrecursionlimit(200000)

ROOT = Path(__file__).resolve().parent
PKG_ROOT = ROOT.parent
REF_DIR = PKG_ROOT / "ref"
EXPECTED_EVAL_SHA256 = "480cbad7cb4770cae7b6c1db4e6173709ff42e68e3869f4092d6f0cae1c7b26a"
OPS_HYBRID1 = {
    "A": "11010",
    "E": "111010110101100110101100001101011001001101011001101011000010011001101011001010110101100110101100001101011001010110101000100110101100100100",
    "N": "1101011010100011001100",
    "H": "110101101010001100100",
    "TAIL": "1001101010000",
}

TNF_ROW_RE = re.compile(r"[0-9][LR](?:[A-Za-z]|\[[0-9]+\])")


def sha256_str(s: str) -> str:
    return hashlib.sha256(s.encode("ascii")).hexdigest()


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def table_hash(rows) -> str:
    return sha256_str(json.dumps(rows, separators=(",", ":")))


def decode_tnf_state(tok: str):
    if tok == "Z":
        return "Z"
    if len(tok) == 1:
        if "A" <= tok <= "Y":
            return ord(tok) - ord("A")
        if "a" <= tok <= "z":
            return 25 + (ord(tok) - ord("a"))
    if tok.startswith("[") and tok.endswith("]"):
        return int(tok[1:-1])
    raise ValueError(f"Invalid TNF state token: {tok!r}")


def parse_tnf_table(tnf: str):
    rows = []
    for row_str in tnf.split("_"):
        toks = TNF_ROW_RE.findall(row_str)
        assert "".join(toks) == row_str and len(toks) == 2
        rows.append([[int(t[0]), t[1], decode_tnf_state(t[2:])] for t in toks])
    return rows


def check_static_reachability(rows) -> int:
    vis = {0}
    q = deque([0])
    while q:
        u = q.popleft()
        for b in (0, 1):
            ns = rows[u][b][2]
            if ns != "Z" and ns not in vis:
                vis.add(ns)
                q.append(ns)
    return len(vis)


def parse_blc_db(bits: str):
    pos = 0
    def rec():
        nonlocal pos
        if bits[pos:pos + 2] == "00":
            pos += 2
            return ("l", rec())
        if bits[pos:pos + 2] == "01":
            pos += 2
            f = rec()
            a = rec()
            return ("a", f, a)
        k = 0
        while bits[pos] == "1":
            k += 1
            pos += 1
        assert bits[pos] == "0"
        pos += 1
        return ("v", k - 1)
    t = rec()
    assert pos == len(bits)
    return t


def encode_blc(t) -> str:
    out = []
    def walk(x):
        if x[0] == "l":
            out.append("00")
            walk(x[1])
        elif x[0] == "a":
            out.append("01")
            walk(x[1])
            walk(x[2])
        else:
            out.append("1" * (x[1] + 1) + "0")
    walk(t)
    return "".join(out)


TOKEN_RE = re.compile(r"(?:\s+|--[^\n]*)|([\\().=])|([A-Za-z_][A-Za-z0-9_']*)")


def compile_ait(src: str):
    toks = []
    pos = 0
    while pos < len(src):
        m = TOKEN_RE.match(src, pos)
        assert m and m.end() > pos, f"Lex error at {pos}: {src[pos:pos+20]!r}"
        pos = m.end()
        if m.group(1):
            toks.append(m.group(1))
        elif m.group(2):
            toks.append(m.group(2))
    idx = 0
    def peek():
        return toks[idx] if idx < len(toks) else None
    def eat(x=None):
        nonlocal idx
        t = toks[idx]
        idx += 1
        if x is not None:
            assert t == x, f"Expected {x}, got {t}"
        return t
    def parse_expr(env):
        if peek() == "let":
            eat("let")
            nm = eat()
            eat("=")
            val = parse_expr(env)
            eat("in")
            body = parse_expr((nm,) + env)
            return ("a", ("l", body), val)
        if peek() == "\\":
            eat("\\")
            nm = eat()
            eat(".")
            return ("l", parse_expr((nm,) + env))
        atoms = []
        while peek() not in (None, ")", "in"):
            t = peek()
            if t in ("\\", "let"):
                atoms.append(parse_expr(env))
                break
            if t == "(":
                eat("(")
                atoms.append(parse_expr(env))
                eat(")")
            else:
                nm = eat()
                assert nm in env, f"Unbound variable {nm}"
                atoms.append(("v", env.index(nm)))
        assert atoms
        res = atoms[0]
        for a in atoms[1:]:
            res = ("a", res, a)
        return res
    db = parse_expr(())
    assert idx == len(toks), f"Trailing tokens: {toks[idx:]}"
    return db


class Delay:
    __slots__ = ("term", "env", "val")
    def __init__(self, term, env):
        self.term = term
        self.env = env
        self.val = None
    def force(self):
        if self.val is None:
            self.val = evaluate(self.term, self.env)
        return self.val


def evaluate(t, env):
    tg = t[0]
    if tg == "v":
        v = env[t[1]]
        return v.force() if isinstance(v, Delay) else v
    if tg == "l":
        return ("clo", t[1], env)
    fn = evaluate(t[1], env)
    arg = Delay(t[2], env)
    return evaluate(fn[1], (arg,) + fn[2]) if fn[0] == "clo" else ("napp", fn, arg)


def quote(v, d: int):
    tg = v[0]
    if tg == "clo":
        return ("l", quote(evaluate(v[1], (("nvar", d),) + v[2]), d + 1))
    if tg == "nvar":
        return ("v", d - v[1] - 1)
    return ("a", quote(v[1], d), quote(v[2].force(), d))


def nf(t):
    return quote(evaluate(t, ()), 0)


U_DB = ("l", ("a", ("v", 0), ("v", 0)))


def abstract_U(t, d=0):
    if t == U_DB:
        return ("v", d)
    if t[0] == "v":
        return t
    if t[0] == "l":
        return ("l", abstract_U(t[1], d + 1))
    return ("a", abstract_U(t[1], d), abstract_U(t[2], d))


def beta_equiv_U(a, b) -> bool:
    return nf(("l", abstract_U(a, 0))) == nf(("l", abstract_U(b, 0)))


def enc_nat(n: int):
    body = ("v", 0)
    for _ in range(n):
        body = ("a", ("v", 1), body)
    return ("l", ("l", body))


def dec_nat(t) -> int:
    t = nf(t)
    assert t[0] == "l" and t[1][0] == "l"
    cur = t[1][1]
    k = 0
    while cur[0] == "a":
        assert cur[1] == ("v", 1)
        k += 1
        cur = cur[2]
    assert cur == ("v", 0)
    return k


def db_to_tokens(t) -> list[str]:
    out = []
    def walk(x):
        if x[0] == "v":
            for _ in range(x[1]):
                out.append("N")
            out.append("H")
        elif x[0] == "l":
            out.append("E")
            walk(x[1])
        else:
            out.append("A")
            walk(x[1])
            walk(x[2])
    walk(t)
    return out


def parse_d2(w: str):
    pos = 0
    def rec():
        nonlocal pos
        c = w[pos]
        pos += 1
        return 0 if c == "0" else (rec(), rec())
    t = rec()
    assert pos == len(w)
    return t


def strict_run_d2(t, lim=2000000):
    for st in range(lim):
        sp = []
        cur = t
        while cur != 0:
            sp.append(cur[1])
            cur = cur[0]
        if not sp:
            return ("HALT_0", st, 0)
        if len(sp) < 3:
            return ("STUCK", st, 0)
        x, y, z = sp[-1], sp[-2], sp[-3]
        if x == 0:
            res = y
        elif isinstance(x, tuple) and x[0] == 0:
            res = ((x[1], z), (y, z))
        else:
            return ("UNSAFE", st, 1)
        for a in reversed(sp[:-3]):
            res = (res, a)
        t = res
    return ("TIMEOUT", lim, 0)


def check_receiver(receiver: dict):
    table = receiver["full_table"]
    assert len(table) == 51 and table_hash(table) == EXPECTED_EVAL_SHA256
    cmap, ports, aliases = receiver["code_map"], receiver["ports"], receiver["raw_v8_merge_map"]
    assert ports["D0:0"] == 6 and len(receiver["windows"]) == 70
    assert cmap == {"0": "00", "1": "10", "2": "11", "3": "01"}
    symbols = {".": "0", "0": "1", "1": "2", "#": "3"}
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
            if state == "Z" or not 0 <= head < len(bits):
                break
        else:
            raise ValueError("window timeout")
        assert "".join(map(str, bits)) == "".join(cmap[ch] for ch in w["writes"])
        if w["out"] == "halt":
            assert state == "Z"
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
        if u in memo:
            return memo[u]
        l, r = rules[u - 2]
        s = rec(l) + rec(r)
        memo[u] = s
        return s
    return rec(root)


def main():
    # 1. Receiver 70/70 windows + SHA-256
    recv = json.loads((ROOT / "receiver.json").read_text(encoding="utf-8"))
    check_receiver(recv)
    print("[1/7] Delta_2_EFB v8 c3 receiver: 51 states, 70/70 windows, 74 rules, SHA-256 OK")

    # 2. Table structural audit (.tm extended TNF == .tbl flat == .json, 100% reachability)
    rec = json.loads((ROOT / "table.json").read_text(encoding="utf-8"))
    rows = rec["full_table"]
    n_w = rec["eval_offset"]
    tnf_str = (ROOT / "table.tm").read_text(encoding="ascii").strip()
    assert tnf_str == rec["tnf_bracketed"]
    assert parse_tnf_table(tnf_str) == rows
    tbl_lines = [ln.strip() for ln in (ROOT / "table.tbl").read_text(encoding="ascii").splitlines() if ln.strip()]
    assert int(tbl_lines[0]) == len(rows) == rec["states"] == n_w + 51 == 228
    assert len(tbl_lines) == 1 + len(rows)
    for i, ln in enumerate(tbl_lines[1:]):
        w0, d0, s0, w1, d1, s1 = ln.split()
        p0 = [int(w0), d0, "Z" if s0 == "-1" else int(s0)]
        p1 = [int(w1), d1, "Z" if s1 == "-1" else int(s1)]
        assert rows[i] == [p0, p1], f"table.tbl mismatch at state {i}"
    assert rows[0][0] == [1, "R", 1]
    assert table_hash(rows) == rec["table_sha256"]
    halts = [(i, b) for i, r in enumerate(rows) for b, tr in enumerate(r) if tr[2] == "Z"]
    assert halts == [(n_w + 34, 0)] and rows[n_w + 34][0] == [0, "L", "Z"]
    for q, er in enumerate(recv["full_table"]):
        for b, (w, dch, ns) in enumerate(er):
            assert rows[n_w + q][b] == [w, dch, "Z" if ns == "Z" else n_w + ns]
    for q in range(n_w, len(rows)):
        for b in (0, 1):
            ns = rows[q][b][2]
            assert ns == "Z" or ns >= n_w, f"Static eval escape at ({q},{b}) -> {ns}"
    n_reach = check_static_reachability(rows)
    assert n_reach == len(rows) == 228, f"Unreachable states: {n_reach}/{len(rows)}"
    print(f"[2/7] SRPD-228 table: BB(228) = {n_w} writer + 51 eval, {n_reach}/228 reachable, .tm==.tbl==.json, 1RB-start, unique halt (211,0)=0LZ, sha256={rec['table_sha256'][:16]}... OK")

    # 3. Hygiene (zero trailing newline on .blc) + 0-beta compile + pure-beta equivalence (+ negative controls)
    F_bad = ("l", ("a", ("l", ("v", 1)), ("a", ("v", 0), ("v", 0))))
    assert not beta_equiv_U(("a", F_bad, F_bad), ("a", U_DB, ("l", ("v", 0))))
    assert beta_equiv_U(("a", F_bad, F_bad), ("l", ("v", 0)))
    assert not beta_equiv_U(("l", ("l", ("a", ("v", 1), ("v", 0)))), ("l", ("v", 0)))
    raw_blc = (ROOT / "srpd.blc").read_bytes()
    raw_tm_blc = (ROOT / "tm_source.blc").read_bytes()
    assert not raw_blc.endswith(b"\n") and not raw_tm_blc.endswith(b"\n"), "Trailing newline in .blc"
    blc_str = raw_blc.decode("ascii")
    tm_str = raw_tm_blc.decode("ascii")
    tb_db = compile_ait((ROOT / "srpd.textbook.lam").read_text(encoding="utf-8"))
    lam_db = compile_ait((ROOT / "srpd.lam").read_text(encoding="utf-8"))
    blc_db = parse_blc_db(blc_str)
    tm_db = parse_blc_db(tm_str)
    assert encode_blc(lam_db) == blc_str, "srpd.lam did not 0-beta compile bit-for-bit to srpd.blc"
    assert beta_equiv_U(tb_db, blc_db) and beta_equiv_U(tb_db, tm_db), "Pure-beta equivalence failed"
    print(f"[3/7] Pure-beta (eta=False, U opaque): textbook == srpd.blc ({len(blc_str)}b, 0-beta srpd.lam) == tm_source.blc ({len(tm_str)}b) OK")

    # 4. Exact balanced Delta_2 tree + SLP expansion == want_2bit.txt
    toks = db_to_tokens(tm_db) + ["TAIL"]
    full_d2 = "111" + "".join(OPS_HYBRID1[k] for k in toks)
    need = 1
    for idx_b, ch in enumerate(full_d2):
        need += 1 if ch == "1" else -1
        assert need > 0 or idx_b == len(full_d2) - 1
    assert need == 0
    pref = ""
    ti = 0
    while ti < len(toks) and all(c == "1" for c in pref):
        pref += OPS_HYBRID1[toks[ti]]
        ti += 1
    bits_fwd = pref.lstrip("1") + "".join(OPS_HYBRID1[k] for k in toks[ti:])
    want_2bit = "".join("1" + c for c in bits_fwd)
    assert want_2bit == (ROOT / "want_2bit.txt").read_text(encoding="ascii").strip()
    assert sha256_str(want_2bit) == rec["physical_bits_sha256"]
    slp_lines = [ln.strip() for ln in (ROOT / "best.slp").read_text(encoding="ascii").splitlines() if ln.strip()]
    root_id = int(slp_lines[1].split()[1])
    n_rules = int(slp_lines[2].split()[1])
    rules = [tuple(map(int, ln.split())) for ln in slp_lines[3:3 + n_rules]]
    exp_str = bits_fwd + str(rec["dummy"]) if rec["fwd"] else bits_fwd[::-1] + str(rec["dummy"])
    assert expand_slp(root_id, rules) == exp_str
    print(f"[4/7] Exact DAG-DFS v5 SLP (R={n_rules}, z={rec['slp_z']}, fwd={rec['fwd']}, d={rec['dummy']}) == want_2bit ({len(want_2bit)}b) OK")

    # 5. strict_run_d2 (0 unsafe arities) on C_0..C_3 + live SRPD H''_S(0) = C_2
    for k in (0, 1, 2, 3):
        tk = db_to_tokens(enc_nat(k)) + ["TAIL"]
        st, _, uns = strict_run_d2(parse_d2("111" + "".join(OPS_HYBRID1[x] for x in tk)))
        assert st == "HALT_0" and uns == 0
    tb_txt = (ROOT / "srpd.textbook.lam").read_text(encoding="utf-8")
    s0_db = compile_ait(tb_txt.replace("h (h (h (\\x. x)))", "h (\\a.\\b. b)"))
    tk0 = db_to_tokens(s0_db) + ["TAIL"]
    st, d2_st, uns = strict_run_d2(parse_d2("111" + "".join(OPS_HYBRID1[x] for x in tk0)))
    assert st == "HALT_0" and uns == 0
    print(f"[5/7] strict_run_d2 (0 unsafe arities): C_0..C_3 + live SRPD H''_S(0)=C_2 ({d2_st} Delta_2 steps) OK")

    # 6. Bit-for-bit test vs bundled verbatim ref/srpd.py
    sys.path.insert(0, str(REF_DIR))
    import srpd
    exp_src = tb_txt.split("\nlet h =")[0] + "\n" + r"\p.\n. p (\m.\g. pred m (\u. n step (\a.\b.\k. k (pred a) b) m g) p)"
    exp_db = compile_ait(exp_src)
    def enc_g(g):
        M = len(g) + 1
        ns = lambda k: "(\\f.\\x. x)" if k == 0 else "(\\f.\\x. " + " ".join(["(f"] * k) + " x" + ")" * k + ")"
        def col_e(col):
            def r(i, rv):
                return ns(0) if i >= len(col) else f"((pred {rv}) (\\u. {r(i + 1, f'(pred {rv})')}) {ns(col[i] + 1)})"
            return r(0, "r")
        def g_e(ci, jv):
            if ci > M:
                return ns(0)
            b = ns(0) if ci == 1 else col_e(g[ci - 2])
            return f"((pred {jv}) (\\u. {g_e(ci + 1, f'(pred {jv})')}) {b})"
        return compile_ait(f"let pred = \\n.\\f.\\x. n (\\g.\\h. h (g f)) (\\u. x) (\\u. u) in \\k. k {ns(M)} (\\j.\\r. r (\\u. {g_e(1, 'j')}) j)")
    def dec_g(p):
        M = dec_nat(("a", p, ("l", ("l", ("v", 1)))))
        G = ("a", p, ("l", ("l", ("v", 0))))
        cols = []
        for j in range(2, M + 1):
            col = []
            r = 1
            while True:
                v = dec_nat(("a", ("a", G, enc_nat(j)), enc_nat(r)))
                if v == 0:
                    break
                col.append(v - 1)
                r += 1
            cols.append(col)
        return cols
    test_graphs = [
        [], [[]], [[], []], [[0]], [[], [1]], [[], [1], [1]], [[], [1], [2]],
        [[], [1], [2, 2]], [[], [1], [2, 2], [3, 3, 3]], [[], [1], [2, 2], [3, 3, 3], [2]],
        [[], [1], [2, 2], [3, 3, 3], [3]], [[], [1], [2, 2], [3, 3, 3], [3, 1]],
        [[], [1], [2, 2], [3, 3, 3], [4, 2]], [[], [1], [2, 2], [3, 3, 3], [4, 3, 2]],
        [[], [1], [2, 2], [3, 3, 3], []], [[], [1], [1], [2]], [[], [1], [1], [3]],
        [[], [1], [2], [3]], [[], [1], [2, 1]], [[], [1], [2, 2], [2]], [[], [1], [2, 2], [1]],
        [[], [1], [2, 2], [3, 1]], [[], [1], [2, 2], [3, 2]], [[], [1], [2, 2], [3, 3]],
        [[], [1], [2, 2], [3, 3], [4, 4]], [[], [1], [2, 2], [3, 3, 2]],
    ]
    for path in [[1], [2], [3], [4], [2, 0], [2, 1], [2, 2], [3, 1], [3, 2], [3, 1, 1], [3, 2, 1], [4, 1], [4, 2], [4, 1, 1], [5, 1]]:
        g = srpd.INITIAL
        for ix in path:
            g = srpd.expand(g, ix)
        if g not in test_graphs:
            test_graphs.append(g)
    tot = 0
    for g in test_graphs:
        eg = enc_g(g)
        for n in ([0, 1, 2, 3] if len(g) <= 3 else [0, 1, 2]):
            ref = srpd.expand(g, n)
            if len(ref) > 12:
                continue
            assert dec_g(("a", ("a", exp_db, eg), enc_nat(n))) == ref
            tot += 1
    for expr, want in [("h (\\a.\\b. b)", 2), ("h (\\x. x)", 4), ("h (succ (\\x. x))", 9)]:
        assert dec_nat(compile_ait(tb_txt.replace("h (h (h (\\x. x)))", expr))) == want
    print(f"[6/7] Reference ref/srpd.py agreement: {tot}/{tot} expand cases across {len(test_graphs)} graphs + live H''_S(0,1,2)=[2,4,9] OK")

    # 7. Package SHA256SUMS
    sums_path = PKG_ROOT / "SHA256SUMS"
    assert sums_path.is_file(), "Missing package SHA256SUMS"
    checked = 0
    for ln in sums_path.read_text(encoding="ascii").splitlines():
        if not ln.strip():
            continue
        h, fn = ln.split(None, 1)
        assert sha256_file(PKG_ROOT / fn) == h, f"SHA256 mismatch: {fn}"
        checked += 1
    assert checked > 0
    print(f"[7/7] Package SHA256SUMS verified ({checked}/{checked} files OK)")


if __name__ == "__main__":
    main()
