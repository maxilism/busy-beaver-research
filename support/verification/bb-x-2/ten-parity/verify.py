"""Finite tape checks for the ten-state machine. Run with Python 3."""

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

TEN_ORIG  = "0LB0LC_0LB1LA_1LH1LD_1RE1LG_1RA1RF_0RE1RG_0RF1RE_1RG1LI_0LJ0LH_1RZ1LB"
TEN_CANON = "1RE1LG_0LB1LD_1LH1LA_0LB0LC_1RD1RF_0RE1RG_0RF1RE_1RG1LI_0LJ0LH_1RZ1LB"

D, T, W = "01", "11", "1110"
P = "01101011"
U = D + T + D + D  # "01110101"

def parse_tm(s):
    parts = s.split("_")
    assert len(parts) == 10
    table = {}
    for i, p in enumerate(parts):
        st = chr(ord("A") + i)
        for bit in (0, 1):
            t = p[bit*3:(bit+1)*3]
            table[(st, bit)] = (int(t[0]), -1 if t[1] == "L" else 1, t[2])
    return table

def word_marks(w, origin=0):
    return {origin + i for i, c in enumerate(w) if c == "1"}

def step_tm(R, st, h, m):
    b = 1 if h in m else 0
    w, d, ns = R[(st, b)]
    if w: m.add(h)
    else: m.discard(h)
    return ns, h + d

def run_steps(R, st, h, m, steps):
    m = set(m)
    min_h = h
    for t in range(steps):
        if st == "Z":
            return st, h, m, t, min_h
        st, h = step_tm(R, st, h, m)
        if h < min_h: min_h = h
    return st, h, m, steps, min_h

def trace_slots(R, st, h, m, slots):
    m = set(m)
    assert len(slots) % 2 == 0
    min_h = h
    for i in range(0, len(slots), 2):
        exp_st, exp_b = slots[i], int(slots[i+1])
        cur_b = 1 if h in m else 0
        assert st == exp_st and cur_b == exp_b, f"Slot mismatch @{i//2}: {st}{cur_b} vs {exp_st}{exp_b}"
        st, h = step_tm(R, st, h, m)
        if h < min_h: min_h = h
    return st, h, m, min_h

def check_relabel_iso(orig_s, canon_s):
    R1, R2 = parse_tm(orig_s), parse_tm(canon_s)
    sw = {"A": "D", "D": "A"}
    for st in "ABCDEFGHIJ":
        for b in (0, 1):
            w1, d1, ns1 = R1[(st, b)]
            w2, d2, ns2 = R2[(sw.get(st, st), b)]
            assert (w1, d1, sw.get(ns1, ns1)) == (w2, d2, ns2)

def check_tape_rules():
    check_relabel_iso(TEN_ORIG, TEN_CANON)
    R = parse_tm(TEN_ORIG)
    Rc = parse_tm(TEN_CANON)

    # 1a. Blank boot checkpoints
    st, h, m, _, _ = run_steps(R, "D", 0, set(), 37)
    assert (st, h, m) == ("A", 5, word_marks(T+D+T+D, -3))
    st, h, m, _, _ = run_steps(R, "D", 0, set(), 51)
    assert (st, h, m) == ("A", 7, word_marks(T*2+D*3, -3))
    v = T + D + T*4 + D
    st, h, m, _, _ = run_steps(R, "D", 0, set(), 124)
    assert (st, h, m) == ("A", 10, word_marks(v, -4))
    assert min(m) == -4 and max(m) == 9
    stc, hc, mc, _, _ = run_steps(Rc, "A", 0, set(), 124)
    assert (stc, hc, mc) == ("D", 10, word_marks(v, -4))

    # 1b. Native PARITY rules (interior + dirt, wall descent + min_h, rank-2 turnaround, cleanup, rank-3 odd descent)
    for r in range(1, 9):
        for n in range(0, 7):
            for dirt in ("0", "1"):
                w = dirt + D + T*r + D*n
                exp_w = dirt + T + (D*(n+2) if r == 1 else D*(n+r) + T*(r-1) + D)
                steps = 4*n + 10 if r == 1 else 4*r*n + 4*r*r + 14*r - 8
                st, h, m, _, min_h = run_steps(R, "A", len(w)-1, word_marks(w, -1), steps)
                assert (st, h, m) == ("A", len(exp_w)-1, word_marks(exp_w, -1))
                assert min_h >= 0

    for r in range(3, 9):
        for n in range(0, 6):
            for pref, orig in (("", 0), (W, -4)):
                w = pref + T*r + D*n
                exp_w = pref + W + D*(n+r-2) + T*(r-2) + D
                exp_m = word_marks(exp_w, orig)
                target_h = orig + len(exp_w)
                st, h, m = "A", orig + len(w), word_marks(w, orig)
                min_h = h
                for _ in range(50000):
                    st, h = step_tm(R, st, h, m)
                    if h < min_h: min_h = h
                    if st == "A" and h == target_h and m == exp_m:
                        break
                else:
                    raise AssertionError(f"Wall descent fail r={r} n={n}")
                assert min_h == -1

    # Rank-3 odd descent T^3 D^p -> W T D^(2p+3)
    for p in range(0, 12):
        w = T*3 + D*p
        exp_w = W + T + D*(2*p + 3)
        exp_m = word_marks(exp_w, 0)
        st, h, m = "A", len(w), word_marks(w, 0)
        for _ in range(50000):
            st, h = step_tm(R, st, h, m)
            if st == "A" and h == len(exp_w) and m == exp_m:
                break
        else:
            raise AssertionError(f"Rank-3 descent fail p={p}")

    # Rank-2 turnaround & multi-wall cleanup
    for n in range(0, 12):
        w = T*2 + D*n
        st, h, m, _, _ = run_steps(R, "A", len(w), word_marks(w, 0), 12*n + 37)
        assert (st, h, m) == ("A", -1 + len(T+D+T*(n+1)+D), word_marks(T+D+T*(n+1)+D, -1))

    for k in range(2, 10):
        for mc in range(0, 12):
            w = W*k + D*mc
            st, h, m, _, _ = run_steps(R, "A", len(w), word_marks(w, 0), 8*mc + 11)
            exp_w = (D+T)*(k-2) + D + T*2 + D + T*mc + D
            assert (st, h, m) == ("A", -1 + len(exp_w), word_marks(exp_w, -1))

    # 1c. 384 odd/even-k selector films slot-by-slot
    for k in range(1, 25):
        for mu in range(0, 16):
            M = mu + 1
            w0 = W*k + T + D*mu
            st, h, m, _ = trace_slots(R, "A", len(w0), word_marks(w0, 0), "A0B1"*(mu+1) + "A1")
            assert (st, h, m) == ("C", 4*k - 1, word_marks(W*k + D*M, 0))
            l = k // 2
            st, h, m, _ = trace_slots(R, st, h, m, "C0H1I1H1I0J1B1A1"*l)
            if k % 2 == 1:
                st, h, m, min_h = trace_slots(R, st, h, m, "C0H1I1H1I0J0")
                assert (st, h, m) == ("Z", -1, word_marks("101011" + P*l + D*M, -2))
                assert min_h == -2
            else:
                assert (st, h, m) == ("C", -1, word_marks(P*l + D*M, 0))
                st, h, m, min_h0 = trace_slots(R, st, h, m, "C0H0G1")
                assert min_h0 == -2 and (st, h, m) == ("E", 0, word_marks("011" + P*l + D*M, -3))
                for j in range(l):
                    st, h, m, mh_t = trace_slots(R, st, h, m, "E0A1C1D1G1E1" + "F1G0"*3 + "F1G1")
                    assert mh_t >= 8*j - 2
                    assert (st, h, m) == ("E", 8*(j+1), word_marks(U*(j+1) + "011" + P*(l-j-1) + D*M, -3))
                st, h, m, _ = trace_slots(
                    R, st, h, m,
                    "E0A1C1D1G1E1F1G0F0" + "E1F0"*(M-1) + "E0"
                    + "A0B1"*M + "A0B0B1A1C1D0" + "E1F0"*2 + "E0"
                    + "A1C1D0E1F0E0"*M
                )
                out_w = U*l + T + D + T*M + D
                assert (st, h, m) == ("A", -3 + len(out_w), word_marks(out_w, -3))

if __name__ == "__main__":
    check_tape_rules()
    print("Passed blank entry, native tape examples, and 384 selector cases.")
