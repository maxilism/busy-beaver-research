"""A second CCω recurrence using ordinary substitution, followed by normalization."""
def ccw_shift(t, c=0):
    tag = t[0]
    if tag == "S": return t
    if tag == "V": return ("V", t[1] + 1) if t[1] >= c else t
    if tag == "A": return ("A", ccw_shift(t[1], c), ccw_shift(t[2], c))
    return (tag, ccw_shift(t[1], c), ccw_shift(t[2], c + 1))


def ccw_subst(t, k, u):
    tag = t[0]
    if tag == "S": return t
    if tag == "V":
        if t[1] == k: return u
        return ("V", t[1] - 1) if t[1] > k else t
    if tag == "A": return ("A", ccw_subst(t[1], k, u), ccw_subst(t[2], k, u))
    return (tag, ccw_subst(t[1], k, u), ccw_subst(t[2], k + 1, ccw_shift(u, 0)))


def ccw_nf(t, fuel=100000):
    if fuel <= 0: raise RuntimeError("nf fuel exhausted")
    tag = t[0]
    if tag in ("S", "V"): return t
    if tag == "A":
        f = ccw_nf(t[1], fuel - 1)
        a = ccw_nf(t[2], fuel - 1)
        if f[0] == "L":
            return ccw_nf(ccw_subst(f[2], 0, a), fuel - 1)
        return ("A", f, a)
    return (tag, ccw_nf(t[1], fuel - 1), ccw_nf(t[2], fuel - 1))


def ccw_rule(i: int, j: int) -> int:
    """PTS rule for CC_omega: impredicative Prop (0), predicative Type_k (k >= 1)."""
    return 0 if j == 0 else max(i, j)


def ccw_mkApp(a, b):
    if a[0] == "L":
        return ccw_nf(ccw_subst(a[2], 0, b))
    return ("A", a, b)


def ccw_ext(A0, G_list):
    return [(("V", 0), ccw_shift(A0, 0))] + [(ccw_shift(v, 0), ccw_shift(Ty, 0)) for (v, Ty) in G_list]


def ccw_derive(D: int, G_list: list[tuple], dedup: bool = False) -> list[tuple]:
    if D == 0:
        return []
    prev = ccw_derive(D - 1, G_list, dedup=dedup)
    out = [(("S", 0), ("S", 1))] + list(G_list)
    seen = set(out) if dedup else None
    def emit(p):
        if dedup:
            if p not in seen:
                seen.add(p); out.append(p)
        else:
            out.append(p)
    for (t1, T1) in prev:
        if T1[0] == "S":
            i = T1[1]
            # Universe tower axiom: G |- Sort(i) : Sort(i+1)!!
            emit((("S", i), ("S", i + 1)))
            sub_prev = ccw_derive(D - 1, ccw_ext(t1, G_list), dedup=dedup)
            for (t2, T2) in sub_prev:
                # Lam ALWAYS valid in CC_omega!
                emit((("L", t1, t2), ("P", t1, T2)))
                if T2[0] == "S":
                    j = T2[1]
                    emit((("P", t1, t2), ("S", ccw_rule(i, j))))
        elif T1[0] == "P":
            A0, B0 = T1[1], T1[2]
            for (u, Tu) in prev:
                if A0 == Tu:
                    emit((ccw_mkApp(t1, u), ccw_nf(ccw_subst(B0, 0, u))))
    return out
