"""Reference occurrence recurrences for strict CoC and CCω."""
C_BOX = ("S", 0)
C_STAR = ("S", 1)


def c_shift(t, d: int, c: int = 0):
    k = t[0]
    if k == "S": return t
    if k == "V": return ("V", t[1] + d) if t[1] >= c else t
    if k == "A": return ("A", c_shift(t[1], d, c), c_shift(t[2], d, c))
    return (k, c_shift(t[1], d, c), c_shift(t[2], d, c + 1))


def c_hsub(f, t):
    """Hereditary normalizing substitution matching our BLC `hsub` identically."""
    k = t[0]
    if k == "S": return t
    if k == "V": return f(t[1])
    ra = c_hsub(f, t[1])
    if k == "A":
        rb = c_hsub(f, t[2])
        if ra[0] == "L":
            return c_hsub(lambda n: rb if n == 0 else ("V", n - 1), ra[2])
        return ("A", ra, rb)
    lift = lambda n: ("V", 0) if n == 0 else c_hsub(lambda j: ("V", j + 1), f(n - 1))
    return (k, ra, c_hsub(lift, t[2]))


def coc_derive(D: int, G: list):
    if D == 0: return []
    sh = lambda x: c_hsub(lambda j: ("V", j + 1), x)
    idv = lambda n: ("V", n)
    prev = coc_derive(D - 1, G)
    out = [(C_STAR, C_BOX)] + list(G)
    for (t1, T1) in prev:
        if T1 in (C_STAR, C_BOX):
            ext = [(("V", 0), sh(t1))] + [(sh(v), sh(Tv)) for (v, Tv) in G]
            for (t2, T2) in coc_derive(D - 1, ext):
                if T2 == C_BOX:
                    out.append((("P", t1, t2), C_BOX))
                elif T2 == C_STAR:
                    out.append((("P", t1, t2), C_STAR))
                    out.append((("L", t1, t2), ("P", t1, C_STAR)))
                else:
                    out.append((("L", t1, t2), ("P", t1, T2)))
        elif T1[0] == "P":
            A, B = T1[1], T1[2]
            for (u, Tu) in prev:
                if A == Tu:
                    out.append((c_hsub(idv, ("A", t1, u)), c_hsub(lambda m: u if m == 0 else ("V", m - 1), B)))
    return out


def ast_leaves(t) -> int:
    return 1 if t[0] in ("S", "V") else ast_leaves(t[1]) + ast_leaves(t[2])


def ccw_derive(D: int, G: list):
    if D == 0: return []
    sh = lambda x: c_hsub(lambda j: ("V", j + 1), x)
    idv = lambda n: ("V", n)
    prev = ccw_derive(D - 1, G)
    out = [(("S", 0), ("S", 1))] + list(G)
    for (t1, T1) in prev:
        if T1[0] == "S":
            i = T1[1]
            out.append((("S", i), ("S", i + 1)))
            ext = [(("V", 0), sh(t1))] + [(sh(v), sh(Tv)) for (v, Tv) in G]
            for (t2, T2) in ccw_derive(D - 1, ext):
                out.append((("L", t1, t2), ("P", t1, T2)))
                if T2[0] == "S":
                    j = T2[1]
                    out.append((("P", t1, t2), ("S", 0 if j == 0 else max(i, j))))
        elif T1[0] == "P":
            A, B = T1[1], T1[2]
            for (u, Tu) in prev:
                if A == Tu:
                    out.append((c_hsub(idv, ("A", t1, u)), c_hsub(lambda m: u if m == 0 else ("V", m - 1), B)))
    return out
