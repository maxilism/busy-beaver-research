"""Strict CoC syntax, type inference and cumulative depth stages."""
C_BOX  = ("S", 0)
C_STAR = ("S", 1)

def c_shift(t, d: int, c: int = 0):
    k = t[0]
    if k == "S": return t
    if k == "V": return ("V", t[1] + d) if t[1] >= c else t
    if k == "A": return ("A", c_shift(t[1], d, c), c_shift(t[2], d, c))
    return (k, c_shift(t[1], d, c), c_shift(t[2], d, c + 1))

def c_subst(t, idx: int, val):
    k = t[0]
    if k == "S": return t
    if k == "V":
        if t[1] == idx: return val
        return ("V", t[1] - 1) if t[1] > idx else t
    if k == "A": return ("A", c_subst(t[1], idx, val), c_subst(t[2], idx, val))
    return (k, c_subst(t[1], idx, val), c_subst(t[2], idx + 1, c_shift(val, 1)))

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

def c_nf(t, fuel: int = 50000):
    if fuel <= 0: raise RecursionError("CoC nf fuel exhausted")
    k = t[0]
    if k in ("S", "V"): return t
    if k == "A":
        f = c_nf(t[1], fuel - 1)
        a = c_nf(t[2], fuel - 1)
        if f[0] == "L":
            return c_nf(c_subst(f[2], 0, a), fuel - 1)
        return ("A", f, a)
    return (k, c_nf(t[1], fuel - 1), c_nf(t[2], fuel - 1))

def coc_pts_infer(ctx: tuple, t):
    """Strict independent Church-style CoC PTS type-inference kernel!"""
    k = t[0]
    if k == "S":
        if t[1] == 1: return C_BOX
        raise TypeError("Box has no type in CoC (no Box:Box!)")
    if k == "V":
        i = t[1]
        if i < 0 or i >= len(ctx): raise TypeError(f"Unbound var {i}")
        return c_shift(ctx[i], i + 1)
    if k == "P":
        A, B = t[1], t[2]
        s1 = c_nf(coc_pts_infer(ctx, A))
        if s1 not in (C_STAR, C_BOX): raise TypeError(f"Pi domain not sort: {s1}")
        s2 = c_nf(coc_pts_infer((A,) + ctx, B))
        if s2 not in (C_STAR, C_BOX): raise TypeError(f"Pi codomain not sort: {s2}")
        return s2
    if k == "L":
        A, body = t[1], t[2]
        s1 = c_nf(coc_pts_infer(ctx, A))
        if s1 not in (C_STAR, C_BOX): raise TypeError(f"Lam domain not sort: {s1}")
        B = coc_pts_infer((A,) + ctx, body)
        if c_nf(B) == C_BOX: raise TypeError("Lam cannot have type Box / Pi(_, Box) in CoC!")
        s2 = c_nf(coc_pts_infer((A,) + ctx, B))
        if s2 not in (C_STAR, C_BOX): raise TypeError(f"Lam pi-type invalid: {s2}")
        return c_nf(("P", A, B))
    if k == "A":
        f, u = t[1], t[2]
        Tf = c_nf(coc_pts_infer(ctx, f))
        if Tf[0] != "P": raise TypeError(f"App non-Pi: {Tf}")
        Tu = c_nf(coc_pts_infer(ctx, u))
        if c_nf(Tf[1]) != Tu: raise TypeError(f"App type mismatch: {c_nf(Tf[1])} != {Tu}")
        return c_nf(c_subst(Tf[2], 0, u))
    raise TypeError(t)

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
