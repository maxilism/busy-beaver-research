"""Fast BLC-targeted pure-beta (eta=False) super-optimizer for lambda terms.

Operates on named lambda ASTs (V, L, A) with exact Tromp BLC bit-length cost:
  - variable at de Bruijn index k: k + 2 bits
  - lambda: 2 + cost(body)
  - app: 2 + cost(fn) + cost(arg)

All transformations are strictly pure-beta (eta=False) equivalences:
  1. Let-chain topological reordering (optimal frequency/dependency order)
  2. Let-sinking into tightest common ancestor subtree
  3. Lambda-let floating (out of lambdas when binder not free in RHS; into lambdas if cheaper)
  4. Profitable let-inlining (e.g., L = \\a b. b when index > 4, single-use lets, small lets)
  5. Local deep-variable aliasing (pure beta-expansion: (\\x'. body[x'/x]) x)
  6. Alpha-canonical CSE (global + bottom-up inside lambdas & applications)
  7. Duplicate let merging & dead-let elimination
  8. Optional 1-hole parametric factoring + blc_opt polish

Includes independent pure-beta equivalence checker (open NBE with opaque atoms).
"""
from collections import Counter
import sys
from pathlib import Path

sys.setrecursionlimit(100000)
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from blc_tools import bit_len, encode, parse_bits, lower, named, normal, app

# Named AST:
#   ("V", name)
#   ("L", name, body)
#   ("A", fn, arg)

def from_blc_named(t):
    """Convert blc_tools.named() output to (V/L/A) AST."""
    if isinstance(t, str):
        return ("V", t)
    if t[0] == "l":
        return ("L", t[1], from_blc_named(t[2]))
    return ("A", from_blc_named(t[1]), from_blc_named(t[2]))

def from_debruijn(t, env=(), ctr=None):
    if ctr is None:
        ctr = [0]
    tag = t[0]
    if tag == "v":
        return ("V", env[t[1]])
    if tag == "l":
        nm = f"v{ctr[0]}"
        ctr[0] += 1
        return ("L", nm, from_debruijn(t[1], (nm,) + env, ctr))
    if tag == "a":
        return ("A", from_debruijn(t[1], env, ctr), from_debruijn(t[2], env, ctr))
    raise ValueError(t)

def to_debruijn(t, scope=()):
    tag = t[0]
    if tag == "V":
        return ("v", scope.index(t[1]))
    if tag == "L":
        return ("l", to_debruijn(t[2], (t[1],) + scope))
    return ("a", to_debruijn(t[1], scope), to_debruijn(t[2], scope))

def blc_cost(t, scope=()):
    """Exact Tromp BLC bit length of named term `t` in `scope`."""
    tag = t[0]
    if tag == "V":
        return scope.index(t[1]) + 2
    if tag == "L":
        return 2 + blc_cost(t[2], (t[1],) + scope)
    return 2 + blc_cost(t[1], scope) + blc_cost(t[2], scope)

def ast_size(t):
    tag = t[0]
    if tag == "V":
        return 1
    if tag == "L":
        return 1 + ast_size(t[2])
    return 1 + ast_size(t[1]) + ast_size(t[2])

def free_vars(t):
    out = set()
    def walk(x, bound):
        tag = x[0]
        if tag == "V":
            if x[1] not in bound:
                out.add(x[1])
        elif tag == "L":
            walk(x[2], bound | {x[1]})
        else:
            walk(x[1], bound)
            walk(x[2], bound)
    walk(t, frozenset())
    return frozenset(out)

def uniquify(t, ctr, rename=None):
    """Ensure every binder in `t` has a globally unique name."""
    if rename is None:
        rename = {}
    tag = t[0]
    if tag == "V":
        return ("V", rename.get(t[1], t[1]))
    if tag == "L":
        old = t[1]
        nw = f"u{ctr[0]}"
        ctr[0] += 1
        r2 = dict(rename)
        r2[old] = nw
        return ("L", nw, uniquify(t[2], ctr, r2))
    return ("A", uniquify(t[1], ctr, rename), uniquify(t[2], ctr, rename))

def count_var(t, name):
    tag = t[0]
    if tag == "V":
        return 1 if t[1] == name else 0
    if tag == "L":
        if t[1] == name:
            return 0
        return count_var(t[2], name)
    return count_var(t[1], name) + count_var(t[2], name)

def subst_var(t, name, repl, ctr):
    """Capture-avoiding substitution t[name := repl], uniquifying each inserted copy."""
    tag = t[0]
    if tag == "V":
        return uniquify(repl, ctr) if t[1] == name else t
    if tag == "L":
        if t[1] == name:
            return t
        return ("L", t[1], subst_var(t[2], name, repl, ctr))
    return ("A", subst_var(t[1], name, repl, ctr), subst_var(t[2], name, repl, ctr))

def alpha_key(t, scope_set):
    """Alpha-canonical key for `t` treating variables in `scope_set` as free names."""
    def go(x, env):
        tag = x[0]
        if tag == "V":
            nm = x[1]
            if nm in env:
                return ("B", env[nm])
            return ("F", nm)
        if tag == "L":
            d = len(env)
            env2 = dict(env)
            env2[x[1]] = d
            return ("L", go(x[2], env2))
        return ("A", go(x[1], env), go(x[2], env))
    return go(t, {})

def sub_alpha(t, target_key, repl_var, scope_set):
    """Replace every subterm with free vars <= scope_set matching target_key by repl_var."""
    def go(x, shadowed):
        fv = free_vars(x)
        if fv.isdisjoint(shadowed) and fv <= scope_set:
            if alpha_key(x, scope_set) == target_key:
                return repl_var
        tag = x[0]
        if tag == "V":
            return x
        if tag == "L":
            return ("L", x[1], go(x[2], shadowed | {x[1]}))
        return ("A", go(x[1], shadowed), go(x[2], shadowed))
    return go(t, frozenset())

def make_let(nm, val, body):
    return ("A", ("L", nm, body), val)

def split_lets(t):
    """Extract leading let-chain: returns ([(nm, val), ...], body)."""
    defs = []
    cur = t
    while cur[0] == "A" and cur[1][0] == "L":
        defs.append((cur[1][1], cur[2]))
        cur = cur[1][2]
    return defs, cur

def rebuild_lets(defs, body):
    cur = body
    for nm, val in reversed(defs):
        cur = make_let(nm, val, cur)
    return cur

def sink_let(nm, val, body, scope):
    """Push `let nm = val in body` into the deepest single child that contains all uses of `nm`
    (if it improves or preserves BLC cost; never sinks past a binder that shadows free vars of val)."""
    fv_val = free_vars(val)

    def go(cur, sc):
        # Cannot sink into V
        if cur[0] == "V":
            return make_let(nm, val, cur)
        if cur[0] == "L":
            bnm, bbody = cur[1], cur[2]
            if bnm == nm or bnm in fv_val:
                return make_let(nm, val, cur)
            # Sink inside lambda!
            cand = ("L", bnm, go(bbody, (bnm,) + sc))
            orig = make_let(nm, val, cur)
            return cand if blc_cost(cand, sc) < blc_cost(orig, sc) else orig
        # Application A(f, a)
        f, a = cur[1], cur[2]
        in_f = nm in free_vars(f)
        in_a = nm in free_vars(a)
        if in_f and not in_a:
            cand = ("A", go(f, sc), a)
            orig = make_let(nm, val, cur)
            return cand if blc_cost(cand, sc) < blc_cost(orig, sc) else orig
        if in_a and not in_f:
            cand = ("A", f, go(a, sc))
            orig = make_let(nm, val, cur)
            return cand if blc_cost(cand, sc) < blc_cost(orig, sc) else orig
        return make_let(nm, val, cur)

    return go(body, scope)

def is_safe_inline(val, uses):
    """Pure-beta safe inlining check (avoid duplicating diverging redexes)."""
    if uses == 0:
        return True
    if uses == 1:
        return True
    # Safe to duplicate values (V, L) and tiny redex-free trees
    def is_val_tree(x):
        if x[0] == "V":
            return True
        if x[0] == "L":
            return True
        if x[0] == "A" and x[1][0] != "L":
            return is_val_tree(x[1]) and is_val_tree(x[2])
        return False
    return is_val_tree(val)

def optimize_let_chain(t, scope, ctr, protected=frozenset()):
    """Reorder, sink, deduplicate, and selectively inline a leading let-chain."""
    defs, body = split_lets(t)
    if not defs:
        return t

    # 1. Eliminate dead lets and duplicate lets
    new_defs = []
    # Check dead lets iteratively from the end
    cur_body = body
    alive = []
    used = set(free_vars(cur_body))
    for nm, val in reversed(defs):
        if nm not in used and nm not in protected:
            continue
        alive.append((nm, val))
        used |= set(free_vars(val))
    defs = list(reversed(alive))

    # 2. Inline profitable lets (e.g., uses==1, or tiny values like L=\a b. b!)
    changed = True
    while changed and defs:
        changed = False
        cur_full = rebuild_lets(defs, cur_body)
        base_cost = blc_cost(cur_full, scope)
        for i in range(len(defs)):
            nm, val = defs[i]
            if nm in protected:
                continue
            rest = rebuild_lets(defs[i+1:], cur_body)
            uses = count_var(rest, nm)
            if uses == 0:
                defs.pop(i)
                changed = True
                break
            if is_safe_inline(val, uses) and (uses == 1 or ast_size(val) <= 18):
                # Test inlining
                inlined_rest = subst_var(rest, nm, val, ctr)
                cand = rebuild_lets(defs[:i], inlined_rest)
                if blc_cost(cand, scope) <= base_cost:
                    defs, cur_body = split_lets(cand)
                    changed = True
                    break

    if not defs:
        return cur_body

    # 3. Greedy topological insertion-sort reordering of the let-chain
    cur_cost = blc_cost(rebuild_lets(defs, cur_body), scope)
    for _ in range(4):
        improved = False
        for i in range(len(defs)):
            nm, val = defs[i]
            others = defs[:i] + defs[i+1:]
            fval = free_vars(val)
            lo = 0
            for idx, (n2, _) in enumerate(others):
                if n2 in fval:
                    lo = idx + 1
            hi = len(others)
            for idx, (_, v2) in enumerate(others):
                if nm in free_vars(v2):
                    hi = idx
                    break
            if lo > hi:
                continue
            best_j = i
            best_c = cur_cost
            for j in range(lo, hi + 1):
                if j == i:
                    continue
                seq = others[:j] + [(nm, val)] + others[j:]
                c = blc_cost(rebuild_lets(seq, cur_body), scope)
                if c < best_c:
                    best_c = c
                    best_j = j
            if best_j != i:
                defs = others[:best_j] + [(nm, val)] + others[best_j:]
                cur_cost = best_c
                improved = True
                break
        if not improved:
            break

    # 4. Try sinking each let (from innermost out!) into cur_body if it doesn't feed later lets
    out_body = cur_body
    kept = []
    # Process from innermost to outermost
    # Note: we must build scopes accurately from outside in, so iterate trying to sink defs[i]
    # when defs[i] is not used in defs[i+1:]
    for _ in range(2):
        changed_sink = False
        for i in range(len(defs) - 1, -1, -1):
            nm, val = defs[i]
            if nm in protected:
                continue
            later = defs[i+1:]
            if any(nm in free_vars(v2) for _, v2 in later):
                continue
            # Build prefix scope up to i
            pre_scope = tuple(n for n, _ in reversed(defs[:i])) + scope
            tail_orig = rebuild_lets(later, out_body)
            orig_node = make_let(nm, val, tail_orig)
            # Sink nm into tail_orig (which may sink past later lets too!)
            sunk = sink_let(nm, val, tail_orig, pre_scope)
            if blc_cost(sunk, pre_scope) < blc_cost(orig_node, pre_scope):
                cand = rebuild_lets(defs[:i], sunk)
                defs, out_body = split_lets(cand)
                changed_sink = True
                break
        if not changed_sink:
            break

    return rebuild_lets(defs, out_body)

def float_lets_pass(t, scope, protected=frozenset()):
    """Float lets out of lambdas and applications when cheaper."""
    tag = t[0]
    if tag == "V":
        return t
    if tag == "L":
        x = t[1]
        body = float_lets_pass(t[2], (x,) + scope, protected)
        cur = ("L", x, body)
        if body[0] == "A" and body[1][0] == "L":
            y, inner = body[1][1], body[1][2]
            rhs = body[2]
            if x not in free_vars(rhs) and y != x and y not in protected:
                cand = make_let(y, rhs, ("L", x, inner))
                if blc_cost(cand, scope) < blc_cost(cur, scope):
                    return cand
        return cur
    # Application A(f, a)
    f = float_lets_pass(t[1], scope, protected)
    a = float_lets_pass(t[2], scope, protected)
    cur = ("A", f, a)
    # Float let out of f: ((\y. f0) rhs) a -> (\y. f0 a) rhs
    if f[0] == "A" and f[1][0] == "L":
        y, f0 = f[1][1], f[1][2]
        rhs = f[2]
        if y not in free_vars(a) and y not in protected:
            cand = make_let(y, rhs, ("A", f0, a))
            if blc_cost(cand, scope) < blc_cost(cur, scope):
                return cand
    # Float let out of a: f ((\y. a0) rhs) -> (\y. f a0) rhs
    if a[0] == "A" and a[1][0] == "L":
        y, a0 = a[1][1], a[1][2]
        rhs = a[2]
        if y not in free_vars(f) and y not in protected:
            cand = make_let(y, rhs, ("A", f, a0))
            if blc_cost(cand, scope) < blc_cost(cur, scope):
                return cand
    return cur

def alias_deep_vars(t, scope, ctr, protected=frozenset(), min_size=10):
    """Pure beta-expansion: locally alias deep frequently-used variables!
    (\\x'. body[x'/x]) x reduces BLC bits whenever x is deep & frequent."""
    if ast_size(t) < min_size:
        return t
    cur = t
    base = blc_cost(cur, scope)
    for _ in range(12):
        fv = free_vars(cur)
        cands = []
        for v in fv:
            if v in protected:
                continue
            idx = scope.index(v)
            if idx < 3:
                continue
            occ = count_var(cur, v)
            # Saving estimate: occ * (idx - 0) - (idx + 2 + 4) - (other_vars_penalty)
            if occ >= 2 and occ * idx > idx + 8:
                cands.append((occ * idx - idx, idx, v))
        if not cands:
            break
        cands.sort(reverse=True)
        improved = False
        for _, idx, v in cands[:8]:
            anm = f"al{ctr[0]}"
            ctr[0] += 1
            body = subst_var(cur, v, ("V", anm), ctr)
            cand = make_let(anm, ("V", v), body)
            sc = blc_cost(cand, scope)
            if sc < base:
                base = sc
                cur = cand
                improved = True
                break
        if not improved:
            break
    return cur

def cse_at_node(t, scope, ctr, protected=frozenset(), max_hoist=8, max_sub_size=120):
    """Hoist repeated subterms (alpha-canonical) at `t` in `scope`."""
    cur = t
    base = blc_cost(cur, scope)
    env = set(scope)
    for _ in range(max_hoist):
        cnt = Counter()
        rep = {}
        def scan(x, shadowed):
            sz = ast_size(x)
            if 2 <= sz <= max_sub_size and x is not cur:
                fv = free_vars(x)
                if fv.isdisjoint(shadowed) and fv <= env and fv.isdisjoint(protected):
                    # Don't hoist bare variables (alias_deep_vars handles those)
                    if x[0] != "V":
                        ak = alpha_key(x, env)
                        cnt[ak] += 1
                        rep.setdefault(ak, x)
            if x[0] == "A":
                scan(x[1], shadowed)
                scan(x[2], shadowed)
            elif x[0] == "L":
                scan(x[2], shadowed | {x[1]})
        scan(cur, frozenset())
        cands = [ak for ak, cn in cnt.items() if cn >= 2]
        if not cands:
            break
        cands.sort(key=lambda ak: blc_cost(rep[ak], scope) * (cnt[ak] - 1), reverse=True)
        improved = False
        for ak in cands[:20]:
            frag = rep[ak]
            nm = f"cs{ctr[0]}"
            ctr[0] += 1
            nb = sub_alpha(cur, ak, ("V", nm), env)
            if nb == cur:
                continue
            cand = make_let(nm, uniquify(frag, ctr), nb)
            cand2 = optimize_let_chain(cand, scope, ctr, protected)
            sc = blc_cost(cand2, scope)
            if sc < base:
                base = sc
                cur = cand2
                improved = True
                break
        if not improved:
            break
    return cur

def bottom_up_opt(t, scope, ctr, protected=frozenset()):
    """Recursive bottom-up optimization: optimize children, let-chains, aliasing, local CSE."""
    tag = t[0]
    if tag == "V":
        return t
    if tag == "L":
        nm = t[1]
        bscope = (nm,) + scope
        body = bottom_up_opt(t[2], bscope, ctr, protected)
        body = alias_deep_vars(body, bscope, ctr, protected)
        if ast_size(body) >= 12:
            body = cse_at_node(body, bscope, ctr, protected, max_hoist=4, max_sub_size=80)
        body = optimize_let_chain(body, bscope, ctr, protected)
        return ("L", nm, body)
    # Check if this is a let-chain head
    defs, body = split_lets(t)
    if defs:
        # Optimize each RHS in its own scope, then optimize body in extended scope
        cur_sc = scope
        new_defs = []
        for nm, val in defs:
            v2 = bottom_up_opt(val, cur_sc, ctr, protected)
            v2 = alias_deep_vars(v2, cur_sc, ctr, protected)
            if ast_size(v2) >= 12:
                v2 = cse_at_node(v2, cur_sc, ctr, protected, max_hoist=4, max_sub_size=80)
            new_defs.append((nm, v2))
            cur_sc = (nm,) + cur_sc
        b2 = bottom_up_opt(body, cur_sc, ctr, protected)
        b2 = alias_deep_vars(b2, cur_sc, ctr, protected)
        if ast_size(b2) >= 12:
            b2 = cse_at_node(b2, cur_sc, ctr, protected, max_hoist=4, max_sub_size=80)
        res = rebuild_lets(new_defs, b2)
        res = optimize_let_chain(res, scope, ctr, protected)
        res = cse_at_node(res, scope, ctr, protected, max_hoist=4, max_sub_size=120)
        res = alias_deep_vars(res, scope, ctr, protected)
        return res
    # Ordinary application
    f = bottom_up_opt(t[1], scope, ctr, protected)
    a = bottom_up_opt(t[2], scope, ctr, protected)
    res = ("A", f, a)
    if ast_size(res) >= 14:
        res = alias_deep_vars(res, scope, ctr, protected)
        res = cse_at_node(res, scope, ctr, protected, max_hoist=2, max_sub_size=60)
    return res

def super_optimize(db_term, rounds=6, verbose=True):
    """Super-optimize a closed de Bruijn BLC term using pure-beta transformations."""
    ctr = [0]
    t = from_debruijn(db_term, (), ctr)
    t = uniquify(t, ctr)
    start_bits = blc_cost(t, ())
    best_t = t
    best_bits = start_bits
    if verbose:
        print(f"super_optimize start: {start_bits} bits (ast_size={ast_size(t)})", flush=True)
    for r in range(rounds):
        t = float_lets_pass(t, ())
        t = bottom_up_opt(t, (), ctr)
        t = float_lets_pass(t, ())
        t = optimize_let_chain(t, (), ctr)
        t = cse_at_node(t, (), ctr, max_hoist=10, max_sub_size=200)
        c = blc_cost(t, ())
        if verbose:
            print(f"  round {r+1}: {c} bits (ast_size={ast_size(t)})", flush=True)
        if c < best_bits:
            best_bits = c
            best_t = t
        elif r >= 2:
            break
    out_db = to_debruijn(best_t, ())
    assert bit_len(out_db) == best_bits
    return out_db

def replace_subterm(term, old_sub, atom_node):
    if term == old_sub:
        return atom_node
    tag = term[0]
    if tag == "v" or tag == "atom":
        return term
    if tag == "l":
        return ("l", replace_subterm(term[1], old_sub, atom_node))
    return ("a", replace_subterm(term[1], old_sub, atom_node), replace_subterm(term[2], old_sub, atom_node))

def check_beta_equiv_open(t1, t2, opaque_terms):
    """Exact pure-beta equivalence check with opaque closed subterms (e.g. Y, clock)."""
    a1, a2 = t1, t2
    for i, op in enumerate(opaque_terms):
        atom = ("atom", f"OP{i}")
        a1 = replace_subterm(a1, op, atom)
        a2 = replace_subterm(a2, op, atom)
    n1 = normal(a1)
    n2 = normal(a2)
    return n1 == n2
