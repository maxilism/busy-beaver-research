# maxilism | CC BY 4.0
# Original contributions only. Map and truth-set formulas adapt James Chang’s MIT-licensed
# templates. See README.md under “James Chang’s MIT notice” for the copyright and permission notice.
"""Named limit club Berkeley axiom and lexical compilation to pure membership."""

import ast

DEFINITIONS = {
    "Subset": ("x y", "EveryIn(z,x,Member(z,y))"),
    "Equal": ("x y", "And(Subset(x,y),Subset(y,x))"),
    "Trans": ("d", "EveryIn(x,d,Subset(x,d))"),
    "Ordinal": ("d", "And(Trans(d),EveryIn(x,d,Trans(x)))"),
    "Pair": ("p x y", "Every(s,Iff(Member(s,p),And(Member(x,s),EveryIn(z,s,Or(Equal(z,x),Equal(z,y))))))"),
    "At": ("g x y", "SomeIn(p,g,Pair(p,x,y))"),
    "Bounded": ("g d", "EveryIn(p,g,EveryIn(a,p,Subset(a,d)))"),
    "Map": ("g d", "And(Bounded(g,d),EveryIn(x,d,SomeIn(y,d,And(At(g,x,y),EveryIn(z,d,Implies(At(g,x,z),Equal(z,y)))))))"),
    "Agree": ("i g h", "EveryIn(p,g,Implies(Not(Member(p,h)),EveryIn(a,p,Member(i,a))))"),
    "Atom": ("d U C", "EveryIn(i,d,EveryIn(k,d,SomeIn(R,C,EveryIn(g,U,Iff(Member(g,R),EveryIn(x,d,EveryIn(y,d,Implies(And(At(g,i,x),At(g,k,y)),Member(x,y)))))))))"),
    "Close": ("d U C", "EveryIn(R,C,EveryIn(S,C,EveryIn(i,d,SomeIn(W,C,EveryIn(g,U,Iff(Member(g,W),SomeIn(h,U,And(Implies(Member(h,R),Member(h,S)),Agree(i,g,h)))))))))"),
    "Compare": ("d j U C", "SomeIn(e,U,And(EveryIn(x,d,At(e,x,x)),EveryIn(R,C,Implies(Member(e,R),Member(j,R)))))"),
    "Elem": ("d j", "Some(U,Some(C,And(Member(j,U),And(Every(g,Iff(Member(g,U),Map(g,d))),And(Atom(d,U,C),And(Close(d,U,C),Compare(d,j,U,C)))))))"),
    "Critical": ("j c", "And(Not(At(j,c,c)),EveryIn(i,c,At(j,i,i)))"),
    "Accumulation": ("U c", "EveryIn(i,c,Implies(SomeIn(v,U,Member(i,v)),SomeIn(v,U,And(Member(i,v),Member(v,c)))))"),
    "lcb": ("", "Some(delta,And(Ordinal(delta),Every(U,Implies(Subset(U,delta),Some(k,And(Or(Member(k,delta),And(Equal(k,delta),EveryIn(x,U,SomeIn(y,U,Member(x,y))))),Every(d,Implies(And(Trans(d),Member(k,d)),Some(j,And(Elem(d,j),SomeIn(c,k,And(Critical(j,c),Accumulation(U,c)))))))))))))"),
}

PARSED = {name: (args.split(), ast.parse(expr, mode="eval").body)
          for name, (args, expr) in DEFINITIONS.items()}


def neg(p):
    return "i" + p + "b"


def conj(p, q):
    return neg("i" + p + neg(q))


def compile_formula(node, variables, depth):
    name = node.func.id
    args = node.args

    def level(term):
        return variables[term.id]

    if name in PARSED:
        params, body = PARSED[name]
        bindings = dict(zip(params, map(level, args), strict=True))
        return compile_formula(body, bindings, depth)
    if name in ("Every", "Some", "EveryIn", "SomeIn"):
        bound = dict(variables, **{args[0].id: depth})
        body = compile_formula(args[-1], bound, depth + 1)
        if name.endswith("In"):
            member = f"m0,{depth - level(args[1])};"
            body = ("i" + member + body if name == "EveryIn"
                    else conj(member, body))
        return "a" + body if name.startswith("Every") else neg("a" + neg(body))
    if name == "Member":
        left, right = (depth - 1 - level(term) for term in args)
        return f"m{left},{right};"
    values = [compile_formula(arg, variables, depth) for arg in args]
    if name == "Not": return neg(*values)
    left, right = values
    if name == "Implies": return "i" + left + right
    if name == "Or": return "i" + neg(left) + right
    if name == "And": return conj(left, right)
    if name == "Iff": return conj("i" + left + right, "i" + right + left)
    raise ValueError(name)
