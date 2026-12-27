# maxilism | CC BY 4.0
"""Parse Loader's contest entry loader.c and compare its syntax tree with the one in lean/CSource.lean."""
import re

PAGE = "https://djm.cc/bignum-results.txt"
DIGEST = "debe570f0a5213d677b92054bb170e43e66cc59bde5aaa16e96f2c53a1ccfaa9"
TOKEN = re.compile(r"\d+|[A-Za-z_]\w*|<<|>>|/=|&&|\|\||[-+*/%&|~<>=?:;,(){}]")
LEVELS = [["||"], ["&&"], ["|"], ["&"], ["<", ">"], ["<<", ">>"], ["+", "-"], ["*", "/", "%"]]
NAMES = {"|": "bor", "&": "band", "<": "lt", ">": "gt", "<<": "shl", ">>": "shr", "+": "add", "-": "sub",
         "*": "mul", "/": "div", "%": "mod"}


def preprocess(text):
    """Tokens after macro expansion. All macros of the program are object-like."""
    macros, out = {}, []

    def expand(tokens, hidden):
        for t in tokens:
            if t in macros and t not in hidden:
                expand(macros[t], hidden | {t})
            else:
                out.append(t)

    for line in text.splitlines():
        define = re.fullmatch(r"#define (\w+) (.*)", line)
        body = define[2] if define else line
        assert re.sub(TOKEN, "", body).strip() == "", line
        if define:
            macros[define[1]] = TOKEN.findall(body)
        else:
            expand(TOKEN.findall(body), frozenset())
    return out


class Parser:
    """Each expression method returns the expression as Lean text for the type CSource.Ex."""

    def __init__(self, tokens):
        self.tokens, self.at = tokens + [None], 0

    def peek(self):
        return self.tokens[self.at]

    def take(self, expected=None):
        t = self.tokens[self.at]
        assert t is not None and expected in (None, t), (expected, t, self.at)
        self.at += 1
        return t

    def comma(self):
        e = self.assign()
        while self.peek() == ",":
            self.take()
            e = f"(.comma {e} {self.assign()})"
        return e

    def assign(self):
        start = self.at
        if self.tokens[self.at + 1] in ("=", "/="):
            name, op = self.take(), self.take()
            return f"(.{'set' if op == '=' else 'setdiv'} .{name} {self.assign()})"
        e = self.binary(0)
        if self.peek() == "?":
            self.take()
            a = self.comma()
            self.take(":")
            e = f"(.cond {e} {a} {self.assign()})"
        assert self.peek() not in ("=", "/="), start
        return e

    def binary(self, level):
        if level == len(LEVELS):
            return self.unary()
        e = self.binary(level + 1)
        while self.peek() in LEVELS[level]:
            op = self.take()
            right = self.binary(level + 1)
            head = {"||": ".or", "&&": ".and"}.get(op) or ".bin ." + NAMES[op]
            e = f"({head} {e} {right})"
        return e

    def unary(self):
        t = self.take()
        if t in ("~", "-"):
            return f"(.un .{'bnot' if t == '~' else 'neg'} {self.unary()})"
        if t == "(":
            e = self.comma()
            self.take(")")
            return e
        if t.isdigit():
            return f"(.num {t})"
        assert t[0].isalpha(), t
        if self.peek() != "(":
            return f"(.var .{t})"
        self.take()
        args = [self.assign()]
        while self.peek() == ",":
            self.take()
            args.append(self.assign())
        self.take(")")
        return f"(.call{len(args)} .{t} {' '.join(args)})"

    def names(self, end):
        """A declaration list, as pairs of a name and an initial value or None."""
        out = []
        while True:
            name, start = self.take(), None
            if self.peek() == "=":
                self.take()
                start = self.assign()
            out.append((name, start))
            if self.take() == end:
                return out

    def program(self):
        """The Lean definitions that CSource.lean must contain."""
        out = {}
        self.take("int")
        assert self.names(";") == [("r", None), ("a", None)]
        while self.peek() is not None:
            f = self.take()
            self.take("(")
            params = [] if self.peek() == ")" else self.names(")")
            if not params:
                self.take(")")
            self.take("{")
            local = []
            if self.peek() == "int":
                self.take()
                local = self.names(";")
            if self.peek() == "while":
                self.take()
                self.take("(")
                out["cond" + f] = self.comma()
                self.take(")")
                out["body" + f] = self.comma()
                self.take(";")
            inner = self.peek() == "{"
            if inner:
                self.take()
            self.take("return")
            result = self.comma()
            self.take(";")
            if inner:
                self.take("}")
            self.take("}")
            if f == "main":
                assert not params and not local
                out["mainBody"] = result
                continue
            out["params" + f] = "[" + ", ".join("." + n for n, _ in params) + "]"
            out["inits" + f] = "[" + ", ".join(f"(.{n}, {e})" for n, e in local if e) + "]"
            out["uninit" + f] = "[" + ", ".join("." + n for n, e in local if not e) + "]"
            out["ret" + f] = result
        return out


def check(fetch, lean_file):
    page = fetch(PAGE, DIGEST).decode("ascii")
    text = page.split("# loader.c #\n")[1].split("\n# marxen.c #")[0]
    parsed = Parser(preprocess(text)).program()
    lean = dict(re.findall(r"^def (\w+) : [^\n]*? := (.*)$", lean_file.read_text(encoding="utf-8"), re.M))
    different = [name for name, tree in parsed.items() if lean.get(name) != tree]
    if different or len(parsed) != 27:
        raise SystemExit("FAILED: CSource.lean differs from loader.c in " + ", ".join(different))
    print(f"loader.c on the contest page has the syntax tree of lean/CSource.lean ({len(parsed)} definitions)")
