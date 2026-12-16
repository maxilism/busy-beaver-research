"""Compare BLC programs by explicit de Bruijn beta and eta contractions.

Common closed subterms can be frozen before reduction. Substituting them back
into the resulting conversion witnesses equality of the original terms.
"""
from functools import cache


class Conversion:
    def __init__(self, *, eta=False):
        self.nodes = []
        self.index = {}
        self.eta = eta

    def node(self, *shape):
        known = self.index.get(shape)
        if known is not None:
            return known
        ident = len(self.nodes)
        self.nodes.append(shape)
        self.index[shape] = ident
        return ident

    def read(self, bits):
        pos = 0

        def parse(depth):
            nonlocal pos
            if bits[pos] == "1":
                start = pos
                pos = bits.index("0", pos) + 1
                index = pos - start - 2
                assert 0 <= index < depth
                return self.node("v", index)
            tag = bits[pos:pos+2]
            pos += 2
            if tag == "00":
                return self.node("l", parse(depth + 1))
            assert tag == "01"
            return self.node("a", parse(depth), parse(depth))

        result = parse(0)
        assert pos == len(bits)
        return result

    @cache
    def shift(self, ident, amount, cutoff=0):
        shape = self.nodes[ident]
        tag = shape[0]
        if tag == "v":
            return self.node("v", shape[1] + amount) if shape[1] >= cutoff else ident
        if tag == "l":
            return self.node("l", self.shift(shape[1], amount, cutoff + 1))
        return self.node("a", self.shift(shape[1], amount, cutoff),
                         self.shift(shape[2], amount, cutoff))

    @cache
    def substitute(self, ident, value, depth=0):
        shape = self.nodes[ident]
        tag = shape[0]
        if tag == "v":
            index = shape[1]
            if index == depth:
                return self.shift(value, depth)
            return self.node("v", index - 1) if index > depth else ident
        if tag == "l":
            return self.node("l", self.substitute(shape[1], value, depth + 1))
        return self.node("a", self.substitute(shape[1], value, depth),
                         self.substitute(shape[2], value, depth))

    @cache
    def uses(self, ident, index):
        shape = self.nodes[ident]
        if shape[0] == "v":
            return shape[1] == index
        if shape[0] == "l":
            return self.uses(shape[1], index + 1)
        return self.uses(shape[1], index) or self.uses(shape[2], index)

    @cache
    def head(self, ident):
        shape = self.nodes[ident]
        if shape[0] != "a":
            return ident
        fn = self.head(shape[1])
        top = self.nodes[fn]
        if top[0] == "l":
            return self.head(self.substitute(top[1], shape[2]))
        return self.node("a", fn, shape[2])

    @cache
    def normal(self, ident):
        root = self.head(ident)
        shape = self.nodes[root]
        if shape[0] == "v":
            return root
        if shape[0] == "a":
            return self.node("a", self.normal(shape[1]), self.normal(shape[2]))
        body = self.normal(shape[1])
        top = self.nodes[body]
        if self.eta and top[0] == "a" and self.nodes[top[2]] == ("v", 0) and not self.uses(top[1], 0):
            return self.shift(top[1], -1)
        return self.node("l", body)

    def equal(self, left, right, opaque):
        atoms = {self.read(bits): self.node("v", -1-i) for i, bits in enumerate(opaque)}

        @cache
        def freeze(ident):
            if ident in atoms:
                return atoms[ident]
            tag, *children = self.nodes[ident]
            return ident if tag == "v" else self.node(tag, *(freeze(c) for c in children))

        return self.normal(freeze(self.read(left))) == self.normal(freeze(self.read(right)))
