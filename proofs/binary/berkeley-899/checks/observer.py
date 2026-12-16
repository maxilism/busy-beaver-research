"""Open K/S spine traces and recursive Scott-observer cost certificates."""
from collections import Counter
from functools import cache

BIT_WORDS = ("100", "1010100")


class PhysicalWords:
    def __init__(self):
        self.pairs = [None]
        self.indices = {}

    def app(self, a, b):
        pair = a, b
        if pair not in self.indices:
            self.indices[pair] = len(self.pairs)
            self.pairs.append(pair)
        return self.indices[pair]

    def forest(self, bits):
        pending = []
        for bit in reversed(bits):
            if bit == "0":
                pending.append(0)
            else:
                assert bit == "1" and len(pending) >= 2
                pending.append(self.app(pending.pop(), pending.pop()))
        return pending

    def spine(self, node, arguments):
        arity = 0
        while node:
            node, operand = self.pairs[node]
            arguments.append(operand)
            arity += 1
        return arity


WALK, HANDLER, ENV, RECUR, NUMBER, ARG = range(-1000000, -1000006, -1)
FIRST_ATOM = -1000000


class OpenWords(PhysicalWords):
    def __init__(self):
        super().__init__()
        self.booleans = tuple(self.forest(word)[0] for word in BIT_WORDS)

    def assemble(self, head, stack):
        for argument in reversed(stack):
            head = self.app(head, argument)
        return head

    def trace(self, head, stack, packet="", until=None, cap=500000):
        cap=max(cap,200*len(packet))
        stack = list(stack)
        counts = Counter()
        used = []
        for _ in range(cap):
            while head > 0:
                head, operand = self.pairs[head]
                stack.append(operand)
            if head <= FIRST_ATOM or head == until:
                return head, stack, counts, used
            if head < 0:
                index = -head - 1
                used.append(index)
                head = self.booleans[int(packet[index])]
                while head:
                    head, operand = self.pairs[head]
                    stack.append(operand)
            if len(stack) < 3:
                return head, stack, counts, used
            selector, left, right = stack.pop(), stack.pop(), stack.pop()
            if selector == 0:
                counts["K"] += 1
                head = left
            else:
                assert selector > 0 and self.pairs[selector][0] == 0
                counts["S"] += 1
                head = self.pairs[selector][1]
                stack.extend((self.app(left, right), right))
        raise AssertionError(f"Exceeded {cap} canonical returns")

    @cache
    def replace(self, node, old, new):
        if node == old:
            return new
        if node <= 0:
            return node
        left, right = self.pairs[node]
        return self.app(self.replace(left, old, new), self.replace(right, old, new))

    @cache
    def tainted(self, node):
        if node <= 0:
            return node == WALK
        left, right = self.pairs[node]
        return self.tainted(left) or self.tainted(right)

    @cache
    def clean(self, node):
        """One bottom-up pass of canonical reductions; WALK remains opaque."""
        if node <= 0 or not self.tainted(node):
            return node
        left, right = (self.clean(child) for child in self.pairs[node])
        if left > 0:
            first, second = self.pairs[left]
            if first > 0:
                root, selector = self.pairs[first]
                if root == 0 and selector == 0:
                    return second
                if root == 0 and selector > 0 and self.pairs[selector][0] == 0:
                    return self.app(self.app(self.pairs[selector][1], right),
                                    self.app(second, right))
        return self.app(left, right)

    @cache
    def weak_head(self, node):
        head, stack, _, _ = self.trace(node, [])
        return self.assemble(head, stack)

    def convertible(self, left, right, depth=3):
        if left == right:
            return True
        if depth == 0:
            return False
        if left > 0 and right > 0:
            children = list(zip(self.pairs[left], self.pairs[right]))
            if any(a == b for a, b in children):
                if all(self.convertible(a, b, depth-1) for a, b in children):
                    return True
        wl, wr = self.weak_head(left), self.weak_head(right)
        if (wl, wr) != (left, right) and self.convertible(wl, wr, depth-1):
            return True
        return left > 0 and right > 0 and all(
            self.convertible(a, b, depth-1) for a, b in zip(self.pairs[left], self.pairs[right]))


def seam(graph, ir, packet, prefix_length, expected):
    # The two leading 1 symbols encode application along the very outer left
    # spine. D0 erases these at the entrance to its first return.
    stack = list(range(-len(packet), 0)) + graph.forest(ir)
    head, stack, counts, used = graph.trace(stack.pop(), stack, packet, until=-12)
    assert head == -12 and sum(counts.values()) == 455 and used == list(range(11))
    continuation = stack[-1]
    for side in (0, 0, 1):
        continuation = graph.pairs[continuation][side]
    # Marking a pure subtree only locates the call; restore it everywhere
    # before using the returned operand as a proof witness.
    stack[-2:] = [graph.replace(x, continuation, HANDLER) for x in stack[-2:]]
    head, stack, counts, used = graph.trace(head, stack, packet)
    assert head == HANDLER and 455 + sum(counts.values()) == expected
    assert used == list(range(11, prefix_length))
    assert stack[:-1] == list(range(-len(packet), -prefix_length))
    operand = graph.replace(stack[-1], HANDLER, continuation)
    return continuation, operand, stack[:-1]


def check(ir, packet, alternate):
    graph = OpenWords()
    assert packet[:11] == alternate[:11] and packet[30:] == alternate[20:]
    k, real, suffix = seam(graph, ir, packet, 30, 1216)
    k0, proj, _ = seam(graph, ir, alternate, 20, 794)
    assert k == k0

    @cache
    def closed(node):
        return node >= 0 and (node == 0 or all(closed(c) for c in graph.pairs[node]))
    assert all(closed(t) for t in (k, real, proj))
    head, args, counts, _ = graph.trace(proj, [ARG, NUMBER, RECUR, ENV])
    assert head == NUMBER and not args and sum(counts.values()) == 96
    head, args, counts, _ = graph.trace(real, [NUMBER, RECUR, ENV])
    assert head == NUMBER and len(args) == 2 and sum(counts.values()) == 61
    walk = dict(counts)
    zero, succ = args
    hs, ss, cs, _ = graph.trace(succ, [])
    hz, sz, cz, _ = graph.trace(zero, [ARG])
    assert (hs, ss, sum(cs.values())) == (RECUR, [], 48)
    assert (hz, sz, sum(cz.values())) == (ARG, [], 37)
    assert graph.spine(real, []) > 1
    head, args, counts, used = graph.trace(k, suffix + [WALK], packet)
    first = 1216 + sum(counts.values())
    assert head == WALK and len(args) == 4 and used == list(range(30, len(packet)))
    observation, numeral, recur, environment = args
    assert all(graph.tainted(t) and not graph.tainted(graph.clean(t))
               for t in (observation, numeral, environment))
    assert graph.clean(observation) == 0
    head, args, counts, _ = graph.trace(recur, [ARG])
    assert head == WALK and len(args) == 3 and args[0] == ARG and args[2] == environment
    assert sum(counts.values()) == 93 and graph.convertible(recur, args[1], 4)
    cost = 7 * walk["K"] + 11 * walk["S"]
    assert cost == 547
    print(f"{len(packet)} ordered input bits, first walk return {first},",
          f"{walk['K']} K / {walk['S']} S per demand, minimum {cost} moves")
    return first, cost
