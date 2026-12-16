"""Reader syntax, whole-word contraction and finite receiver checks from the 661 verifier."""
import hashlib
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from conversion import Conversion
from reader import interpreter
from observer import BIT_WORDS, check as check_observer

def digest(text):
    return hashlib.sha256(text.encode("ascii")).hexdigest()


def named(expression):
    tokens = iter(re.findall(r"[()]|[^\s()]+", expression))
    def parse(token):
        if token != "(":
            assert token != ")"
            return token
        tag = next(tokens)
        if tag == "lam":
            var = next(tokens)
            result = ("l", var, parse(next(tokens)))
            if next(tokens) != ")":
                raise ValueError("Expected ')'")
            return result
        result = parse(tag)
        for token in tokens:
            if token == ")":
                return result
            result = ("a", result, parse(token))
        raise ValueError("Unclosed application")
    tree = parse(next(tokens))
    assert next(tokens, None) is None
    return tree


def debruijn(node, env=()):
    if isinstance(node, str):
        return ("v", env.index(node))
    if node[0] == "l":
        return ("l", debruijn(node[2], (node[1],) + env))
    return ("a", debruijn(node[1], env), debruijn(node[2], env))


def decode(bits):
    pos = 0
    def parse(depth):
        nonlocal pos
        if bits[pos] == "1":
            end = bits.index("0", pos)
            index = end - pos - 1
            assert 0 <= index < depth
            pos = end + 1
            return ("v", index)
        tag = bits[pos:pos+2]
        pos += 2
        if tag == "00":
            return ("l", parse(depth+1))
        assert tag == "01"
        return ("a", parse(depth), parse(depth))
    tree = parse(0)
    assert pos == len(bits)
    return tree


def encode(tree, packet=False):
    tag = tree[0]
    if tag == "v":
        n = tree[1]
        if packet:
            return "0" + "1"*(n//2) + "0" + str(n%2)
        return "1"*(n+1) + "0"
    if tag == "l":
        return ("10" if packet else "00") + encode(tree[1], packet)
    return ("11" if packet else "01") + encode(tree[1], packet) + encode(tree[2], packet)


def check_receiver(table, off, model):
    mapping = list(range(off,len(table)))
    assert len(mapping) == len(model["full_table"]) == 51
    for i,row in enumerate(model["full_table"]):
        for b,(w,d,q) in enumerate(row):
            assert table[off+i][b] == [w,d,"Z" if q=="Z" else off+q]
    ports, code = model["ports"], model["code_map"]
    costs = {}
    for window in model["windows"]:
        pair = list(map(int,code[window["tape"]]))
        h = int(window["entry"] == "right")
        q = off + ports[window["start"]]
        for moves in range(1,window["within"]+1):
            w,d,q = table[q][pair[h]]
            pair[h] = w
            h += 1 if d=="R" else -1
            if q=="Z" or h not in (0,1):
                break
        else:
            raise AssertionError(window)
        assert pair == list(map(int,code[window["writes"]]))
        if window["out"] == "halt":
            assert q == "Z"
        else:
            assert h == (2 if window["out"]=="right" else -1)
            assert q == off+ports[window["end"]]
        costs[window["start"],window["tape"]] = moves
    assert len(costs) == 70
    assert [costs[k] for k in [("D0:0","1"),("D1:0","1"),("D1:0","2"),("REW:1","0")]] == [2,2,4,3]


def cells(word):
    return "".join("1"+symbol for symbol in word)


def take(word):
    slots = 1
    for end, char in enumerate(word, 1):
        slots += 1 if char == "1" else -1
        if slots == 0:
            return word[:end], word[end:]
    raise ValueError("Incomplete tree")


def contract(word):
    word = word.lstrip("1")
    if word.startswith("00"):
        a, rest = take(word[2:])
        _, rest = take(rest)
        return a + rest
    assert word.startswith("010")
    a, rest = take(word[3:])
    b, rest = take(rest)
    c, rest = take(rest)
    return a + c + "1" + b + c + rest
