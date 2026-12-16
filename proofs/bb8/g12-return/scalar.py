# maxilism | CC BY 4.0
"""Opening plans and scalar recurrences, with fresh powers supplied by the frame."""
from hashlib import sha256
from pathlib import Path
import re

ROUTE_HASH = '68bcb6f3e4b1beab26d55a7ac86fac0168aff31419aa2315eb21998fe8ab8dd2'
_text = None


def configure(route_path):
    global _text
    data = Path(route_path).read_bytes()
    if sha256(data).hexdigest() != ROUTE_HASH:
        raise ValueError("Unexpected GRouteData.v digest.")
    _text = data.decode('utf-8')


def source():
    assert _text is not None
    return _text


def ops():
    """The joined checker also reconstructs the plan text from these tuples."""
    plans = re.findall(
        r'Definition pass(\d+) : plan := Plan\s*\(([\s\S]*?)\)\s*\n\s*(.+?)\.\n',
        source()
    )
    assert len(plans) == 481
    for i, steps, config in plans:
        seq = re.findall(r'ov \d+|op1 \d+|ow|oz', steps)
        match = re.search(r'Recur \[(.*?)\] (\d+) \((\d+)\)%Z \((\d+)\)%Z', config)
        rec = None
        if match:
            shifts, idx, stop, stride = match.groups()
            ds = [int(x) for x in re.findall(r'-?\d+', shifts)]
            rec = ds, int(idx), int(stop), int(stride)
        else:
            assert 'None' in config
        glue = [(q, int(n)) for q, n in re.findall(r'(shift|kill|make) \(?(-?\d+)', config)]
        yield int(i), seq, rec, glue


def single(state, fn):
    h, z, j, a, b = state
    if fn == 'ow':
        assert h == 0 and a
        p, d = a
        return fresh(2*p+d), z, j-1, b, None
    if fn == 'oz':
        assert h % 2 and z and a
        p, d = a
        return fresh(2*p+d)-1, False, j-1, (j-1, 6), (j-1, 4)
    act, x = fn.split()
    x = int(x)
    if act == 'ov':
        assert h > 0 and h % 2 == 0
        return h+x-2, not z, j+(not z), a, b
    assert act == 'op1' and h % 2 and not z
    return h+x-1, z, j, (b[0], 6) if b else None, (j, 4)


def applyall(state, seq):
    for step in seq:
        state = op(state, step)
    return state


def repeat(st, s, n):
    """Evaluate a regular or reset block using its last two visits."""
    h, z, j, a, b = st
    assert n >= 1
    if n == 1:
        return applyall(st, s)
    assert 'ow' not in s
    visits = []
    k = 0
    if 'oz' in s:
        assert not z and h % 2 == 0 and h >= 4
        i = 0
        while i < len(s):
            if s[i:i+2] == ['ov 2', 'ov 2']:
                k += 1
                i += 2
            else:
                assert s[i:i+4] == ['ov 1', 'oz', 'op1 1', 'op1 0']
                visits.append(k)
                i += 4
        assert len(visits) >= 2 and a
        v = j + (n-1)*k
        last = v + visits[-1]
        pen = v + visits[-2]
        return fresh(2*pen+6)-2, False, j+n*k, (last, 6), (last, 4)

    # Bound all visits by the two endpoints of the arithmetic progression.
    delta = guard = 0
    flag = z
    parity = h % 2
    for action in s:
        fn, v = action.split()
        v = int(v)
        if fn == 'ov':
            assert (parity+delta) % 2 == 0
            guard = max(guard, 2-delta)
            k += int(not flag)
            flag = not flag
            delta += v-2
        else:
            assert fn == 'op1' and (parity+delta) % 2 == 1 and not flag
            guard = max(guard, 1-delta)
            visits.append(k)
            delta += v-1
    assert z == flag and delta % 2 == 0
    assert min(h, h+(n-1)*delta) >= guard
    if visits:
        last = j + (n-1)*k + visits[-1]
        pen = j + (n-1)*k + visits[-2] if len(visits) > 1 else j + (n-2)*k + visits[0]
        a, b = (pen, 6), (last, 4)
    return h+n*delta, z, j+n*k, a, b


def evallog():
    """Evaluate the opening. The joined driver supplies its own checked version."""
    state = (fresh(10), False, 3, None, None)
    counts = []
    for i, seq, rec, glue in ops():
        n = 1
        if rec:
            ds, reg, stop, stride = rec
            n, r = divmod(([state[0]]+counts)[reg] - stop, stride)
            assert n >= 2 and r == 0
            counts = [x+n*d for x, d in zip(counts, ds, strict=True)]
        state = runmany(state, seq, n)
        assert min(counts, default=0) >= 0 and state[0] >= 0
        old = iter(counts)
        counts = []
        for name, arg in glue:
            if name == 'make':
                counts.append(arg)
            elif name == 'shift':
                counts.append(next(old) + arg)
            else:
                assert name == 'kill' and next(old) == arg
        assert next(old, None) is None and min(counts, default=0) >= 0
    return state, counts


op = single
runmany = repeat
