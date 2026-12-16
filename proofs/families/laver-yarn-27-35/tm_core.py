"""Core TM representation, Laver reference, tamper-resistant writer/direction/gauge verification."""
if not __debug__:
    raise RuntimeError("tm_core.py must not be run with -O (assertions are load-bearing)")

from collections import deque
from functools import reduce
from operator import or_
from pathlib import Path
import gzip
import hashlib
import json
import re

HALT = -1


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def parse_table_bytes(data: bytes):
    lines = data.decode("ascii").splitlines()
    assert lines and data.endswith(b"\n"), "table must be non-empty and newline-terminated"
    rows = []
    alphabet = None
    n = len(lines)
    for i, line in enumerate(lines, 1):
        fields = line.split(" ")
        if alphabet is None:
            alphabet = len(fields) - 1
            assert 2 <= alphabet <= 4, f"unsupported alphabet {alphabet}"
        assert len(fields) == alphabet + 1 and fields[0] == str(i), f"bad row {i}"
        row = []
        for f in fields[1:]:
            m = re.fullmatch(r"([0-3])([LR])(0|[1-9][0-9]*)", f)
            assert m is not None, f"bad instruction {f}"
            w, d, dest = int(m.group(1)), (1 if m.group(2) == "R" else -1), int(m.group(3))
            assert 0 <= w < alphabet and 0 <= dest <= n, f"OOB instruction {f}"
            row.append((w, d, dest - 1))
        rows.append(row)
    return rows, alphabet


def serialize_table(rows) -> str:
    out = []
    for i, row in enumerate(rows, 1):
        arms = [f"{w}{'R' if d > 0 else 'L'}{t + 1}" for w, d, t in row]
        out.append(" ".join([str(i)] + arms))
    return "\n".join(out) + "\n"


def freeze_named(trans_dict, start: str, alphabet: int, halt_name: str = "HALT"):
    """BFS-number a named sparse transition dict {(q, sym): (w, d_int, dst)}."""
    order = [start]
    seen = {start}
    idx = 0
    while idx < len(order):
        q = order[idx]
        idx += 1
        for a in range(alphabet):
            arm = trans_dict.get((q, a))
            if arm is not None:
                v = arm[2]
                if v != halt_name and v not in seen:
                    seen.add(v)
                    order.append(v)
    labels = {q: i + 1 for i, q in enumerate(order)}
    labels[halt_name] = 0
    rows = []
    masks = []
    halt_arms = []
    for q in order:
        row = []
        mask = 0
        for a in range(alphabet):
            arm = trans_dict.get((q, a))
            if arm is not None:
                mask |= 1 << a
                w, d, v = arm
                dest = labels[v] - 1
                row.append((w, d, dest))
                if dest == HALT:
                    halt_arms.append((labels[q] - 1, a))
            else:
                row.append((0, 1, HALT))
        rows.append(row)
        masks.append(mask)
    return rows, masks, labels, halt_arms


def derive_source_masks(rows, halt_arms):
    """Independently derive active source masks from raw table + designated halt arms."""
    halt_set = set(halt_arms)
    masks = []
    for q, row in enumerate(rows):
        m = 0
        for a, (w, d, t) in enumerate(row):
            if t != HALT or (q, a) in halt_set:
                m |= 1 << a
            else:
                assert (w, d, t) in ((0, 1, HALT), (a, 1, HALT)), (
                    f"non-padding dead arm at {(q + 1, a)}: {(w, d, t)}"
                )
        masks.append(m)
    assert all(masks) and (masks[0] & 1), "source must cover start arm (1,0) and have no empty states"
    return masks


def sim_run(rows, state=0, head=0, tape=None, max_steps=1_000_000, live_masks=None):
    """Run literal 1-step TM simulation. Returns (halted, steps, state, head, tape)."""
    tape = {} if tape is None else dict(tape)
    for step in range(max_steps):
        if state == HALT:
            return True, step, state, head, tape
        sym = tape.get(head, 0)
        if live_masks is not None:
            if not (live_masks[state] >> sym) & 1:
                raise AssertionError(f"hit undeclared arm ({state + 1}, {sym}) at step {step}")
        w, d, state = rows[state][sym]
        if w:
            tape[head] = w
        else:
            tape.pop(head, None)
        head += d
    return (state == HALT), max_steps, state, head, tape


def forward_laver(W: int):
    """Compute ordinary Laver table on {1..W} (W = residue 0) by backward row induction."""
    tbl = [[0] * (W + 1) for _ in range(W + 1)]
    for b in range(1, W + 1):
        tbl[W][b] = b
    for a in range(W - 1, 0, -1):
        tbl[a][1] = a + 1
        for b in range(2, W + 1):
            prev = tbl[a][b - 1]
            tbl[a][b] = tbl[prev][a + 1] if prev != W else a + 1
    return tbl


def qi_F1_trace(n: int, max_W: int = 256):
    """Compute Qi's F_1(n) trace of (i, y, z_hit) for small n."""
    i, y = 1, n
    trace = []
    tables = {}
    while y > 0:
        b = 1 << y
        z = y + 1
        while True:
            W = 1 << z
            assert W <= max_W, f"W={W} exceeds max_W={max_W}"
            if W not in tables:
                tables[W] = forward_laver(W)
            tbl = tables[W]
            w = 1
            for _ in range(i - 1):
                w = tbl[1][w]
            val = tbl[w][b]
            if val != W:
                trace.append((i, y, z, W, b, W - val))
                i += 1
                y = z - 2
                break
            z += 1
    return i, trace


def halfline_exits(src, domain, side):
    """First exits toward `side` (-1 or +1) plus HALT if machine can halt before exiting."""
    outcomes = [[set() for _ in row] for row in src]
    while True:
        changed = False
        for q, row in enumerate(src):
            for b, (w, d, t) in enumerate(row):
                if not (domain[q] >> b) & 1:
                    continue
                paths = set()
                if t == HALT or d == side:
                    paths.add(t)
                else:
                    for r in set().union(*outcomes[t]):
                        if r == HALT:
                            paths.add(HALT)
                        else:
                            paths.update(outcomes[r][w])
                if not paths <= outcomes[q][b]:
                    outcomes[q][b].update(paths)
                    changed = True
        if not changed:
            return [set().union(*row) for row in outcomes]


def arrivals_closure(src, domain):
    """Exact first-return + virgin-frontier closure keeping arrival direction & terminal writers."""
    alphabet = len(src[0])
    virgin = len(src) * alphabet
    readers = [[set() for _ in row] for row in src]
    readers[0][0].add((virgin, 0))
    persists = {virgin}
    exits = {side: halfline_exits(src, domain, side) for side in (-1, 1)}
    for q, row in enumerate(src):
        for b, (w, d, t) in enumerate(row):
            if not (domain[q] >> b) & 1:
                continue
            idx = q * alphabet + b
            rets = {HALT} if t == HALT else exits[-d][t]
            if HALT in rets:
                persists.add(idx)
            for r in rets - {HALT}:
                readers[r][w].add((idx, -d))
    for side in (-1, 1):
        pending = [(0, 0)]
        seen = set()
        while pending:
            q, b = pending.pop()
            if (q, b) in seen or not (domain[q] >> b) & 1:
                continue
            seen.add((q, b))
            w, d, t = src[q][b]
            if t == HALT:
                continue
            if d == side:
                readers[t][0].add((virgin, side))
                pending.append((t, 0))
            else:
                for r in exits[side][t] - {HALT}:
                    pending.append((r, w))
    return readers, persists


def directional_lift(src, domain, halt_arms):
    """Split states whose incoming directions strictly narrow possible read symbols."""
    readers, _ = arrivals_closure(src, domain)
    alphabet = len(src[0])
    # Compute allowed read mask per (state, dir)
    dir_masks = []
    split_states = set()
    for q in range(len(src)):
        m_left = 0   # arrived moving L (d=-1)
        m_right = 0  # arrived moving R (d=+1)
        m_init = 0   # initial (d=0)
        for b in range(alphabet):
            if not (domain[q] >> b) & 1:
                continue
            for _, d in readers[q][b]:
                if d == -1:
                    m_left |= 1 << b
                elif d == 1:
                    m_right |= 1 << b
                else:
                    m_init |= 1 << b
        dir_masks.append({-1: m_left, 1: m_right, 0: m_init})
        if m_left and m_right and (m_left != m_right) and not m_init:
            split_states.add(q)
    tags = [(0, 0)]
    lookup = {(0, 0): 0}
    lifted_rows = []
    lifted_masks = []
    lifted_halts = []
    halt_set = set(halt_arms)
    i = 0
    while i < len(tags):
        q, side = tags[i]
        i += 1
        mask = domain[q] & (dir_masks[q][side] if side else (dir_masks[q][-1] | dir_masks[q][1] | dir_masks[q][0]))
        lifted_masks.append(mask)
        row = []
        for b, (w, d, t) in enumerate(src[q]):
            if not (mask >> b) & 1:
                row.append((0, 1, HALT))
                continue
            if t == HALT:
                assert (q, b) in halt_set
                lifted_halts.append((len(lifted_rows), b))
                row.append((w, d, HALT))
            else:
                key = (t, d if t in split_states else 0)
                if key not in lookup:
                    lookup[key] = len(tags)
                    tags.append(key)
                row.append((w, d, lookup[key]))
        lifted_rows.append(row)
    return tags, lifted_rows, lifted_masks, lifted_halts


def verify_writer_certificate(src_bytes: bytes, tgt_bytes: bytes, cert: dict, halt_arms, lifted_bytes=None):
    """Tamper-resistant verifier for writer-coloring (+ optional directional lift) certificates."""
    src_rows, sw = parse_table_bytes(src_bytes)
    tgt_rows, K = parse_table_bytes(tgt_bytes)
    assert sha256_bytes(src_bytes) == cert["source_sha256"], "source sha mismatch"
    assert sha256_bytes(tgt_bytes) == cert["target_sha256"], "target sha mismatch"
    assert K == cert["alphabet"] and len(tgt_rows) == cert["states"]

    base_masks = derive_source_masks(src_rows, halt_arms)
    if cert.get("lifted"):
        assert lifted_bytes is not None
        assert sha256_bytes(lifted_bytes) == cert["lifted_sha256"]
        work_rows, ww = parse_table_bytes(lifted_bytes)
        assert ww == sw
        tags = [tuple(x) for x in cert["lift_tags"]]
        assert tags[0] == (0, 0) and len(tags) == len(work_rows)
        # Re-derive base directional arrivals to authenticate lift!
        base_readers, _ = arrivals_closure(src_rows, base_masks)
        work_masks = []
        for li, (q, side) in enumerate(tags):
            # Verify all arrival directions allowed on base
            allowed_b = 0
            for b in range(sw):
                if not (base_masks[q] >> b) & 1:
                    continue
                dirs = {d for _, d in base_readers[q][b]}
                if (side == 0 and dirs) or (side != 0 and side in dirs):
                    allowed_b |= 1 << b
            # Also ensure declared lifted mask covers all reachable reads of this tag
            lm = 0
            for b, (w, d, t) in enumerate(work_rows[li]):
                sb, sd, st = src_rows[q][b]
                if t != HALT or (q, b) in set(halt_arms):
                    lm |= 1 << b
                    assert (w, d) == (sb, sd), f"lift mismatch {(li, b)}"
                    if st == HALT:
                        assert t == HALT
                    else:
                        assert t != HALT and tags[t][0] == st and tags[t][1] in (0, d)
            assert (allowed_b & ~lm) == 0, f"lift omits reachable read at tag {(li, q, side)}"
            work_masks.append(lm)
        assert cert["source_masks"] == work_masks, "TAMPER: lifted source_masks mismatch"
    else:
        work_rows = src_rows
        work_masks = base_masks
        assert cert["source_masks"] == work_masks, "TAMPER: source_masks mismatch"

    # Re-derive arrivals and persistent writers independently on work_rows!
    readers, persists = arrivals_closure(work_rows, work_masks)
    n = len(work_rows)
    blank = n * sw
    writes = cert["writes"]
    decode = cert["decode"]
    mapping = cert["mapping"]
    assert len(writes) == blank + 1 and writes[blank] == 0
    assert decode == list(range(K))
    assert len(mapping) == n and mapping[0] == 0 and max(mapping) == len(tgt_rows) - 1

    # Check terminal persistence decoding == identity for logical writes!
    for w_arm in persists:
        logical_sym = 0 if w_arm == blank else work_rows[w_arm // sw][w_arm % sw][0]
        assert decode[writes[w_arm]] == logical_sym, f"terminal writer {w_arm} bad decode"

    # Verify every live (q, b) and every possible incoming writer color!
    obligations = 0
    derived_phys_masks = []
    for q in range(n):
        seen_phys_action = {}
        pm = 0
        for b in range(sw):
            if not (work_masks[q] >> b) & 1:
                continue
            w, d, t = work_rows[q][b]
            w_phys = writes[q * sw + b]
            t_phys = HALT if t == HALT else mapping[t]
            action = (w_phys, d, t_phys)
            phys_reads = {writes[wr] for wr, _ in readers[q][b]}
            if not phys_reads:
                raise ValueError(f"Empty physical reader set at ({q + 1}, {b})")
            for a in phys_reads:
                if a in seen_phys_action:
                    assert seen_phys_action[a] == action, (
                        f"read color collision at state {q + 1} phys sym {a}: "
                        f"{seen_phys_action[a]} vs {action}"
                    )
                else:
                    seen_phys_action[a] = action
                pm |= 1 << a
                assert tgt_rows[mapping[q]][a] == action, (
                    f"transition mismatch at src {(q + 1, b)} phys {(mapping[q] + 1, a)}"
                )
                obligations += 1
        derived_phys_masks.append(pm)
    if "physical_masks" in cert:
        assert cert["physical_masks"] == derived_phys_masks, "TAMPER: physical_masks mismatch"
    return obligations, len(persists) - 1


def verify_xor_gauge_certificate(src_bytes: bytes, tgt_bytes: bytes, cert: dict, halt_arms):
    """Tamper-resistant verifier for binary XOR-gauge certificates."""
    src_rows, sw = parse_table_bytes(src_bytes)
    tgt_rows, K = parse_table_bytes(tgt_bytes)
    assert sw == 2 and K == 2
    assert sha256_bytes(src_bytes) == cert["source_sha256"]
    assert sha256_bytes(tgt_bytes) == cert["target_sha256"]
    assert len(tgt_rows) == cert["states"]

    masks = derive_source_masks(src_rows, halt_arms)
    assert cert["source_masks"] == masks, "TAMPER: binary source_masks mismatch"

    mapping = cert["mapping"]
    offsets = [set(o) for o in cert["offsets"]]
    assert len(mapping) == len(src_rows) and len(offsets) == len(src_rows)
    assert mapping[0] == 0 and offsets[0] == set(), "start state must have empty gauge and map to 0"

    checked = 0
    for q, row in enumerate(src_rows):
        before = offsets[q]
        for b, (w, d, t) in enumerate(row):
            if not (masks[q] >> b) & 1:
                continue
            after_raw = set() if t == HALT else offsets[t]
            after = {d + k for k in after_raw}
            assert (before - {0}) == (after - {0}), f"off-head gauge mismatch at {(q + 1, b)}"
            rb = b ^ (0 in before)
            wb = w ^ (0 in after)
            td = HALT if t == HALT else mapping[t]
            assert tgt_rows[mapping[q]][rb] == (wb, d, td), (
                f"binary transition mismatch at src {(q + 1, b)} -> phys {(mapping[q] + 1, rb)}"
            )
            checked += 1
    return checked


def test_tamper_rejection(src_bytes: bytes, cert: dict, halt_arms, mode="writer", lifted_bytes=None):
    """Construct zeroed-mask 1-state garbage cert and confirm verifier rejects it."""
    K = cert["alphabet"]
    garbage = ("1 " + " ".join(["0R0"] * K) + "\n").encode("ascii")
    bad = dict(cert)
    bad["states"] = 1
    bad["target_sha256"] = sha256_bytes(garbage)
    bad["source_masks"] = [0] * len(cert["source_masks"])
    bad["mapping"] = [0] * len(cert["mapping"])
    if mode == "xor":
        bad["offsets"] = [[] for _ in cert["offsets"]]
    try:
        if mode == "writer":
            verify_writer_certificate(src_bytes, garbage, bad, halt_arms, lifted_bytes=lifted_bytes)
        else:
            verify_xor_gauge_certificate(src_bytes, garbage, bad, halt_arms)
    except AssertionError:
        return True
    raise RuntimeError("SECURITY FAILURE: verifier accepted zeroed-mask 1-state garbage!")
