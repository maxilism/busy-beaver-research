# maxilism | CC BY 4.0
"""Assemble the 697-position radix writer, certified row quotient, and receiver."""


def assemble(grammar, recipe, receiver):
    prefix = grammar["payload_prefix"]
    chunks = [*grammar["payload_chunks"], None, *grammar["reader_chunks"]]
    width = grammar["writer_width"]
    assert (width, grammar["chunk_width"], grammar["radix_digit_bits"], prefix) == (697, 11, 9, '1110')
    assert len(chunks) + 3 == width and all(c is None or len(c) == 11 for c in chunks)
    controls = dict(recipe["controls"])
    for i in range(width):
        zero = None
        following = chunks[i - 1] if 1 <= i < len(chunks) + 1 else None
        one = [1 if following is None else int(following[10]), "R", f"P_{i + 1}"]
        if 2 <= i < 2 + len(chunks):
            c = chunks[i - 2]
            zero = [0, "R", "MK_W"] if c is None else [1 - int(c[9]), "R", f"P_{511 - int(c[:9], 2)}"]
        if i == width - 1:
            zero = [0, "L", "FIN_0"]
            one = [0, "R", "GO_WR_I"]
        controls[f"P_{i}"] = [zero, one]
    mapping = recipe["working_state_map"]
    assert set(controls) == set(mapping) and len(controls) == 856
    assert mapping[recipe["start"]] == 0 and set(mapping.values()) == set(range(823))
    rows = [[None, None] for _ in range(823)]
    for name, row in controls.items():
        for bit, arm in enumerate(row):
            if arm is None:
                continue
            w, d, t = arm
            target = 829 if t == "ENTRY" else mapping[t]
            out = [w, d, target]
            old = rows[mapping[name]][bit]
            assert old is None or old == out, (name, bit, old, out)
            rows[mapping[name]][bit] = out
    rows = [[arm or [0, "R", "Z"] for arm in row] for row in rows]
    rows.extend([[[w, d, "Z" if t == "Z" else 823 + t] for w, d, t in r] for r in receiver["full_table"]])
    return rows
