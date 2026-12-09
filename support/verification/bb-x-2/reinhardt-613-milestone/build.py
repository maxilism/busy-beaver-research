#!/usr/bin/env python3
# maxilism | CC BY 4.0
"""Archival rebuild script for the 613-state choiceless ZF(j) + Reinhardt TM.

Reconstructs `table.json` and `build.json` from the bundled `reinhardt-4266.blc`
source and pinned 961-symbol reader, using an external Radix-v5P-Lean writer and
quotient-packing directory (`--writer-dir` or `WRITER_DIR`) plus a local C99
compiler (`CC`). Fails if the rebuilt bytes differ from the sealed files.
"""
from __future__ import annotations

import argparse
from collections import deque
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

if not __debug__:
    raise RuntimeError("Run without -O")

HERE = Path(__file__).resolve().parent
FROZEN = HERE / "reinhardt-4266.blc"
SOURCE_HASH = "615e8b9cdecc3779ff70985b42f69c5a003183a00c3984ce03722491771669bd"
READER_ARCHIVE_SHA256 = "6d62482bcc81613c283002cbb5b7c5f5e16d6f407d254a3b8fc4ecc3eca37886"

# Clean-room exact 8-cell block-memoized boot tracer recording used arms.
TRACE_C99_SRC = r"""
/* maxilism | CC BY 4.0 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct { int write, direction, next; } Arm;
typedef struct { uint32_t steps; int next, displacement, cursor; unsigned char out; } Macro;

int main(void) {
    int states;
    if (scanf("%d", &states) != 1 || states < 1 || states > 10000) return 2;
    Arm (*machine)[2] = calloc((size_t)states, sizeof(*machine));
    unsigned char (*used)[2] = calloc((size_t)states, sizeof(*used));
    if (!machine || !used) return 2;
    for (int q = 0; q < states; ++q) {
        for (int s = 0; s < 2; ++s) {
            Arm *arm = &machine[q][s];
            if (scanf("%d%d%d", &arm->write, &arm->direction, &arm->next) != 3) return 2;
        }
    }
    enum { block_count = 131072 };
    unsigned char *tape = calloc(block_count, 1);
    Macro *cache = calloc((size_t)states * 512u, sizeof(*cache));
    if (!tape || !cache) return 2;
    int q = 0, block = block_count / 2, side = 0, final_head = -1;
    uint64_t moves = 0;
    while (q >= 0 && moves < UINT64_C(50000000000)) {
        if (q >= states || block <= 0 || block >= block_count - 1) return 3;
        Macro *m = &cache[(q * 2 + side) * 256 + tape[block]];
        if (!m->steps) {
            int h = side ? 7 : 0, current = q;
            unsigned char word = tape[block];
            do {
                int s = (word >> h) & 1;
                Arm a = machine[current][s];
                if (a.next == -99 || (a.direction != 1 && a.direction != -1)) return 4;
                used[current][s] = 1;
                word = (unsigned char)((word & ~(1u << h)) | ((unsigned)a.write << h));
                h += a.direction;
                current = a.next;
                if (++m->steps > 1000000u) return 5;
            } while (current >= 0 && h >= 0 && h < 8);
            m->out = word;
            m->next = current;
            m->cursor = h;
            m->displacement = h < 0 ? -1 : (h >= 8);
        }
        tape[block] = m->out;
        final_head = 8 * block + m->cursor;
        q = m->next;
        moves += m->steps;
        block += m->displacement;
        side = m->displacement < 0;
    }
    if (q != -2 || final_head < 0) return 6;
    int c;
    do { c = getchar(); } while (c == ' ' || c == '\n' || c == '\r' || c == '\t');
    int n = 0;
    for (int i = 0; i < block_count * 8; ++i) {
        int want = 0;
        if (i >= final_head && (c == '0' || c == '1')) {
            want = c - '0';
            ++n;
            c = getchar();
        }
        if (want != ((tape[i / 8] >> (i % 8)) & 1)) {
            fprintf(stderr, "tape mismatch at cell %d\n", i);
            return 7;
        }
    }
    if (!n || c == '0' || c == '1') return 8;
    printf("%" PRIu64 " %d\n", moves, n);
    for (int i = 0; i < states; ++i) {
        printf("%u", (unsigned)(used[i][0] + 2 * used[i][1]));
    }
    puts("");
    free(cache);
    free(tape);
    free(used);
    free(machine);
    return 0;
}
"""


def load_verifier():
    spec = importlib.util.spec_from_file_location("reinhardt_verify", HERE / "verify.py")
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def assemble(boot, entry: int, receiver):
    """Renumber writer states breadth-first from the true entry; pad unused arms to state 0."""
    order = [entry]
    new = {entry: 0}
    queue = deque([entry])
    while queue:
        for arm in boot[queue.popleft()]:
            if arm is not None and arm[2] >= 0 and arm[2] not in new:
                new[arm[2]] = len(order)
                order.append(arm[2])
                queue.append(arm[2])
    offset = len(order)
    table = []
    for old in order:
        row = []
        for arm in boot[old]:
            if arm is None:
                row.append([0, "R", 0])
            else:
                bit, direction, nxt = arm
                assert nxt == -2 or nxt in new
                row.append([
                    int(bit),
                    "R" if direction == 1 else "L",
                    offset + 6 if nxt == -2 else new[nxt],
                ])
        table.append(row)
    table.extend(
        [[w, d, "Z" if q == "Z" else offset + q] for w, d, q in row]
        for row in receiver
    )
    return table


def compile_tracer(tmpdir: Path) -> Path:
    cc = os.environ.get("CC") or shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
    if not cc:
        raise RuntimeError("No C99 compiler found (set CC or install cc/gcc/clang)")
    src = tmpdir / "trace.c"
    exe = tmpdir / "trace"
    src.write_text(TRACE_C99_SRC, encoding="ascii")
    subprocess.run(
        [cc, "-O3", "-std=c99", "-Wall", "-Wextra", "-Werror", str(src), "-o", str(exe)],
        check=True,
    )
    return exe


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(
        description="Archival rebuild script for the 613-state choiceless Reinhardt TM."
    )
    parser.add_argument(
        "--writer-dir",
        type=Path,
        default=Path(os.environ["WRITER_DIR"]) if "WRITER_DIR" in os.environ else None,
        help="Directory providing radix_v5p_lean.py, radix_v5p_superlean.py, and quotient_v3.so.",
    )
    args = parser.parse_args(argv)
    if args.writer_dir is None or not args.writer_dir.is_dir():
        raise RuntimeError(
            "Archival rebuild requires --writer-dir (or WRITER_DIR) pointing to the "
            "Radix-v5P-Lean writer and quotient-packer toolchain. To verify the sealed "
            "machine offline without the writer toolchain, run `python3 -IB verify.py`."
        )

    v = load_verifier()
    sys.path.insert(0, str(args.writer_dir.resolve()))
    import radix_v5p_lean as radix  # type: ignore[import-not-found]
    from radix_v5p_superlean import PackerV2  # type: ignore[import-not-found]

    data = FROZEN.read_bytes()
    assert digest(data) == SOURCE_HASH and len(data) == 4266
    source = v.parse_bits(data.decode("ascii"))
    assert v.encode_blc(source).encode("ascii") == data

    y_db = v.compile_lam(r"\f. (\x. x x) (\x. f (x x))")[0]
    walk_db = v.compile_lam(r"\w n. n w (\x. x)")[0]
    observer = ("a", y_db, walk_db)
    term = ("a", observer, source)
    framed = ("l", ("l", term))
    assert v.wrap_dummy(term, 2) == framed
    pay = v.encode_p3(framed, 0) + "00000"
    reader = v.READER_961

    _, meta = radix.build_radix_v5p_lean(
        payload_bits=pay,
        reader_bits=reader,
        W=460,
        b=9,
        k_trim=1,
        short_bit="1",
        prefix_size=2,
        reader_pad=1,
        w1_first=False,
        share_if=True,
        sl_mode=0,
        ew1_mode="lin",
        use_if18_q5=True,
        packer=lambda raw_tbl, **kwargs: (raw_tbl, list(range(len(raw_tbl)))),
    )
    raw = meta["raw_table"]
    want = meta["want_2bit"]
    word = "1" + reader + "".join("10100" if b == "1" else "0" for b in pay)
    assert want == "".join("1" + b for b in word)

    with tempfile.TemporaryDirectory(prefix="reinhardt613_build_") as temp:
        tracer = compile_tracer(Path(temp))
        print("Replaying the raw writer", flush=True)
        stats, masks = radix.trace_boot(raw, want, tracer)
        assert len(masks) == len(raw)
        moves, cells = map(int, stats.split())
        assert cells == len(want)
        masked = [
            [arm if mask & (1 << i) else None for i, arm in enumerate(row)]
            for row, mask in zip(raw, masks)
        ]
        packer = PackerV2(args.writer_dir / "quotient_v3.so", "compact_v3")
        boot, mapping = packer(masked, restarts=64)
        print(f"Raw boot {moves:,} moves. Packed {len(boot)} writer states.", flush=True)

    bit, direction, entry = boot[mapping[0]][0]
    assert (bit, direction) == (0, 1) and entry >= 0
    table = assemble(boot, entry, v.RECEIVER_FULL_TABLE)
    nboot = len(table) - 51
    assert table[0][0] == [1, "R", 1]
    v.check_receiver(table, nboot)
    assert sum(q == "Z" for row in table for _, _, q in row) == 1

    blob = (json.dumps(table, separators=(",", ":")) + "\n").encode("ascii")
    result = {
        "states": len(table),
        "writer_states": nboot,
        "evaluator_states": 51,
        "table_file_sha256": digest(blob),
        "rows_compact_sha256": digest(blob[:-1]),
        "source_sha256": SOURCE_HASH,
        "reader_sha256": digest(reader.encode("ascii")),
        "packet_bits": len(pay),
        "handoff_cells": cells,
        "handoff_sha256": digest(want.encode("ascii")),
        "raw_writer_moves": moves,
        "packed_writer_moves": moves - 1,
        "raw_writer_states": len(raw),
        "raw_states_visited": sum(bool(m) for m in masks),
        "source_archive_sha256": READER_ARCHIVE_SHA256,
        "start_on_zero": table[0][0],
    }
    for name, payload in (
        ("table.json", blob),
        ("build.json", (json.dumps(result, indent=2) + "\n").encode("ascii")),
    ):
        path = HERE / name
        if path.exists():
            assert path.read_bytes() == payload, f"Rebuild mismatch for {name}"
        else:
            path.write_bytes(payload)
    print(json.dumps(result, indent=2), flush=True)


if __name__ == "__main__":
    main()
