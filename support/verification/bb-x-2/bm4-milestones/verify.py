#!/usr/bin/env python3
# maxilism | CC BY 4.0
"""Verify six BM4 state-count milestones."""

from __future__ import annotations

import argparse
import hashlib
import json
import random
import re
import shutil
import subprocess
import sys
import tempfile
from collections import defaultdict
from itertools import groupby
from pathlib import Path

HERE = Path(__file__).resolve().parent
LABELS_SINGLE = "ABCDEFGHIJKLMNOPQRSTUVWXYabcdefghijklmnopqrstuvwxyz"
ALLOWED_AXIOMS = {"propext"}
MILESTONES = {
    "BM4-67-x7": (67, 7, "eaa2f8272a9a3951157196d525b3d365b6baed39ff056dd3cff86cb4a3d16d0d"),
    "BM4-68-x13": (68, 13, "dbbd6dc059135dda2dc00aa250f35edaf84f252628e6278a3496a48a9029a7b6"),
    "BM4-69-x14": (69, 14, "f537343255588a9516afb0a7b50ac554ff5f6bf6370ce1e853e49edf2e06bbd0"),
    "BM4-70-x15": (70, 15, "0b6fc073d4dc7aa04da134de2c53dc81317741e785b909cbeb02ef75cc94aa30"),
    "BM4-83-x1e15": (83, 10**15, "b3d0f28a2cd8d7e1e1946c41b6ed67a2e46d07dcf180fe3f3fb0726f04a3b8b4"),
    "BM4-86-x1e600": (86, 10**600, "ce3bd5ad57a004280535e05596ddd385fc5c415d5697ddce00143010e5c21eea"),
}


C99_REPLAY_SRC = r"""/* maxilism | CC BY 4.0 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define TAPE_SZ (1 << 22)
#define MID     (TAPE_SZ / 2)

static uint8_t tape[TAPE_SZ];

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "--cuts") == 0) {
        FILE *fp = stdin;
        int Q, nf, mirrored, nf_shared, n_cuts;
        if (fscanf(fp, "%d %d %d %d %d", &Q, &nf, &mirrored, &nf_shared, &n_cuts) != 5) return 2;
        int W[256][2], D[256][2], N[256][2];
        for (int i = 0; i < Q; i++)
            for (int b = 0; b < 2; b++)
                if (fscanf(fp, "%d %d %d", &W[i][b], &D[i][b], &N[i][b]) != 3) return 2;
        for (int ci = 0; ci < n_cuts; ci++) {
            int nws;
            if (fscanf(fp, "%d", &nws) != 1) return 2;
            static int in_ws[4096];
            for (int i = 0; i < nws; i++) if (fscanf(fp, "%d", &in_ws[i]) != 1) return 2;
            int min1 = MID, max1 = MID - 1;
            int p = MID;
            if (mirrored) {
                for (int i = nws - 1; i >= 0; i--) {
                    for (int k = 0; k < in_ws[i]; k++) tape[p++] = 1;
                    p++;
                }
            } else {
                for (int i = 0; i < nws; i++) {
                    for (int k = 0; k < in_ws[i]; k++) tape[p++] = 1;
                    p++;
                }
            }
            if (nws > 0) { max1 = p - 2; }
            int h = (nws == 0) ? MID : (mirrored ? max1 : min1);
            int q = nf;
            int ok = 0;
            for (long long step = 1; step <= 80000000LL; step++) {
                int b = tape[h];
                if (W[q][b] < 0) return 3;
                int w = W[q][b], d = D[q][b], nxt = N[q][b];
                tape[h] = (uint8_t)w;
                if (w) { if (h < min1) min1 = h; if (h > max1) max1 = h; }
                h += d;
                if (h <= 4 || h >= TAPE_SZ - 4) return 4;
                q = nxt;
                if (q == -1) {
                    while (min1 <= max1 && !tape[min1]) min1++;
                    while (max1 >= min1 && !tape[max1]) max1--;
                    printf("HALT %d\n", (min1 > max1) ? 0 : 1);
                    ok = 1;
                    break;
                }
                if (q == nf) {
                    while (min1 <= max1 && !tape[min1]) min1++;
                    while (max1 >= min1 && !tape[max1]) max1--;
                    int edge_ok = (min1 > max1) ? 1 : (mirrored ? (h == max1) : (h == min1));
                    if (nf_shared && !edge_ok) continue;
                    static int ows[200000];
                    int nows = 0, bad_gap = 0, cur = 0, zrun = 0;
                    for (int x = min1; x <= max1; x++) {
                        if (tape[x]) { if (zrun > 1) bad_gap = 1; zrun = 0; cur++; }
                        else { if (cur > 0) { ows[nows++] = cur; cur = 0; } zrun++; }
                    }
                    if (cur > 0) ows[nows++] = cur;
                    printf("CUT %d %d %d", edge_ok, bad_gap, nows);
                    if (mirrored) { for (int i = nows - 1; i >= 0; i--) printf(" %d", ows[i]); }
                    else { for (int i = 0; i < nows; i++) printf(" %d", ows[i]); }
                    printf("\n");
                    ok = 1;
                    break;
                }
            }
            for (int x = min1; x <= max1; x++) tape[x] = 0;
            if (!ok) return 5;
        }
        return 0;
    }
    FILE *fp = argc > 1 ? fopen(argv[1], "r") : stdin;
    if (!fp) { perror("open"); return 2; }
    int Q, nf, mirrored, max_cuts, nf_shared = 0;
    long long max_steps;
    char hdr[256];
    if (!fgets(hdr, sizeof(hdr), fp)) { fprintf(stderr, "bad header\n"); return 2; }
    int n_hdr = sscanf(hdr, "%d %d %d %d %lld %d", &Q, &nf, &mirrored, &max_cuts, &max_steps, &nf_shared);
    if (n_hdr < 5) { fprintf(stderr, "bad header\n"); return 2; }
    int W[256][2], D[256][2], N[256][2];
    for (int i = 0; i < Q; i++) {
        for (int b = 0; b < 2; b++) {
            if (fscanf(fp, "%d %d %d", &W[i][b], &D[i][b], &N[i][b]) != 3) {
                fprintf(stderr, "bad row %d\n", i); return 2;
            }
        }
    }
    if (fp != stdin) fclose(fp);

    memset(tape, 0, sizeof(tape));
    int q = 0;
    int h = MID;
    int min1 = TAPE_SZ, max1 = -1;
    int cuts = 0;

    for (long long step = 1; step <= max_steps; step++) {
        int b = tape[h];
        if (W[q][b] < 0) {
            fprintf(stderr, "ERROR: hit dead slot (%d, %d) at step %lld\n", q, b, step);
            return 3;
        }
        int w = W[q][b];
        int d = D[q][b];
        int nxt = N[q][b];
        tape[h] = (uint8_t)w;
        if (w) {
            if (h < min1) min1 = h;
            if (h > max1) max1 = h;
        }
        h += d;
        if (h <= 4 || h >= TAPE_SZ - 4) {
            fprintf(stderr, "ERROR: tape overflow at step %lld\n", step);
            return 4;
        }
        q = nxt;
        if (q == -1) {
            printf("HALT %lld\n", step);
            return 0;
        }
        if (q == nf) {
            while (min1 <= max1 && !tape[min1]) min1++;
            while (max1 >= min1 && !tape[max1]) max1--;
            int edge_ok = (min1 > max1) ? 1 : (mirrored ? (h == max1) : (h == min1));
            if (nf_shared && !edge_ok) continue;
            printf("VISIT %d %lld %d", cuts, step, edge_ok);
            if (min1 <= max1) {
                int bad_gap = 0;
                int cur = 0, zrun = 0;
                static int ws[200000];
                int nws = 0;
                for (int p = min1; p <= max1; p++) {
                    if (tape[p]) {
                        if (zrun > 1) bad_gap = 1;
                        zrun = 0;
                        cur++;
                    } else {
                        if (cur > 0) { ws[nws++] = cur; cur = 0; }
                        zrun++;
                    }
                }
                if (cur > 0) ws[nws++] = cur;
                printf(" %d %d", bad_gap, nws);
                if (mirrored) {
                    for (int i = nws - 1; i >= 0; i--) printf(" %d", ws[i]);
                } else {
                    for (int i = 0; i < nws; i++) printf(" %d", ws[i]);
                }
            } else {
                printf(" 0 0");
            }
            printf("\n");
            fflush(stdout);
            cuts++;
            if (cuts > max_cuts) break;
        }
    }
    printf("DONE %d\n", cuts);
    return 0;
}
"""


def state_index(lbl: str) -> int:
    if lbl == "Z":
        return -1
    if lbl.startswith("[") and lbl.endswith("]"):
        return int(lbl[1:-1])
    if len(lbl) == 1 and lbl in LABELS_SINGLE:
        return LABELS_SINGLE.index(lbl)
    raise ValueError(f"Bad state label: {lbl!r}")


def parse_slot(sl: str) -> tuple[int, int]:
    return (state_index(sl[:-1]), int(sl[-1]))


def parse_full_table(raw: list) -> list[tuple[tuple[int, int, int], tuple[int, int, int]]]:
    tbl = []
    for row in raw:
        assert len(row) == 2
        r = []
        for tr in row:
            w, mv, nxt = tr
            assert w in (0, 1) and mv in ("L", "R")
            nq = -1 if nxt == "Z" else int(nxt)
            r.append((int(w), 1 if mv == "R" else -1, nq))
        tbl.append((r[0], r[1]))
    return tbl


def parse_tnf_bracketed(s: str) -> list[tuple[tuple[int, int, int], tuple[int, int, int]]]:
    tok_re = re.compile(r"[01][LR](?:[A-Za-z]|\[[0-9]+\])")
    tbl = []
    for row in s.strip().split("_"):
        toks = tok_re.findall(row)
        assert "".join(toks) == row and len(toks) == 2, f"Bad TNF row: {row!r}"
        r = []
        for tok in toks:
            w = int(tok[0])
            mv = 1 if tok[1] == "R" else -1
            nq = state_index(tok[2:])
            r.append((w, mv, nq))
        tbl.append((r[0], r[1]))
    return tbl


def parse_lean_step_table(lean_path: Path, q_count: int) -> list[tuple[tuple[int, int, int], tuple[int, int, int]]]:
    src = lean_path.read_text(encoding="utf-8")
    pat = re.compile(
        r"^\s*\|\s*(\d+),\s*(false|true)\s*=>\s*some\s*\((false|true),\s*Dir\.(L|R),\s*(none|some\s+(\d+))\)",
        re.MULTILINE,
    )
    entries: dict[tuple[int, int], tuple[int, int, int]] = {}
    for m in pat.finditer(src):
        q = int(m.group(1))
        b = 1 if m.group(2) == "true" else 0
        w = 1 if m.group(3) == "true" else 0
        d = 1 if m.group(4) == "R" else -1
        nq = -1 if m.group(5) == "none" else int(m.group(6))
        entries[(q, b)] = (w, d, nq)
    assert len(entries) == 2 * q_count, f"{lean_path.name}: parsed {len(entries)} slots, expected {2 * q_count}"
    return [(entries[(q, 0)], entries[(q, 1)]) for q in range(q_count)]


# ==================== Independent Reference BM4 ====================
def bm4_parent(mat, col: int, row: int) -> int:
    val = mat[col][row]
    if val == 0:
        return -1
    if row == 0:
        for p in range(col - 1, -1, -1):
            if mat[p][0] < val:
                return p
        return -1
    p = col
    while True:
        p = bm4_parent(mat, p, row - 1)
        if p < 0:
            return -1
        if mat[p][row] < val:
            return p


def bm4_expand(mat, n: int):
    if not mat:
        return []
    r = len(mat[0])
    last = len(mat) - 1
    tip = mat[last]
    lms = -1
    for row in range(r - 1, -1, -1):
        if tip[row] > 0:
            lms = row
            break
    if lms == -1:
        return list(mat[:-1])
    br = bm4_parent(mat, last, lms)
    assert br >= 0
    delta = [tip[row] - mat[br][row] if row < lms else 0 for row in range(r)]
    bad_len = last - br
    asc = [[False] * r for _ in range(bad_len)]
    for i in range(bad_len):
        c = br + i
        for row in range(lms):
            p = c
            while p > br:
                p = bm4_parent(mat, p, row)
            asc[i][row] = (p == br)
    out = list(mat[:-1])
    for k in range(1, n + 1):
        for i in range(bad_len):
            c = br + i
            col = tuple(mat[c][row] + (k * delta[row] if asc[i][row] else 0) for row in range(r))
            out.append(col)
    return out


def bm4_to_parent_forest(mat):
    r = len(mat[0])
    forest = []
    for c in range(len(mat)):
        ps = []
        for row in range(r):
            p = bm4_parent(mat, c, row)
            if p < 0:
                break
            ps.append(p)
        forest.append(tuple(ps))
    return tuple(forest)


def parent_forest_to_bm4(forest, height: int):
    mat = []
    for ps in forest:
        col = [0] * height
        for row, p in enumerate(ps):
            col[row] = mat[p][row] + 1
        mat.append(tuple(col))
    return mat


def projected_step_forest(forest, omit: int = 1):
    if not forest or not forest[-1]:
        return forest[:-1]
    tip = forest[-1]
    row, cut = len(tip) - 1, tip[-1]
    span = len(forest) - 1 - cut
    lift = lambda col: tuple(p + span if p >= cut else p for p in col)
    seam = tip[:row] + forest[cut][row:]
    core = forest[:-1] + (seam,) + tuple(lift(col) for col in forest[cut + 1:-1])
    app = max(0, row - omit)
    return core + ((lift(tip[:app]),) if app else ())


def verify_strict_bm4_descendant(mat, forest_proj) -> None:
    m1 = bm4_expand(mat, 1)
    m2 = bm4_expand(mat, 2)
    f1 = bm4_to_parent_forest(m1)
    assert forest_proj[:len(f1)] == f1
    cur = m2
    target_len = len(forest_proj)
    while len(cur) > target_len:
        cur = bm4_expand(cur, 0)
    assert len(cur) == target_len
    f_cur = bm4_to_parent_forest(cur)
    assert f_cur[:-1] == forest_proj[:-1]
    app = len(forest_proj[-1])
    assert f_cur[-1][:app] == forest_proj[-1]
    steps = 0
    while f_cur != forest_proj:
        steps += 1
        assert steps <= 5000
        prev_tail = cur[-1][app:]
        cur = bm4_expand(cur, 1)
        while len(cur) > target_len:
            cur = bm4_expand(cur, 0)
        assert cur[-1][app:] < prev_tail
        f_cur = bm4_to_parent_forest(cur)


def build_bm4_sample_suite() -> dict[int, list]:
    """Generate 1,250 distinct standard BM4 matrices (250 each for rows r=2..6) and verify projected_step."""
    rng = random.Random(20261207)
    suite: dict[int, list] = {}
    for r in (2, 3, 4, 5, 6):
        seen_mats = set()
        seed_b = [(0,) * r, (1,) * r]
        pool = [tuple(seed_b)]
        for k in range(1, 7):
            mk = bm4_expand(seed_b, k)
            if 2 <= len(mk) <= 8 and any(mk[-1]):
                tmk = tuple(mk)
                seen_mats.add(tmk)
                pool.append(tmk)
        for _ in range(1200):
            mat = list(rng.choice(pool))
            n_exp = rng.choice([0, 1, 1, 2, 3]) if len(mat) <= 5 else rng.choice([0, 0, 1])
            m2 = bm4_expand(mat, n_exp)
            if 2 <= len(m2) <= 8 and any(m2[-1]):
                tm2 = tuple(m2)
                if tm2 not in seen_mats:
                    seen_mats.add(tm2)
                    pool.append(tm2)
                    if len(seen_mats) >= 150:
                        break
        for _ in range(4000):
            if len(seen_mats) >= 250:
                break
            width = rng.randint(2, 7)
            forest = [()]
            for c in range(1, width):
                chain0 = [c - 1]
                q = c - 1
                while len(forest[q]) >= 1:
                    q = forest[q][0]
                    chain0.append(q)
                p0 = rng.choice(chain0)
                ps = [p0]
                h_col = rng.randint(1, r)
                for row in range(1, h_col):
                    q = ps[row - 1]
                    chain_r = [q]
                    while row < len(forest[q]):
                        q = forest[q][row]
                        chain_r.append(q)
                    ps.append(rng.choice(chain_r))
                forest.append(tuple(ps))
            mat = parent_forest_to_bm4(forest, r)
            assert bm4_to_parent_forest(mat) == tuple(forest)
            seen_mats.add(tuple(mat))
        assert len(seen_mats) >= 250
        samples = sorted(seen_mats)[:250]
        for tmat in samples:
            mat = list(tmat)
            f0 = bm4_to_parent_forest(mat)
            f_proj = projected_step_forest(f0, omit=1)
            verify_strict_bm4_descendant(mat, f_proj)
        suite[r] = samples
    return suite


# ==================== Flat Parent-Span & Binary TM Execution ====================
def forest_to_flat_widths(forest, k_val: int, bias: int, null: int = 3) -> list[int]:
    m = len(forest)
    if m <= 1:
        return []
    widths = []
    for r in range(len(forest[-1]) - 1, -1, -1):
        p = forest[-1][r]
        widths.append(k_val * (m - 1 - p) + bias)
    for j in range(m - 2, 0, -1):
        col = forest[j]
        for r in range(k_val - 1, -1, -1):
            if r < len(col):
                widths.append(k_val * (j - col[r]) + bias)
            else:
                widths.append(null)
    return widths


def flat_rule_step(ws: list[int], bias: int, thr: int, null: int = 3, omit: int = 1):
    if not ws:
        return None
    v = ws[0]
    tail = ws[1:]
    if v == null:
        return tail
    d = v - bias
    tpad = tail + [null] * max(0, d + 1 - len(tail))
    pref = [tpad[i] + (d if tpad[i] >= thr + d - 1 - i else 0) for i in range(omit, d)]
    return pref + tpad


def run_tm_single_cut(tbl, nf_state: int, mirrored: bool, ws: list[int], dead_set: set[tuple[int, int]], nf_shared: bool = False, cap: int = 80_000_000):
    ones: set[int] = set()
    if mirrored:
        p = 0
        for w in reversed(ws):
            ones.update(range(p, p + w))
            p += w + 1
        head = max(ones) if ones else 0
    else:
        p = 0
        for w in ws:
            ones.update(range(p, p + w))
            p += w + 1
        head = min(ones) if ones else 0

    q = nf_state
    for step in range(1, cap + 1):
        b = 1 if head in ones else 0
        assert (q, b) not in dead_set, f"Executed filled dead slot ({q}, {b})"
        w, d, q = tbl[q][b]
        if w:
            ones.add(head)
        else:
            ones.discard(head)
        head += d
        if q == -1:
            assert not ones, "Halted with non-empty tape"
            return "halt", [], step
        if q == nf_state:
            if not ones:
                return "next_field", [], step
            lo, hi = min(ones), max(ones)
            edge_ok = (head == (hi if mirrored else lo))
            if nf_shared and not edge_ok:
                continue
            assert edge_ok, f"Head not at edge: h={head}, lo={lo}, hi={hi}"
            runs = [(bit, sum(1 for _ in g)) for bit, g in groupby(i in ones for i in range(lo, hi + 1))]
            assert all(n == 1 for bit, n in runs if not bit)
            out_ws = [n for bit, n in runs if bit]
            if mirrored:
                out_ws.reverse()
            return "next_field", out_ws, step
    raise RuntimeError("TM cut timeout")


def check_ancestor_cover(forest, x: int, witness: list[int]) -> int:
    src_parents = [(), (0,), (1, 1), (2,) * (x + 2)] + [(j - 1,) for j in range(4, x + 4)]
    assert len(witness) == len(src_parents)
    assert witness[-1] == len(forest) - 1
    assert witness[0] >= 0 and all(a < b for a, b in zip(witness, witness[1:]))
    edges_checked = 0
    for j, parents in enumerate(src_parents):
        for row, p in enumerate(parents):
            now = witness[j]
            hops = 0
            while now > witness[p]:
                assert row < len(forest[now])
                prev = forest[now][row]
                assert 0 <= prev < now
                now = prev
                hops += 1
            assert now == witness[p] and hops >= 1
            edges_checked += 1
    return edges_checked


def verify_gauge_homomorphism(rec: dict, tbl) -> int:
    gp = rec["gauge_proof"]
    start_q = gp["start"]
    col = gp["col"]
    masks_by_q: dict[str, set[int]] = defaultdict(set)
    for q_sym, off in gp["masks"]:
        masks_by_q[q_sym].add(int(off))

    assert not masks_by_q.get(start_q), f"{rec['name']}: non-empty start mask"
    assert not masks_by_q.get("halt"), f"{rec['name']}: non-empty halt mask"
    assert not masks_by_q.get("next_field"), f"{rec['name']}: non-empty next_field mask"
    assert col[start_q] == 0
    assert col["next_field"] == rec["next_field_state"]

    used_phys_slots: set[tuple[int, int]] = set()
    rules = gp["rules"]
    for key, (w, dr, target) in rules.items():
        q_sym, bit_s = key.split()
        bit = int(bit_s)
        om = masks_by_q.get(q_sym, set())
        nm = {int(dr) + i for i in masks_by_q.get(target, set())}
        assert (om ^ nm) <= {0}, f"{rec['name']}: gauge violation on ({q_sym}, {bit}) -> {target}"
        p_bit = bit ^ int(0 in om)
        p_w = int(w) ^ int(0 in nm)
        p_t = -1 if target == "halt" else col[target]
        p_q = col[q_sym]
        used_phys_slots.add((p_q, p_bit))
        assert tbl[p_q][p_bit] == (p_w, int(dr), p_t), f"{rec['name']}: gauge mismatch on ({q_sym}, {bit})"

    # Verify every filled dead slot is statically unreferenced by ALL symbolic rules.
    for dq, db in rec["dead_filled_slots"]:
        assert (dq, db) not in used_phys_slots, f"{rec['name']}: filled dead slot ({dq}, {db}) referenced by rules"

    return len(rules)


def verify_strict_exec_order(rec: dict, tbl, dead_set: set[tuple[int, int]]) -> None:
    q_count = rec["states"]
    assert rec["strict_1RB_TNF"] == (rec["exec_visited_prefix"] == q_count)
    assert tbl[0][0] == (1, 1, 1)
    halts = [(q, b) for q, row in enumerate(tbl) for b, tr in enumerate(row) if tr[2] == -1]
    assert len(halts) == 1 and halts[0] == parse_slot(rec["halt_slot"])
    for row in tbl:
        for w, d, nq in row:
            assert w in (0, 1) and d in (-1, 1) and (-1 <= nq < q_count)

    target_vis = rec["exec_visited_prefix"]
    max_steps = 2_000_000 if rec["kind"] == "small" else 500_000
    seen = {0}
    order = [0]
    tp: dict[int, int] = {}
    h = 0
    q = 0
    for _ in range(max_steps):
        b = tp.get(h, 0)
        assert (q, b) not in dead_set, f"{rec['name']}: executed filled dead slot ({q}, {b})"
        w, mv, nq = tbl[q][b]
        if w:
            tp[h] = 1
        else:
            tp.pop(h, None)
        h += mv
        assert nq >= 0, f"{rec['name']}: unexpected early halt"
        if nq not in seen:
            assert nq == len(order), f"{rec['name']}: execution-order TNF violation {nq} != {len(order)}"
            seen.add(nq)
            order.append(nq)
            if len(order) == target_vis and rec["kind"] == "small":
                break
        q = nq
    assert len(order) == target_vis, f"{rec['name']}: visited {len(order)} != {target_vis}"


def verify_pure_python_startup(rec: dict, tbl, dead_set: set[tuple[int, int]]) -> None:
    tp: dict[int, int] = {}
    h = 0
    q = 0
    for st in range(1, rec["startup_steps"] + 1):
        b = tp.get(h, 0)
        assert (q, b) not in dead_set
        w, d, nq = tbl[q][b]
        if w:
            tp[h] = 1
        else:
            tp.pop(h, None)
        h += d
        assert nq >= 0
        q = nq
    assert q == rec["next_field_state"]
    lo, hi = min(tp), max(tp)
    assert h == (hi if rec["mirrored"] else lo)
    runs = [(bit, sum(1 for _ in g)) for bit, g in groupby(i in tp for i in range(lo, hi + 1))]
    assert all(n == 1 for bit, n in runs if not bit)
    ws = [n for bit, n in runs if bit]
    if rec["mirrored"]:
        ws.reverse()
    assert ws == [rec["Kphys"]] * rec["H"]


def source_before_edits(rec):
    """Undo the documented local edits and recover the pinned upstream rules."""
    original = {}
    for key, (write, direction, target) in rec["gauge_proof"]["rules"].items():
        direction = -direction if rec["mirrored"] else direction
        original[key] = [write, direction, target]
    for key, previous in rec["upstream"]["original_arms"].items():
        assert original.get(key) != previous
        if previous is None:
            del original[key]
        else:
            original[key] = previous
    serialized = json.dumps(original, sort_keys=True, separators=(",", ":"))
    assert hashlib.sha256(serialized.encode("ascii")).hexdigest() == rec["upstream"]["rules_sha256"]
    return original


def verify_upstream(rec, reference_dir, original):
    """Compare against the published kernel and its machine-specific edits."""
    filename = rec["upstream"]["variant"]
    manifest = json.loads((reference_dir / "certificates.json").read_bytes())
    cfg = next(item for item in manifest["variants"] if item["file"] == filename)
    expected = {}
    for line in (reference_dir / "kernel.txt").read_text().splitlines() + cfg["change"]:
        state, bit, write, direction, target = line.split()
        expected[f"{state} {bit}"] = [int(write), {"L": -1, "R": 1}[direction], target]
    for key in cfg["remove"]:
        del expected[key]
    assert original == expected
    assert rec["gauge_proof"]["start"] == cfg["start"]
    assert rec["omit"] == cfg["omit"]
    if rec["kind"] == "giant":
        assert ["double_power", *rec["printer"]] == cfg["printer"]
        assert verify_giant_parameters(rec) == (cfg["S"], cfg["H"], cfg["Kphysical"], cfg["threshold"], cfg["x"])
        assert rec["bias"] == cfg["bias"]
    else:
        assert (rec["x"], rec["H"], rec["Kphys"]) == (cfg["x"], cfg["H"], cfg["Kphysical"])


def compare_printer_prefix(rec, original, steps=500_000):
    """Replay both named controls on a shared tape while every move agrees."""
    rules = rec["gauge_proof"]["rules"]
    state = rec["gauge_proof"]["start"]
    head = 0
    ones = set()
    for _ in range(steps):
        key = f"{state} {int(head in ones)}"
        write, move, target = original[key]
        physical_move = -move if rec["mirrored"] else move
        assert rules[key] == [write, physical_move, target]
        if write:
            ones.add(head)
        else:
            ones.discard(head)
        head += move
        state = target


def verify_giant_parameters(rec):
    exponent, base = rec["printer"]

    def stamp(j):
        inner = base**j + j + 3
        return base**inner + inner + 1

    first, width = stamp(exponent), stamp(exponent + 1)
    height = first - 4
    threshold = height + rec["bias"]
    x = 10**rec["input_power_of_ten"]
    trades = (x + 1).bit_length()
    assert height <= threshold - rec["bias"] <= width - rec["bias"] - height + 1
    assert threshold % 2 == 1 and (width - rec["bias"]) % 2 == 0
    assert rec["omit"] == 1
    assert height - 2 - trades >= x + 2 and 2 + (1 << trades) >= x + 4
    return first, height, width, threshold, x


def verify_champion(rec: dict, bm4_suite: dict[int, list], c99_bin: Path | None, reference_dir: Path | None) -> None:
    name = rec["name"]
    original = source_before_edits(rec)
    if reference_dir is not None:
        verify_upstream(rec, reference_dir, original)
    q_count = rec["states"]
    tbl_full = parse_full_table(rec["full_table"])
    tbl_tnf = parse_tnf_bracketed(rec["tnf_bracketed"])
    assert tbl_full == tbl_tnf and len(tbl_full) == q_count

    lean_tbl = parse_lean_step_table(HERE / rec["lean_file"], q_count)
    assert lean_tbl == tbl_full, f"{name}: Lean step table mismatch"

    dead_set = {(dq, db) for dq, db in rec["dead_filled_slots"]}
    n_rules = verify_gauge_homomorphism(rec, tbl_full)
    verify_strict_exec_order(rec, tbl_full, dead_set)

    nf = rec["next_field_state"]
    mir = rec["mirrored"]
    nf_shared = rec["nf_shared"]
    null = rec["null"]

    # Clean null-deletion + exact HALT with 0 ones (BB_clean, ones = 0).
    for cnt in (1, 3, 7):
        ws = [null] * cnt
        for _ in range(cnt):
            st_out, ws, _ = run_tm_single_cut(tbl_full, nf, mir, ws, dead_set, nf_shared=nf_shared)
            assert st_out == "next_field"
        assert ws == []
        st_out, ws, _ = run_tm_single_cut(tbl_full, nf, mir, [], dead_set, nf_shared=nf_shared)
        assert st_out == "halt" and ws == []

    if rec["kind"] == "giant":
        verify_giant_parameters(rec)
        compare_printer_prefix(rec, original)
        print(
            f"[PASS] {name} (BB({q_count})): Lean-table match, 1RB-TNF prefix ({rec['exec_visited_prefix']}/{q_count}), "
            f"gauge hom {n_rules}/{n_rules}, 500k blank prefix, row-trade inequalities, null->HALT (ones=0) OK",
            flush=True,
        )
        return

    # Direct-startup BM4 checks:
    h_val = rec["H"]
    x_val = rec["x"]
    k_val = rec["K"]
    kphys = rec["Kphys"]
    bias = rec["bias"]
    thr = rec["threshold"]
    omit = rec["omit"]

    # Required parent-test inequality and parity.
    margin = thr - bias
    assert k_val % 2 == 0 and thr % 2 == 1
    assert h_val <= margin <= k_val - h_val + 1, f"{name}: threshold margin inequality failed"

    # Literal pure-Python blank-tape startup verification (cross-checked against C99 below).
    verify_pure_python_startup(rec, tbl_full, dead_set)

    # Literal binary TM cuts across rows r = 2..min(6, H) (60 per row, 300 per direct-startup machine).
    cut_cases = []
    for r in (2, 3, 4, 5, 6):
        if r > h_val:
            continue
        for tmat in bm4_suite[r][:60]:
            f0 = bm4_to_parent_forest(list(tmat))
            f_proj = projected_step_forest(f0, omit=omit)
            ws_in = forest_to_flat_widths(f0, k_val, bias, null=null)
            if len(ws_in) == 1:
                ws_in = ws_in + [null]
            exp_ws = flat_rule_step(ws_in, bias, thr, null=null, omit=omit)
            top_slot_in = (len(f0) - 1) * k_val + (len(f0[-1]) - 1)
            d_cut = ws_in[0] - bias
            top_slot_out = top_slot_in - 1 + (d_cut - omit)
            exp_from_forest = []
            for idx_s in range(len(exp_ws)):
                cj, rr = divmod(top_slot_out - idx_s, k_val)
                if 1 <= cj < len(f_proj) and rr < len(f_proj[cj]):
                    exp_from_forest.append(k_val * (cj - f_proj[cj][rr]) + bias)
                else:
                    exp_from_forest.append(null)
            assert exp_ws == exp_from_forest
            cut_cases.append((ws_in, exp_ws))

    if c99_bin is not None:
        # Run ALL 240/300 cuts in C99 AND cross-check first 10 cuts in pure Python!
        cin = [f"{q_count} {nf} {1 if mir else 0} {1 if nf_shared else 0} {len(cut_cases)}"]
        for q_i, row in enumerate(tbl_full):
            parts = []
            for b_i, (w, d, nq) in enumerate(row):
                parts.append("-1 0 -1" if (q_i, b_i) in dead_set else f"{w} {d} {nq}")
            cin.append(" ".join(parts))
        for ws_in, _ in cut_cases:
            cin.append(f"{len(ws_in)} " + " ".join(str(v) for v in ws_in))
        cproc = subprocess.run([str(c99_bin), "--cuts"], input="\n".join(cin) + "\n", capture_output=True, text=True)
        assert cproc.returncode == 0, f"{name}: C99 cuts failed: {cproc.stderr}"
        clines = cproc.stdout.splitlines()
        assert len(clines) == len(cut_cases)
        for line, (_, exp_ws) in zip(clines, cut_cases):
            toks = line.split()
            assert toks[0] == "CUT" and int(toks[1]) == 1 and int(toks[2]) == 0
            got_ws = [int(z) for z in toks[4:4 + int(toks[3])]]
            assert got_ws == exp_ws
        for ws_in, exp_ws in cut_cases[:10]:
            st_out, got_ws, _ = run_tm_single_cut(tbl_full, nf, mir, ws_in, dead_set, nf_shared=nf_shared)
            assert st_out == "next_field" and got_ws == exp_ws
    else:
        for ws_in, exp_ws in cut_cases:
            st_out, got_ws, _ = run_tm_single_cut(tbl_full, nf, mir, ws_in, dead_set, nf_shared=nf_shared)
            assert st_out == "next_field" and got_ws == exp_ws
    cuts_checked = len(cut_cases)

    # Compute exact abstract visit trace and check ancestor cover witness Sigma(W(B_{x+1}) Z^x).
    ws_abs = [kphys] * h_val
    f_abs = ((), (0,) * h_val)
    top_slot = k_val + (h_val - 1)
    pos_cuts = 0
    visit_idx = 0
    witness_visit = None
    witness_forest = None
    expected_visits = {0: list(ws_abs)}
    while pos_cuts < rec["witness_rounds"] + 3 and visit_idx < 80:
        if ws_abs[0] != null:
            pos_cuts += 1
            d_cut = ws_abs[0] - bias
            top_slot = top_slot - 1 + (d_cut - omit)
            f_abs = projected_step_forest(f_abs, omit=omit)
        else:
            top_slot -= 1
        ws_abs = flat_rule_step(ws_abs, bias, thr, null=null, omit=omit)
        visit_idx += 1
        expected_visits[visit_idx] = list(ws_abs)
        if pos_cuts == rec["witness_rounds"] and witness_visit is None:
            witness_visit = visit_idx
            witness_forest = f_abs
    assert witness_visit == rec["witness_visit"] and witness_forest is not None
    edges_ok = check_ancestor_cover(witness_forest, x_val, rec["witness"])

    c99_note = "pure-python startup"
    if c99_bin is not None:
        max_cuts = rec["lockstep_visits"] - 1
        max_steps = rec["lockstep_steps"] + 1000
        inp_lines = [f"{q_count} {nf} {1 if mir else 0} {max_cuts} {max_steps} {1 if nf_shared else 0}"]
        for q_i, row in enumerate(tbl_full):
            parts = []
            for b_i, (w, d, nq) in enumerate(row):
                if (q_i, b_i) in dead_set:
                    parts.append("-1 0 -1")
                else:
                    parts.append(f"{w} {d} {nq}")
            inp_lines.append(" ".join(parts))
        proc = subprocess.run([str(c99_bin)], input="\n".join(inp_lines) + "\n", capture_output=True, text=True)
        assert proc.returncode == 0, f"{name}: C99 replay failed: {proc.stderr}"
        visits_seen = {}
        for line in proc.stdout.splitlines():
            if line.startswith("VISIT "):
                toks = line.split()
                vidx = int(toks[1])
                st = int(toks[2])
                edge_ok = int(toks[3])
                bad_gap = int(toks[4])
                nws = int(toks[5])
                got_ws = [int(z) for z in toks[6:6 + nws]]
                assert edge_ok == 1 and bad_gap == 0
                assert got_ws == expected_visits[vidx], f"{name}: C99 lockstep mismatch at visit {vidx}"
                visits_seen[vidx] = st
        assert visits_seen[0] == rec["startup_steps"]
        assert visits_seen[witness_visit] == rec["witness_steps"]
        assert max(visits_seen.keys()) == max_cuts and visits_seen[max_cuts] == rec["lockstep_steps"]
        c99_note = f"C99 replay {rec['lockstep_steps']:,} steps (visit #{witness_visit} witness {edges_ok}/{edges_ok} edges)"

    print(
        f"[PASS] {name} (BB({q_count})): Lean-table match, strict 1RB-TNF, gauge hom {n_rules}/{n_rules}, "
        f"{cuts_checked} TM cuts, {c99_note}, null->HALT (ones=0) OK",
        flush=True,
    )


def audit_lean_stdout(axioms_file: Path, records: list[dict]) -> None:
    text = axioms_file.read_text(encoding="utf-8")
    found: dict[str, set[str]] = {}
    for raw in text.splitlines():
        s = raw.strip()
        m0 = re.match(r"^'([^']+)' does not depend on any axioms$", s)
        if m0:
            found[m0.group(1)] = set()
            continue
        m1 = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", s)
        if m1:
            axs = {a.strip() for a in m1.group(2).split(",") if a.strip()}
            found[m1.group(1)] = axs
    expected = []
    for rec in records:
        ns = rec["lean_namespace"]
        expected.extend([
            f"{ns}.canonical_1RB",
            f"{ns}.total_ok",
            f"{ns}.halts_ok",
            f"{ns}.{rec['lean_milestone']}_ok",
        ])
    for thm in expected:
        assert thm in found, f"Missing Lean theorem in #print axioms output: {thm}"
        bad = found[thm] - ALLOWED_AXIOMS
        assert not bad, f"Disallowed axioms on {thm}: {sorted(bad)}"
    print(f"[PASS] Lean 4.36.0 #print axioms audit: {len(expected)}/{len(expected)} theorems clean", flush=True)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Standalone verifier for BM4 milestones.")
    parser.add_argument("--audit-lean-stdout", type=Path, help="Path to captured Lean #print axioms output")
    parser.add_argument("--python-only", "--pure-python-all", action="store_true", help="Run finite Python checks only, skipping the direct blank-to-cover replays")
    parser.add_argument("--upstream-variants", type=Path, help="Compare recovered named rules against a checkout of the cited bb68/variants directory")
    args = parser.parse_args(argv)

    if not __debug__:
        raise RuntimeError("Run without -O to keep the checks enabled")
    records = json.loads((HERE / "champions.json").read_text(encoding="utf-8"))
    assert [rec["name"] for rec in records] == list(MILESTONES)
    for rec in records:
        count, x, digest = MILESTONES[rec["name"]]
        assert rec["states"] == count
        actual_x = rec["x"] if rec["kind"] == "small" else 10**rec["input_power_of_ten"]
        assert actual_x == x
        raw = json.dumps(rec["full_table"], separators=(",", ":")).encode("ascii")
        assert hashlib.sha256(raw).hexdigest() == digest

    bm4_suite = build_bm4_sample_suite()
    print("[PASS] Independent Bashicu BM4 reference check: 1,250/1,250 random matrices (r=2..6) strict descendants", flush=True)

    cc = None if args.python_only else (shutil.which("cc") or shutil.which("gcc"))
    if cc is None and not args.python_only:
        parser.error("A C compiler is required for the blank-to-cover replays. Use --python-only for the finite Python checks.")
    if cc is not None:
        with tempfile.TemporaryDirectory(prefix="bm4_replay_") as tmpdir:
            c_path = Path(tmpdir) / "replay.c"
            bin_path = Path(tmpdir) / "replay"
            c_path.write_text(C99_REPLAY_SRC, encoding="utf-8")
            comp = subprocess.run(
                [cc, "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", str(c_path), "-o", str(bin_path)],
                capture_output=True,
                text=True,
            )
            assert comp.returncode == 0, f"C99 compile failed: {comp.stderr}"
            for rec in records:
                verify_champion(rec, bm4_suite, bin_path, args.upstream_variants)
    else:
        for rec in records:
            verify_champion(rec, bm4_suite, None, args.upstream_variants)

    if args.audit_lean_stdout is not None:
        audit_lean_stdout(args.audit_lean_stdout, records)

    if args.python_only:
        print("Python checks passed. C99 blank-to-cover replays were skipped.", flush=True)
    else:
        print("ALL CHECKS PASSED (BM4 milestones)", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
