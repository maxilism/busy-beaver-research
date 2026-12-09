"""Tamper-resistant certificate verifier + 1RB-TNF / unique-halt normalizer for X5e (Q=2, 3, 4).

Follows strict standalone verification rules:
- Refuses execution under Python -O (assertions are load-bearing).
- NEVER trusts certificate-supplied domain/masks; independently rebuilds source from x5e_source.build_x5e().
- Independently computes least-fixed-point first-return, last-writer, and virgin-cell closures from scratch.
- Supports Q=2 (binary complement code) and Q=3, 4 (departure-colored writer code).
- Normalizes any verified packed table to canonical 1RB-TNF + unique syntactic halt arm at zero state cost,
  emitting a fresh self-contained certificate with zero local home-directory path leaks.
- Built-in --tamper-test confirms rejection of zeroed-mask 1-state garbage certificates and valid-domain
  single-arm/color/complement mutations for Q=2, Q=3, and Q=4.
"""
if not __debug__:
    raise RuntimeError("verify_x5e_cert.py must not be run with -O (assertions are load-bearing)")

import argparse
import gzip
import hashlib
import json
import struct
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from x5e_source import build_x5e


def derive_canonical_source():
    """Independently re-derive the 221-state / 333-arm X5e source directly from build_x5e()."""
    t = build_x5e()
    names = ['boot'] + sorted({q for q, _ in t} - {'boot'})
    idx = {q: i for i, q in enumerate(names)}
    rows, domain = [], []
    for q in names:
        row = []
        m = 0
        for b in (0, 1):
            if (q, b) in t:
                w, d, nxt = t[q, b]
                row.append([w, d, -1 if nxt == 'halt' else idx[nxt]])
                m |= 1 << b
            else:
                row.append([0, 1, -1])
        rows.append(row)
        domain.append(m)
    payload = {
        'name': 'x5e-adaptive-1y-binary',
        'states': len(names),
        'arms': sum(m.bit_count() for m in domain),
        'start': 0,
        'names': names,
        'domain': domain,
        'rows': rows,
    }
    raw = json.dumps(payload, separators=(',', ':')).encode()
    payload['source_sha256'] = hashlib.sha256(raw).hexdigest()
    return payload


def compute_exits(src, dom, outward):
    ways = [[0, 0] for _ in src]
    while True:
        changed = False
        for q, row in enumerate(src):
            for b, (w, d, t) in enumerate(row):
                if t < 0 or not (dom[q] >> b & 1):
                    continue
                if d == outward:
                    ends = 1 << t
                else:
                    ends = 0
                    ret = ways[t][0] | ways[t][1]
                    while ret:
                        pick = ret & -ret
                        r = pick.bit_length() - 1
                        ends |= ways[r][w]
                        ret -= pick
                new = ways[q][b] | ends
                if new != ways[q][b]:
                    ways[q][b] = new
                    changed = True
        if not changed:
            return ways


def compute_writers_and_virgin(src, dom):
    ret = {d: compute_exits(src, dom, d) for d in (-1, 1)}
    writers = [[set(), set()] for _ in src]
    for q, row in enumerate(src):
        for b, (w, d, t) in enumerate(row):
            if t < 0 or not (dom[q] >> b & 1):
                continue
            ls = ret[-d][t][0] | ret[-d][t][1]
            while ls:
                pick = ls & -ls
                r = pick.bit_length() - 1
                writers[r][w].add(2 * q + b)
                ls -= pick
    virgin = {0}
    for side in (-1, 1):
        frontier = [(0, 0)]
        seen = set(frontier)
        while frontier:
            q, b = frontier.pop()
            if not (dom[q] >> b & 1):
                continue
            w, d, t = src[q][b]
            if t < 0:
                continue
            if d == side:
                virgin.add(t)
                offers = [(t, 0)]
            else:
                ls = ret[side][t][0] | ret[side][t][1]
                offers = []
                while ls:
                    pick = ls & -ls
                    offers.append((pick.bit_length() - 1, w))
                    ls -= pick
            for x in offers:
                if x not in seen:
                    seen.add(x)
                    frontier.append(x)
    return writers, virgin


def unpack_bin(bin_gz_path):
    raw = gzip.decompress(Path(bin_gz_path).read_bytes())
    assert len(raw) % 8 == 0, f"Invalid binary table length {len(raw)}"
    n = len(raw) // 8
    ints = struct.unpack(f'<{2 * n}I', raw)
    tab = []
    for q in range(n):
        row = []
        for b in (0, 1):
            code = ints[2 * q + b]
            d = 1 if (code & 1) else -1
            w = (code >> 1) & 1
            t = (code >> 2) - 1
            row.append((w, d, t))
        tab.append(row)
    return tab, raw


def pack_bin(tab):
    return b''.join(struct.pack('<I', 4 * (t + 1) + 2 * w + int(d > 0)) for row in tab for w, d, t in row)


def fmt_tm(tab):
    lines = []
    for q, row in enumerate(tab):
        cells = [f"{w}{'R' if d == 1 else 'L'}{'H' if t < 0 else t}" for w, d, t in row]
        lines.append(f"{q} {' '.join(cells)}\n")
    return ''.join(lines)


def verify_certificate_q2(cert, bin_gz_path, quiet=False):
    src_data = derive_canonical_source()
    src, dom, names = src_data['rows'], src_data['domain'], src_data['names']
    n = len(src)

    assert cert.get('names') == names, "Certificate state names do not match re-derived source!"
    assert cert.get('domain') == dom, "TAMPER/MISMATCH: certificate domain does not match independently derived source domain!"
    assert cert.get('source_sha256') == src_data['source_sha256'], "Source SHA-256 mismatch!"

    tab, raw = unpack_bin(bin_gz_path)
    sha = hashlib.sha256(raw).hexdigest()
    assert cert.get('sha256') == sha, f"Binary SHA-256 mismatch: cert={cert.get('sha256')} actual={sha}"
    assert len(tab) == cert.get('states'), f"State count mismatch: {len(tab)} vs {cert.get('states')}"
    m = len(tab)
    for q, row in enumerate(tab):
        for b, (w, d, t) in enumerate(row):
            assert w in (0, 1) and d in (-1, 1) and -1 <= t < m, f"OOB arm ({q},{b}) -> {(w,d,t)}"

    reflected = bool(cert.get('reflected', False))
    dir_mul = -1 if reflected else 1
    writers, virgin = compute_writers_and_virgin(src, dom)
    im = cert['image']
    flip = cert['complement']
    assert len(im) == n and len(flip) == 3 * n, "Invalid image/complement array lengths!"
    assert im[0] == 0 and flip[0] == 0, "Start state must map to 0 with read complement 0!"

    incidences = 0
    arms_checked = 0
    covered_phys = set()
    real_halts = set()
    for q in range(n):
        assert 0 <= im[q] < m, f"OOB image[{q}]={im[q]}"
        if q in virgin and (dom[q] & 1):
            assert flip[q] == 0, f"Virgin read state {names[q]} has nonzero read complement!"
            incidences += 1
        for b in (0, 1):
            if not (dom[q] >> b & 1):
                continue
            assert len(writers[q][b]) > 0 or (b == 0 and q in virgin), f"Empty support for ({names[q]},{b})"
            for k in writers[q][b]:
                assert flip[n + k] == flip[q], f"Writer complement mismatch: writer {k} -> ({names[q]},{b})"
                incidences += 1
            w, d, t = src[q][b]
            pb = b ^ flip[q]
            pw = w ^ flip[n + 2 * q + b]
            pd = d * dir_mul
            pt = -1 if t < 0 else im[t]
            actual = tab[im[q]][pb]
            assert actual == (pw, pd, pt), f"Transition mismatch at ({names[q]},{b}): expected {(pw,pd,pt)}, got {actual}"
            covered_phys.add((im[q], pb))
            if pt < 0:
                real_halts.add((im[q], pb))
            arms_checked += 1

    assert arms_checked == src_data['arms'], f"Expected {src_data['arms']} active arms, checked {arms_checked}"
    syntactic_halts = [(q, b) for q, row in enumerate(tab) for b, arm in enumerate(row) if arm[2] < 0]
    is_1rb = (tab[0][0] == (1, 1, 1))
    cert_dump = json.dumps(cert)
    assert ("/" + "home/") not in cert_dump and ("/" + "Users/") not in cert_dump, "Local path leak detected inside certificate!"

    if not quiet:
        print(f"VERIFIED Q=2 PASS: {m} states, {arms_checked}/{src_data['arms']} arms, {incidences} writer/virgin incidences, "
              f"covered={len(covered_phys)}/{2*m}, reflected={reflected}, 1RB={is_1rb}, "
              f"halts={len(syntactic_halts)} (real={len(real_halts)}: {sorted(real_halts)}), sha256={sha}")
    return {
        'alphabet': 2, 'states': m, 'arms_checked': arms_checked, 'incidences': incidences,
        'covered': len(covered_phys), 'reflected': reflected, 'is_1rb': is_1rb,
        'syntactic_halts': syntactic_halts, 'real_halts': sorted(real_halts), 'sha256': sha,
    }


def verify_certificate_q34(cert, json_gz_path, quiet=False):
    src_data = derive_canonical_source()
    src, dom, names = src_data['rows'], src_data['domain'], src_data['names']
    n = len(src)
    blank = 2 * n

    assert cert.get('names') == names, "Certificate state names do not match re-derived source!"
    assert cert.get('domain') == dom, "TAMPER/MISMATCH: certificate domain does not match independently derived source domain!"
    assert cert.get('source_sha256') == src_data['source_sha256'], "Source SHA-256 mismatch!"

    raw = gzip.decompress(Path(json_gz_path).read_bytes())
    sha = hashlib.sha256(raw).hexdigest()
    assert cert.get('row_sha256') == sha, f"Table SHA-256 mismatch: cert={cert.get('row_sha256')} actual={sha}"
    tdata = json.loads(raw)
    Q = tdata['alphabet']
    tab = tdata['rows']
    assert Q in (3, 4) and Q == cert.get('alphabet'), f"Invalid alphabet {Q}"
    assert len(tab) == cert.get('states'), f"State count mismatch: {len(tab)} vs {cert.get('states')}"
    m = len(tab)
    for q, row in enumerate(tab):
        assert len(row) == Q
        for a, (w, d, t) in enumerate(row):
            assert 0 <= w < Q and d in (-1, 1) and -1 <= t < m, f"OOB arm ({q},{a}) -> {(w,d,t)}"

    reflected = bool(cert.get('reflected', False))
    dir_mul = -1 if reflected else 1
    writers, virgin = compute_writers_and_virgin(src, dom)
    im = cert['mapping']
    codes = cert['codes']
    assert len(im) == n and im[0] == 0, "Invalid mapping!"
    assert len(codes) == blank + 1 and codes[blank] == 0, "Invalid codes or nonzero blank color!"
    assert all(isinstance(c, int) and 0 <= c < Q for c in codes), "Color out of range!"

    cases = 0
    obligations = 0
    arms_checked = 0
    covered_phys = set()
    real_halts = set()
    for q in range(n):
        assert 0 <= im[q] < m
        seen_colors = set()
        for b in (0, 1):
            if not (dom[q] >> b & 1):
                continue
            ws = set(writers[q][b])
            if b == 0 and q in virgin:
                ws.add(blank)
            assert ws, f"Empty writer support at ({names[q]},{b})"
            cols = {codes[k] for k in ws}
            assert cols and seen_colors.isdisjoint(cols), f"Color collision at {names[q]}: {seen_colors} vs {cols}"
            seen_colors.update(cols)
            cases += len(ws)
            obligations += len(cols)
            w, d, t = src[q][b]
            cw = codes[2 * q + b]
            pd = d * dir_mul
            pt = -1 if t < 0 else im[t]
            for a in cols:
                assert tuple(tab[im[q]][a]) == (cw, pd, pt), f"Mismatch at ({names[q]},{b},sym={a})"
                covered_phys.add((im[q], a))
                if pt < 0:
                    real_halts.add((im[q], a))
            arms_checked += 1

    assert arms_checked == src_data['arms']
    syntactic_halts = [(q, a) for q, row in enumerate(tab) for a, arm in enumerate(row) if arm[2] < 0]
    is_1rb = (tuple(tab[0][0]) == (1, 1, 1))
    cert_dump = json.dumps(cert)
    assert ("/" + "home/") not in cert_dump and ("/" + "Users/") not in cert_dump, "Local path leak detected inside certificate!"

    if not quiet:
        print(f"VERIFIED Q={Q} PASS: {m} states, {arms_checked}/{src_data['arms']} arms, {cases} writer/virgin cases, "
              f"{obligations} color obligations, covered={len(covered_phys)}/{Q*m}, reflected={reflected}, 1RB={is_1rb}, "
              f"halts={len(syntactic_halts)} (real={len(real_halts)}: {sorted(real_halts)}), sha256={sha}")
    return {
        'alphabet': Q, 'states': m, 'arms_checked': arms_checked, 'cases': cases, 'obligations': obligations,
        'covered': len(covered_phys), 'reflected': reflected, 'is_1rb': is_1rb,
        'syntactic_halts': syntactic_halts, 'real_halts': sorted(real_halts), 'sha256': sha,
    }


def normalize_q2(in_cert_gz, in_bin_gz, out_prefix):
    cert = json.loads(gzip.decompress(Path(in_cert_gz).read_bytes()))
    info = verify_certificate_q2(cert, in_bin_gz, quiet=True)
    tab, _ = unpack_bin(in_bin_gz)
    m = len(tab)
    reflected = bool(cert.get('reflected', False))
    if tab[0][0][1] == -1:
        tab = [[(w, -d, t) for w, d, t in row] for row in tab]
        reflected = not reflected
    assert tab[0][0][0] == 1 and tab[0][0][1] == 1 and tab[0][0][2] > 0, f"Start arm not 1R*: {tab[0][0]}"

    src_data = derive_canonical_source()
    src, dom = src_data['rows'], src_data['domain']
    im, flip = list(cert['image']), list(cert['complement'])
    covered = {(im[q], b ^ flip[q]) for q in range(len(src)) for b in (0, 1) if dom[q] >> b & 1}
    for q in range(m):
        for b in (0, 1):
            if (q, b) not in covered:
                tab[q][b] = (0, 1, 0)

    bfs = [0]; seen = {0}; qi = 0
    while qi < len(bfs):
        u = bfs[qi]; qi += 1
        for b in (0, 1):
            nxt = tab[u][b][2]
            if nxt >= 0 and nxt not in seen:
                seen.add(nxt); bfs.append(nxt)
    for u in range(m):
        if u not in seen:
            bfs.append(u)
    remap = {old: new for new, old in enumerate(bfs)}
    new_tab = [[(w, d, -1 if t < 0 else remap[t]) for w, d, t in tab[old]] for old in bfs]
    new_im = [remap[c] for c in im]

    raw = pack_bin(new_tab)
    sha = hashlib.sha256(raw).hexdigest()
    new_cert = {
        'program': src_data['name'],
        'source_sha256': src_data['source_sha256'],
        'names': src_data['names'],
        'domain': src_data['domain'],
        'image': new_im,
        'complement': flip,
        'reflected': reflected,
        'states': len(new_tab),
        'incidences': info['incidences'],
        'sha256': sha,
        'method': cert.get('method', 'sat'),
        'clique': cert.get('clique'),
    }
    Path(out_prefix + '.bin.gz').write_bytes(gzip.compress(raw, mtime=0))
    Path(out_prefix + '.cert.json.gz').write_bytes(gzip.compress(json.dumps(new_cert, separators=(',', ':')).encode(), mtime=0))
    Path(out_prefix + '.tm').write_text(fmt_tm(new_tab))
    out_info = verify_certificate_q2(new_cert, out_prefix + '.bin.gz', quiet=False)
    assert out_info['is_1rb'] and len(out_info['syntactic_halts']) == 1 and out_info['syntactic_halts'] == out_info['real_halts']
    print(f"NORMALIZED Q=2 1RB-TNF UNIQUE-HALT TABLE SAVED: {out_prefix}.{{bin.gz,cert.json.gz,tm}}")


def normalize_q34(in_cert_gz, in_json_gz, out_prefix):
    cert = json.loads(gzip.decompress(Path(in_cert_gz).read_bytes()))
    info = verify_certificate_q34(cert, in_json_gz, quiet=True)
    tdata = json.loads(gzip.decompress(Path(in_json_gz).read_bytes()))
    Q = tdata['alphabet']
    tab = [[tuple(a) for a in row] for row in tdata['rows']]
    m = len(tab)
    reflected = bool(cert.get('reflected', False))
    codes = list(cert['codes'])
    im = list(cert['mapping'])

    # Permute nonzero symbols so first write tab[0][0][0] becomes symbol 1!
    w0 = tab[0][0][0]
    if w0 != 1 and w0 != 0:
        sperm = list(range(Q))
        sperm[w0], sperm[1] = 1, w0
        codes = [sperm[c] for c in codes]
        new_t = []
        for row in tab:
            nr = [None] * Q
            for a, (w, d, t) in enumerate(row):
                nr[sperm[a]] = (sperm[w], d, t)
            new_t.append(nr)
        tab = new_t

    # Reflect L<->R if start arm moves L
    if tab[0][0][1] == -1:
        tab = [[(w, -d, t) for w, d, t in row] for row in tab]
        reflected = not reflected

    # Compute covered arms and redirect unreachable padding to non-halt (0, +1, 0)
    src_data = derive_canonical_source()
    src, dom = src_data['rows'], src_data['domain']
    writers, virgin = compute_writers_and_virgin(src, dom)
    blank = 2 * len(src)
    covered = set()
    for q in range(len(src)):
        for b in (0, 1):
            if not (dom[q] >> b & 1):
                continue
            ws = set(writers[q][b])
            if b == 0 and q in virgin:
                ws.add(blank)
            for k in ws:
                covered.add((im[q], codes[k]))
    for q in range(m):
        for a in range(Q):
            if (q, a) not in covered:
                tab[q][a] = (0, 1, 0)

    # BFS renumber states from 0
    bfs = [0]; seen = {0}; qi = 0
    while qi < len(bfs):
        u = bfs[qi]; qi += 1
        for a in range(Q):
            nxt = tab[u][a][2]
            if nxt >= 0 and nxt not in seen:
                seen.add(nxt); bfs.append(nxt)
    for u in range(m):
        if u not in seen:
            bfs.append(u)
    remap = {old: new for new, old in enumerate(bfs)}
    new_tab = [[[w, d, -1 if t < 0 else remap[t]] for w, d, t in tab[old]] for old in bfs]
    new_im = [remap[c] for c in im]

    raw = json.dumps({'alphabet': Q, 'rows': new_tab}, separators=(',', ':')).encode()
    sha = hashlib.sha256(raw).hexdigest()
    new_cert = {
        'program': src_data['name'],
        'alphabet': Q,
        'source_sha256': src_data['source_sha256'],
        'names': src_data['names'],
        'domain': src_data['domain'],
        'mapping': new_im,
        'codes': codes,
        'reflected': reflected,
        'states': len(new_tab),
        'clique': cert.get('clique'),
        'row_sha256': sha,
    }
    Path(out_prefix + '.json.gz').write_bytes(gzip.compress(raw, mtime=0))
    Path(out_prefix + '.cert.json.gz').write_bytes(gzip.compress(json.dumps(new_cert, separators=(',', ':')).encode(), mtime=0))
    Path(out_prefix + '.tm').write_text(fmt_tm(new_tab))
    out_info = verify_certificate_q34(new_cert, out_prefix + '.json.gz', quiet=False)
    assert out_info['is_1rb'] and len(out_info['syntactic_halts']) == 1 and out_info['syntactic_halts'] == out_info['real_halts']
    print(f"NORMALIZED Q={Q} 1RB-TNF UNIQUE-HALT TABLE SAVED: {out_prefix}.{{json.gz,cert.json.gz,tm}}")


def export_lockstep(cert_gz, table_gz, out_table, out_lockstep):
    cert = json.loads(gzip.decompress(Path(cert_gz).read_bytes()))
    Q = cert.get('alphabet', 2)
    src_data = derive_canonical_source()
    src, dom, names = src_data['rows'], src_data['domain'], src_data['names']
    n = len(src)
    reflected = 1 if cert.get('reflected', False) else 0
    nf_id = names.index('next_field')
    cp_id = names.index('copy_pos')
    hq, hb = [(q, b) for q in range(n) for b in (0, 1) if (dom[q] >> b & 1) and src[q][b][2] < 0][0]

    if Q == 2:
        verify_certificate_q2(cert, table_gz, quiet=False)
        raw = gzip.decompress(Path(table_gz).read_bytes())
        Path(out_table).write_bytes(raw)
        im, flip = cert['image'], cert['complement']
        lines = [f"2 {n} {reflected} {nf_id} {cp_id} {hq} {hb}\n"]
        for q in range(n):
            w0, d0, t0 = src[q][0]
            w1, d1, t1 = src[q][1]
            # Allowed masks for b=0 and b=1 in Q=2: (1 << (0^flip[q])) and (1 << (1^flip[q]))
            m0 = 1 << (0 ^ flip[q]) if (dom[q] & 1) else 0
            m1 = 1 << (1 ^ flip[q]) if (dom[q] & 2) else 0
            cw0 = w0 ^ flip[n + 2 * q]
            cw1 = w1 ^ flip[n + 2 * q + 1]
            lines.append(f"{dom[q]} {im[q]} {m0} {m1} {w0} {d0} {t0} {cw0} {w1} {d1} {t1} {cw1}\n")
    else:
        verify_certificate_q34(cert, table_gz, quiet=False)
        tdata = json.loads(gzip.decompress(Path(table_gz).read_bytes()))
        tab = tdata['rows']
        # Export canonical uncompressed ASCII table (hashed by replay_x5e.c)
        tlines = [f"{Q} {len(tab)}\n"]
        for row in tab:
            tlines.append(' '.join(f"{w} {d} {t}" for w, d, t in row) + '\n')
        Path(out_table).write_text(''.join(tlines))
        writers, virgin = compute_writers_and_virgin(src, dom)
        im, codes = cert['mapping'], cert['codes']
        blank = 2 * n
        lines = [f"{Q} {n} {reflected} {nf_id} {cp_id} {hq} {hb}\n"]
        for q in range(n):
            m_bits = [0, 0]
            for b in (0, 1):
                if dom[q] >> b & 1:
                    ws = set(writers[q][b])
                    if b == 0 and q in virgin:
                        ws.add(blank)
                    for k in ws:
                        m_bits[b] |= 1 << codes[k]
            w0, d0, t0 = src[q][0]
            w1, d1, t1 = src[q][1]
            lines.append(
                f"{dom[q]} {im[q]} {m_bits[0]} {m_bits[1]} "
                f"{w0} {d0} {t0} {codes[2*q]} {w1} {d1} {t1} {codes[2*q+1]}\n"
            )
    Path(out_lockstep).write_text(''.join(lines))
    print(f"EXPORTED Q={Q} C99 BUNDLE: {out_table} + {out_lockstep}")


def run_tamper_test():
    import copy
    import tempfile
    src_data = derive_canonical_source()
    n = src_data['states']
    # Test 1: Q=2 zeroed-mask 1-state garbage
    raw2 = pack_bin([[(0, 1, 0), (0, 1, 0)]])
    c2 = {
        'program': src_data['name'], 'source_sha256': src_data['source_sha256'],
        'names': src_data['names'], 'domain': [0] * n, 'image': [0] * n,
        'complement': [0] * (3 * n), 'reflected': False, 'states': 1,
        'sha256': hashlib.sha256(raw2).hexdigest(),
    }
    with tempfile.NamedTemporaryFile(suffix='.bin.gz') as f:
        f.write(gzip.compress(raw2, mtime=0)); f.flush()
        try:
            verify_certificate_q2(c2, f.name, quiet=True)
            raise RuntimeError("Q=2 ZEROED-MASK TAMPER TEST FAILED!")
        except AssertionError as e:
            print(f"Q=2 ZEROED-MASK TAMPER NEGATIVE CONTROL PASS: {e}")

    # Test 2 & 3: Q=3 and Q=4 zeroed-mask 1-state garbage
    for Q in (3, 4):
        rawq = json.dumps({'alphabet': Q, 'rows': [[[0, 1, 0]] * Q]}, separators=(',', ':')).encode()
        cq = {
            'program': src_data['name'], 'alphabet': Q, 'source_sha256': src_data['source_sha256'],
            'names': src_data['names'], 'domain': [0] * n, 'mapping': [0] * n,
            'codes': [0] * (2 * n + 1), 'reflected': False, 'states': 1,
            'row_sha256': hashlib.sha256(rawq).hexdigest(),
        }
        with tempfile.NamedTemporaryFile(suffix='.json.gz') as f:
            f.write(gzip.compress(rawq, mtime=0)); f.flush()
            try:
                verify_certificate_q34(cq, f.name, quiet=True)
                raise RuntimeError(f"Q={Q} ZEROED-MASK TAMPER TEST FAILED!")
            except AssertionError as e:
                print(f"Q={Q} ZEROED-MASK TAMPER NEGATIVE CONTROL PASS: {e}")

    # Test 4: Valid-domain single-arm transition & complement mutations for Q=2
    q2_cert_p = HERE / 'x5e_141.cert.json.gz'
    q2_bin_p = HERE / 'x5e_141.bin.gz'
    if q2_cert_p.is_file() and q2_bin_p.is_file():
        cert2 = json.loads(gzip.decompress(q2_cert_p.read_bytes()))
        tab2, _ = unpack_bin(q2_bin_p)
        # 4a. Single-arm direction mutation with updated table SHA-256
        bad_tab2 = [list(r) for r in tab2]
        w, d, t = bad_tab2[0][0]
        bad_tab2[0][0] = (w, -d, t)
        bad_raw2 = pack_bin(bad_tab2)
        bad_cert2 = copy.deepcopy(cert2)
        bad_cert2['sha256'] = hashlib.sha256(bad_raw2).hexdigest()
        with tempfile.NamedTemporaryFile(suffix='.bin.gz') as f:
            f.write(gzip.compress(bad_raw2, mtime=0)); f.flush()
            try:
                verify_certificate_q2(bad_cert2, f.name, quiet=True)
                raise RuntimeError("Q=2 VALID-DOMAIN SINGLE-ARM TAMPER TEST FAILED!")
            except AssertionError as e:
                print(f"Q=2 VALID-DOMAIN SINGLE-ARM TAMPER PASS: {e}")
        # 4b. Complement flip on an active writer arm (boot, 0)
        bad_comp2 = copy.deepcopy(cert2)
        bad_comp2['complement'][n + 0] ^= 1
        try:
            verify_certificate_q2(bad_comp2, q2_bin_p, quiet=True)
            raise RuntimeError("Q=2 VALID-DOMAIN COMPLEMENT TAMPER TEST FAILED!")
        except AssertionError as e:
            print(f"Q=2 VALID-DOMAIN COMPLEMENT TAMPER PASS: {e}")

    # Test 5 & 6: Valid-domain single-arm transition & writer-color mutations for Q=3 and Q=4
    for Q, stem in ((3, 'x5e_q3_109'), (4, 'x5e_q4_91')):
        cert_p = HERE / f'{stem}.cert.json.gz'
        tbl_p = HERE / f'{stem}.json.gz'
        if cert_p.is_file() and tbl_p.is_file():
            certq = json.loads(gzip.decompress(cert_p.read_bytes()))
            tdata = json.loads(gzip.decompress(tbl_p.read_bytes()))
            # a. Single-arm direction mutation with updated row_sha256
            bad_tdata = copy.deepcopy(tdata)
            bad_tdata['rows'][0][0][1] = -bad_tdata['rows'][0][0][1]
            bad_rawq = json.dumps(bad_tdata, separators=(',', ':')).encode()
            bad_certq = copy.deepcopy(certq)
            bad_certq['row_sha256'] = hashlib.sha256(bad_rawq).hexdigest()
            with tempfile.NamedTemporaryFile(suffix='.json.gz') as f:
                f.write(gzip.compress(bad_rawq, mtime=0)); f.flush()
                try:
                    verify_certificate_q34(bad_certq, f.name, quiet=True)
                    raise RuntimeError(f"Q={Q} VALID-DOMAIN SINGLE-ARM TAMPER TEST FAILED!")
                except AssertionError as e:
                    print(f"Q={Q} VALID-DOMAIN SINGLE-ARM TAMPER PASS: {e}")
            # b. Single writer-color mutation on active writer arm (boot, 0)
            bad_colq = copy.deepcopy(certq)
            bad_colq['codes'][0] = (bad_colq['codes'][0] + 1) % Q
            try:
                verify_certificate_q34(bad_colq, tbl_p, quiet=True)
                raise RuntimeError(f"Q={Q} VALID-DOMAIN COLOR TAMPER TEST FAILED!")
            except AssertionError as e:
                print(f"Q={Q} VALID-DOMAIN COLOR TAMPER PASS: {e}")


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--verify', nargs=2, metavar=('CERT_GZ', 'TABLE_GZ'))
    ap.add_argument('--normalize', nargs=3, metavar=('IN_CERT_GZ', 'IN_TABLE_GZ', 'OUT_PREFIX'))
    ap.add_argument('--export-lockstep', nargs=4, metavar=('CERT_GZ', 'TABLE_GZ', 'OUT_TABLE', 'OUT_LOCKSTEP'))
    ap.add_argument('--tamper-test', action='store_true')
    args = ap.parse_args()
    if args.tamper_test:
        run_tamper_test()
    if args.verify:
        cert = json.loads(gzip.decompress(Path(args.verify[0]).read_bytes()))
        if cert.get('alphabet', 2) == 2:
            verify_certificate_q2(cert, args.verify[1])
        else:
            verify_certificate_q34(cert, args.verify[1])
    if args.normalize:
        cert = json.loads(gzip.decompress(Path(args.normalize[0]).read_bytes()))
        if cert.get('alphabet', 2) == 2:
            normalize_q2(*args.normalize)
        else:
            normalize_q34(*args.normalize)
    if args.export_lockstep:
        export_lockstep(*args.export_lockstep)
