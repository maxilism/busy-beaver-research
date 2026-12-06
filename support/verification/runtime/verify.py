#!/usr/bin/env python3
"""Portable offline-capable verification driver for the BB(8)-BB(21) runtime suite.

Two-step workflow:
  1. Fetch and hash-verify pinned external sources:
       python3 -IB support/verification/runtime/verify.py fetch --cache <DIR>
  2. Replay offline (all sizes or one target):
       python3 -IB support/verification/runtime/verify.py all --cache <DIR>
       python3 -IB support/verification/runtime/verify.py check <target> --cache <DIR>

Original verification driver: maxilism, CC BY 4.0.
"""
if not __debug__:
    raise RuntimeError('Assertions must be enabled (do not pass -O or set PYTHONOPTIMIZE).')

import argparse
import ctypes
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
import urllib.request

if sys.version_info < (3, 10):
    raise RuntimeError(f'Python 3.10+ required, found {sys.version}')

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
MANIFEST_PATH = HERE / 'manifest.json'
sys.path.insert(0, str(REPO_ROOT / 'support/verification/lib'))
import check_coq  # noqa: E402

BUSYCOQ_CORE = ['LibTactics', 'Helper', 'TM', 'Compute', 'Flip', 'Permute', 'Individual']
BB8_BASE_FILES = [
    'Recursion', 'Eight', 'ScoreBound', 'Record', 'Seed56', 'Windows', 'Frames',
    'Interpret', 'Semantics', 'ShiftTurn', 'Reflect', 'Skip', 'Spill',
    'CloseWindow', 'Engine', 'ResetWindow', 'Peel', 'Prepare', 'FinishPrep',
    'Raise', 'Feedback', 'HaltWindow', 'Conclusion', 'PrintedTerminal',
]
BB8_BUILD_ORDER = [
    'Recursion', 'Eight', 'RankSix', 'ScoreBound', 'Record', 'Seed56',
    'Windows', 'Frames', 'Interpret', 'Semantics', 'ShiftTurn', 'Reflect',
    'Skip', 'Spill', 'CloseWindow', 'Engine', 'ResetWindow', 'Peel',
    'Prepare', 'FinishPrep', 'Raise', 'Feedback', 'HaltWindow', 'Conclusion',
    'M8Span', 'FirstClock', 'DebtTable', 'DebtJoin', 'DebtSimulation',
    'EngineCost', 'PrintedSteps', 'PrintedWindows', 'PrintedRankOne',
    'PrintedTerminal', 'PrintedRules', 'Suffix', 'StripClock', 'ExactSuffix',
    'ClockArithmetic', 'PublishedArithmetic', 'FullClock', 'EnginePhysical',
    'EngineWindows', 'CountedRaise', 'TerminalCost', 'Rank56FirstClock',
    'StrictActivity', 'ScoreGain', 'QuadraticUpper',
]
BB9_P6_ORDER = [
    'BB9/TM', 'BB9/Bound', 'BB9/Arith3Adic', 'BB9/CoreRules', 'BB9/GadgetRules', 'BB9/Main',
]
ALL_TARGETS = [
    '8', '9', '10', '11', '12-14', '15', '16-17', '18', '19', '20', '21',
    'joins', 'audit', 'other-times', 'inventory',
]


def load_manifest():
    return json.loads(MANIFEST_PATH.read_text(encoding='utf-8'))


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def clean_env(extra=None, offline=True):
    env = dict(os.environ)
    env.pop('PYTHONOPTIMIZE', None)
    env.pop('PYTHONPATH', None)
    env.pop('LEAN_PATH', None)
    env['PYTHONDONTWRITEBYTECODE'] = '1'
    env.setdefault('OCAMLRUNPARAM', 'd=1,o=40')
    if offline:
        env['GIT_ALLOW_PROTOCOL'] = 'file'
        env['GIT_TERMINAL_PROMPT'] = '0'
    if extra:
        env.update(extra)
    return env


def run(cmd, *, cwd=None, env=None, capture=False, offline=True):
    res = sp.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        env=clean_env(env, offline=offline),
        stdout=sp.PIPE if capture else None,
        stderr=sp.STDOUT if capture else None,
        text=True,
        check=False,
    )
    if res.returncode != 0:
        if capture and res.stdout:
            sys.stderr.write(res.stdout)
        raise RuntimeError(f'Command failed ({res.returncode}): {" ".join(map(str, cmd))}')
    return res.stdout if capture else ''


def git_show(repo_git: Path, commit: str, path: str) -> bytes:
    res = sp.run(
        ['git', '-C', str(repo_git), 'show', f'{commit}:{path}'],
        env=clean_env(offline=True),
        stdout=sp.PIPE,
        stderr=sp.PIPE,
        check=False,
    )
    if res.returncode != 0:
        raise RuntimeError(f'git show failed for {repo_git} {commit}:{path}: {res.stderr.decode(errors="replace")}')
    return res.stdout


def resolve_coq(manifest):
    want = manifest['toolchains']['coq']
    coqc = os.environ.get('COQC', 'coqc')
    coqchk = os.environ.get('COQCHK', 'coqchk')
    coqtop = os.environ.get('COQTOP', 'coqtop')
    for exe in (coqc, coqchk, coqtop):
        if shutil.which(exe) is None and not Path(exe).is_file():
            raise RuntimeError(f'Required Coq {want} executable not found: {exe}')
        out = run([exe, '--version'], capture=True)
        if f'version {want}' not in out:
            raise RuntimeError(f'Expected Coq {want} for {exe}, got:\n{out}')
    return coqc, coqchk, coqtop


def resolve_lean(version: str, env_var: str, fallback_names):
    candidates = []
    if os.environ.get(env_var):
        candidates.append(os.environ[env_var])
    for name in fallback_names:
        found = shutil.which(name)
        if found:
            candidates.append(found)
    elan = shutil.which('elan')
    if elan:
        res = sp.run(
            [elan, 'which', '--toolchain', f'leanprover/lean4:v{version}', 'lean'],
            env=clean_env(offline=True),
            stdout=sp.PIPE,
            stderr=sp.PIPE,
            text=True,
            check=False,
        )
        if res.returncode == 0 and res.stdout.strip():
            candidates.append(res.stdout.strip())
    tried = []
    for cand in candidates:
        if cand in tried:
            continue
        tried.append(cand)
        res = sp.run([cand, '--version'], env=clean_env(offline=True), stdout=sp.PIPE, stderr=sp.STDOUT, text=True, check=False)
        if res.returncode == 0 and f'version {version}' in res.stdout:
            return cand
    raise RuntimeError(
        f'Required Lean {version} not found (set {env_var} or install lean-{version} / elan toolchain v{version}). '
        f'Checked: {tried}'
    )


def require_libisl(manifest):
    soname = manifest['toolchains']['libisl_soname']
    try:
        ctypes.CDLL(soname)
    except OSError as exc:
        raise RuntimeError(f'Required {soname} could not be loaded: {exc}') from exc


def apply_unified_patch_strict(original_text: str, patch_text: str, expected_file: str) -> str:
    """Apply a unified diff strictly (zero fuzz, exact context match) in pure Python."""
    orig_lines = original_text.splitlines(keepends=True)
    patch_lines = patch_text.splitlines(keepends=True)
    i = 0
    # Advance to file header
    while i < len(patch_lines) and not patch_lines[i].startswith('--- '):
        i += 1
    if i + 1 >= len(patch_lines) or not patch_lines[i + 1].startswith('+++ '):
        raise ValueError('Malformed unified diff header')
    if expected_file not in patch_lines[i] or expected_file not in patch_lines[i + 1]:
        raise ValueError(f'Patch target mismatch: expected {expected_file}')
    i += 2

    out = []
    pos = 0
    hunks = 0
    while i < len(patch_lines):
        m = re.match(r'^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@', patch_lines[i])
        if not m:
            raise ValueError(f'Unexpected patch line: {patch_lines[i]!r}')
        old_start = int(m.group(1)) - 1
        old_count = int(m.group(2)) if m.group(2) is not None else 1
        new_count = int(m.group(4)) if m.group(4) is not None else 1
        i += 1
        if old_start < pos:
            raise ValueError('Overlapping patch hunks')
        out.extend(orig_lines[pos:old_start])
        pos = old_start
        seen_old = 0
        seen_new = 0
        while i < len(patch_lines) and not patch_lines[i].startswith('@@ '):
            pl = patch_lines[i]
            tag, body = pl[0], pl[1:]
            if tag == ' ':
                if pos >= len(orig_lines) or orig_lines[pos] != body:
                    raise ValueError(f'Patch context mismatch at line {pos + 1}: expected {body!r}')
                out.append(orig_lines[pos])
                pos += 1
                seen_old += 1
                seen_new += 1
            elif tag == '-':
                if pos >= len(orig_lines) or orig_lines[pos] != body:
                    raise ValueError(f'Patch deletion mismatch at line {pos + 1}: expected {body!r}')
                pos += 1
                seen_old += 1
            elif tag == '+':
                out.append(body)
                seen_new += 1
            else:
                raise ValueError(f'Unsupported patch prefix {tag!r}')
            i += 1
        if seen_old != old_count or seen_new != new_count:
            raise ValueError(f'Hunk line count mismatch: old {seen_old}!={old_count} new {seen_new}!={new_count}')
        hunks += 1
    if hunks == 0:
        raise ValueError('No hunks applied')
    out.extend(orig_lines[pos:])
    return ''.join(out)


def check_lean_axioms(output: str, required_decls, *, allow_native=False):
    if 'sorryAx' in output or "declaration uses 'sorry'" in output:
        raise RuntimeError(f'Forbidden sorry detected in Lean output:\n{output}')
    if not allow_native and ('Lean.ofReduceBool' in output or 'Lean.trustCompiler' in output):
        raise RuntimeError(f'Forbidden native evaluator axiom detected in Lean output:\n{output}')
    for decl in required_decls:
        if f"'{decl}' depends on axioms:" not in output and f"'{decl}' does not depend on any axioms" not in output:
            raise RuntimeError(f'Missing #print axioms confirmation for {decl} in:\n{output}')


def fetch_cache(cache_dir: Path, manifest):
    cache_dir.mkdir(parents=True, exist_ok=True)
    repos_dir = cache_dir / 'repos'
    repos_dir.mkdir(exist_ok=True)

    for key, spec in manifest['git_repos'].items():
        repo_git = repos_dir / f'{key}.git'
        commit = spec['commit']
        url = spec['url']
        if not repo_git.exists():
            run(['git', 'init', '--bare', '--quiet', str(repo_git)], offline=False)
        have = sp.run(
            ['git', '-C', str(repo_git), 'cat-file', '-t', commit],
            env=clean_env(offline=True),
            stdout=sp.PIPE,
            stderr=sp.PIPE,
            text=True,
            check=False,
        )
        if have.returncode != 0 or have.stdout.strip() != 'commit':
            print(f'FETCH git {key} @ {commit}', flush=True)
            run(['git', '-C', str(repo_git), 'fetch', '--quiet', '--depth=1', url, commit], offline=False)
        else:
            print(f'CACHED git {key} @ {commit}', flush=True)

    for key, spec in manifest['wiki_snapshots'].items():
        dest = cache_dir / spec['filename']
        if dest.is_file() and sha256_file(dest) == spec['sha256']:
            print(f'CACHED wiki {key} -> {dest.name}', flush=True)
            continue
        print(f'FETCH wiki {key} (rev {spec["revision"]})', flush=True)
        req = urllib.request.Request(spec['api_url'], headers={'User-Agent': 'busy-beaver-runtime-verifier/1.0'})
        with urllib.request.urlopen(req, timeout=30) as resp:
            payload = json.loads(resp.read().decode('utf-8'))
        pages = payload['query']['pages']
        content = next(iter(pages.values()))['revisions'][0]['slots']['main']['*']
        raw = content.encode('utf-8')
        got = sha256_bytes(raw)
        if got != spec['sha256']:
            raise RuntimeError(f'Wiki snapshot {key} digest mismatch: got {got}, expected {spec["sha256"]}')
        dest.write_bytes(raw)

    verify_cache(cache_dir, manifest)


def verify_cache(cache_dir: Path, manifest):
    if not cache_dir.is_dir():
        raise RuntimeError(f'Cache directory does not exist: {cache_dir} (run fetch first)')
    repos_dir = cache_dir / 'repos'
    for key, spec in manifest['git_repos'].items():
        repo_git = repos_dir / f'{key}.git'
        commit = spec['commit']
        if not repo_git.is_dir():
            raise RuntimeError(f'Missing cached git repository: {repo_git}')
        typ = run(['git', '-C', str(repo_git), 'cat-file', '-t', commit], capture=True).strip()
        if typ != 'commit':
            raise RuntimeError(f'Pinned commit {commit} not present in {repo_git}')
        for path, want_sha in spec['files'].items():
            got = sha256_bytes(git_show(repo_git, commit, path))
            if got != want_sha:
                raise RuntimeError(f'SHA-256 mismatch in {key}:{path}: got {got}, expected {want_sha}')

    for key, spec in manifest['wiki_snapshots'].items():
        dest = cache_dir / spec['filename']
        if not dest.is_file():
            raise RuntimeError(f'Missing cached wiki snapshot: {dest}')
        got = sha256_file(dest)
        if got != spec['sha256']:
            raise RuntimeError(f'SHA-256 mismatch for {dest}: got {got}, expected {spec["sha256"]}')

    for rel, want_sha in manifest['repo_pins'].items():
        p = REPO_ROOT / rel
        if not p.is_file():
            raise RuntimeError(f'Missing pinned repository file: {p}')
        got = sha256_file(p)
        if got != want_sha:
            raise RuntimeError(f'SHA-256 mismatch for {rel}: got {got}, expected {want_sha}')

    print('CACHE & REPO PINS VERIFIED (OFFLINE).', flush=True)


def make_upstream_reader(cache_dir: Path, manifest):
    bb_git = cache_dir / 'repos/busybeaver.git'
    bb_pin = manifest['git_repos']['busybeaver']['commit']

    @lru_cache(maxsize=None)
    def upstream_lines(path):
        return git_show(bb_git, bb_pin, path).decode('utf-8').splitlines(keepends=True)

    return upstream_lines


def export_busycoq(cache_dir: Path, manifest, dest_dir: Path, coqc: str):
    bc_git = cache_dir / 'repos/busycoq.git'
    bc_pin = manifest['git_repos']['busycoq']['commit']
    dest_dir.mkdir(parents=True, exist_ok=True)
    for mod in BUSYCOQ_CORE:
        (dest_dir / f'{mod}.v').write_bytes(git_show(bc_git, bc_pin, f'verify/{mod}.v'))
    for mod in BUSYCOQ_CORE:
        run([coqc, '-q', '-Q', str(dest_dir), 'BusyCoq', f'{mod}.v'], cwd=dest_dir)


def check_8(cache_dir: Path, manifest):
    lean = resolve_lean(manifest['toolchains']['lean_primary'], 'LEAN_4_36', ['lean-4.36.0', 'lean'])
    r56_lean = REPO_ROOT / 'support/verification/bb-8-2/rank56/lean'
    bb8_lean = HERE / 'bb8/lean'
    with TemporaryDirectory(prefix='bb-rt-8-') as tmp:
        src = Path(tmp) / 'src'
        build = Path(tmp) / 'build'
        src.mkdir()
        build.mkdir()
        for mod in BB8_BASE_FILES:
            shutil.copyfile(r56_lean / f'{mod}.lean', src / f'{mod}.lean')
        for p in bb8_lean.glob('*.lean'):
            shutil.copyfile(p, src / p.name)
        all_out = []
        for mod in BB8_BUILD_ORDER:
            out = run(
                [lean, '-j', '2', '-s', '65536', '-o', str(build / f'{mod}.olean'), f'{mod}.lean'],
                cwd=src,
                env={'LEAN_PATH': str(build)},
                capture=True,
            )
            all_out.append(out)
        joined = ''.join(all_out)
        check_lean_axioms(joined, [
            'PublishedClock.rank56_first_clock',
            'PublishedClock.rank56_first_population',
            'Activity.exact_gain',
            'Activity.strict_first_halt',
            'Activity.score_linear_gain',
            'PublishedClock.quadratic_bracket',
        ])
    run([sys.executable, '-IB', str(HERE / 'bb8/verify_activity.py')])
    run([sys.executable, '-IB', str(HERE / 'bb8/cost.py')])
    print('PASS [8]: Lean 4.36.0 activity proof (49 modules), whole-tape joins, and window cost certificates.')


def check_9(cache_dir: Path, manifest):
    lean16 = resolve_lean(manifest['toolchains']['lean_bb9'], 'LEAN_4_16', ['lean-4.16.0'])
    p6_git = cache_dir / 'repos/bb9_p6.git'
    p6_pin = manifest['git_repos']['bb9_p6']['commit']
    with TemporaryDirectory(prefix='bb-rt-9-') as tmp:
        root = Path(tmp)
        src = root / 'src'
        build = root / 'build'
        (src / 'BB9').mkdir(parents=True)
        (build / 'BB9').mkdir(parents=True)
        for mod in BB9_P6_ORDER:
            (src / f'{mod}.lean').write_bytes(git_show(p6_git, p6_pin, f'lean4/{mod}.lean'))
            run(
                [lean16, '-o', str(build / f'{mod}.olean'), f'{mod}.lean'],
                cwd=src,
                env={'LEAN_PATH': str(build)},
            )
        shutil.copyfile(HERE / 'bb9/R4Activity.lean', src / 'R4Activity.lean')
        out = run(
            [lean16, '-o', str(build / 'R4Activity.olean'), 'R4Activity.lean'],
            cwd=src,
            env={'LEAN_PATH': str(build)},
            capture=True,
        )
        print(out, end='', flush=True)
        check_lean_axioms(out, [
            'BB9.R4Activity.P6_B0_table',
            'BB9.R4Activity.P6_232_table',
            'BB9.R4Activity.P6_B0_G0_table',
            'BB9.R4Activity.R3_1_table',
            'BB9.R4Activity.R4_1_table',
            'BB9.R4Activity.blank_to_K4_sync',
            'BB9.R4Activity.all_six_synchronized_activity_gain',
            'BB9.R4Activity.R4_1_strictly_beats_all_baselines',
        ])
    run([sys.executable, '-IB', str(HERE / 'bb9/verify_r4_standalone.py')])
    print('PASS [9]: Lean 4.16.0 fresh P6 + R4Activity build and standalone 200k-step audit.')


def check_10(cache_dir: Path, manifest):
    bb_git = cache_dir / 'repos/busybeaver.git'
    bb_pin = manifest['git_repos']['busybeaver']['commit']
    champions = cache_dir / manifest['wiki_snapshots']['champions_12384']['filename']
    with TemporaryDirectory(prefix='bb-rt-10-') as tmp:
        n1_dir = Path(tmp)
        for fname in ('BB10_n1.v', 'BB10_n1_bound.v', 'BB10_n1_exact.v', 'BB10_n1_fgh.v'):
            (n1_dir / fname).write_bytes(git_show(bb_git, bb_pin, f'BB10/verify/multifile/{fname}'))
        run([
            sys.executable, '-IB', str(HERE / 'clock10/verify.py'),
            '--n1-dir', str(n1_dir),
            '--blankrun', str(REPO_ROOT / 'support/verification/bb-x-2/ten-parity/BlankRun.v'),
            '--champions', str(champions),
        ])
    print('PASS [10]: n1 syntactic path-cost audit (443 lemmas, 11 crossings, 9 cut increments).')


def check_11(cache_dir: Path, manifest):
    coqc, coqchk, _ = resolve_coq(manifest)
    bb_git = cache_dir / 'repos/busybeaver.git'
    bb_pin = manifest['git_repos']['busybeaver']['commit']
    with TemporaryDirectory(prefix='bb-rt-11-') as tmp:
        root = Path(tmp)
        bc_dir = root / 'BusyCoq'
        c4_dir = root / 'BB8'
        c4_dir.mkdir()
        export_busycoq(cache_dir, manifest, bc_dir, coqc)
        for mod in ('BB112', 'Individual112', 'BB11_C4', 'BB11_C4_bound'):
            (c4_dir / f'{mod}.v').write_bytes(git_show(bb_git, bb_pin, f'BB11/verify_c4/multifile/{mod}.v'))
        c4d_orig = (HERE / 'bb11/BB11_C4D.v').read_text(encoding='utf-8')
        patch_txt = (HERE / 'bb11/coq820.patch').read_text(encoding='utf-8')
        c4d_patched = apply_unified_patch_strict(c4d_orig, patch_txt, 'BB11_C4D.v')
        probe_txt = (HERE / 'bb11/probe_c4d.v').read_text(encoding='utf-8')
        for name, txt in (('BB11_C4D.v', c4d_patched), ('probe_c4d.v', probe_txt)):
            if re.search(r'^\s*(?:Admitted|Axiom|Parameter|Conjecture)\b', txt, re.M):
                raise RuntimeError(f'Forbidden axiom/admit keyword in {name}')
        (c4_dir / 'BB11_C4D.v').write_text(c4d_patched, encoding='utf-8')
        (c4_dir / 'probe_c4d.v').write_text(probe_txt, encoding='utf-8')
        args = ['-Q', str(bc_dir), 'BusyCoq', '-Q', str(c4_dir), 'BB8']
        for mod in ('BB112', 'Individual112', 'BB11_C4', 'BB11_C4_bound', 'BB11_C4D'):
            print(f'BUILD BB8.{mod}', flush=True)
            run([coqc, '-q', *args, f'{mod}.v'], cwd=c4_dir)
        out = run([coqc, '-q', *args, 'probe_c4d.v'], cwd=c4_dir, capture=True)
        closed = out.splitlines().count('Closed under the global context')
        if closed != 11 or 'Axioms:' in out:
            raise RuntimeError(f'Expected 11 closed theorems in probe_c4d.v (got {closed}):\n{out}')
        run([coqchk, '-silent', '-bytecode-compiler', 'yes', *args, 'BB8.BB11_C4D', 'BB8.probe_c4d'], cwd=root)
    print('PASS [11]: C4D time theorem (Coq 8.20.1, 11/11 closed probes, recursive coqchk).')


def check_12_14(cache_dir: Path, manifest):
    coqc, coqchk, coqtop = resolve_coq(manifest)
    lean = resolve_lean(manifest['toolchains']['lean_primary'], 'LEAN_4_36', ['lean-4.36.0', 'lean'])
    bb_git = cache_dir / 'repos/busybeaver.git'
    bb_pin = manifest['git_repos']['busybeaver']['commit']
    champions = cache_dir / manifest['wiki_snapshots']['champions_12384']['filename']
    with TemporaryDirectory(prefix='bb-rt-12-14-') as tmp:
        root = Path(tmp)
        p12_path = root / 'BB12_P12.v'
        p12_path.write_bytes(git_show(bb_git, bb_pin, 'BB12/verify_p12/multifile/BB12_P12.v'))
        bc_dir = root / 'BusyCoq'
        bb14_dir = root / 'BB8'
        bb14_dir.mkdir()
        for mod in ('BB142', 'Individual142', 'BB14_M14_fw3x4'):
            (bb14_dir / f'{mod}.v').write_bytes(git_show(bb_git, bb_pin, f'BB14/verify_m14_fw3x4/multifile/{mod}.v'))
        run([
            sys.executable, '-IB', str(HERE / 'bb12-14/audit.py'),
            '--champions', str(champions),
            '--p12', str(p12_path),
            '--m14', str(bb14_dir / 'BB14_M14_fw3x4.v'),
        ])
        run([lean, '-j1', str(HERE / 'bb12-14/Detours.lean')])
        explicit_src = run([sys.executable, '-IB', str(HERE / 'bb12-14/explicit.py')], capture=True)
        explicit_lean = root / 'Explicit.lean'
        explicit_lean.write_text(explicit_src, encoding='utf-8')
        exp_out = run([lean, '-j1', '-DwarningAsError=true', str(explicit_lean)], capture=True)
        print(exp_out, end='', flush=True)
        check_lean_axioms(exp_out, ['Detours.splice12', 'Detours.splice14', 'Detours.terminal14'])
        export_busycoq(cache_dir, manifest, bc_dir, coqc)
        args = ['-Q', str(bc_dir), 'BusyCoq', '-Q', str(bb14_dir), 'BB8']
        for mod in ('BB142', 'Individual142', 'BB14_M14_fw3x4'):
            print(f'BUILD BB8.{mod}', flush=True)
            run([coqc, '-q', *args, f'{mod}.v'], cwd=bb14_dir)
        run([coqchk, '-silent', '-bytecode-compiler', 'yes', *args, 'BB8.BB14_M14_fw3x4'], cwd=root)
        run([
            sys.executable, '-IB', str(HERE / 'bb12-14/weights.py'),
            '--busycoq-dir', str(bc_dir),
            '--bb14-dir', str(bb14_dir),
            '--coqtop', coqtop,
        ])
    print('PASS [12-14]: P12/M14 finite certificates, kernel Lean splices, fresh BB14 Coq build & 7-K1 weight audit.')


def check_15(cache_dir: Path, manifest):
    bb_git = cache_dir / 'repos/busybeaver.git'
    bb_pin = manifest['git_repos']['busybeaver']['commit']
    champions = cache_dir / manifest['wiki_snapshots']['champions_12384']['filename']
    upstream_lines = make_upstream_reader(cache_dir, manifest)
    w2_proof = REPO_ROOT / 'support/verification/bb-x-2/w2/proof'
    with TemporaryDirectory(prefix='bb-rt-15-') as tmp:
        w2_src = Path(tmp)
        (w2_src / 'BB15_J15_fw13.v').write_bytes(git_show(bb_git, bb_pin, 'BB15/verify/multifile/BB15_J15_fw13.v'))
        (w2_src / 'JZ_UB.v').write_bytes(git_show(bb_git, bb_pin, 'BB17/verify_j17/multifile/JZ_UB.v'))
        shutil.copyfile(w2_proof / 'Joined15.v', w2_src / 'Joined15.v')
        for mod in ('BB15_W2', 'BB15_W2_S', 'BB15_W2_cmp'):
            (w2_src / f'{mod}.v').write_bytes(check_coq.expand(w2_proof / f'{mod}.v.in', upstream_lines))
        run([
            sys.executable, '-IB', str(HERE / 'clock15/verify.py'),
            '--w2-src', str(w2_src),
            '--champions', str(champions),
        ])
    print('PASS [15]: J15_fw13 symbolic stack rules, boot, and W2_S pins.')


def check_16_17(cache_dir: Path, manifest):
    require_libisl(manifest)
    coqc, coqchk, _ = resolve_coq(manifest)
    lean = resolve_lean(manifest['toolchains']['lean_primary'], 'LEAN_4_36', ['lean-4.36.0', 'lean'])
    bb_git = cache_dir / 'repos/busybeaver.git'
    bb_pin = manifest['git_repos']['busybeaver']['commit']
    champions = cache_dir / manifest['wiki_snapshots']['champions_12384']['filename']
    upstream_lines = make_upstream_reader(cache_dir, manifest)
    g45_root = REPO_ROOT / 'support/verification/bb-x-2/g45'
    with TemporaryDirectory(prefix='bb-rt-16-17-') as tmp:
        root = Path(tmp)
        g45_src = root / 'g45_src'
        pred_dir = root / 'pred'
        g45_src.mkdir()
        pred_dir.mkdir()
        for mod in ('G45Q16', 'G45Q17', 'BB16_G6', 'BB16_G6_cmp'):
            (g45_src / f'{mod}.v').write_bytes(check_coq.expand(g45_root / 'machines' / f'{mod}.v.in', upstream_lines))
        for fname in ('BB16_J16_w2.v', 'BB17_J17_w2_champ.v'):
            (pred_dir / fname).write_bytes(git_show(bb_git, bb_pin, f'BB17/verify_j17/multifile/{fname}'))
        run([sys.executable, '-IB', str(HERE / 'clock45/replay.py'), '--g45-src', str(g45_src)])
        run([sys.executable, '-IB', str(HERE / 'clock45/certificate.py'), '--g45-src', str(g45_src)])
        run([
            sys.executable, '-IB', str(HERE / 'wiki45/verify.py'),
            '--champions', str(champions),
            '--pred-dir', str(pred_dir),
        ])
        run([sys.executable, '-IB', str(HERE / 'check-wiki45/spot.py'), '--champions', str(champions)])
        run([sys.executable, '-IB', str(HERE / 'predecessor_clock.py')])
        cj_out = run([lean, '-j1', '-DwarningAsError=true', str(HERE / 'ClockJoin.lean')], capture=True)
        print(cj_out, end='', flush=True)
        check_lean_axioms(cj_out, ['MoveJoin.clocks', 'MoveJoin.strict', 'MoveJoin.pathBudget'])

        # Fresh Coq 8.20.1 build for overhead/Absorb.v & PredecessorBudget.v (old16_clock, old17_clock)
        bc_dir = root / 'BusyCoq'
        bb8_dir = root / 'BB8'
        ov_dir = root / 'Overhead'
        bb8_dir.mkdir()
        ov_dir.mkdir()
        export_busycoq(cache_dir, manifest, bc_dir, coqc)
        for mod in ('BB162', 'Individual162', 'BB172', 'Individual172', 'JZ_UB'):
            (bb8_dir / f'{mod}.v').write_bytes(git_show(bb_git, bb_pin, f'BB17/verify_j17/multifile/{mod}.v'))
        for mod in ('BB16_G6', 'BB16_G6_cmp'):
            shutil.copyfile(g45_src / f'{mod}.v', bb8_dir / f'{mod}.v')
        for mod in ('Absorb', 'PredecessorBudget'):
            shutil.copyfile(HERE / 'overhead' / f'{mod}.v', ov_dir / f'{mod}.v')
        args = ['-Q', str(bc_dir), 'BusyCoq', '-Q', str(bb8_dir), 'BB8', '-Q', str(ov_dir), 'Overhead']
        for mod in ('BB162', 'Individual162', 'BB172', 'Individual172', 'JZ_UB', 'BB16_G6', 'BB16_G6_cmp'):
            print(f'BUILD BB8.{mod}', flush=True)
            run([coqc, '-q', *args, f'{mod}.v'], cwd=bb8_dir)
        out1 = run([coqc, '-q', *args, 'Absorb.v'], cwd=ov_dir, capture=True)
        out2 = run([coqc, '-q', *args, 'PredecessorBudget.v'], cwd=ov_dir, capture=True)
        out = out1 + out2
        print(out, end='', flush=True)
        if out.splitlines().count('Closed under the global context') != 3 or 'Axioms:' in out:
            raise RuntimeError(f'Expected 3 closed arithmetic theorems in Overhead:\n{out}')
        run([coqchk, '-silent', '-bytecode-compiler', 'yes', *args, 'Overhead.PredecessorBudget'], cwd=root)
    print('PASS [16-17]: G45 & J16/J17 ISL word certificates, spot checks, ClockJoin.lean, and Coq predecessor budgets.')


def check_18(cache_dir: Path, manifest):
    coqc, coqchk, _ = resolve_coq(manifest)
    champions = cache_dir / manifest['wiki_snapshots']['champions_12384']['filename']
    upstream_lines = make_upstream_reader(cache_dir, manifest)
    r45d_proof = REPO_ROOT / 'support/verification/bb-x-2/r4-5d/proof'
    with TemporaryDirectory(prefix='bb-rt-18-') as tmp:
        root = Path(tmp)
        bc_dir = root / 'BusyCoq'
        n18_dir = root / 'New18'
        n18_dir.mkdir()
        export_busycoq(cache_dir, manifest, bc_dir, coqc)
        for mod in ('BB182', 'Individual182', 'BB18_R4_5D'):
            (n18_dir / f'{mod}.v').write_bytes(check_coq.expand(r45d_proof / f'{mod}.v.in', upstream_lines))
        run([
            sys.executable, '-IB', str(HERE / 'clock18/replay.py'),
            '--r45d-v', str(n18_dir / 'BB18_R4_5D.v'),
            '--individual-v', str(bc_dir / 'Individual.v'),
            '--champions', str(champions),
        ])
        args = ['-Q', str(bc_dir), 'BusyCoq', '-Q', str(n18_dir), 'New18']
        for mod in ('BB182', 'Individual182', 'BB18_R4_5D'):
            print(f'BUILD New18.{mod}', flush=True)
            run([coqc, '-q', *args, f'{mod}.v'], cwd=n18_dir)
        shutil.copyfile(HERE / 'clock18/assumptions.v', root / 'assumptions.v')
        out = run([coqc, '-q', *args, 'assumptions.v'], cwd=root, capture=True)
        print(out, end='', flush=True)
        if out.splitlines().count('Closed under the global context') != 7 or 'Axioms:' in out:
            raise RuntimeError(f'Expected 7 closed theorems in clock18/assumptions.v:\n{out}')
        run([coqchk, '-silent', '-bytecode-compiler', 'yes', *args, 'New18.BB18_R4_5D'], cwd=root)
    print('PASS [18]: roromachine14 audit, fresh BB18_R4_5D build, 7 closed assumptions, and recursive coqchk.')


def check_19(cache_dir: Path, manifest):
    coqc, coqchk, _ = resolve_coq(manifest)
    champions = cache_dir / manifest['wiki_snapshots']['champions_12384']['filename']
    upstream_lines = make_upstream_reader(cache_dir, manifest)
    r45d_proof = REPO_ROOT / 'support/verification/bb-x-2/r4-5d/proof'
    ref19_dir = HERE / 'reference19'
    with TemporaryDirectory(prefix='bb-rt-19-') as tmp:
        root = Path(tmp)
        bc_dir = root / 'BusyCoq'
        n18_dir = root / 'New18'
        n18_dir.mkdir()
        export_busycoq(cache_dir, manifest, bc_dir, coqc)
        (n18_dir / 'BB182.v').write_bytes(check_coq.expand(ref19_dir / 'New18/BB182.v.in', upstream_lines))
        (n18_dir / 'Individual182.v').write_bytes(check_coq.expand(r45d_proof / 'Individual182.v.in', upstream_lines))
        (root / 'Core.v').write_bytes(check_coq.expand(ref19_dir / 'Core.v.in', upstream_lines))
        shutil.copyfile(ref19_dir / 'Halt.v', root / 'Halt.v')
        shutil.copyfile(ref19_dir / 'Algebra.v', root / 'Algebra.v')

        run([
            sys.executable, '-IB', str(ref19_dir / 'windows.py'),
            '--core', str(root / 'Core.v'),
            '--champions', str(champions),
        ])
        args = ['-Q', str(bc_dir), 'BusyCoq', '-Q', str(n18_dir), 'New18']
        for mod in ('BB182', 'Individual182'):
            print(f'BUILD New18.{mod}', flush=True)
            run([coqc, '-q', *args, f'{mod}.v'], cwd=n18_dir)
        print('BUILD Core', flush=True)
        run([coqc, '-q', *args, 'Core.v'], cwd=root)
        print('BUILD Halt', flush=True)
        out_h = run([coqc, '-q', *args, 'Halt.v'], cwd=root, capture=True)
        print('BUILD Algebra', flush=True)
        out_a = run([coqc, '-q', *args, 'Algebra.v'], cwd=root, capture=True)
        out = out_h + out_a
        print(out, end='', flush=True)
        if out.splitlines().count('Closed under the global context') != 2 or 'Axioms:' in out:
            raise RuntimeError(f'Expected 2 closed theorems (reference19_blank_halts, Algebra.phi):\n{out}')
        run([coqchk, '-silent', '-bytecode-compiler', 'yes', *args, 'Halt', 'Algebra'], cwd=root)
    run([sys.executable, '-IB', str(HERE / 'bb19/proof.py')])
    print('PASS [19]: reference19 blank halting (Coq 8.20.1 + coqchk) and bb19 5-detour transfer.')


def check_20(cache_dir: Path, manifest):
    hzy_git = cache_dir / 'repos/hzy.git'
    hzy_pin = manifest['git_repos']['hzy']['commit']
    champions = cache_dir / manifest['wiki_snapshots']['champions_12384']['filename']
    hzy_ref = git_show(hzy_git, hzy_pin, 'bb20/root-20.bbchallenge.txt').decode('utf-8').strip()
    wiki_text = champions.read_text(encoding='utf-8')
    row20 = wiki_text.split('|BB(20)\n', 1)[1].split('|-', 1)[0]
    m = re.search(r'\{\{TM\|([^|]+)\|', row20)
    assert m and m[1] == hzy_ref, 'BB(20) wiki row disagrees with pinned hzyhhzy literal'
    run([sys.executable, '-IB', str(HERE / 'pair20.py')])
    run([sys.executable, '-IB', str(HERE / 'bb20/check.py')])
    print('PASS [20]: hzyhhzy literal identity, 27-port domain replay (pair20), and standalone safety proof (bb20).')


def check_21(cache_dir: Path, manifest):
    lean = resolve_lean(manifest['toolchains']['lean_primary'], 'LEAN_4_36', ['lean-4.36.0', 'lean'])
    hzy_git = cache_dir / 'repos/hzy.git'
    hzy_pin = manifest['git_repos']['hzy']['commit']
    champions = cache_dir / manifest['wiki_snapshots']['champions_12384']['filename']
    out = run([lean, '-j1', '-DwarningAsError=true', str(HERE / 'bb21/Transfer.lean')], capture=True)
    print(out, end='', flush=True)
    check_lean_axioms(out, ['HChange.prefix_delay', 'HChange.blank_transfer'])
    if "'HChange.blank_transfer' does not depend on any axioms" not in out:
        raise RuntimeError(f'Expected axiom-free HChange.blank_transfer:\n{out}')
    with TemporaryDirectory(prefix='bb-rt-21-') as tmp:
        hzy_ref = Path(tmp) / 'relay-21.bbchallenge.txt'
        hzy_ref.write_bytes(git_show(hzy_git, hzy_pin, 'bb21/relay-21.bbchallenge.txt'))
        run([
            sys.executable, '-IB', str(HERE / 'bb21/prefix.py'),
            '--champions', str(champions),
            '--hzy-ref', str(hzy_ref),
        ])
    print('PASS [21]: Lean 4.36.0 axiom-free H1 transfer + 1,000,000-step finite visit count.')


def check_joins(cache_dir: Path, manifest):
    champions = cache_dir / manifest['wiki_snapshots']['champions_12384']['filename']
    run([sys.executable, '-IB', str(HERE / 'joins.py'), '--champions', str(champions), '--check'])
    print('PASS [joins]: 19/20/21 cross-proof literal identity and one-move alternate starts.')


def check_audit(cache_dir: Path, manifest):
    audit_dir = HERE / 'audit'
    for script in ('identities.py', 'contexts.py', 'controls.py', 'replay.py'):
        run([sys.executable, '-IB', str(audit_dir / script)], cwd=audit_dir)
    print('PASS [audit]: independent 19-21 literal, context, control, and prefix replays.')


def check_other_times(cache_dir: Path, manifest):
    lean = resolve_lean(manifest['toolchains']['lean_primary'], 'LEAN_4_36', ['lean-4.36.0', 'lean'])
    champions = cache_dir / manifest['wiki_snapshots']['champions_12384']['filename']
    run([sys.executable, '-IB', str(HERE / 'other-times/check.py'), '--champions', str(champions)])
    out = run([lean, '-j1', '-DwarningAsError=true', str(HERE / 'other-times/Suffix.lean')], capture=True)
    print(out, end='', flush=True)
    check_lean_axioms(out, ['ExitClock.exactExit', 'ExitClock.physicalFloor'])
    print('PASS [other-times]: wiki/bb-x-2 bindings, synchronized prefixes, C4 maps, and Suffix.lean.')


def check_inventory(cache_dir: Path, manifest):
    champions = cache_dir / manifest['wiki_snapshots']['champions_12384']['filename']
    run([sys.executable, '-IB', str(HERE / 'inventory.py'), '--champions', str(champions), '--check'])
    print('PASS [inventory]: all 13 runtime-rows.tsv rows regenerated and matched byte-for-byte.')


DISPATCH = {
    '8': check_8,
    '9': check_9,
    '10': check_10,
    '11': check_11,
    '12-14': check_12_14,
    '15': check_15,
    '16-17': check_16_17,
    '18': check_18,
    '19': check_19,
    '20': check_20,
    '21': check_21,
    'joins': check_joins,
    'audit': check_audit,
    'other-times': check_other_times,
    'inventory': check_inventory,
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='cmd', required=True)

    p_fetch = sub.add_parser('fetch', help='fetch pinned upstream commits and wiki rev. 12384 into cache')
    p_fetch.add_argument('--cache', type=Path, required=True, help='directory for fetched read-only inputs')

    p_vc = sub.add_parser('verify-cache', help='verify cached pinned inputs offline')
    p_vc.add_argument('--cache', type=Path, required=True)

    p_chk = sub.add_parser('check', help='run one or more runtime verification targets offline')
    p_chk.add_argument('targets', nargs='+', choices=ALL_TARGETS)
    p_chk.add_argument('--cache', type=Path, required=True)

    p_all = sub.add_parser('all', help='run every runtime verification target offline')
    p_all.add_argument('--cache', type=Path, required=True)

    args = parser.parse_args()
    manifest = load_manifest()
    cache_dir = args.cache.resolve()

    if args.cmd == 'fetch':
        fetch_cache(cache_dir, manifest)
        return
    if args.cmd == 'verify-cache':
        verify_cache(cache_dir, manifest)
        return

    verify_cache(cache_dir, manifest)
    targets = ALL_TARGETS if args.cmd == 'all' else args.targets
    for t in targets:
        print(f'\n=== TARGET: {t} ===', flush=True)
        DISPATCH[t](cache_dir, manifest)
    print(f'\nALL REQUESTED TARGETS PASSED ({len(targets)}): {", ".join(targets)}')


if __name__ == '__main__':
    main()
