"""Source-only replay for the W2, G45 and 5D notes. maxilism | CC BY 4.0."""
import argparse
from functools import lru_cache
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

PINS = {
    'busycoq': ('meithecatte/busycoq', 'bd2e36f6aa204eb011742d2ca6c8741102b2e59e', 'BUSYCOQ_REPO'),
    'upstream': ('jeff87654/busy-beaver', '830ef24141c48b7e779e4d8a024440ea6e36c26f', 'BB_REPO'),
}

def expand(template, lines_of):
    """Import inclusive line ranges from pinned Git blobs; no shell or eval."""
    header, *lines = template.read_text().splitlines(keepends=True)
    expected = re.fullmatch(r'\(\*%sha256 ([0-9a-f]{64}) \*\)\n', header)
    if not expected:
        raise ValueError(f'missing source digest: {template.name}')
    result = []
    for line in lines:
        if not line.startswith('(*%'):
            result.append(line)
            continue
        directive = re.fullmatch(r'\(\*%include ([\w/.-]+\.v) (\d+):(\d+)((?: [\w\x27]+=[\w.\x27]+)*) \*\)\n', line)
        if not directive:
            raise ValueError(f'bad source directive: {line}')
        path, lo, hi, renames = directive.groups()
        source = lines_of(path)
        if not 1 <= int(lo) <= int(hi) <= len(source):
            raise ValueError(f'invalid line range: {line}')
        block = ''.join(source[int(lo)-1:int(hi)])
        names = dict(pair.split('=') for pair in renames.split())
        if names:
            block = re.sub(r"[A-Za-z_][A-Za-z_0-9']*", lambda m: names.get(m[0], m[0]), block)
        result.append(block)
    data = ''.join(result).encode()
    if hashlib.sha256(data).hexdigest() != expected[1]:
        raise ValueError(f'wrong reconstructed source digest: {template.name}')
    return data


def main(plan, export=None):
    rows = [s.split() for s in plan.read_text().splitlines() if s.strip() and not s.startswith('#')]
    end, *theorems = rows.pop()
    if end != 'theorems' or not theorems:
        raise ValueError('expected named acceptance theorems')
    rows.insert(0, ['BusyCoq', 'busycoq:verify', 'LibTactics', 'Helper', 'TM', 'Compute', 'Flip', 'Permute', 'Individual'])
    modules = sorted({t.rsplit('.', 1)[0] for t in theorems})
    sp.run(['coqc', '--version'], check=True)
    with TemporaryDirectory(prefix='bb-coq-') as tmp:
        root = Path(tmp)
        repos = {}
        for key, (slug, pin, env) in PINS.items():
            repo = os.environ.get(env)
            if not repo:
                repo = root / (key + '.git')
                sp.run(['git', 'init', '--bare', '--quiet', repo], check=True)
                sp.run(['git', '-C', repo, 'fetch', '--quiet', '--depth=1', 'https://github.com/' + slug + '.git', pin], check=True)
            repos[key] = (repo, pin)
        @lru_cache(maxsize=None)
        def upstream_lines(path):
            repo, pin = repos['upstream']
            return sp.check_output(['git', '-C', repo, 'show', f'{pin}:{path}']).decode().splitlines(keepends=True)

        if export is not None:
            export.mkdir()  # Never overwrite an existing tree.
        args = []
        for ns in sorted({r[0] for r in rows}):
            (root / ns).mkdir(); args.extend(['-Q', str(root / ns), ns])
        for ns, src, *files in rows:
            for name in files:
                target = root / ns / (name + '.v')
                if target.exists():
                    raise ValueError('duplicate module: ' + ns + '.' + name)
                if ':' in src:
                    tag, path = src.split(':', 1); repo, pin = repos[tag]
                    data = sp.check_output(['git', '-C', repo, 'show', f'{pin}:{path}/{target.name}'])
                else:
                    local = plan.parent / src / target.name
                    template = local.with_suffix('.v.in')
                    if local.exists() == template.exists():
                        raise ValueError(f'expected exactly one of {local.name} and {template.name}')
                    data = local.read_bytes() if local.exists() else expand(template, upstream_lines)
                target.write_bytes(data)
                if export is not None:
                    (export / ns).mkdir(exist_ok=True)
                    shutil.copyfile(target, export / ns / target.name)
                print('BUILD', ns + '.' + name, flush=True)
                sp.run(['coqc', *args, target.name], cwd=target.parent, check=True)
        audit = root / 'Assumptions.v'
        audit.write_text('Require ' + ' '.join(modules) + '.\n' + ''.join(f'Print Assumptions {t}.\n' for t in theorems))
        output = sp.check_output(['coqc', *args, audit.name], cwd=root, text=True)
        print(output, end='', flush=True)
        if output.splitlines().count('Closed under the global context') != len(theorems):
            raise RuntimeError('a named theorem is not closed')
        sp.run(['coqchk', '-silent', '-bytecode-compiler', 'yes', *args, *modules], cwd=root, check=True)
        print('KERNEL VERIFIED:', ', '.join(theorems))

if __name__ == '__main__':
    os.environ.setdefault('OCAMLRUNPARAM', 'd=1,o=40')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('plan', type=Path)
    parser.add_argument('--export-sources', type=Path, metavar='NEW_DIR', help='keep reconstructed .v sources for inspection')
    options = parser.parse_args()
    main(options.plan.resolve(), options.export_sources)
