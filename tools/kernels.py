#!/usr/bin/env python3
"""Check the public theorems using the checkers in Lean 4.36.

By default build an NDJSON export from the local project. With --input,
read an existing .ndjson or .ndjson.xz and skip Lake and mathlib altogether.
All checkers are run on the very same uncompressed file.
"""
from argparse import ArgumentParser
from hashlib import sha256
import json
import lzma
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from audit import ALLOWED, EXPECTED, ROOT

TARGETS = {'Dissections.' + item for item in EXPECTED}
CHECKERS = ('con-leche', 'con-ron', 'nanoda_bin', 'leanchecker', 'leanchecker-paranoid', 'lean4lean')


def inspect(path):
    names = {0: ''}
    axioms, theorems = set(), set()
    digest = sha256()
    with path.open('rb') as stream:
        for line in stream:
            digest.update(line)
            # Index the name table and declarations only. The complete file,
            # including all expression records, is read by each kernel.
            if line.startswith(b'{"in":'):
                row = json.loads(line)
                field, value = ('str', 'str') if 'str' in row else ('num', 'i')
                entry = row[field]
                parent = names[entry['pre']]
                names[row['in']] = (parent + '.' if parent else '') + str(entry[value])
            elif line.startswith(b'{"axiom":'):
                axioms.add(names[json.loads(line)['axiom']['name']])
            elif line.startswith(b'{"thm":'):
                theorems.add(names[json.loads(line)['thm']['name']])
    if axioms != ALLOWED:
        raise ValueError('unexpected axiom inventory: ' + repr(axioms))
    if TARGETS - theorems:
        raise ValueError('missing theorems: ' + repr(TARGETS - theorems))
    print(f'{len(TARGETS)} requested theorems present. Axioms: {sorted(axioms)}')
    print('Uncompressed SHA-256:', digest.hexdigest(), flush=True)


def run_kernel(name, binary, path, tmp):
    opts = {'leanchecker': ['--from-export'], 'leanchecker-paranoid': ['--from-export'],
            'lean4lean': ['--import']}
    argument = path
    if name == 'nanoda_bin':
        argument = tmp/'nanoda.json'
        argument.write_text(json.dumps(dict(
            use_stdin=False, export_file_path=str(path), permitted_axioms=sorted(ALLOWED),
            unpermitted_axiom_hard_error=True, num_threads=3,
            nat_extension=True, string_extension=True)))
    print('Checking with', name, flush=True)
    subprocess.run([binary, *opts.get(name, []), argument], check=True)
    print('PASS', name, flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--input', type=Path, help='check the supplied export without Lake')
    parser.add_argument('--save', type=Path, help='write the accepted export as .ndjson.xz')
    parser.add_argument('--only', nargs='+', choices=CHECKERS, help='run only these checkers')
    args = parser.parse_args()
    if args.save and not args.save.name.endswith('.ndjson.xz'):
        parser.error('--save expects a .ndjson.xz path')
    if args.save and args.save.exists():
        parser.error('refusing to replace an existing export')
    if os.name == 'posix':
        import resource
        limit, hard = resource.getrlimit(resource.RLIMIT_STACK)
        target = 64 * 1024**2
        if hard != resource.RLIM_INFINITY:
            target = min(hard, target)
        if limit != resource.RLIM_INFINITY and limit < target:
            resource.setrlimit(resource.RLIMIT_STACK, (target, hard))
    prefix = subprocess.check_output(['lean', '--print-prefix'], cwd=ROOT, text=True).strip()
    bindir = Path(prefix)/'bin'
    print(subprocess.check_output([bindir/'lean', '--version'], cwd=ROOT, text=True).strip())
    with TemporaryDirectory(prefix='dissections-') as dirname:
        tmp = Path(dirname)
        path = tmp/'proof.ndjson'
        if args.input:
            reader = lzma.open if args.input.suffix == '.xz' else open
            with reader(args.input, 'rb') as f, path.open('wb') as out:
                shutil.copyfileobj(f, out)
        else:
            subprocess.run(['lake', 'build'], cwd=ROOT, check=True)
            with path.open('wb') as out:
                subprocess.run(['lake', 'env', 'leanexport', 'Dissections', '--', *sorted(TARGETS)],
                               cwd=ROOT, check=True, stdout=out)
        inspect(path)
        for name in args.only or CHECKERS:
            run_kernel(name, bindir/name, path, tmp)
        if args.save:
            with path.open('rb') as f, lzma.open(args.save, 'xb', preset=4) as out:
                shutil.copyfileobj(f, out)
        print('All selected checkers accepted the same export.')


if __name__ == '__main__':
    main()
