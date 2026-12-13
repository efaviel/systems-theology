"""Replay the two positive common-pair rectangle certificates on Windows.

Run from this directory with native Python and clang++. All
generated executables and expanded trees belong in the local .build.
"""
import argparse
import gzip
import hashlib
import os
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
THREE = HERE.parent
SCRATCH = HERE / '.build' / 'PairRectangle'
CASES = [
    ('K35', 3, 5, (15, 15, 10, 10, 10, 8, 8, 8, 8, 8),
     '4e882ab552bdf491e679e5b281e61ab4ada373122a4da646bfc188b55ab5a56b'),
    ('K44', 4, 4, (3, 3, 2, 2, 2, 2, 2, 2, 2, 2),
     'af133614a0c9e4a87b296abd4bfc51dd711e4850e144df7c43233d2bea93f97e'),
]


def checkout():
    root = Path(__file__).resolve().parents[4]
    if THREE != root / 'formal' / 'ddf-explorations' / 'ThreeProblems':
        raise ValueError(f'noncanonical source directory {THREE}')


def build(source, output):
    env = os.environ | {'TMP': str(SCRATCH), 'TEMP': str(SCRATCH)}
    subprocess.run(['clang++', '-std=c++20', '-O2', str(source), '-o', str(output)],
                   cwd=SCRATCH, env=env, check=True)


def replay(args, inp=None):
    run = subprocess.run([str(x) for x in args], input=inp, text=True, capture_output=True)
    final = run.stdout.strip().splitlines()[-1:] or ['']
    if run.returncode or not final[0].startswith('PASS nodes '):
        raise RuntimeError(f'{args}: {final[0]} {run.stderr[-1200:]}')
    return final[0]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--independent', action='store_true',
                        help='also solve from scratch with the rooted checker')
    args = parser.parse_args()
    checkout()
    SCRATCH.mkdir(parents=True, exist_ok=True)
    direct = SCRATCH / 'RectangleFlow.exe'
    rooted = SCRATCH / 'RectangleRoot.exe'
    build(THREE / 'FCPositive' / 'proof.cpp', direct)
    if args.independent:
        build(THREE / 'FCDual' / 'RootVerifier.cpp', rooted)
    for name, a, b, weights, digest in CASES:
        blocks = [3 | (1 << i) | (1 << j)
                  for i in range(2, 2+a) for j in range(2+a, 2+a+b)]
        assert len(set(blocks)) == a*b and all(x.bit_count() == 4 for x in blocks)
        assert len(weights) == a+b+2
        data = gzip.decompress((HERE / (name + '.tree.gz')).read_bytes())
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f'{name} expanded search tree failed its hash')
        tree = SCRATCH / (name + '.tree')
        tree.write_bytes(data)
        inp = ' '.join(map(str, [a+b+2, len(blocks), *blocks, *weights]))
        print(name, 'stored certificate', replay([direct, 'check', tree], inp), flush=True)
        if args.independent:
            inp_root = SCRATCH / (name + '.root-input')
            inp_root.write_text(' '.join(map(str, [a+b+2, *weights, len(blocks), *blocks])),
                                encoding='ascii')
            print(name, 'independent search', replay([rooted, inp_root, 3000000, 1]), flush=True)


if __name__ == '__main__':
    main()
