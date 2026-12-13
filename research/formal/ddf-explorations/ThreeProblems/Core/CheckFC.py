"""Independent branch replay. Compile Core/FCBranch.cpp first as Core/.build/replay.exe.
Run with one or more proof archives, one obligatory record per family.
Optional --cases files hold counts followed by decimal generator masks.
"""
import argparse
import gzip
import json
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from subprocess import run
import tempfile

BASE = Path(__file__).resolve().parent
SCRATCH = BASE / '.build'


def verify(record):
    n, g, w, tree = (record[k] for k in ('n', 'masks', 'weights', 'tree'))
    if type(n) is not int or len(w) != n or any(type(x) is not int for x in g + w + tree):
        raise ValueError('record format')
    if n > 10 or n < 4 or not 1 <= len(g) <= 210:
        raise ValueError('weight or ground size')
    src = ' '.join(map(str, (n, len(g), *g, *w))) + '\n'
    with tempfile.TemporaryDirectory(dir=SCRATCH) as tmp:
        path = Path(tmp) / 'replay.tree'
        path.write_text(' '.join(map(str, tree)) + '\n', encoding='ascii')
        p = run([str(SCRATCH / 'replay.exe'), str(path)], input=src,
                capture_output=True, text=True, check=False)
        if p.returncode != 0 or not p.stdout.startswith(f'PASS {len(tree)} nodes,'):
            raise ValueError((p.stdout, p.stderr, g))
    return tuple(sorted(g)), len(tree)


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument('archives', type=Path, nargs='+')
    args.add_argument('--cases', type=Path, nargs='+')
    args.add_argument('--threads', type=int, default=2)
    opt = args.parse_args()
    proved = set()
    total = count = 0
    for bundle in opt.archives:
        with gzip.open(bundle, 'rt', encoding='utf-8') as file:
            records = json.load(file)
        if not records:
            raise ValueError('empty input')
        with ThreadPoolExecutor(max_workers=opt.threads) as executor:
            for family, size in executor.map(verify, records):
                total += size
                count += 1
                proved.add(family)
                print(f'{count} PASS {len(family)} blocks, {size} nodes', flush=True)
    if opt.cases:
        needed = set()
        for path in opt.cases:
            for line in path.read_text(encoding='utf-8-sig').splitlines():
                m, *g = map(int, line.split())
                if m != len(g):
                    raise ValueError('family count')
                needed.add(tuple(sorted(g)))
        if not needed or needed - proved:
            raise ValueError(('uncovered families', len(needed - proved)))
        print(f'All {len(needed)} requested labeled families covered')
    print(f'PASS {count} records, {len(proved)} distinct families, {total} nodes')


if __name__ == '__main__':
    main()
