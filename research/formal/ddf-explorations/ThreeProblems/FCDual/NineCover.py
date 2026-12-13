"""Exact replay of nine-point positive certificates and embeddings into ten points.

Build RootVerifier.cpp as .build/root.exe. Run this script with --cases followed
by one or more files of decimal-mask families. Each input line gives a block
count and that many distinct masks on ten points. By default the targets are
the 77 subjects stored under FCPositive. Only their block masks are read.
The ten-point proof trees and their weights are never used by this verifier.

Each weight vector is replayed using integer arithmetic and exhaustive branching.
The sixth entry in Weights9.txt is Mingchang Liu's atlas_299, obtained from
https://github.com/michaeliu4/frankl-complete-four-sets/tree/main/common_pair
and checked here with a separate proof search. The other entries were selected
by solving restricted weight problems, then verified against every stable test.

An embedding check uses only the combinatorics of the masks. A union-closed
extension of a ten-point family containing a nine-point certificate is already
an extension of that certificate, with all other points treated as auxiliaries.
The enumeration providing the input families is a separate step.
"""
from __future__ import annotations

import argparse
from collections import Counter
import gzip
import json
from pathlib import Path
import re
import subprocess
import tempfile

BASE = Path(__file__).resolve().parent
BUILD = BASE / '.build'


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def validate(masks, n):
    require(0 < len(masks) == len(set(masks)), 'empty or repeated blocks')
    require(all(0 <= s < 1 << n and s.bit_count() == 4 for s in masks), 'bad block')


def certificates():
    result = []
    for line in (BASE / 'Weights9.txt').read_text(encoding='utf-8-sig').splitlines():
        n, *data = map(int, line.split())
        weights, m, masks = data[:n], data[n], data[n+1:]
        require(n == 9 and len(masks) == m, 'certificate dimensions')
        require(sum(weights) > 0 and min(weights) >= 0, 'invalid weights')
        validate(masks, n)
        result.append((line, masks))
    require(len(result) == 13, 'wrong number of weight records')
    return result


def replay(records, verifier):
    nodes = leaves = 0
    with tempfile.TemporaryDirectory(dir=BUILD) as directory:
        path = Path(directory) / 'instance.txt'
        for index, (line, _) in enumerate(records, 1):
            path.write_text(line + '\n', encoding='ascii')
            run = subprocess.run([str(verifier), str(path), '2000000', '1'],
                                 text=True, capture_output=True, check=False)
            match = re.fullmatch(r'PASS nodes (\d+) leaves (\d+) depth (\d+) seconds [0-9.e+-]+',
                                 run.stdout.strip())
            if run.returncode or not match:
                raise RuntimeError((index, run.returncode, run.stdout, run.stderr))
            nodes += int(match[1])
            leaves += int(match[2])
            print(f'{index} {run.stdout.strip()}', flush=True)
    print(f'PASS {len(records)} weight records, {nodes} nodes, {leaves} leaves', flush=True)


def image(mask, permutation):
    return sum(1 << j for i, j in enumerate(permutation) if mask >> i & 1)


def embedding(source, target):
    """Assign vertices while comparing exact traces on the assigned coordinates.

    At every stage each bucket holds source and target edges with the same
    trace. More source edges in a bucket than target edges makes an injection
    impossible. Successful assignments are independently checked below.
    """
    degree = lambda i: sum(s >> i & 1 for s in source)
    order = sorted(range(9), key=degree, reverse=True)
    permutation = [-1] * 9

    def search(depth, buckets, available):
        if depth == 9:
            return tuple(permutation)
        i = order[depth]
        for j in available:
            children = []
            for old, new in buckets:
                yes = [s for s in old if s >> i & 1]
                matches = [t for t in new if t >> j & 1]
                if len(yes) > len(matches) or len(old) - len(yes) > len(new) - len(matches):
                    break
                if yes:
                    children.append((yes, matches))
                if len(old) > len(yes):
                    children.append(([s for s in old if not s >> i & 1],
                                     [t for t in new if not t >> j & 1]))
            else:
                permutation[i] = j
                found = search(depth + 1, children, available - {j})
                if found is not None:
                    return found
        return None

    return search(0, [(source, target)], set(range(10)))


def read_targets(cases):
    if cases:
        for path in cases:
            rows = []
            for line in path.read_text(encoding='utf-8-sig').splitlines():
                m, *target = map(int, line.split())
                require(m == len(target), 'target size mismatch')
                rows.append(target)
            require(rows, f'empty case file {path}')
            yield path.name, rows
        return
    subjects = set()
    for name in ('priority', 'degreeSeven', 'twentyA', 'twentyB'):
        path = BASE.parent / 'FCPositive' / f'{name}.json.gz'
        rows = []
        with gzip.open(path, 'rt', encoding='utf-8') as stream:
            for record in json.load(stream):
                masks = record['masks']
                require(record['n'] == 10 and all(type(s) is int for s in masks),
                        'invalid ten-point subject')
                key = tuple(sorted(masks))
                require(key not in subjects, 'repeated subject')
                subjects.add(key)
                rows.append(masks)
        yield path.name, rows
    require(Counter(map(len, subjects)) == {20: 75, 21: 2}, 'wrong subject counts')


def cover(records, cases, verbose):
    total = 0
    histogram = Counter()
    for name, rows in read_targets(cases):
        for number, target in enumerate(rows, 1):
            validate(target, 10)
            for index, (_, source) in enumerate(records, 1):
                permutation = embedding(source, target)
                if permutation is None:
                    continue
                require(len(permutation) == len(set(permutation)) == 9, 'injection size')
                require(set(permutation) <= set(range(10)), 'injection range')
                require({image(a, permutation) for a in source} <= set(target), 'bad embedding')
                histogram[index] += 1
                if verbose:
                    print(name, number, index, *permutation)
                total += 1
                break
            else:
                raise ValueError(('uncovered target', name, number, target))
        print(f'All {len(rows)} embeddings checked in {name}', flush=True)
    print(f'Checked {total} embeddings. Counts by certificate {dict(sorted(histogram.items()))}',
          flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cases', nargs='+', type=Path)
    parser.add_argument('--show-maps', action='store_true')
    parser.add_argument('--verifier', type=Path, default=BUILD / 'root.exe')
    args = parser.parse_args()
    records = certificates()
    cover(records, args.cases, args.show_maps)
    replay(records, args.verifier.resolve(strict=True))


if __name__ == '__main__':
    main()

