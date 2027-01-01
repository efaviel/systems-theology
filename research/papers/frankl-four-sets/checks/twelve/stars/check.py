"""Generate the complement of the local two-star tests, up to relabeling."""
from collections import Counter
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE / 'data'
X, A, B = 512, 1024, 2048

def bits(t):
    while t:
        yield t & -t
        t &= t - 1

def triples(points):
    return [sum(t) for t in combinations(bits(points), 3)]

def families(file):
    for line in (DATA / file).read_text(encoding='utf-8-sig').splitlines():
        m, *f = map(int, line.split())
        assert len(f) == len(set(f)) == m and all(e.bit_count() == 4 for e in f)
        yield f

def star(c):
    return [X | A | B | c] + [z | A | B | y for z in [X, c] for y in bits(511 ^ c)]

def possible(G, c, r):
    # All two-point deletions must lose at least twelve members.
    incidence = {i: sum(1 << j for j, e in enumerate(G) if i & e) for i in bits(4095)}
    need = 0
    for i, mask in incidence.items():
        if mask.bit_count() < 6 - r:
            return False
        if mask.bit_count() < 6:
            need |= i
    pairs = []
    for i, j in combinations(incidence, 2):
        hit = (incidence[i] | incidence[j]).bit_count()
        if hit < 12 - r:
            return False
        if hit < 12:
            pairs.append(i | j)
    if r == 0:
        return True
    return any(R & need == need and all(R & p for p in pairs)
               for R in [B | t for t in triples(1023) if t & (X | c)])

def cases():
    c = 256
    for L in families('ten_input8.txt'):
        if len(L) not in [10, 11]:
            continue
        for U in combinations(triples(255), 12 - len(L)):
            G = L + [c | u for u in U] + star(c)
            if possible(G, c, 0):
                yield (12, 0), G
    for r in (0, 1):
        for h in (13, 14, 15):
            rows = list(families(f'roots{h}.txt'))
            assert len(rows) == {13:40, 14:5, 15:14}[h]
            for H in rows:
                assert len(H) == h
                for c in bits(511):
                    S = star(c)
                    for misses in combinations(S, h + r - 12):
                        covered = all((X | A | B | y) not in misses or (c | A | B | y) not in misses
                                      for y in bits(511 ^ c))
                        if covered and (r or sum(bool(g & c) for g in H) >= 3):
                            continue
                        G = H + [s for s in S if s not in misses]
                        if possible(G, c, r):
                            yield (h, r), G

def main():
    import gzip
    import os
    import subprocess
    import sys
    import tempfile
    subprocess.run([sys.executable, '-B', str(HERE / 'prices.py')], check=True)
    with tempfile.TemporaryDirectory(dir=HERE) as folder:
        binary = str(Path(folder) / 'integer.exe')
        subprocess.run([os.environ.get('CXX', 'clang++'), '-O3', '-std=c++20',
                        str(HERE / 'integer.cpp'), '-o', binary], check=True,
                       env=dict(os.environ, TMP=folder, TEMP=folder, TMPDIR=folder))
        counts = Counter()
        with gzip.open(DATA/'positive.txt.gz', 'rb') as proofs:
            with subprocess.Popen([binary], stdin=subprocess.PIPE) as proc:
                for code, f in cases():
                    proc.stdin.write((' '.join(map(str, [len(f), *f])) + '\n').encode())
                    proc.stdin.write(proofs.readline())
                    counts[code] += 1
                assert not proofs.read(), 'trailing records'
                proc.stdin.close()
                assert proc.wait() == 0
        print('terminal counts by (h,r)', sorted(counts.items()))
        assert counts == {(12,0):3, (13,1):183, (14,0):22, (14,1):818,
                          (15,0):707, (15,1):19499}

if __name__ == '__main__':
    if not __debug__:
        raise ValueError('Use ordinary Python without -O')
    main()
