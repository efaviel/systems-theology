"""Exhaust the small Boolean cubes for the signed boundary and upward-closure bounds."""
from collections import Counter


def cube(n):
    m = 1 << n
    sub = [[t for t in range(m) if t & w == t] for w in range(m)]
    pred = [[w ^ (1 << i) for i in range(n) if w >> i & 1] for w in range(m)]
    result = Counter()
    for h in range(1 << m):
        present = {s for s in range(m) if h >> s & 1}
        if any(a | b not in present for a in present for b in present):
            continue
        missing = set(range(m)) - present
        upper = {w for w in range(m) if any(t in present for t in sub[w])}
        extra = missing & upper
        down = sum(sum(v in present for v in pred[w]) for w in missing)
        up = sum(sum(v in missing for v in pred[w]) for w in present)
        score = sum(2*w.bit_count()-n for w in missing)
        if score != down-up or down > len(extra):
            raise ValueError((n,h,"directed boundary"))
        if 2*(down+up) < min(4*len(missing), m, 4*len(present)):
            raise ValueError((n,h,"cube profile"))
        if 4*len(extra) <= len(upper) and score > 0:
            raise ValueError((n,h,"quarter criterion"))
        if 4*len(extra) == len(upper) and score == 0 and upper:
            result["equality"] += 1
        result["families"] += 1
    print(n,result["families"],"union-closed families,",result["equality"],"nonempty equality cases")


def read_degree_check(n):
    from itertools import combinations
    triples = [sum(1 << j for j in t) for t in combinations(range(n),3)]
    vertices = range(1 << n)
    for code in range(1 << len(triples)):
        selected = [t for j,t in enumerate(triples) if code >> j & 1]
        degree = max(sum(bool(t & (1 << j)) for t in selected) for j in range(n))
        size = sum(all((x & t) != t for t in selected) for x in vertices)
        if size**degree * 8**len(selected) > (1 << n)**degree * 7**len(selected):
            raise ValueError((n,selected,"read-degree inequality"))
    print(1 << len(triples), "labelled triple families checked at degree-normalized exponents")


if __name__ == "__main__":
    for dim in range(5):
        cube(dim)
    read_degree_check(5)
