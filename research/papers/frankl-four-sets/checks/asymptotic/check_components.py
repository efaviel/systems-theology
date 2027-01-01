"""Double component allocations. Python 3.10+, standard library."""
from collections import Counter

from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import json

DATA = json.loads(Path(__file__).with_name("components.json").read_text())
PATHS = {"D2": "123 124", "D3": "123 124 356", "D4": "123 124 356 678"}
TESTS = Counter()


def decode(string):
    return tuple(frozenset(int(i)-1 for i in t) for t in string.split())


def subsets(vertices):
    for k in range(1, len(vertices)+1):
        for s in combinations(sorted(vertices), k):
            yield frozenset(s)


def check(kind, triples, real, values):
    """Every allocation, without symmetry reduction at the inequality stage."""
    edges = triples + real
    assert all(len(t) == 3 for t in triples) and all(len(e) == 4 for e in real)
    assert len(set(edges)) == len(edges)
    assert all(type(q) == int and q >= 0 for q in values)
    slots = ((v, e) for e in edges for v in sorted(e))
    a = dict(zip(slots, values, strict=True))
    vertices = set().union(*edges)
    weight = {v: sum(a[v, e] for e in edges if v in e) for v in vertices}
    assert min(weight.values()) > 0
    for v in vertices:
        near = [e for e in edges if v in e]
        for s in subsets(set().union(*near) - {v}):
            if any(e - {v} < s for e in near):
                continue
            assert sum(((1 << len(e & s))-1) * a[v, e] for e in near) <= sum(weight[x] for x in s)
            TESTS[kind] += 1


def mask(s):
    return sum(1 << x for x in s)


def directions(i, j):
    """Exclude any two directions together at size at least 2ij-1."""
    tag = str(i) + str(j)
    a = decode(PATHS['D'+str(i)])
    b = tuple(frozenset(v+2*i for v in t) for t in decode(PATHS['D'+str(j)]))
    left = [t | {y} for t in a for y in range(2*i, 2*i+2*j)]
    right = [t | {x} for t in b for x in range(2*i)]
    n = 2*i*j
    assert len(set(left + right)) == 2*n
    records = DATA[tag]
    if i == j == 4:
        # An oriented component is determined by its outgoing triple
        # and its incoming leaf, modulo swapping 01 or 67.
        roles = [(t, x) for t in range(4) for x in (0, 2, 3, 4, 5, 6)]
        covered = set()
        for ((t, x), (u, y)), z in zip(combinations_with_replacement(roles, 2), records, strict=True):
            check(tag, a+b, (a[t] | {y+8}, b[u] | {x}), z)
            for p in ((0, 1) if x == 0 else (6, 7) if x == 6 else (x,)):
                for q in ((0, 1) if y == 0 else (6, 7) if y == 6 else (y,)):
                    covered.add((a[t] | {q+8}, b[u] | {p}))
                    covered.add((a[u] | {p+8}, b[t] | {q}))
        assert covered == set(product(left, right))
        return len(records), 0

    by_mask = {mask(e): e for e in left+right}
    free = [set(right) for _ in left]
    larger = []
    for encoded, z in records:
        extra = tuple(by_mask[x] for x in encoded)
        check(tag, a+b, extra, z)
        x, y = set(extra) & set(left), set(extra) & set(right)
        assert x and y
        if len(extra) == 2:
            free[left.index(next(iter(x)))].discard(next(iter(y)))
        else:
            larger.append((x, y))
    if j == 4:
        assert all(not f for f in free)
        return len(records), 0

    count = 0
    for size in range(1, n-1):
        need = n-1-size
        for chosen in combinations(range(n), size):
            available = set.intersection(*(free[k] for k in chosen))
            if len(available) < need:
                continue
            selected = {left[k] for k in chosen}
            for other in combinations(available, need):
                assert any(x <= selected and y <= set(other) for x, y in larger)
                count += 1
    return len(records), count


def orbits(p):
    """Representative subsets of the first D2, D3 or D4 covering a p-point trace."""
    for j in range(2,5):
        n = 2*j
        # First two vertices are twins. So are the last two in every D block.
        for s in combinations(range(n),p):
            if max(s) < n-2 and j>2:
                continue
            if (1 in s and 0 not in s) or (n-1 in s and n-2 not in s):
                continue
            yield (j,s)


def pattern(parts):
    base = []
    edge = set()
    off = 0
    for j,s in parts:
        ts = decode(PATHS["D"+str(j)])
        base.extend(frozenset(i+off for i in t) for t in ts)
        edge.update(i+off for i in s)
        off += 2*j
    return tuple(base),frozenset(edge)


def shapes(sizes):
    parts = [tuple(orbits(p)) for p in sizes]
    for comb in product(*parts):
        if all(a<=b for i,(a,b) in enumerate(zip(comb,comb[1:])) if sizes[i]==sizes[i+1]):
            g,e = pattern(comb)
            if not any(t<=e for t in g):
                yield g,(e,),"/".join(''.join(str(x+1) for x in s) for j,s in comb)


RESIDUAL = (
    "134/3", "12/3/3", "12/3/5", "13/3/3", "56/3/3", "56/3/5",
    "1/3/3/3", "3/3/3/3", "3/3/3/5", "3/3/5/5", "3/3/3/4c",
)


def parts(text):
    out = []
    for s in text.split("/"):
        j = 3 if s.endswith("c") or "5" in s else 2
        out.append((j,tuple(int(i)-1 for i in s.rstrip("c"))))
    return tuple(out)


def variants(j,s):
    # Both automorphisms of each terminal twin pair are independent.
    twins = (0,1,2*j-2,2*j-1)
    return sorted({tuple(sorted((i^1 if i in flip else i) for i in s))
                   for flip in ((),twins[:2],twins[2:],twins)})


def shape_key(spec):
    def local(j,s,t):
        # Only g's preserving the relative positions of the two traces are used.
        twins = (0,1,2*j-2,2*j-1)
        return (j,min(tuple(tuple(sorted((i^1 if i in flip else i) for i in piece))
                            for piece in (s,t))
                      for flip in ((),twins[:2],twins[2:],twins)))
    a = tuple(sorted(local(j,s,t) for j,s,t in spec))
    b = tuple(sorted(local(j,t,s) for j,s,t in spec))
    return min(a,b)


def paired():
    seen = set()
    for p,name in enumerate(RESIDUAL):
        a=parts(name)
        for other in RESIDUAL[p:]:
            b=parts(other)
            for size in range(2,min(len(a),len(b))+1):
                for ix in combinations(range(len(a)),size):
                    for iy in permutations(range(len(b)),size):
                        if any(a[i][0]!=b[j][0] for i,j in zip(ix,iy)):
                            continue
                        for maps in product(*(variants(*b[j]) for j in iy)):
                            align = dict(zip(ix,maps))
                            spec = tuple((c,s,align.get(i,())) for i,(c,s) in enumerate(a))
                            spec += tuple((c,(),s) for i,(c,s) in enumerate(b) if i not in iy)
                            if all(s==t for j,s,t in spec):
                                continue
                            key = shape_key(spec)
                            if key in seen:
                                continue
                            seen.add(key)
                            ts,e = pattern([(j,s) for j,(s,t) in key])
                            _,h = pattern([(j,t) for j,(s,t) in key])
                            yield ts,(e,h),name+"+"+other


def jobs():
    # Internal sets containing a core. The other internal sets are tested below.
    for j in (3,4):
        t=decode(PATHS["D"+str(j)])
        universe = set.union(set(),*t)
        possibilities = [s for s in subsets(universe) if len(s)==4
                         and any(g<=s for g in t) and s != t[0]|t[1]]
        for x in combinations(possibilities, 2 if j==3 else 1):
            yield "internal", t,x
    # Truncate each block to its smallest prefix containing the trace.
    found=set()
    for typ in [(4,), (3,1),(2,2),(2,1,1),(1,1,1,1)]:
        for t,e,name in shapes(typ):
            if name in RESIDUAL:
                found.add(name)
            else:
                yield "shape", t,e
    assert found == set(RESIDUAL[:-1])
    # Append one next arm through either terminal tip. Only the fourth-tip
    # exception survives, and the same check is repeated on that instance.
    for name in RESIDUAL:
        spec = parts(name)
        t,e=pattern(spec)
        n=sum(2*j for j,s in spec)
        mark=0
        for j,s in spec:
            for h in (2*j-2,2*j-1):
                # Adjoining 456 to a trace using 3 gives the fourth-tip
                # exception on swapping 3 and 4 throughout the block.
                if name=="3/3/3/3" and h==3:
                    continue
                g=frozenset((mark+h,n,n+1))
                yield "arm", t+(g,),(e,)
            mark += 2*j
    # No two surviving exceptional sets can touch the same pair of blocks.
    for t,e,name in paired():
        yield "pair", t,e
    # At least one of the two initial cores cannot extend to an occupied
    # vertex of the target. For the two-block case both are forbidden.
    for name in RESIDUAL:
        spec=parts(name)
        t,e=pattern(spec)
        starts=[sum(j for j,s in spec[:i]) for i in range(len(spec))]
        for i,k in permutations(range(len(spec)),2):
            x=2*starts[k]+spec[k][1][0]
            arrows=tuple(t[starts[i]+h]|{x} for h in (0,1))
            for extras in combinations(arrows,1 if len(spec)==2 else 2):
                yield "arrows",t,(e,)+extras


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O to preserve the assertions.")
    totals = Counter()
    for (kind, ts, extra), values in zip(jobs(), DATA['mixed'], strict=True):
        check(kind, ts, extra, values)
        totals[kind] += 1
    print('Light and internal', dict(totals))
    for i, j in ((2, 2), (2, 3), (3, 3), (2, 4), (3, 4), (4, 4)):
        count, last = directions(i, j)
        print('Opposite directions', i, j, 'arrays', count, 'final subsets', last)

    print('Inequalities', sum(TESTS.values()), dict(TESTS))
