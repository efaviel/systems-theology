"""Small exact certificates and bounded tests for the three frozen drafts."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path
from random import Random
import re

from generate import degrees, permute


def dual(r):
    return tuple(sum((c >> i & 1) << j for j, c in enumerate(r)) for i in range(len(r)))


def profiles(r):
    return tuple(zip(r, dual(r)))


def twin_free(r):
    return len(set(profiles(r))) == len(r)


def quotient_reps(n):
    src = Path(__file__).with_name("Tables.lean").read_text(encoding="utf8")
    blocks = re.findall(rf"private def block{n}_\d+ : List Nat :=\s*\[([^\]]+)\]", src)
    for block in blocks:
        for word in re.findall("0x[0-9a-f]+", block):
            yield tuple(int(word, 16) >> (8*i) & 255 for i in range(n))


def automorphisms(r):
    groups = defaultdict(list)
    for i, d in enumerate(degrees(r)):
        groups[d].append(i)
    old = sum(groups.values(), [])
    for parts in product(*(permutations(g) for g in groups.values())):
        p = [0] * len(r)
        for i, j in zip(old, sum(parts, ())):
            p[i] = j
        if permute(r, p) == r:
            yield tuple(p)


def compositions(m, n):
    for cuts in combinations(range(1, m), n-1):
        yield tuple(j-i for i,j in zip((0,)+cuts, cuts+(m,)))


def degree_table(r, w):
    sums = [sum(w[i] for i in range(len(r)) if mask >> i & 1) for mask in r + dual(r)]
    return tuple(sorted((sums[i], sums[i+len(r)]) for i, x in enumerate(w) for _ in range(x)))


def expand(r,w):
    offsets = [sum(w[:i]) for i in range(len(r))]
    bundles = [((1<<x)-1)<<s for x,s in zip(w,offsets)]
    return tuple(sum(bundles[i] for i in range(len(r)) if mask>>i & 1)
                 for mask, count in zip(r,w) for _ in range(count))


def check_small(r,w,j):
    a = profiles(expand(r,w))
    result = Counter()
    for card in combinations(range(len(a)), j):
        mask = sum(1<<i for i in card)
        ds = sorted(((a[i][0]&mask).bit_count(), (a[i][1]&mask).bit_count()) for i in card)
        result[tuple(ds)]+=1
    return frozenset(result.items())


def quotient_check():
    print("r, orders, twin-free, nonrigid, weight orbits, coarse ties")
    for n in range(1, 8):
        reps = list(quotient_reps(n))
        assert len(reps) == (0, 1, 2, 5, 16, 63, 318, 2045)[n]
        weights = list(compositions(13, n))
        tf = nr = total = ties = 0
        resolution = Counter()
        for r in reps:
            if not twin_free(r):
                continue
            tf += 1
            group = list(automorphisms(r))
            assert group
            if len(group) == 1:
                continue
            nr += 1
            orbits = sorted({tuple(sorted({p[i] for p in group})) for i in range(n)})
            groups = defaultdict(list)
            for w in weights:
                if any(tuple(w[i] for i in p) < w for p in group):
                    continue
                total += 1
                key = prod(w), tuple(sum(w[i] for i in g) for g in orbits), degree_table(r,w)
                groups[key].append(w)
            for g in groups.values():
                if len(g)>1:
                    ties+=1
                    for j in range(4,9):
                        if len({check_small(r,w,j) for w in g})==len(g):
                            resolution[j]+=1
                            break
                    else:
                        print("  ambiguous",r,g)
        print(n,len(reps),tf,nr,total,ties,dict(resolution))



# A tiny exact lattice test. Vectors are constant on true twin classes.
from functools import cache


@cache
def rooted_label(h, edges, marked):
    pairs = list(combinations(range(h),2))
    adj = [[0]*h for _ in range(h)]
    for b,(i,j) in enumerate(pairs):
        adj[i][j] = edges>>b & 1
    rest = [i for i in range(h) if i != marked]
    return h,min(tuple(adj[i][j] for i in (marked,)+p for j in (marked,)+p)
                 for p in permutations(rest))


def flags(r):
    result = defaultdict(lambda: [0]*len(r))
    for h in range(1,5):
        for s in combinations(range(len(r)), h):
            edges = sum((r[j] >> i & 1) << b for b,(i,j) in enumerate(combinations(s,2)))
            for m,v in enumerate(s):
                result[rooted_label(h,edges,m)][v]+=1
    return list(result.values())


def lattice(rows):
    """Integer row lattice by unimodular Euclidean reductions."""
    d = len(rows[0])
    a = [list(x) for x in rows if any(x)]
    pos = 0
    for j in range(d):
        first = next((i for i in range(pos,len(a)) if a[i][j]), None)
        if first is None:
            continue
        a[first], a[pos] = a[pos], a[first]
        for i in range(pos+1,len(a)):
            while a[i][j]:
                c = a[pos][j]//a[i][j]
                a[pos],a[i] = a[i],[x-c*y for x,y in zip(a[pos],a[i])]
        if a[pos][j]<0:
            a[pos]=[-x for x in a[pos]]
        for i in range(pos):
            c = a[i][j]//a[pos][j]
            a[i] = [x-c*y for x,y in zip(a[i],a[pos])]
        pos+=1
    return a[:pos]


def lattice_test(r):
    ids = list(dict.fromkeys(profiles(r)))
    reps = [profiles(r).index(t) for t in ids]
    mult = [profiles(r).count(t) for t in ids]
    n = len(reps)
    rows = lattice([[x[i] for i in reps] for x in flags(r)])
    if len(rows)<n:
        return "low rank"
    for it in range(8):
        if prod(row[i] for i,row in enumerate(rows))==1:
            return "direct" if it==0 else "closure"
        ext = []
        for row in rows:
            for t in (r,dual(r)):
                ext.append([sum(mult[j]*row[j] for j,b in enumerate(reps) if t[a]>>b&1)
                            for a in reps])
            # Diagonal projections are available if the flags span the full space.
            if n == len(r):
                d=degrees(r)
                for val in set(d):
                    ext.append([x if y==val else 0 for x,y in zip(row,d)])
        after = lattice(rows+ext)
        if after==rows:
            break
        rows=after
    return "proper lattice"


def sample(rng,n,q):
    a=[0]*n
    for j in range(n):
        for i in range(j):
            if rng.randrange(12)<q:
                a[j]|=a[i]|1<<i
    return tuple(a)


def lattice_experiment():
    rng=Random(14213077785139557166)
    for q in (2,4,6,8):
        sample_results=Counter(lattice_test(sample(rng,13,q)) for _ in range(24))
        print("lattice sample", q, sorted(sample_results.items()))
    for masks in [(120,102,85,50,25,14),(120,102,85,50,41,7)]:
        order = (0,)*6+tuple(sum((b>>i&1)<<j for j,b in enumerate(masks)) for i in range(7))
        print("seven-deck witness",lattice_test(order))


def signed_experiment():
    # Two different six-point measures of mass-ten profiles with equal moments through five.
    a=[]
    b=[]
    for sign in (-1,1):
        for r in range(3):
            base = (1,2,-3)
            a.append(tuple(x+sign*base[(r+i)%3] for i,x in enumerate((4,3,3))))
            b.append(tuple(x+sign*base[(r-i)%3] for i,x in enumerate((4,3,3))))
    assert len(set(a+b))==12 and all(sum(v)==10 and min(v)>=0 for v in a+b)
    tests = 0
    for powers in product(range(6),repeat=3):
        if sum(powers)>5:
            continue
        f=lambda u: sum(prod(x**p for x,p in zip(v,powers)) for v in u)
        assert f(a)==f(b)
        tests+=1
    print("profile moments",tests,"A",a,"B",b)


def modular_experiment():
    r=tuple((1<<i)-1 for i in range(10)) + (0,)*3
    def a3(t):
        return sum(not any(t[j]>>i&1 for i,j in combinations(s,2))
                   for s in combinations(range(len(t)),3))
    print("antichain-card counts, original and reduced",a3(r),a3(r[:10]))
    assert a3(r)%3 != a3(r[:10])%3


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    quotient_check()
    lattice_experiment()
    signed_experiment()
    modular_experiment()
