"""Exact port separation in all oriented trees on at most nine vertices."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations
from pathlib import Path
import random
import sys



def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def transpose(rows):
    return tuple(sum(1 << i for i, row in enumerate(rows) if row >> j & 1)
                 for j in range(len(rows)))


def closure(rows):
    rows = list(rows)
    for i in range(len(rows)):
        for j in range(len(rows)):
            if rows[j] >> i & 1:
                rows[j] |= rows[i]
    return tuple(rows)


@cache
def exact_key(rows):
    cols = transpose(rows)
    groups = defaultdict(list)
    for i, (row, col) in enumerate(zip(rows, cols)):
        groups[(row.bit_count(), col.bit_count())].append(i)
    groups = [groups[v] for v in sorted(groups)]
    def recurse(start, seq):
        if start == len(groups):
            return tuple(sum(((rows[i] >> j) & 1) << k for k,j in enumerate(seq)) for i in seq)
        g = groups[start]
        # Identical directed neighborhoods can be permuted freely.
        if all(rows[i] == rows[g[0]] and cols[i] == cols[g[0]] for i in g):
            return recurse(start+1, seq + tuple(g))
        return min(recurse(start+1, seq + p) for p in permutations(g))
    return recurse(0, ())


def restrict(rows, chosen):
    return tuple(sum(((rows[i] >> j) & 1) << z for z,j in enumerate(chosen)) for i in chosen)


def ordered_key(rows, a, b):
    # Mark the distinguished ordered pair by two fixed final positions.
    cols = transpose(rows)
    groups = defaultdict(list)
    for v in range(len(rows)):
        if v in (a,b):
            continue
        tup = (rows[v].bit_count(), cols[v].bit_count(), (rows[v]>>a)&1, (rows[v]>>b)&1,
               (cols[v]>>a)&1, (cols[v]>>b)&1)
        groups[tup].append(v)
    groups = [groups[t] for t in sorted(groups)]
    def run(i, seq):
        if i == len(groups):
            return restrict(rows, (a,b)+seq)
        g = groups[i]
        if all(rows[v] == rows[g[0]] and cols[v] == cols[g[0]] for v in g):
            return run(i+1, seq+tuple(g))
        return min(run(i+1, seq+p) for p in permutations(g))
    return run(0, ())


def one_side(rows, a, b, h):
    other = [v for v in range(len(rows)) if v not in (a,b)]
    counts = []
    for target in (a,b):
        cn = Counter()
        for rest in combinations(other, h-1):
            order = (target,)+rest
            induced = restrict(rows, order)
            # The opposite port is absent. A dummy isolated extra point lets
            # the same routine fix a unique root at position zero.
            cn[ordered_key(induced+(0,), 0, len(induced))] += 1
        counts.append(cn)
    return counts[0] == counts[1]


def both_sides(rows, a, b, h):
    other = [v for v in range(len(rows)) if v not in (a,b)]
    cn = Counter()
    for rest in combinations(other, h-2):
        order=(a,b)+rest
        sub=restrict(rows,order)
        u,v=ordered_key(sub,0,1), ordered_key(sub,1,0)
        cn[u]+=1
        cn[v]-=1
    return not any(cn.values())


def distinguishing_size(rows,a,b):
    # Count unselected, singly selected, and doubly selected ports separately.
    # The pair is exchangeable through d-1 precisely when the singly selected
    # distributions agree and the doubly selected distributions are symmetric.
    for h in range(2,len(rows)+1):
        if h < len(rows) and not one_side(rows,a,b,h):
            return h, "single"
        if not both_sides(rows,a,b,h):
            return h, "double"
    return len(rows)+1, "symmetric"


def normalize_skeleton(G):
    order = list(G.nodes)
    return [(order.index(x),order.index(y)) for x,y in G.edges]


def trees(n):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / ".build" / "py"))
    import networkx as nx
    c = {}
    rng = random.Random(1782587207+n)
    gs = list(nx.generators.nonisomorphic_trees(n))
    rng.shuffle(gs)
    for g in gs:
        edges = normalize_skeleton(g)
        for sign in range(1<<len(edges)):
            direct = [0]*n
            for j,(x,y) in enumerate(edges):
                if sign>>j&1:x,y=y,x
                direct[x] |= 1<<y
            pos=closure(direct)
            typ=exact_key(pos)
            c.setdefault(typ,pos)
    return sorted(c.values())


def catalog(n):
    best = {}
    counts = Counter()
    num = samples = 0
    for rows in trees(n):
        num+=1
        maxima=[i for i,v in enumerate(rows) if not v]
        for a,b in combinations(maxima,2):
            # Distinct past sizes already separate at size two.
            cols=transpose(rows)
            if cols[a].bit_count()!=cols[b].bit_count():
                counts[2]+=1
                continue
            key=ordered_key(rows,a,b)
            if key==ordered_key(rows,b,a):
                counts["symmetric"]+=1
                continue
            h,reason=distinguishing_size(rows,a,b)
            assert h<=n
            counts[h]+=1
            samples+=1
            if h>2:
                best.setdefault(h,[]).append((rows,a,b))
    print("trees",n,"orders",num,"asymmetric-equal-degree",samples,
          "counts",str(dict(counts)),flush=True)
    for size in best:
        best[size]=sorted(set(best[size]))
    return best


def main():
    import json
    table={}
    for n in range(3,10):
        table[n]=catalog(n)
        Path(".build/portTrees.json").write_text(json.dumps(table))
    for total,k in [(13,8),(14,9),(15,9),(17,10)]:
        for n in range(3,total//2+1):
            m=total-n
            if m not in table:continue
            for d,cs in table[n].items():
                for e,ds in table[m].items():
                    if d+e<=k:continue
                    print("product",total,k,n,m,d,e,len(cs),len(ds),flush=True)


if __name__=="__main__":
    main()
