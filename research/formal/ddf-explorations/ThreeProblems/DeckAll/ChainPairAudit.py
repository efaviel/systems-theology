"""Exact independent checks for the two comparable middle points."""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
from math import factorial,prod
from pathlib import Path
import argparse

from CheckNine import active_base_count, card_profiles, decorated_key, orbits, partitions, perm_count
from SecondTrial import allorders, canon, members, reverse

BUILD=Path(__file__).resolve().parent/".build"


def require(condition,message):
    if not condition:
        raise AssertionError(message)


def host(rows,u,a,e,b,f):
    l=len(rows)
    z,w=l+u,l+u+1
    return (tuple((r<<l) | ((1<<z) if a & (1<<i) else 0)
                  | ((1<<w) if e & (1<<i) else 0) for i,r in enumerate(rows))
            +(0,)*u+((f<<l)|(1<<w), b<<l))


def subsets(mask):
    yield 0
    sub=mask
    while sub:
        yield sub
        sub=(sub-1)&mask


@cache
def colour_tables(a,c,r,b,d,u):
    sizes=(a,c,r,b,d,u)
    if min(sizes)<0:
        return 0
    total=0
    for p,q,s,t,v,w in product(*(partitions(n) for n in sizes)):
        free=orbits(p,w)+orbits(q,v)+orbits(q,w)+orbits(s,t)+orbits(s,v)+orbits(s,w)
        total+=(1<<free)*prod(perm_count(part) for part in (p,q,s,t,v,w))
    count,remainder=divmod(total,prod(factorial(n) for n in sizes))
    require(not remainder,"nonintegral Burnside count")
    return count


def active_count(m):
    total=0
    for l in range(1,m-2):
        u=m-2-l
        for a in range(1,l+1):
            for c in range(l-a+1):
                r=l-a-c
                for b in range(1,u+1):
                    for d in range(u-b+1):
                        f=u-b-d
                        total+=(colour_tables(a,c,r,b,d,f)-colour_tables(a,c,r-1,b,d,f)
                                -colour_tables(a,c,r,b,d,f-1)+colour_tables(a,c,r-1,b,d,f-1))
    return total


def chain_insertions(rows,u):
    l=len(rows)
    for a in range(1,1<<l):
        upper=(1<<u)-1
        for i in members(a):
            upper &= rows[i]
        for b in subsets(upper):
            if not b:
                continue
            lower=sum(1<<i for i,r in enumerate(rows) if r&b==b)
            for extra_l in subsets(lower&~a):
                for extra_u in subsets(upper&~b):
                    e,f=a|extra_l,b|extra_u
                    yield (a,e,b,f),host(rows,u,a,e,b,f)


def test_different_bases():
    p=(120,102,85,50,25,14)
    q=(120,102,85,50,41,7)
    left=defaultdict(list)
    nl=nr=ntie=0
    for x,h in chain_insertions(p,7):
        left[decorated_key(h)].append((x,h))
        nl+=1
    for y,g in chain_insertions(q,7):
        nr+=1
        for x,h in left[decorated_key(g)]:
            ntie+=1
            require(card_profiles(g,9)!=card_profiles(h,9),"cross-base candidate "+str((x,y)))
    print(f"PASS cross-base case: {nl} and {nr} comparable insertions, {ntie} last-layer comparisons")


def test_small():
    recognized=embeddings=0
    for orders in allorders(7):
        for p in orders:
            n=len(p)
            down=reverse(p)
            middle=sorted((i for i in range(n) if down[i] and p[i]),key=lambda i:down[i].bit_count())
            if len(middle)!=2 or not p[middle[0]]&(1<<middle[1]):
                continue
            z,w=middle
            for x in range(n):
                for y in members(p[x]):
                    value=Fraction(down[x].bit_count()*p[y].bit_count(),down[z].bit_count()*p[w].bit_count())
                    require(value==int((x,y)==(z,w)),"ordered-pair selector")
            if any(not p[i] and not down[i] for i in range(n)):
                continue
            low=[i for i in range(n) if not down[i]]
            hi=[i for i in range(n) if not p[i]]
            rows=tuple(sum(1<<j for j,t in enumerate(hi) if v&(1<<t)) for v in (p[i] for i in low))
            masks=(sum(1<<i for i,r in enumerate(low) if p[r]&(1<<z)),
                   sum(1<<i for i,r in enumerate(low) if p[r]&(1<<w)),
                   sum(1<<i for i,c in enumerate(hi) if p[w]&(1<<c)),
                   sum(1<<i for i,c in enumerate(hi) if p[z]&(1<<c)))
            require(any(mask==masks and canon(h)==canon(p) for mask,h in chain_insertions(rows,len(hi))),
                    "missing or incorrectly reconstructed marked base")
            recognized+=1
            embeddings+=sum(r.bit_count() for r in p)
    print(f"PASS ordered middle-pair selector and insertions on {recognized} active examples, {embeddings} comparisons")


def traces(l,u,limit):
    lines=(BUILD/f"chainmarks-{l}-{u}.log").read_text(encoding="ascii").splitlines()
    stats=list(map(int,lines[-1].split()[:-1]))
    require(stats[4]==stats[5]==active_base_count(l,u),"incomplete canonical stream")
    require(stats[11]==0,"unresolved comparison")
    hard=[s[5:] for s in lines if s.startswith("HARD ")]
    require(len(hard)==stats[16],"hard trace coverage")
    selected=range(len(hard)) if len(hard)<=limit else [i*(len(hard)-1)//(limit-1) for i in range(limit)]
    for index in selected:
        raw,m=hard[index].split("|")
        rows=tuple(map(int,raw.split()))
        a,e,b,f,r,s,t,v=map(int,m.split())
        h=host(rows,u,a,e,b,f)
        g=host(rows,u,r,s,t,v)
        require(card_profiles.__wrapped__(h,9)!=card_profiles.__wrapped__(g,9),"full nine-card profile")
    print(f"PASS {l}x{u} {stats[4]} bases, {len(selected)} of {len(hard)} final pairs independently replayed")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--logs",choices=("14","15","both"))
    args=parser.parse_args()
    if not args.logs:
        test_small()
        test_different_bases()
        print("Active directed two-comparable-middle types",[(n,active_count(n)) for n in (14,15)])
    if args.logs in ("14","both"):
        for split in ((4,8),(5,7),(6,6)):
            traces(*split,limit=256)
    if args.logs in ("15","both"):
        for split in ((4,9),(5,8),(6,7)):
            traces(*split,limit=64)
