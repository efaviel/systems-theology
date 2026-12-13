"""Independent audit of native MarkCensus small types and hardest comparisons."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
from subprocess import run
from time import monotonic
import argparse

from CheckNine import active_base_count, card_profiles
from SecondTrial import canon

BUILD = Path(__file__).resolve().parent / ".build"
WORD = (1 << 64)-1


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def transpose(rows, u):
    return [sum(1 << i for i,r in enumerate(rows) if r & (1 << j)) for j in range(u)]


def host(rows,u,a=0,b=0,mid=False):
    l=len(rows)
    n=l+u+int(mid)
    ranks = tuple((r << l) | ((1 << (n-1)) if a & (1 << i) else 0)
                  for i,r in enumerate(rows))+(0,)*u
    return ranks+(b << l,) if mid else ranks


def root_tags(rows,u):
    cols=transpose(rows,u)
    neighbours=[r << len(rows) for r in rows]+cols
    d=[r.bit_count() for r in neighbours]
    def adjacent(i,values):
        return sum(v for j,v in enumerate(values) if neighbours[i] & (1 << j))
    v2=[37*x*x+43*adjacent(i,d) for i,x in enumerate(d)]
    v3=[97*x*v2[i]+59*adjacent(i,v2) for i,x in enumerate(d)]
    v4=[113*v2[i]**2+127*x*v3[i]+107*adjacent(i,v3) for i,x in enumerate(d)]
    v5=[137*v2[i]*v3[i]+139*x*v4[i]+149*adjacent(i,v4) for i,x in enumerate(d)]
    result=[]
    for i,x in enumerate(d):
        weight=173*v3[i]**2+179*v2[i]*v4[i]+181*x*v5[i]+191*adjacent(i,v5)
        for j,y in enumerate(d):
            if i==j or (i<len(rows))!=(j<len(rows)):
                continue
            c=(neighbours[i]&neighbours[j]).bit_count()
            weight+=c*c*(7297+61*c+313*y)*(371+317*x+29*c*y)
        result.append(weight & WORD)
    return result


def direct_injection(rows,weights):
    seen={}
    for mask in range(1 << len(rows)):
        vertices=[i for i in range(len(rows)) if mask & (1 << i)]
        key=(tuple(sorted(rows[i].bit_count() for i in vertices)),
             sum(weights[i] for i in vertices) & WORD)
        true_twins=tuple(sorted(rows[i] for i in vertices))
        if seen.setdefault(key,true_twins)!=true_twins:
            return False
    return True


def small(l,u):
    source=run([BUILD/"MarkCensus.exe",str(l),str(u),"audit"],
               check=True,capture_output=True,text=True).stdout
    bases=set()
    insertions=0
    for line in source.splitlines():
        if line.startswith("AUDIT "):
            raw,tags,predictions=line[6:].split("|")
            rows=tuple(map(int,raw.split()))
            weights=list(map(int,tags.split()))
            check(weights==root_tags(rows,u),"root statistic")
            result=list(map(int,predictions.split()))
            check(result==[direct_injection(rows,weights[:l]),
                           direct_injection(transpose(rows,u),weights[l:])],"signed subset predicate")
            base=canon(host(rows,u))
            check(base not in bases,"duplicate canonical base")
            bases.add(base)
            possible={(a,b) for a in range(1,1 << l) for b in range(1,1 << u)
                      if all(not (a & (1 << i)) or b & ~r==0 for i,r in enumerate(rows))}
            by_orbit,by_type={},{}
        elif line.startswith("MARK "):
            a,b,orbit=map(int,line[5:].split())
            possible.remove((a,b))
            p=canon(host(rows,u,a,b,mid=True))
            check(by_orbit.setdefault(orbit,p)==p and by_type.setdefault(p,orbit)==orbit,
                  "native mark orbit differs from full directed isomorphism")
            insertions+=1
        elif line=="END":
            check(not possible,"omitted rectangle")
    check(len(bases)==active_base_count(l,u),"Burnside count of base types")
    print(f"PASS native generator, root gains, subset sums and full marked isomorphism at {l}x{u}:"
          f" {len(bases)} bases, {insertions} insertions")


def check_hard(l,u,all_pairs):
    source=(BUILD/f"marks-{l}-{u}.log").read_text(encoding="ascii")
    hard=[line[5:] for line in source.splitlines() if line.startswith("HARD ")]
    expect=source.splitlines()[-1].split()
    check(int(expect[4])==active_base_count(l,u) and expect[4]==expect[5],
          "incomplete canonical stream")
    check(int(expect[15])==len(hard),"hard-pair count")
    check(not int(expect[11]),"unresolved native pair")
    # Uniform deterministic positions, including the two endpoints.
    selected=range(len(hard)) if all_pairs or len(hard)<=64 else [i*(len(hard)-1)//63 for i in range(64)]
    # A large scan has few repeats between different base matrices.
    cached=lru_cache(maxsize=32)(lambda rows,a,b:card_profiles.__wrapped__(host(rows,u,a,b,mid=True),9))
    for index in selected:
        data,marks=hard[index].split("|")
        rows=tuple(map(int,data.split()))
        a,b,x,y=map(int,marks.split())
        check(cached(rows,a,b)!=cached(rows,x,y),"exact multiset failed to split the native hard pair")
    print(f"PASS native full base count and exact nine-card profiles at {l}x{u}:"
          f" {len(selected)} of {len(hard)} final pairs independently replayed")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--logs",choices=("14","15","both"))
    args=parser.parse_args()
    start=monotonic()
    if not args.logs:
        for shape in ((2,3),(3,3),(3,4),(4,4)):
            small(*shape)
    else:
        if args.logs in ("14","both"):
            for shape in ((5,8),(6,7)):
                check_hard(*shape,all_pairs=True)
        if args.logs in ("15","both"):
            for shape in ((5,9),(6,8),(7,7)):
                check_hard(*shape,all_pairs=False)
    print(f"Elapsed {monotonic()-start:.2f} seconds")
