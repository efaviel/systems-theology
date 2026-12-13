"""Burnside, cover-selector and terminal checks for three middle points forming a chain."""
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial, gcd, prod
from pathlib import Path
import argparse

from AntichainPairAudit import centralizer, partitions
from CheckNine import active_base_count
from SecondTrial import allorders, reverse

BUILD=Path(__file__).resolve().parent/".build"


def require(condition,detail):
    if not condition:
        raise AssertionError(detail)


@cache
def side_types(n):
    result=[]
    for outer in range(1,n+1):
        for mid in range(n-outer+1):
            for inner in range(n-outer-mid+1):
                none=n-outer-mid-inner
                for parts in product(*(partitions(i) for i in (none,inner,mid,outer))):
                    z=prod(centralizer(p) for p in parts)
                    weight,rem=divmod(factorial(n),z)
                    require(not rem,"side weight")
                    cycles=tuple((c,i,v) for c,p in enumerate(parts) for i,v in Counter(p).items())
                    result.append((cycles,weight))
    return tuple(result)


@cache
def extended(r,u):
    if min(r,u)<1:
        return 0
    if r>u:
        return extended(u,r)
    high=side_types(u)
    total=0
    for bits,weight in side_types(r):
        covered={(c,j):sum(n*gcd(i,j) for d,i,n in bits if d+c<4)
                 for c in range(4) for j in range(1,u+1)}
        total+=weight*sum(w << sum(n*covered[c,i] for c,i,n in cols) for cols,w in high)
    res,rem=divmod(total,factorial(r)*factorial(u))
    require(not rem,"Burnside integrality")
    return res


def active(r,u):
    return extended(r,u)-extended(r-1,u)-extended(r,u-1)+extended(r-1,u-1)


def host(rows,masks):
    r=len(rows)
    all_cols=0
    for v in rows:
        all_cols|=v
    u=all_cols.bit_length()
    a,b,c,d,e,f=masks
    low=(a,b,c)
    high=(f,e,d)
    z=r+u
    return tuple((row<<r)|sum((1<<(z+i)) for i,x in enumerate(low) if x&(1<<j))
                 for j,row in enumerate(rows))+(0,)*u+tuple(
                     (s<<r)|sum(1<<(z+j) for j in range(i+1,3)) for i,s in enumerate(high))


def all_joints(order):
    down=reverse(order)
    table=Counter()
    for selected in combinations(range(len(order)),9):
        subset=sum(1<<i for i in selected)
        points=tuple(sorted(((down[i]&subset).bit_count(),(order[i]&subset).bit_count()) for i in selected))
        table[points]+=1
    return table


def other_host(rows,marks,kind):
    r=len(rows)
    u=max(x.bit_length() for x in rows)
    z,w,j=r+u,r+u+1,r+u+2
    A,B,C,D,E,F=marks
    return (tuple((row<<r)|(((A>>i)&1)<<z)|(((C>>i)&1)<<w)|(((E>>i)&1)<<j)
                  for i,row in enumerate(rows))+(0,)*u+
            ((B<<r)|((1<<w) if kind!="ray" else 0)|((1<<j) if kind=="fork" else 0),D<<r,F<<r))


def other_trace(kind):
    file=BUILD/f"three{kind}-cross.log"
    count=0
    for line in file.read_text().splitlines():
        if line.startswith("CROSS "):
            hosts=[]
            for side in line[6:].split("|")[1:]:
                rows,marks=side.split(":")
                hosts.append(other_host(list(map(int,rows.split())),list(map(int,marks.split())),kind))
            require(all_joints(hosts[0])!=all_joints(hosts[1]),f"{kind} full card profiles")
            count+=1
        elif line.startswith("TIE"):
            raise AssertionError(line)
        last=line
    totals=list(map(int,last.split()[1:]))
    require(totals[0]==108 and totals[-2:]==[count,0],"wrong cross-base coverage")
    print(f"Full profiles checked on all {count} {kind} cross-base comparisons")


def copied_host(rows,data,kind):
    if kind=="triple":
        a,b=data;spec=[(a,b)]*3
        middle=()
    else:
        a,e,b,f=data;spec=[(a,f),(e,b),(e,b) if kind=="top" else (a,f)]
        middle=((0,1),(0,2)) if kind=="top" else ((0,1),(2,1))
    r=len(rows);u=max(x.bit_length() for x in rows);t=r+u
    base=[(x<<r)|sum(1<<(t+j) for j,(a,_) in enumerate(spec) if a&(1<<i)) for i,x in enumerate(rows)]
    base.extend([0]*u)
    base.extend((b<<r)|sum(1<<(t+y) for x,y in middle if x==j) for j,(_,b) in enumerate(spec))
    return tuple(base)


def twin_traces():
    total=0;runs=0
    for r,u in ((3,8),(4,7),(5,6),(3,9),(4,8),(5,7),(6,6)):
        for kind in ("top","bottom","triple"):
            if r==u and kind=="bottom":
                continue
            file=BUILD/f"middle-twins-{r}-{u}-{kind}.log"
            count=0
            for line in file.read_text().splitlines():
                if line.startswith("HARD "):
                    l,m=line[5:].split("|");rows=tuple(map(int,l.split()));marks=tuple(map(int,m.split()))
                    h=len(marks)//2
                    require(all_joints(copied_host(rows,marks[:h],kind))!=all_joints(copied_host(rows,marks[h:],kind)),
                            "exact full replica profile "+line)
                    count+=1
                elif line.startswith("TIE"):
                    raise AssertionError(line)
                last=line
            stats=list(map(int,last.split()[:-1]))
            require(stats[2:4]==[1,0] and stats[4]==stats[5]==active_base_count(r,u),"replica coverage")
            require(sum(stats[6:11])==stats[5] and stats[11]==0 and stats[-1]==count,"replica trace")
            total+=count;runs+=1
    print(f"All {total} terminal replica comparisons separated in {runs} full base runs")


def restrict(p,selected):
    return tuple(sum(1<<j for j,y in enumerate(selected) if p[x]&(1<<y)) for x in selected)


def flag(p,labels):
    return min(restrict(p,tuple(range(labels))+tail) for tail in permutations(range(labels,len(p))))


def add_clone(p,pos):
    n=len(p)
    return tuple(x|(((x>>pos)&1)<<n) for x in p)+(p[pos],)


def clone_identity(p,mid):
    down=reverse(p)
    groups={}
    for i in mid:
        groups.setdefault((p[i],down[i]),[]).append(i)
    clones=max(groups.values(),key=len)
    if len(clones)==1:
        return 0
    labels=tuple(g[0] for g in sorted(groups.values(),key=lambda g:down[g[0]].bit_count()))
    if len(labels)==2 and not p[labels[0]]&(1<<labels[1]):
        return 0
    after=tuple(i for i in range(len(p)) if i not in mid)
    extra=tuple(i for i in range(len(p)) if i not in labels)
    label=labels.index(clones[0]);n=len(clones)-1
    for s in range(min(4,len(extra))+1):
        actual=Counter(flag(restrict(p,labels+c),len(labels)) for c in combinations(extra,s))
        predicted=Counter()
        for j in range(min(n,s)+1):
            for old in combinations(after,s-j):
                code=restrict(p,labels+old)
                for _ in range(j):
                    code=add_clone(code,label)
                predicted[flag(code,len(labels))]+=comb(n,j)
        require(actual==predicted,"triangular clone identity")
    return 1


def trace(file):
    count=expected=totals=0
    with file.open() as stream:
        for line in stream:
            if line.startswith("HARD "):
                l,r=line[5:].split("|")
                rows=tuple(map(int,l.split()))
                masks=tuple(map(int,r.split()))
                h,g=host(rows,masks[:6]),host(rows,masks[6:])
            elif line.startswith("CROSS "):
                pairs=[]
                for src in line[6:].split("|")[1:]:
                    rows,marks=src.split(":")
                    pairs.append(host(tuple(map(int,rows.split())),tuple(map(int,marks.split()))))
                h,g=pairs
            else:
                if line.startswith("TIE"):
                    raise AssertionError(line)
                if line.startswith("CROSS_TOTAL "):
                    stats=list(map(int,line.split()[1:]))
                    require(stats[-1]==0,"cross residual")
                    expected+=stats[-2];totals+=1
                if line.startswith("TOTAL "):
                    stats=list(map(int,line.split()[1:-1]))
                    r,u=stats[:2]
                    require(stats[2:4]==[1,0] and stats[4]==stats[5]==active_base_count(r,u),
                            "incomplete canonical matrix census")
                    require(sum(stats[6:12])==stats[5] and stats[12]==0,"base coverage")
                    expected+=stats[-1];totals+=1
                continue
            require(all_joints(h)!=all_joints(g),"full nine-card profile "+line)
            count+=1
    require(totals and expected==count,"incomplete terminal trace "+str(file))
    print(f"Full card profiles checked on {count} comparisons in {file.name}",flush=True)


def small():
    covered=placements=chains=mixed=copies=0
    for group in allorders(7):
        for p in group:
            down=reverse(p)
            mid=[i for i in range(len(p)) if p[i] and down[i]]
            if len(mid)!=3:
                continue
            covered+=1
            copies+=clone_identity(p,mid)
            for trial in combinations(range(len(p)),3):
                mask=sum(1<<i for i in trial)
                small=[i for i in trial if not down[i]&mask]
                large=[i for i in trial if not p[i]&mask]
                lower_ok=all(down[i]&~mask for i in small)
                upper_ok=all(p[i]&~mask for i in large)
                require((lower_ok and upper_ok)==(set(trial)==set(mid)),"anchor criterion")
                placements+=1
            edges=[(u,v) for u in mid for v in mid if p[u]&(1<<v)]
            if len(edges)==1:
                z,w=edges[0]
                j=next(x for x in mid if x not in (z,w))
                a,b=[s.bit_count() for s in down],[s.bit_count() for s in p]
                lower=[sum(a[u] for u in range(len(p)) if down[x]&(1<<u)) for x in range(len(p))]
                upper=[sum(b[u] for u in range(len(p)) if p[x]&(1<<u)) for x in range(len(p))]
                s=Fraction(1,a[z]*b[j])
                t=Fraction(1,a[j]*b[w])
                def initial(x,y):
                    if s==t:
                        q=s
                    elif a[z]!=a[j]:
                        q=s+(t-s)*Fraction(a[x]-a[z],a[j]-a[z])
                    else:
                        q=s+(t-s)*Fraction(b[y]-b[j],b[w]-b[j])
                    return a[x]*b[y]*q
                for x in range(len(p)):
                    for y in range(len(p)):
                        if x==y or not p[x] or not down[y] or (p[x]|down[x])&(1<<y):
                            continue
                        c1=Fraction(lower[x]*b[y],a[z]*b[j])
                        c2=Fraction(a[x]*upper[y],a[j]*b[w])
                        require(c1==int((x,y)==(w,j)) and c2==int((x,y)==(j,z)),"length-two selector")
                        score=initial(x,y)+c1*(1-initial(w,j))+c2*(1-initial(j,z))
                        require(score==int(x in mid and y in mid),"cubic incomparable mixed pair test")
                        mixed+=1
            if len(edges)!=3:
                continue
            if any(not a and not b for a,b in zip(p,down)):
                continue
            mid.sort(key=lambda i:down[i].bit_count())
            lo=[i for i,x in enumerate(down) if not x]
            hi=[i for i,x in enumerate(p) if not x]
            rows=tuple(sum(1<<j for j,y in enumerate(hi) if p[x]&(1<<y)) for x in lo)
            masks=tuple(sum(1<<j for j,x in enumerate(lo) if p[x]&(1<<z)) for z in mid)
            masks+=tuple(sum(1<<j for j,y in enumerate(hi) if p[z]&(1<<y)) for z in reversed(mid))
            h=host(rows,masks)
            relabel=lo+hi+mid
            require(all(bool(h[x]&(1<<y))==bool(p[i]&(1<<j))
                        for x,i in enumerate(relabel) for y,j in enumerate(relabel)),"central-chain insertion")
            chains+=1
    print(f"Compared all anchors on {covered} three-middle orders, {placements} triples, {chains} chain insertions")
    print(f"Checked the cubic mixed-root selector on {mixed} eligible ordered pairs")
    print(f"Checked the marked triangular replica identity on {copies} orders")


if __name__=="__main__":
    opt=argparse.ArgumentParser(description=__doc__)
    opt.add_argument("--logs",action="store_true")
    args=opt.parse_args()
    if args.logs:
        trace(BUILD/"threechain-cross.log")
        other_trace("fork")
        other_trace("edge")
        other_trace("ray")
        twin_traces()
        for r,u in ((3,8),(4,7),(5,6),(3,9),(4,8),(5,7),(6,6)):
            trace(BUILD/f"threechain-{r}-{u}.log")
    else:
        small()
        for r,u in ((2,3),(3,3),(3,4),(4,4),(4,5)):
            print(f"Audit {r}+{u}: {active(r,u):,}")
        for m in (14,15):
            ranks=[active(r,m-3-r) for r in range(1,m-3)]
            print(f"{m} active positions: {sum(ranks):,} directed chain types, rank counts {ranks}")
