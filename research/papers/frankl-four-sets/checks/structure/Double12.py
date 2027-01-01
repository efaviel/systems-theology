"""Double stars at equality on twelve labels. Python 3.10+, standard library."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys


def read(path,n):
    for line in path.read_text(encoding="utf-8-sig").splitlines():
        h,*g=map(int,line.split())
        assert h==len(g)==len(set(g))
        assert all(0<e<1<<n and e.bit_count()==4 for e in g)
        yield g


def prepare(g,n):
    ret=[]
    for i in range(n):
        link=tuple(e^(1<<i) for e in g if e>>i&1)
        support=0
        for t in link:
            support|=t
        tests=[]
        s=support
        while s:
            if not any(t!=s and t&s==t for t in link):
                tests.append((s,tuple((1<<(t&s).bit_count())-1 for t in link)))
            s=(s-1)&support
        choices=[]
        for k in range(min(4,len(link)),0,-1):
            for sel in combinations(range(len(link)),k):
                costs=[(s,sum(co[j] for j in sel)) for s,co in tests]
                costs=[(s,z) for s,z in costs if z>0]
                costs.sort(key=lambda t:840*t[1]//t[0].bit_count(),reverse=True)
                choices.append((k,costs))
        ret.append(choices)
    return ret


def support(links,credits,minimum,cap):
    w=[cap]*len(links)
    sums=[0]*(1<<len(w))
    while True:
        for t in range(1,len(sums)):
            b=t&-t
            sums[t]=sums[t-b]+w[b.bit_length()-1]
        new=[]
        for i,options in enumerate(links):
            goal=w[i]-credits[i]
            best=0
            for k,tests in options:
                amount=goal
                for s,cost in tests:
                    z=sums[s]*k//cost
                    if z<amount:
                        amount=z
                        if amount<=best:
                            break
                if amount>best:
                    best=amount
                    if best==goal:
                        break
            new.append(best+credits[i])
        assert all(minimum[i]<=new[i]<=w[i] for i in range(len(w))), (new,minimum)
        if new==w:
            return w
        w=new


def high(data):
    counts=Counter()
    for h in (13,14,15):
        for g in read(data/f"roots{h}.txt",9):
            assert len(g)==h
            inc=[sum(e>>i&1 for e in g) for i in range(9)]
            links=prepare(g,9)
            for m in range((h-10)//2+1):
                for u in combinations(range(9),m):
                    if any(inc[i]<3 for i in u):
                        continue
                    support(links,[0 if i in u else 6 for i in range(9)],
                            [12 if i in u else 18 for i in range(9)],24)
                    counts[h,m]+=1
    assert counts=={(13,0):40,(13,1):349,(14,0):5,(14,1):45,(14,2):180,
                    (15,0):14,(15,1):126,(15,2):504}
    print("Nine labels by size and uncovered count:",sorted(counts.items()))
    print("Nine-label tests:",sum(counts.values()))


def low(data):
    counts=Counter()
    for g in read(data/"ten_input8.txt",8):
        if len(g) not in (9,10,11):
            continue
        if any(not any(e>>i&1 for e in g) for i in range(8)):
            continue
        links=prepare(g,8)
        for p in (1,2):
            d=len(g)+p-11
            if d not in (0,1):
                continue
            for mark in (range(8) if p==1 and d==1 else [-1]):
                support(links,[4 if i==mark else 6 for i in range(8)],[18]*8,54)
                counts[p,d]+=1
    assert counts=={(1,0):13,(1,1):24,(2,0):51,(2,1):13}
    print("Eight labels by hub degree and missing count:",sorted(counts.items()))
    print("Eight-label tests:",sum(counts.values()))


def arms(data):
    count=0
    smallest=48
    for g in read(data/"roots13.txt",9):
        assert len(g)==13
        links=prepare(g,9)
        for omit in range(9):
            v=support(links,[0 if i==omit else 6 for i in range(9)],[21]*9,48)
            smallest=min(smallest,*v)
            count+=1
    assert count==360 and smallest==22
    print("Eight arms, tests and minimum in units of 4/3",count,smallest)

def verify(target, prices, link, masses):
    assert len(link) == len(set(link)) == len(masses)
    assert min(masses) >= 0 and sum(masses) > 0 and target > 0
    assert all(t.bit_count() in (2, 3) and 0 < t < 1 << len(prices) for t in link)
    total = sum(masses)
    count = 0
    support = 0
    for t in link:
        support |= t
    s = support
    while s:
        if not any(t != s and s & t == t for t in link):
            lhs = sum(m * ((1 << (t & s).bit_count()) - 1) for t, m in zip(link, masses))
            rhs = sum(w for i, w in enumerate(prices) if s >> i & 1)
            assert lhs * target <= rhs * total, (target, prices, link, masses, s)
            count += 1
        s = (s - 1) & support
    return count


def local():
    # At a, use bx, buv and bwz or buw. The test at b is symmetric.
    ct = verify(21, [21, 14, 28, 28, 28, 28], [3, 13, 49], [1, 1, 1])
    ct += verify(21, [21, 14, 28, 28, 28], [3, 13, 21], [1, 1, 1])
    ct += verify(14, [21, 21], [3], [1])
    ct += verify(8, [21, 21, 14], [7], [1])
    assert ct==76
    print("four outer tests, inequalities", ct)



if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    if len(sys.argv)!=2:
        raise SystemExit("Pass the path to the verified bases/data directory")
    data=Path(sys.argv[1])
    low(data)
    high(data)
    arms(data)
    local()
