"""Standalone, exact replay of the two-star prices. Python standard library only."""
from fractions import Fraction as Q

# Centers 1,2,4,8 are a,b,x,c. Link masses use the edge order abx,abc,R,U.
# Omit the entries on edges that do not contain the center.
counts=[0,0]
def bits(t):
    while t:
        yield t&-t
        t &= t-1
def subsets(t):
    s=t
    while s:
        yield s
        s=(s-1)&t
def verify(L,P,w,p):
    assert len(L)==len(P) and min(P)>=0 and sum(P)==p>0
    u=0
    for e in L:u|=e
    counts[0]+=1
    for s in subsets(u):
        if any(e!=s and s&e==e for e in L):continue
        counts[1]+=1
        assert sum(((1<<(s&e).bit_count())-1)*m for e,m in zip(L,P))<=sum(w.get(i,Q(1)) for i in bits(s)),(L,P,s,w)
def prices(edges,masses):
    marks=[1,2,4,8]
    w={i:sum(m) for i,m in zip(marks,masses)}
    for i,m in zip(marks,masses):
        verify([e^i for e in edges if i&e],m,w,w[i])
    return [w[i] for i in marks]

def read(s):
    return [[Q(t) for t in a.split()] for a in s.split('|')]
tables={
 6:(12,[[7,9],[5,9,4],[7,5],[11,5]]),
 10:(188,[[124,170],[124,131,78],[209],[193,48,60]]),
 14:(6498,[[5157,5544],[4338,4725,2457],[6363,3132],[6449,2874,946]])}
for t in (6,10,14):
    n=4-t.bit_count()
    for z in range(1+n):
        R=t|(((1<<n)-1)<<4)
        U=8|(7<<(4+n-z))
        assert (R&U&~15).bit_count()==z
        d,M=tables[t]
        a,b,x,c=prices([7,11,R,U],[[Q(v,d) for v in arr] for arr in M])
        assert min(a,b,x)>=1 and c>=Q(4,3) and a+b+max(x,c)<=5
        print('block',t,z,a,b,x,c)
# No H edge through c. Orient x so that x belongs to R.
for R,m in [(54,'5/8 1/2|7/16 1/2 3/8|11/16 3/8|13/16'),
            (30,'17/29 17/29|14/29 14/29 9/29|20/29 11/29|20/29 11/29')]:
    a,b,x,c=prices([7,11,R],read(m))
    assert min(a,b,x)>=1 and c>=Q(13,16) and a+b+max(x,c)<=4
    print('no U',R,a,b,x,c)


print('links and inequalities',*counts)
