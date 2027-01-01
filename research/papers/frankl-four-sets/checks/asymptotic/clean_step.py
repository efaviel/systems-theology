"""Two connected pairs of triples and a common exterior label."""
from fractions import Fraction as F
from itertools import combinations

A = [frozenset([0,1,2]),frozenset([0,1,3])]
B = [frozenset([4,5,6]),frozenset([4,5,7])]
R = 8
wt = [F(27,5),F(27,5),F(21,5),F(21,5)]+[F(1)]*4+[F(3)]
rows = {}
for i in range(4):
    rows[i] = {T:F(12 if i<2 else 18,5) for T in A if i in T}
    rows[i].update({T|{i}:F(3,10) for T in B})
rows[R] = {T|{R}:F(3,2) for T in A}

for i,row in rows.items():
    assert sum(row.values()) == wt[i] and min(row.values()) > 0
    near=set.union(set(),*row)-{i}
    checks=equal=0
    for k in range(len(near)+1):
        for pts in combinations(near,k):
            S=set(pts)
            if any(T-{i}<S for T in row):continue
            price=sum(wt[x] for x in S)
            fee=sum(q*(2**len(T&S)-1) for T,q in row.items())
            assert fee<=price,(i,S,fee,price)
            checks+=1
            equal+=int(fee==price and k>0)
    print("center",i,"admissible tests",checks,"nonempty equalities",equal)

# Every path loss is at least n-c_i, with i the size modulo four.
def gaps(c1,c3):
    d1,d3=(c1+4)//2,(c3+5)//2
    T=max(c1+d3,c3+d1)
    R=max(c1+d1,c3+d3)
    e=(2,3,3,4)
    last=max(n for n in range(9,45)
             if any(e[(n-i)%4]+c-n>e[n%4] for i,c in ((1,c1),(3,c3))))
    print("c",c1,c3,"odd bounds",d1,d3,"T,R",T,R,
          "last possible failure",last,"recurrence",max(36,T,R-1),
          "ordered suffix",max(32,T-4,R))
    return last,max(36,T,R-1),max(32,T-4,R)

assert gaps(32,33)==(32,51,52)
assert gaps(30,33)==(32,51,52)
assert gaps(32,31)==(32,50,50)
assert gaps(30,31)==(30,48,49)
