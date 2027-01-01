"""Independent arithmetic check of sixteen.tex for the nine small_maxima seeds."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb

L8=[209,210,212,216,225,226,228,232,240]
G={
    '5':[23,27,29,30],
    '6a':[45,46,53,54,57,58],
    '6b':[39,45,54,57,58,60],
    '6c':[43,53,54,57,58,60],
    '6d':[51,53,54,57,58,60],
    '7':[101,102,105,106,108,113,114,116,120],
    '8a':[15,46]+L8,
    '8b':[202,204]+L8,
    '8c':sorted([x for x in L8 if x!=216]+[201,202,204]),
}
MULT={
    '5':[3,3,3,3,5],
    '6a':[244,244,352,352,352,671],
    '6b':[3520,3520,5248,5392,5392,10031],
    '6c':[34,34,36,53,73,101],
    '6d':[3,3,3,3,10,10],
    '7':[28,28,47,47,47,209,209],
    '8a':[5,21,21,21,63,76,172,172],
    '8b':[0,26,26,77,131,131,610,610],
    '8c':[20,20,20,497,497,528,3028,3028],
}


def balance(A,i):
    return sum(2*((x>>i)&1)-1 for x in A)


def seeds():
    for name,mult in MULT.items():
        t=int(name[0])
        n=1<<t
        E={0}
        for z in G[name]:
            E|={z|x for x in E}
        tests=[]
        for i in range(t):
            triggers=[z for z in G[name] if z>>i&1]
            if name in ('8a','8b'):
                triggers+={4:[208],5:[224],6:[208,224],7:[208,224]}.get(i,[])
            if name=='8c':
                triggers+={5:[224],6:[200,208,224],7:[200,208,224]}.get(i,[])
            assert all(z>>i&1 for z in triggers)
            C={x for x in range(n) if not x>>i&1 or any(x|z==x for z in triggers)}
            assert E<=C and all(x|y in C for x in C for y in C)
            tests.append(C)
        final=[balance(E,j)+sum(c*balance(T,j)for c,T in zip(mult,tests)) for j in range(t)]
        assert max(final)<0
        delta=sum(Q((n-len(A))*m,n) for A,m in zip(tests,mult))
        high=sum(Q((n-len(A))*(m//13),n) for A,m in zip(tests,mult))
        low=sum(Q((n-len(A))*(m%13),n) for A,m in zip(tests,mult))
        slots=sum(m//13+m%13 for m in mult)
        assert 13*high+low==delta<=11600
        assert slots<=2599 and 3*high+low<=2700 and high+low<=920
        print(name,'max balance',max(final),'delta',delta,'slots',slots,'costs',3*high+low,high+low)


def layers():
    # The two families lie over disjoint regions of the middle layer.
    P=set(range(1,15))
    A={frozenset(s) for r in range(8,15) for s in combinations(P,r) if not {12,13,14}<=set(s)}
    B9={frozenset(s)|{15,16} for s in combinations(range(1,13),7)}
    B9|={frozenset(s)|{13,15,16} for s in combinations(range(1,11),6)}
    B=B9|{s-{j} for s in B9 for j in s}
    assert not A&B and (len(A),len(B),len(B9))==(4990,4182,1002)
    assert all(s-{j} in group for group in (A,B) for s in group if len(s)>8 for j in s)
    free=comb(16,8)-sum(len(s)==8 for s in A|B)
    assert free==7149
    assert 2*(4992+1820)-len(A)-len(B)+2599<=free
    assert 2*(4992+1920)-len(A)-len(B)+2*(432+164)<=free
    assert free-2*(432+164)>=2599
    print('anchor groups',len(A),len(B),'unreserved middle tags',free)


def packet():
    active={7,11,15}
    inactive=set(range(16))-active
    assert [balance(inactive,i)for i in range(4)]==[-3,-3,-1,-1]
    C=[{z for z in range(16)if not z>>i&1 or z in active} for i in range(4)]
    for T in C:
        assert active<=T and 0 in T and all(x|y in T for x in T for y in T)
    M=10*432+12*164
    assert M==6288
    costs=[730+M*(Q(t,16)+Q(13,240)) for t in (3,3,1,1)]
    deep=[2703,2703,921,921]
    for a,b,t,req in [(4992,1820,1,deep),(4992,1920,1,costs),
                      (432,164,13,[max(x,y) for x,y in zip(costs,deep)])]:
        deficit=[-t*sum(h*balance(H,i)for h,H in zip((a,a,b,b),C)) for i in range(4)]
        assert all(x>y for x,y in zip(deficit,req))
        print('packet',a,b,'effective deficits',deficit)
    print('upper costs for earlier blocks',costs[0],costs[2])


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    seeds()
    layers()
    packet()
