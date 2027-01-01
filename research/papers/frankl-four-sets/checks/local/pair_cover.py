"""Independent rational replay for PairCover.tex and the large support examples."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from collections import Counter


def q(r):
    return F(3*((1<<r)-1)+r,3*(1<<r)+1)


def margins():
    assert tuple(q(r) for r in range(1,4))==(F(4,7),F(11,13),F(24,25))
    for r in (1,2,3):
        def L(a,b):
            return F(3*a,2)+b-q(r)/r*((r-b)*((1<<a)-1)+b*((2<<a)-1))
        low=min(L(a,b) for a in range(2) for b in range(r+1) if a+b)
        excess=-L(2,1)
        assert 0<=excess<q(r)/r
        assert low>=r*excess and ((1<<r)-r-1)*L(2,0)==r*excess
        print('degree',r,'unit',q(r)/r,'excess',excess,'pair',L(2,0),'fallback',low)


def direct_local(own,n,actions):
    bit=1<<own
    B=[x for x in range(1<<n) if not x&bit or any(x&t==t for t in actions)]
    return [2*sum(1 for x in B if (x>>i)&1)-len(B) for i in range(n)]


def local():
    assert direct_local(0,5,(7,11,19))==[-9,7,1,1,1]
    assert direct_local(2,3,(7,))==[1,1,-3]
    for r in range(11):
        actions=[7|(1<<(3+j)) for j in range(r)]
        scores=direct_local(2,3+r,actions)
        assert scores==[(1<<r)-1]*2+[-3*(1<<r)-1]+[1]*r
    print('Direct center, bare tip, and degree 0 through 10 cubes passed')


def graph(inside, profiles):
    N=[set() for _ in range(3+len(profiles))]
    for i,j in ((0,1),(0,2),(1,2)):
        if inside&1:
            N[i].add(j)
            N[j].add(i)
        inside >>= 1
    for y,subset in enumerate(profiles,3):
        assert 1<=subset<=7
        for i in range(3):
            if (subset>>i)&1:
                N[i].add(y)
                N[y].add(i)
    return N


def score(N,i):
    return sum(((q(len(N[y])) if y>=3 else F(1)) for y in N[i]), F(0))


def witness(N,i):
    n=len(N)
    Y=range(3,n)
    s=score(N,i)
    assert s<4
    eps=(4-s)/(2*(2+sum(q(len(N[y])) for y in Y)))
    z={y:(int(i in N[y])+eps)/(3*(1<<len(N[y]))+1) for y in Y}
    # Choose 2a inside the interval from the upper endpoint and its length.
    gap=(4-s)/2
    twice=3*(1<<len(N[i]))+1-sum(z[y] for y in Y if i in N[y])-gap/2
    b={j:(twice+int(j in N[i])+sum(z[y] for y in Y if j in N[y])+eps)/3
       for j in range(3) if j!=i}
    assert min(twice,*b.values(),*z.values())>0
    # Combine test vectors directly by their local supports.
    balances=[F(0)]*(n+2)
    for v in (n,n+1):
        balances[v]-=9*twice/2
        balances[2*n+1-v]+=7*twice/2
        for t in range(3):
            balances[t]+=twice/2
    for j,c in b.items():
        balances[j]-=3*c
        balances[n]+=c
        balances[n+1]+=c
    for j,c in [(i,F(1)),*z.items()]:
        power=1<<len(N[j])
        balances[j]-=(3*power+1)*c
        balances[n]+=(power-1)*c
        balances[n+1]+=(power-1)*c
        for v in N[j]:
            balances[v]+=c
    assert balances[n]==balances[n+1]==-gap/6
    assert balances[i]==-gap/2
    assert all(balances[j]==-eps for j in range(n) if j!=i)
    assert max(balances)<0
    return eps,gap


def replay():
    count=Counter()
    for m in range(6):
        for profiles in combinations_with_replacement(range(1,8),m):
            for inside in range(8):
                N=graph(inside,profiles)
                count['graphs']+=1
                for i in range(3):
                    if score(N,i)<4:
                        witness(N,i)
                        count['bad tip witnesses']+=1
                    else:
                        count['passing tip scores']+=1
    print('All interior graphs and up to five exterior vertices',dict(count))
    for deg1,deg2 in ((8,100),(70,200),(300,1000)):
        N=graph(0,[1]*6+[2]*deg1+[4]*deg2)
        eps,gap=witness(N,0)
        print('Private sizes',6,deg1,deg2,'epsilon',eps,'width',gap)
    for k,s in ((3,3),(4,4),(5,2),(6,1)):
        D=k-s
        N=graph(0,[7]*s+[1]*D+[6]*D)
        eps,gap=witness(N,0)
        assert len(N)+2==[8,9,13,16][k-3]
        assert min(len(N[i]) for i in range(3))==k
        assert sum(1 for y in N[0] if len(N[y])==3)==s
        print('Minimum support M2',k,'leaves, common',s,'points',len(N)+2,
              'bad tip score',score(N,0),'epsilon',eps,'width',gap)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    margins()
    local()
    replay()
