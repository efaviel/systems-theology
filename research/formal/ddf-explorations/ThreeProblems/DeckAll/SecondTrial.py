"""Independent exact checks for the two solution-first trials.

Run on native Python 3. No extra package, generated source or randomness.
Represent strict orders by successor masks. Generate in linear extension order.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations, product, combinations
from fractions import Fraction
from math import comb

def require(b, name):
    if not b:
        raise AssertionError(name)

def members(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def reverse(P):
    return tuple(sum(1 << i for i,r in enumerate(P) if r >> j & 1)
                 for j in range(len(P)))

def profile(P):
    return tuple(sorted((a.bit_count(), b.bit_count()) for a,b in zip(P,reverse(P))))

def induced(P,S):
    v = tuple(members(S))
    return tuple(sum(1 << j for j,y in enumerate(v) if P[x] >> y & 1) for x in v)

@cache
def canon(P):
    # Ordered in/out-degree classes are invariant. Sort exact twins together
    # only when permuting that class cannot change a single matrix entry.
    Q = reverse(P)
    slots = defaultdict(list)
    for i in range(len(P)):
        slots[(P[i].bit_count(),Q[i].bit_count())].append(i)
    groups = []
    for _,v in sorted(slots.items()):
        if len({(P[i],Q[i]) for i in v}) == 1:
            groups.append([tuple(v)])
        else:
            groups.append(permutations(v))
    def ordered(blocks):
        order = sum(blocks, ())
        to = [0] * len(P)
        for j,x in enumerate(order):
            to[x] = 1 << j
        return tuple(sum(to[y] for y in members(P[x])) for x in order)
    return min(ordered(b) for b in product(*groups))

def components(P):
    Q = reverse(P)
    left = (1 << len(P)) - 1
    out = []
    while left:
        c = left & -left
        more = c
        while more:
            i = (more & -more).bit_length() - 1
            more ^= 1 << i
            more |= (P[i] | Q[i]) & ~c
            c |= more
        left ^= c
        out.append(canon(induced(P,c)))
    return tuple(sorted(out))

def deck(P,k):
    return Counter(canon(induced(P,sum(1<<x for x in v)))
                   for v in combinations(range(len(P)),k))

def bounded(P):
    n = len(P)
    return ((1 << (n+2))-2,) + tuple((x<<1)|(1<<(n+1)) for x in P) + (0,)

def invariants(P):
    Q = reverse(P)
    iv = Counter((P[i] & Q[j]).bit_count()
                 for i,r in enumerate(P) for j in members(r))
    chains = Counter()
    anti = Counter()
    for s in range(1<<len(P)):
        k = s.bit_count()
        e = sum((P[x]&s).bit_count() for x in members(s))
        if e == 0:
            anti[k] += 1
        if e == comb(k,2):
            chains[k] += 1
    return (profile(P),tuple(sorted(iv.items())),tuple(sorted(chains.items())),
            tuple(sorted(anti.items())), tuple(sorted(deck(P,3).items())))

def strict(P):
    return all(not (r >> i & 1) and all((P[j] | r)==r for j in members(r))
               for i,r in enumerate(P))

def add_max(P,I):
    return tuple(r | ((1 << len(P)) if I >> i & 1 else 0)
                 for i,r in enumerate(P)) + (0,)

def allorders(limit):
    orders = [()]
    for n in range(1,limit+1):
        out = {}
        for P in orders:
            Q = reverse(P)
            for I in range(1<<(n-1)):
                if all(Q[x] & ~I == 0 for x in members(I)):
                    R = add_max(P,I)
                    out.setdefault(canon(R), R)
        orders = list(out.values())
        yield orders

def experiment():
    for n,orders in enumerate(allorders(8),1):
        require(len(orders)==(0,1,2,5,16,63,318,2045,16999)[n], 'count')
        if n not in (6,8):
            continue
        k=n//2
        # The ordinary 3/4-deck fixes the lower decks at each tested order.
        base = defaultdict(list)
        for P in orders:
            base[profile(P)].append(P)
        buckets=defaultdict(list)
        for group in base.values():
            if len(group)>1:
                for P in group:
                    buckets[tuple(sorted(deck(P,k).items()))].append(P)
        pairs = broken = lost = 0
        ex = annex = None
        for group in buckets.values():
            for P,Q in combinations(group,2):
                if profile(P)!=profile(Q) or canon(P)==canon(reverse(Q)):
                    continue
                if invariants(P)!=invariants(Q):
                    continue
                pairs+=1
                c,d = components(P), components(Q)
                if len(c)>1 or len(d)>1:
                    broken += 1
                    if not set(c) & set(d):
                        lost += 1
                        if ex is None:
                            ex = (P,Q)
                if len(c)==len(d)==1:
                    for A,B in ((P,Q),(reverse(P),reverse(Q))):
                        if annex is None and matched_small_max(A,B):
                            annex = A,B
        require((pairs,broken,lost)=={6:(3,1,1),8:(48,0,0)}[n], 'pair totals')
        print('census n k pairs disconnected no_common',n,k,pairs,broken,lost)
        if ex:
            P,Q=ex
            checkpair(P,Q,k)
            print('missing common component', P, Q, 'component sizes',
                [len(c) for c in components(P)],[len(c) for c in components(Q)])
        if annex:
            P,Q=annex
            checkpair(P,Q,k)
            print('matching least-size maximum card',P,Q,matched_small_max(P,Q))

def checkpair(P,Q,k):
    require(strict(P) and strict(Q), 'poset')
    require(canon(P) not in (canon(Q),canon(reverse(Q))), 'nondual')
    require(invariants(bounded(P))==invariants(bounded(Q)), 'bounded profiles')
    require(all(deck(bounded(P),j)==deck(bounded(Q),j) for j in range(k+1)), 'bounded decks')

def matched_small_max(P,Q):
    def maxes(A):
        B=reverse(A)
        inds = [x for x in range(len(A)) if not A[x]]
        w=min(B[x].bit_count() for x in inds)
        return [(x,w,canon(induced(A,((1<<len(A))-1)^(1<<x)))) for x in inds
                if B[x].bit_count()==w]
    for x,w,u in maxes(P):
        for y,v,z in maxes(Q):
            if w==v and u==z:
                return (x,y,w,u)

def boundary(P,h):
    """Group connected induced h-sets by their exact directed type and external size."""
    Q = reverse(P)
    hist = defaultdict(Counter)
    for c in combinations(range(len(P)), h):
        mask = sum(1 << x for x in c)
        H = induced(P,mask)
        if len(components(H)) != 1:
            continue
        adj = 0
        for x in c:
            adj |= P[x] | Q[x]
        b = (adj & ~mask).bit_count()
        hist[canon(H)][b] += 1
    for A in hist.values():
        for b,count in A.items():
            require(h*count <= len(P)*comb(h+b-1,b), 'exploration bound')
    return hist


def direct_cases():
    A = (24,48,32,0,0,0)
    B = (8,48,48,0,0,0)
    checkpair(A,B,3)
    a = boundary(A,2)[(0,1)]
    b = boundary(B,2)[(0,1)]
    require((a,b)==(Counter({1:2,2:3}),Counter({0:1,2:4})), 'edge histograms')
    for j in (0,1):
        require(sum(r*comb(i,j) for i,r in a.items())==
                sum(r*comb(i,j) for i,r in b.items()), 'truncated moments')
    require(a[0]!=b[0], 'component count hidden')
    P = (208,96,64,128,128,0,0,0)
    Q = (208,160,64,64,128,0,0,0)
    checkpair(P,Q,4)
    require(matched_small_max(P,Q)[:3]==(5,5,1), 'maximum card')
    for R in (P,Q):
        W = reverse(R)
        require([(x,W[x].bit_count()) for x,r in enumerate(R) if not r]
                ==[(5,1),(6,3),(7,3)], 'unique smallest maximum')
    # Use P labels on the common card, omitting vertex 5.
    points = tuple(x for x in range(8) if x!=5)
    def mark(R,x,y):
        return bool(R[x] >> y & 1)
    def sigma(x):
        return {1:3,3:1}.get(x,x)
    require(all(mark(P,x,y)==mark(Q,sigma(x),sigma(y))
                for x in points for y in points), 'punctured isomorphism')
    require(all(mark(P,x,5)==(x==1) and mark(Q,sigma(x),5)==(x==3)
                for x in points), 'two ideals')
    require(not any(p[1]==3 and all(mark(P,x,y)==mark(P,p[i],p[j])
                        for i,x in enumerate(points) for j,y in enumerate(points))
                    for p in permutations(points)), 'nonconjugate ideals')
    for j,want in [(5,8),(6,10),(7,6)]:
        gap=sum((deck(P,j)-deck(Q,j)).values())
        require(gap==want, 'higher deck gap')
        print('extremal example j positive difference',j,gap)
    for R in (A,B,P,Q):
        for h in range(1,len(R)+1):
            boundary(R,h)
    print('PASS two explicit local obstructions')


def constants():
    rho6 = Fraction(2**6 * 6**30 * 7**7,5**45)
    cap = Fraction(41,100)
    require(rho6 < cap, 'exponential ratio')
    initial = 4*84*505*cap**14
    require(initial<1 and Fraction(90,84)**2*cap<1, 'uniform contraction')
    require(35490//6 == 5*1177+30, 'fixed-arm threshold')
    for k in range(35490,35526):
        m = 1170 + 7*(k//6+1)
        d = m-k
        D = max(84, 6*((d+5)//6))
        require(m>=6*D,'endpoint residues')
    # Verify the signed interpolation identity on every polynomial basis
    # vector and the proposed node weights for two small multiples of six.
    for D in (6,12):
        w = D//6
        nodes = [D//2+3*j for j in range(D)]
        coeff = [(-1)**j*Fraction(w,w+j)*comb(w+D-1,D-1)*comb(D-1,j)
                 for j in range(D)]
        for r in range(D):
            require(sum(c*b**r for c,b in zip(coeff,nodes))==int(r==0),
                    'Lagrange weights')
        m,h,d = 6*D,D,D
        M = m-h
        for r in range(d):
            v = [(-1)**b*comb(M,b)*b**r for b in range(M+1)]
            require(all(sum(x*comb(b,j) for b,x in enumerate(v))==0
                        for j in range(M-d+1)), 'moment nullspace')
    print('PASS rational threshold, interpolation and moment basis')
    print('rho^6 =',rho6,'initial upper bound =',initial)


if __name__=='__main__':
    constants()
    direct_cases()
    experiment()

