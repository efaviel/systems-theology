"""Finite checks for Nine.tex. Only the Python standard library is required."""

from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, gcd, prod
from pathlib import Path
import subprocess
import sys

from SecondTrial import allorders, components, deck, induced, members, profile, reverse


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def ordinal_blocks(order):
    n = len(order)
    up, down = order, reverse(order)
    result = []
    first = 0
    for last in range(1,n+1):
        left = [i for i in range(n) if down[i].bit_count() < last]
        cross = sum(up[i].bit_count()-down[i].bit_count() for i in left)
        if len(left) == last and cross == last*(n-last):
            mask = sum(1 << i for i in left if down[i].bit_count() >= first)
            result.append(induced(order,mask))
            first = last
    return result


def check_small_factors():
    totals = []
    for n, orders in enumerate(allorders(5),1):
        shapes = set()
        for order in orders:
            data = [(r.bit_count(),s.bit_count()) for r,s in zip(reverse(order),order)]
            old = 0
            for block in ordinal_blocks(order):
                length = len(block)
                require(all(not(old <= a < old+length) or n-old-length <= b < n-old
                            for a,b in data), "ordinal degrees")
                old += length
            require(old == n,"partition")
            order_blocks = ordinal_blocks(order)
            if len(order_blocks) == 1:
                key = profile(order)
                require(key not in shapes, "ambiguous small factor")
                shapes.add(key)
        totals.append(len(shapes))
    require(totals == [1,1,2,7,31],"small ordinal factors")
    print("PASS degree uniqueness for ordinal factors on 1..5 points",totals)


@cache
def partitions(n, smallest=1):
    if n == 0:
        return ((),)
    return tuple((i,)+rest for i in range(smallest,n+1)
                 for rest in partitions(n-i,i))


@cache
def perm_count(part):
    denominator = 1
    for length, number in Counter(part).items():
        denominator *= length**number*factorial(number)
    return factorial(sum(part))//denominator


@cache
def orbits(rows, columns):
    return sum(gcd(i,j) for i in rows for j in columns)


@cache
def completions(a,c,b,d):
    if min(a,c,b,d)<0:
        return 0
    total = 0
    for ar,cr,bc,dc in product(*(partitions(n) for n in (a,c,b,d))):
        free = orbits(ar,dc)+orbits(cr,bc)+orbits(cr,dc)
        total += perm_count(ar)*perm_count(cr)*perm_count(bc)*perm_count(dc)*(1 << free)
    group = factorial(a)*factorial(c)*factorial(b)*factorial(d)
    result, remainder = divmod(total,group)
    require(remainder == 0,"Burnside quotient")
    return result


def decoration_count(m):
    total = 0
    for left in range(1,m-1):
        right=m-1-left
        for a in range(1,left+1):
            for b in range(1,right+1):
                c,d=left-a,right-b
                total+=(completions(a,c,b,d)-completions(a,c-1,b,d)
                        -completions(a,c,b,d-1)+completions(a,c-1,b,d-1))
    return total


def active_base_count(l,u):
    def matrices(i,j):
        return completions(0,i,0,j)
    return matrices(l,u)-matrices(l-1,u)-matrices(l,u-1)+matrices(l-1,u-1)


def decorations(rows):
    left,right = len(rows),8
    n=left+right+1
    for A in range(1,1 << left):
        eligible=(1 << right)-1
        for row in members(A):
            eligible &= rows[row]
        B=eligible
        while B:
            order=tuple((row << left) | ((1 << (n-1)) if A & (1 << i) else 0)
                        for i,row in enumerate(rows))+(0,)*right+(B << left,)
            yield A,B,order
            B=(B-1) & eligible


def decorated_key(order):
    down = reverse(order)
    p = [r.bit_count() for r in down]
    s = [r.bit_count() for r in order]
    f = [97*a+211*b for a,b in zip(p,s)]
    def grow(vertex, weights, past_coeff, future_coeff):
        return (past_coeff*sum(weights[j] for j in members(down[vertex]))+
                future_coeff*sum(weights[j] for j in members(order[vertex])))
    vertices = range(len(order))
    g = [13*f[i]**2+grow(i,f,29,47) for i in vertices]
    h = [73*f[i]*g[i]+grow(i,g,109,151) for i in vertices]
    t = [101*f[i]*h[i]+197*g[i]**2+grow(i,h,233,317) for i in vertices]
    return tuple(sorted(zip(p,s))), sum(v*v for v in t)


def check_nonidentical_bases():
    pairs = [
        ((240,204,163,30,73,19),(240,204,163,30,81,11)),
        ((248,230,209,135,60,43),(248,230,209,141,58,39)),
    ]
    for first, second in pairs:
        left = [(decorated_key(o),o) for _,_,o in decorations(first)]
        right = [(decorated_key(o),o) for _,_,o in decorations(second)]
        tied = [(p,q) for kp,p in left for kq,q in right if kp == kq]
        full_count = 0
        for p,q in tied:
            # The multiset of joint degree profiles of all nine-cards is
            # a consequence of the exact deck. Canonicalize only surviving ties.
            if card_profiles(p,9) == card_profiles(q,9):
                full_count += 1
                require(deck(p,9) != deck(q,9),"equal nine-decks over different bases")
        print("PASS distinct bipartite bases",len(left),len(right),"rectangles,",
              len(tied),"initial ties,",full_count,"full comparisons")


@cache
def card_profiles(order, size):
    result=Counter()
    past=reverse(order)
    for chosen in combinations(range(len(order)),size):
        mask=sum(1 << v for v in chosen)
        result[tuple(sorted(16*(past[v]&mask).bit_count()+(order[v]&mask).bit_count()
                            for v in chosen))] += 1
    return result


def check_unique_middle():
    tested = 0
    for orders in allorders(6):
        for order in orders:
            down = reverse(order)
            middles = [i for i in range(len(order)) if order[i] and down[i]]
            if len(middles) != 1:
                continue
            z, n = middles[0],len(order)
            z_bit = 1 << z
            for mask in range(1 << n):
                if not (mask & z_bit):
                    continue
                for v in members(mask):
                    has_successor=bool(order[v] & mask)
                    has_predecessor=bool(down[v] & mask)
                    if has_successor:
                        require(down[v].bit_count() == (v==z)*down[z].bit_count(),
                                "source indicator")
                    elif has_predecessor:
                        require(order[v].bit_count() == (v==z)*order[z].bit_count(),
                                "sink indicator")
            tested += 1
    print("PASS single-witness middle indicators on",tested,"orders through six points")


def check_chain_middles():
    orders_tested = masks_tested = 0
    for orders in allorders(6):
        for order in orders:
            n = len(order)
            down = reverse(order)
            middle = sorted((i for i in range(n) if order[i] and down[i]),
                            key=lambda i:down[i].bit_count())
            if len(middle)<2 or any(not (order[i] & (1 << j))
                                    for i,j in zip(middle,middle[1:])):
                continue
            a = [down[i].bit_count() for i in middle]
            b = [order[i].bit_count() for i in middle]
            pairs = sorted(combinations(range(len(middle)),2),key=lambda ij:ij[0]-ij[1])
            def basis(i,j,x,y):
                return prod(x-v for v in a[:i])*prod(y-v for v in b[j+1:])
            coefficients = {}
            def value(x,y):
                return sum(c*basis(i,j,x,y) for (i,j),c in coefficients.items())
            for i,j in pairs:
                target = Fraction(1,a[i]*b[j])
                coefficients[i,j] = (target-value(a[i],b[j]))/basis(i,j,a[i],b[j])
            for i,row in enumerate(order):
                for j in members(row):
                    x,y = down[i].bit_count(),order[j].bit_count()
                    require(x*y*value(x,y)==int(i in middle and j in middle),
                            "triangular two-position middle indicator")
            for mask in range(1 << n):
                vertices = list(members(mask))
                if not vertices or any(row & mask and pre & mask
                                       for i,(row,pre) in enumerate(zip(order,down))
                                       if mask & (1 << i)):
                    continue
                if any(not ((order[i] | down[i]) & mask) for i in vertices):
                    continue
                count = Fraction(1)
                for i in vertices:
                    nodes,degree = (a,down[i].bit_count()) if order[i] & mask else (b,order[i].bit_count())
                    count -= 1-prod(Fraction(node-degree,node) for node in nodes)
                    for j in members(order[i] & mask):
                        x,y = down[i].bit_count(),order[j].bit_count()
                        count += x*y*value(x,y)
                require(count == int(not any(i in middle for i in vertices)),"chain middle deletion")
                masks_tested += 1
            orders_tested += 1
    print("PASS chain middle indicators on",orders_tested,"orders and",masks_tested,"active patterns")


def check_two_middle_tests():
    kinds = Counter()
    residual = Counter()
    for orders in allorders(7):
        for order in orders:
            down = reverse(order)
            middle = [i for i,row in enumerate(order) if row and down[i]]
            if len(middle)!=2:
                continue
            i,j = middle
            if (order[i] | down[i]) & (1 << j):
                continue
            def vector(x,y):
                counts = [0]*8
                for u in members(down[x]):
                    for v in members(order[y]):
                        typ = int(bool(down[y] & (1 << u)))+2*int(bool(order[x] & (1 << v)))
                        typ += 4*int(bool(order[u] & (1 << v)))
                        counts[typ] += 1
                return counts
            orders_of_roots = ((i,j),(j,i))
            u,v = [vector(x,y) for x,y in orders_of_roots]
            p,q = sum(u),sum(v)
            support = [(down[y] & ~down[x]) and (order[x] & ~order[y]) for x,y in orders_of_roots]
            if p==q:
                kinds["equal products"] += 1
                continue
            a = [down[x].bit_count() for x,y in orders_of_roots]
            b = [order[y].bit_count() for x,y in orders_of_roots]
            d = a if a[0]!=a[1] else b
            slope = (Fraction(1,p)-Fraction(1,q))/(d[0]-d[1])
            require(q*(Fraction(1,p)+slope*(d[1]-d[0]))==1,"mixed cubic")
            if not all(support):
                kinds["one possible assignment"] += 1
                continue
            independent = next(((k,l) for k,l in combinations(range(8),2) if u[k]*v[l]!=u[l]*v[k]),None)
            if independent is not None:
                k,l = independent
                det = u[k]*v[l]-u[l]*v[k]
                f,g = Fraction(v[l]-u[l],det),Fraction(u[k]-v[k],det)
                require(all(f*w[k]+g*w[l]==1 for w in (u,v)),"mixed quadratic")
                kinds["independent type vectors"] += 1
            else:
                require(a[0]==a[1] or not down[i]&down[j],"past marginal")
                require(b[0]==b[1] or not order[i]&order[j],"future marginal")
                kinds["proportional residual"] += 1
                base = induced(order,((1 << len(order))-1) ^ (1 << i) ^ (1 << j))
                upper = sum(1 << x for x in range(len(base)) if not base[x])
                if len(components(order))>1:
                    residual["disconnected"] += 1
                elif all(not row or row==upper for row in base):
                    residual["complete bipartite"] += 1
                else:
                    residual["other"] += 1
    print("PASS incomparable middle-pair tests through seven points",sorted(kinds.items()))
    print("Small proportional residual",sorted(residual.items()))


def audit_tall(executable):
    checks=0
    for n,orders in enumerate(allorders(8),1):
        if n<4:
            continue
        expected=Counter()
        for order in orders:
            if len(ordinal_blocks(order)) != 1:
                continue
            # The independent maximal-element generator labels topologically.
            past=reverse(order)
            height=[]
            for lower_set in past:
                height.append(1+max((height[i] for i in members(lower_set)),default=0))
            expected[max(height)] += 1
        for q in range(1,min(n-2,4)+1):
            result=subprocess.run([str(executable),str(n),str(q)],capture_output=True,
                                  text=True,check=True)
            fields=result.stdout.strip().splitlines()[-1].split()
            require(int(fields[6]) == expected[n-q],f"all-type coverage at {n},{q}")
            checks+=1
    print(f"PASS maximum-chain generator against maximal-element generation in {checks} small size/height cases")


if __name__ == "__main__":
    check_small_factors()
    check_unique_middle()
    check_chain_middles()
    check_two_middle_tests()
    check_nonidentical_bases()
    for n in (14,15):
        print("One-middle, no-isolate ordered isomorphism types at",n,decoration_count(n))
        print("Active bipartite bases in remaining rank splits",
              [(l,n-1-l,active_base_count(l,n-1-l)) for l in range(5,(n-1)//2+1)])
    if len(sys.argv)==2 and sys.argv[1]=='--audit-tall':
        audit_tall(Path(__file__).resolve().parent/'.build'/'NineTall.exe')
