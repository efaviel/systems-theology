"""Count zero- and one-middle orders by Burnside's lemma on four vertex sets."""

from functools import cache
from itertools import permutations, product
from math import comb, factorial, gcd

from NinePilotCheck import TOTAL, component_count

INDECOMPOSABLE = {14: 1269310589336, 15: 65562045668340}


@cache
def cycles(n):
    def rec(left, low, parts):
        if left == 0:
            z = 1
            for length in set(parts):
                m = parts.count(length)
                z *= length**m * factorial(m)
            yield parts, factorial(n)//z
        for k in range(low, left+1):
            yield from rec(left-k, k, parts+(k,))
    return tuple(rec(n, 1, ()))


@cache
def orbit(left, right):
    return sum(gcd(x, y) for x in left for y in right)


@cache
def weighted(n, fixed):
    return sum(mult*(1 << orbit(part, fixed)) for part, mult in cycles(n))


@cache
def blocks(s, a, t, b):
    if min(a,b) < 0:
        return 0
    # The selected s by t rectangle is forced to one. All three other
    # rectangles are free, with a and b unselected vertices in each rank.
    numerator = sum(ma*mb*(1 << orbit(pa,pb))*weighted(s,pb)*weighted(t,pa)
                    for pa,ma in cycles(a) for pb,mb in cycles(b))
    divisor = factorial(s)*factorial(a)*factorial(t)*factorial(b)
    assert numerator % divisor == 0
    return numerator//divisor


def active(s,a,t,b):
    return blocks(s,a,t,b)-blocks(s,a-1,t,b)-blocks(s,a,t,b-1)+blocks(s,a-1,t,b-1)


def small(n, connected):
    coeff = [1]+[0]*n
    for size in range(2,min(9,n)+1):
        old = coeff[:]
        coeff = [sum(comb(connected[size]+j-1, j)*old[k-j*size] for j in range(k//size+1))
                 for k in range(n+1)]
    return coeff


def calculated():
    active0,active1 = [1],[0]
    h0,h1 = [1],[0]
    ch0,ch1 = [0],[0]
    for n in range(1,16):
        v = sum(active(0,a,0,n-a) for a in range(1,n))
        w = sum(active(s,a,t,n-1-s-a-t) for s in range(1,n-1)
                for t in range(1,n-s) for a in range(n-s-t))
        active0.append(v)
        active1.append(w)
        h0.append(h0[-1]+v)
        h1.append(h1[-1]+w)
        coeff=[1]+[0]*n
        for size in range(1,n):
            old=coeff[:]
            coeff=[sum(comb(ch0[size]+j-1,j)*old[k-j*size] for j in range(k//size+1))
                   for k in range(n+1)]
        ch0.append(h0[n]-coeff[n])
        ch1.append(h1[n]-sum(ch1[j]*h0[n-j] for j in range(1,n)))
    return active0,active1,h0,h1,ch0,ch1


def direct(n):
    seen = set()
    totals = [0,0,0,0,0,0]
    for down in product(*(range(1<<i) for i in range(n))):
        if down in seen or any((down[j]&~down[i]) for i in range(n)
                               for j in range(i) if down[i]&(1<<j)):
            continue
        for perm in permutations(range(n)):
            order=[0]*n
            mapped={v:i for i,v in enumerate(perm)}
            for i,x in enumerate(perm):
                row=sum(1<<mapped[y] for y in range(n) if down[x]&(1<<y))
                if row>=1<<i:
                    break
                order[i]=row
            else:
                seen.add(tuple(order))
        future=[sum((r>>i)&1 for r in down) for i in range(n)]
        k=sum(bool(d) and bool(u) for d,u in zip(down,future))
        if k>1:
            continue
        totals[k]+=1
        if any(not d and not u for d,u in zip(down,future)):
            continue
        totals[2+k]+=1
        if any(all(down[j]&((1<<r)-1)==(1<<r)-1 for j in range(r,n)) for r in range(1,n)):
            totals[4+k]+=1
    return totals


def union(n, tables):
    a0,a1,h0,h1,c0,c1=tables
    sm0=small(n,c0)
    sm1=sum(c1[j]*sm0[n-j] for j in range(3,10))
    extra0=a0[n]-(n-1)-sm0[n]
    extra1=a1[n]-(n-2)**2-sm1
    if n==14:
        elementary=TOTAL[13]+TOTAL[14]-INDECOMPOSABLE[14]+component_count(14)
    else:
        r14=3*TOTAL[13]-TOTAL[12]
        twice=3*r14-TOTAL[13]
        ordinal=TOTAL[15]-INDECOMPOSABLE[15]-2*INDECOMPOSABLE[14]
        overlap=3*TOTAL[13]-2*TOTAL[12]
        elementary=twice+ordinal-overlap+component_count(15)
    print(f"m={n} all height-two-or-less {h0[n]:,}, all one-middle {h1[n]:,}")
    print(f"  no isolates: {a0[n]:,}, {a1[n]:,}; small components: {sm0[n]:,}, {sm1:,}")
    print(f"  additional two shape families {extra0:,} and {extra1:,}; prior union {elementary:,}")
    print(f"  structural union {elementary+extra0+extra1:,}")
    return elementary+extra0+extra1


if __name__=="__main__":
    tables=calculated()
    for n in range(3,7):
        d=direct(n)
        assert d==[tables[2][n],tables[3][n],tables[0][n],tables[1][n],n-1,(n-2)**2]
    print("Natural-matrix enumeration confirms both shapes and their ordinal overlaps through six.")
    for n in (14,15):
        union(n,tables)
