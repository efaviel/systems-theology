"""Contract the signed port profiles and check cancellation after forgetting labels."""
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
import random

from port_switch import bits, ordered_key, restrict, transpose

order_key = cache(ordered_key)


def candidates():
    result = {}
    for line in Path(".build/allPorts.txt").read_text().splitlines():
        if not line.startswith("example "):
            continue
        n,h,a,b,*rows = map(int,line.split()[1:])
        if h != (n+1)//2:
            continue
        code = min(order_key(tuple(rows),a,b), order_key(tuple(rows),b,a))
        result.setdefault(n,set()).add(code)
    return {n: sorted(v) for n,v in result.items()}


def both_rooted(rows, a, b, rest):
    m = restrict(rows,(a,b)+rest)
    return order_key(m,0,1)


@cache
def profile(rows, h):
    n = len(rows)
    count = Counter()
    for rest in combinations(range(2,n),h-1):
        for a,sign in ((0,1),(1,-1)):
            sub = restrict(rows,(a,)+rest)
            # A second, fixed dummy root is deleted after canonicalization.
            pad = order_key(sub+(0,), 0, h)
            key = restrict(pad,(0,)+tuple(range(2,h+1)))
            count[1,key] += sign
            count[2,key] -= sign
    for rest in combinations(range(2,n),h-2):
        count[3,both_rooted(rows,0,1,rest)] += 1
        count[3,both_rooted(rows,1,0,rest)] -= 1
    return tuple(sorted((key,v) for key,v in count.items() if v))


@cache
def marked_join(first, second, dense=False):
    a,x=first
    b,y=second
    if dense:
        y=transpose(y)
    else:
        x=transpose(x)
    res=list(x)+[v<<len(x) for v in y]
    if dense:
        across=((1<<len(y))-1)<<len(x)
        for i in range(len(x)):
            res[i]|=across
    for sign in (0,1):
        if a>>sign&1 and b>>sign&1:
            i,j = (sign if a==3 else 0), (sign if b==3 else 0)
            res[i] ^= 1 << (len(x)+j)
    return tuple(res)


@cache
def card_feature(first, second, dense):
    return ordinary_feature(marked_join(first, second, dense))


def ordinary_feature(rows):
    cols=transpose(rows)
    initial=[(r.bit_count(),c.bit_count()) for r,c in zip(rows,cols)]
    neighbors=[hash((initial[i], tuple(sorted(initial[j] for j in bits(row))),
                     tuple(sorted(initial[j] for j in bits(col)))))
               for i,(row,col) in enumerate(zip(rows,cols))]
    return hash(tuple(sorted(neighbors)))


@cache
def signed_count(a,b,dense):
    return sum(x*y*card_feature(i,j,dense) for i,x in a for j,y in b)


def contraction(a,b,j,dense):
    d,e=(len(a)+1)//2,(len(b)+1)//2
    return sum(signed_count(profile(a,h),profile(b,j-h),dense)
               for h in range(d,min(j-e,len(a))+1))


def height_two(rows):
    return all(not row or not col for row,col in zip(rows,transpose(rows)))


def full_join(a,b,swapped,dense):
    if swapped:
        b=restrict(b,(1,0)+tuple(range(2,len(b))))
    return marked_join((3,a),(3,b),dense)


def check_identity(cats):
    from itertools import combinations
    rng=random.Random(1782587207)
    for dense in (False,True):
        for n,m in ((5,5),(5,7),(6,7)):
            for trial in range(2):
                a,b=rng.choice(cats[n]),rng.choice(cats[m])
                x,y=full_join(a,b,False,dense),full_join(a,b,True,dense)
                j=(n+1)//2+(m+1)//2
                delta=sum(ordinary_feature(restrict(x,T))-ordinary_feature(restrict(y,T))
                          for T in combinations(range(n+m),j))
                assert contraction(a,b,j,dense)==2*delta
    print("PASS 12 direct comparisons of the signed-profile identity",flush=True)


def run():
    cats=candidates()
    check_identity(cats)
    with Path(".build/switch_candidates.txt").open("w") as out:
        for m,k,dense in ((13,8,False),(14,9,False),(15,9,False),(17,10,False),
                          (13,8,True),(14,9,True),(15,9,True)):
            start=0
            counts=Counter()
            splits=Counter()
            for a,first in cats.items():
                b=m-a
                if b<a or b not in cats:
                    continue
                for i,row in enumerate(first):
                    for idx,other in enumerate(cats[b]):
                        if a==b and idx<i:
                            continue
                        if m==17 and not(height_two(row) and height_two(other)):
                            continue
                        start+=1
                        al,be=(a+1)//2,(b+1)//2
                        for j in range(al+be,k+1):
                            if contraction(row,other,j,dense):
                                counts[j]+=1
                                break
                        else:
                            counts['survived']+=1
                            splits[a,b]+=1
                            x=full_join(row,other,False,dense)
                            y=full_join(row,other,True,dense)
                            print(k,m,*x,*y,file=out)
            print("contracted",m,k,"dense",dense,"tested",start,"rejection_by_card_size",counts,"surviving_splits",splits,flush=True)


if __name__=="__main__":
    run()
