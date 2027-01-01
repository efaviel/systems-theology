"""Integer verification of the six-label obstruction in seventeen.tex."""
from math import comb

G={39,45,54,57,58,60}
E={0}
for g in sorted(G):
    E|={x|g for x in E}

C=[{x for x in range(64) if not (x>>i)&1 or
    any(g|x==x and (g>>i)&1 for g in G)} for i in range(6)]

W=[
    [86358,86316,93939,94574,94571,119460],
    [86316,86358,93939,94571,94574,119460],
    [711,711,774,779,779,984],
    [132222,132219,143895,144910,144871,182991],
    [132219,132222,143895,144871,144910,182991],
    [1359,1359,1479,1489,1489,1881],
]
SCALE=[1086,1086,6,1086,1086,6]
MULT=[3520,3520,5248,5392,5392,10031]


def balance(A,j):
    return sum(2*((x>>j)&1)-1 for x in A)


def check_weight(i,w):
    score=[sum((2*((x>>j)&1)-1)*v for j,v in enumerate(w)) for x in range(64)]
    assert min(w)>0 and 0 not in score
    assert min(x for x in score if x>0)>SCALE[i]
    assert all(sum(score[x] for x in A)==(-SCALE[i] if i==j else 0)
               for j,A in enumerate(C))
    assert sum(score[x] for x in E)+sum(w)==SCALE[i]*MULT[i]
    neg=sorted((x for x in range(64) if score[x]<0),key=score.__getitem__)
    assert len(neg)==32
    nodes=0
    leaves=[]

    def visit(r,P,bound):
        nonlocal nodes
        nodes+=1
        if bound>=0:
            return
        if r==len(neg):
            assert sum(score[x] for x in P)==bound
            leaves.append((P,bound))
            return
        x=neg[r]
        if x in P:
            visit(r+1,P,bound)
            return
        # Exclude x. A later word cannot be a subset of x.
        visit(r+1,P,bound-score[x])
        # Include x and close under previous rows and generators.
        new={x|y for y in P|E}-P
        assert all(y not in new for y in neg[:r])
        visit(r+1,P|new,bound+sum(max(score[y],0) for y in new))

    visit(0,set(),sum(score[x] for x in neg))
    assert leaves==[(C[i],-SCALE[i])]
    print(i,'nodes',nodes,'negative leaves',len(leaves),'minimum',-SCALE[i],
          'least positive word',min(x for x in score if x>0),'required',MULT[i])


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert len(E)==13 and set.intersection(*C)==E
    for A in C:
        assert E<=A and all(x|y in A for x in A for y in A)
    assert all(C[i]-C[j] for i in range(6) for j in range(6) if i!=j)
    for i,w in enumerate(W):
        check_weight(i,w)
    # The projected traces in opposite groups remain cross-incomparable.
    A = sum(MULT[i] for i in (2, 3, 4))
    B = sum(MULT) - A
    assert (A, B) == (16032, 17071)
    # If all 320 losses are assigned, no split meets the Harris bound.
    assert min(map(len,C)) == 40
    for loss in range(321):
        x, y = A - loss, B - (320 - loss)
        assert 4*x*y > (65536-x-y)**2
    print("all 321 splits excluded, at least 12840 projected rows lost")
    final=[balance(E,j)+sum(t*balance(A,j) for t,A in zip(MULT,C)) for j in range(6)]
    assert final==[-1]*6
    a=MULT[2]+MULT[5]
    b=sum(MULT)-a
    assert a*b>2**28
    print('forced split',a,b,'product',a*b,'sixteen-label ceiling',2**28)
    batches=[(t+2047)//2048 for t in MULT]
    assert sum(batches)<=comb(6,3)
    print('batches',batches,'total',sum(batches),'balances',final)
    assert all({x|y for x in C[i] for y in C[j]}==set(range(64))
               for i in range(6) for j in range(i))
    rows=len(E)+64+sum(n*len(A)for n,A in zip(MULT,C))
    sizes=[n.bit_length() for n in MULT]
    assert (rows,sum(sizes))==(1380353,77)
    assert all((1<<(r-1))<=n<(1<<r) for r,n in zip(sizes,MULT))
    print('least rows',rows,'parts',sizes,'least auxiliary size there',sum(sizes))


if __name__=='__main__':
    main()
