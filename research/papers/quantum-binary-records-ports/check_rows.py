from math import sqrt
from itertools import product
from collections import Counter
eps=2e-9
counts=Counter()
mx=0.
def rt(a):
    assert a>=-eps,a
    return sqrt(max(0,a))
def rows(P,Q,k,omega,one):
    x,y=omega.real,omega.imag
    if one:
        assert abs(abs(omega)**2-P*Q)<eps and abs(k*k-x*x)<eps
        return [(rt(P), omega/rt(P) if P else rt(Q), -1 if x*k<0 else 1)]
    c,e=(x+k)/2,(x-k)/2
    L=abs(c)+abs(e)
    w1,w2=(c+1j*y*abs(c)/L,e+1j*y*abs(e)/L) if L else (1j*y,0)
    p,q=abs(w1),abs(w2)
    assert p+q<=rt(P*Q)+eps
    if P*Q==0:
        return [(rt(P),0,1),(0,rt(Q),-1)]
    d,f=rt(P*Q-(p-q)**2),rt(P*Q-(p+q)**2)
    X,Y=(d+f)/2,(d-f)/2
    a,b=rt((p*p+X*X)/Q),rt((q*q+Y*Y)/Q)
    return [(a,w1/a if a else rt((p*p+Y*Y)/P),1),(b,w2/b if b else rt((X*X+q*q)/P),-1)]
def run(data,n,real):
    global mx
    P,Q,k=zip(*data)
    M=[p*q for p,q in zip(P,Q)]
    S=[m-c*c for m,c in zip(M,k)]
    selected=-1
    overlap=0
    if n<4 and min(P[0]+Q[0],P[1]+Q[1])>eps:
        selected=next(i for i in (0,1) if M[i]<=M[1-i]+eps and S[i]<=S[1-i]+eps and (not real or S[i]<eps))
        overlap=k[selected]+1j*rt(S[selected] if not real else 0)
    result=[]
    for i in (0,1):
        if P[i]+Q[i]==0:continue
        for u,v,s in rows(*data[i],overlap if i==selected else -overlap,selected>=0 and (i==selected or n==2)):
            if abs(u)+abs(v)<eps:continue
            l,r=(u+v)/sqrt(2),(u-v)/sqrt(2)
            if real:assert abs(l.imag)+abs(r.imag)<eps
            result.append((l,r,s<0,(s<0)^i))
    assert len(result)==n,(len(result),n,data)
    L=R=A=B=D=G=0
    Z=0j
    for l,r,f,g in result:
        L+=abs(l)**2;R+=abs(r)**2;Z+=l.conjugate()*r
        A+=abs(l if f else r)**2/2
        B+=abs(l if g else r)**2/2
        if f!=g:D+=abs(l+r)**2/2;G+=abs(l-r)**2/2
    err=max(abs(1-L),abs(1-R),abs(Z),abs(1-A-B-k[0]),abs(B-A-k[1]),abs(D-P[1]),abs(G-Q[1]))
    assert err<eps,(data,err)
    mx=max(mx,err)
    return (D,G,1-A-B,B-A)

N=16
for a,b,d,r in product((i/N for i in range(N+1)),repeat=4):
    k=(1-a-b,b-a)
    M=((1-d)*(1-r), d*r)
    S=tuple(m-v*v for m,v in zip(M,k))
    if min(S)<0:continue
    data=[(1-d,1-r,k[0]),(d,r,k[1])]
    m=(d+r)/2;c=a+b-2*a*b
    nc=2 if m in (0,1) or m==c==.5 else 4 if (m-c)*(m-.5)<0 else 3
    nr=4 if min(S)>0 else nc
    run(data,nc,False);run(data,nr,True)
    i=1 if m<=.5 else 0
    j=1-i
    t=min(m,1-m); s=rt(M[i])
    nrnd=2 if abs(k[j])<=1-2*t+s+eps else 3
    counts[(nc,nr,nrnd)]+=1
    if t==0:continue
    assert (d-r)**2<=16*a*(1-a)*b*(1-b)+eps
    mixes=[]
    if nrnd==2:
        v=max(-s,min(k[j],s))
        for q,h in product((-1,1),repeat=2):
            weight=(2*t)*((1+q*k[i]/s)/2 if s else .5)*((1+h*v/s)/2 if s else .5)
            P,Q=data[i][0]/(2*t),data[i][1]/(2*t)
            alt=[(P,Q,q*s/(2*t)),(Q,P,h*s/(2*t))]
            if i:alt.reverse()
            mixes.append((weight,run(alt,2,True)))
        if t<.5:
            alt=[(0.,0.,0.),(1.,1.,(k[j]-v)/(1-2*t))]
            if i:alt.reverse()
            mixes.append((1-2*t,run(alt,2,True)))
    else:
        for q in (-1,1):
            alt=data[:]
            alt[i]=(*data[i][:2],q*s)
            weight=(1+q*k[i]/s)/2 if s else .5
            mixes.append((weight,run(alt,3,True)))
    got=[sum(w*row[a] for w,row in mixes) for a in range(4)]
    err=max(abs(f-g) for f,g in zip(got,(d,r,*k)))
    assert err<eps,(got,data)
    mx=max(mx,err)
print('Feasible grid tuples:',sum(counts.values()),'out of',(N+1)**4)
print('By (complex, real, mixed) minimum:',counts)
print('Max residual:',mx)
