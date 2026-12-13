"""Generate exact branch-free Poonen certificates from homogeneous union inequalities."""
import argparse
import ctypes
import gzip
import json
from pathlib import Path
import sys
import time
import warnings

HERE=Path(__file__).resolve().parent
WORK=HERE/".build"
sys.dont_write_bytecode=True
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix,hstack,vstack
from ConeExact import recover,verify


def program(f,n):
    N=1<<n
    closure={0}
    for g in f:
        closure|={a|g for a in closure}
    reach=[sum(1<<b for b in {a|g for g in closure}) for a in range(N)]
    arcs=sorted({(a,a|g) for a in range(N) for g in f if a|g!=a})
    pairs=[]
    for a in range(N):
        for b in range(a+1,N):
            u=a|b
            if (reach[a]|reach[b])>>u&1:continue
            common=reach[a]&reach[b]
            while common:
                v=(common&-common).bit_length()-1
                pairs.append((a,b,u,v))
                common&=~reach[v]
    rows=[];cols=[];values=[]
    for i,(a,b) in enumerate(arcs):
        rows.extend((a,b));cols.extend((i,i));values.extend((-1,1))
    for i,(a,b,u,v) in enumerate(pairs,len(arcs)):
        rows.extend((a,b,u,v));cols.extend((i,i,i,i));values.extend((-1,-1,1,1))
    terms=arcs+pairs
    M=csc_matrix((values,(rows,cols)),shape=(N,len(terms)))
    P=csc_matrix([[1 if a>>i&1 else -1 for i in range(n)] for a in range(N)])
    equal=vstack([hstack([M,-P]),csc_matrix(np.r_[np.zeros(len(terms)),np.ones(n)][None,:])],format="csc")
    return terms,equal,len(arcs)


def solve(f,n):
    terms,M,arcs=program(f,n)
    for method in ["free","minimum_pairs"]:
        c=np.zeros(len(terms)+n)
        if method=="minimum_pairs":c[arcs:len(terms)]=1
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            result=linprog(c,A_eq=M,b_eq=np.r_[np.zeros(1<<n),1.],method="highs",
                           options={"threads":1,"time_limit":45})
        if result.status==2:
            return None
        if not result.success:continue
        for tolerance in [1e-9,1e-11,1e-7]:
            support=[(t,v) for t,v in zip(terms,result.x) if v>tolerance]
            proposed=dict(family=f,weights=result.x[-n:].tolist(),proof=support)
            try:
                exact=recover(proposed)
                verify(exact)
                return exact
            except (ValueError,ZeroDivisionError,AssertionError):
                continue
    return None


def read(rows,i):
    p=WORK/"cones"/f"{i:03d}.json"
    if not p.is_file():return
    data=json.loads(p.read_bytes())
    assert data["family"]==rows[i]["family"]
    verify(data)
    return data


def main():
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("indices",type=int,nargs="*")
    parser.add_argument("--all",action="store_true")
    parser.add_argument("--collect",action="store_true")
    args=parser.parse_args()
    raw=(HERE/"DirectSources.json.gz").read_bytes()
    records=json.loads(gzip.decompress(raw))["records"]
    dest=WORK/"cones"
    dest.mkdir(parents=True,exist_ok=True)
    for i in (range(len(records)) if args.all else args.indices):
        if read(records,i):continue
        start=time.monotonic()
        saved=WORK/f"integer{i}.json"
        if saved.is_file():
            candidate=json.loads(saved.read_bytes())
            assert candidate["family"]==records[i]["family"]
            verify(candidate)
        else:
            candidate=solve(records[i]["family"],9)
        if candidate:
            (dest/f"{i:03d}.json").write_text(json.dumps(candidate,separators=(",",":")),encoding="ascii")
            print("exact",i,len(candidate["terms"]),"terms","weight bits",max(w.bit_length() for w in candidate["weights"]),
                  "seconds",round(time.monotonic()-start,2),flush=True)
        else:
            print("branching needed",i,flush=True)
    if args.collect:
        from hashlib import sha256
        exact={str(i):r for i in range(len(records)) if (r:=read(records,i)) is not None}
        out=dict(direct=sha256(raw).hexdigest(),sources=exact)
        blob=gzip.compress(json.dumps(out,separators=(",",":")).encode(),compresslevel=7,mtime=0)
        (HERE/"ConeSources.json.gz").write_bytes(blob)
        print("frozen exact branch-free sources",len(exact),"of",len(records),"bytes",len(blob),flush=True)


if __name__=="__main__":
    main()

