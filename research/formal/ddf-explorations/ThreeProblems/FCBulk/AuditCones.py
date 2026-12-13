"""Recheck the published family rows and the packed integer price identities."""

from collections import Counter
from functools import cache
import gzip
import json
import sys

sys.dont_write_bytecode=True
from Collect import WORK,load_subjects
from ConeCatalogue import SIGNED_FALLBACKS,term_list


@cache
def columns(n,width):
    return [sum((1<<(width*a)) for a in range(1<<n) if a>>j&1) for j in range(n)]


def audit():
    tally=Counter()
    total=longest=highest=0
    misses=set(SIGNED_FALLBACKS)
    omitted=[]
    for i,(n,family,published) in enumerate(load_subjects(),1):
        file=WORK/"cones"/f"{i:04d}.json.gz"
        if not file.is_file():
            if i not in misses:
                raise ValueError(f"missing result for source {i}")
            omitted.append(i)
            continue
        rec=json.loads(gzip.decompress(file.read_bytes()))
        if (rec["n"],rec["family"])!=(n,family):
            raise ValueError(f"source mismatch at {i}")
        w=rec["weights"]
        rules=list(term_list(rec["moves"]))
        width=(4*sum(k for a,b,v,k in rules)+sum(w)).bit_length()
        if min(w)<0 or not any(w) or len(w)!=n:
            raise ValueError(f"invalid point weights in {i}")
        union={}
        value=0
        for a,b,v,k in rules:
            if not (0<=min(a,b,v) and max(a,b,v)<1<<n and k>0):
                raise ValueError(f"invalid term in {i}")
            if v not in union:
                u=0
                for g in family:
                    if g&~v==0:
                        u|=g
                union[v]=u
            if a|union[v]!=v or b|union[v]!=v:
                raise ValueError(f"unreachable common image in {i}")
            value+=(k<<(width*(a|b)))+(k<<(width*v))-(k<<(width*a))-(k<<(width*b))
        ones=((1<<(width*(1<<n)))-1)//((1<<width)-1)
        target=sum(weight*(2*col-ones) for weight,col in zip(w,columns(n,width)))
        if value!=target:
            raise ValueError(f"unequal radix identity in {i}")
        tally["seven" if i<=344 else "eight" if i<=1283 else "supplement"]+=1
        pivot=next(j for j,v in enumerate(published) if v)
        same=all(b*published[pivot]==a*w[pivot] for a,b in zip(published,w))
        if same!=(rec["mode"]=="fixed"):
            raise ValueError(f"weight direction disagrees with the reported search mode at {i}")
        tally["fixed" if same else "free"]+=1
        total+=len(rules)
        longest=max(longest,len(rules))
        highest=max(highest,width)
    if set(omitted)!=misses:
        raise ValueError("the collection of signed fallback rows has changed")
    print("branch-free",dict(tally),"terms",total,"longest",longest,"largest radix bits",highest)
    print("signed exceptions",omitted)


if __name__=="__main__":
    audit()
