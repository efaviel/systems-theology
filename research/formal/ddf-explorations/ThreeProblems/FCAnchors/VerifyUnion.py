"""Verify the exact 4,046-row anchor classification using Python's standard library."""
from collections import Counter
import gzip
from hashlib import sha256
import json
from pathlib import Path

from Inputs import catalogue_bytes

HERE=Path(__file__).resolve().parent
N=1<<9


def load(path):
    return json.loads(gzip.decompress(path.read_bytes()))


def check_family(f):
    return len(set(f))==len(f) and all(type(g) is int and 0<g<N and g.bit_count()==4 for g in f)


def certificate(f,weights,terms):
    """Check every indicator inequality on the least stable test for each input subset."""
    assert check_family(f) and len(weights)==9
    assert all(type(w) is int and w>=0 for w in weights) and sum(weights)>0
    generator_unions={0}
    for g in f:
        generator_unions|={a|g for a in generator_unions}
    reach=[]
    for a in range(N):
        reach.append(sum(1<<b for b in {a|g for g in generator_unions}))
    net=[0]*N
    shape=Counter()
    for inputs,outputs,k in terms:
        m=len(inputs)
        assert m==len(outputs) and m in (2,3) and type(k) is int and k>0
        assert all(type(z) is int and 0<=z<N for z in (*inputs,*outputs))
        unions=[0]*(1<<m)
        for selected in range(1,1<<m):
            one=selected&-selected
            before=selected^one
            unions[selected]=unions[before]|inputs[one.bit_length()-1]
            # A nonempty union of selected inputs may be extended by any
            # union of generators. Include every nonempty subunion.
            implied=reach[unions[selected]]
            subset=(selected-1)&selected
            while subset:
                implied|=reach[unions[subset]]
                subset=(subset-1)&selected
            assert sum((implied>>v)&1 for v in outputs)>=selected.bit_count()
        for a in inputs:net[a]-=k
        for b in outputs:net[b]+=k
        shape[m]+=1
    price=[sum(w if a>>i&1 else -w for i,w in enumerate(weights)) for a in range(N)]
    assert net==price
    return shape


def deficient(r):
    family=r["family"]
    assert check_family(family)
    total=[0]*9
    for coefficient,encoded in r["holes"]:
        assert type(coefficient) is int and coefficient>0
        excluded=int(encoded,16)
        assert 0<=excluded<1<<N
        domain=[a for a in range(N) if not (excluded>>a)&1]
        members=set(domain)
        assert all(a|b in members for a in domain for b in domain)
        assert all(a|g in members for a in domain for g in family)
        for j in range(9):
            total[j]+=coefficient*(2*sum(a>>j&1 for a in domain)-len(domain))
    assert total==r["sums"] and max(total)<0


def main():
    direct_path=HERE/"DirectSources.json.gz"
    direct=load(direct_path)
    ordinary=load(HERE/"ConeSources.json.gz")
    other=load(HERE.parent/"FCProjection"/"ThreeInputExceptionsSparse.json.gz")
    digest=sha256(direct_path.read_bytes()).hexdigest()
    assert digest==ordinary["direct"]==other["direct_sha256"]
    rows=[]
    negative=set()
    for offset,k in [(0,14),(243,13)]:
        text=catalogue_bytes(k,True)
        assert sha256(text).hexdigest()==direct["inputs"][int(k==13)]
        table=[list(map(int,line.split()[1:])) for line in text.decode().splitlines()]
        assert all(len(f)==k and check_family(f) for f in table)
        rows.extend(table)
        old=load(HERE/f"Anchors{k}.json.gz")
        assert old["inputs"]==sha256(text).hexdigest()
        for r in old["negative"]:
            idx=offset+r["anchor"]
            assert 1<=r["anchor"]<=len(table) and r["family"]==table[r["anchor"]-1] and idx not in negative
            deficient(r)
            negative.add(idx)
    positive=set()
    used=set()
    total=Counter()
    for j,r in enumerate(direct["records"]):
        name=str(j)
        assert (name in ordinary["sources"])+(name in other["proofs"])==1
        if name in ordinary["sources"]:
            data=ordinary["sources"][name]
            terms=[((a,b),(a|b,v),k) for a,b,v,k in data["terms"]]
        else:
            data=other["proofs"][name]
            terms=[]
            for word in data["terms"]:
                m=(len(word)-1)//2
                assert len(word)==2*m+1
                terms.append((word[:m],word[m:2*m],word[-1]))
        assert data["family"]==r["family"]
        total+=certificate(r["family"],data["weights"],terms)
        for i,p in r["maps"]:
            assert 1<=i<=len(rows) and sorted(p)==list(range(9)) and i not in positive and i not in negative
            assert all(sum(1<<p[t] for t in range(9) if a>>t&1) in rows[i-1] for a in r["family"])
            positive.add(i)
        used.add(name)
    assert used==set(ordinary["sources"])|set(other["proofs"]) and len(used)==113
    assert positive|negative==set(range(1,len(rows)+1))
    counts=((sum(i<=243 for i in positive),sum(i<=243 for i in negative)),
            (sum(i>243 for i in positive),sum(i>243 for i in negative)))
    assert counts==((239,4),(3785,18))
    print("Verified",len(used),"source decompositions with",total[2],"two-input and",total[3],"three-input terms.")
    print("Fourteen-block anchors: 239 FC and 4 deficient. Thirteen-block anchors: 3785 FC and 18 deficient.")


if __name__=="__main__":
    main()

