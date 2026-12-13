"""Validate the finite orbit certificate with integer arithmetic and emit its Lean instances."""
import argparse
from collections import Counter,defaultdict
from functools import reduce
import gzip
from hashlib import sha256
from itertools import permutations,product,chain,combinations_with_replacement
import json
from math import gcd
from pathlib import Path

HERE=Path(__file__).resolve().parent
IDS=[82,86,88,91,98,105,108,111]


def group(f):
    family=set(f)
    cells=defaultdict(list)
    for i in range(9):cells[sum(x>>i&1 for x in f)].append(i)
    rows=sorted(cells.values())
    candidates=product(*(permutations(row) for row in rows))
    for images in candidates:
        perm=dict(zip(chain.from_iterable(rows),chain.from_iterable(images)))
        codes=[0]*512
        for a in range(1,512):
            low=a&-a
            codes[a]=codes[a^low]|(1<<perm[low.bit_length()-1])
        if {codes[a] for a in f}==family:yield codes


def legal(inputs,outputs,family):
    for mask in range(1,1<<len(inputs)):
        yes=[a for j,a in enumerate(inputs) if mask>>j&1]
        count=0
        for b in outputs:
            pre=[s for s in yes if (s|b)==b]
            if pre:
                u=reduce(int.__or__,pre,0)
                for g in family:
                    if (g|b)==b:u|=g
                count+=u==b
        if count<len(yes):return False
    return True


def expand(r):
    f,w=r["family"],r["weights"]
    G=list(group(f))
    assert len(w)==9 and min(w)>=0 and sum(w)>0
    target=Counter();pairs=Counter();trips=Counter()
    for *xs,k in r["terms"]:
        assert type(k)==int and k>0 and all(type(a)==int and 0<=a<512 for a in xs)
        assert len(xs) in (2,4,6)
        h=len(xs)//2
        assert legal(xs[:h],xs[h:],f)
        for g in G:
            v=[g[x] for x in xs]
            if h==1:
                a,b=v
                pairs[a,b,b]+=k
            elif h==2:
                a,b,union,c=v
                a,b=sorted((a,b))
                assert union==a|b
                pairs[a,b,c]+=k
            else:
                trips[tuple(sorted(v[:h])+sorted(v[h:]))]+=k
            for a in v[:h]:target[a]-=k
            for a in v[h:]:target[a]+=k
    weights=[x*len(G) for x in w]
    for a in range(512):
        assert target[a]==sum(v if a>>i&1 else -v for i,v in enumerate(weights))
    for a,b,c in pairs:
        extra=reduce(int.__or__,(g for g in f if (c|g)==c),0)
        assert (a|extra)==c and (b|extra)==c
    div=reduce(gcd,chain(weights,pairs.values(),trips.values()))
    return ([v//div for v in weights],[(a,b,c,k//div) for (a,b,c),k in sorted(pairs.items())],
            [(*t,k//div) for t,k in sorted(trips.items())])


def sparse(r):
    f,w=r["family"],r["weights"]
    assert len(w)==9 and min(w)>=0 and sum(w)>0 and all(type(a)==int for a in w)
    vec=[0]*512
    pairs=[];trips=[]
    for *t,k in r["terms"]:
        assert type(k)==int and k>0 and all(type(a)==int and 0<=a<512 for a in t)
        assert len(t) in (4,6)
        h=len(t)//2
        assert legal(t[:h],t[h:],f)
        for a in t[:h]:vec[a]-=k
        for a in t[h:]:vec[a]+=k
        if h==2:
            a,b,u,v=t
            assert u==a|b
            pv=reduce(int.__or__,(g for g in f if (g|v)==v),0)
            assert (a|pv)==v and (b|pv)==v
            pairs.append((a,b,v,k))
        else:trips.append((*t,k))
    assert vec==[sum(v if a>>i&1 else -v for i,v in enumerate(w)) for a in range(512)]
    return w,pairs,trips


def lit(xs):
    return "["+",".join(map(str,xs))+"]"


def table(rows,naddr):
    width=max(r[-1].bit_length() for r in rows)
    raw=0
    for *indices,k in reversed(rows):
        entry=sum(x<<(9*i) for i,x in enumerate(indices))+(k<<(9*naddr))
        raw=(raw<<(9*naddr+width))+entry
    return f"9 {width} {len(rows)} {hex(raw)}"


def minimal_patterns():
    upward=lambda s:sum(1<<(v-1) for v in range(1,8) if (v&s)==s)
    types=[t for t in range(1,128) if all((t&upward(s))==upward(s)
           for s in range(1,8) if t>>(s-1)&1)]
    legal_triples=[z for z in combinations_with_replacement(types,3)
                   if all(sum(t>>(s-1)&1 for t in z)>=s.bit_count() for s in range(1,8))]
    minimal=[]
    for z in sorted(legal_triples,key=lambda x:sum(t.bit_count() for t in x)):
        if not any(any(all((u&v)==u for u,v in zip(p,z)) for p in permutations(old))
                   for old in minimal):
            minimal.append(z)
    def relabel(t,p):
        return sum(1<<(sum(1<<p[i] for i in range(3) if s>>i&1)-1)
                   for s in range(1,8) if t>>(s-1)&1)
    orbits={min(tuple(sorted(relabel(t,p) for t in r)) for p in permutations(range(3)))
            for r in minimal}
    assert len(types)==18 and len(legal_triples)==263 and len(minimal)==11 and len(orbits)==5
    inputs=tuple(upward(1<<i) for i in range(3))
    frontier=[tuple(sorted(inputs))]
    networks=set(frontier)
    while frontier:
        row=frontier.pop()
        for i,j,k in ((0,1,2),(0,2,1),(1,2,0)):
            updated=tuple(sorted((row[i]&row[j],row[i]|row[j],row[k])))
            if updated not in networks:
                networks.add(updated)
                frontier.append(updated)
    assert networks==set(minimal)
    print("Minimal truth table triples",sorted(minimal),"input orbits",len(orbits))


def collect():
    scratch=HERE/".build"/"ThreeInputExceptions"
    data=(HERE.parent/"FCAnchors"/"DirectSources.json.gz").read_bytes()
    records=json.loads(gzip.decompress(data))["records"]
    def save(name,doc):
        blob=gzip.compress(json.dumps(doc,separators=(",",":")).encode(),compresslevel=9,mtime=0)
        (HERE/name).write_bytes(blob)
        return sha256(blob).hexdigest()
    key=sha256(data).hexdigest()
    doc={"direct_sha256":key,"proofs":{}}
    small={}
    for i in IDS:
        p=json.loads((scratch/f"{i}.json").read_bytes())
        z=json.loads((scratch/f"direct{i}.json").read_bytes())
        assert p["family"]==z["family"]==records[i]["family"]
        expand(p);sparse(z)
        doc["proofs"][str(i)]=p;small[str(i)]=z
    orbit=save("ThreeInputExceptions.json.gz",doc)
    save("ThreeInputExceptionsSparse.json.gz",{"direct_sha256":key,"orbit_sha256":orbit,"proofs":small})


def main():
    arg=argparse.ArgumentParser()
    arg.add_argument("--emit",action="store_true")
    arg.add_argument("--collect",action="store_true")
    args=arg.parse_args()
    minimal_patterns()
    if args.collect:collect()
    orbit=(HERE/"ThreeInputExceptions.json.gz").read_bytes()
    doc=json.loads(gzip.decompress(orbit))
    packed=json.loads(gzip.decompress((HERE/"ThreeInputExceptionsSparse.json.gz").read_bytes()))
    assert packed["orbit_sha256"]==sha256(orbit).hexdigest()
    assert packed["direct_sha256"]==doc["direct_sha256"]
    assert sorted(map(int,packed["proofs"]))==IDS
    direct=(HERE.parent/"FCAnchors"/"DirectSources.json.gz").read_bytes()
    assert sha256(direct).hexdigest()==doc["direct_sha256"]
    records=json.loads(gzip.decompress(direct))["records"]
    assert sorted(map(int,doc["proofs"]))==IDS
    entries=[]
    for i in IDS:
        proof=doc["proofs"][str(i)]
        assert proof["family"]==records[i]["family"]
        expand(proof)
        direct_proof=packed["proofs"][str(i)]
        assert direct_proof["family"]==proof["family"]
        w,pairs,trips=sparse(direct_proof)
        mass=sum(r[-1] for r in pairs)+3*sum(r[-1] for r in trips)
        width=(sum(w)+4*mass).bit_length()
        print(i,"rows",len(proof["terms"]),"expanded pairs",len(pairs),"expanded triples",len(trips),
              "width",width,flush=True)
        if args.emit:
            name="exception"+f"{i:03d}"
            entries.append(f"""
private def weights{i:03d} : List Nat := {lit(w)}
private def pairs{i:03d} : List UnionCone.Term := coneTerms% {table(pairs,3)}
private def triples{i:03d} : List Rule := tripleTerms% {table(trips,6)}

theorem {name} : ¬HasDeficientExtension (maskFamily 9 {lit(proof['family'])}) :=
  ThreeProblems.FCProjection.ThreeInput.forces (width := {width}) (w := weights{i:03d})
    (ts := pairs{i:03d}) (rs := triples{i:03d}) (by decide +kernel)

#print axioms {name}

""")
    if args.emit:
        header="""import FCProjection.ThreeInputExceptions

namespace ThreeProblems.FCAnchors.ConeCertificate

open ThreeProblems.FCDual ThreeProblems.FCAnchors.UnionCone
open ThreeProblems.FCBulk.ConeRadix ThreeProblems.FCProjection.ThreeInput
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxHeartbeats 0
set_option maxRecDepth 65536
"""
        (HERE/"ThreeInputExceptionsAll.lean").write_text(
            header+"".join(entries)+"end ThreeProblems.FCAnchors.ConeCertificate\n",encoding="utf8")


if __name__=="__main__":main()
