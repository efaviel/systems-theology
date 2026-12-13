"""Emit a checked two-leaf union certificate with a single shared point weight."""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
WORK=HERE/".build"


def check(row):
    from functools import reduce
    f,w,s=row["family"],row["weights"],row["split"]
    assert len(w)==9 and min(w)>=0 and sum(w)>0 and 0<=s<512
    for j,terms in enumerate(row["rows"]):
        roots=f+([s] if j==0 else [])
        balanced=[0]*512
        for a,b,v,k in terms:
            assert min(a,b,v)>=0 and max(a,b,v)<512 and k>0
            upper=reduce(int.__or__,(g for g in roots if g|v==v),0)
            assert (a|upper==v and b|upper==v) or (j==0 and v==s) or (j==1 and a==s and a|b==b)
            balanced[a]-=k;balanced[b]-=k;balanced[a|b]+=k;balanced[v]+=k
        assert balanced==[sum(x if i>>t&1 else -x for t,x in enumerate(w)) for i in range(512)]


def packed(terms):
    width=max(k.bit_length() for a,b,v,k in terms)
    value=sum((a+(b<<9)+(v<<18)+(k<<27))<<((27+width)*i) for i,(a,b,v,k) in enumerate(terms))
    return f"coneTerms% 9 {width} {len(terms)} {hex(value)}"


def emit(j,record):
    check(record)
    f,w,s=record["family"],record["weights"],record["split"]
    plus,minus=record["rows"]
    widths=[(sum(w)+4*sum(t[-1] for t in tree)).bit_length() for tree in (plus,minus)]
    nums=lambda xs:"["+",".join(map(str,xs))+"]"
    positive=next(i for i,v in enumerate(w) if v>0)
    content=f"""import FCAnchors.ConeContext
import FCBulk.ConeRadix

/-! A checked two-leaf weight certificate. -/

namespace ThreeProblems.FCAnchors.SplitCertificate

open ThreeProblems.FCDual
open ThreeProblems.FCDual.Residual
open ThreeProblems.FCBulk.ConeRadix
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def family{j:03d} : List Nat := {nums(f)}
private def weights{j:03d} : List Nat := {nums(w)}
private def yesTerms{j:03d} : List UnionCone.Term := {packed(plus)}
private def noTerms{j:03d} : List UnionCone.Term := {packed(minus)}

theorem source{j:03d} : ¬HasDeficientExtension (maskFamily 9 family{j:03d}) := by
  apply UnionCone.split_positive (w := weights{j:03d}) {s} yesTerms{j:03d} noTerms{j:03d}
  · exact ⟨{positive},by decide,by decide +kernel⟩
  · exact List.all_eq_true.mp (by decide +kernel)
  · exact List.all_eq_true.mp (by decide +kernel)
  · exact balance_sound (width := {widths[0]}) (by decide +kernel)
  · exact balance_sound (width := {widths[1]}) (by decide +kernel)

#print axioms source{j:03d}

end ThreeProblems.FCAnchors.SplitCertificate
"""
    (HERE/f"ConeSplit{j:03d}.lean").write_text(content,encoding="utf-8")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("ids",type=int,nargs="*")
    p.add_argument("--collect",action="store_true")
    a=p.parse_args()
    bundle=HERE/"ConeSplits.json.gz"
    direct=(HERE/"DirectSources.json.gz").read_bytes()
    fs=json.loads(gzip.decompress(direct))["records"]
    if a.collect:
        data={}
        for f in (WORK/"cones").glob("split*.json"):
            i=int(f.stem[5:]);r=json.loads(f.read_bytes())
            check(r)
            assert fs[i]["family"]==r["family"]
            data[str(i)]=r
        bundle.write_bytes(gzip.compress(json.dumps(dict(direct=sha256(direct).hexdigest(),sources=data),separators=(",",":")).encode(),mtime=0))
    doc=json.loads(gzip.decompress(bundle.read_bytes())) if bundle.exists() else None
    if doc is not None:assert doc["direct"]==sha256(direct).hexdigest()
    for i in a.ids:
        if doc is not None and str(i) in doc["sources"]:r=doc["sources"][str(i)]
        else:r=json.loads((WORK/"cones"/f"split{i:03d}.json").read_bytes())
        assert r["family"]==fs[i]["family"]
        emit(i,r)


if __name__=="__main__":
    main()

