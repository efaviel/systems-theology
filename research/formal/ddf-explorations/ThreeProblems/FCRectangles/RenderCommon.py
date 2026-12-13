"""Generate the direct three-satellite Lean certificate from the exact transfer list."""

from collections import Counter
from pathlib import Path
import json
from Render import sweep, perm_code, switch, nat_pair
from VerifyCommon import verify, TRIPLES

HERE=Path(__file__).resolve().parent


def render():
    data=json.loads((HERE/"Claw3.json").read_bytes())
    verify(data)
    w=data["weights"]
    n=len(w)
    N=1<<n
    gs=[g | (1<<j) for g in TRIPLES for j in range(9,n)]
    axes=[((3,4),),((5,6),),((7,8),)]
    axes+=sweep([((0,1),(3,5),(4,6)),((1,2),(5,7),(6,8))])
    axes+=sweep([((i,i+1),) for i in range(9,n-1)])
    def canonical(a):
        for move in axes:a=min(a,switch(move,a))
        return nat_pair(a,a)+1
    row=Counter()
    for a,b,v,k in data["terms"]:
        row[canonical(a)]-=k;row[canonical(b)]-=k
        row[canonical(a|b)]+=k;row[canonical(v)]+=k
    for i in range(N):
        score=sum(x if i>>j&1 else -x for j,x in enumerate(w))
        row[canonical(i)]-=score*data["scale"]
    if any(row.values()):raise ValueError("nonzero sorted coefficient")
    moves=",\n  ".join("⟨["+ ",".join(f"({a},{b})" for a,b in mv)+f"],{perm_code(n,mv):#x}⟩" for mv in axes)
    entries=",\n  ".join("⟨"+",".join(map(str,t))+"⟩" for t in data["terms"])
    intlist=lambda xs:"["+",".join(map(str,xs))+"]"
    def literal(terms):
        values=[(a,2*v if v>=0 else -2*v-1) for a,v in terms]
        kb=max(1,max(a.bit_length() for a,_ in values))
        vb=max(1,max(z.bit_length() for _,z in values))
        word=0
        for a,z in reversed(values):word=(word<<(kb+vb))|(z<<kb)|a
        return f"unpackAtoms {kb} {vb} {len(values)} {word:#x}"
    source=[]
    for a,b,v,k in data["terms"]:
        source.extend([(canonical(a|b),k),(canonical(v),k),(canonical(a),-k),(canonical(b),-k)])
    pre=[f"private def normalizedSource : List Atom := {literal(source)}",
         "private theorem source_eq : terms.flatMap (commonAtoms switches) = normalizedSource := by decide +kernel"]
    ranges=[]; chunks=[]; equalities=[]
    for j,start in enumerate(range(0,N,128)):
        size=min(128,N-start)
        ran=f"(List.range' {start} {size})"
        key=f"cube{j}"; eq=f"cube_eq{j}"
        ranges.append(ran);chunks.append(key);equalities.append(eq)
        target=[(canonical(a),sum(v if a>>i&1 else -v for i,v in enumerate(w))) for a in range(start,start+size)]
        pre.extend([f"private def {key} : List Atom := {literal(target)}",
           f"private theorem {eq} : {ran}.map (fun a => (pairKey switches a a, maskScore {n} weights a)) = {key} := by decide +kernel"])
    boundary=literal([(canonical(0),0),(canonical(N-1),0)])
    pre.append(f"private def boundary : List Atom := {boundary}")
    pre.append(f"private theorem cube_eq : targetAtoms {n} weights switches 0 = "+" ++ ".join(chunks+["boundary"]) +" := by\n"+
          f"  have indexes : List.range (2^{n}) = "+" ++ ".join(ranges)+" := by decide +kernel\n"+
          "  simp only [targetAtoms,indexes,List.map_append,List.append_assoc,"+",".join(equalities)+"]\n  rfl")
    staging="\n\n".join(pre)
    return f"""import FCRectangles.Common
import FCRectangles.FastSwitch

namespace ThreeProblems.FCRectangles.Claw3

open FCDual FCDual.Residual FCAnchors.UnionCone
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def generators : List Nat := {intlist(gs)}
def weights : List Nat := {intlist(w)}

private def unpackAtoms (kb vb : Nat) : Nat → Nat → List Atom
  | 0, _ => []
  | n+1, word =>
    let z := (word >>> kb) % (2^vb)
    let amount : Int := if z % 2=0 then (z/2 : Nat) else -(z/2 : Int)-1
    (word % (2^kb),amount) :: unpackAtoms kb vb n (word >>> (kb+vb))

private def switches : List Switch := [
  {moves}]

private def terms : List Term := [
  {entries}]

private theorem geometry : geometryOK {n} generators weights switches = true := geometry_of_small (by decide +kernel)

{staging}

private theorem numeric : commonOK {n} generators weights switches {data["scale"]} terms = true :=
  by
    unfold commonOK
    rw [source_eq,cube_eq]
    decide +kernel

theorem positive : ¬HasDeficientExtension (maskFamily 12 generators) :=
  common_forces (w := weights) (ss := switches) (scale := {data["scale"]}) (ts := terms)
    (by decide +kernel) geometry numeric

theorem embedded {{m : Nat}} {{G : Family (Fin m)}} (e : Fin 12 ↪ Fin m)
    (copies : ∀ a ∈ maskFamily 12 generators, a.map e ∈ G) : ¬HasDeficientExtension G :=
  fun bad => positive (pullback_deficient e copies bad)

#print axioms positive
#print axioms embedded

end ThreeProblems.FCRectangles.Claw3
"""


if __name__=="__main__":
    (HERE/"Claw3.lean").write_text(render(),encoding="utf-8")
