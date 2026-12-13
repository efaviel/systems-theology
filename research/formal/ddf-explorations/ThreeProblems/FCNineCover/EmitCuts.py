"""Encode the selected deletion witness for each admissible pair graph."""

from pathlib import Path

from Generate import HERE


def write():
    data=[list(map(int,s.split())) for s in (HERE/".build"/"double"/"cuts.txt").read_text().splitlines()]
    live=[];lookup=[]
    for r in data:
        assert len(r)==1+2*r[0]
        if not r[0]:
            lookup.append(0)
            continue
        values=sorted(u*16+w for u,w in zip(r[1::2],r[2::2]))
        assert len({v//16 for v in values})==len(values) and max(v%16 for v in values)<16
        live.append(values);lookup.append(len(live))
    assert len(live)<512
    pages=[sum(v<<(9*i) for i,v in enumerate(lookup[j:j+64])) for j in range(0,len(lookup),64)]
    s="""import FCNineCover.Invariant

/-! # Indexed deletion witnesses for the attainable seven-point pair graphs -/

namespace ThreeProblems.FCNineCover.Double

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
"""
    for j,a in enumerate(live):
        s+=f"\nprivate def row{j+1} : Array Nat := #["+ ",\n  ".join(",".join(map(hex,a[i:i+16])) for i in range(0,len(a),16))+"]\n"
    s+="\nprivate def liveRows : Array (Array Nat) := #[#[],"+",".join(f"row{i+1}" for i in range(len(live)))+"]\n"
    s+="\nprivate def packedIndex : Array Nat := #["+ ",\n  ".join(",".join(map(hex,pages[i:i+4])) for i in range(0,len(pages),4))+"]\n"
    s+="""
def cutWords (i : Nat) : Array Nat :=
  let page := packedIndex[i/64]?.getD 0
  let k := (page >>> (9*(i%64)))%512
  liveRows[k]?.getD #[]

def findCut (row : Array Nat) (u : Nat) : Nat → Nat → Nat → Option Nat
  | 0,_,_ => none
  | fuel+1,lo,hi =>
    if hi≤lo then none else
      let mid:=(lo+hi)/2
      match row[mid]? with
      | none => none
      | some word =>
        if word/16=u then some word else
        if word/16<u then findCut row u fuel (mid+1) hi else findCut row u fuel lo mid

theorem findCut_mem {row : Array Nat} {u fuel lo hi w : Nat}
    (h : findCut row u fuel lo hi=some w) : w∈row ∧ w/16=u := by
  induction fuel generalizing lo hi with
  | zero => simp [findCut] at h
  | succ n ih =>
    by_cases empty : hi≤lo
    · simp [findCut,empty] at h
    · cases atmid : row[(lo+hi)/2]? with
      | none => simp [findCut,empty,atmid] at h
      | some x =>
        simp only [findCut,empty,↓reduceIte,atmid] at h
        by_cases hit : x/16=u
        · simp only [hit,↓reduceIte,Option.some.injEq] at h
          subst w
          exact ⟨Array.mem_of_getElem? atmid,hit⟩
        · simp only [hit,↓reduceIte] at h
          split at h <;> exact ih h

def cut (pairId u : Nat) : Bool :=
  let row := cutWords pairId
  (findCut row u 16 0 row.size).isSome

theorem cut_word {i u : Nat} (h : cut i u) : ∃ w ∈ cutWords i, w/16=u := by
  unfold cut at h
  cases hw : findCut (cutWords i) u 16 0 (cutWords i).size with
  | none => simp [hw] at h
  | some w => exact ⟨w,findCut_mem hw⟩

end ThreeProblems.FCNineCover.Double
"""
    (HERE/"CutData.lean").write_text(s,encoding="utf-8",newline="\n")


if __name__=="__main__": write()
