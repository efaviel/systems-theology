import FCBulk.PriorityData
import FCExact.SevenData
import FCDual.Masks

namespace ThreeProblems.FCBulk
open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def goodSource (id : Nat) : Prop :=
  if id < 345 then
    ¬HasDeficientExtension (maskFamily 7 (FCExact.Seven.positive[id-1]?.getD []))
  else ¬HasDeficientExtension (maskFamily 8 (smallEightRow id))

def goodSources (ids : List Nat) : Prop := ∀ i ∈ ids, goodSource i

theorem noSources : goodSources [] := by simp [goodSources]

theorem addSource {i : Nat} {ids : List Nat}
    (h : goodSource i) (hs : goodSources ids) : goodSources (i::ids) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl | htail
  · exact h
  · exact hs j htail

theorem joinSources {a b : List Nat} (ha : goodSources a) (hb : goodSources b) :
    goodSources (a++b) := by
  intro i hi
  exact (List.mem_append.mp hi).elim (ha i) (hb i)

theorem sourceOnEight {i : Nat} (hi : 345 ≤ i) (h : goodSource i) :
    ¬HasDeficientExtension (maskFamily 8 (smallEightRow i)) := by
  simpa [goodSource,Nat.not_lt.mpr hi] using h

end ThreeProblems.FCBulk
