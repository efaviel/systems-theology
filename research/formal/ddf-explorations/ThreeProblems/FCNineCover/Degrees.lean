import FCNineCover.Intersections

/-! # Degree sequences as a numerical isomorphism invariant -/

namespace ThreeProblems.FCNineCover

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual

def degreeCode (n : ℕ) (A : List ℕ) : ℕ :=
  (List.ofFn fun i : Fin n => 32^((A.map fun a => if a.testBit i.val then 1 else 0).sum)).sum

def degreeValue {n : ℕ} (F : Family (Fin n)) : ℕ :=
  ∑ i : Fin n, 32^(∑ a ∈ F, if i ∈ a then 1 else 0 : Nat)

theorem degree_rename {n : ℕ} (e : Equiv.Perm (Fin n)) (F : Family (Fin n)) :
    degreeValue (rename e F) = degreeValue F := by
  symm
  apply Fintype.sum_equiv e
  intro i
  have hm (a : Finset (Fin n)) : e i ∈ e.finsetCongr a ↔ i ∈ a := by simp
  simp only [rename, Finset.sum_map, Equiv.coe_toEmbedding, hm]

def degreeInvariant (n : ℕ) : Invariant n where
  value := degreeCode n
  agrees := by
    have exactValue {A : List ℕ} (ha : Good n A) :
        degreeCode n A = degreeValue (unpack n A) := by
      unfold degreeCode degreeValue
      rw [Fin.sum_ofFn]
      apply Finset.sum_congr rfl
      intro i _
      have hg := sum_masks A ha (fun a => if i ∈ a then 1 else 0)
      simpa using hg
    intro A B ha hb q
    obtain ⟨e,h⟩ := q
    rw [exactValue ha, exactValue hb, ← h, degree_rename]

end ThreeProblems.FCNineCover
