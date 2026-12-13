import Core.DistinctRows
import Core.ActiveEdges

/-! Reconstruction of an arbitrary directed relation from its ordinary
deck and joint degree multiset when its nonempty rows have distinct
joint degrees. -/

namespace ThreeProblems.Core.DistinctRows

open Finset SmallSource
open DeckLocal.Separation (degreeCode)
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical
noncomputable section

variable {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]

/-- For p named nonempty rows, the edge among any two rows costs 2p+1.
A common-neighbor count on a t-subset costs 1+t+t(p-t). These observations
reconstruct every column, including repeated and empty ones. -/
theorem reconstruct (deck : SameDeck r s k) (kn : k ≤ n) (profile : degreeProfile r=degreeProfile s)
    (unique : Function.Injective (fun i : ↥(active r) => degreeCode r i.1))
    (budget : 2*(active r).card+1 ≤ k)
    (subsets : ∀ t ≤ (active r).card, 1+t+t*((active r).card-t) ≤ k) :
    ∃ g : Fin n ≃ Fin n, ∀ x y, r x y ↔ s (g x) (g y) := by
  classical
  let I := ↥(active r)
  let A := Equiv.refl I
  let C (i : I) := degreeCode r i.1
  obtain ⟨raw,h⟩ := DeckLocal.Separation.degree_alignment r s profile
  let B : I ≃ ↥(active s) := raw.subtypeEquiv (fun i => by simp [active,(h i).1])
  have names (i : I) : degreeCode s (B i).1=C i := by
    change degreeCode s (raw i.1)=degreeCode r i.1
    simp only [degreeCode,(h _).1,(h _).2]
  have p : Fintype.card I=(active r).card := Fintype.card_coe _
  apply assemble_all B
  · exact ActiveEdges.aligned deck kn A B C unique (fun _ => rfl) names (by simpa only [p] using budget)
  · apply SparseColumns.fibers_of_common
    intro T
    apply common_eq deck kn A B C (fun _ => rfl) names T
    · exact fun i hi j hj eq => hj (unique eq ▸ hi)
    · have cap := card_le_univ T
      rw [p] at cap ⊢
      exact subsets _ cap

/-- Four distinct positive row labels suffice at nine, with no structural
restriction on the remaining rows or columns and no height restriction. -/
theorem nine_four (deck : SameDeck r s 9) (kn : 9 ≤ n) (profile : degreeProfile r=degreeProfile s)
    (unique : Function.Injective (fun i : ↥(active r) => degreeCode r i.1))
    (small : (active r).card ≤ 4) :
    ∃ g : Fin n ≃ Fin n, ∀ x y, r x y ↔ s (g x) (g y) := by
  apply reconstruct deck kn profile unique (by omega)
  intro t ht
  have t4 : t≤4 := ht.trans small
  interval_cases t <;> omega

#print axioms reconstruct
#print axioms nine_four

end
end ThreeProblems.Core.DistinctRows
