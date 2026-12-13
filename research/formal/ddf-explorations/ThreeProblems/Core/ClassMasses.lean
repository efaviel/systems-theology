import Core.RowClassReconstruct
import Mathlib.Data.Finset.Max

/-! A numerical test for uniqueness of the predecessor-class subset.
All positive class sizes may repeat across different orders. Within one
order they may be superincreasing in any order of the degree labels. -/

namespace ThreeProblems.Core.RowClasses

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators Classical
noncomputable section

/-- Each mass exceeds the sum of all smaller masses, and the observed
classes have different masses. -/
def separatedMass {I : Type} [DecidableEq I] (P : Finset I) (w : I → ℕ) : Prop :=
  Set.InjOn w ↑P ∧ ∀ c∈P,(∑ a∈P.filter (fun i => w i<w c),w a)<w c

theorem unique_subset_sum {I : Type} [DecidableEq I] {P S T : Finset I} {w : I → ℕ}
    (separates : separatedMass P w) (left : S⊆P) (right : T⊆P)
    (equality : (∑ i∈S,w i)=∑ i∈T,w i) : S=T := by
  classical
  have work (A : Finset I) : A⊆P → ∀ S⊆A,∀ T⊆A,(∑ i∈S,w i)=(∑ i∈T,w i) → S=T := by
    induction A using Finset.induction_on_max_value w with
    | empty =>
      intro _ S hs T ht _
      exact (subset_empty.mp hs).trans (subset_empty.mp ht).symm
    | insert a A miss maximal ih =>
      intro ap S hs T ht total
      have sub : A⊆P := fun _ h => ap (mem_insert_of_mem h)
      have member : a∈P := ap (mem_insert_self _ _)
      have smaller : A⊆P.filter (fun i => w i<w a) := by
        intro i hi
        refine mem_filter.mpr ⟨sub hi,lt_of_le_of_ne (maximal i hi) ?_⟩
        intro eqn
        exact miss (separates.1 (sub hi) member eqn ▸ hi)
      have bound : (∑ i∈A,w i)<w a :=
        (sum_le_sum_of_subset_of_nonneg smaller (fun _ _ _ => Nat.zero_le _)).trans_lt (separates.2 a member)
      have skip {V : Finset I} (v : V⊆insert a A) (nv : a∉V) : V⊆A := by
        intro i hi
        exact (mem_insert.mp (v hi)).resolve_left (fun eqn => nv (eqn ▸ hi))
      have small {V : Finset I} (v : V⊆insert a A) (nv : a∉V) : (∑ i∈V,w i)<w a :=
        (sum_le_sum_of_subset_of_nonneg (skip v nv) (fun _ _ _ => Nat.zero_le _)).trans_lt bound
      have big {V : Finset I} (av : a∈V) : w a≤∑ i∈V,w i :=
        single_le_sum (fun i _ => Nat.zero_le (w i)) av
      have same : a∈S ↔ a∈T := by
        constructor
        · intro ha
          by_contra no
          have l := big ha
          have r := small ht no
          omega
        · intro ha
          by_contra no
          have l := small hs no
          have r := big ha
          omega
      by_cases hit : a∈S
      · have trim {V : Finset I} (v : V⊆insert a A) : V.erase a⊆A := by
          intro i hi
          exact (mem_insert.mp (v (mem_of_mem_erase hi))).resolve_left (ne_of_mem_erase hi)
        have sums : (∑ i∈S.erase a,w i)=(∑ i∈T.erase a,w i) := by
          have l := sum_erase_add S w hit
          have r := sum_erase_add T w (same.mp hit)
          omega
        have equal := ih sub _ (trim hs) _ (trim ht) sums
        exact (insert_erase hit).symm.trans ((congrArg (insert a) equal).trans (insert_erase (same.mp hit)))
      · exact ih sub _ (skip hs hit) _ (skip ht (fun t => hit (same.mpr t))) total
  exact work P (Subset.rfl) S left T right equality

theorem readable_of_masses {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (U : ∀ c∈palette r,uniform r c) (masses : separatedMass (palette r) (fun c => (rows r c).card)) :
    readable r := by
  intro y T sub total
  exact unique_subset_sum masses sub (filter_subset _ _) (total.trans (sum_classes r U y).symm)

theorem nine_of_masses {n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) (cap : 9 ≤ n) (degrees : degreeProfile r=degreeProfile s)
    (few : (palette r).card ≤ 4) (U : ∀ c∈palette r,uniform r c)
    (masses : separatedMass (palette r) (fun c => (rows r c).card)) :
    ∃ e : Fin n ≃ Fin n,∀ x y,r x y ↔ s (e x) (e y) :=
  nine deck cap degrees few U (readable_of_masses r U masses)

#print axioms unique_subset_sum
#print axioms nine_of_masses

end
end ThreeProblems.Core.RowClasses
