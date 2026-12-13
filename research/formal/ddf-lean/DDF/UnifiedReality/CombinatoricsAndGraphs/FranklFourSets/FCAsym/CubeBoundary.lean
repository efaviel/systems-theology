import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAsym.FiberFlow

/-!
# An elementary boundary profile for the Boolean cube

A split at one cube coordinate retains the two smaller cuts. Its crossing
edges are at least the absolute difference of the two slice sizes. This
gives the edge-isoperimetric bounds needed at densities up to one quarter,
from one quarter to three quarters, and from three quarters upward.
-/

namespace FCAsym
open Finset

variable {α : Type} [DecidableEq α]

def cubeVolume (V : Finset α) (f : Finset α → Bool) : ℕ :=
  ∑ s ∈ V.powerset, if f s then 1 else 0

def cubeCut (V : Finset α) (f : Finset α → Bool) : ℕ :=
  ∑ x ∈ V, ∑ s ∈ V.powerset, if x ∉ s ∧ f s ≠ f (insert x s) then 1 else 0

private def crossing (V : Finset α) (f g : Finset α → Bool) : ℕ :=
  ∑ s ∈ V.powerset, if f s = g s then 0 else 1

omit [DecidableEq α] in
private theorem cubeVolume_le (V : Finset α) (f : Finset α → Bool) :
    cubeVolume V f ≤ 2^V.card := by
  calc
    _ ≤ ∑ _s ∈ V.powerset, 1 := sum_le_sum fun s _ => by split <;> omega
    _ = _ := by simp

private theorem volume_insert {V : Finset α} {x : α} (hx : x ∉ V)
    (f : Finset α → Bool) :
    cubeVolume (insert x V) f = cubeVolume V f + cubeVolume V (fun s => f (insert x s)) := by
  simp only [cubeVolume,sum_powerset_insert hx]

omit [DecidableEq α] in
private theorem cross_lower (V : Finset α) (f g : Finset α → Bool) :
    cubeVolume V f ≤ cubeVolume V g + crossing V f g := by
  unfold cubeVolume crossing
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro s _
  cases f s <;> cases g s <;> decide

omit [DecidableEq α] in
private theorem cross_comm (V : Finset α) (f g : Finset α → Bool) :
    crossing V f g = crossing V g f := by
  unfold crossing
  exact sum_congr rfl fun _ _ => if_congr eq_comm rfl rfl

private theorem cut_insert {V : Finset α} {a : α} (ha : a ∉ V)
    (f : Finset α → Bool) :
    cubeCut (insert a V) f = cubeCut V f + cubeCut V (fun s => f (insert a s)) +
      crossing V f (fun s => f (insert a s)) := by
  unfold cubeCut crossing
  rw [sum_insert ha,sum_powerset_insert ha]
  have newDir : (∑ s ∈ V.powerset, if a ∉ s ∧ f s ≠ f (insert a s) then 1 else 0) =
      ∑ s ∈ V.powerset, if f s = f (insert a s) then 0 else 1 := by
    exact sum_congr rfl fun s hs => by
      have has : a ∉ s := fun h => ha (mem_powerset.mp hs h)
      by_cases h : f s = f (insert a s) <;> simp [has,h]
  rw [newDir]
  simp only [mem_insert_self,not_true_eq_false,false_and,ite_false,sum_const_zero,add_zero]
  rw [← sum_add_distrib]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro x hx
  have hxa : x ≠ a := fun e => ha (e ▸ hx)
  rw [sum_powerset_insert ha]
  simp [hxa,insert_comm x a]

private theorem join_profile {m a b left right across : ℕ}
    (ha : a ≤ m) (hb : b ≤ m)
    (hl : min (4*a) (min m (4*(m-a))) ≤ 2*left)
    (hr : min (4*b) (min m (4*(m-b))) ≤ 2*right)
    (h₁ : a ≤ b+across) (h₂ : b ≤ a+across) :
    min (4*(a+b)) (min (2*m) (4*(2*m-(a+b)))) ≤ 2*(left+right+across) := by
  omega

/-- An edge lower bound in terms of the size of either side of the cut. -/
theorem cube_cut_profile (V : Finset α) (f : Finset α → Bool) :
    min (4*cubeVolume V f) (min (2^V.card) (4*(2^V.card-cubeVolume V f))) ≤ 2*cubeCut V f := by
  induction V using Finset.induction_on generalizing f with
  | empty =>
    cases h : f ∅ <;>
      simp only [cubeVolume,cubeCut,powerset_empty,sum_singleton,h,sum_empty,card_empty,pow_zero] <;>
      decide
  | @insert a V ha ih =>
    let g (s : Finset α) := f (insert a s)
    have h₁ := cross_lower V f g
    have h₂ := cross_lower V g f
    rw [cross_comm] at h₂
    have h := join_profile (cubeVolume_le V f) (cubeVolume_le V g)
      (ih f) (ih g) h₁ h₂
    simpa only [card_insert_of_notMem ha,pow_succ',volume_insert ha,cut_insert ha,g] using h

end FCAsym
