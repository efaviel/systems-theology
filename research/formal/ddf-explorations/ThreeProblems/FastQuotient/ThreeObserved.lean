import FastQuotient.WeightedMoments
import FastQuotient.ThreeShape

/-! The six integer measurements in the weight certificate are ordinary deck observations. -/

namespace FastQuotient.Three
open Finset DeckLocal.RigidCore
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical
noncomputable section

def outValue (m w : ℕ) (i : V) : ℕ :=
  if i.val=0 then y m w 1+y m w 3+y m w 5+y m w 7
  else if i.val=1 then y m w 2+y m w 3+y m w 6+y m w 7
  else if i.val=2 then y m w 4+y m w 5+y m w 6+y m w 7 else 0

def inValue (m w : ℕ) (j : V) : ℕ :=
  let c := maskAt m j.val
  if j.val < 3 then 0 else
    (if c.testBit 0 then mass w 0 else 0) +
    (if c.testBit 1 then mass w 1 else 0) +
    (if c.testBit 2 then mass w 2 else 0)

set_option maxHeartbeats 2000000 in
theorem out_value {m : ℕ} (hm : listed m) (w : ℕ) (i : V) :
    weightedOut (edge m) (weight w) i = outValue m w i := by
  obtain rfl|rfl|rfl := hm <;> fin_cases i <;>
    norm_num [weightedOut,Fin.sum_univ_succ,edge,maskAt,outValue,weight,y,col,Nat.testBit,Nat.add_assoc]

set_option maxHeartbeats 2000000 in
theorem in_value {m : ℕ} (hm : listed m) (w : ℕ) (j : V) :
    weightedIn (edge m) (weight w) j = inValue m w j := by
  obtain rfl|rfl|rfl := hm <;> fin_cases j <;>
    norm_num [weightedIn,Fin.sum_univ_succ,edge,maskAt,inValue,weight,Nat.testBit,Nat.add_assoc]

theorem moment_left {I : Type} [Fintype I] (H : I → I → Prop) (w : I → ℕ) (p : ℕ) :
    weightedMoment H w p 0 = ∑ i, w i*(weightedOut H w i)^(p+1) := by
  unfold weightedMoment
  apply sum_congr rfl
  intro i _
  rw [pow_succ,←mul_assoc]
  conv_rhs => rhs; unfold weightedOut
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases h : H i j <;> simp [h]; ring

theorem moment_right {I : Type} [Fintype I] (H : I → I → Prop) (w : I → ℕ) (q : ℕ) :
    weightedMoment H w 0 q = ∑ j, w j*(weightedIn H w j)^(q+1) := by
  unfold weightedMoment
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [pow_succ,←mul_assoc]
  conv_rhs => rhs; unfold weightedIn
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : H i j <;> simp [h]; ring

def observed (H : V → V → Prop) (w : V → ℕ) : List ℕ :=
  [∏ i,w i, weightedMoment H w 1 0,weightedMoment H w 0 1,
   weightedMoment H w 2 0,weightedMoment H w 0 2,weightedMoment H w 2 1]

set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
set_option linter.unnecessarySeqFocus false in
theorem observed_data {m : ℕ} (hm : listed m) (w : ℕ) :
    observed (edge m) (weight w) = data m w := by
  unfold observed
  rw [moment_left _ _ 1,moment_right _ _ 1,moment_left _ _ 2,moment_right _ _ 2]
  simp only [weightedMoment,out_value hm,in_value hm]
  obtain rfl|rfl|rfl := hm <;>
    norm_num [data,product,List.range_succ,Fin.sum_univ_succ,Fin.prod_univ_succ,
      edge,maskAt,outValue,inValue,y,col,weight,Nat.testBit] <;>
    (try simp only [List.cons.injEq,and_true,true_and]) <;> and_intros <;> ring

theorem observed_eq {r s : Fin 15 → Fin 15 → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) (H : V → V → Prop) (free : TwinFree H) (cr cs : Fin 15 → V)
    (pr : ∀ x y, r x y ↔ H (cr x) (cr y)) (ps : ∀ x y, s x y ↔ H (cs x) (cs y)) :
    observed H (fiberSize cr) = observed H (fiberSize cs) := by
  unfold observed
  have base := base_product_eq deck (by decide) free cr cs pr ps (by decide)
  have mom := weightedMoment_eq deck (by decide) cr cs pr ps
  rw [base,mom 1 0 (by decide),mom 0 1 (by decide),mom 2 0 (by decide),
    mom 0 2 (by decide),mom 2 1 (by decide)]

end
end FastQuotient.Three

