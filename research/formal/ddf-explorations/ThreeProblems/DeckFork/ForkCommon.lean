import DeckFork.ForkMarker

/-! A shared proper successor of the branches lowers the full-fork marking cost to six positions. -/

namespace DeckFork
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open scoped BigOperators Classical
noncomputable section

abbrev CommonWitness := Unit ⊕ (Unit ⊕ Unit)

def upperBoth (i j : ForkRoot) : Probe (ForkRoot ⊕ Unit) := fun E A =>
  (if A (Sum.inl i) (Sum.inr ()) && A (Sum.inl j) (Sum.inr ()) then 1 else 0) -
  (if E (Sum.inr ()) (Sum.inl i) then 1 else 0)

def commonFuture {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] (x y : Fin n) : ℕ :=
  (Finset.univ.filter fun p => r x p ∧ r y p).card

theorem rooted_upperBoth {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (i j : ForkRoot) (z : ForkRoot → Fin n) :
    rooted r (upperBoth i j) z = (commonFuture r (z i) (z j) : ℤ) - 1 := by
  rw [rooted_one_witness]
  have counts : (∑ v, ((if r (z i) v ∧ r (z j) v then (1:ℤ) else 0) -
      (if v = z i then 1 else 0))) = (commonFuture r (z i) (z j) : ℤ) - 1 := by
    simp [commonFuture,Finset.sum_sub_distrib,Finset.sum_boole]
  rw [← counts]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hi : r (z i) v <;> by_cases hj : r (z j) v <;> by_cases eq : v = z i <;>
    simp [evalProbe,upperBoth,hi,hj,eq]

private def shapeGate : Probe ForkRoot := fun E A =>
  if A 0 1 && A 0 2 && !E 1 2 && !A 1 2 && !A 2 1 then 1 else 0

def commonMarker : Probe (ForkRoot ⊕ CommonWitness) :=
  gate shapeGate (glue (lowerDegree 0 0) (glue (lowerDegree 0 1) (upperBoth 1 2)))

def commonWeight {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] (z : ForkRoot → Fin n) : ℤ :=
  (inDeg r (z 0) : ℤ) * ((inDeg r (z 0) : ℤ) - 1) * ((commonFuture r (z 1) (z 2) : ℤ) - 1)

theorem commonMarker_value {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (z : ForkRoot → Fin n) : rooted r commonMarker z =
    if ForkShapeAt r z then commonWeight r z else 0 := by
  have shape : evalProbe r shapeGate z = if ForkShapeAt r z then 1 else 0 := by
    by_cases h : ForkShapeAt r z
    · rw [ite_eq_left h]
      simpa [evalProbe,shapeGate,ForkShapeAt,and_assoc] using h
    · rw [ite_eq_right h]
      simpa [evalProbe,shapeGate,ForkShapeAt,and_assoc] using h
  simp only [commonMarker,rooted_gate,rooted_glue,shape,rooted_lowerDegree,rooted_upperBoth,sub_zero]
  by_cases h : ForkShapeAt r z <;> simp [h,commonWeight,mul_assoc]

variable {n : ℕ} {P : BoundedCausalSet (Fin n)} [DecidableRel P.before] (F : MiddleFork P)

def CommonUpper : Prop := ∃ u : Fin n, u ≠ P.top ∧ P.before F.left u ∧ P.before F.right u

omit [DecidableRel P.before] in
private theorem not_top {x y : Fin n} (ne : x ≠ y) (yx : ¬P.before y x) : x ≠ P.top := by
  rintro rfl
  exact yx (P.before_top y ne.symm)

theorem MiddleFork.commonWeight_pos (hc : CommonUpper F) : 0 < commonWeight P.before (F.order false) := by
  obtain ⟨u,nt,lu,ru⟩ := hc
  have lt := not_top (P := P) F.apart F.noRight
  have rt := not_top (P := P) F.apart.symm F.noLeft
  have sub : {u,P.top} ⊆ Finset.univ.filter (fun x => P.before F.left x ∧ P.before F.right x) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lu,ru⟩
    · obtain rfl := Finset.mem_singleton.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,P.before_top _ lt,P.before_top _ rt⟩
  have two : 2 ≤ commonFuture P.before F.left F.right := by
    simpa [commonFuture,nt] using Finset.card_le_card sub
  have s := ((F.exhaustive F.stem).2 (Or.inl rfl)).2
  change 0 < (inDeg P.before F.stem : ℤ) * ((inDeg P.before F.stem : ℤ) - 1) *
    ((commonFuture P.before F.left F.right : ℤ) - 1)
  exact mul_pos (mul_pos (by omega) (by omega)) (by omega)

theorem MiddleFork.common_marker : TwoMarks (rooted P.before commonMarker) (F.order false) (F.order true)
    (commonWeight P.before (F.order false)) := by
  have exchange : commonWeight P.before (F.order true) = commonWeight P.before (F.order false) := by
    simp [commonWeight,commonFuture,MiddleFork.order,and_comm]
  have ne : F.order false ≠ F.order true := fun e => F.apart (congrFun e 1)
  intro z
  rw [commonMarker_value]
  by_cases ef : z = F.order false
  · subst z
    simp only [ite_eq_left (F.shape false),ite_eq_right ne,add_zero,ite_true]
  by_cases et : z = F.order true
  · subst z
    simp only [ite_eq_left (F.shape true),ite_eq_right ne.symm,zero_add,exchange,ite_true]
  simp only [ite_eq_right ef,ite_eq_right et,add_zero]
  by_cases shape : ForkShapeAt P.before z
  · rw [ite_eq_left shape]
    by_contra big
    have h0 : 2 ≤ inDeg P.before (z 0) := by
      by_contra! small
      interval_cases h : inDeg P.before (z 0) <;> simp [commonWeight,h] at big
    have here : 0 < commonFuture P.before (z 1) (z 2) := by
      exact Finset.card_pos.mpr ⟨P.top,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        P.before_top _ (not_top (P := P) shape.2.2.1 shape.2.2.2.2),
        P.before_top _ (not_top (P := P) shape.2.2.1.symm shape.2.2.2.1)⟩⟩
    have high : 2 ≤ commonFuture P.before (z 1) (z 2) := by
      by_contra! small
      have one : commonFuture P.before (z 1) (z 2) = 1 := by omega
      simp [commonWeight,one] at big
    have o1 : 2 ≤ outDeg P.before (z 1) := high.trans (Finset.card_le_card (fun _ h =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2.1⟩))
    have o2 : 2 ≤ outDeg P.before (z 2) := high.trans (Finset.card_le_card (fun _ h =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2.2⟩))
    have witness : tripleWeight P.before z ≠ 0 := by
      unfold tripleWeight
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)) (by omega)
    have empty := F.marker z
    rw [forkMarker_value,ite_eq_left shape,ite_eq_right ef,ite_eq_right et,add_zero] at empty
    exact witness empty
  · exact ite_eq_right shape

#print axioms MiddleFork.common_marker
end
end DeckFork
