import DeckFork.Middle
import DeckFork.Observations

/-! A polynomial test on seven slots isolates both orientations of the full middle fork. -/

namespace DeckFork
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators Classical
noncomputable section

abbrev ForkRoot := Fin 3
abbrev ForkWitness := Unit ⊕ (Unit ⊕ (Unit ⊕ Unit))

def MiddleFork.order {n : ℕ} {P : BoundedCausalSet (Fin n)} [DecidableRel P.before]
    (F : MiddleFork P) (flip : Bool) : ForkRoot → Fin n :=
  if flip then ![F.stem,F.right,F.left] else ![F.stem,F.left,F.right]

@[simp] theorem MiddleFork.order_false {n : ℕ} {P : BoundedCausalSet (Fin n)}
    [DecidableRel P.before] (F : MiddleFork P) : F.order false = ![F.stem,F.left,F.right] := rfl

@[simp] theorem MiddleFork.order_true {n : ℕ} {P : BoundedCausalSet (Fin n)}
    [DecidableRel P.before] (F : MiddleFork P) : F.order true = ![F.stem,F.right,F.left] := rfl



private def forkShape : Probe ForkRoot := fun E A =>
  if A 0 1 && A 0 2 && !E 1 2 && !A 1 2 && !A 2 1 then 1 else 0

def ForkShapeAt {n : ℕ} (r : Fin n → Fin n → Prop) (z : ForkRoot → Fin n) : Prop :=
  r (z 0) (z 1) ∧ r (z 0) (z 2) ∧ z 1 ≠ z 2 ∧ ¬r (z 1) (z 2) ∧ ¬r (z 2) (z 1)

def forkMarker : Probe (ForkRoot ⊕ ForkWitness) :=
  gate forkShape (glue (lowerDegree 0 0) (glue (lowerDegree 0 1)
    (glue (upperDegree 1 1) (upperDegree 2 1))))

def tripleWeight {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] (z : ForkRoot → Fin n) : ℤ :=
  (inDeg r (z 0) : ℤ) * ((inDeg r (z 0) : ℤ) - 1) *
    ((outDeg r (z 1) : ℤ) - 1) * ((outDeg r (z 2) : ℤ) - 1)

theorem forkMarker_value {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (z : ForkRoot → Fin n) :
    rooted r forkMarker z = if ForkShapeAt r z then tripleWeight r z else 0 := by
  have shape : evalProbe r forkShape z = if ForkShapeAt r z then 1 else 0 := by
    by_cases h : ForkShapeAt r z
    · rw [ite_eq_left h]
      simpa [evalProbe,forkShape,ForkShapeAt,and_assoc] using (show ForkShapeAt r z from h)
    · rw [ite_eq_right h]
      simpa [evalProbe,forkShape,ForkShapeAt,and_assoc] using h
  simp only [forkMarker,rooted_gate,rooted_glue,shape,rooted_lowerDegree,rooted_upperDegree,sub_zero]
  by_cases h : ForkShapeAt r z <;> simp [h,tripleWeight,mul_assoc]

section Bounded
variable {n : ℕ} {P : BoundedCausalSet (Fin n)} [DecidableRel P.before] (F : MiddleFork P)

theorem MiddleFork.shape (flip : Bool) : ForkShapeAt P.before (F.order flip) := by
  cases flip
  · exact ⟨F.leftBranch,F.rightBranch,F.apart,F.noLeft,F.noRight⟩
  · exact ⟨F.rightBranch,F.leftBranch,F.apart.symm,F.noRight,F.noLeft⟩

theorem MiddleFork.weight_flip : tripleWeight P.before (F.order true) = tripleWeight P.before (F.order false) := by
  unfold tripleWeight
  simp [MiddleFork.order, mul_right_comm]

theorem MiddleFork.weight_pos : 0 < tripleWeight P.before (F.order false) := by
  have s := ((F.exhaustive F.stem).2 (Or.inl rfl)).2
  have l := ((F.exhaustive F.left).2 (Or.inr (Or.inl rfl))).1
  have r := ((F.exhaustive F.right).2 (Or.inr (Or.inr rfl))).1
  change 0 < (inDeg P.before F.stem : ℤ) * ((inDeg P.before F.stem : ℤ) - 1) *
    ((outDeg P.before F.left : ℤ) - 1) * ((outDeg P.before F.right : ℤ) - 1)
  exact mul_pos (mul_pos (mul_pos (by omega) (by omega)) (by omega)) (by omega)

private theorem fork_orient {z : ForkRoot → Fin n} (shape : ForkShapeAt P.before z)
    (h0 : IsMiddle P.before (z 0)) (h1 : IsMiddle P.before (z 1))
    (h2 : IsMiddle P.before (z 2)) : z = F.order false ∨ z = F.order true := by
  obtain ⟨s1,s2,ne,_,_⟩ := shape
  have ns1 : z 0 ≠ z 1 := fun e => P.irrefl _ (e ▸ s1)
  have ns2 : z 0 ≠ z 2 := fun e => P.irrefl _ (e ▸ s2)
  have stem : z 0 = F.stem := by
    rcases (F.exhaustive _).1 h0 with hs | hl | hr
    · exact hs
    · rcases (F.exhaustive _).1 h1 with hs | h | h
      · exact False.elim ((P.asymm F.leftBranch) (hl ▸ hs ▸ s1))
      · exact False.elim (ns1 (hl.trans h.symm))
      · exact False.elim (F.noLeft (hl ▸ h ▸ s1))
    · rcases (F.exhaustive _).1 h1 with hs | h | h
      · exact False.elim ((P.asymm F.rightBranch) (hr ▸ hs ▸ s1))
      · exact False.elim (F.noRight (hr ▸ h ▸ s1))
      · exact False.elim (ns1 (hr.trans h.symm))
  rcases (F.exhaustive _).1 h1 with h | hl | hr
  · exact False.elim (ns1 (stem.trans h.symm))
  · rcases (F.exhaustive _).1 h2 with h | h | h
    · exact False.elim (ns2 (stem.trans h.symm))
    · exact False.elim (ne (hl.trans h.symm))
    · exact Or.inl (funext fun i => by fin_cases i <;> assumption)
  · rcases (F.exhaustive _).1 h2 with h | h | h
    · exact False.elim (ns2 (stem.trans h.symm))
    · exact Or.inr (funext fun i => by fin_cases i <;> assumption)
    · exact False.elim (ne (hr.trans h.symm))

private theorem out_pos_of_apart {x y : Fin n} (ne : x ≠ y) (hyx : ¬P.before y x) :
    0 < outDeg P.before x := by
  have nt : x ≠ P.top := by
    rintro rfl
    exact hyx (P.before_top y ne.symm)
  exact Finset.card_pos.mpr ⟨P.top,Finset.mem_filter.mpr ⟨Finset.mem_univ _,P.before_top x nt⟩⟩

theorem MiddleFork.marker : TwoMarks (rooted P.before forkMarker) (F.order false) (F.order true)
    (tripleWeight P.before (F.order false)) := by
  intro z
  rw [forkMarker_value]
  have ne : F.order false ≠ F.order true := fun e => F.apart (congrFun e 1)
  by_cases ef : z = F.order false
  · subst z
    simp only [ite_eq_left (F.shape false),ite_eq_right ne,add_zero,ite_true]
  by_cases et : z = F.order true
  · subst z
    simp only [ite_eq_left (F.shape true),ite_eq_right ne.symm,zero_add,F.weight_flip,ite_true]
  simp only [ite_eq_right ef,ite_eq_right et,add_zero]
  by_cases shape : ForkShapeAt P.before z
  · rw [ite_eq_left shape]
    by_contra big
    have h0 : 2 ≤ inDeg P.before (z 0) := by
      by_contra! small
      interval_cases h : inDeg P.before (z 0) <;> simp [tripleWeight,h] at big
    have h1 : 2 ≤ outDeg P.before (z 1) := by
      have positive := out_pos_of_apart (P := P) shape.2.2.1 shape.2.2.2.2
      by_contra! small
      have one : outDeg P.before (z 1) = 1 := by omega
      simp [tripleWeight,one] at big
    have h2 : 2 ≤ outDeg P.before (z 2) := by
      have positive := out_pos_of_apart (P := P) shape.2.2.1.symm shape.2.2.2.1
      by_contra! small
      have one : outDeg P.before (z 2) = 1 := by omega
      simp [tripleWeight,one] at big
    have q1 := DeckLocal.Height.below_of_edge P.irrefl P.trans shape.1
    have q2 := DeckLocal.Height.below_of_edge P.irrefl P.trans shape.2.1
    have m0 : IsMiddle P.before (z 0) := ⟨h1.trans q1.1.le,h0⟩
    have m1 : IsMiddle P.before (z 1) := ⟨h1,h0.trans q1.2.le⟩
    have m2 : IsMiddle P.before (z 2) := ⟨h2,h0.trans q2.2.le⟩
    exact (fork_orient F shape m0 m1 m2).elim ef et
  · exact ite_eq_right shape

end Bounded
#print axioms MiddleFork.marker
end
end DeckFork
