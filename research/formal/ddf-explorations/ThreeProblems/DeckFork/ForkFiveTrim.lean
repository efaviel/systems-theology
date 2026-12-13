import DeckFork.ForkTrim
import DeckFork.ForkCommon

/-! Deleting the least point and using a common future witness gives a five-slot
marker for the entire ordered three-point fork, with no degree separation. -/

namespace DeckFork
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open Finset
open scoped Classical
noncomputable section

variable {m : ℕ} {P : BoundedCausalSet (Fin (m+1))} [DecidableRel P.before]

abbrev FiveWitness := Unit ⊕ Unit

def sharedTrimMarker : Probe (ForkRoot ⊕ FiveWitness) :=
  gate (fun E A => if A 0 1 && A 0 2 && !E 1 2 && !A 1 2 && !A 2 1 then 1 else 0)
    (glue (lowerDegree 0 0) (upperBoth 1 2))

private theorem future_drop (x y : Fin m) :
    commonFuture (trimRel P) x y = commonFuture P.before (skip P x) (skip P y) := by
  have h := congrArg Finset.card (trim_filter P (fun u => P.before (skip P x) u ∧ P.before (skip P y) u))
  rw [card_map,erase_eq_of_notMem (by
    intro hm
    exact P.asymm (P.bot_before _ (skip_ne P x)) (mem_filter.mp hm).2.1)] at h
  exact h

private theorem factor_shared (z : ForkRoot → Fin m) :
    (inDeg P.before (skip P (z 0)) : ℤ) * rooted (trimRel P) sharedTrimMarker z =
      rooted P.before commonMarker (skip P ∘ z) := by
  let shape : Probe ForkRoot := fun E A => if A 0 1 && A 0 2 && !E 1 2 && !A 1 2 && !A 2 1 then 1 else 0
  have gateValue : evalProbe (trimRel P) shape z = if ForkShapeAt P.before (skip P ∘ z) then 1 else 0 := by
    have same : ForkShapeAt (trimRel P) z ↔ ForkShapeAt P.before (skip P ∘ z) := by
      simp [ForkShapeAt,trimRel]
    by_cases h : ForkShapeAt (trimRel P) z
    · rw [ite_eq_left (same.mp h)]
      simpa [evalProbe,shape,ForkShapeAt,and_assoc] using h
    · rw [ite_eq_right (same.not.mp h)]
      simpa [evalProbe,shape,ForkShapeAt,and_assoc] using h
  change _ * rooted (trimRel P) (gate shape (glue (lowerDegree 0 0) (upperBoth 1 2))) z = _
  rw [rooted_gate,rooted_glue,gateValue,rooted_lowerDegree,rooted_upperBoth,commonMarker_value,future_drop]
  by_cases h : ForkShapeAt P.before (skip P ∘ z)
  · have deg := trim_in (P := P) (z 0)
    simp only [ite_eq_left h,one_mul,sub_zero,commonWeight,Function.comp_apply,← deg,
      Nat.cast_add,Nat.cast_one,add_sub_cancel_right,mul_assoc]
  · simp [h]

theorem MiddleFork.trim_shared_marker (F : MiddleFork P) : TwoMarks (rooted (trimRel P) sharedTrimMarker)
    (F.trimOrder false) (F.trimOrder true) (rooted (trimRel P) sharedTrimMarker (F.trimOrder false)) := by
  have lift (b : Bool) : skip P ∘ F.trimOrder b = F.order b := funext (F.skip_trimOrder b)
  have nf : F.order false ≠ F.order true := fun e => F.apart (congrFun e 1)
  have nr : F.trimOrder false ≠ F.trimOrder true := fun eq =>
    nf ((lift false).symm.trans ((congrArg (fun u => skip P ∘ u) eq).trans (lift true)))
  have mass (b : Bool) : (inDeg P.before F.stem : ℤ) * rooted (trimRel P) sharedTrimMarker (F.trimOrder b) =
      commonWeight P.before (F.order false) := by
    have f := factor_shared (P := P) (F.trimOrder b)
    have center : F.order b 0 = F.stem := by cases b <;> rfl
    rw [lift,F.skip_trimOrder,center,F.common_marker] at f
    cases b
    · simpa only [ite_eq_right nf,add_zero,ite_true] using f
    · simpa only [ite_eq_right nf.symm,zero_add,ite_true] using f
  have pos : (inDeg P.before F.stem : ℤ) ≠ 0 := by
    have s := ((F.exhaustive F.stem).2 (Or.inl rfl)).2
    omega
  intro z
  by_cases f : z = F.trimOrder false
  · subst z
    simp only [ite_eq_right nr,add_zero,ite_true]
  by_cases t : z = F.trimOrder true
  · subst z
    simp only [ite_eq_right nr.symm,zero_add,ite_true]
    exact mul_left_cancel₀ pos ((mass true).trans (mass false).symm)
  simp only [ite_eq_right f,ite_eq_right t,add_zero]
  have out (b : Bool) (ne : z ≠ F.trimOrder b) : skip P ∘ z ≠ F.order b := by
    intro eq
    apply ne
    funext i
    exact (skip P).injective ((congrFun eq i).trans (F.skip_trimOrder _ _).symm)
  have ff := factor_shared (P := P) z
  rw [F.common_marker,ite_eq_right (out false f),ite_eq_right (out true t),add_zero] at ff
  have high : (inDeg P.before (skip P (z 0)) : ℤ) ≠ 0 := by
    have v := trim_in (P := P) (z 0)
    omega
  exact (mul_eq_zero.mp ff).resolve_left high

theorem MiddleFork.trim_shared_pos (F : MiddleFork P) (upper : CommonUpper F) :
    0 < rooted (trimRel P) sharedTrimMarker (F.trimOrder false) := by
  have f := factor_shared (P := P) (F.trimOrder false)
  have lift : skip P ∘ F.trimOrder false = F.order false := funext (F.skip_trimOrder false)
  rw [lift,commonMarker_value,ite_eq_left (F.shape false)] at f
  exact pos_of_mul_pos_right (f ▸ F.commonWeight_pos upper) (by positivity)

#print axioms MiddleFork.trim_shared_marker
end
end DeckFork
