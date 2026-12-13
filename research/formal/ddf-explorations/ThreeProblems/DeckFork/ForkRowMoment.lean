import DeckFork.ForkRowAnchor

/-! Rooted first and second moments with a shared exclusive predecessor.
When each conditional profile is constant on its class, arbitrarily many
exclusive predecessors have the same identifying power as a singleton. -/

namespace DeckFork
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset
open scoped BigOperators Classical
noncomputable section

variable {m n k : ℕ} {P Q : BoundedCausalSet (Fin (m+1))} [DecidableRel P.before] [DecidableRel Q.before]

def extraRow (z : ForkRoot → Fin n) (x : Fin n) : RowRoot → Fin n := Sum.elim z (fun _ => x)

def gatherRows {I : Type} (W : Probe (RowRoot ⊕ I)) : Probe (ForkRoot ⊕ (Unit ⊕ I)) := fun E A =>
  if A (Sum.inr (Sum.inl ())) (Sum.inl 1) && !A (Sum.inr (Sum.inl ())) (Sum.inl 2) then
    restrictProbe (Equiv.sumAssoc ForkRoot Unit I) W E A else 0

private theorem gather_value {I : Type} [Fintype I] (W : Probe (RowRoot ⊕ I))
    (r : Fin n → Fin n → Prop) [DecidableRel r] (z : ForkRoot → Fin n) :
    rooted r (gatherRows W) z =
      ∑ x ∈ univ.filter (BelowFirst r z), rooted r W (extraRow z x) := by
  let _ : DecidableEq (Unit ⊕ I) := fun a c => Classical.propDecidable (a=c)
  let B (f : Unit ⊕ I → Fin n) := evalProbe r (gatherRows W) (Sum.elim z f)
  have decomp : (∑ f,B f) = ∑ x : Unit → Fin n, ∑ f : I → Fin n, B (Sum.elim x f) := by
    calc
      _ = ∑ p : (Unit → Fin n) × (I → Fin n), B (Sum.elim p.1 p.2) :=
        ((Equiv.sumArrowEquivProdArrow Unit I (Fin n)).symm.sum_comp B).symm
      _ = _ := Fintype.sum_prod_type _
  have ev (x : Fin n) (f : I → Fin n) : B (Sum.elim (fun _ => x) f) =
      if BelowFirst r z x then evalProbe r W (Sum.elim (extraRow z x) f) else 0 := by
    have shaped : (Sum.elim z (Sum.elim (fun _ => x) f)) ∘ (Equiv.sumAssoc ForkRoot Unit I) =
        Sum.elim (extraRow z x) f := by
      funext i
      cases i with
      | inl j => cases j <;> rfl
      | inr j => rfl
    change (if decide (r x (z 1)) && !decide (r x (z 2)) then
      evalProbe r (restrictProbe (Equiv.sumAssoc ForkRoot Unit I) W) (Sum.elim z (Sum.elim (fun _ => x) f))
      else 0) = _
    rw [eval_restrict,shaped]
    by_cases a : r x (z 1) <;> by_cases c : r x (z 2) <;> simp [BelowFirst,a,c]
  change (∑ f,B f) = _
  rw [decomp,Finset.sum_filter]
  trans ∑ x : Fin n, ∑ f : I → Fin n, B (Sum.elim (fun _ => x) f)
  · apply Fintype.sum_equiv (Equiv.funUnique Unit (Fin n)) _ _
    intro f
    rfl
  · apply sum_congr rfl
    intro x _
    simp only [ev,Finset.sum_ite_irrel,Finset.sum_const_zero,rooted]

def privateCount (F : MiddleFork P) (b : Bool) : ℕ :=
  (univ.filter (BelowFirst (trimRel P) (F.trimOrder b))).card

theorem gather_constant {I : Type} [Fintype I] (F : MiddleFork P) (b : Bool) (W : Probe (RowRoot ⊕ I))
    (v : ℤ) (constant : ∀ x, BelowFirst (trimRel P) (F.trimOrder b) x →
      rooted (trimRel P) W (extraRow (F.trimOrder b) x) = v) :
    rooted (trimRel P) (gatherRows W) (F.trimOrder b) = (privateCount F b : ℤ) * v := by
  rw [gather_value]
  calc
    _ = ∑ _x ∈ univ.filter (BelowFirst (trimRel P) (F.trimOrder b)), v :=
      sum_congr rfl fun x h => constant x (mem_filter.mp h).2
    _ = _ := by simp [privateCount]

theorem privateCount_matching (F : MiddleFork P) (G : MiddleFork Q)
    (source : privateCount F false = privateCount F true)
    (deck : SameDeck P.before Q.before k) (hkm : k ≤ m) (hk : 9 ≤ k) :
    ∀ b, privateCount G b = privateCount F false := by
  let A := fun _ : Unit => lowerTest
  have trimmed := trim_deck P Q deck (by omega)
  have eq := align_marked_profiles (arity:=fun _ : Unit => 1) trimmed hkm trimMarker F.trim_marker G.trim_marker
    F.trim_weight_pos.ne' A (fun _ _ => by simp [ForkRoot,TrimWitness]; omega)
  have one (b d : Bool) (h : profile (trimRel P) A (F.trimOrder d) = profile (trimRel Q) A (G.trimOrder b)) :
      privateCount G b = privateCount F false := by
    have atCount := congrFun h ()
    change rooted (trimRel P) lowerTest _ = rooted (trimRel Q) lowerTest _ at atCount
    rw [lowerTest_value,lowerTest_value] at atCount
    have size : privateCount F d = privateCount G b := by exact_mod_cast atCount
    cases d
    · exact size.symm
    · exact size.symm.trans source.symm
  intro b
  rcases eq with ⟨a,c⟩ | ⟨a,c⟩ <;> cases b <;> first | exact one _ _ a | exact one _ _ c

/-- A positive common multiplicity cancels from all of these shared-row
moments. The orientation simultaneously matches every test in the family. -/
theorem align_twin_row_values {ι : Type} (F : MiddleFork P) (G : MiddleFork Q) (W : ι → Probe (RowRoot ⊕ Fin 1))
    (p q : Bool → ι → ℤ)
    (cp : ∀ b i x, BelowFirst (trimRel P) (F.trimOrder b) x →
      rooted (trimRel P) (W i) (extraRow (F.trimOrder b) x) = p b i)
    (cq : ∀ b i x, BelowFirst (trimRel Q) (G.trimOrder b) x →
      rooted (trimRel Q) (W i) (extraRow (G.trimOrder b) x) = q b i)
    (size : privateCount F false = privateCount F true) (pos : 0 < privateCount F false)
    (deck : SameDeck P.before Q.before k) (hkm : k ≤ m) (hk : 9 ≤ k) :
    ∃ b : Bool, ∀ d i, p d i = q (if d then !b else b) i := by
  have trimmed := trim_deck P Q deck (by omega)
  have other := privateCount_matching F G size deck hkm hk
  have cn : (privateCount F false : ℤ) ≠ 0 := by omega
  have pair : (p false=q false ∧ p true=q true) ∨ (p false=q true ∧ p true=q false) := by
    apply align_of_moments
    · intro i
      have eq := marked_sum_eq trimmed hkm trimMarker F.trim_marker G.trim_marker F.trim_weight_pos.ne'
        (gatherRows (W i)) (by simp [ForkRoot,TrimWitness]; omega)
      rw [gather_constant F false _ _ (cp false i),gather_constant F true _ _ (cp true i),
        gather_constant G false _ _ (cq false i),gather_constant G true _ _ (cq true i),
        ← size,other,other,← mul_add,← mul_add] at eq
      exact mul_left_cancel₀ cn eq
    · intro i j
      have combine {B : BoundedCausalSet (Fin (m+1))} [DecidableRel B.before] (H : MiddleFork B) (b : Bool)
          (v : ι → ℤ) (cv : ∀ l x,BelowFirst (trimRel B) (H.trimOrder b) x →
            rooted (trimRel B) (W l) (extraRow (H.trimOrder b) x) = v l) :
          rooted (trimRel B) (gatherRows (glue (W i) (W j))) (H.trimOrder b) =
          (privateCount H b : ℤ) * (v i * v j) := by
        apply gather_constant
        intro x hx
        rw [rooted_glue,cv i x hx,cv j x hx]
      have eq := marked_sum_eq trimmed hkm trimMarker F.trim_marker G.trim_marker F.trim_weight_pos.ne'
        (gatherRows (glue (W i) (W j))) (by simpa [ForkRoot,TrimWitness] using hk)
      rw [combine F false _ (cp false),combine F true _ (cp true),combine G false _ (cq false),combine G true _ (cq true),
        ← size,other,other,← mul_add,← mul_add] at eq
      exact mul_left_cancel₀ cn eq
  rcases pair with ⟨a,c⟩ | ⟨a,c⟩
  · exact ⟨false,fun d i => by cases d <;> first | exact congrFun a i | exact congrFun c i⟩
  · exact ⟨true,fun d i => by cases d <;> first | exact congrFun a i | exact congrFun c i⟩

#print axioms align_twin_row_values
end
end DeckFork
