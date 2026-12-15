import DDF.UnifiedReality.QuantumAndRelativity.PanelReconstruction

/-!
# Sharpness at every panel size and every hidden rank

Use the same physical effects for both candidates. Above the subspace B,
choose a uniform word on I. An extra reader reports its parity in one
measurement and the opposite parity in the other. The complementary
subspace receives one fixed word. No proper marginal can tell them apart.
-/

set_option autoImplicit false

namespace DDF.UnifiedReality.QuantumAndRelativity.PanelReconstruction.Sharp

open Finset Matrix DDF.Physics.QuantumCore
open scoped Classical ComplexOrder
noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] [DecidableEq S]

/-- The raw outputs are a background outcome and one per subset of I. -/
def block (I : Type) [Fintype I] (B : Finset S) : Operator S :=
  Matrix.diagonal fun x => if x ∈ B then ((2:ℂ)^Fintype.card I)⁻¹ else 0

def background (B : Finset S) : Operator S :=
  Matrix.diagonal fun x => if x ∈ B then 0 else 1

def sensor (I : Type) [Fintype I] (B : Finset S) :
    DDF.Physics.QuantumCore.POVM S (Option (Finset I)) where
  effect
    | none => background B
    | some _ => block I B
  positive := by
    rintro (_|U)
    · apply PosSemidef.diagonal
      intro i
      simp only [Pi.zero_apply]
      split <;> simp
    · apply PosSemidef.diagonal
      intro i
      simp only [Pi.zero_apply]
      split
      · exact inv_nonneg.mpr (pow_nonneg (by norm_num) _)
      · exact le_rfl
  complete := by
    rw [Fintype.sum_option]
    ext i j
    rw [Matrix.add_apply, Matrix.sum_apply]
    by_cases ij : i = j
    · subst j
      by_cases hi : i ∈ B <;>
        simp [block, background, hi, nsmul_eq_mul]
    · simp [block, background, Matrix.diagonal_apply_ne _ ij,
        Matrix.one_apply_ne ij]

theorem block_rank (I : Type) [Fintype I] (B : Finset S) :
    (block I B).rank = B.card := by
  rw [block, Matrix.rank_diagonal, Fintype.card_subtype]
  apply congrArg Finset.card
  ext i
  by_cases hi : i ∈ B <;> simp [hi]

theorem cost (I : Type) [Fintype I] (B : Finset S) :
    ∑ v, ((sensor I B).effect v).rank =
      (Fintype.card S - B.card) + 2^Fintype.card I * B.card := by
  have bg : (background B).rank = Fintype.card S - B.card := by
    rw [background, Matrix.rank_diagonal, Fintype.card_subtype]
    rw [← card_compl B]
    apply congrArg Finset.card
    ext i
    by_cases hi : i ∈ B <;> simp [hi]
  simp [Fintype.sum_option, sensor, bg, block_rank]

/-- Ordinary readers ask for membership. The last reader asks for parity. -/
def report (b : Prop) : Option (Finset I) → Option I → Prop
  | none, _ => False
  | some U, some i => i ∈ U
  | some U, none => (U.card % 2 = 0 ↔ b)

private def flip (i : I) (U : Finset I) :=
  if i ∈ U then U.erase i else insert i U

omit [Fintype I] in
private theorem flip_twice (i : I) : Function.Involutive (flip i) := by
  intro U
  by_cases h : i ∈ U <;> simp [flip,h]

omit [Fintype I] in
private theorem changes (i : I) (U : Finset I) :
    ((flip i U).card % 2 = 0) ↔ ¬ U.card % 2 = 0 := by
  unfold flip
  split
  next h =>
    have := card_pos.mpr ⟨i,h⟩
    rw [card_erase_of_mem h]
    omega
  next h => rw [card_insert_of_notMem h]; omega

omit [Fintype I] in
private theorem flip_yes (i j : I) (h : j ≠ i) (U : Finset I) :
    j ∈ flip i U ↔ j ∈ U := by
  unfold flip
  split <;> simp [h]

omit [Fintype S] in
/-- Toggling one untested coordinate gives a bijection of raw outcomes
with the same effect and exactly the same answers on T. -/
theorem invisible (B : Finset S) (b : Prop) (T : Finset (Option I))
    (ht : T.card ≤ Fintype.card I) :
    joint (sensor I B).effect (report b) univ T =
      joint (sensor I B).effect (report (¬b)) univ T := by
  obtain ⟨e,he⟩ : ∃ e, e ∉ T := by
    by_contra! h
    have eq : T = univ := by ext i; simp [h]
    simp [eq] at ht
  cases e with
  | none =>
    unfold joint
    apply sum_congr _ (fun _ _ => rfl)
    ext w
    simp only [mem_filter, mem_univ, true_and]
    apply forall_congr'
    intro j
    cases j with
    | none => simp [he]
    | some i => cases w <;> rfl
  | some i =>
    let f := Option.map (flip i)
    have inv : Function.Involutive f := by
      rintro (_|U)
      · rfl
      · exact congrArg some (flip_twice i U)
    have same (w : Option (Finset I)) : (∀ e ∈ T, report b w e) ↔
        ∀ e ∈ T, report (¬b) (f w) e := by
      apply forall_congr'
      intro j
      apply forall_congr'
      intro hj
      cases w with
      | none => rfl
      | some U =>
        cases j with
        | none =>
          change (_ ↔ b) ↔ ((flip i U).card % 2 = 0 ↔ ¬b)
          rw [changes, not_iff_not]
        | some j =>
          exact (flip_yes i j (fun hx => he (hx ▸ hj)) U).symm
    unfold joint
    rw [sum_filter, sum_filter]
    refine Fintype.sum_bijective f inv.bijective _ _ ?_
    intro w
    have fx : (sensor I B).effect (f w) = (sensor I B).effect w := by cases w <;> rfl
    simp only [same,fx]

omit [Fintype S] [DecidableEq S] in
private theorem all_iff (b : Prop) (U : Finset I) :
    (∀ i ∈ (univ : Finset (Option I)), report b (some U) i) ↔
      U = univ ∧ (Fintype.card I % 2 = 0 ↔ b) := by
  constructor
  · intro h
    have hu : U = univ := eq_univ_of_forall (fun i => h (some i) (mem_univ _))
    subst U
    exact ⟨rfl, by simpa [report] using h none (mem_univ _)⟩
  · rintro ⟨rfl,h⟩ (_|i) _
    · simpa [report] using h
    · exact mem_univ _

/-- The all-positive observation alone exhibits the entire hidden rank. -/
theorem gap (I : Type) [Fintype I] (B : Finset S) :
    let b := Fintype.card I % 2 = 0
    (joint (sensor I B).effect (report b) univ univ -
      joint (sensor I B).effect (report (¬b)) univ univ).rank = B.card := by
  let b := Fintype.card I % 2 = 0
  have l : joint (sensor I B).effect (report b) univ univ = block I B := by
    unfold joint
    refine (sum_congr ?_ (fun _ _ => rfl)).trans
      (sum_singleton (sensor I B).effect (some univ))
    ext w
    cases w with
    | none => simp [report]
    | some U =>
      simp only [mem_filter]
      rw [all_iff]
      simp [b]
  have r : joint (sensor I B).effect (report (¬b)) univ univ = 0 := by
    unfold joint
    refine (sum_congr ?_ (fun _ _ => rfl)).trans sum_empty
    ext w
    cases w with
    | none => simp [report]
    | some U =>
      simp only [mem_filter]
      rw [all_iff]
      simp only [mem_univ, true_and,notMem_empty]
      unfold b
      tauto
  change (joint (sensor I B).effect (report b) univ univ -
    joint (sensor I B).effect (report (¬b)) univ univ).rank = B.card
  rw [l,r,sub_zero,block_rank]

end
end DDF.UnifiedReality.QuantumAndRelativity.PanelReconstruction.Sharp
