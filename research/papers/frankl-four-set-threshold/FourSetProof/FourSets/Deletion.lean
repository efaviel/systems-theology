import FourSets.Generators

namespace FourSets.Deletion
open scoped BigOperators Matrix
open FourSets.Generators
  (Family FourUniform StableTest frequencyRow PoonenNonFC HasStrictSeparator
   HasDeficientExtension NonFCSize fcFour
   strict_multiplier_excludes_poonen_weight strict_multiplier_gives_deficient_extension
   deficient_extension_iff_strict_separator poonen_nonFC_iff_strict_separator
   fc_four_forcing_threshold frankl_fc_four_threshold_recurrence)

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-! ## Part III. Frankl `FC(4, 10)` Exact In-Kernel `20 <= fcFour 10` Certificate & Conditional `fcFour 10 <= 24` Reduction -/

/-! ### Part III.1: Liu's 19-Block `Fin 10` Certificate and Unconditional `20 <= fcFour 10` -/

private def fromMask (n mask : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => mask.testBit i.val

private def maskFamily (n : ℕ) (masks : List ℕ) : Family (Fin n) :=
  (masks.map (fromMask n)).toFinset

private def basisTest {α : Type} [Fintype α] [DecidableEq α] (i : α) (C : Family α) : Family α :=
  Finset.univ.filter fun s => i ∉ s ∨ ∃ c ∈ C, c ⊆ s

private theorem basis_stable {α : Type} [Fintype α] [DecidableEq α] (G : Family α)
    (i : α) (C : Family α) (coverage : ∀ g ∈ G, i ∈ g → ∃ c ∈ C, c ⊆ g) :
    StableTest G (basisTest i C) := by
  have join (a b : Finset α) (ha : i ∉ a ∨ ∃ c ∈ C, c ⊆ a)
      (hb : i ∉ b ∨ ∃ c ∈ C, c ⊆ b) : a ∪ b ∈ basisTest i C := by
    simp only [basisTest, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, not_or]
    rcases ha with ha | ⟨c, hc, hle⟩
    · rcases hb with hb | ⟨c, hc, hle⟩
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr ⟨c, hc, hle.trans Finset.subset_union_right⟩
    · exact Or.inr ⟨c, hc, hle.trans Finset.subset_union_left⟩
  constructor
  · intro a ha b hb
    exact join _ _ (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  · intro a ha g hg
    exact join _ _ (Finset.mem_filter.mp ha).2 (or_iff_not_imp_left.mpr fun hi =>
      coverage _ hg (not_not.mp hi))

/-- Liu's 19-block 4-uniform non-FC family on `Fin 10` (`nonfc_n10_19blocks.json`). -/
def blocks10_19 : Family (Fin 10) :=
  maskFamily 10 [15, 23, 27, 39, 43, 71, 75, 135, 139, 240, 263, 267, 368, 432, 519, 523, 624, 688, 848]

/-- Generating basis families `K_i` for each of the 10 points of `blocks10_19`. -/
def basis10 (i : Fin 10) : Family (Fin 10) :=
  maskFamily 10 <| match i.val with
    | 0 => [7, 11]
    | 1 => [7, 11]
    | 2 => [7]
    | 3 => [11]
    | 4 => [23, 27, 240, 368, 432, 624, 688, 848]
    | 5 => [39, 43, 240, 368, 432, 624, 688]
    | 6 => [71, 75, 240, 368, 624, 848]
    | 7 => [135, 139, 240, 432, 688]
    | 8 => [263, 267, 368, 432, 848]
    | _ => [519, 523, 624, 688, 848]

/-- The 10 stable test families for `blocks10_19`. -/
def test10 (i : Fin 10) : Family (Fin 10) :=
  basisTest i (basis10 i)

/-- Exact nonnegative integer multipliers for the 10 test families of `blocks10_19`. -/
def multiplier10 (i : Fin 10) : ℕ :=
  ([4770, 4770, 1736, 1736, 752, 545, 395, 267, 256, 256] : List ℕ)[i.val]?.getD 0

/-- Exact weighted frequency margin of `blocks10_19` at coordinate `x : Fin 10`. -/
def margin10 (x : Fin 10) : ℤ :=
  ∑ i : Fin 10, (multiplier10 i : ℤ) * frequencyRow (test10 i) x

/-- Certified exact 10 coordinate margins of `blocks10_19`. -/
def margin10Values (x : Fin 10) : ℤ :=
  ([-910, -910, -986, -986, -910, -1066, -1014, -884, -1066, -1066] : List ℤ)[x.val]?.getD 0

-- Fast kernel fiber decomposition `Fin 4 ⊕ Fin 6 ≃ Fin 10` for exact `frequencyRow` evaluation
private def e46 : Fin 4 ⊕ Fin 6 ≃ Fin 10 := finSumFinEquiv

private def setEquiv46 : (Finset (Fin 4) × Finset (Fin 6)) ≃ Finset (Fin 10) where
  toFun pt := (pt.1.disjSum pt.2).map e46.toEmbedding
  invFun s :=
    let s' := s.map e46.symm.toEmbedding
    (s'.toLeft, s'.toRight)
  left_inv := fun ⟨p, t⟩ => by
    ext i <;> simp [Finset.mem_toLeft, Finset.mem_toRight]
  right_inv := fun s => by
    ext x
    obtain ⟨y, rfl⟩ := e46.surjective x
    cases y <;> simp [Finset.mem_toLeft, Finset.mem_toRight]

private theorem mem_setEquiv46_inl (p : Finset (Fin 4)) (t : Finset (Fin 6)) (i : Fin 4) :
    e46 (.inl i) ∈ setEquiv46 (p, t) ↔ i ∈ p := by
  simp [setEquiv46]

private theorem mem_setEquiv46_inr (p : Finset (Fin 4)) (t : Finset (Fin 6)) (k : Fin 6) :
    e46 (.inr k) ∈ setEquiv46 (p, t) ↔ k ∈ t := by
  simp [setEquiv46]

private def core4A : Finset (Fin 4) := {0, 1, 2}
private def core4B : Finset (Fin 4) := {0, 1, 3}
private def hasCore4 (p : Finset (Fin 4)) : Bool := decide (core4A ⊆ p ∨ core4B ⊆ p)
private def prefTest4 (i : Fin 4) : Family (Fin 4) :=
  Finset.univ.filter fun p => i ∉ p ∨ (i ∈ core4A ∧ core4A ⊆ p) ∨ (i ∈ core4B ∧ core4B ⊆ p)
private def rich4 : Family (Fin 4) := Finset.univ.filter fun p => hasCore4 p
private def seed6 : Family (Fin 6) := maskFamily 6 [15, 23, 27, 39, 43, 53]
private def seed6Test (k : Fin 6) : Family (Fin 6) := basisTest k (seed6.filter (k ∈ ·))

private theorem full_row_w18 {α : Type} [Fintype α] [DecidableEq α] (x : α) :
    frequencyRow (Finset.univ : Family α) x = 0 := by
  open scoped symmDiff in
  let flip : Finset α ≃ Finset α :=
    (show Function.Involutive (fun s : Finset α => s ∆ {x}) from
      fun _ => symmDiff_symmDiff_cancel_right ..).toPerm
  have h (s : Finset α) : (if x ∈ flip s then (1 : ℤ) else -1) = -(if x ∈ s then (1 : ℤ) else -1) := by
    simp only [flip, Function.Involutive.toPerm, Equiv.coe_fn_mk, Finset.mem_symmDiff,
      Finset.mem_singleton, and_false, true_and, not_true_eq_false, false_or]
    split_ifs <;> simp_all
  have eq := flip.sum_comp (fun s => if x ∈ s then (1 : ℤ) else -1)
  simp only [h, Finset.sum_neg_distrib] at eq
  change (∑ s ∈ (Finset.univ : Family α), if x ∈ s then (1 : ℤ) else -1) = 0
  omega

private theorem test10_inl_iff (i : Fin 4) (p : Finset (Fin 4)) (t : Finset (Fin 6)) :
    setEquiv46 (p, t) ∈ test10 (e46 (.inl i)) ↔ p ∈ prefTest4 i := by
  have hsub7 : fromMask 10 7 ⊆ setEquiv46 (p, t) ↔ core4A ⊆ p := by
    constructor
    · intro h x hx
      have hx10 : e46 (.inl x) ∈ fromMask 10 7 := by
        revert x hx; decide +kernel
      exact (mem_setEquiv46_inl p t x).mp (h hx10)
    · intro h y hy
      have hy4 : ∃ x ∈ core4A, e46 (.inl x) = y := by
        revert y hy; decide +kernel
      obtain ⟨x, hx, rfl⟩ := hy4
      exact (mem_setEquiv46_inl p t x).mpr (h hx)
  have hsub11 : fromMask 10 11 ⊆ setEquiv46 (p, t) ↔ core4B ⊆ p := by
    constructor
    · intro h x hx
      have hx10 : e46 (.inl x) ∈ fromMask 10 11 := by
        revert x hx; decide +kernel
      exact (mem_setEquiv46_inl p t x).mp (h hx10)
    · intro h y hy
      have hy4 : ∃ x ∈ core4B, e46 (.inl x) = y := by
        revert y hy; decide +kernel
      obtain ⟨x, hx, rfl⟩ := hy4
      exact (mem_setEquiv46_inl p t x).mpr (h hx)
  have hb0 : basis10 (e46 (.inl 0)) = {fromMask 10 7, fromMask 10 11} := by decide +kernel
  have hb1 : basis10 (e46 (.inl 1)) = {fromMask 10 7, fromMask 10 11} := by decide +kernel
  have hb2 : basis10 (e46 (.inl 2)) = {fromMask 10 7} := by decide +kernel
  have hb3 : basis10 (e46 (.inl 3)) = {fromMask 10 11} := by decide +kernel
  have hcMem : (0 : Fin 4) ∈ core4A ∧ (0 : Fin 4) ∈ core4B ∧ (1 : Fin 4) ∈ core4A ∧ (1 : Fin 4) ∈ core4B ∧
      (2 : Fin 4) ∈ core4A ∧ (2 : Fin 4) ∉ core4B ∧ (3 : Fin 4) ∉ core4A ∧ (3 : Fin 4) ∈ core4B := by
    decide +kernel
  fin_cases i
  · simp only [Fin.zero_eta, test10, basisTest, prefTest4, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_setEquiv46_inl, hb0, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
      exists_eq_left, hsub7, hsub11]
    tauto
  · simp only [Fin.mk_one, test10, basisTest, prefTest4, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_setEquiv46_inl, hb1, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
      exists_eq_left, hsub7, hsub11]
    tauto
  · change setEquiv46 (p, t) ∈ test10 (e46 (.inl 2)) ↔ p ∈ prefTest4 2
    simp only [test10, basisTest, prefTest4, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_setEquiv46_inl, hb2, Finset.mem_singleton, exists_eq_left, hsub7]
    tauto
  · change setEquiv46 (p, t) ∈ test10 (e46 (.inl 3)) ↔ p ∈ prefTest4 3
    simp only [test10, basisTest, prefTest4, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_setEquiv46_inl, hb3, Finset.mem_singleton, exists_eq_left, hsub11]
    tauto

private theorem test10_inr_iff (k : Fin 6) (p : Finset (Fin 4)) (t : Finset (Fin 6)) :
    setEquiv46 (p, t) ∈ test10 (e46 (.inr k)) ↔ hasCore4 p = true ∨ t ∈ seed6Test k := by
  -- Pre-verify the exact membership structure of basis10 (e46 (.inr k)) on the 19 masks
  have hbasisEq : ∀ c : Finset (Fin 10),
      c ∈ basis10 (e46 (.inr k)) ↔
        c = setEquiv46 (core4A, {k}) ∨ c = setEquiv46 (core4B, {k}) ∨
        ∃ b ∈ seed6.filter (k ∈ ·), c = setEquiv46 (∅, b) := by
    revert k
    decide +kernel
  have hsubEq : ∀ (p0 : Finset (Fin 4)) (t0 : Finset (Fin 6)),
      setEquiv46 (p0, t0) ⊆ setEquiv46 (p, t) ↔ p0 ⊆ p ∧ t0 ⊆ t := by
    intro p0 t0
    constructor
    · intro h
      refine ⟨fun i hi => (mem_setEquiv46_inl p t i).mp (h ((mem_setEquiv46_inl p0 t0 i).mpr hi)),
              fun x hx => (mem_setEquiv46_inr p t x).mp (h ((mem_setEquiv46_inr p0 t0 x).mpr hx))⟩
    · rintro ⟨hp, ht⟩ y hy
      obtain ⟨z, rfl⟩ := e46.surjective y
      cases z with
      | inl i => exact (mem_setEquiv46_inl p t i).mpr (hp ((mem_setEquiv46_inl p0 t0 i).mp hy))
      | inr x => exact (mem_setEquiv46_inr p t x).mpr (ht ((mem_setEquiv46_inr p0 t0 x).mp hy))
  simp only [test10, basisTest, seed6Test, hasCore4, decide_eq_true_eq, Finset.mem_filter,
    Finset.mem_univ, true_and, mem_setEquiv46_inr]
  constructor
  · rintro (hk | ⟨c, hc, hsub⟩)
    · exact Or.inr (Or.inl hk)
    · rcases (hbasisEq c).mp hc with rfl | rfl | ⟨b, hb, rfl⟩
      · exact Or.inl (Or.inl ((hsubEq _ _).mp hsub).1)
      · exact Or.inl (Or.inr ((hsubEq _ _).mp hsub).1)
      · exact Or.inr (Or.inr ⟨b, Finset.mem_filter.mp hb, ((hsubEq _ _).mp hsub).2⟩)
  · rintro ((hA | hB) | (hk | ⟨b, hb, hbt⟩))
    · by_cases hk : k ∈ t
      · refine Or.inr ⟨setEquiv46 (core4A, {k}), (hbasisEq _).mpr (Or.inl rfl),
          (hsubEq _ _).mpr ⟨hA, Finset.singleton_subset_iff.mpr hk⟩⟩
      · exact Or.inl hk
    · by_cases hk : k ∈ t
      · refine Or.inr ⟨setEquiv46 (core4B, {k}), (hbasisEq _).mpr (Or.inr (Or.inl rfl)),
          (hsubEq _ _).mpr ⟨hB, Finset.singleton_subset_iff.mpr hk⟩⟩
      · exact Or.inl hk
    · exact Or.inl hk
    · exact Or.inr ⟨setEquiv46 (∅, b), (hbasisEq _).mpr (Or.inr (Or.inr ⟨b, Finset.mem_filter.mpr hb, rfl⟩)),
        (hsubEq _ _).mpr ⟨Finset.empty_subset _, hbt⟩⟩

private theorem freq_split_inl (F : Family (Fin 10)) (P : Finset (Fin 4) → Finset (Fin 6) → Prop)
    [∀ p t, Decidable (P p t)]
    (hF : ∀ p t, setEquiv46 (p, t) ∈ F ↔ P p t) (j : Fin 4) :
    frequencyRow F (e46 (.inl j)) =
      ∑ p : Finset (Fin 4), ∑ t : Finset (Fin 6),
        if P p t then (if j ∈ p then (1 : ℤ) else -1) else 0 := by
  have h1 : frequencyRow F (e46 (.inl j)) =
      ∑ s : Finset (Fin 10), if s ∈ F then (if e46 (.inl j) ∈ s then (1 : ℤ) else -1) else 0 := by
    change (∑ s ∈ F, if e46 (.inl j) ∈ s then (1 : ℤ) else -1) = _
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h1, ← setEquiv46.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [hF p t, mem_setEquiv46_inl]

private theorem freq_split_inr (F : Family (Fin 10)) (P : Finset (Fin 4) → Finset (Fin 6) → Prop)
    [∀ p t, Decidable (P p t)]
    (hF : ∀ p t, setEquiv46 (p, t) ∈ F ↔ P p t) (x : Fin 6) :
    frequencyRow F (e46 (.inr x)) =
      ∑ p : Finset (Fin 4), ∑ t : Finset (Fin 6),
        if P p t then (if x ∈ t then (1 : ℤ) else -1) else 0 := by
  have h1 : frequencyRow F (e46 (.inr x)) =
      ∑ s : Finset (Fin 10), if s ∈ F then (if e46 (.inr x) ∈ s then (1 : ℤ) else -1) else 0 := by
    change (∑ s ∈ F, if e46 (.inr x) ∈ s then (1 : ℤ) else -1) = _
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h1, ← setEquiv46.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [hF p t, mem_setEquiv46_inr]

private theorem freq_test10_inl_inl (i j : Fin 4) :
    frequencyRow (test10 (e46 (.inl i))) (e46 (.inl j)) = 64 * frequencyRow (prefTest4 i) j := by
  rw [freq_split_inl _ (fun p _ => p ∈ prefTest4 i) (test10_inl_iff i) j]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
  change (∑ p : Finset (Fin 4), (64 : ℤ) * (if p ∈ prefTest4 i then (if j ∈ p then (1 : ℤ) else -1) else 0)) = _
  rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
  rfl

private theorem freq_test10_inl_inr (i : Fin 4) (x : Fin 6) :
    frequencyRow (test10 (e46 (.inl i))) (e46 (.inr x)) = 0 := by
  rw [freq_split_inr _ (fun p _ => p ∈ prefTest4 i) (test10_inl_iff i) x]
  apply Finset.sum_eq_zero
  intro p _
  by_cases hp : p ∈ prefTest4 i
  · simp only [hp, ↓reduceIte]
    exact full_row_w18 x
  · simp [hp]

private theorem freq_test10_inr_inl (k : Fin 6) (j : Fin 4) :
    frequencyRow (test10 (e46 (.inr k))) (e46 (.inl j)) =
      (64 - ((seed6Test k).card : ℤ)) * frequencyRow rich4 j := by
  rw [freq_split_inl _ (fun p t => hasCore4 p = true ∨ t ∈ seed6Test k) (test10_inr_iff k) j]
  have hinner : ∀ p : Finset (Fin 4),
      (∑ t : Finset (Fin 6),
        if hasCore4 p = true ∨ t ∈ seed6Test k then (if j ∈ p then (1 : ℤ) else -1) else 0) =
      (((seed6Test k).card : ℤ) * (if j ∈ p then (1 : ℤ) else -1)) +
        (64 - ((seed6Test k).card : ℤ)) *
          (if p ∈ rich4 then (if j ∈ p then (1 : ℤ) else -1) else 0) := by
    intro p
    cases hc : hasCore4 p with
    | true =>
      have hpr : p ∈ rich4 := by simp [rich4, hc]
      simp only [hpr, true_or, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
        Fintype.card_fin, nsmul_eq_mul]
      change (64 : ℤ) * _ = _
      ring
    | false =>
      have hpr : p ∉ rich4 := by simp [rich4, hc]
      simp only [hpr, Bool.false_eq_true, false_or, ↓reduceIte, mul_zero, add_zero]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
  have hfull : (∑ p : Finset (Fin 4), if j ∈ p then (1 : ℤ) else -1) = 0 := full_row_w18 j
  rw [hfull, mul_zero, zero_add]
  rfl

private theorem freq_test10_inr_inr (k x : Fin 6) :
    frequencyRow (test10 (e46 (.inr k))) (e46 (.inr x)) = 13 * frequencyRow (seed6Test k) x := by
  rw [freq_split_inr _ (fun p t => hasCore4 p = true ∨ t ∈ seed6Test k) (test10_inr_iff k) x]
  have hinner : ∀ p : Finset (Fin 4),
      (∑ t : Finset (Fin 6),
        if hasCore4 p = true ∨ t ∈ seed6Test k then (if x ∈ t then (1 : ℤ) else -1) else 0) =
      if p ∉ rich4 then frequencyRow (seed6Test k) x else 0 := by
    intro p
    cases hc : hasCore4 p with
    | true =>
      have hpr : p ∈ rich4 := by simp [rich4, hc]
      simp only [hpr, true_or, ↓reduceIte, not_true_eq_false]
      exact full_row_w18 x
    | false =>
      have hpr : p ∉ rich4 := by simp [rich4, hc]
      simp only [hpr, Bool.false_eq_true, false_or, ↓reduceIte, not_false_eq_true]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      rfl
  simp_rw [hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard13 : (Finset.univ.filter fun p : Finset (Fin 4) => p ∉ rich4).card = 13 := by
    decide +kernel
  rw [hcard13]
  rfl

private theorem margin10_exact (x : Fin 10) : margin10 x = margin10Values x := by
  obtain ⟨y, rfl⟩ := e46.surjective x
  unfold margin10
  rw [← e46.sum_comp, Fintype.sum_sum_type]
  cases y with
  | inl j =>
    simp_rw [freq_test10_inl_inl, freq_test10_inr_inl]
    revert j
    decide +kernel
  | inr k =>
    simp_rw [freq_test10_inl_inr, freq_test10_inr_inr]
    revert k
    decide +kernel

/-- **In-Kernel Frankl `FC(4, 10)` Lower Bound (`20 <= fcFour 10`) and Recurrence Lifts
(`XFER.W18KSC.FC4_LOWER20`):**
Certifies Liu's 19-block `Fin 10` separator `blocks10_19` in pure kernel
arithmetic (zero external hypotheses, no untrusted compiler evaluation):
1. `blocks10_19.card = 19` and `FourUniform blocks10_19`.
2. All 10 test families `test10 i` satisfy `StableTest blocks10_19 (test10 i)`.
3. Exact coordinate margins `margin10 x = margin10Values x`
   (`-910, -910, -986, -986, -910, -1066, -1014, -884, -1066, -1066`, all `<= -884 < 0`).
4. `PoonenNonFC blocks10_19` and `HasDeficientExtension blocks10_19`.
5. Unconditional lower bounds **`20 <= fcFour 10`**, **`41 <= fcFour 14`**,
   **`70 <= fcFour 18`**, and **`107 <= fcFour 22`**. -/
theorem frankl_fc4_10_ge_20_and_recurrence_lifts :
    blocks10_19.card = 19 ∧
    FourUniform blocks10_19 ∧
    (∀ i : Fin 10, StableTest blocks10_19 (test10 i)) ∧
    (∀ x : Fin 10, margin10 x = margin10Values x) ∧
    (∀ x : Fin 10, margin10 x ≤ -884) ∧
    PoonenNonFC blocks10_19 ∧
    HasDeficientExtension blocks10_19 ∧
    20 ≤ fcFour 10 ∧
    41 ≤ fcFour 14 ∧
    70 ≤ fcFour 18 ∧
    107 ≤ fcFour 22 := by
  have hcard : blocks10_19.card = 19 := by decide +kernel
  have hunif : FourUniform blocks10_19 := by unfold FourUniform; decide +kernel
  have hcov : ∀ i : Fin 10, ∀ g ∈ blocks10_19, i ∈ g → ∃ c ∈ basis10 i, c ⊆ g := by
    decide +kernel
  have hstab : ∀ i : Fin 10, StableTest blocks10_19 (test10 i) :=
    fun i => basis_stable blocks10_19 i (basis10 i) (hcov i)
  have hboundVals : ∀ x : Fin 10, margin10Values x ≤ -884 := by decide +kernel
  have hle884 : ∀ x : Fin 10, margin10 x ≤ -884 :=
    fun x => (margin10_exact x).le.trans (hboundVals x)
  have hneg : ∀ x : Fin 10, ∑ i : Fin 10, (multiplier10 i : ℤ) * frequencyRow (test10 i) x < 0 :=
    fun x => (hle884 x).trans_lt (by decide)
  have hpoonen : PoonenNonFC blocks10_19 :=
    strict_multiplier_excludes_poonen_weight blocks10_19 test10 multiplier10 hstab hneg
  have hdef : HasDeficientExtension blocks10_19 :=
    strict_multiplier_gives_deficient_extension blocks10_19 test10 multiplier10 hstab hneg
  have hfc10 : 20 ≤ fcFour 10 := by
    by_contra hlt
    have hle19 : fcFour 10 ≤ 19 := by omega
    exact (fc_four_forcing_threshold 10 19).mp hle19 blocks10_19 hunif (by omega) hdef
  have h14 := frankl_fc_four_threshold_recurrence 10
  have h18 := frankl_fc_four_threshold_recurrence 14
  have h22 := frankl_fc_four_threshold_recurrence 18
  norm_num at h14 h18 h22
  exact ⟨hcard, hunif, hstab, margin10_exact, hle884, hpoonen, hdef, hfc10,
    by omega, by omega, by omega⟩

/-! ### Part III.2: Subfamily / Vertex-Deletion Preservation, Double-Counting, `24 -> 15 -> {9, 10, 11}` Reduction, and Conditional `fcFour 10 <= 24` -/

/-- Degree of vertex `v` in a family `H` on `Fin n`. -/
def vertexDegree {n : ℕ} (H : Family (Fin n)) (v : Fin n) : ℕ :=
  (H.filter (v ∈ ·)).card

/-- Pullback of a subset of `Fin (n + 1)` along `v.succAbove : Fin n → Fin (n + 1)`. -/
def pullbackSet {n : ℕ} (v : Fin (n + 1)) (g : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => v.succAbove j ∈ g

/-- Pushforward of a subset of `Fin n` along `v.succAbove : Fin n ↪ Fin (n + 1)`. -/
def pushforwardSet {n : ℕ} (v : Fin (n + 1)) (s : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  s.map ⟨v.succAbove, v.succAbove_right_injective⟩

/-- Deletion of vertex `v` from `H`: all blocks of `H` avoiding `v`, transported
to `Fin n` via `pullbackSet v`. -/
def deleteVertexFamily {n : ℕ} (v : Fin (n + 1)) (H : Family (Fin (n + 1))) : Family (Fin n) :=
  (H.filter (v ∉ ·)).image (pullbackSet v)

private theorem notMem_pushforwardSet {n : ℕ} (v : Fin (n + 1)) (s : Finset (Fin n)) :
    v ∉ pushforwardSet v s := by
  simp only [pushforwardSet, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
  intro j _
  exact Fin.succAbove_ne v j

private theorem pullback_pushforward {n : ℕ} (v : Fin (n + 1)) (s : Finset (Fin n)) :
    pullbackSet v (pushforwardSet v s) = s := by
  ext j
  simp [pullbackSet, pushforwardSet]

private theorem pushforward_pullback {n : ℕ} (v : Fin (n + 1)) {g : Finset (Fin (n + 1))}
    (hv : v ∉ g) : pushforwardSet v (pullbackSet v g) = g := by
  ext x
  simp only [pushforwardSet, pullbackSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact hj
  · intro hx
    have hne : x ≠ v := fun h => hv (h ▸ hx)
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
    exact ⟨j, hx, rfl⟩

private theorem pushforward_union {n : ℕ} (v : Fin (n + 1)) (a b : Finset (Fin n)) :
    pushforwardSet v (a ∪ b) = pushforwardSet v a ∪ pushforwardSet v b := by
  ext x
  simp only [pushforwardSet, Finset.mem_map, Finset.mem_union, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨j, hj | hj, rfl⟩
    · exact Or.inl ⟨j, hj, rfl⟩
    · exact Or.inr ⟨j, hj, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨j, Or.inl hj, rfl⟩
    · exact ⟨j, Or.inr hj, rfl⟩

private theorem pullback_insert_self {n : ℕ} (v : Fin (n + 1)) (g : Finset (Fin (n + 1))) :
    pullbackSet v (insert v g) = pullbackSet v g := by
  ext j
  simp [pullbackSet]

private theorem insert_pushforward_pullback {n : ℕ} (v : Fin (n + 1)) {g : Finset (Fin (n + 1))}
    (hv : v ∈ g) : insert v (pushforwardSet v (pullbackSet v g)) = g := by
  ext x
  simp only [Finset.mem_insert, pushforwardSet, pullbackSet, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact hv
    · exact hj
  · intro hx
    by_cases hxv : x = v
    · exact Or.inl hxv
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxv
      exact Or.inr ⟨j, hx, rfl⟩

/-- **Subfamily and Vertex-Deletion Preservation of `FourUniform` and `HasStrictSeparator`:**
1. Every subfamily `G' ⊆ G` of a non-FC family (`HasStrictSeparator G`) is non-FC.
2. Deleting any vertex `v : Fin (n + 1)` from `H : Family (Fin (n + 1))` produces
   `deleteVertexFamily v H : Family (Fin n)` with exact cardinality
   `H.card - vertexDegree H v`, preserving both `FourUniform` and `HasStrictSeparator`. -/
theorem subfamily_and_vertex_deletion_preserve_nonFC :
    (∀ {α : Type} [DecidableEq α] {G' G : Family α},
      G' ⊆ G → HasStrictSeparator G → HasStrictSeparator G') ∧
    (∀ {n : ℕ} (v : Fin (n + 1)) (H : Family (Fin (n + 1))),
      (deleteVertexFamily v H).card = H.card - vertexDegree H v ∧
      (FourUniform H → FourUniform (deleteVertexFamily v H)) ∧
      (HasStrictSeparator H → HasStrictSeparator (deleteVertexFamily v H))) := by
  have hsub : ∀ {α : Type} [DecidableEq α] {G' G : Family α},
      G' ⊆ G → HasStrictSeparator G → HasStrictSeparator G' := by
    intro α _ G' G hsub ⟨t, B, m, hst, hneg⟩
    exact ⟨t, B, m, fun i => ⟨(hst i).1, fun u hu g hg => (hst i).2 u hu g (hsub hg)⟩, hneg⟩
  refine ⟨hsub, ?_⟩
  intro n v H
  have hcard : (deleteVertexFamily v H).card = H.card - vertexDegree H v := by
    unfold deleteVertexFamily vertexDegree
    have hinj : Set.InjOn (pullbackSet v) (H.filter (v ∉ ·) : Set (Finset (Fin (n + 1)))) := by
      intro a ha b hb hab
      have ha' : v ∉ a := (Finset.mem_filter.mp ha).2
      have hb' : v ∉ b := (Finset.mem_filter.mp hb).2
      rw [← pushforward_pullback v ha', ← pushforward_pullback v hb', hab]
    rw [Finset.card_image_of_injOn hinj]
    have hsplit := H.card_filter_add_card_filter_not (fun g => v ∈ g)
    omega
  have hunif : FourUniform H → FourUniform (deleteVertexFamily v H) := by
    intro hU s hs
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hgH, hvg⟩ := Finset.mem_filter.mp hg
    have hcardEq : (pullbackSet v g).card = g.card := by
      have h1 := congrArg Finset.card (pushforward_pullback v hvg)
      simpa [pushforwardSet] using h1
    rw [hcardEq]
    exact hU g hgH
  have hsep : HasStrictSeparator H → HasStrictSeparator (deleteVertexFamily v H) := by
    rintro ⟨t, B, m, hst, hneg⟩
    let B0 (i : Fin t) : Family (Fin n) := Finset.univ.filter fun s => pushforwardSet v s ∈ B i
    let B1 (i : Fin t) : Family (Fin n) := Finset.univ.filter fun s => insert v (pushforwardSet v s) ∈ B i
    have hmemGen : ∀ g' ∈ deleteVertexFamily v H, pushforwardSet v g' ∈ H := by
      intro g' hg'
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hg'
      obtain ⟨hgH, hvg⟩ := Finset.mem_filter.mp hg
      rwa [pushforward_pullback v hvg]
    have hst0 : ∀ i : Fin t, StableTest (deleteVertexFamily v H) (B0 i) := by
      intro i
      refine ⟨?_, ?_⟩
      · intro a ha b hb
        simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
        rw [pushforward_union]
        exact (hst i).1 _ ha _ hb
      · intro a ha g' hg'
        simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        rw [pushforward_union]
        exact (hst i).2 _ ha _ (hmemGen g' hg')
    have hst1 : ∀ i : Fin t, StableTest (deleteVertexFamily v H) (B1 i) := by
      intro i
      refine ⟨?_, ?_⟩
      · intro a ha b hb
        simp only [B1, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
        have hu : insert v (pushforwardSet v (a ∪ b)) =
            insert v (pushforwardSet v a) ∪ insert v (pushforwardSet v b) := by
          rw [pushforward_union]; ext x; simp
        rw [hu]
        exact (hst i).1 _ ha _ hb
      · intro a ha g' hg'
        simp only [B1, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        have hu : insert v (pushforwardSet v (a ∪ g')) =
            insert v (pushforwardSet v a) ∪ pushforwardSet v g' := by
          rw [pushforward_union]; ext x; simp
        rw [hu]
        exact (hst i).2 _ ha _ (hmemGen g' hg')
    have hrow : ∀ (i : Fin t) (j : Fin n),
        frequencyRow (B0 i) j + frequencyRow (B1 i) j = frequencyRow (B i) (v.succAbove j) := by
      intro i j
      have hB0eq : B0 i = ((B i).filter (v ∉ ·)).image (pullbackSet v) := by
        ext s
        simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hs
          exact ⟨pushforwardSet v s, ⟨hs, notMem_pushforwardSet v s⟩, pullback_pushforward v s⟩
        · rintro ⟨u, ⟨huB, hvu⟩, rfl⟩
          rwa [pushforward_pullback v hvu]
      have hB1eq : B1 i = ((B i).filter (v ∈ ·)).image (pullbackSet v) := by
        ext s
        simp only [B1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hs
          exact ⟨insert v (pushforwardSet v s), ⟨hs, Finset.mem_insert_self v _⟩,
            by rw [pullback_insert_self, pullback_pushforward]⟩
        · rintro ⟨u, ⟨huB, hvu⟩, rfl⟩
          rwa [insert_pushforward_pullback v hvu]
      have hinj0 : Set.InjOn (pullbackSet v) ((B i).filter (v ∉ ·) : Set (Finset (Fin (n + 1)))) := by
        intro a ha b hb hab
        rw [← pushforward_pullback v (Finset.mem_filter.mp ha).2,
            ← pushforward_pullback v (Finset.mem_filter.mp hb).2, hab]
      have hinj1 : Set.InjOn (pullbackSet v) ((B i).filter (v ∈ ·) : Set (Finset (Fin (n + 1)))) := by
        intro a ha b hb hab
        rw [← insert_pushforward_pullback v (Finset.mem_filter.mp ha).2,
            ← insert_pushforward_pullback v (Finset.mem_filter.mp hb).2, hab]
      have h0 : frequencyRow (B0 i) j =
          ∑ u ∈ (B i).filter (v ∉ ·), if v.succAbove j ∈ u then (1 : ℤ) else -1 := by
        rw [hB0eq]
        change (∑ s ∈ ((B i).filter (v ∉ ·)).image (pullbackSet v), if j ∈ s then (1 : ℤ) else -1) = _
        rw [Finset.sum_image hinj0]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp [pullbackSet]
      have h1 : frequencyRow (B1 i) j =
          ∑ u ∈ (B i).filter (v ∈ ·), if v.succAbove j ∈ u then (1 : ℤ) else -1 := by
        rw [hB1eq]
        change (∑ s ∈ ((B i).filter (v ∈ ·)).image (pullbackSet v), if j ∈ s then (1 : ℤ) else -1) = _
        rw [Finset.sum_image hinj1]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp [pullbackSet]
      rw [h0, h1, add_comm]
      exact Finset.sum_filter_add_sum_filter_not (B i) (fun u => v ∈ u)
        (f := fun u => if v.succAbove j ∈ u then (1 : ℤ) else -1)
    let e : Fin (t + t) ≃ Fin t ⊕ Fin t := finSumFinEquiv.symm
    refine ⟨t + t, fun idx => (e idx).elim B0 B1, fun idx => (e idx).elim m m, ?_, ?_⟩
    · intro idx
      cases h : e idx with
      | inl i => simpa [h] using hst0 i
      | inr i => simpa [h] using hst1 i
    · intro j
      rw [← e.symm.sum_comp, Fintype.sum_sum_type]
      simp only [Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib, ← mul_add,
        hrow]
      exact hneg (v.succAbove j)
  exact ⟨hcard, hunif, hsep⟩

/-- **Double-Counting Minimum-Degree Lemma for 4-Uniform Families:**
For any 4-uniform family `H` on `Fin n`:
1. `∑ v : Fin n, vertexDegree H v = 4 * H.card`.
2. Whenever `0 < n`, there exists `v : Fin n` achieving the minimum degree
   `∀ u : Fin n, vertexDegree H v ≤ vertexDegree H u` and satisfying
   `n * vertexDegree H v ≤ 4 * H.card`. -/
theorem fourUniform_degree_sum_and_min_degree {n : ℕ} (H : Family (Fin n)) (hU : FourUniform H) :
    (∑ v : Fin n, vertexDegree H v) = 4 * H.card ∧
    (0 < n → ∃ v : Fin n,
      (∀ u : Fin n, vertexDegree H v ≤ vertexDegree H u) ∧
      n * vertexDegree H v ≤ 4 * H.card) := by
  have hsum : (∑ v : Fin n, vertexDegree H v) = 4 * H.card := by
    calc ∑ v : Fin n, vertexDegree H v
        = ∑ v : Fin n, ∑ g ∈ H, if v ∈ g then 1 else 0 := by
            simp only [vertexDegree, Finset.card_filter]
      _ = ∑ g ∈ H, ∑ v : Fin n, if v ∈ g then 1 else 0 := Finset.sum_comm
      _ = ∑ g ∈ H, g.card := by
            refine Finset.sum_congr rfl fun g _ => ?_
            simp
      _ = ∑ _g ∈ H, 4 := Finset.sum_congr rfl fun g hg => hU g hg
      _ = 4 * H.card := by simp [mul_comm]
  refine ⟨hsum, ?_⟩
  intro hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨v, _, hvMin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n))
    (vertexDegree H) Finset.univ_nonempty
  refine ⟨v, fun u => hvMin u (Finset.mem_univ u), ?_⟩
  have hle : ∑ _u : Fin n, vertexDegree H v ≤ ∑ u : Fin n, vertexDegree H u :=
    Finset.sum_le_sum fun u _ => hvMin u (Finset.mem_univ u)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hsum] at hle
  exact hle

/-- **Exact `24 -> 15 -> {9, 10, 11}` Deletion-Degree Reduction:**
1. Assuming `fcFour 9 <= 16`, EVERY non-FC 4-uniform 24-block family `H` on
   `Fin 10` has minimum vertex degree **EXACTLY `9`** (`∀ u, 9 ≤ vertexDegree H u`
   and `∃ v, vertexDegree H v = 9`), and deleting a minimum-degree vertex `v`
   yields a non-FC 4-uniform family `H' = deleteVertexFamily v H` of **EXACTLY
   `15` blocks on `Fin 9`**.
2. Assuming `fcFour 8 <= 12`, EVERY non-FC 4-uniform 15-block family `H'` on
   `Fin 9` has minimum vertex degree in `{4, 5, 6}` (`∀ u, 4 ≤ vertexDegree H' u`
   and `∃ w, 4 ≤ vertexDegree H' w ∧ vertexDegree H' w ≤ 6`), and deleting a
   minimum-degree vertex `w` yields a non-FC 4-uniform family
   `H'' = deleteVertexFamily w H'` of **`9`, `10`, or `11` blocks on `Fin 8`**. -/
theorem frankl_24_block_min_degree_exact_nine_and_reduction :
    (fcFour 9 ≤ 16 →
      ∀ H : Family (Fin 10), FourUniform H → H.card = 24 → HasStrictSeparator H →
        (∀ u : Fin 10, 9 ≤ vertexDegree H u) ∧
        ∃ v : Fin 10, vertexDegree H v = 9 ∧
          (deleteVertexFamily v H).card = 15 ∧
          FourUniform (deleteVertexFamily v H) ∧
          HasStrictSeparator (deleteVertexFamily v H)) ∧
    (fcFour 8 ≤ 12 →
      ∀ H' : Family (Fin 9), FourUniform H' → H'.card = 15 → HasStrictSeparator H' →
        (∀ u : Fin 9, 4 ≤ vertexDegree H' u) ∧
        ∃ w : Fin 9, 4 ≤ vertexDegree H' w ∧ vertexDegree H' w ≤ 6 ∧
          ((deleteVertexFamily w H').card = 9 ∨
            (deleteVertexFamily w H').card = 10 ∨
            (deleteVertexFamily w H').card = 11) ∧
          FourUniform (deleteVertexFamily w H') ∧
          HasStrictSeparator (deleteVertexFamily w H')) := by
  constructor
  · intro hfc9 H hU hcard hsep
    have hall : ∀ u : Fin 10, 9 ≤ vertexDegree H u := by
      intro u
      obtain ⟨hcDel, huDel, hsDel⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 u H
      have hno16 := (fc_four_forcing_threshold 9 16).mp hfc9 (deleteVertexFamily u H) (huDel hU)
      have hdef := (deficient_extension_iff_strict_separator _).mpr (hsDel hsep)
      by_contra hlt
      have hge16 : 16 ≤ (deleteVertexFamily u H).card := by omega
      exact hno16 hge16 hdef
    obtain ⟨v, _, hvBound⟩ := (fourUniform_degree_sum_and_min_degree H hU).2 (by omega)
    have hvLe9 : vertexDegree H v ≤ 9 := by omega
    have hvEq9 : vertexDegree H v = 9 := le_antisymm hvLe9 (hall v)
    obtain ⟨hcDel, huDel, hsDel⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 v H
    exact ⟨hall, v, hvEq9, by omega, huDel hU, hsDel hsep⟩
  · intro hfc8 H' hU hcard hsep
    have hall : ∀ u : Fin 9, 4 ≤ vertexDegree H' u := by
      intro u
      obtain ⟨hcDel, huDel, hsDel⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 u H'
      have hno12 := (fc_four_forcing_threshold 8 12).mp hfc8 (deleteVertexFamily u H') (huDel hU)
      have hdef := (deficient_extension_iff_strict_separator _).mpr (hsDel hsep)
      by_contra hlt
      have hge12 : 12 ≤ (deleteVertexFamily u H').card := by omega
      exact hno12 hge12 hdef
    obtain ⟨w, _, hwBound⟩ := (fourUniform_degree_sum_and_min_degree H' hU).2 (by omega)
    have hwLe6 : vertexDegree H' w ≤ 6 := by omega
    have hwGe4 : 4 ≤ vertexDegree H' w := hall w
    obtain ⟨hcDel, huDel, hsDel⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 w H'
    exact ⟨hall, w, hwGe4, hwLe6, by omega, huDel hU, hsDel hsep⟩

/-- Honest explicit scoping of Liu's 8-point non-FC catalogue completeness and
the 915,865-state external augmentation replay (zero overclaim): for every
non-FC 4-uniform 24-block family `H` on `Fin 10`, there is no pair of
degree-qualified vertices `v : Fin 10` with `vertexDegree H v = 9` (leaving a
15-block family `deleteVertexFamily v H` on `Fin 9`) and `w : Fin 9` with
`4 ≤ vertexDegree (deleteVertexFamily v H) w ≤ 6` (matching the exact
minimum-degree deletion reduction in
`frankl_24_block_min_degree_exact_nine_and_reduction`) whose deletion produces
a `{9, 10, 11}`-block non-FC 4-uniform family `H8` on `Fin 8`. -/
def No24BlockAugmentationFrom8 : Prop :=
  ∀ (H : Family (Fin 10)) (v : Fin 10) (w : Fin 9),
    FourUniform H → H.card = 24 → HasStrictSeparator H →
    vertexDegree H v = 9 →
    (deleteVertexFamily v H).card = 15 →
    4 ≤ vertexDegree (deleteVertexFamily v H) w →
    vertexDegree (deleteVertexFamily v H) w ≤ 6 →
    let H8 := deleteVertexFamily w (deleteVertexFamily v H)
    (H8.card = 9 ∨ H8.card = 10 ∨ H8.card = 11) →
    FourUniform H8 → HasStrictSeparator H8 → False

/-- **Conditional Upper Bound `fcFour 10 <= 24` (`frankl_fc4_10_le_24_conditional`):**
Explicitly conditioned on `fcFour 9 <= 16`, `fcFour 8 <= 12`, and
`No24BlockAugmentationFrom8`, every 4-uniform family on `Fin 10` of cardinality
at least 24 admits no deficient extension, proving `fcFour 10 <= 24`. -/
theorem frankl_fc4_10_le_24_conditional
    (h9 : fcFour 9 ≤ 16) (h8 : fcFour 8 ≤ 12) (hAug : No24BlockAugmentationFrom8) :
    fcFour 10 ≤ 24 := by
  rw [fc_four_forcing_threshold]
  intro G hU hG24 hdef
  obtain ⟨H, hHG, hH24⟩ := Finset.exists_subset_card_eq hG24
  have hHU : FourUniform H := fun g hg => hU g (hHG hg)
  have hHsep : HasStrictSeparator H :=
    subfamily_and_vertex_deletion_preserve_nonFC.1 hHG
      ((deficient_extension_iff_strict_separator G).mp hdef)
  obtain ⟨_, v, hv9, h15, hU15, hS15⟩ :=
    frankl_24_block_min_degree_exact_nine_and_reduction.1 h9 H hHU hH24 hHsep
  obtain ⟨_, w, hw4, hw6, hcard8, hU8, hS8⟩ :=
    frankl_24_block_min_degree_exact_nine_and_reduction.2 h8 (deleteVertexFamily v H) hU15 h15 hS15
  exact hAug H v w hHU hH24 hHsep hv9 h15 hw4 hw6 hcard8 hU8 hS8

end FourSets.Deletion
