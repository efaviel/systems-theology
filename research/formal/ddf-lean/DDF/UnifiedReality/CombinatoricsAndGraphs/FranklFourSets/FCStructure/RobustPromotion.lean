import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.RobustScore

/-! A robust pattern of triples, each with sufficiently many distinct singleton
extensions, gives explicit nonnegative Poonen weights on the ambient ground. -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.RobustLift

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open FCHeavyAudit Sunflower Finset

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

private noncomputable def supportWeight (e : ι ↪ α) (w : ι → ℝ) (x : α) : ℝ :=
  ∑ i, if e i = x then w i else 0

private noncomputable def extensionWeight (A : Family ι) (leaf : Finset ι → Finset α) (x : α) : ℝ :=
  ∑ E ∈ A, if x ∈ leaf E then 1 else 0

omit [DecidableEq ι] in
private theorem support_exchange (e : ι ↪ α) (w : ι → ℝ) (r : α → ℝ) :
    (∑ x, supportWeight e w x * r x) = ∑ i, w i * r (e i) := by
  classical
  simp only [supportWeight,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

omit [Fintype ι] [DecidableEq ι] in
private theorem extension_exchange (A : Family ι) (leaf : Finset ι → Finset α) (r : α → ℝ) :
    (∑ x, extensionWeight A leaf x * r x) = ∑ E ∈ A, ∑ x ∈ leaf E, r x := by
  classical
  simp only [extensionWeight,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

omit [DecidableEq ι] in
/-- Any ambient bound with a nonnegative penalty promotes under the leaf cutoff. -/
theorem promotes_with_penalty {A : Family ι} {w : ι → ℝ} {margin k : ℝ}
    (hw : ∀ i, 0 ≤ w i) (positive : ∃ i, 0 < w i) (hk : 0 ≤ k)
    (triples : ∀ E ∈ A, E.card = 3) (e : ι ↪ α) (G : Family α)
    (t : ℕ) (ht : 0 < (t : ℝ)) (cutoff : 49 * k ≤ (t : ℝ) * margin)
    (rich : ∀ E ∈ A, t ≤ (FCAsym.leafSet G (E.map e)).card)
    (budget : ∀ B, StableTest G B →
      margin * (∑ E ∈ A, ((high B (E.map e)).card : ℝ)) -
        k * (∑ E ∈ A, ((defect B (E.map e)).card : ℝ)) ≤
      ∑ i, w i * (frequencyRow B (e i) : ℝ)) :
    ¬PoonenNonFC G := by
  classical
  let leaf (E : Finset ι) := FCAsym.leafSet G (E.map e)
  obtain ⟨i₀,hi₀⟩ := positive
  have supp_nonneg (x : α) : 0 ≤ supportWeight e w x := by
    unfold supportWeight
    exact sum_nonneg fun i _ => by split <;> simp [hw i]
  have ext_nonneg (x : α) : 0 ≤ extensionWeight A leaf x := by
    unfold extensionWeight
    exact sum_nonneg fun E _ => by split <;> norm_num
  intro nonfc
  apply nonfc
  refine ⟨fun x => t * supportWeight e w x + 7*k * extensionWeight A leaf x,
    fun x => add_nonneg (mul_nonneg ht.le (supp_nonneg x))
      (mul_nonneg (by positivity) (ext_nonneg x)), ?_, ?_⟩
  · refine ⟨e i₀, add_pos_of_pos_of_nonneg (mul_pos ht ?_)
      (mul_nonneg (by positivity) (ext_nonneg _))⟩
    simpa [supportWeight] using hi₀
  · intro B stable
    let r (x : α) : ℝ := frequencyRow B x
    have inside := budget B stable
    have out (E : Finset ι) (he : E ∈ A) :
        (t : ℝ) * ((defect B (E.map e)).card : ℝ) ≤ 49 * ((high B (E.map e)).card : ℝ) +
          7 * (∑ x ∈ leaf E, r x) := by
      have bound := outer stable (E.map e) (by simpa using triples E he)
        (leaf E) (fun x hx => (mem_filter.mp hx).2) t (rich E he)
      dsimp only [r]
      exact_mod_cast bound
    have allout := sum_le_sum out
    simp only [sum_add_distrib,← mul_sum] at allout
    have surplus := mul_le_mul_of_nonneg_right cutoff (show 0 ≤ ∑ E ∈ A,
      ((high B (E.map e)).card : ℝ) from sum_nonneg fun _ _ => Nat.cast_nonneg _)
    have inner := mul_le_mul_of_nonneg_left inside ht.le
    have outer_bound := mul_le_mul_of_nonneg_left allout hk
    change 0 ≤ ∑ x, ((t : ℝ) * supportWeight e w x + 7*k * extensionWeight A leaf x) * r x
    simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum,support_exchange,extension_exchange]
    dsimp only [r] at *
    linarith only [surplus,inner,outer_bound]

/-- The universal finite-defect penalty applies to real margins and weights.
Leaf sets may overlap between different triples and may contain other support points. -/
theorem promotes {A : Family ι} {w : ι → ℝ} {margin : ℝ}
    (hw : ∀ i, 0 ≤ w i) (positive : ∃ i, 0 < w i) (hd : 0 ≤ margin)
    (rob : Robust A w margin) (triples : ∀ E ∈ A, E.card = 3)
    (e : ι ↪ α) (G : Family α) (t : ℕ)
    (cutoff : 49 * penalty A w margin ≤ (t : ℝ) * margin)
    (rich : ∀ E ∈ A, t ≤ (FCAsym.leafSet G (E.map e)).card) :
    ¬PoonenNonFC G := by
  obtain ⟨i,hi⟩ := positive
  have sumpos := lt_of_lt_of_le hi (single_le_sum (f := w) (fun j _ => hw j) (mem_univ i))
  have hk : 0 < penalty A w margin := by
    exact mul_pos (by positivity) (add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) hd) sumpos)
  have ht : 0 < (t : ℝ) := by
    by_contra! hn
    have htm := mul_nonpos_of_nonpos_of_nonneg hn hd
    linarith
  exact promotes_with_penalty hw ⟨i,hi⟩ hk.le triples e G t ht cutoff rich
    (fun B st => ambient hw hd rob e B st.1)

/-- Integer cutoff for the unit-margin tables used by the finite certificate checker. -/
theorem promotes_unit {A : Family ι} (w : ι → ℕ) (positive : ∃ i, 0 < w i)
    (rob : Robust A (fun i => (w i : ℝ)) 1) (triples : ∀ E ∈ A, E.card = 3)
    (e : ι ↪ α) (G : Family α)
    (rich : ∀ E ∈ A, 49 * 2 ^ Fintype.card ι * (A.card + ∑ i, w i) ≤
      (FCAsym.leafSet G (E.map e)).card) :
    ¬PoonenNonFC G := by
  obtain ⟨i,hi⟩ := positive
  refine promotes (fun j => Nat.cast_nonneg _) ⟨i,by exact_mod_cast hi⟩
    (by norm_num) rob triples e G _ ?_ rich
  simp [penalty,mul_assoc]

/-- A finite signed-score replay is the only pattern-specific premise. -/
theorem promotes_certified_unit {A : Family ι} (w : ι → ℕ) (positive : ∃ i, 0 < w i)
    (checked : ∀ B, StableTest A B →
      0 ≤ ∑ u ∈ B, signedCost A (fun i => (w i : ℤ)) 1 u)
    (triples : ∀ E ∈ A, E.card = 3) (e : ι ↪ α) (G : Family α)
    (rich : ∀ E ∈ A, 49 * 2 ^ Fintype.card ι * (A.card + ∑ i, w i) ≤
      (FCAsym.leafSet G (E.map e)).card) :
    ¬PoonenNonFC G := by
  refine promotes_unit w positive ?_ triples e G rich
  simpa using robust_of_cost checked


end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.RobustLift
