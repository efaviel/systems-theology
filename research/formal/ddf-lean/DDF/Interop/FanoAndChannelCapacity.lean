import DDF.Foundations.InformationAndCoding
import DDF.Reality.MindModelAndArtificialAgency
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Matrix.Mul

/-!
# Finite equivocation and binary symmetric channels

All entropies are measured in bits. For each received symbol, a decoder
selects one of the `M` possible inputs. The other `M - 1` symbols carry the
posterior error mass. Concavity of binary entropy converts the bound for
each posterior into Fano's inequality for the joint law.

The capacity of a binary symmetric channel is the supremum of the mutual
information over input laws. Matrix multiplication describes independent
successive transitions, including deterministic copying and inversion.
-/

namespace DDF.Interop.FanoAndChannelCapacity

open Finset
open DDF.Foundations.InformationAndCoding

noncomputable section

variable {α β : Type*}

private theorem logTwo_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-! ## Entropy on the error set -/

/-- Entropy bound for atoms of total mass `m`. At positive mass, scaling a
normalized law by `m` contributes `entropyTerm m` plus `m` times its entropy. -/
private theorem entropy_le_of_total {s : Finset α} (hs : s.Nonempty) {f : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) {m : ℝ} (hm : ∑ x ∈ s, f x = m) :
    entropy s f ≤ entropyTerm m + m * Real.logb 2 s.card := by
  have hm₀ : 0 ≤ m := hm ▸ sum_nonneg hf
  rcases hm₀.eq_or_lt with hz | hpos
  · subst m
    have hzero := (sum_eq_zero_iff_of_nonneg hf).mp hz.symm
    have hsum : entropy s f = 0 := by
      exact sum_eq_zero fun x hx ↦ by simp [hzero x hx, entropyTerm]
    simp [← hz, hsum, entropyTerm]
  · let r (x : α) := f x / m
    have hr : IsProbabilityOn s r := by
      refine ⟨fun x hx ↦ div_nonneg (hf x hx) hpos.le, ?_⟩
      simp only [r, ← sum_div, hm, div_self hpos.ne']
    have hsplit : entropy s f = entropyTerm m + m * entropy s r := by
      calc
        _ = ∑ x ∈ s, entropyTerm (m * r x) := by
          apply sum_congr rfl
          intro x _
          rw [show m * r x = f x by dsimp [r]; field_simp]
        _ = _ := by
          simp only [entropyTerm_mul, sum_add_distrib, ← sum_mul, ← mul_sum, hr.2,
            one_mul, entropy]
    rw [hsplit]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      ((uniform_maximizes hr hs).trans_eq (entropy_uniform hs)) hpos.le) _

/-- Bounding the entropy of a probability law when one atom is singled out.
The other atoms together have mass `1 - f a`. -/
theorem entropy_le_binaryEntropy_add [Fintype α] {f : α → ℝ}
    (hf : IsProbabilityOn univ f) (a : α) (hcard : 2 ≤ Fintype.card α) :
    entropy univ f ≤ binaryEntropy (1 - f a) +
      (1 - f a) * Real.logb 2 (Fintype.card α - 1 : ℕ) := by
  classical
  let s := univ.erase a
  have hsize : s.card = Fintype.card α - 1 := card_erase_of_mem (mem_univ a)
  have hs : s.Nonempty := card_pos.mp (by rw [hsize]; omega)
  have hmass := univ.sum_erase_add f (mem_univ a)
  rw [hf.2] at hmass
  have htotal : ∑ x ∈ s, f x = 1 - f a := by dsimp [s]; linarith
  have hrest := entropy_le_of_total hs (fun x _ ↦ hf.1 x (mem_univ x)) htotal
  have hsplit : entropy s f + entropyTerm (f a) = entropy univ f :=
    univ.sum_erase_add (fun x ↦ entropyTerm (f x)) (mem_univ a)
  rw [hsize] at hrest
  rw [binaryEntropy_eq, sub_sub_cancel]
  linarith

/-! ## Decoding and equivocation -/

section Decoding

variable [Fintype α] [Fintype β] [DecidableEq α]

/-- Probability that the decoded output differs from the input. -/
def decodingError (decode : β → α) (j : α × β → ℝ) : ℝ :=
  1 - agreementMass decode j

private theorem agreementMass_eq_sum (decode : β → α) (j : α × β → ℝ) :
    agreementMass decode j = ∑ y, j (decode y, y) := by
  unfold agreementMass
  rw [Fintype.sum_prod_type, sum_comm]
  simp

/-- The complement of the agreement probability is the joint mass of all
decoding mistakes. -/
theorem decodingError_eq_sum (decode : β → α) {j : α × β → ℝ}
    (hj : IsProbabilityOn univ j) :
    decodingError decode j = ∑ z, if decode z.2 = z.1 then 0 else j z := by
  rw [decodingError, sub_eq_iff_eq_add, agreementMass, ← sum_add_distrib, ← hj.2]
  apply sum_congr rfl
  intro z _
  split <;> simp_all

theorem decodingError_mem_unitInterval (decode : β → α) {j : α × β → ℝ}
    (hj : IsProbabilityOn univ j) : decodingError decode j ∈ Set.Icc 0 1 := by
  constructor
  · rw [decodingError_eq_sum decode hj]
    exact sum_nonneg fun z _ ↦ ite_nonneg le_rfl (hj.1 z (mem_univ _))
  · unfold decodingError
    rw [agreementMass_eq_sum]
    exact sub_le_self _ (sum_nonneg fun y _ ↦ hj.1 _ (mem_univ _))

/-- Total error is the mean posterior error. An output with zero mass makes
zero contribution even though its totalized posterior has mass zero. -/
theorem decodingError_eq_mean (decode : β → α) {j : α × β → ℝ}
    (hj : IsProbabilityOn univ j) :
    decodingError decode j =
      ∑ y, secondMarginal j y * (1 - posteriorMass j (decode y) y) := by
  have hfac (y : β) :
      secondMarginal j y * posteriorMass j (decode y) y = j (decode y, y) := by
    unfold posteriorMass
    by_cases hy : secondMarginal j y = 0
    · have hle := joint_le_secondMarginal (fun z ↦ hj.1 z (mem_univ _)) (decode y) y
      rw [hy] at hle
      simp [hy, le_antisymm hle (hj.1 _ (mem_univ _))]
    · field_simp
  simp only [mul_sub, mul_one, hfac, sum_sub_distrib, (secondMarginal_isProbabilityOn hj).2,
    decodingError, agreementMass_eq_sum]

private theorem binaryEntropy_mean_le {w e : β → ℝ} (hw : IsProbabilityOn univ w)
    (he : ∀ y, e y ∈ Set.Icc 0 1) :
    (∑ y, w y * binaryEntropy (e y)) ≤ binaryEntropy (∑ y, w y * e y) := by
  have h := Real.strictConcave_binEntropy.concaveOn.le_map_sum hw.1 hw.2 (fun y _ ↦ he y)
  simpa only [smul_eq_mul, binaryEntropy, ← mul_div_assoc, ← sum_div] using
    (div_le_div_of_nonneg_right h logTwo_pos.le)

/-- Finite Fano inequality for every joint law and every decoder on an
input alphabet of size at least two. -/
theorem fano_inequality (decode : β → α) {j : α × β → ℝ} (hj : IsProbabilityOn univ j)
    (hcard : 2 ≤ Fintype.card α) :
    conditionalEntropy j ≤ binaryEntropy (decodingError decode j) +
      decodingError decode j * Real.logb 2 (Fintype.card α - 1 : ℕ) := by
  let w := secondMarginal j
  let e := fun y ↦ 1 - posteriorMass j (decode y) y
  let L := Real.logb 2 (Fintype.card α - 1 : ℕ)
  have hw : IsProbabilityOn univ w := secondMarginal_isProbabilityOn hj
  have he (y : β) : e y ∈ Set.Icc 0 1 := by
    rcases (hw.1 y (mem_univ _)).eq_or_lt with hz | hy
    · simp [e, posteriorMass, show secondMarginal j y = 0 from hz.symm]
    · have hpost := posteriorMass_isProbabilityOn hj hy
      exact ⟨sub_nonneg.mpr (hpost.le_one (mem_univ (decode y))),
        sub_le_self _ (hpost.1 (decode y) (mem_univ _))⟩
  calc
    conditionalEntropy j = ∑ y, w y * entropy univ (fun x ↦ posteriorMass j x y) :=
      (posteriorEntropy_eq_conditionalEntropy hj).symm
    _ ≤ ∑ y, w y * (binaryEntropy (e y) + e y * L) := by
      apply sum_le_sum
      intro y _
      rcases (hw.1 y (mem_univ _)).eq_or_lt with hz | hy
      · simp [← hz]
      · exact mul_le_mul_of_nonneg_left (entropy_le_binaryEntropy_add
          (posteriorMass_isProbabilityOn hj hy) (decode y) hcard) hy.le
    _ = (∑ y, w y * binaryEntropy (e y)) + (∑ y, w y * e y) * L := by
      simp only [mul_add, ← mul_assoc, sum_add_distrib, sum_mul]
    _ ≤ binaryEntropy (∑ y, w y * e y) + (∑ y, w y * e y) * L :=
      add_le_add_left (binaryEntropy_mean_le hw he) _
    _ = _ := by rw [decodingError_eq_mean decode hj]

end Decoding

open DDF.Reality.MindModelAndArtificialAgency in
/-- For binary reports, the expected Brier loss of a definite prediction
alone bounds equivocation through binary entropy. -/
theorem binary_report_equivocation_le [Fintype β] (decode : β → Bool)
    (j : Source (Bool × β)) :
    conditionalEntropy j.mass ≤ binaryEntropy (reportRisk decode j.mass) := by
  have h := fano_inequality decode j.isProbabilityOn (by decide)
  rw [reportRisk_eq_disagreement decode j.isProbabilityOn]
  simpa [decodingError] using h

/-! ## Binary symmetric channels -/

/-- Probability of exactly one flip in two independent transitions. It also
gives the output bias when its first argument is the input probability of true. -/
def cascadeNoise (p q : ℝ) : ℝ := p * (1 - q) + (1 - p) * q

/-- Output bias for an arbitrary normalized source. -/
theorem bsc_output_true {s : Bool → ℝ} (hs : IsProbabilityOn univ s) (p : ℝ) :
    secondMarginal (bscJoint s p) true = cascadeNoise (s true) p := by
  have h := hs.2
  rw [Fintype.sum_bool] at h
  simp [secondMarginal, bscJoint, channelJoint, bscRow, cascadeNoise,
    show 1 - s true = s false by linarith]

/-- Single-use mutual information as a function of both input bias and
crossover probability. -/
theorem mutualInformation_bsc_eq {s : Bool → ℝ} (hs : IsProbabilityOn univ s)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    mutualInformation (bscJoint s p) = binaryEntropy (cascadeNoise (s true) p) -
      binaryEntropy p := by
  rw [mutualInformation_bscJoint hs,
    entropy_bool_eq (secondMarginal_isProbabilityOn (bscJoint_isProbabilityOn hs hp)).2,
    bsc_output_true hs]

/-- Equivocation for a biased source includes the change in marginal entropy. -/
theorem equivocation_bsc_eq {s : Bool → ℝ} (hs : IsProbabilityOn univ s)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    conditionalEntropy (bscJoint s p) = binaryEntropy (s true) + binaryEntropy p -
      binaryEntropy (cascadeNoise (s true) p) := by
  have h := mutualInformation_bsc_eq hs hp
  rw [mutualInformation, firstMarginal_bscJoint, entropy_bool_eq hs.2] at h
  linarith

/-- Capacity in bits per use, defined by optimizing over all Boolean input laws. -/
def bscCapacity (p : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ s, IsProbabilityOn univ s ∧ mutualInformation (bscJoint s p) = r}

theorem bscCapacity_eq {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    bscCapacity p = 1 - binaryEntropy p :=
  (bsc_capacity hp).csSup_eq

private theorem binaryEntropy_eq_one_iff (p : ℝ) :
    binaryEntropy p = 1 ↔ p = 1 / 2 := by
  simp only [binaryEntropy, div_eq_one_iff_eq logTwo_pos.ne', Real.binEntropy_eq_log_two,
    one_div]

theorem bscCapacity_eq_zero_iff {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    bscCapacity p = 0 ↔ p = 1 / 2 := by
  rw [bscCapacity_eq hp, sub_eq_zero, eq_comm, binaryEntropy_eq_one_iff]

theorem bscCapacity_eq_one_iff {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    bscCapacity p = 1 ↔ p = 0 ∨ p = 1 := by
  rw [bscCapacity_eq hp, sub_eq_self, binaryEntropy, div_eq_zero_iff]
  simp [logTwo_pos.ne', Real.binEntropy_eq_zero]

/-- Exactly the fair sources attain capacity away from crossover one half.
At crossover one half every source attains it. -/
theorem attains_bscCapacity_iff {s : Bool → ℝ} (hs : IsProbabilityOn univ s)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    mutualInformation (bscJoint s p) = bscCapacity p ↔ p = 1 / 2 ∨ s = fairBit := by
  rw [mutualInformation_bsc_eq hs hp, bscCapacity_eq hp, sub_left_inj, binaryEntropy_eq_one_iff]
  have hsum := hs.2
  rw [Fintype.sum_bool] at hsum
  constructor
  · intro h
    have hprod : (s true - 1 / 2) * (1 - 2 * p) = 0 := by
      unfold cascadeNoise at h
      linarith only [h]
    rcases mul_eq_zero.mp hprod with hfair | hhalf
    · right
      funext b
      cases b <;> dsimp [fairBit] <;> linarith
    · left
      linarith
  · rintro (rfl | rfl) <;> dsimp [cascadeNoise, fairBit] <;> ring

/-! ## Composition and strict decay -/

/-- The row-stochastic transition matrix, indexed by sent and received bits. -/
def bscMatrix (p : ℝ) : Matrix Bool Bool ℝ := Matrix.of (bscRow p)

/-- Summing over the intermediate received bit gives another BSC. -/
theorem bscMatrix_mul (p q : ℝ) :
    bscMatrix p * bscMatrix q = bscMatrix (cascadeNoise p q) := by
  ext x y
  cases x <;> cases y <;> simp [Matrix.mul_apply, bscMatrix, bscRow, cascadeNoise] <;> ring

/-- Below one half, each strictly noisy stage increases the flip probability
past that of either individual stage. -/
theorem max_lt_cascadeNoise {p q : ℝ} (hp : p ∈ Set.Ioo 0 (1 / 2))
    (hq : q ∈ Set.Ioo 0 (1 / 2)) : max p q < cascadeNoise p q := by
  rw [max_lt_iff]
  unfold cascadeNoise
  constructor <;> nlinarith only [mul_pos hq.1 (sub_pos.mpr hp.2),
    mul_pos hp.1 (sub_pos.mpr hq.2)]

/-- The deficit from a fair flip factors, so two subcritical stages still
have a crossover rate strictly below one half. -/
theorem cascadeNoise_lt_half {p q : ℝ} (hp : p < 1 / 2) (hq : q < 1 / 2) :
    cascadeNoise p q < 1 / 2 := by
  unfold cascadeNoise
  nlinarith only [mul_pos (sub_pos.mpr hp) (sub_pos.mpr hq)]

private theorem unitInterval_of_lowerHalf {p : ℝ} (hp : p ∈ Set.Icc 0 (1 / 2)) :
    p ∈ Set.Icc 0 1 := ⟨hp.1, hp.2.trans (by norm_num)⟩

/-- On the lower half of the probability interval, capacity is strictly decreasing. -/
theorem bscCapacity_strictAntiOn : StrictAntiOn bscCapacity (Set.Icc 0 (1 / 2)) := by
  intro p hp q hq hpq
  rw [bscCapacity_eq (unitInterval_of_lowerHalf hq), bscCapacity_eq (unitInterval_of_lowerHalf hp)]
  apply sub_lt_sub_left
  apply div_lt_div_of_pos_right _ logTwo_pos
  exact Real.binEntropy_strictMonoOn (by simpa only [one_div] using hp)
    (by simpa only [one_div] using hq) hpq

/-- Two subcritical, strictly noisy channels in series transmit strictly
less information at capacity than either stage alone. -/
theorem bscCapacity_cascade_lt_min {p q : ℝ} (hp : p ∈ Set.Ioo 0 (1 / 2))
    (hq : q ∈ Set.Ioo 0 (1 / 2)) :
    bscCapacity (cascadeNoise p q) < min (bscCapacity p) (bscCapacity q) := by
  obtain ⟨hp', hq'⟩ := max_lt_iff.mp (max_lt_cascadeNoise hp hq)
  have hr : cascadeNoise p q ∈ Set.Icc 0 (1 / 2) :=
    ⟨(hp.1.trans hp').le, (cascadeNoise_lt_half hp.2 hq.2).le⟩
  exact lt_min (bscCapacity_strictAntiOn ⟨hp.1.le, hp.2.le⟩ hr hp')
    (bscCapacity_strictAntiOn ⟨hq.1.le, hq.2.le⟩ hr hq')

/-- On the interval from zero up to one half, a noiseless stage is precisely
the exception to strict loss relative to the weaker stage. -/
theorem bscCapacity_cascade_eq_min_iff {p q : ℝ} (hp : p ∈ Set.Ico 0 (1 / 2))
    (hq : q ∈ Set.Ico 0 (1 / 2)) :
    bscCapacity (cascadeNoise p q) = min (bscCapacity p) (bscCapacity q) ↔ p = 0 ∨ q = 0 := by
  have hzero : (0 : ℝ) ∈ Set.Icc 0 (1 / 2) := by constructor <;> norm_num
  constructor
  · intro h
    by_contra! hn
    exact (bscCapacity_cascade_lt_min ⟨lt_of_le_of_ne hp.1 hn.1.symm, hp.2⟩
      ⟨lt_of_le_of_ne hq.1 hn.2.symm, hq.2⟩).ne h
  · rintro (rfl | rfl)
    · simp [cascadeNoise, min_eq_right (bscCapacity_strictAntiOn.antitoneOn
        hzero ⟨hq.1, hq.2.le⟩ hq.1)]
    · simp [cascadeNoise, min_eq_left (bscCapacity_strictAntiOn.antitoneOn
        hzero ⟨hp.1, hp.2.le⟩ hp.1)]

/-! ## Sharpness and boundary examples -/

/-- For every admissible rate the fair BSC with identity decoding realizes
the binary Fano bound exactly. -/
theorem binary_fano_sharp {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ∃ j : Source (Bool × Bool), decodingError id j.mass = p ∧
      conditionalEntropy j.mass = binaryEntropy (decodingError id j.mass) ∧
      mutualInformation j.mass = bscCapacity p := by
  refine ⟨bscLaw (Source.ofMass fairBit fairBit_isProbabilityOn) ⟨p, hp⟩, ?_⟩
  simp [decodingError, agreementMass_fair_bscJoint, conditionalEntropy_fair_bscJoint,
    mutualInformation_fair_bscJoint, bscCapacity_eq hp]

/-- With three possible inputs, a decoder can be wrong with certainty and
still leave a bit of equivocation. The alphabet-size term is necessary. -/
theorem ternary_error_one_witness :
    ∃ (j : Source (Fin 3 × Unit)) (decode : Unit → Fin 3),
      decodingError decode j.mass = 1 ∧ conditionalEntropy j.mass = 1 ∧
      binaryEntropy (decodingError decode j.mass) = 0 := by
  let f : Fin 3 → ℝ := fun x ↦ if x = 0 then 0 else 1 / 2
  let table : Fin 3 × Unit → ℝ := fun z ↦ f z.1
  have hj : IsProbabilityOn univ table := by
    constructor
    · intro z _
      exact ite_nonneg le_rfl (by norm_num)
    · norm_num [table, f, Fintype.sum_prod_type, Fin.sum_univ_succ]
  refine ⟨Source.ofMass table hj, fun _ ↦ 0, ?_⟩
  rw [Source.mass_ofMass]
  have he : decodingError (fun _ : Unit ↦ 0) table = 1 := by
    simp [decodingError, agreementMass_eq_sum, table, f]
  have hh := (binaryEntropy_eq (1 / 2)).symm.trans binaryEntropy_half
  norm_num at hh
  rw [he]
  refine ⟨rfl, ?_, by simp [binaryEntropy]⟩
  have hm (y : Unit) : secondMarginal table y = 1 := by
    norm_num [secondMarginal, table, f, Fin.sum_univ_succ]
  have ht₀ : entropyTerm 0 = 0 := by simp [entropyTerm]
  have ht₁ : entropyTerm 1 = 0 := by simp [entropyTerm]
  simp only [conditionalEntropy, entropy, Fintype.sum_prod_type, hm, ht₁]
  simp [table, f, Fin.sum_univ_succ, ht₀]
  linarith

/-- A fair flip absorbs any second stage. Even a strictly noisy second stage
can preserve the capacity of a first stage already at zero capacity. -/
theorem half_flip_absorbs {q : ℝ} (hq : q ∈ Set.Icc 0 1) :
    bscMatrix (1 / 2) * bscMatrix q = bscMatrix (1 / 2) ∧
      bscCapacity (cascadeNoise (1 / 2) q) = min (bscCapacity (1 / 2)) (bscCapacity q) := by
  have h : cascadeNoise (1 / 2) q = 1 / 2 := by unfold cascadeNoise; ring
  rw [bscMatrix_mul, h]
  have hz := (bscCapacity_eq_zero_iff (p := 1 / 2) (by constructor <;> norm_num)).2 rfl
  rw [hz, bscCapacity_eq hq, min_eq_left (sub_nonneg.mpr (binaryEntropy_le_one q))]
  exact ⟨rfl, rfl⟩

end

end DDF.Interop.FanoAndChannelCapacity
