import DDF.Physics.ThermodynamicsEntropyAndArrowOfTime
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Finite feedback, extracted work and memory erasure

A joint table records a system state and a memory outcome. All logarithms in
the thermodynamic formulas are natural. Work input uses the free-energy
increase, while extracted work uses the free-energy drop. Reversing both signs
preserves the integral fluctuation identity.

The exponential moment is the physical input. The finite model yields an
exact formula for the loss in mean work, even with forbidden outcomes.
A complete reset of a degenerate memory without side information adds a
second entropy balance. Heat delivered to the bath is then the reset cost.
-/

namespace DDF.FrontierDiscovery.AlgorithmicEntropyAndMaxwellsDemonLimits

open Finset
open DDF.Foundations.InformationAndCoding

noncomputable section

variable {Ω X M : Type*}

private theorem ln_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- Shannon entropy in nats, using the finite entropy in bits as a base. -/
def entropyNats [Fintype Ω] (p : Ω → ℝ) : ℝ :=
  entropy univ p * Real.log 2

/-- Expectation with respect to a finite table. -/
def mean [Fintype Ω] (p f : Ω → ℝ) : ℝ := ∑ z, p z * f z

private theorem mean_const [Fintype Ω] {p : Ω → ℝ} (hp : IsProbabilityOn univ p)
    (c : ℝ) : mean p (fun _ ↦ c) = c := by
  rw [mean, ← Finset.sum_mul, hp.2, one_mul]

private theorem mean_congr_support [Fintype Ω] {p f g : Ω → ℝ}
    (h : ∀ z, p z ≠ 0 → f z = g z) : mean p f = mean p g := by
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : p z = 0
  · simp [hz]
  · rw [h z hz]

section Feedback

variable [Fintype X] [Fintype M]

/-- Log likelihood ratio between the joint law and its independent coupling.
Only positive joint masses enter an expectation. -/
def pointInfo (p : X × M → ℝ) (z : X × M) : ℝ :=
  Real.log (p z / (firstMarginal p z.1 * secondMarginal p z.2))

/-- The entropy definition uses the same natural-log units as the work budget. -/
def infoNats (p : X × M → ℝ) : ℝ :=
  entropyNats (firstMarginal p) + entropyNats (secondMarginal p) - entropyNats p

variable {p : X × M → ℝ}

theorem infoNats_eq_bits (p : X × M → ℝ) :
    infoNats p = mutualInformation p * Real.log 2 := by
  unfold infoNats entropyNats mutualInformation conditionalEntropy
  ring

theorem mean_pointInfo (hp : IsProbabilityOn univ p) :
    mean p (pointInfo p) = infoNats p := by
  rw [infoNats_eq_bits, mutualInformation_eq_kl hp, klDivergence,
    div_mul_cancel₀ _ ln_two_pos.ne']
  rfl

theorem infoNats_nonneg (hp : IsProbabilityOn univ p) : 0 ≤ infoNats p := by
  rw [infoNats_eq_bits]
  exact mul_nonneg (mutualInformation_nonneg hp) ln_two_pos.le

theorem infoNats_eq_zero_iff (hp : IsProbabilityOn univ p) :
    infoNats p = 0 ↔ ∀ z, p z = firstMarginal p z.1 * secondMarginal p z.2 := by
  simpa [infoNats_eq_bits, ln_two_pos.ne'] using mutualInformation_eq_zero_iff hp

/-- Exponent for extracted work and the available free-energy drop. -/
def excess (p : X × M → ℝ) (β drop : ℝ) (work : X × M → ℝ) (z : X × M) : ℝ :=
  β * (work z - drop) - pointInfo p z

/-- Finite integral fluctuation relation in the extraction convention. -/
def ExtractionRelation (p : X × M → ℝ) (β drop : ℝ) (work : X × M → ℝ) : Prop :=
  mean p (fun z ↦ Real.exp (excess p β drop work z)) = 1

/-- The Sagawa-Ueda exponential identity with work supplied to the system. -/
def InputRelation (p : X × M → ℝ) (β increase : ℝ) (input : X × M → ℝ) : Prop :=
  mean p (fun z ↦ Real.exp (-β * (input z - increase) - pointInfo p z)) = 1

theorem input_iff_extraction (p : X × M → ℝ) (β increase : ℝ) (input : X × M → ℝ) :
    InputRelation p β increase input ↔ ExtractionRelation p β (-increase) (fun z ↦ -input z) := by
  unfold InputRelation ExtractionRelation excess
  simp only [neg_sub_neg, neg_mul, mul_sub]

variable {β drop : ℝ} {work : X × M → ℝ}

theorem mean_excess (hp : IsProbabilityOn univ p) :
    mean p (excess p β drop work) = β * (mean p work - drop) - infoNats p := by
  rw [← mean_pointInfo hp]
  unfold mean excess
  simp only [mul_sub, Finset.sum_sub_distrib]
  simp_rw [show ∀ z, p z * (β * work z) = β * (p z * work z) by intro z; ring]
  rw [← Finset.mul_sum, ← Finset.sum_mul, hp.2, one_mul]

/-- Jensen's inequality for the exponential moment bounds the mean exponent. -/
theorem sagawa_ueda_work_bound (hp : IsProbabilityOn univ p)
    (h : ExtractionRelation p β drop work) :
    β * (mean p work - drop) ≤ infoNats p := by
  have hj := convexOn_exp.map_sum_le hp.1 hp.2
    (fun z _ ↦ Set.mem_univ (excess p β drop work z))
  change Real.exp (mean p (excess p β drop work)) ≤
    mean p (fun z ↦ Real.exp (excess p β drop work z)) at hj
  rw [h, ← Real.exp_zero, Real.exp_le_exp, mean_excess hp] at hj
  exact sub_nonpos.mp hj

/-- In energy units each bit increases the work ceiling by k_B T ln 2. -/
theorem work_bound_in_bits (hp : IsProbabilityOn univ p) {kB T : ℝ}
    (hk : 0 < kB) (hT : 0 < T)
    (h : ExtractionRelation p (kB * T)⁻¹ drop work) :
    mean p work ≤ drop + (kB * T * Real.log 2) * mutualInformation p := by
  have hb := sagawa_ueda_work_bound hp h
  rw [infoNats_eq_bits, ← div_eq_inv_mul, div_le_iff₀ (mul_pos hk hT)] at hb
  linarith only [hb]

/-- In the original work-input convention Jensen gives a lower bound. -/
theorem sagawa_ueda_input_bound (hp : IsProbabilityOn univ p) {increase : ℝ}
    {input : X × M → ℝ} (h : InputRelation p β increase input) :
    -infoNats p ≤ β * (mean p input - increase) := by
  have h' := sagawa_ueda_work_bound hp ((input_iff_extraction ..).mp h)
  have hn : mean p (fun z ↦ -input z) = -mean p input := by simp [mean, Finset.sum_neg_distrib]
  rw [hn] at h'
  linarith

/-- Strict Jensen characterizes reversible feedback at each occupied atom.
Values assigned to impossible outcomes are free. -/
theorem work_bound_eq_iff (hp : IsProbabilityOn univ p) (h : ExtractionRelation p β drop work) :
    β * (mean p work - drop) = infoNats p ↔
      ∀ z, 0 < p z → β * (work z - drop) = pointInfo p z := by
  constructor
  · intro he z hz
    have hm : mean p (excess p β drop work) = 0 := by rw [mean_excess hp, he, sub_self]
    have hj := strictConvexOn_exp.map_sum_eq_iff' hp.1 hp.2
      (fun t _ ↦ Set.mem_univ (excess p β drop work t))
    have heq : Real.exp (mean p (excess p β drop work)) =
        mean p (fun t ↦ Real.exp (excess p β drop work t)) := by rw [hm, Real.exp_zero, h]
    have hatom := hj.mp heq z (mem_univ _) hz.ne'
    change excess p β drop work z = mean p (excess p β drop work) at hatom
    rw [hm] at hatom
    exact sub_eq_zero.mp hatom
  · intro ha
    have hm : mean p (excess p β drop work) = mean p (fun _ ↦ 0) :=
      mean_congr_support fun z hz ↦
        sub_eq_zero.mpr (ha z (lt_of_le_of_ne (hp.1 _ (mem_univ _)) hz.symm))
    rw [mean_excess hp, mean_const hp] at hm
    exact sub_eq_zero.mp hm

/-- The fluctuation identity normalizes the exponentially tilted joint law. -/
def tiltedLaw (p : X × M → ℝ) (β drop : ℝ) (work : X × M → ℝ) (z : X × M) : ℝ :=
  p z * Real.exp (excess p β drop work z)

theorem tiltedLaw_probability (hp : IsProbabilityOn univ p) (h : ExtractionRelation p β drop work) :
    IsProbabilityOn univ (tiltedLaw p β drop work) :=
  ⟨fun z hz ↦ mul_nonneg (hp.1 z hz) (Real.exp_pos _).le, h⟩

/-- Relative entropy in nats with normalization and absolute continuity certified. -/
def tiltedKLNats (hp : IsProbabilityOn univ p) (h : ExtractionRelation p β drop work) : ℝ :=
  (finiteKL hp (tiltedLaw_probability hp h) (fun _ _ hz ↦ mul_pos hz (Real.exp_pos _)) : ℝ) *
    Real.log 2

/-- Dimensionless foregone work equals the relative entropy from the observed
law to its exponential tilt. The logarithm is evaluated only on common support. -/
theorem feedback_gap_eq_kl (hp : IsProbabilityOn univ p) (h : ExtractionRelation p β drop work) :
    infoNats p - β * (mean p work - drop) = tiltedKLNats hp h := by
  change _ = klDivergence univ p (tiltedLaw p β drop work) * Real.log 2
  rw [klDivergence, div_mul_cancel₀ _ ln_two_pos.ne',
    ← neg_sub, ← mean_excess hp,
    mean, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : p z = 0
  · simp [hz]
  · have hr : p z / tiltedLaw p β drop work z = (Real.exp (excess p β drop work z))⁻¹ := by
      unfold tiltedLaw
      field_simp
    rw [hr, Real.log_inv, Real.log_exp, mul_neg]

/-- A trajectory-level optimizer in the class specified by the exponential identity. -/
def reversibleWork (p : X × M → ℝ) (β drop : ℝ) (z : X × M) : ℝ :=
  drop + pointInfo p z / β

theorem reversible_attains (hp : IsProbabilityOn univ p) (hβ : 0 < β) (drop : ℝ) :
    ExtractionRelation p β drop (reversibleWork p β drop) ∧
      mean p (reversibleWork p β drop) = drop + infoNats p / β := by
  have ha (z : X × M) : β * (reversibleWork p β drop z - drop) = pointInfo p z := by
    simp only [reversibleWork, add_sub_cancel_left]
    field_simp
  have h : ExtractionRelation p β drop (reversibleWork p β drop) := by
    simpa [ExtractionRelation, excess, ha] using mean_const hp (1 : ℝ)
  refine ⟨h, ?_⟩
  have he := (work_bound_eq_iff hp h).mpr fun z _ ↦ ha z
  exact eq_add_of_sub_eq' ((eq_div_iff hβ.ne').mpr (by linarith only [he]))

/-- The available information fixes an actual maximum over all work tables
satisfying the integral relation. -/
theorem greatest_mean_work (hp : IsProbabilityOn univ p) (hβ : 0 < β) (drop : ℝ) :
    IsGreatest {v : ℝ | ∃ w, ExtractionRelation p β drop w ∧ mean p w = v}
      (drop + infoNats p / β) := by
  obtain ⟨hr, he⟩ := reversible_attains hp hβ drop
  refine ⟨⟨_, hr, he⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have hb := sagawa_ueda_work_bound hp hw
  have hu : mean p w - drop ≤ infoNats p / β :=
    (le_div_iff₀ hβ).mpr (by linarith only [hb])
  linarith

end Feedback

section Erasure

variable [Fintype X] [Fintype M] {p : X × M → ℝ}

/-- Conditional memory entropy H(M|X), as an average of posterior entropies. -/
def memoryNoise (p : X × M → ℝ) : ℝ :=
  posteriorEntropy (p ∘ Prod.swap) * Real.log 2

private theorem swap_probability (hp : IsProbabilityOn univ p) :
    IsProbabilityOn univ (p ∘ Prod.swap) := by
  refine ⟨fun z _ ↦ hp.1 _ (mem_univ _), ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simpa [Fintype.sum_prod_type] using hp.2

theorem memoryNoise_nonneg (hp : IsProbabilityOn univ p) : 0 ≤ memoryNoise p := by
  have hs := swap_probability hp
  apply mul_nonneg _ ln_two_pos.le
  apply Finset.sum_nonneg
  intro x _
  obtain hx | hx := ((secondMarginal_isProbabilityOn hs).1 x (mem_univ _)).eq_or_lt
  · rw [← hx, zero_mul]
  · exact mul_nonneg hx.le (entropy_nonneg (posteriorMass_isProbabilityOn hs hx))

/-- Only the correlated part of the memory entropy finances mean work. -/
theorem memory_entropy_split (hp : IsProbabilityOn univ p) :
    entropyNats (secondMarginal p) = infoNats p + memoryNoise p := by
  rw [memoryNoise, posteriorEntropy_eq_conditionalEntropy (swap_probability hp),
    infoNats_eq_bits, ← mutualInformation_swap p, mutualInformation]
  change _ = (entropy univ (secondMarginal p) - conditionalEntropy (p ∘ Prod.swap)) *
    Real.log 2 + conditionalEntropy (p ∘ Prod.swap) * Real.log 2
  unfold entropyNats
  ring

/-- Ideal isothermal entropy production, in units of k_B, for an unconditional
reset to a specified pure state. The memory has degenerate logical energies. -/
def resetProduction [DecidableEq M] (memory : M → ℝ) (blank : M) (β cost : ℝ) : ℝ :=
  entropyNats (fun m ↦ if m = blank then 1 else 0) - entropyNats memory + β * cost

theorem resetProduction_eq [DecidableEq M] (memory : M → ℝ) (blank : M) (β cost : ℝ) :
    resetProduction memory blank β cost = β * cost - entropyNats memory := by
  unfold resetProduction
  rw [entropyNats, entropy_pointMass univ blank]
  ring

theorem landauer_reset_iff [DecidableEq M] (memory : M → ℝ) (blank : M) (β cost : ℝ) :
    0 ≤ resetProduction memory blank β cost ↔ entropyNats memory ≤ β * cost := by
  rw [resetProduction_eq, sub_nonneg]

variable [DecidableEq M] {β drop cost : ℝ} {work : X × M → ℝ} {blank : M}

theorem information_le_reset_cost (hp : IsProbabilityOn univ p)
    (hr : 0 ≤ resetProduction (secondMarginal p) blank β cost) :
    infoNats p ≤ β * cost := by
  have h := (landauer_reset_iff ..).mp hr
  linarith [memory_entropy_split hp, memoryNoise_nonneg hp]

/-- The dimensionless cycle deficit is the sum of feedback relative entropy,
conditional memory entropy and excess reset heat. -/
theorem cycle_deficit_identity (hp : IsProbabilityOn univ p) (h : ExtractionRelation p β drop work)
    (blank : M) (cost : ℝ) :
    β * (drop - (mean p work - cost)) = tiltedKLNats hp h + memoryNoise p +
      resetProduction (secondMarginal p) blank β cost := by
  rw [← feedback_gap_eq_kl hp h, resetProduction_eq, memory_entropy_split hp]
  ring

/-- Even with reversible feedback and reset, readout noise costs H(M|X)/β. -/
theorem net_work_bound (hp : IsProbabilityOn univ p) (h : ExtractionRelation p β drop work)
    (hβ : 0 < β) (hr : 0 ≤ resetProduction (secondMarginal p) blank β cost) :
    mean p work - cost ≤ drop - memoryNoise p / β := by
  have hf := sagawa_ueda_work_bound hp h
  have hc := (landauer_reset_iff ..).mp hr
  have hd : memoryNoise p / β ≤ drop - (mean p work - cost) :=
    (div_le_iff₀ hβ).mpr (by linarith [memory_entropy_split hp])
  linarith

theorem net_second_law (hp : IsProbabilityOn univ p) (h : ExtractionRelation p β drop work)
    (hβ : 0 < β) (hr : 0 ≤ resetProduction (secondMarginal p) blank β cost) :
    mean p work - cost ≤ drop := by
  have hn := net_work_bound hp h hβ hr
  linarith [div_nonneg (memoryNoise_nonneg hp) hβ.le]

/-- A reversible whole cycle simultaneously exhausts the feedback budget,
has no conditional memory entropy, and produces no entropy during reset. -/
theorem net_eq_drop_iff (hp : IsProbabilityOn univ p) (h : ExtractionRelation p β drop work)
    (hβ : 0 < β) (hr : 0 ≤ resetProduction (secondMarginal p) blank β cost) :
    mean p work - cost = drop ↔
      (∀ z, 0 < p z → β * (work z - drop) = pointInfo p z) ∧
      memoryNoise p = 0 ∧ resetProduction (secondMarginal p) blank β cost = 0 := by
  have hd := cycle_deficit_identity hp h blank cost
  rw [← feedback_gap_eq_kl hp h] at hd
  constructor
  · intro he
    rw [he, sub_self, mul_zero] at hd
    have hw := sagawa_ueda_work_bound hp h
    have hn := memoryNoise_nonneg hp
    exact ⟨(work_bound_eq_iff hp h).mp (by linarith), by linarith, by linarith⟩
  · rintro ⟨ha, hn, hc⟩
    rw [(work_bound_eq_iff hp h).mpr ha, sub_self, hn, hc] at hd
    have hz : β * (drop - (mean p work - cost)) = 0 := by simpa using hd
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hβ.ne')).symm

/-- The stronger cycle ceiling is attained for every finite table in this model. -/
theorem greatest_net_work (hp : IsProbabilityOn univ p) (hβ : 0 < β) (drop : ℝ) (blank : M) :
    IsGreatest {v : ℝ | ∃ w c, ExtractionRelation p β drop w ∧
      0 ≤ resetProduction (secondMarginal p) blank β c ∧ mean p w - c = v}
      (drop - memoryNoise p / β) := by
  obtain ⟨hw, hm⟩ := reversible_attains hp hβ drop
  constructor
  · refine ⟨_, entropyNats (secondMarginal p) / β, hw, (landauer_reset_iff ..).mpr ?_, ?_⟩
    · apply le_of_eq
      field_simp
    · rw [hm, memory_entropy_split hp]
      ring
  · rintro _ ⟨w, c, hw', hc, rfl⟩
    exact net_work_bound hp hw' hβ hc

end Erasure

section Szilard

/-- Perfect observation of a fair molecule side. Exactly two atoms have mass. -/
def szilardLaw : Bool × Bool → ℝ := bscJoint fairBit 0

theorem szilard_probability : IsProbabilityOn univ szilardLaw :=
  bscJoint_isProbabilityOn fairBit_isProbabilityOn (by constructor <;> norm_num)

theorem szilard_information : infoNats szilardLaw = Real.log 2 := by
  simp [szilardLaw, infoNats_eq_bits, mutualInformation_fair_bscJoint, binaryEntropy]

private theorem szilard_pointInfo (z : Bool × Bool) (hz : szilardLaw z ≠ 0) :
    pointInfo szilardLaw z = Real.log 2 := by
  unfold pointInfo szilardLaw
  rw [firstMarginal_bscJoint, secondMarginal_fair_bscJoint]
  obtain ⟨x, m⟩ := z
  cases x <;> cases m <;> norm_num [szilardLaw, bscJoint, channelJoint, bscRow, fairBit] at *

/-- A single isothermal expansion yields the same positive work on both
occupied trajectories. At the reversible erasure cost the net cycle work is zero. -/
theorem szilard_engine_saturates {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) (blank : Bool) :
    let β := (kB * T)⁻¹
    let q := kB * T * Real.log 2
    let w := fun _ : Bool × Bool ↦ q
    ExtractionRelation szilardLaw β 0 w ∧
      β * (mean szilardLaw w - 0) = infoNats szilardLaw ∧
      0 < q ∧ resetProduction (secondMarginal szilardLaw) blank β q = 0 ∧
      mean szilardLaw w - q = 0 := by
  dsimp only
  have hscale : (kB * T)⁻¹ * (kB * T * Real.log 2) = Real.log 2 := by
    rw [← mul_assoc, inv_mul_cancel₀ (mul_pos hk hT).ne', one_mul]
  have hexp (z : Bool × Bool) (hz : szilardLaw z ≠ 0) :
      Real.exp (excess szilardLaw (kB * T)⁻¹ 0 (fun _ ↦ kB * T * Real.log 2) z) = 1 := by
    rw [excess, sub_zero, hscale, szilard_pointInfo z hz, sub_self, Real.exp_zero]
  refine ⟨(mean_congr_support hexp).trans (mean_const szilard_probability 1), ?_,
    mul_pos (mul_pos hk hT) ln_two_pos, ?_, ?_⟩
  · rw [mean_const szilard_probability, sub_zero, hscale, szilard_information]
  · rw [resetProduction_eq, hscale, szilardLaw, secondMarginal_fair_bscJoint,
      entropyNats, entropy_fairBit, one_mul, sub_self]
  · rw [mean_const szilard_probability, sub_self]

/-- Isothermal piston work for a compartment initially occupying half the box.
The reported side receives final volume fraction 1 - ε, the other side ε.
At a null outcome the value of the totalized logarithm has zero weight. -/
def pistonWork (β ε : ℝ) (z : Bool × Bool) : ℝ :=
  Real.log ((if z.1 = z.2 then 1 - ε else ε) / (1 / 2)) / β

/-- The geometric log-volume ratio realizes the likelihood-ratio optimizer.
This also treats the perfectly correlated and anticorrelated endpoints. -/
theorem noisy_piston_attains {ε β : ℝ} (hε : ε ∈ Set.Icc 0 1) (hβ : 0 < β) :
    let p := bscJoint fairBit ε
    ExtractionRelation p β 0 (pistonWork β ε) ∧
      mean p (pistonWork β ε) = (Real.log 2 - Real.binEntropy ε) / β := by
  have hw : pistonWork β ε = reversibleWork (bscJoint fairBit ε) β 0 := by
    funext z
    simp only [pistonWork, reversibleWork, zero_add, pointInfo, firstMarginal_bscJoint,
      secondMarginal_fair_bscJoint, bscJoint, channelJoint, bscRow, fairBit]
    congr 2
    ring
  have hp := bscJoint_isProbabilityOn fairBit_isProbabilityOn hε
  obtain ⟨hr, hm⟩ := reversible_attains hp hβ 0
  rw [infoNats_eq_bits, mutualInformation_fair_bscJoint, binaryEntropy, sub_mul,
    one_mul, div_mul_cancel₀ _ ln_two_pos.ne', zero_add] at hm
  exact hw.symm ▸ And.intro hr hm

/-- For a noisy binary readout the exact best net work in a cycle is the
negative binary entropy of the flip rate divided by inverse temperature. -/
theorem noisy_szilard_capacity {ε β : ℝ} (hε : ε ∈ Set.Icc 0 1) (hβ : 0 < β) (blank : Bool) :
    let p := bscJoint fairBit ε
    IsGreatest {v : ℝ | ∃ w c, ExtractionRelation p β 0 w ∧
      0 ≤ resetProduction (secondMarginal p) blank β c ∧ mean p w - c = v}
      (-(Real.binEntropy ε) / β) := by
  have hp := bscJoint_isProbabilityOn fairBit_isProbabilityOn hε
  have split := memory_entropy_split hp
  rw [secondMarginal_fair_bscJoint, entropyNats, entropy_fairBit, one_mul,
    infoNats_eq_bits, mutualInformation_fair_bscJoint, binaryEntropy, sub_mul, one_mul,
    div_mul_cancel₀ _ ln_two_pos.ne'] at split
  have hm : memoryNoise (bscJoint fairBit ε) = Real.binEntropy ε := by linarith
  simpa [hm, neg_div] using greatest_net_work hp hβ 0 blank

end Szilard

section SignCounterexample

/-- A fair system bit and a memory with a single possible readout. -/
def blindLaw (_ : Bool × Unit) : ℝ := 1 / 2

theorem blind_probability : IsProbabilityOn univ blindLaw := by
  constructor <;> norm_num [blindLaw, Fintype.sum_prod_type, Fintype.sum_bool]

private theorem blind_pointInfo (z : Bool × Unit) : pointInfo blindLaw z = 0 := by
  norm_num [pointInfo, blindLaw, firstMarginal, secondMarginal, Fintype.sum_bool]

theorem blind_information : infoNats blindLaw = 0 := by
  rw [← mean_pointInfo blind_probability]
  simp [mean, blind_pointInfo]

/-- No finite upper bound on mean input work follows from the negative-sign
identity, even at unit inverse temperature, zero free-energy change and zero
information. The less costly branch balances the exponential moment exactly. -/
theorem unbounded_input_at_zero_information (limit : ℝ) :
    infoNats blindLaw = 0 ∧ ∃ w : Bool × Unit → ℝ,
      InputRelation blindLaw 1 0 w ∧ limit < mean blindLaw w := by
  let t := 2 * |limit| + Real.log 2
  have ht : 0 ≤ t := by dsimp [t]; linarith [abs_nonneg limit, ln_two_pos]
  have hex : Real.exp (-t) ≤ 1 := by simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr ht)
  have hpos : 0 < 2 - Real.exp (-t) := by linarith
  have hlog : Real.log (2 - Real.exp (-t)) < Real.log 2 :=
    Real.log_lt_log hpos (by linarith [Real.exp_pos (-t)])
  let w (z : Bool × Unit) := if z.1 then t else -Real.log (2 - Real.exp (-t))
  refine ⟨blind_information, w, ?_, ?_⟩
  · simp only [InputRelation, mean, blind_pointInfo, sub_zero, neg_one_mul,
      Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique, blindLaw, w,
      Bool.false_eq_true, ite_false, ite_true, neg_neg, Real.exp_log hpos]
    ring
  · simp only [mean, blindLaw, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique,
      w, Bool.false_eq_true, ite_false, ite_true]
    dsimp [t] at *
    linarith [le_abs_self limit]

end SignCounterexample

end
end DDF.FrontierDiscovery.AlgorithmicEntropyAndMaxwellsDemonLimits
