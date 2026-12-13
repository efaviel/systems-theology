import DDF.FrontierDiscovery.QuantumThermodynamicUncertaintyRelation
import DDF.FrontierDiscovery.AlgorithmicEntropyAndMaxwellsDemonLimits
import DDF.Interop.FanoAndChannelCapacity
import DDF.DeepReality.NonEquilibriumFluctuationTheorems

/-!
# Precision under coarse observation and heat under local reset

The conditional mean of the reversal bias is an optimal observed current.
Its squared projection residual measures the loss of half the triangular discrimination.
For records of a common bit, marginal decoding errors bound the heat deposited
by separate reversible interactions with initially independent Gibbs baths.
-/

namespace DDF.FrontierDiscovery.ObservedCurrentTURAndRedundantResetHeat

noncomputable section

open Finset
open DDF.FrontierDiscovery.QuantumThermodynamicUncertaintyRelation (PathLaw)
open DDF.Foundations.InformationAndCoding
open DDF.FrontierDiscovery.AlgorithmicEntropyAndMaxwellsDemonLimits
  (entropyNats mean infoNats infoNats_nonneg infoNats_eq_bits
   memory_entropy_split memoryNoise_nonneg)
open DDF.Interop.FanoAndChannelCapacity (decodingError decodingError_eq_sum fano_inequality)
open DDF.DeepReality.NonEquilibriumFluctuationTheorems
  (gibbsMass gibbsMass_probability gibbsMass_eq_exp freeEnergy)

variable {Ω Y : Type*} [Fintype Ω]

/-- Total of a finite table on the fibre over a report value. -/
def fiberSum (r : Ω → Y) (f : Ω → ℝ) (y : Y) : ℝ := by
  classical
  exact ∑ x, if r x = y then f x else 0

private theorem fiberSum_nonneg (r : Ω → Y) {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) (y : Y) :
    0 ≤ fiberSum r f y := by
  classical
  exact sum_nonneg fun x _ ↦ ite_nonneg (hf x) le_rfl

private theorem fiber_pairing [Fintype Y] (r : Ω → Y) (f : Ω → ℝ) (h : Y → ℝ) :
    ∑ y, fiberSum r f y * h y = ∑ x, f x * h (r x) := by
  classical
  simp only [fiberSum, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

section Currents

variable (P : PathLaw Ω) (r : Ω → Y)

/-- Conditional bias under the symmetric path law, extended by zero on empty fibres. -/
def observedBias (y : Y) : ℝ :=
  fiberSum r (fun x ↦ P.weight x * P.bias x) y / fiberSum r P.weight y

/-- Squared norm of the bias accessible from the report. -/
def observedPrecision : ℝ := ∑ x, P.weight x * observedBias P r (r x) ^ 2

private theorem weight_mul_observedBias (y : Y) :
    fiberSum r P.weight y * observedBias P r y =
      fiberSum r (fun x ↦ P.weight x * P.bias x) y := by
  classical
  by_cases hy : ∃ x, r x = y
  · obtain ⟨x, hx⟩ := hy
    have hpos : 0 < fiberSum r P.weight y := by
      apply sum_pos'
      · intro z _
        exact ite_nonneg (P.weight_pos z).le le_rfl
      · exact ⟨x, mem_univ _, by simpa [hx] using P.weight_pos x⟩
    unfold observedBias
    field_simp
  · have hempty (x : Ω) : r x ≠ y := fun hx ↦ hy ⟨x, hx⟩
    simp [observedBias, fiberSum, hempty]

private theorem fiber_reverse (σ : Y ≃ Y) (commute : ∀ x, r (P.reverse x) = σ (r x))
    (f : Ω → ℝ) (y : Y) :
    fiberSum r f (σ y) = fiberSum r (fun x ↦ f (P.reverse x)) y := by
  classical
  unfold fiberSum
  rw [← P.reverse.sum_comp (fun x ↦ if r x = σ y then f x else 0)]
  simp only [commute, EmbeddingLike.apply_eq_iff_eq]

/-- Reversing a report negates its conditional bias, even on unoccupied labels. -/
theorem observedBias_odd (σ : Y ≃ Y) (commute : ∀ x, r (P.reverse x) = σ (r x)) :
    ∀ y, observedBias P r (σ y) = -observedBias P r y := by
  classical
  have hw (x : Ω) : P.weight (P.reverse x) = P.weight x := by
    simp only [PathLaw.weight, PathLaw.reversedMass, P.involutive x, add_comm]
  have hb (x : Ω) : P.weight (P.reverse x) * P.bias (P.reverse x) =
      -(P.weight x * P.bias x) := by
    simp only [P.weight_mul_bias, PathLaw.reversedMass, P.involutive x]
    ring
  intro y
  simp only [hw] at hb
  simp only [observedBias, fiber_reverse P r σ commute, hw, hb]
  rw [← neg_div]
  unfold fiberSum
  congr 1
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro x _
  split <;> simp

variable [Fintype Y]

/-- Pairing against a report observable commutes with conditional averaging. -/
theorem observedBias_pairing (J : Y → ℝ) :
    ∑ x, P.weight x * P.bias x * J (r x) =
      ∑ x, P.weight x * observedBias P r (r x) * J (r x) := by
  calc
    _ = ∑ y, fiberSum r (fun x ↦ P.weight x * P.bias x) y * J y :=
      (fiber_pairing r _ J).symm
    _ = ∑ y, fiberSum r P.weight y * (observedBias P r y * J y) := by
      simp only [← mul_assoc, weight_mul_observedBias]
    _ = _ := by simpa only [mul_assoc] using
                  fiber_pairing r P.weight (fun y ↦ observedBias P r y * J y)

/-- The best nonnegative second-moment constant over all odd report currents.
The conditional bias witnesses optimality whenever the constant is positive. -/
theorem observed_current_optimum (σ : Y ≃ Y) (commute : ∀ x, r (P.reverse x) = σ (r x)) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ J : Y → ℝ, (∀ y, J (σ y) = -J y) →
      P.mean (J ∘ r) ^ 2 ≤ C * P.second (J ∘ r)} (observedPrecision P r) := by
  have liftOdd {J : Y → ℝ} (hJ : ∀ y, J (σ y) = -J y) : P.OddCurrent (J ∘ r) :=
    fun x ↦ by simp only [Function.comp_apply, commute, hJ]
  have hnonneg : 0 ≤ observedPrecision P r :=
    sum_nonneg fun x _ ↦ mul_nonneg (P.weight_pos x).le (sq_nonneg _)
  constructor
  · refine ⟨hnonneg, ?_⟩
    intro J hJ
    rw [P.mean_as_bias (liftOdd hJ), P.second_as_even (liftOdd hJ)]
    simp only [Function.comp_apply, observedBias_pairing P r J, observedPrecision]
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro x _
      exact mul_nonneg (P.weight_pos x).le (sq_nonneg _)
    · intro x _
      exact mul_nonneg (P.weight_pos x).le (sq_nonneg _)
    · intro x _
      exact le_of_eq (by ring)
  · rintro C ⟨hC, hbound⟩
    have hg := observedBias_odd P r σ commute
    have ht := hbound (observedBias P r) hg
    rw [P.mean_as_bias (liftOdd hg), P.second_as_even (liftOdd hg)] at ht
    simp only [Function.comp_apply] at ht
    rw [observedBias_pairing P r (observedBias P r)] at ht
    simp only [mul_assoc, ← sq] at ht
    change observedPrecision P r ^ 2 ≤ C * observedPrecision P r at ht
    rcases hnonneg.eq_or_lt with hz | hpos
    · exact hz ▸ hC
    · rw [sq] at ht
      exact le_of_mul_le_mul_right ht hpos

/-- The full-path optimum minus the observed optimum is exactly the weighted
mean squared bias left unresolved within report fibres. -/
theorem observed_current_precision_loss :
    P.imbalance - observedPrecision P r =
      ∑ x, P.weight x * (P.bias x - observedBias P r (r x)) ^ 2 := by
  have hcross := observedBias_pairing P r (observedBias P r)
  have hexpand (x : Ω) : P.weight x * (P.bias x - observedBias P r (r x)) ^ 2 =
      P.weight x * P.bias x ^ 2 - 2 * (P.weight x * P.bias x * observedBias P r (r x)) +
      P.weight x * observedBias P r (r x) ^ 2 := by ring
  simp only [hexpand, sum_add_distrib, sum_sub_distrib, ← mul_sum, PathLaw.imbalance,
    observedPrecision]
  simp only [mul_assoc, ← sq] at hcross
  simp only [mul_assoc]
  linarith only [hcross]

end Currents

/-- With full path access the least constant is the path law's imbalance. -/
theorem full_current_optimum (P : PathLaw Ω) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ J : Ω → ℝ, P.OddCurrent J →
      P.mean J ^ 2 ≤ C * P.second J} P.imbalance := by
  classical
  have hg (x : Ω) : observedBias P id x = P.bias x := by
    simp [observedBias, fiberSum, (P.weight_pos x).ne']
  simpa only [observedPrecision, id_eq, hg, Function.comp_id, PathLaw.imbalance,
    PathLaw.OddCurrent] using observed_current_optimum P id P.reverse (fun _ ↦ rfl)

section Reset

variable {A : Type*} [Fintype A]

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- A Gibbs reference converts the entropy and KL of any bath law into its
mean energy above the Helmholtz free energy. -/
private theorem gibbs_entropy_identity [Nonempty A] (E : A → ℝ) {β : ℝ} (hβ : 0 < β)
    {q : A → ℝ} (hq : IsProbabilityOn univ q) :
    entropyNats q + klDivergence univ q (gibbsMass E β) * Real.log 2 =
      β * (mean q E - freeEnergy E β) := by
  have hs : SupportIncluded univ q (gibbsMass E β) := by
    intro a _ _
    rw [gibbsMass_eq_exp E hβ]
    exact Real.exp_pos _
  calc
    _ = -(∑ a, q a * Real.logb 2 (gibbsMass E β a)) * Real.log 2 := by
      rw [klDivergence_eq_crossEntropy_sub_entropy hq hs, entropyNats]
      ring
    _ = ∑ a, (β * (q a * E a) - q a * (β * freeEnergy E β)) := by
      rw [neg_mul, sum_mul, ← sum_neg_distrib]
      apply sum_congr rfl
      intro a _
      rw [gibbsMass_eq_exp E hβ, Real.logb, Real.log_exp]
      field_simp [log_two_pos.ne']
      ring
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← sum_mul, hq.2, one_mul, mean, mul_sub]

/-- Heating a bath from its Gibbs law pays for its marginal entropy gain. -/
private theorem gibbs_entropy_gain_le [Nonempty A] (E : A → ℝ) {β : ℝ} (hβ : 0 < β)
    {q : A → ℝ} (hq : IsProbabilityOn univ q) :
    entropyNats q - entropyNats (gibbsMass E β) ≤
      β * (mean q E - mean (gibbsMass E β) E) := by
  have hG := gibbsMass_probability E β
  have hpos (a : A) : 0 < gibbsMass E β a := by
    rw [gibbsMass_eq_exp E hβ]
    exact Real.exp_pos _
  have hkl := klDivergence_nonneg hq hG (fun a _ _ ↦ hpos a)
  have hself := (klDivergence_eq_zero_iff hG hG (fun a _ _ ↦ hpos a)).2 (fun _ _ ↦ rfl)
  have heq := gibbs_entropy_identity E hβ hG
  rw [hself, zero_mul, add_zero] at heq
  linarith only [gibbs_entropy_identity E hβ hq, heq, mul_nonneg hkl log_two_pos.le]

/-- A local reset permutes only the record and its own bath microstate.
The blank record is false. -/
structure LocalReset (Bath : Type*) where
  energy : Bath → ℝ
  perm : Equiv.Perm (Bool × Bath)

namespace LocalReset

variable (L : LocalReset A) (m : Bool → ℝ) (β : ℝ)

/-- Transport the initial product of the record marginal and the Gibbs law
through the actual local permutation. -/
def output : Bool × A → ℝ :=
  (fun z : Bool × A ↦ m z.1 * gibbsMass L.energy β z.2) ∘ L.perm.symm

/-- Probability of a nonblank record after the permutation. -/
def nonblank : ℝ := firstMarginal (L.output m β) true

/-- Increase in mean bath energy, positive for heat delivered to the bath. -/
def heat : ℝ := mean (secondMarginal (L.output m β)) L.energy -
  mean (gibbsMass L.energy β) L.energy

/-- Entropy conservation for the permutation and bath KL give a local
Landauer bound even when the reset leaves a random record. -/
theorem entropy_drop_le_heat [Nonempty A] (hm : IsProbabilityOn univ m) (hβ : 0 < β) :
    entropyNats m - binaryEntropy (L.nonblank m β) * Real.log 2 ≤ β * L.heat m β := by
  let G := gibbsMass L.energy β
  have hG : IsProbabilityOn univ G := gibbsMass_probability _ _
  have hin := product_isProbabilityOn hm hG
  have hout : IsProbabilityOn univ (L.output m β) := by
    refine ⟨fun z _ ↦ hin.1 (L.perm.symm z) (mem_univ _), ?_⟩
    exact (L.perm.symm.sum_comp _).trans hin.2
  have hconserve : entropyNats (L.output m β) = entropyNats m + entropyNats G := by
    simp only [entropyNats, output, entropy_relabel]
    change entropy univ (fun z : Bool × A ↦ m z.1 * G z.2) * Real.log 2 = _
    rw [← add_mul]
    congr 1
    simp only [entropy, Fintype.sum_prod_type, entropyTerm_mul, sum_add_distrib,
      ← sum_mul, ← mul_sum, hG.2, hm.2, one_mul]
  have hsub := infoNats_nonneg hout
  unfold infoNats at hsub
  rw [hconserve] at hsub
  have hbit : entropyNats (firstMarginal (L.output m β)) =
      binaryEntropy (L.nonblank m β) * Real.log 2 := by
    rw [entropyNats, entropy_bool_eq (firstMarginal_isProbabilityOn hout).2, nonblank]
  rw [hbit] at hsub
  exact (show entropyNats m - binaryEntropy (L.nonblank m β) * Real.log 2 ≤
    entropyNats (secondMarginal (L.output m β)) - entropyNats G by linarith only [hsub]).trans
      (gibbs_entropy_gain_le _ hβ (secondMarginal_isProbabilityOn hout))

end LocalReset

variable {k : ℕ}

/-- Joint table of the source bit and one coordinate of an arbitrary record vector. -/
def reportPair (p : Bool × (Fin k → Bool) → ℝ) (i : Fin k) (z : Bool × Bool) : ℝ :=
  fiberSum (fun v : Fin k → Bool ↦ v i) (fun v ↦ p (z.1, v)) z.2

private theorem reportPair_first (p : Bool × (Fin k → Bool) → ℝ) (i : Fin k) :
    firstMarginal (reportPair p i) = firstMarginal p := by
  funext b
  simpa only [firstMarginal, reportPair, mul_one] using
    fiber_pairing (fun v : Fin k → Bool ↦ v i) (fun v ↦ p (b, v)) (fun _ ↦ 1)

private theorem reportPair_probability {p : Bool × (Fin k → Bool) → ℝ}
    (hp : IsProbabilityOn univ p) (i : Fin k) : IsProbabilityOn univ (reportPair p i) := by
  refine ⟨fun z _ ↦ fiberSum_nonneg _ (fun v ↦ hp.1 (z.1, v) (mem_univ _)) z.2, ?_⟩
  rw [Fintype.sum_prod_type]
  change ∑ b, firstMarginal (reportPair p i) b = 1
  rw [reportPair_first]
  exact (firstMarginal_isProbabilityOn hp).2

/-- Probability that coordinate i disagrees with the common source bit. -/
def reportError (p : Bool × (Fin k → Bool) → ℝ) (i : Fin k) : ℝ :=
  decodingError id (reportPair p i)

/-- The decoding error is the mass of the disagreement event in the original joint law. -/
theorem reportError_eq_sum {p : Bool × (Fin k → Bool) → ℝ}
    (hp : IsProbabilityOn univ p) (i : Fin k) :
    reportError p i = ∑ z, if z.2 i = z.1 then 0 else p z := by
  rw [reportError, decodingError_eq_sum id (reportPair_probability hp i),
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro b _
  simpa [reportPair, mul_ite] using fiber_pairing (fun v : Fin k → Bool ↦ v i)
    (fun v ↦ p (b, v)) (fun s ↦ if s = b then 0 else 1)

/-- Initial marginal supplied to the local reset at coordinate i. -/
def recordMass (p : Bool × (Fin k → Bool) → ℝ) (i : Fin k) : Bool → ℝ :=
  secondMarginal (reportPair p i)

private theorem fano_record_entropy {j : Bool × Bool → ℝ} (hj : IsProbabilityOn univ j)
    (hfair : firstMarginal j = fairBit) :
    (1 - binaryEntropy (decodingError id j)) * Real.log 2 ≤ entropyNats (secondMarginal j) := by
  have hF : conditionalEntropy j ≤ binaryEntropy (decodingError id j) := by
    simpa using fano_inequality id hj (by decide)
  have hI : infoNats j = (1 - conditionalEntropy j) * Real.log 2 := by
    rw [infoNats_eq_bits, mutualInformation, hfair, entropy_fairBit]
  rw [memory_entropy_split hj, hI]
  linarith only [mul_le_mul_of_nonneg_right (sub_le_sub_left hF 1) log_two_pos.le,
    memoryNoise_nonneg hj]

/-- Separate local resets of arbitrarily correlated estimates of one fair bit.
Each bath starts in its own Gibbs law independently of the records. -/
theorem local_reset_heat_of_redundant_reports {p : Bool × (Fin k → Bool) → ℝ}
    (hp : IsProbabilityOn univ p) (hfair : firstMarginal p = fairBit)
    {Bath : Fin k → Type*} [∀ i, Fintype (Bath i)] [∀ i, Nonempty (Bath i)]
    (L : ∀ i, LocalReset (Bath i)) {β : ℝ} (hβ : 0 < β) :
    Real.log 2 * (∑ i, (1 - binaryEntropy (reportError p i) -
      binaryEntropy ((L i).nonblank (recordMass p i) β))) ≤
      β * ∑ i, (L i).heat (recordMass p i) β := by
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro i _
  have hj := reportPair_probability hp i
  have hF := fano_record_entropy hj ((reportPair_first p i).trans hfair)
  have hQ := (L i).entropy_drop_le_heat (recordMass p i) β (secondMarginal_isProbabilityOn hj) hβ
  change (1 - binaryEntropy (reportError p i)) * Real.log 2 ≤ entropyNats (recordMass p i) at hF
  linarith only [hF, hQ]

end Reset

end

end DDF.FrontierDiscovery.ObservedCurrentTURAndRedundantResetHeat
