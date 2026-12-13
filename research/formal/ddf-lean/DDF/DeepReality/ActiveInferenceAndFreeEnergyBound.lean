import DDF.Foundations.InformationAndCoding

/-!
# Variational free energy and the evidence lower bound

At a fixed observation, `joint s` is the joint mass of hidden state `s` and
that observation. Its sum is the evidence. Normalizing this slice gives the
Bayesian posterior. All logarithmic quantities in this module are in nats.

The free energy and the ELBO are defined by finite sums. The gap in either
bound is the forward KL divergence from the recognition law to the posterior.
The proofs allow zero masses when the joint slice covers the recognition
law's support. A binary channel and two countermodels exhibit the roles of
conditioning, normalization, and support.
-/

namespace DDF.DeepReality.ActiveInferenceAndFreeEnergyBound

open Finset
open DDF.Foundations.InformationAndCoding

noncomputable section

variable {S O : Type*} [Fintype S]

/-- Probability of the observed outcome, obtained by summing out the hidden state. -/
def evidence (joint : S → ℝ) : ℝ := ∑ s, joint s

/-- Conditional hidden-state mass at the observed outcome. -/
def posterior (joint : S → ℝ) (s : S) : ℝ := joint s / evidence joint

/-- Directed relative entropy in natural logarithmic units. -/
def klNats (q r : S → ℝ) : ℝ := ∑ s, q s * Real.log (q s / r s)

/-- Variational free energy for belief `q` at a fixed observation. -/
def freeEnergy (q joint : S → ℝ) : ℝ := ∑ s, q s * Real.log (q s / joint s)

/-- The evidence lower bound as expected log joint mass minus expected log belief. -/
def elbo (q joint : S → ℝ) : ℝ := ∑ s, q s * (Real.log (joint s) - Real.log (q s))

section Gibbs

variable {q r : S → ℝ}

/-- A bit of relative entropy is `log 2` nats. -/
theorem klNats_eq_bits_mul_log_two (q r : S → ℝ) :
    klNats q r = klDivergence univ q r * Real.log 2 := by
  unfold klNats klDivergence
  rw [div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

/-- Gibbs' inequality in nats for normalized laws with compatible supports. -/
theorem klNats_nonneg (hq : IsProbabilityOn univ q) (hr : IsProbabilityOn univ r)
    (hs : SupportIncluded univ q r) : 0 ≤ klNats q r := by
  rw [klNats_eq_bits_mul_log_two]
  exact mul_nonneg (klDivergence_nonneg hq hr hs) (Real.log_nonneg (by norm_num))

/-- The equality case in Gibbs' inequality identifies the two laws as functions. -/
theorem klNats_eq_zero_iff (hq : IsProbabilityOn univ q) (hr : IsProbabilityOn univ r)
    (hs : SupportIncluded univ q r) : klNats q r = 0 ↔ q = r := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [klNats_eq_bits_mul_log_two, mul_eq_zero, or_iff_left hlog.ne',
    klDivergence_eq_zero_iff hq hr hs]
  simp [funext_iff]

end Gibbs

section FixedObservation

variable {q joint : S → ℝ}

theorem posterior_isProbabilityOn (hj : ∀ s, 0 ≤ joint s) (hz : 0 < evidence joint) :
    IsProbabilityOn univ (posterior joint) := by
  refine ⟨fun s _ ↦ div_nonneg (hj s) hz.le, ?_⟩
  simp only [posterior, ← sum_div]
  exact div_self hz.ne'

theorem support_posterior (hs : SupportIncluded univ q joint) (hz : 0 < evidence joint) :
    SupportIncluded univ q (posterior joint) :=
  fun s h hq ↦ div_pos (hs s h hq) hz

/-- Before normalization, the coefficient of log evidence is the total belief mass.
An atom of zero belief contributes zero to both sides. -/
theorem freeEnergy_decomposition_of_mass
    (hs : ∀ s, q s ≠ 0 → joint s ≠ 0) (hz : evidence joint ≠ 0) :
    freeEnergy q joint = klNats q (posterior joint) - (∑ s, q s) * Real.log (evidence joint) := by
  unfold freeEnergy klNats
  rw [sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  by_cases hq : q s = 0
  · simp [hq]
  · have hj := hs s hq
    rw [posterior, Real.log_div hq hj, Real.log_div hq (div_ne_zero hj hz),
      Real.log_div hj hz]
    ring

/-- Exact variational decomposition for any supported probability belief. -/
theorem freeEnergy_decomposition (hq : IsProbabilityOn univ q)
    (hs : SupportIncluded univ q joint) (hz : 0 < evidence joint) :
    freeEnergy q joint = klNats q (posterior joint) - Real.log (evidence joint) := by
  have h := freeEnergy_decomposition_of_mass
    (fun s hn ↦ (hs s (mem_univ s) (lt_of_le_of_ne (hq.1 s (mem_univ s)) hn.symm)).ne') hz.ne'
  simpa only [hq.2, one_mul] using h

/-- Variational free energy bounds the surprisal of the observed outcome from above. -/
theorem surprisal_le_freeEnergy (hq : IsProbabilityOn univ q) (hj : ∀ s, 0 ≤ joint s)
    (hs : SupportIncluded univ q joint) (hz : 0 < evidence joint) :
    -Real.log (evidence joint) ≤ freeEnergy q joint := by
  rw [freeEnergy_decomposition hq hs hz]
  linarith [klNats_nonneg hq (posterior_isProbabilityOn hj hz) (support_posterior hs hz)]

/-- The bound is attained exactly by Bayesian conditioning. -/
theorem freeEnergy_eq_surprisal_iff (hq : IsProbabilityOn univ q) (hj : ∀ s, 0 ≤ joint s)
    (hs : SupportIncluded univ q joint) (hz : 0 < evidence joint) :
    freeEnergy q joint = -Real.log (evidence joint) ↔ q = posterior joint := by
  rw [freeEnergy_decomposition hq hs hz, ← klNats_eq_zero_iff hq
    (posterior_isProbabilityOn hj hz) (support_posterior hs hz)]
  constructor <;> intro h <;> linarith

/-- The independent expected-log expression for the ELBO is the negative free energy. -/
theorem elbo_eq_neg_freeEnergy (hq : IsProbabilityOn univ q)
    (hs : SupportIncluded univ q joint) : elbo q joint = -freeEnergy q joint := by
  unfold elbo freeEnergy
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro s _
  rcases (hq.1 s (mem_univ s)).eq_or_lt with h | h
  · simp [← h]
  · rw [Real.log_div h.ne' (hs s (mem_univ s) h).ne']
    ring

/-- The log-evidence shortfall of the ELBO is measured exactly in nats. -/
theorem log_evidence_sub_elbo (hq : IsProbabilityOn univ q)
    (hs : SupportIncluded univ q joint) (hz : 0 < evidence joint) :
    Real.log (evidence joint) - elbo q joint = klNats q (posterior joint) := by
  rw [elbo_eq_neg_freeEnergy hq hs, freeEnergy_decomposition hq hs hz]
  ring

theorem elbo_le_log_evidence (hq : IsProbabilityOn univ q) (hj : ∀ s, 0 ≤ joint s)
    (hs : SupportIncluded univ q joint) (hz : 0 < evidence joint) :
    elbo q joint ≤ Real.log (evidence joint) := by
  rw [elbo_eq_neg_freeEnergy hq hs]
  linarith [surprisal_le_freeEnergy hq hj hs hz]

theorem elbo_eq_log_evidence_iff (hq : IsProbabilityOn univ q) (hj : ∀ s, 0 ≤ joint s)
    (hs : SupportIncluded univ q joint) (hz : 0 < evidence joint) :
    elbo q joint = Real.log (evidence joint) ↔ q = posterior joint := by
  rw [← klNats_eq_zero_iff hq (posterior_isProbabilityOn hj hz) (support_posterior hs hz),
    ← log_evidence_sub_elbo hq hs hz, sub_eq_zero, eq_comm]

/-- The feasible recognition laws put mass only on states allowed by the observation. -/
def recognitionLaws (joint : S → ℝ) : Set (S → ℝ) :=
  {q | IsProbabilityOn univ q ∧ SupportIncluded univ q joint}

theorem posterior_mem_recognitionLaws (hj : ∀ s, 0 ≤ joint s) (hz : 0 < evidence joint) :
    posterior joint ∈ recognitionLaws joint := by
  refine ⟨posterior_isProbabilityOn hj hz, fun s _ hp ↦ ?_⟩
  exact (div_pos_iff_of_pos_right hz).mp hp

/-- Exact free energy at the feasible posterior. -/
theorem freeEnergy_posterior (hj : ∀ s, 0 ≤ joint s) (hz : 0 < evidence joint) :
    freeEnergy (posterior joint) joint = -Real.log (evidence joint) := by
  obtain ⟨hp, hs⟩ := posterior_mem_recognitionLaws hj hz
  exact (freeEnergy_eq_surprisal_iff hp hj hs hz).2 rfl

/-- Comparing actual objective values on the feasible simplex characterizes
the unique global minimizer, including when the posterior is on its boundary. -/
theorem isMinOn_freeEnergy_iff (hq : q ∈ recognitionLaws joint)
    (hj : ∀ s, 0 ≤ joint s) (hz : 0 < evidence joint) :
    IsMinOn (fun r ↦ freeEnergy r joint) (recognitionLaws joint) q ↔ q = posterior joint := by
  constructor
  · intro h
    have hle := isMinOn_iff.mp h _ (posterior_mem_recognitionLaws hj hz)
    change freeEnergy q joint ≤ freeEnergy (posterior joint) joint at hle
    rw [freeEnergy_posterior hj hz] at hle
    exact (freeEnergy_eq_surprisal_iff hq.1 hj hq.2 hz).1
      (le_antisymm hle (surprisal_le_freeEnergy hq.1 hj hq.2 hz))
  · rintro rfl
    apply isMinOn_iff.mpr
    intro r hr
    change freeEnergy (posterior joint) joint ≤ freeEnergy r joint
    rw [freeEnergy_posterior hj hz]
    exact surprisal_le_freeEnergy hr.1 hj hr.2 hz

end FixedObservation

section BayesianModel

/-- Complexity relative to the prior minus expected log likelihood gives free energy.
Only the likelihood of the observed outcome enters this expression. -/
theorem freeEnergy_eq_complexity_sub_accuracy (q prior likelihood : S → ℝ)
    (hq : IsProbabilityOn univ q) (hp : SupportIncluded univ q prior)
    (hl : SupportIncluded univ q likelihood) :
    freeEnergy q (fun s ↦ prior s * likelihood s) =
      klNats q prior - ∑ s, q s * Real.log (likelihood s) := by
  unfold freeEnergy klNats
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  rcases (hq.1 s (mem_univ s)).eq_or_lt with h | h
  · simp [← h]
  · have hp' := (hp s (mem_univ s) h).ne'
    have hl' := (hl s (mem_univ s) h).ne'
    rw [Real.log_div h.ne' (mul_ne_zero hp' hl'), Real.log_mul hp' hl', Real.log_div h.ne' hp']
    ring

variable [Fintype O]

/-- For a normalized finite joint table with a positive observed slice, the
evidence is in the probability range and the variational optimum is the
usual conditional law. Both marginals and conditionals use the finite law API. -/
theorem finite_joint_variational_principle (p : S × O → ℝ) (o : O) (q : S → ℝ)
    (hp : IsProbabilityOn univ p) (hjoint : ∀ s, 0 < p (s, o))
    (hq : ∀ s, 0 < q s) (hnorm : ∑ s, q s = 1) :
    let j := fun s ↦ p (s, o)
    let z := secondMarginal p o
    let post := fun s ↦ posteriorMass p s o
    0 < z ∧ z ≤ 1 ∧ IsProbabilityOn univ post ∧
      freeEnergy q j = klNats q post - Real.log z ∧
      -Real.log z ≤ freeEnergy q j ∧
      (freeEnergy q j = -Real.log z ↔ q = post) := by
  let j := fun s ↦ p (s, o)
  have hprob : IsProbabilityOn univ q := ⟨fun s _ ↦ (hq s).le, hnorm⟩
  have hmass : 0 < ∑ s, q s := by rw [hnorm]; exact zero_lt_one
  obtain ⟨s, hs, _⟩ := (sum_pos_iff_of_nonneg hprob.1).mp hmass
  have hz : 0 < evidence j := sum_pos' (fun t _ ↦ (hjoint t).le) ⟨s, hs, hjoint s⟩
  have hj : ∀ s, 0 ≤ j s := fun s ↦ (hjoint s).le
  have hsup : SupportIncluded univ q j := fun s _ _ ↦ hjoint s
  exact ⟨hz, (secondMarginal_isProbabilityOn hp).le_one (mem_univ o),
    posterior_isProbabilityOn hj hz, freeEnergy_decomposition hprob hsup hz,
    surprisal_le_freeEnergy hprob hj hsup hz, freeEnergy_eq_surprisal_iff hprob hj hsup hz⟩

end BayesianModel

section BinaryChannel

/-- Hidden fair bit observed through a binary symmetric channel with flip rate one quarter. -/
def noisyBitJoint : Bool × Bool → ℝ := bscJoint fairBit (1 / 4)

theorem noisyBitJoint_isProbabilityOn : IsProbabilityOn univ noisyBitJoint :=
  bscJoint_isProbabilityOn fairBit_isProbabilityOn (by constructor <;> norm_num)

/-- The joint mass for the observation `true`. -/
def observedTrue (s : Bool) : ℝ := noisyBitJoint (s, true)

theorem observedTrue_pos (s : Bool) : 0 < observedTrue s := by
  cases s <;> norm_num [observedTrue, noisyBitJoint, bscJoint, channelJoint, bscRow, fairBit]

theorem evidence_observedTrue : evidence observedTrue = 1 / 2 := by
  change secondMarginal (bscJoint fairBit (1 / 4)) true = _
  rw [secondMarginal_fair_bscJoint]
  rfl

theorem posterior_observedTrue (s : Bool) :
    posterior observedTrue s = if s = true then 3 / 4 else 1 / 4 := by
  change posteriorMass (bscJoint fairBit (1 / 4)) s true = _
  rw [posteriorMass, posterior_fair_bscJoint]
  cases s <;> norm_num

/-- The explicit updated law attains the surprisal of the observed bit. -/
theorem updatedBit_attains_minimum :
    freeEnergy (fun s : Bool ↦ if s = true then 3 / 4 else 1 / 4) observedTrue = Real.log 2 := by
  rw [← funext posterior_observedTrue, freeEnergy_posterior (fun s ↦ (observedTrue_pos s).le)
    (by rw [evidence_observedTrue]; norm_num), evidence_observedTrue]
  simp

/-- Retaining the fair prior after observing the bit gives a strictly larger free energy. -/
theorem fairBit_strict_gap : Real.log 2 < freeEnergy fairBit observedTrue := by
  have hj := fun s ↦ (observedTrue_pos s).le
  have hz : 0 < evidence observedTrue := by rw [evidence_observedTrue]; norm_num
  have hs : SupportIncluded univ fairBit observedTrue := fun s _ _ ↦ observedTrue_pos s
  have hne : fairBit ≠ posterior observedTrue := by
    intro h
    have he := congrFun h true
    norm_num [fairBit, posterior_observedTrue] at he
  have hlt := lt_of_le_of_ne (surprisal_le_freeEnergy fairBit_isProbabilityOn hj hs hz)
    (Ne.symm (mt (freeEnergy_eq_surprisal_iff fairBit_isProbabilityOn hj hs hz).1 hne))
  simpa [evidence_observedTrue] using hlt

end BinaryChannel

section Countermodels

/-- Without belief normalization even a positive singleton belief can beat
surprisal. The joint slice and belief both have weight one half. -/
theorem unnormalized_belief_countermodel :
    ∃ q j : Unit → ℝ, (∀ s, 0 < q s ∧ 0 < j s) ∧ (∑ s, q s) ≠ 1 ∧
      evidence j = 1 / 2 ∧ freeEnergy q j < -Real.log (evidence j) := by
  refine ⟨fun _ ↦ 1 / 2, fun _ ↦ 1 / 2, ?_, ?_, ?_, ?_⟩
  · intro s
    norm_num
  · norm_num
  · simp [evidence]
  · simpa [freeEnergy, evidence] using (Real.log_pos (by norm_num : (1 : ℝ) < 2))

/-- If a normalized recognition law assigns positive mass to an impossible state,
Lean's real division and logarithm at zero can make the raw free energy too small.
The reference law here is a point mass, the belief is a fair bit, and evidence is one. -/
theorem unsupported_belief_countermodel :
    ∃ j : Bool → ℝ, IsProbabilityOn univ j ∧ evidence j = 1 ∧
      ¬ SupportIncluded univ fairBit j ∧ freeEnergy fairBit j < -Real.log (evidence j) := by
  let j : Bool → ℝ := fun s ↦ if s then 1 else 0
  have hj : IsProbabilityOn univ j := by norm_num [IsProbabilityOn, j]
  have hz : evidence j = 1 := hj.2
  refine ⟨j, hj, hz, ?_, ?_⟩
  · intro h
    have := h false (mem_univ _) (by norm_num [fairBit])
    norm_num [j] at this
  · rw [hz, Real.log_one, neg_zero]
    simp [freeEnergy, fairBit, j]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

end Countermodels

end

end DDF.DeepReality.ActiveInferenceAndFreeEnergyBound
