import DDF.Physics.NoetherSymmetryAndConservation
import DDF.Physics.ThermodynamicsEntropyAndArrowOfTime
import DDF.Physics.InformationThermodynamicsAndLife
import DDF.Interop.MathlibKLDataProcessing
import DDF.Interop.FanoAndChannelCapacity

/-!
# Dissipative copying and information transmission

A damped mechanical degree of freedom supplies heat to an isothermal reservoir.
A separate register records independent binary copying errors. Resetting the
register removes its Shannon entropy. With degenerate register energies, the
associated increase in Helmholtz free energy is temperature times entropy lost.

The copying experiment has two observables. Selection depends on the probability
of a completely correct word. Single-use communication depends on how much an
observer can infer about a sent bit. The same crossover probability enters both.
A stochastic readout can discard further information before a decoder acts.

The thermal model assigns all frictional heat to the bath. Its endpoint entropy
balance tests compatibility on the chosen interval.
-/

namespace DDF.UnifiedReality.CrossLayerSpine.PhysicsToLifeAndInformation

open Finset Matrix MeasureTheory
open DDF.Foundations.InformationAndCoding
open DDF.Physics.NoetherSymmetryAndConservation
open DDF.Physics.ThermodynamicsEntropyAndArrowOfTime
open DDF.Physics.InformationThermodynamicsAndLife
open DDF.Interop.MathlibKLDataProcessing
open DDF.Interop.FanoAndChannelCapacity

noncomputable section

/-! ## Mechanical energy delivered to a reservoir -/

/-- A solution of an autonomous equation with viscous drag in an isothermal bath. -/
structure Drive where
  mass : ℝ
  mass_pos : 0 < mass
  drag : ℝ
  drag_nonneg : 0 ≤ drag
  temperature : ℝ
  temperature_pos : 0 < temperature
  potential : ℝ → ℝ
  path : Trajectory ℝ
  regular : ∀ t, DifferentiableAt ℝ potential (path.position t)
  motion : DampedNewton mass drag potential path

namespace Drive

def bath (d : Drive) : ReservoirFlux where
  temperature := d.temperature
  temperature_pos := d.temperature_pos
  power t := d.drag * d.path.velocity t ^ 2
  power_continuous := continuous_const.mul (d.path.differentiable_velocity.continuous.pow 2)
  power_nonneg _ := mul_nonneg d.drag_nonneg (sq_nonneg _)

/-- Energy released between the two observations, positive for a mechanical loss. -/
def released (d : Drive) (a b : ℝ) : ℝ :=
  energy d.mass d.potential d.path a - energy d.mass d.potential d.path b

/-- The dissipated power integrates to exactly the mechanical energy loss. -/
theorem heat_eq_released (d : Drive) (a b : ℝ) :
    (∫ t in a..b, d.bath.power t) = d.released a b := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (f := -(energy d.mass d.potential d.path))
    (f' := d.bath.power) (fun t _ => by
      simpa [bath] using (hasDerivAt_damped_energy d.motion t (d.regular t)).neg)
    (d.bath.power_continuous.intervalIntegrable a b)
  simpa only [released, Pi.neg_apply, neg_sub_neg] using h

/-- Shifting the clock preserves the equation. A positive heat integral still
forces strict loss of mechanical energy. -/
theorem autonomous_dissipation (d : Drive) (a b : ℝ) :
    (∀ s, DampedNewton d.mass d.drag d.potential (d.path.shift s)) ∧
      (0 < ∫ t in a..b, d.bath.power t ↔
        energy d.mass d.potential d.path b < energy d.mass d.potential d.path a) := by
  exact ⟨dampedNewton_shift d.motion, by rw [d.heat_eq_released, released, sub_pos]⟩

/-- The surplus after paying for local order is the total entropy production
multiplied by absolute temperature. This also characterizes thermal saturation. -/
theorem balance_identity (d : Drive) (S : ℝ → ℝ) (a b : ℝ) :
    d.temperature * d.bath.totalChange S a b =
      d.released a b - d.temperature * (S a - S b) := by
  unfold ReservoirFlux.totalChange ReservoirFlux.entropyExport
  rw [intervalIntegral.integral_div, d.heat_eq_released]
  change d.temperature * (S b - S a + d.released a b / d.temperature) = _
  field_simp [d.temperature_pos.ne']
  ring

/-- Any strict local entropy decrease compatible with the second law requires
a moving source of heat somewhere in the observed interval. -/
theorem motion_of_local_order (d : Drive) {S : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hS : S b < S a) (law : 0 ≤ d.bath.totalChange S a b) :
    0 < d.released a b ∧ ∃ t ∈ Set.Icc a b, d.path.velocity t ≠ 0 := by
  have paid := (d.bath.secondLaw_iff_export hS.le).mp law
  have positive := (abs_pos.mpr (sub_ne_zero.mpr hS.ne)).trans_le paid
  obtain ⟨t, ht, hp⟩ := (d.bath.export_pos_iff hab).mp positive
  refine ⟨d.heat_eq_released a b ▸ d.bath.energy_pos_of_decrease hS law, t, ht, ?_⟩
  intro hv
  simp [bath, hv] at hp

/-- If a reversible microscopic record measures the open-system balance,
strict heat surplus at each sample forces a low initial boundary and a
decreasing allowed reverse history. Reversal acts on the microscopic record. -/
theorem past_boundary_of_surplus {Ω : Type*} (d : Drive) (S : ℝ → ℝ)
    (D : ReversibleDynamics Ω) {H : Ω → ℝ} {ceiling : ℝ} {n : ℕ}
    (bounded : ∀ z, H z ≤ ceiling) (evenH : ∀ z, H (D.reverse z) = H z)
    (x : Fin (n + 2) → Ω) (valid : D.IsTrajectory x) (time : Fin (n + 2) → ℝ)
    (record : ∀ i : Fin (n + 1), H (x i.succ) - H (x i.castSucc) =
      d.bath.totalChange S (time i.castSucc) (time i.succ))
    (surplus : ∀ i : Fin (n + 1),
      d.temperature * (S (time i.castSucc) - S (time i.succ)) <
        d.released (time i.castSucc) (time i.succ)) :
    H (x 0) < ceiling ∧ D.IsTrajectory (D.reversePath x) ∧
      StrictAnti (H ∘ D.reversePath x) := by
  apply D.past_hypothesis_necessity bounded evenH x valid
  intro i
  apply sub_pos.mp
  rw [record i]
  apply (mul_pos_iff_of_pos_left d.temperature_pos).mp
  rw [d.balance_identity]
  exact sub_pos.mpr (surplus i)

end Drive

/-! ## Entropy and exact copying of a word -/

private theorem entropy_independent_pair {α β : Type*} [Fintype α] [Fintype β]
    {p : α → ℝ} {q : β → ℝ} (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q) :
    entropy univ (fun z : α × β => p z.1 * q z.2) = entropy univ p + entropy univ q := by
  simp only [entropy, Fintype.sum_prod_type, entropyTerm_mul, sum_add_distrib,
    ← sum_mul, ← mul_sum, hq.2, hp.2, one_mul]

/-- Splitting off the first site proves additivity of copying noise, even for
a fixed nonuniform error profile or a zero-length word. -/
theorem word_noise_entropy {L : ℕ} (e : Fin L → ℝ) (he : ∀ i, e i ∈ Set.Icc 0 1)
    (w : Fin L → Bool) :
    entropy univ (wordMass e w) = ∑ i, binaryEntropy (e i) := by
  induction L with
  | zero => simp [wordMass, entropy, entropyTerm]
  | succ n ih =>
    let p := bscRow (e 0) (w 0)
    let q := wordMass (fun i : Fin n => e i.succ) (fun i => w i.succ)
    let joint := fun z : Bool × (Fin n → Bool) => p z.1 * q z.2
    let split := Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
    have factor : wordMass e w = joint ∘ split.symm := by
      funext y
      exact Fin.prod_univ_succ (fun i => bscRow (e i) (w i) (y i))
    have head : entropy univ p = binaryEntropy (e 0) := by
      rw [entropy_bool_eq (bscRow_isProbabilityOn (he 0) (w 0)).2]
      cases w 0 <;> simp [bscRow, binaryEntropy]
    rw [factor, entropy_relabel, show entropy univ joint = entropy univ p + entropy univ q from
      entropy_independent_pair (bscRow_isProbabilityOn (he 0) (w 0))
        (wordMass_isProbabilityOn (fun i => he i.succ) _), head,
      show entropy univ q = _ from ih _ (fun i => he i.succ) _, Fin.sum_univ_succ]

/-- The entire register has one diagonal atom, while its entropy adds over
sites. Both quantities come from the same normalized product law. -/
theorem homogeneous_copy_statistics {p : ℝ} (hp : p ∈ Set.Icc 0 1) {L : ℕ}
    (w : Fin L → Bool) :
    wordMass (fun _ => p) w w = (1 - p) ^ L ∧
      entropy univ (wordMass (fun _ => p) w) = (L : ℝ) * binaryEntropy p := by
  constructor
  · simpa [wordLaw, Source.mass_ofMass] using wordLaw_exactCopy (fun _ => hp) w
  · simp [word_noise_entropy _ (fun _ => hp)]

/-- Landauer's biased-bit bound for resetting a single flip flag, expressed
using the capacity of the copier that produced it. -/
theorem flag_erasure_iff {p : ℝ} (hp : p ∈ Set.Icc 0 1) (d : Drive) (kB heat : ℝ) :
    0 ≤ isothermalEntropyChange kB d.temperature heat
        (bscRow p false) (resetChannel *ᵥ bscRow p false) ↔
      kB * d.temperature * Real.log 2 * (1 - bscCapacity p) ≤ heat := by
  rw [erasure_heat_iff (bscRow_isProbabilityOn hp false) d.temperature_pos,
    entropy_bool_eq (bscRow_isProbabilityOn hp false).2, bscCapacity_eq hp]
  simp [bscRow]

/-! ## Stochastic readout and the binary decoding bound -/

section Readout

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Keep the sent symbol and replace the received symbol by a random report. -/
def readoutJoint (j : α × β → ℝ) (K : β → γ → ℝ) (z : α × γ) : ℝ :=
  ∑ y, j (z.1, y) * K y z.2

private def readoutRows [DecidableEq α] (K : β → γ → ℝ) (u : α × β) (v : α × γ) : ℝ :=
  if u.1 = v.1 then K u.2 v.2 else 0

omit [Fintype β] in
private theorem readoutRows_normalized [DecidableEq α] {K : β → γ → ℝ}
    (hK : ∀ y, IsProbabilityOn univ (K y)) (u : α × β) :
    IsProbabilityOn univ (readoutRows K u) := by
  refine ⟨fun v _ => ite_nonneg ((hK u.2).1 v.2 (mem_univ _)) le_rfl, ?_⟩
  simp [readoutRows, Fintype.sum_prod_type, sum_ite_irrel, (hK u.2).2]

omit [Fintype γ] in
private theorem readout_output [DecidableEq α] (j : α × β → ℝ) (K : β → γ → ℝ) :
    outputMass j (readoutRows K) = readoutJoint j K := by
  funext v
  simp [outputMass, secondMarginal, channelJoint, readoutRows, readoutJoint,
    Fintype.sum_prod_type, mul_ite, sum_ite_irrel]

omit [Fintype α] in
theorem firstMarginal_readout (j : α × β → ℝ) {K : β → γ → ℝ}
    (hK : ∀ y, IsProbabilityOn univ (K y)) :
    firstMarginal (readoutJoint j K) = firstMarginal j := by
  funext x
  unfold firstMarginal readoutJoint
  rw [sum_comm]
  simp only [← mul_sum, fun y => (hK y).2, mul_one]

/-- KL contraction for the joint law against its independent coupling gives
data processing for mutual information after an arbitrary finite readout. -/
theorem mutualInformation_readout_le {j : α × β → ℝ} (hj : IsProbabilityOn univ j)
    {K : β → γ → ℝ} (hK : ∀ y, IsProbabilityOn univ (K y)) :
    mutualInformation (readoutJoint j K) ≤ mutualInformation j := by
  classical
  let independent := fun z : α × β => firstMarginal j z.1 * secondMarginal j z.2
  have hi : IsProbabilityOn univ independent := product_isProbabilityOn
    (firstMarginal_isProbabilityOn hj) (secondMarginal_isProbabilityOn hj)
  have hout := outputMass_isProbabilityOn hj (readoutRows_normalized hK)
  rw [readout_output] at hout
  have factor : readoutJoint independent K =
      fun z : α × γ => firstMarginal (readoutJoint j K) z.1 * secondMarginal (readoutJoint j K) z.2 := by
    funext z
    rw [firstMarginal_readout j hK]
    simp only [readoutJoint, independent, mul_assoc, ← mul_sum]
    congr 1
    simp only [secondMarginal, readoutJoint, sum_mul]
    exact sum_comm
  have dpi := klDivergence_outputMass_le hj hi (readoutRows_normalized hK)
    (supportIncluded_product_marginals hj)
  rwa [readout_output, readout_output, factor, ← mutualInformation_eq_kl hout,
    ← mutualInformation_eq_kl hj] at dpi

/-- Binary Fano supplies the lower bound on information in the report. KL data
processing and the single-use capacity bound supply the upper bound. -/
theorem decoder_information_bounds {s : Bool → ℝ} (hs : IsProbabilityOn univ s)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) {K : Bool → γ → ℝ}
    (hK : ∀ y, IsProbabilityOn univ (K y)) (decode : γ → Bool) :
    let j := readoutJoint (bscJoint s p) K
    entropy univ s - binaryEntropy (decodingError decode j) ≤ mutualInformation j ∧
      mutualInformation j ≤ bscCapacity p := by
  intro j
  have hcopy := bscJoint_isProbabilityOn hs hp
  have hout := outputMass_isProbabilityOn hcopy (readoutRows_normalized hK)
  rw [readout_output] at hout
  have fano := fano_inequality decode hout (by decide)
  have hf : conditionalEntropy j ≤ binaryEntropy (decodingError decode j) := by simpa [j] using fano
  refine ⟨?_, (mutualInformation_readout_le hcopy hK).trans ?_⟩
  · unfold mutualInformation
    rw [show firstMarginal j = s from (firstMarginal_readout _ hK).trans (firstMarginal_bscJoint s p)]
    linarith
  · rw [bscCapacity_eq hp]
    exact (mutualInformation_bscJoint_bounds hs hp).2

end Readout

/-- A decoder certifies a single-use information demand from observed binary
error and input entropy. A further stochastic reporting step is allowed. -/
def DecodableDemand (p demand : ℝ) : Prop :=
  ∃ (s : Bool → ℝ) (K : Bool → Bool → ℝ) (decode : Bool → Bool),
    IsProbabilityOn univ s ∧ (∀ y, IsProbabilityOn univ (K y)) ∧
    demand ≤ entropy univ s -
      binaryEntropy (decodingError decode (readoutJoint (bscJoint s p) K))

/-- Fair input and faithful reporting attain the universal decoder bound. -/
theorem decodableDemand_iff {p demand : ℝ} (hp : p ∈ Set.Icc 0 1) :
    DecodableDemand p demand ↔ demand ≤ bscCapacity p := by
  constructor
  · rintro ⟨s, K, decode, hs, hK, hd⟩
    obtain ⟨lower, upper⟩ := decoder_information_bounds hs hp hK decode
    exact hd.trans (lower.trans upper)
  · intro hd
    refine ⟨fairBit, deterministicRows id, id, fairBit_isProbabilityOn,
      deterministicRows_isProbabilityOn id, ?_⟩
    have faithful : readoutJoint (bscJoint fairBit p) (deterministicRows id) =
        bscJoint fairBit p := by
      funext z
      simp [readoutJoint, deterministicRows, mul_ite]
    simpa only [faithful, entropy_fairBit, decodingError, agreementMass_fair_bscJoint, sub_sub_cancel,
      bscCapacity_eq hp] using hd

/-! ## Feasibility of a copying window -/

/-- The free-energy gain of resetting the register at fixed internal energy. -/
def resetFreeEnergy (temperature kB p : ℝ) (L : ℕ) : ℝ :=
  temperature * (kB * Real.log 2) * L * (1 - bscCapacity p)

/-- An allocation permits a distinct heat payment for each reset. All payments
come from a single mechanical budget. -/
def PaysForResets (d : Drive) (kB p available : ℝ) (L : ℕ) : Prop :=
  ∃ heat : Fin L → ℝ, (∑ i, heat i) ≤ available ∧ ∀ i,
    0 ≤ isothermalEntropyChange kB d.temperature (heat i)
      (bscRow p false) (resetChannel *ᵥ bscRow p false)

/-- Summing the biased-bit Landauer bounds gives necessity. Equal payments at
the one-bit threshold give sufficiency, including at exact equality. -/
theorem paysForResets_iff (d : Drive) (kB available : ℝ) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) (L : ℕ) :
    PaysForResets d kB p available L ↔ resetFreeEnergy d.temperature kB p L ≤ available := by
  let price := kB * d.temperature * Real.log 2 * (1 - bscCapacity p)
  have total : (∑ _ : Fin L, price) = resetFreeEnergy d.temperature kB p L := by
    simp [resetFreeEnergy, price]
    ring
  constructor
  · rintro ⟨heat, budget, erased⟩
    rw [← total]
    exact (sum_le_sum fun i _ => (flag_erasure_iff hp d kB (heat i)).mp (erased i)).trans budget
  · intro budget
    exact ⟨fun _ => price, total.le.trans budget,
      fun _ => (flag_erasure_iff hp d kB price).mpr le_rfl⟩

/-- Operational requirements on one window. Fitness acts on the probability
of the actual diagonal copy event. The report concerns one site. -/
structure CompatibleWindow (d : Drive) (S : ℝ → ℝ) (a b kB σ p demand : ℝ)
    {L : ℕ} (w : Fin L → Bool) : Prop where
  localOrder : S b < S a
  secondLaw : 0 ≤ d.bath.totalChange S a b
  erasure : PaysForResets d kB p (d.released a b) L
  stationary : ∃ x ∈ Set.Ioc (0 : ℝ) 1,
    nextMasterShare σ (wordMass (fun _ => p) w w) x = x
  communication : DecodableDemand p demand

/-- Calibration of the measured local change identifies the isothermal
free-energy increase with the sum of the flag erasure thresholds. -/
theorem reset_freeEnergy_eq {S : ℝ → ℝ} {a b kB p : ℝ} (temperature : ℝ)
    (hp : p ∈ Set.Icc 0 1) {L : ℕ} (w : Fin L → Bool)
    (reset : S b - S a = -(kB * Real.log 2) * entropy univ (wordMass (fun _ => p) w)) :
    temperature * (S a - S b) = resetFreeEnergy temperature kB p L := by
  rw [← neg_sub (S b) (S a), reset, (homogeneous_copy_statistics hp w).2,
    resetFreeEnergy, bscCapacity_eq hp]
  ring

/-- Exact budget, selection, and communication conditions for resetting the
copying register on a window. Its initial entropy is computed conditional on
the fixed template. The reset takes it to a definite state. The measured
entropy change is calibrated in physical units using the Boltzmann constant. -/
theorem PhysicsToLifeArchitecture (d : Drive) (S : ℝ → ℝ) {a b σ p kB demand : ℝ}
    (hk : 0 < kB) (hσ : 1 < σ) (hp : p ∈ Set.Ioo 0 1)
    {L : ℕ} (hL : 0 < L) (w : Fin L → Bool)
    (reset : S b - S a = -(kB * Real.log 2) * entropy univ (wordMass (fun _ => p) w)) :
    CompatibleWindow d S a b kB σ p demand w ↔
      resetFreeEnergy d.temperature kB p L ≤ d.released a b ∧
      (L : ℝ) < Real.log σ / (-Real.log (1 - p)) ∧ demand ≤ bscCapacity p := by
  have hprob : p ∈ Set.Icc 0 1 := ⟨hp.1.le, hp.2.le⟩
  have hq : 1 - p ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hp.2, sub_lt_self _ hp.1⟩
  have cost := reset_freeEnergy_eq d.temperature hprob w reset
  obtain ⟨diagonal, bits⟩ := homogeneous_copy_statistics hprob w
  rw [bits] at reset
  have entropy_pos : 0 < binaryEntropy p :=
    div_pos (Real.binEntropy_pos hp.1 hp.2) (Real.log_pos (by norm_num))
  have scale_pos : 0 < kB * Real.log 2 := mul_pos hk (Real.log_pos (by norm_num))
  have length_pos : (0 : ℝ) < L := by exact_mod_cast hL
  have decreased : S b < S a := by
    apply sub_neg.mp
    rw [reset]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr scale_pos) (mul_pos length_pos entropy_pos)
  have budget := d.bath.secondLaw_iff_dissipatedEnergy decreased.le
  rw [d.heat_eq_released, abs_of_neg (sub_neg.mpr decreased), neg_sub] at budget
  change (0 ≤ d.bath.totalChange S a b ↔ d.temperature * (S a - S b) ≤ d.released a b) at budget
  rw [cost] at budget
  have survives := positive_stationary_share_iff hσ hq L
  rw [← diagonal] at survives
  exact ⟨fun h => ⟨budget.mp h.secondLaw, survives.mp h.stationary,
      (decodableDemand_iff hprob).mp h.communication⟩,
    fun ⟨heat, length, rate⟩ => ⟨decreased, budget.mpr heat,
      (paysForResets_iff d kB _ hprob L).mpr heat, survives.mpr length,
      (decodableDemand_iff hprob).mpr rate⟩⟩

/-- In the conservative limit the autonomous energy is constant. No window
can then pay for a strict decrease using this drive alone. -/
theorem no_window_without_drag (d : Drive) (undamped : d.drag = 0) (S : ℝ → ℝ)
    (a b kB σ p demand : ℝ) {L : ℕ} (w : Fin L → Bool) :
    Function.IsConst (energy d.mass d.potential d.path) ∧
      ¬ CompatibleWindow d S a b kB σ p demand w := by
  have newton : ∀ t, d.mass * d.path.acceleration t = -deriv d.potential (d.path.position t) := by
    intro t
    obtain ⟨g, hg, hEq⟩ := d.motion t
    rw [hg.deriv]
    simpa only [undamped, zero_mul, sub_zero] using hEq
  have conserved := (energy_conservation _ _ _ d.regular newton).2
  refine ⟨conserved, fun h => ?_⟩
  have positive := d.bath.energy_pos_of_decrease h.localOrder h.secondLaw
  rw [d.heat_eq_released, Drive.released, conserved a b, sub_self] at positive
  exact (lt_irrefl _) positive

/-- A record of successive resets with strictly more heat than each word
requires has a directed entropy history inside the reversible microscopic law. -/
theorem copying_past_boundary {Ω : Type*} (d : Drive) (S : ℝ → ℝ)
    (D : ReversibleDynamics Ω) {H : Ω → ℝ} {ceiling kB p : ℝ}
    (hp : p ∈ Set.Icc 0 1) {L : ℕ} (w : Fin L → Bool) {n : ℕ}
    (bounded : ∀ z, H z ≤ ceiling) (evenH : ∀ z, H (D.reverse z) = H z)
    (x : Fin (n + 2) → Ω) (valid : D.IsTrajectory x) (time : Fin (n + 2) → ℝ)
    (record : ∀ i : Fin (n + 1), H (x i.succ) - H (x i.castSucc) =
      d.bath.totalChange S (time i.castSucc) (time i.succ))
    (reset : ∀ i : Fin (n + 1), S (time i.succ) - S (time i.castSucc) =
      -(kB * Real.log 2) * entropy univ (wordMass (fun _ => p) w))
    (surplus : ∀ i : Fin (n + 1), resetFreeEnergy d.temperature kB p L <
      d.released (time i.castSucc) (time i.succ)) :
    H (x 0) < ceiling ∧ D.IsTrajectory (D.reversePath x) ∧
      StrictAnti (H ∘ D.reversePath x) :=
  d.past_boundary_of_surplus S D bounded evenH x valid time record fun i =>
    (reset_freeEnergy_eq d.temperature hp w (reset i)).trans_lt (surplus i)

/-- A particle moving at unit speed down a linear potential delivers unit
power at all times. Two noisy sites persist at positive master frequency and
certify one eighth of a bit per use, with strict total entropy production. -/
theorem positive_rate_window :
    ∃ (d : Drive) (S : ℝ → ℝ) (w : Fin 2 → Bool),
      (∀ t, d.bath.power t = 1) ∧
      CompatibleWindow d S 0 2 (Real.log 2)⁻¹ 2 (1 / 4) (1 / 8) w ∧
      0 < d.bath.totalChange S 0 2 := by
  have slope (x : ℝ) : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg
  let d : Drive := {
    mass := 1, mass_pos := zero_lt_one, drag := 1, drag_nonneg := zero_le_one
    temperature := 1, temperature_pos := zero_lt_one, potential := fun y => -y
    path := ballistic 1 0, regular := fun t => (slope _).differentiableAt
    motion := fun t => by simp [ballistic, (slope _).deriv] }
  let w : Fin 2 → Bool := fun _ => false
  let S := fun t : ℝ => (2 - t) * binaryEntropy (1 / 4)
  have power (t : ℝ) : d.bath.power t = 1 := by simp [d, Drive.bath, ballistic]
  have released : d.released 0 2 = 2 := by rw [← d.heat_eq_released]; simp [power]
  have hp : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have hc : (1 / 4 : ℝ) ∈ Set.Icc 0 1 := ⟨hp.1.le, hp.2.le⟩
  have scale := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have bounds := binaryEntropy_quarter_bounds
  have reset : S 2 - S 0 = -((Real.log 2)⁻¹ * Real.log 2) *
      entropy univ (wordMass (fun _ => 1 / 4) w) := by
    rw [(homogeneous_copy_statistics hc w).2]
    simp [S, scale.ne']
  have cost : resetFreeEnergy d.temperature (Real.log 2)⁻¹ (1 / 4) 2 =
      2 * binaryEntropy (1 / 4) := by
    rw [resetFreeEnergy, bscCapacity_eq hc]
    simp [d, scale.ne']
  have survives := (eigen_error_threshold (σ := 2) (by norm_num)
    (q := 1 - 1 / 4) (by constructor <;> norm_num) 2).mp (by norm_num [Retained])
  refine ⟨d, S, w, power, (PhysicsToLifeArchitecture d S (inv_pos.mpr scale)
    (by norm_num) hp (by decide) w reset).mpr ⟨?_, survives, ?_⟩, ?_⟩
  · rw [cost, released]
    linarith [bounds.2]
  · rw [bscCapacity_eq hc]
    linarith [bounds.2]
  · apply (mul_pos_iff_of_pos_left d.temperature_pos).mp
    rw [d.balance_identity, reset_freeEnergy_eq d.temperature hc w reset, cost, released]
    linarith [bounds.2]

end

end DDF.UnifiedReality.CrossLayerSpine.PhysicsToLifeAndInformation
