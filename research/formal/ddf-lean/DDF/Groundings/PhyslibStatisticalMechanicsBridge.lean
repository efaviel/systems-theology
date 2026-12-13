import Physlib.StatisticalMechanics.BoltzmannConstant
import Physlib.Thermodynamics.Temperature.Basic
import Physlib.StatisticalMechanics.CanonicalEnsemble.Finite
import Physlib.StatisticalMechanics.CanonicalEnsemble.TwoState
import DDF.Physics.ThermodynamicsEntropyAndArrowOfTime
import DDF.Physics.InformationThermodynamicsAndLife

/-!
# Finite Gibbs laws, erasure, and entropy export

Physlib supplies the energy levels, partition function, and canonical law.
DDF measures information in bits. Multiplication by `kB * log 2` converts the
entropy of any microstate law to physical units. At equilibrium this gives
Physlib's thermodynamic entropy. Away from equilibrium the free energy excess
is the divergence from the canonical law times `kB * T * log 2`.

Two different processes use these identities below. A doubly stochastic
update can increase the entropy of a Gibbs input by mixing energy levels.
A driven open system can lose internal entropy by exporting heat to a bath.
All heat currents and erasure heats are positive into the bath.
-/

namespace DDF.Groundings.PhyslibStatisticalMechanicsBridge

open Finset Matrix
open DDF.Foundations.InformationAndCoding
open DDF.Physics.ThermodynamicsEntropyAndArrowOfTime
open DDF.Physics.InformationThermodynamicsAndLife (ReservoirFlux)

noncomputable section

/-- Physical entropy of a finite microstate law given in bits. -/
def physicalEntropy {ι : Type*} [Fintype ι] (kB : BoltzmannConstant) (p : ι → ℝ) : ℝ :=
  (kB : ℝ) * Real.log 2 * entropy univ p

private theorem bitScale_pos (kB : BoltzmannConstant) : 0 < (kB : ℝ) * Real.log 2 :=
  mul_pos kB.val_pos (Real.log_pos (by norm_num))

section FiniteEnsemble

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
variable (C : CanonicalEnsemble ι) [C.IsFinite] (kB : BoltzmannConstant) (T : Temperature)

/-- The counting-measure Boltzmann law lies in the finite probability simplex. -/
theorem gibbs_isProbabilityOn [Nonempty ι] : IsProbabilityOn univ (C.probability kB T) :=
  ⟨fun i _ => C.probability_nonneg_finite kB T i, C.sum_probability_eq_one kB T⟩

/-- The natural logarithm of a microstate probability uses the physical
partition function because counting measure has unit phase-space normalization. -/
theorem log_gibbs_probability [Nonempty ι] (i : ι) :
    Real.log (C.probability kB T i) =
      -(T.β kB : ℝ) * C.energy i - Real.log (C.partitionFunction kB T) := by
  have hZ : C.mathematicalPartitionFunction kB T = C.partitionFunction kB T := by
    rw [C.mathematicalPartitionFunction_of_fintype, C.partitionFunction_of_fintype]
  rw [CanonicalEnsemble.probability, hZ,
    Real.log_div (Real.exp_ne_zero _) (C.partitionFunction_pos_finite kB T).ne', Real.log_exp]

/-- Physlib's thermodynamic entropy is precisely the physical entropy of
its Gibbs probabilities, including the conversion from bits to nats. -/
theorem thermodynamicEntropy_eq_physicalEntropy :
    C.thermodynamicEntropy kB T = physicalEntropy kB (C.probability kB T) := by
  rw [C.thermodynamicEntropy_eq_shannonEntropy, C.entropy_of_fintype]
  unfold physicalEntropy entropy entropyTerm Real.negMulLog
  rw [← Finset.sum_div]
  simp only [neg_mul, Finset.sum_neg_distrib]
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

/-- Cardinality bounds the physical entropy, independently of the spectrum. -/
theorem thermodynamicEntropy_bounds [Nonempty ι] :
    C.thermodynamicEntropy kB T ∈ Set.Icc 0 ((kB : ℝ) * Real.log (Fintype.card ι)) := by
  rw [thermodynamicEntropy_eq_physicalEntropy, physicalEntropy]
  have hp := gibbs_isProbabilityOn C kB T
  have hmax := uniform_maximizes hp Finset.univ_nonempty
  rw [entropy_uniform Finset.univ_nonempty, Finset.card_univ, Real.logb] at hmax
  refine ⟨mul_nonneg (bitScale_pos kB).le (entropy_nonneg hp), ?_⟩
  calc
    _ ≤ (kB : ℝ) * Real.log 2 * (Real.log (Fintype.card ι) / Real.log 2) :=
      mul_le_mul_of_nonneg_left hmax (bitScale_pos kB).le
    _ = _ := by field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

/-- At positive temperature, equiprobable microstates are exactly those
with equal energy, irrespective of the energy zero. -/
theorem gibbs_probability_eq_iff [Nonempty ι] (hT : 0 < T.val) (i j : ι) :
    C.probability kB T i = C.probability kB T j ↔ C.energy i = C.energy j := by
  have hβ := Temperature.beta_pos kB T hT
  constructor
  · intro h
    have hlog := congrArg Real.log h
    rw [log_gibbs_probability, log_gibbs_probability] at hlog
    exact mul_left_cancel₀ (neg_ne_zero.mpr hβ.ne') (sub_left_inj.mp hlog)
  · intro h
    simp only [CanonicalEnsemble.probability, h]

/-- A doubly stochastic step on the Gibbs input produces physical entropy
strictly exactly when an output row mixes unequal energies. -/
theorem entropy_increases_iff_mixes_energies [Nonempty ι] [DecidableEq ι]
    (hT : 0 < T.val) {K : Matrix ι ι ℝ} (hK : K ∈ doublyStochastic ℝ ι) :
    C.thermodynamicEntropy kB T < physicalEntropy kB (K *ᵥ C.probability kB T) ↔
      ∃ i j l, 0 < K i j ∧ 0 < K i l ∧ C.energy j ≠ C.energy l := by
  rw [thermodynamicEntropy_eq_physicalEntropy, physicalEntropy, physicalEntropy,
    mul_lt_mul_iff_right₀ (bitScale_pos kB),
    markov_entropy_lt_iff hK (gibbs_isProbabilityOn C kB T)]
  simp only [MixesDistinct, ne_eq, gibbs_probability_eq_iff C kB T hT]

/-- Along all iterates of such a kernel, physical entropy is nondecreasing.
The subsequent distributions need not be canonical. -/
theorem iterated_physicalEntropy_monotone [Nonempty ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K ∈ doublyStochastic ℝ ι) :
    Monotone (fun n : ℕ => physicalEntropy kB ((K ^ n) *ᵥ C.probability kB T)) :=
  fun _ _ h => mul_le_mul_of_nonneg_left
    (markov_entropy_monotone hK (gibbs_isProbabilityOn C kB T) h) (bitScale_pos kB).le

/-! ## Free energy away from equilibrium -/

/-- Mean energy minus temperature times physical entropy, evaluated on an
arbitrary microstate law in the same Hamiltonian as the canonical ensemble. -/
def freeEnergyOfLaw (q : ι → ℝ) : ℝ :=
  (∑ i, q i * C.energy i) - (T : ℝ) * physicalEntropy kB q

/-- The energy above the equilibrium free energy is the thermal energy
times the surprisal of the microstate in nats. -/
theorem energy_sub_freeEnergy [Nonempty ι] (hT : 0 < T.val) (i : ι) :
    -((kB : ℝ) * (T : ℝ)) * Real.log (C.probability kB T i) =
      C.energy i - C.helmholtzFreeEnergy kB T := by
  rw [log_gibbs_probability, Temperature.β_toReal, CanonicalEnsemble.helmholtzFreeEnergy]
  change -((kB : ℝ) * (T : ℝ)) * (-(1 / ((kB : ℝ) * (T : ℝ))) * _ - _) =
    _ - (-(kB : ℝ) * (T : ℝ) * _)
  have ht : (T : ℝ) ≠ 0 := ne_of_gt hT
  field_simp [kB.val_ne_zero, ht]
  ring

/-- The exact finite Gibbs variational identity. A trial law may vanish at
any microstate since the reference Gibbs law has full support. -/
theorem freeEnergy_gap_eq_kl [Nonempty ι] (hT : 0 < T.val) {q : ι → ℝ}
    (hq : IsProbabilityOn univ q) :
    freeEnergyOfLaw C kB T q - C.helmholtzFreeEnergy kB T =
      (kB : ℝ) * (T : ℝ) * Real.log 2 * klDivergence univ q (C.probability kB T) := by
  have hs : SupportIncluded univ q (C.probability kB T) := fun i _ _ => C.probability_pos kB T i
  have atom (i : ι) :
      (kB : ℝ) * (T : ℝ) * Real.log 2 * (-(q i * Real.logb 2 (C.probability kB T i))) =
        q i * (C.energy i - C.helmholtzFreeEnergy kB T) := by
    rw [← energy_sub_freeEnergy C kB T hT, Real.logb]
    field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  have cross :
      (kB : ℝ) * (T : ℝ) * Real.log 2 * (-(∑ i, q i * Real.logb 2 (C.probability kB T i))) =
        (∑ i, q i * C.energy i) - C.helmholtzFreeEnergy kB T := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    simp_rw [atom, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hq.2, one_mul]
  rw [klDivergence_eq_crossEntropy_sub_entropy hq hs, mul_sub, cross]
  unfold freeEnergyOfLaw physicalEntropy
  ring

/-- The canonical law uniquely minimizes free energy over the probability
simplex, with equality stated as equality of functions on all microstates. -/
theorem helmholtz_minimum [Nonempty ι] (hT : 0 < T.val) {q : ι → ℝ}
    (hq : IsProbabilityOn univ q) :
    C.helmholtzFreeEnergy kB T ≤ freeEnergyOfLaw C kB T q ∧
      (freeEnergyOfLaw C kB T q = C.helmholtzFreeEnergy kB T ↔ q = C.probability kB T) := by
  have hp := gibbs_isProbabilityOn C kB T
  have hs : SupportIncluded univ q (C.probability kB T) := fun i _ _ => C.probability_pos kB T i
  have scale := mul_pos (mul_pos kB.val_pos (show 0 < (T : ℝ) from hT))
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have gap := freeEnergy_gap_eq_kl C kB T hT hq
  constructor
  · exact sub_nonneg.mp (gap ▸ mul_nonneg scale.le (klDivergence_nonneg hq hp hs))
  · rw [← sub_eq_zero, gap, mul_eq_zero, or_iff_right scale.ne', klDivergence_eq_zero_iff hq hp hs]
    exact ⟨fun h => funext fun i => h i (mem_univ i), fun h i _ => congrFun h i⟩

end FiniteEnsemble

section BinaryMemory

variable (kB : BoltzmannConstant) (T : Temperature)

/-- The official two-level distribution on the Boolean alphabet used by
the reset channel. The false and true symbols label levels zero and one. -/
def gibbsBit (E₀ E₁ : ℝ) : Bool → ℝ :=
  (CanonicalEnsemble.twoState E₀ E₁).probability kB T ∘ finTwoEquiv.symm

theorem gibbsBit_isProbabilityOn (E₀ E₁ : ℝ) :
    IsProbabilityOn univ (gibbsBit kB T E₀ E₁) := by
  simpa [gibbsBit] using
    (gibbs_isProbabilityOn (CanonicalEnsemble.twoState E₀ E₁) kB T).map finTwoEquiv

/-- Express the heat threshold in terms of the equilibrium entropy of
the original two-state system, in the same units as the absorbed heat. -/
theorem gibbsBit_reset_threshold (E₀ E₁ : ℝ) :
    (kB : ℝ) * (T : ℝ) * Real.log 2 * entropy univ (gibbsBit kB T E₀ E₁) =
      (T : ℝ) * (CanonicalEnsemble.twoState E₀ E₁).thermodynamicEntropy kB T := by
  rw [thermodynamicEntropy_eq_physicalEntropy, physicalEntropy, gibbsBit, entropy_relabel]
  ring

/-- The isothermal balance for erasure of a possibly biased Gibbs bit.
The exact threshold gives zero total entropy change in the ideal bath model. -/
theorem gibbsBit_erasure (hT : 0 < T.val) (E₀ E₁ Q : ℝ) :
    let p := gibbsBit kB T E₀ E₁
    let floorHeat := (T : ℝ) * (CanonicalEnsemble.twoState E₀ E₁).thermodynamicEntropy kB T
    (0 ≤ isothermalEntropyChange kB T Q p (resetChannel *ᵥ p) ↔ floorHeat ≤ Q) ∧
      isothermalEntropyChange kB T floorHeat p (resetChannel *ᵥ p) = 0 := by
  dsimp only
  have hp := gibbsBit_isProbabilityOn kB T E₀ E₁
  rw [← gibbsBit_reset_threshold kB T E₀ E₁]
  exact ⟨erasure_heat_iff hp hT kB Q, erasure_heat_saturates hp kB hT⟩

/-- The same threshold can be computed from the mean energy and the partition
function. A common energy offset cancels between these two contributions. -/
theorem gibbsBit_reset_threshold_eq_mean_add_logZ (hT : 0 < T.val) (E₀ E₁ : ℝ) :
    let C := CanonicalEnsemble.twoState E₀ E₁
    (kB : ℝ) * (T : ℝ) * Real.log 2 * entropy univ (gibbsBit kB T E₀ E₁) =
      C.meanEnergy kB T + (kB : ℝ) * (T : ℝ) * Real.log (C.partitionFunction kB T) := by
  dsimp only
  rw [gibbsBit_reset_threshold]
  let C := CanonicalEnsemble.twoState E₀ E₁
  have h := C.helmholtzFreeEnergy_eq_meanEnergy_sub_temp_mul_thermodynamicEntropy kB T hT
    MeasureTheory.Integrable.of_finite
  change -(kB : ℝ) * (T : ℝ) * Real.log (C.partitionFunction kB T) =
    C.meanEnergy kB T - (T : ℝ) * C.thermodynamicEntropy kB T at h
  change (T : ℝ) * C.thermodynamicEntropy kB T = _
  linarith

/-- Common energy offsets leave a degenerate two-state memory exactly fair. -/
theorem gibbsBit_equal_levels (E : ℝ) : gibbsBit kB T E E = fairBit := by
  funext b
  cases b
  · change (CanonicalEnsemble.twoState E E).probability kB T 0 = 1 / 2
    simp [CanonicalEnsemble.twoState_probability_fst]
  · change (CanonicalEnsemble.twoState E E).probability kB T 1 = 1 / 2
    simp [CanonicalEnsemble.twoState_probability_snd]

/-- Reset of an equal-energy canonical bit has the strictly positive
one-bit Landauer floor. -/
theorem equal_energy_landauer (hT : 0 < T.val) (E Q : ℝ) :
    let p := gibbsBit kB T E E
    (0 ≤ isothermalEntropyChange kB T Q p (resetChannel *ᵥ p) ↔
      (kB : ℝ) * (T : ℝ) * Real.log 2 ≤ Q) ∧ 0 < (kB : ℝ) * (T : ℝ) * Real.log 2 := by
  dsimp only
  rw [gibbsBit_equal_levels]
  exact landauer_heat_bound kB.val_pos hT Q

/-- An ordered memory is fully randomized between repairs. Each reset
restores the definite state. Among assignments of heat satisfying the ideal
reset balance at each repair, the least total heat is exactly one Landauer
floor per cycle. This statement concerns the heat of the repairs. -/
theorem cyclic_bit_maintenance (hT : 0 < T.val) (E : ℝ) (n : ℕ) :
    let p := gibbsBit kB T E E
    randomizeBit *ᵥ zeroBit = p ∧ resetChannel *ᵥ p = zeroBit ∧
      IsLeast {total : ℝ | ∃ Q : Fin n → ℝ, (∑ j, Q j) = total ∧
        ∀ j, 0 ≤ isothermalEntropyChange kB T (Q j) p (resetChannel *ᵥ p)}
        ((n : ℝ) * ((kB : ℝ) * (T : ℝ) * Real.log 2)) := by
  let p := gibbsBit kB T E E
  let floorHeat := (kB : ℝ) * (T : ℝ) * Real.log 2
  have equilibrates : randomizeBit *ᵥ zeroBit = p := by
    rw [show p = fairBit from gibbsBit_equal_levels kB T E]
    funext b
    norm_num [Matrix.mulVec, dotProduct, randomizeBit, zeroBit, fairBit, Fintype.sum_bool]
  have budget (Q : ℝ) :
      0 ≤ isothermalEntropyChange kB T Q p (resetChannel *ᵥ p) ↔ floorHeat ≤ Q :=
    (equal_energy_landauer kB T hT E Q).1
  refine ⟨equilibrates, reset_forgets_input (gibbsBit_isProbabilityOn kB T E E), ?_⟩
  constructor
  · exact ⟨fun _ => floorHeat, by simp [floorHeat], fun _ => (budget _).mpr le_rfl⟩
  · rintro total ⟨Q, rfl, feasible⟩
    simpa [floorHeat] using Finset.sum_le_sum (s := (univ : Finset (Fin n)))
      (fun j _ => (budget (Q j)).mp (feasible j))

end BinaryMemory

section DrivenSystem

open MeasureTheory

variable {ι : Type} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
variable (C : CanonicalEnsemble ι) [C.IsFinite] (kB : BoltzmannConstant) (F : ReservoirFlux)

/-- Read the open system's isothermal reservoir on Physlib's absolute scale. -/
def bathTemperature : Temperature :=
  Temperature.ofRealNonneg F.temperature F.temperature_pos.le

variable {q : ℝ → ι → ℝ} {a b : ℝ}

/-- For equal mean energies at the endpoints, a rise in divergence from
equilibrium measures the internal entropy loss. The integrated heat surplus
is exactly temperature times the total entropy production over the interval. -/
theorem isoenergetic_heat_balance (ha : IsProbabilityOn univ (q a))
    (hb : IsProbabilityOn univ (q b))
    (hE : ∑ i, q b i * C.energy i = ∑ i, q a i * C.energy i) :
    let p := C.probability kB (bathTemperature F)
    F.temperature * F.totalChange (fun t => physicalEntropy kB (q t)) a b =
      (∫ t in a..b, F.power t) - (kB : ℝ) * F.temperature * Real.log 2 *
        (klDivergence univ (q b) p - klDivergence univ (q a) p) := by
  let T := bathTemperature F
  have ht : 0 < T.val := F.temperature_pos
  have gap (t : ℝ) (ht' : IsProbabilityOn univ (q t)) :
      (∑ i, q t i * C.energy i) - F.temperature * physicalEntropy kB (q t) -
        C.helmholtzFreeEnergy kB T = (kB : ℝ) * F.temperature * Real.log 2 *
          klDivergence univ (q t) (C.probability kB T) :=
    freeEnergy_gap_eq_kl C kB T ht ht'
  dsimp only
  rw [ReservoirFlux.totalChange, ReservoirFlux.entropyExport, intervalIntegral.integral_div, mul_add,
    ← mul_div_assoc, mul_div_cancel_left₀ _ F.temperature_pos.ne']
  linear_combination gap a ha - gap b hb + hE

/-- A sharp heat budget for maintaining or increasing order at fixed mean
energy. Both endpoints can be out of equilibrium. -/
theorem isoenergetic_secondLaw_iff (ha : IsProbabilityOn univ (q a))
    (hb : IsProbabilityOn univ (q b))
    (hE : ∑ i, q b i * C.energy i = ∑ i, q a i * C.energy i) :
    let p := C.probability kB (bathTemperature F)
    0 ≤ F.totalChange (fun t => physicalEntropy kB (q t)) a b ↔
      (kB : ℝ) * F.temperature * Real.log 2 *
        (klDivergence univ (q b) p - klDivergence univ (q a) p) ≤ ∫ t in a..b, F.power t := by
  dsimp only
  calc
    _ ↔ 0 ≤ F.temperature * F.totalChange (fun t => physicalEntropy kB (q t)) a b :=
      (mul_nonneg_iff_of_pos_left F.temperature_pos).symm
    _ ↔ _ := by rw [isoenergetic_heat_balance C kB F ha hb hE, sub_nonneg]

/-- Starting at equilibrium, reaching any distinct law at the same mean
energy requires strictly positive dissipated heat under the open-system
second law. The law at the final time may have zero-probability states. -/
theorem heat_pos_of_leaving_equilibrium
    (start : q a = C.probability kB (bathTemperature F))
    (finish : q b ≠ C.probability kB (bathTemperature F))
    (hb : IsProbabilityOn univ (q b))
    (hE : ∑ i, q b i * C.energy i = ∑ i, q a i * C.energy i)
    (law : 0 ≤ F.totalChange (fun t => physicalEntropy kB (q t)) a b) :
    0 < ∫ t in a..b, F.power t := by
  let p := C.probability kB (bathTemperature F)
  have hp := gibbs_isProbabilityOn C kB (bathTemperature F)
  have support (r : ι → ℝ) : SupportIncluded univ r p :=
    fun i _ _ => C.probability_pos kB (bathTemperature F) i
  have zero : klDivergence univ (q a) p = 0 := by
    rw [start]
    exact (klDivergence_eq_zero_iff hp hp (support p)).mpr fun _ _ => rfl
  have pos : 0 < klDivergence univ (q b) p := by
    refine lt_of_le_of_ne (klDivergence_nonneg hb hp (support _)) ?_
    intro h
    have same := (klDivergence_eq_zero_iff hb hp (support _)).mp h.symm
    exact finish (funext fun i => same i (mem_univ i))
  have cost := (isoenergetic_secondLaw_iff C kB F (start ▸ hp) hb hE).mp law
  change (kB : ℝ) * F.temperature * Real.log 2 *
    (klDivergence univ (q b) p - klDivergence univ (q a) p) ≤ _ at cost
  rw [zero, sub_zero] at cost
  exact (mul_pos (mul_pos (mul_pos kB.val_pos F.temperature_pos)
    (Real.log_pos (by norm_num))) pos).trans_le cost

end DrivenSystem

end

end DDF.Groundings.PhyslibStatisticalMechanicsBridge
