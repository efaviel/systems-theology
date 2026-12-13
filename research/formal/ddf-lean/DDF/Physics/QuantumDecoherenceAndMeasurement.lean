import DDF.Foundations.InformationAndCoding
import DDF.Physics.QuantumCore
import DDF.Reality.LayeredCategories
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic

/-!
# Open quantum systems and two-port mixing

Density matrices use finite orthonormal bases. A system observable can lose
coherence under restriction even when the full dynamics has an explicit
inverse. For two equally populated, mutually incoherent input ports, the
output intensity in one port gives a mixture of the incident label laws.
All entropies are measured in bits.
-/

namespace DDF.Physics.QuantumDecoherenceAndMeasurement

open Finset Matrix
open scoped Matrix ComplexOrder
open DDF.Foundations.InformationAndCoding
open DDF.Reality.LayeredCategories (SyntacticSystem PhysicalDynamics)

noncomputable section

variable {S E : Type*}

/-- Matrix in the chosen finite basis. A composite basis is indexed by a product. -/
abbrev Operator := DDF.Physics.QuantumCore.Operator

export DDF.Physics.QuantumCore
  (Density IsUnitary evolve trace_power_evolve undo_evolution partialTrace partialTrace_apply
    trace_partialTrace)

namespace Density
export DDF.Physics.QuantumCore.Density
  (ext evolved evolutionEquiv entropyBits entropyBits_evolved reduced)
end Density

section Evolution

variable [Fintype S] [DecidableEq S]

def purity (A : Operator S) : ℂ := (A ^ 2).trace

theorem purity_evolve {U : Operator S} (hU : IsUnitary U) (A : Operator S) :
    purity (evolve U A) = purity A :=
  trace_power_evolve hU A 2

/-- A legal transition is any unitary change of density matrix on the closed system. -/
def closedSystem (S : Type*) [Fintype S] [DecidableEq S] : SyntacticSystem where
  Token := Density S
  follows ρ σ := ∃ U : Operator S, IsUnitary U ∧ σ.matrix = evolve U ρ.matrix

def unitaryDynamics (U : Operator S) (hU : IsUnitary U) : PhysicalDynamics (closedSystem S) ℂ where
  step ρ := ρ.evolved U hU
  legal _ := ⟨U, hU, rfl⟩
  charge ρ := purity ρ.matrix
  conserved ρ := purity_evolve hU ρ.matrix

theorem purity_iterate {U : Operator S} (hU : IsUnitary U) (n : ℕ) (ρ : Density S) :
    purity (((unitaryDynamics U hU).step^[n] ρ).matrix) = purity ρ.matrix :=
  (unitaryDynamics U hU).charge_iterate n ρ

end Evolution

def projector (v : S → ℂ) : Operator S := vecMulVec v (star v)

/-- A normalized ket gives a positive trace-one density and an idempotent projector. -/
def pureState [Fintype S] (v : S → ℂ) (hv : v ⬝ᵥ star v = 1) : Density S where
  matrix := projector v
  positive := posSemidef_vecMulVec_self_star v
  trace_one := (trace_vecMulVec _ _).trans hv

theorem projector_purity [Fintype S] [DecidableEq S] {v : S → ℂ} (hv : v ⬝ᵥ star v = 1) :
    purity (projector v) = 1 := by
  rw [purity, pow_two, projector, vecMulVec_mul_vecMulVec, dotProduct_comm (star v) v,
    hv, one_smul, trace_vecMulVec, hv]

/-- The off-diagonal multiplier is the overlap of the two conditional probe kets. -/
theorem partialTrace_tagged [Fintype E] (v : S → ℂ) (probe : S → E → ℂ) (i j : S) :
    partialTrace (projector (fun z : S × E ↦ v z.1 * probe z.1 z.2)) i j =
      v i * star (v j) * (probe i ⬝ᵥ star (probe j)) := by
  simp only [partialTrace_apply, projector, vecMulVec_apply, Pi.star_apply, star_mul,
    dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

section QubitProbe

/-- The relative sign selects the two orthogonal qubit superpositions. -/
def amplitude : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

private theorem amplitude_star : star amplitude = amplitude := by simp [amplitude]

private theorem amplitude_sq : amplitude * amplitude = 1 / 2 := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 2 : ℝ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [amplitude, ← _root_.mul_inv_rev, h, one_div]

def qubitKet (minus : Bool) (i : Bool) : ℂ := if minus && i then -amplitude else amplitude

theorem qubitKet_normalized (m : Bool) : qubitKet m ⬝ᵥ star (qubitKet m) = 1 := by
  have hc : (starRingEnd ℂ) amplitude = amplitude := amplitude_star
  cases m <;> norm_num [dotProduct, Fintype.sum_bool, qubitKet, amplitude_star, amplitude_sq, hc]

def qubitState (m : Bool) : Density Bool := pureState (qubitKet m) (qubitKet_normalized m)

theorem initial_coherence : (qubitState false).matrix false true = 1 / 2 := by
  simp [qubitState, pureState, projector, vecMulVec_apply, qubitKet, amplitude_star, amplitude_sq]

/-- Controlled NOT acts on the system bit and a probe initially in basis state zero. -/
def copyGate : Equiv.Perm (Bool × Bool) where
  toFun z := (z.1, z.1 ^^ z.2)
  invFun z := (z.1, z.1 ^^ z.2)
  left_inv := by rintro ⟨i, e⟩; cases i <;> cases e <;> rfl
  right_inv := by rintro ⟨i, e⟩; cases i <;> cases e <;> rfl

theorem copyGate_unitary : IsUnitary (copyGate.permMatrix ℂ) := by
  rw [IsUnitary, conjTranspose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]

def readyProbe (A : Operator Bool) : Operator (Bool × Bool) :=
  fun i j ↦ if i.2 = false ∧ j.2 = false then A i.1 j.1 else 0

theorem partialTrace_ready (A : Operator Bool) : partialTrace (readyProbe A) = A := by
  ext i j
  simp [partialTrace_apply, readyProbe]

def coupled (A : Operator Bool) := evolve (copyGate.permMatrix ℂ) (readyProbe A)

theorem coupled_apply (A : Operator Bool) (i j : Bool × Bool) :
    coupled A i j = if i.1 = i.2 ∧ j.1 = j.2 then A i.1 j.1 else 0 := by
  unfold coupled evolve
  rw [conjTranspose_permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  obtain ⟨i, e⟩ := i
  obtain ⟨j, f⟩ := j
  cases i <;> cases e <;> cases j <;> cases f <;> rfl

/-- Keeping the full probe retains the entangled ket and its relative phase. -/
def bellKet (m : Bool) (z : Bool × Bool) : ℂ := if z.1 = z.2 then qubitKet m z.1 else 0

theorem coupled_qubit (m : Bool) : coupled (qubitState m).matrix = projector (bellKet m) := by
  ext ⟨i, e⟩ ⟨j, f⟩
  rw [coupled_apply]
  by_cases hi : i = e <;> by_cases hj : j = f <;>
    simp [hi, hj, bellKet, projector, qubitState, pureState, vecMulVec_apply]

theorem bell_normalized (m : Bool) : bellKet m ⬝ᵥ star (bellKet m) = 1 := by
  simpa [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, bellKet] using qubitKet_normalized m

/-- Discarding the probe implements dephasing in the computational basis for every input. -/
theorem reduced_coupled (A : Operator Bool) :
    partialTrace (coupled A) = diagonal (fun i ↦ A i i) := by
  ext i j
  cases i <;> cases j <;> simp [partialTrace_apply, coupled_apply, diagonal]

def mixedQubit : Operator Bool := diagonal (fun _ ↦ 1 / 2)

theorem reduced_bell (m : Bool) : partialTrace (projector (bellKet m)) = mixedQubit := by
  rw [← coupled_qubit, reduced_coupled]
  apply congrArg diagonal
  funext i
  cases m <;> cases i <;>
    simp [qubitState, pureState, projector, vecMulVec_apply, qubitKet, amplitude_star, amplitude_sq]

theorem decoherence_purities (m : Bool) :
    purity (qubitState m).matrix = 1 ∧ purity (projector (bellKet m)) = 1 ∧
    purity (partialTrace (projector (bellKet m))) = 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by
  refine ⟨projector_purity (qubitKet_normalized m), projector_purity (bell_normalized m), ?_,
    by norm_num⟩
  rw [reduced_bell, purity, mixedQubit, pow_two, diagonal_mul_diagonal, trace_diagonal]
  norm_num [Fintype.sum_bool]

/-- Phase is accessible in the joint density, even though its reduced coherence vanishes. -/
theorem bell_phase_collision :
    projector (bellKet false) ≠ projector (bellKet true) ∧
    partialTrace (projector (bellKet false)) = partialTrace (projector (bellKet true)) := by
  refine ⟨fun h ↦ ?_, (reduced_bell false).trans (reduced_bell true).symm⟩
  have hij := congrArg (fun A : Operator (Bool × Bool) ↦ A (false, false) (true, true)) h
  norm_num [projector, vecMulVec_apply, bellKet, qubitKet, amplitude_star, amplitude_sq] at hij

/-- The same coupling recovers the incident coherence when its adjoint is applied
before discarding the probe. -/
theorem restored_coherence :
    partialTrace (projector (bellKet false)) false true = 0 ∧
    partialTrace (evolve (copyGate.permMatrix ℂ)ᴴ (projector (bellKet false))) false true =
      1 / 2 := by
  constructor
  · simp [reduced_bell, mixedQubit, diagonal]
  · rw [← coupled_qubit, coupled, undo_evolution copyGate_unitary, partialTrace_ready,
      initial_coherence]

/-- Any apparatus whose record is formed from the reduced state loses the relative sign,
even if it amplifies the record into arbitrarily many copies. -/
theorem no_pointer_decoder {Record : Type*} (record : Operator Bool → Record) :
    ¬ ∃ decode : Record → Bool, ∀ m, decode (record (partialTrace (projector (bellKet m)))) = m :=
  no_readout_of_collision (observe := fun m ↦ record (partialTrace (projector (bellKet m))))
    (target := id) (congrArg record bell_phase_collision.2) Bool.false_ne_true

/-- To observe the probe itself, put its index first and trace out the system. -/
def probeMarginal (A : Operator (Bool × Bool)) : Operator Bool :=
  partialTrace (A.submatrix Prod.swap Prod.swap)

theorem probeMarginal_bell (m : Bool) : probeMarginal (projector (bellKet m)) = mixedQubit := by
  have swap : (projector (bellKet m)).submatrix Prod.swap Prod.swap = projector (bellKet m) := by
    ext ⟨i, e⟩ ⟨j, f⟩
    cases i <;> cases e <;> cases j <;> cases f <;>
      simp [submatrix_apply, projector, vecMulVec_apply, bellKet]
  rw [probeMarginal, swap, reduced_bell]

/-- A macroscopic register with any positive number of copies of the measured bit. -/
abbrev PointerWord (n : ℕ) := Fin (n + 1) → Bool

def repeatedBit (n : ℕ) (b : Bool) : PointerWord n := fun _ ↦ b

/-- Born probabilities for a probe readout followed by deterministic copying. -/
def recordMass (A : Operator (Bool × Bool)) (n : ℕ) (w : PointerWord n) : ℝ :=
  ∑ b : Bool, if repeatedBit n b = w then (probeMarginal A b b).re else 0

theorem amplified_bell_records (m : Bool) (n : ℕ) :
    IsProbabilityOn univ (recordMass (projector (bellKet m)) n) ∧
    ∀ w, recordMass (projector (bellKet m)) n w =
      if w = repeatedBit n false ∨ w = repeatedBit n true then 1 / 2 else 0 := by
  have hd : repeatedBit n false ≠ repeatedBit n true := fun h ↦ Bool.false_ne_true (congrFun h 0)
  have weights (b : Bool) : (probeMarginal (projector (bellKet m)) b b).re = 1 / 2 := by
    rw [probeMarginal_bell]
    norm_num [mixedQubit]
  refine ⟨⟨fun w _ ↦ Finset.sum_nonneg (fun b _ ↦ ite_nonneg (by rw [weights]; norm_num) le_rfl),
    ?_⟩, ?_⟩
  · unfold recordMass
    rw [Finset.sum_comm]
    norm_num [weights]
  · intro w
    simp only [recordMass, weights, Fintype.sum_bool]
    by_cases h₀ : w = repeatedBit n false <;> by_cases h₁ : w = repeatedBit n true <;>
      simp_all [eq_comm]

theorem amplified_record_irreversible (n : ℕ) :
    ¬ ∃ recover : (PointerWord n → ℝ) → Bool,
      ∀ m, recover (recordMass (projector (bellKet m)) n) = m := by
  apply no_readout_of_collision (target := id) (x := false) (y := true) _ Bool.false_ne_true
  exact funext fun w ↦ ((amplified_bell_records false n).2 w).trans
    ((amplified_bell_records true n).2 w).symm

end QubitProbe

section PortEntropy

variable {α : Type*} [Fintype α]

/-- The transmitted fraction of the first law and the reflected fraction of the second. -/
def mix (p : ℝ) (a b : α → ℝ) (x : α) : ℝ := p * a x + (1 - p) * b x

theorem mix_isProbabilityOn {p : ℝ} (hp : p ∈ Set.Icc 0 1) {a b : α → ℝ}
    (ha : IsProbabilityOn univ a) (hb : IsProbabilityOn univ b) :
    IsProbabilityOn univ (mix p a b) := by
  refine ⟨fun x hx ↦ add_nonneg (mul_nonneg hp.1 (ha.1 x hx))
    (mul_nonneg (sub_nonneg.mpr hp.2) (hb.1 x hx)), ?_⟩
  simp only [mix, Finset.sum_add_distrib, ← Finset.mul_sum, ha.2, hb.2, mul_one]
  ring

/-- One differing atom supplies the strict term in the finite Jensen inequality.
Zero probabilities, including disjoint supports, are admitted. -/
theorem entropy_mix_strict {p : ℝ} (hp : 0 < p) (hq : p < 1) {a b : α → ℝ}
    (ha : IsProbabilityOn univ a) (hb : IsProbabilityOn univ b) (hab : a ≠ b) :
    p * entropy univ a + (1 - p) * entropy univ b < entropy univ (mix p a b) := by
  have hq' := sub_pos.mpr hq
  have hw : p + (1 - p) = 1 := by ring
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold entropy
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · intro x hx
    have h := Real.strictConcaveOn_negMulLog.concaveOn.2 (ha.1 x hx) (hb.1 x hx) hp.le hq'.le hw
    simpa only [entropyTerm, mix, smul_eq_mul, ← mul_div_assoc, ← add_div] using
      div_le_div_of_nonneg_right h hlog.le
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp hab
    refine ⟨x, mem_univ _, ?_⟩
    have h := Real.strictConcaveOn_negMulLog.2 (ha.1 x (mem_univ _)) (hb.1 x (mem_univ _))
      hx hp hq' hw
    simpa only [entropyTerm, mix, smul_eq_mul, ← mul_div_assoc, ← add_div] using
      div_lt_div_of_pos_right h hlog

/-- For normalized inputs and a physical transmissivity these are all the
cases in which a single port gains entropy over its weighted incident baseline. -/
theorem entropy_mix_gain_iff {p : ℝ} (hp : p ∈ Set.Icc 0 1) {a b : α → ℝ}
    (ha : IsProbabilityOn univ a) (hb : IsProbabilityOn univ b) :
    p * entropy univ a + (1 - p) * entropy univ b < entropy univ (mix p a b) ↔
      0 < p ∧ p < 1 ∧ a ≠ b := by
  refine ⟨fun gain ↦ ?_, fun ⟨h, k, d⟩ ↦ entropy_mix_strict h k ha hb d⟩
  obtain h | h := hp.1.eq_or_lt
  · subst p
    have endpoint : mix 0 a b = b := funext fun x ↦ by simp [mix]
    simp [endpoint] at gain
  obtain k | k := hp.2.eq_or_lt
  · subst p
    have endpoint : mix 1 a b = a := funext fun x ↦ by simp [mix]
    simp [endpoint] at gain
  refine ⟨h, k, ?_⟩
  rintro rfl
  have same : mix p a a = a := funext fun x ↦ by unfold mix; ring
  rw [same] at gain
  linarith

/-- Mutually incoherent input laws can both have full support and still give a strict gain. -/
theorem quarter_port_witness :
    ∃ a b : Bool → ℝ, IsProbabilityOn univ a ∧ IsProbabilityOn univ b ∧
      (∀ x, 0 < a x ∧ 0 < b x) ∧ mix (1 / 2) a b = fairBit ∧
      (1 / 2) * entropy univ a + (1 / 2) * entropy univ b < 1 := by
  let a := bscRow (1 / 4) false
  let b := bscRow (1 / 4) true
  have hq : (1 / 4 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hm : mix (1 / 2) a b = fairBit := by
    funext x
    cases x <;> norm_num [mix, a, b, bscRow, fairBit]
  have hd : a ≠ b := fun h ↦ by have := congrFun h false; norm_num [a, b, bscRow] at this
  refine ⟨a, b, bscRow_isProbabilityOn hq _, bscRow_isProbabilityOn hq _, ?_, hm, ?_⟩
  · intro x
    cases x <;> norm_num [a, b, bscRow]
  · have h := entropy_mix_strict (p := 1 / 2) (by norm_num) (by norm_num)
      (bscRow_isProbabilityOn hq _) (bscRow_isProbabilityOn hq _) hd
    rw [hm, entropy_fairBit] at h
    linarith

/-- An initially fair port loses entropy even as the output exceeds the weighted
input entropy. Its partner is a fully supported, biased binary source. -/
theorem fair_port_can_decrease :
    let b := bscRow (1 / 4) false
    let c := mix (1 / 2) fairBit b
    (1 / 2) * entropy univ fairBit + (1 / 2) * entropy univ b < entropy univ c ∧
      entropy univ c < entropy univ fairBit := by
  have hb := bscRow_isProbabilityOn (ε := 1 / 4) (by constructor <;> norm_num) false
  have hd : fairBit ≠ bscRow (1 / 4) false := by
    intro h
    have hx := congrFun h true
    norm_num [fairBit, bscRow] at hx
  have half : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  constructor
  · have gain := entropy_mix_strict (p := 1 / 2) (by norm_num) (by norm_num)
      fairBit_isProbabilityOn hb hd
    linarith
  · rw [entropy_fairBit, entropy_bool_eq (mix_isProbabilityOn half fairBit_isProbabilityOn hb).2,
      binaryEntropy, div_lt_iff₀ (Real.log_pos (by norm_num)), one_mul]
    apply Real.binEntropy_lt_log_two.mpr
    norm_num [mix, bscRow, fairBit]

end PortEntropy

section ClassicalRouting

variable {α : Type*} [Fintype α]

/-- A classical lossless router either transmits both labels or exchanges them.
The switch setting is retained as part of the joint outcome. -/
def route (α : Type*) : Equiv.Perm (α × (α × Bool)) where
  toFun z := if z.2.2 then (z.2.1, z.1, true) else z
  invFun z := if z.2.2 then (z.2.1, z.1, true) else z
  left_inv := by rintro ⟨x, y, k⟩; cases k <;> rfl
  right_inv := by rintro ⟨x, y, k⟩; cases k <;> rfl

def routingInput (p : ℝ) (J : α × α → ℝ) (z : α × (α × Bool)) : ℝ :=
  (if z.2.2 then 1 - p else p) * J (z.1, z.2.1)

def routed (p : ℝ) (J : α × α → ℝ) := routingInput p J ∘ (route α).symm

theorem routed_probability {p : ℝ} (hp : p ∈ Set.Icc 0 1) {J : α × α → ℝ}
    (hJ : IsProbabilityOn univ J) : IsProbabilityOn univ (routed p J) := by
  have hsum (x y : α) : ∑ k : Bool, routingInput p J (x, y, k) = J (x, y) := by
    simp [routingInput]
    ring
  have hin : IsProbabilityOn univ (routingInput p J) := by
    refine ⟨fun z _ ↦ mul_nonneg (ite_nonneg (sub_nonneg.mpr hp.2) hp.1)
      (hJ.1 _ (mem_univ _)), ?_⟩
    simpa only [Fintype.sum_prod_type, hsum] using hJ.2
  exact ⟨fun _ _ ↦ hin.1 _ (mem_univ _), ((route α).symm.sum_comp _).trans hin.2⟩

theorem routed_firstMarginal (p : ℝ) (J : α × α → ℝ) :
    firstMarginal (routed p J) = mix p (firstMarginal J) (secondMarginal J) := by
  funext x
  simp [firstMarginal, secondMarginal, mix, routed, route, routingInput, Fintype.sum_prod_type,
    Finset.sum_add_distrib, ← Finset.mul_sum, add_comm]

/-- For a bijective router the full Shannon entropy in bits is fixed, even with
correlated incident labels. Reading one port can nevertheless give a strict gain. -/
theorem routed_joint_and_port_entropy {p : ℝ} (hp : 0 < p) (hq : p < 1) {J : α × α → ℝ}
    (hJ : IsProbabilityOn univ J) (hd : firstMarginal J ≠ secondMarginal J) :
    entropy univ (routed p J) = entropy univ (routingInput p J) ∧
    p * entropy univ (firstMarginal J) + (1 - p) * entropy univ (secondMarginal J) <
      entropy univ (firstMarginal (routed p J)) := by
  refine ⟨entropy_relabel (route α) _, ?_⟩
  rw [routed_firstMarginal]
  exact entropy_mix_strict hp hq (firstMarginal_isProbabilityOn hJ)
    (secondMarginal_isProbabilityOn hJ) hd

end ClassicalRouting

section BeamSplitter

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A real phase convention for a lossless two-mode amplitude rotation. -/
def splitter (p : ℝ) : Operator Bool := fun i j ↦
  if i = j then (Real.sqrt p : ℂ)
  else if i then -(Real.sqrt (1 - p) : ℂ) else (Real.sqrt (1 - p) : ℂ)

private theorem sqrt_amplitude_sq {r : ℝ} (h : 0 ≤ r) :
    (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = r := by exact_mod_cast Real.mul_self_sqrt h

theorem splitter_unitary {p : ℝ} (hp : p ∈ Set.Icc 0 1) : IsUnitary (splitter p) := by
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.mul_apply, conjTranspose_apply, splitter,
      sqrt_amplitude_sq hp.1, sqrt_amplitude_sq (sub_nonneg.mpr hp.2)] <;> ring

/-- The device acts on the two paths in the same way for every label. -/
def labelledSplitter (α : Type*) [DecidableEq α] (p : ℝ) : Operator (Bool × α) :=
  blockDiagonal fun _ ↦ splitter p

theorem labelledSplitter_unitary {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    IsUnitary (labelledSplitter α p) := by
  rw [IsUnitary, labelledSplitter, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
  simp only [show (splitter p)ᴴ * splitter p = 1 from splitter_unitary hp]
  exact blockDiagonal_one

/-- Each input port carries half the incident flux. The internal label laws can differ. -/
def incidentWeight (a b : α → ℝ) (x : α) (port : Bool) : ℝ :=
  (if port then b x else a x) / 2

def incident (a b : Source α) : Density (Bool × α) where
  matrix := blockDiagonal fun x ↦ diagonal (fun i ↦ (incidentWeight a.mass b.mass x i : ℂ))
  positive := by
    rw [blockDiagonal_diagonal]
    apply PosSemidef.diagonal
    intro ⟨i, x⟩
    apply Complex.zero_le_real.mpr
    cases i <;> apply div_nonneg _ (by norm_num)
    · exact a.isProbabilityOn.1 x (mem_univ x)
    · exact b.isProbabilityOn.1 x (mem_univ x)
  trace_one := by
    rw [trace_blockDiagonal]
    simp only [trace_diagonal, Fintype.sum_bool, incidentWeight, Bool.false_eq_true,
      ite_false, ite_true, ← Complex.ofReal_sum]
    norm_cast
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
      a.isProbabilityOn.2, b.isProbabilityOn.2]
    norm_num

def outgoing {p : ℝ} (hp : p ∈ Set.Icc 0 1) (a b : Source α) : Density (Bool × α) :=
  (incident a b).evolved _ (labelledSplitter_unitary hp)

/-- Born joint mass of detecting the specified port and label after the rotation. -/
def detected (ρ : Density (Bool × α)) (i : Bool) (x : α) : ℝ := (ρ.matrix (i, x) (i, x)).re

private theorem splitter_intensity {p : ℝ} (hp : p ∈ Set.Icc 0 1) (a b : ℝ) (i : Bool) :
    (evolve (splitter p) (diagonal (fun j : Bool ↦ (((if j then b else a) / 2 : ℝ) : ℂ)))) i i =
      (((if i then p * b + (1 - p) * a else p * a + (1 - p) * b) / 2 : ℝ) : ℂ) := by
  have ht : (Real.sqrt p : ℂ) ^ 2 = p := by rw [sq, sqrt_amplitude_sq hp.1]
  have hr : (Real.sqrt (1 - p) : ℂ) ^ 2 = 1 - (p : ℂ) := by
    rw [sq, sqrt_amplitude_sq (sub_nonneg.mpr hp.2), Complex.ofReal_sub, Complex.ofReal_one]
  rw [evolve, Matrix.mul_apply]
  cases i <;> simp [conjTranspose_apply, splitter] <;> ring_nf <;> rw [ht, hr] <;> ring

theorem detected_outgoing {p : ℝ} (hp : p ∈ Set.Icc 0 1) (a b : Source α) (i : Bool) (x : α) :
    detected (outgoing hp a b) i x =
      (if i then mix p b.mass a.mass x else mix p a.mass b.mass x) / 2 := by
  unfold detected outgoing Density.evolved incident labelledSplitter evolve
  simp only [blockDiagonal_conjTranspose, ← blockDiagonal_mul, blockDiagonal_apply_eq]
  exact congrArg Complex.re (splitter_intensity hp (a.mass x) (b.mass x) i)

theorem outgoing_port_mass {p : ℝ} (hp : p ∈ Set.Icc 0 1) (a b : Source α) (i : Bool) :
    ∑ x, detected (outgoing hp a b) i x = 1 / 2 := by
  simp only [detected_outgoing, ← Finset.sum_div]
  cases i
  · simp [(mix_isProbabilityOn hp a.isProbabilityOn b.isProbabilityOn).2]
  · simp [(mix_isProbabilityOn hp b.isProbabilityOn a.isProbabilityOn).2]

/-- Label distribution at a port, conditioned on a detection there. -/
def portLaw (ρ : Density (Bool × α)) (i : Bool) (x : α) : ℝ :=
  detected ρ i x / ∑ y, detected ρ i y

theorem output_port_law {p : ℝ} (hp : p ∈ Set.Icc 0 1) (a b : Source α) (i : Bool) :
    portLaw (outgoing hp a b) i = if i then mix p b.mass a.mass else mix p a.mass b.mass := by
  funext x
  rw [portLaw, outgoing_port_mass, detected_outgoing]
  cases i <;> simp

/-- One physical device preserves the joint spectral entropy and produces the
strict port inequality for two different laws and nonzero transmission and reflection. -/
theorem lossless_splitter_entropy {p : ℝ} (hp : 0 < p) (hq : p < 1)
    (a b : Source α) (hd : a.mass ≠ b.mass) :
    let out := outgoing ⟨hp.le, hq.le⟩ a b
    out.entropyBits = (incident a b).entropyBits ∧
      p * entropy univ a.mass + (1 - p) * entropy univ b.mass < entropy univ (portLaw out false) ∧
      p * entropy univ b.mass + (1 - p) * entropy univ a.mass < entropy univ (portLaw out true) := by
  dsimp only
  refine ⟨(incident a b).entropyBits_evolved _, ?_, ?_⟩
  · rw [output_port_law]
    exact entropy_mix_strict hp hq a.isProbabilityOn b.isProbabilityOn hd
  · rw [output_port_law]
    exact entropy_mix_strict hp hq b.isProbabilityOn a.isProbabilityOn hd.symm

end BeamSplitter

end

end DDF.Physics.QuantumDecoherenceAndMeasurement
