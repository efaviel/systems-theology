import DDF.FrontierDiscovery.QuantumChannelRedressAndPetzRecovery
import DDF.FrontierDiscovery.MultipartiteEntanglementMonogamyAndHolism
import DDF.FrontierDiscovery.QuantumThermodynamicUncertaintyRelation
import DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
import DDF.FrontierDiscovery.QuantumContextualityKochenSpeckerAndRealism
import DDF.FrontierDiscovery.AlgorithmicEntropyAndMaxwellsDemonLimits
import DDF.FrontierDiscovery.NonCommutativeOperatorInequalitiesAndTraceBounds
import DDF.Reality.GroundAndContingency
import DDF.Reality.TimeCausationAndPersistence
import DDF.PhysicsAndCosmology
import DDF.DeepReality.BGVGeodesicIncompleteness
import DDF.DeepReality.NonEquilibriumFluctuationTheorems
import DDF.Groundings.PhyslibRelativityCausalityBridge
import DDF.Foundations.InformationAndCoding

/-!
# Physical observations, recovery and causal reconstruction

A common observation can constrain several descriptions of the same system.
The bridges below specify which data each description retains and which
conclusions follow from those data.
-/

namespace DDF.UnifiedReality.DomainSynthesisBridges.QuantumAndPhysicsBridge

noncomputable section

universe u v w

open DDF.Foundations.InformationAndCoding
open scoped BigOperators

section Contexts

open DDF.Reality.GroundAndContingency
open DDF.FrontierDiscovery.QuantumContextualityKochenSpeckerAndRealism

/-- Each context record supports the same dependent along a grounding path.
A record warrants its reported value in every world in which it exists. -/
def JointWarrant {W E I V : Type*} (F : GroundingFrame W E) (e : E)
    (profile : W → I → V) (target : I → V) : Prop :=
  ∃ record : I → E,
    (∀ i, Relation.ReflTransGen F.sustains (record i) e) ∧
    ∀ w i, F.existsAt w (record i) → profile w i = target i

/-- Different contexts have different records. Each record is separate from
the dependent and reaches it along at least one sustaining edge. -/
def StrictJointWarrant {W E I V : Type*} (F : GroundingFrame W E) (e : E)
    (profile : W → I → V) (target : I → V) : Prop :=
  ∃ record : I ↪ E, (∀ i, record i ≠ e) ∧
    (∀ i, Relation.TransGen F.sustains (record i) e) ∧
    ∀ w i, F.existsAt w (record i) → profile w i = target i

theorem StrictJointWarrant.toJointWarrant {W E I V : Type*} {F : GroundingFrame W E}
    {e : E} {profile : W → I → V} {target : I → V}
    (h : StrictJointWarrant F e profile target) : JointWarrant F e profile target := by
  obtain ⟨record, _, path, sound⟩ := h
  exact ⟨record, fun i => (path i).to_reflTransGen, sound⟩

/-- Finite evidence needs one entity per context plus the dependent itself. -/
theorem StrictJointWarrant.card_lt {W E I V : Type*} [Fintype I] [Fintype E]
    {F : GroundingFrame W E} {e : E} {profile : W → I → V} {target : I → V}
    (h : StrictJointWarrant F e profile target) : Fintype.card I < Fintype.card E := by
  obtain ⟨record, separate, _, _⟩ := h
  exact Fintype.card_lt_of_injective_of_notMem record record.injective
    (fun ⟨i, hi⟩ => separate i hi : e ∉ Set.range record)

private theorem profile_of_warrant {W E I V : Type*} {F : GroundingFrame W E}
    (law : GroundingAdequacy F) {e : E} {profile : W → I → V} {target : I → V}
    (actual : F.existsAt F.actual e) (warrant : JointWarrant F e profile target) :
    profile F.actual = target := by
  obtain ⟨record, path, sound⟩ := warrant
  exact funext fun i => sound F.actual i (law.supports_path F (path i) F.actual actual)

/-- Operator products and eigenvalues give the targets. No actually supported
family of context-independent sign records can certify all of either target. -/
def GroundedContextLimits : Prop :=
  (∀ k, triple (squareLine magicSquare k) = ((squareTarget k : ℤ) : ℂ) • (1 : TwoQubit)) ∧
  (∀ k, (ghzOperator k).mulVec ghzState = ((ghzTarget k : ℤ) : ℂ) • ghzState) ∧
  ∀ {W : Type u} {E : Type v} (F : GroundingFrame W E), GroundingAdequacy F →
    ∀ e, F.existsAt F.actual e →
      (∀ values : W → SquareAssignment,
        ¬ JointWarrant F e (fun w => squareProfile (values w)) squareTarget) ∧
      (∀ values : W → LocalAssignment,
        ¬ JointWarrant F e (fun w => localProfile (values w)) ghzTarget)

theorem grounded_context_limits : GroundedContextLimits.{u,v} := by
  refine ⟨square_product_sign, ghz_eigen_sign, ?_⟩
  intro W E F law e actual
  exact ⟨fun values cert => no_noncontextual_magic_square
      ⟨values F.actual, profile_of_warrant law actual cert⟩,
    fun values cert => no_local_ghz ⟨values F.actual, profile_of_warrant law actual cert⟩⟩

/-- The contextuality obstruction also applies when every record is distinct
and has a positive-length path to the dependent. -/
theorem strict_grounded_context_limits {W E : Type*} (F : GroundingFrame W E)
    (law : GroundingAdequacy F) (e : E) (actual : F.existsAt F.actual e) :
    (∀ values : W → SquareAssignment,
      ¬ StrictJointWarrant F e (fun w => squareProfile (values w)) squareTarget) ∧
    (∀ values : W → LocalAssignment,
      ¬ StrictJointWarrant F e (fun w => localProfile (values w)) ghzTarget) := by
  obtain ⟨square, ghz⟩ := grounded_context_limits.2.2 F law e actual
  exact ⟨fun values h => square values h.toJointWarrant,
    fun values h => ghz values h.toJointWarrant⟩

end Contexts

section Correlations

open DDF.Physics.QuantumEntanglementAndBellInequality (Density)
open DDF.FrontierDiscovery.MultipartiteEntanglementMonogamyAndHolism
open DDF.Reality.GroundAndContingency (Possibly)

/-- Vary the three-qubit preparation with the local measurement menu held fixed. -/
def fixedMenu (ρ : Density ThreeQubits) : Correlations :=
  quantumCorrelations ρ bisectorSpin axisSpin axisSpin

def CorrelationLimits : Prop :=
  (∀ {ι : Type u} {κ : Type v} {ν : Type w} [Fintype ι] [Fintype κ] [Fintype ν]
      [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]
      (ρ : Density ((ι × κ) × ν)) (A : Bool → Spin ι) (B : Bool → Spin κ) (C : Bool → Spin ν),
    let E := quantumCorrelations ρ A B C
    E.S_AB ^ 2 + E.S_AC ^ 2 ≤ 8 ∧ (2 < |E.S_AB| → |E.S_AC| < 2)) ∧
  ∀ (ρ : Density ThreeQubits) (t : ℝ),
    Possibly (fun x y => (fixedMenu y).S_AB = (fixedMenu x).S_AB) ρ
      (fun y => (fixedMenu y).S_AC = t) ↔ (fixedMenu ρ).S_AB ^ 2 + t ^ 2 ≤ 8

theorem correlation_limits : CorrelationLimits.{u,v,w} := by
  constructor
  · intro ι κ ν _ _ _ _ _ _ ρ A B C
    let E := quantumCorrelations ρ A B C
    have disk : E.S_AB ^ 2 + E.S_AC ^ 2 ≤ 8 := quantum_toner_verstraete ρ A B C
    refine ⟨disk, ?_⟩
    change 2 < |E.S_AB| → |E.S_AC| < 2
    intro violation
    by_contra! large
    have hab : (2 : ℝ) ^ 2 < |E.S_AB| ^ 2 := by gcongr
    have hac : (2 : ℝ) ^ 2 ≤ |E.S_AC| ^ 2 := by gcongr
    rw [sq_abs] at hab hac
    linarith
  · intro ρ t
    exact three_qubit_scores_iff (fixedMenu ρ).S_AB t

end Correlations

section Redress

open DDF.Interop.MathlibKLDataProcessing (outputMass)
open DDF.FrontierDiscovery.QuantumChannelRedressAndPetzRecovery

/-- The source and every channel row are bundled probability laws. The observable
deficit is computed from the coding layer's KL in bits. -/
def ChannelRedress : Prop :=
  ∀ {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (p q : Source X) (rows : X → Source Y), (∀ x, 0 < p.mass x) →
    let W := fun x => (rows x).mass
    let missing := (klDivergence Finset.univ q.mass p.mass -
      klDivergence Finset.univ (outputMass q.mass W) (outputMass p.mass W)) * Real.log 2
    (missing = 0 ↔ recover p.mass W q.mass = q.mass) ∧
      2 * tv q.mass (recover p.mass W q.mass) ^ 2 ≤ missing

private theorem kl_bits_to_nats {Z : Type*} [Fintype Z] (a b : Z → ℝ) :
    klDivergence Finset.univ a b * Real.log 2 = kl a b :=
  div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

theorem channel_redress : ChannelRedress.{u,v} := by
  intro X Y _ _ p q rows positive
  let W := fun x => (rows x).mass
  have channel : IsChannel W := fun x => (rows x).isProbabilityOn
  dsimp only
  simp only [sub_mul, kl_bits_to_nats, sub_eq_zero]
  exact ⟨petz_exact_recovery_iff p.isProbabilityOn positive channel q.isProbabilityOn,
    recovery_pinsker p.isProbabilityOn positive channel q.isProbabilityOn⟩

end Redress

section Thermodynamics

open DDF.Interop.MathlibKLDataProcessing (outputMass)
open DDF.FrontierDiscovery.QuantumThermodynamicUncertaintyRelation
open DDF.FrontierDiscovery.AlgorithmicEntropyAndMaxwellsDemonLimits
open DDF.FrontierDiscovery.QuantumChannelRedressAndPetzRecovery

/-- Reversing a positive source on trajectory labels supplies the TUR path law. -/
def sourcePathLaw {Ω : Type*} [Fintype Ω] (q : Source Ω) (rev : Ω ≃ Ω)
    (twice : Function.Involutive rev) (positive : ∀ z, 0 < q.mass z) : PathLaw Ω where
  reverse := rev
  involutive := twice
  mass := q.mass
  positive := positive
  normalized := q.isProbabilityOn.2

/-- Work whose dimensionless feedback excess is the negative path entropy
production. Its work gap therefore has the same units and law as channel loss. -/
def pathWork {X M : Type*} [Fintype X] [Fintype M] (P : PathLaw (X × M))
    (β drop : ℝ) (z : X × M) : ℝ :=
  drop + (pointInfo P.mass z - P.sigma z) / β

/-- Dimensionless shortfall in mean extracted work, including the information
available from the readout. -/
def feedbackGap {X M : Type*} [Fintype X] [Fintype M] (p : X × M → ℝ)
    (β drop : ℝ) (work : X × M → ℝ) : ℝ :=
  mutualInformation p * Real.log 2 - β * (mean p work - drop)

/-- Averaging a uniform error in the local log ratio costs at most the same
error in the work budget. Both probability laws use forward path coordinates. -/
private theorem feedback_gap_error {X M : Type*} [Fintype X] [Fintype M]
    {p r work : X × M → ℝ} {β drop ε : ℝ} (hp : IsProbabilityOn Finset.univ p)
    (calibration : ∀ z, |excess p β drop work z + Real.log (p z / r z)| ≤ ε) :
    |feedbackGap p β drop work - kl p r| ≤ ε := by
  let residual := fun z => excess p β drop work z + Real.log (p z / r z)
  have balance : mean p residual = kl p r - feedbackGap p β drop work := by
    have integral := mean_excess (β := β) (drop := drop) (work := work) hp
    rw [infoNats_eq_bits] at integral
    change (∑ z, p z * (excess p β drop work z + Real.log (p z / r z))) = _
    simp only [mul_add, Finset.sum_add_distrib]
    change mean p (excess p β drop work) + kl p r = _
    rw [integral, feedbackGap]
    ring
  rw [abs_sub_comm, ← balance]
  calc
    |mean p residual| ≤ ∑ z, |p z * residual z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z, p z * ε := by
      apply Finset.sum_le_sum
      intro z hz
      rw [abs_mul, abs_of_nonneg (hp.1 z hz)]
      exact mul_le_mul_of_nonneg_left (calibration z) (hp.1 z hz)
    _ = ε := by rw [← Finset.sum_mul, hp.2, one_mul]

/-- An independent work table on a reversal-invariant protocol. The recovery
estimate also holds when every odd current has zero second moment. -/
theorem perturbed_feedback_precision_budget {X M Y : Type*} [Fintype X] [Fintype M] [Fintype Y]
    (P : PathLaw (X × M)) (W : X × M → Y → ℝ) (channel : IsChannel W)
    (β drop ε : ℝ) (work : X × M → ℝ)
    (calibration : ∀ z, |excess P.mass β drop work z + P.sigma z| ≤ ε) :
    let gap := feedbackGap P.mass β drop work
    |gap - P.entropy| ≤ ε ∧
      kl (outputMass P.mass W) (outputMass P.reversedMass W) +
        2 * tv P.mass (recover P.reversedMass W P.mass) ^ 2 ≤ gap + ε ∧
      ∀ J, P.OddCurrent J → 0 < P.second J →
        binaryCost (Real.sqrt (P.mean J ^ 2 / P.second J)) ≤ gap + ε := by
  have hp : IsProbabilityOn Finset.univ P.mass := ⟨fun z _ => (P.positive z).le, P.normalized⟩
  have hr : IsProbabilityOn Finset.univ P.reversedMass :=
    ⟨fun z _ => (P.positive (P.reverse z)).le, P.reversed_normalized⟩
  have err : |feedbackGap P.mass β drop work - P.entropy| ≤ ε := feedback_gap_error hp calibration
  have upper : P.entropy ≤ feedbackGap P.mass β drop work + ε := by linarith [(abs_le.mp err).1]
  refine ⟨err, ?_, fun J odd second => (P.sharp_finite_time_TUR odd second).trans upper⟩
  exact (le_sub_iff_add_le'.mp
    (recovery_pinsker hr (fun z => P.positive (P.reverse z)) channel hp)).trans upper

def FeedbackPrecisionBudget : Prop :=
  ∀ {X : Type u} {M : Type v} {Y : Type w} [Fintype X] [Fintype M] [Fintype Y]
    (q : Source (X × M)) (rev : (X × M) ≃ (X × M)) (twice : Function.Involutive rev)
    (positive : ∀ z, 0 < q.mass z) (rows : X × M → Source Y) (β drop : ℝ), 0 < β →
    let P := sourcePathLaw q rev twice positive
    let W := fun z => (rows z).mass
    let work := pathWork P β drop
    let gap := mutualInformation q.mass * Real.log 2 - β * (mean q.mass work - drop)
    let seen := kl (outputMass q.mass W) (outputMass P.reversedMass W)
    (∀ f, ExtractionRelation q.mass β drop f →
      β * (mean q.mass f - drop) ≤ mutualInformation q.mass * Real.log 2) ∧
    ExtractionRelation q.mass β drop work ∧ gap = P.entropy ∧
    (gap = seen ↔ recover P.reversedMass W q.mass = q.mass) ∧
    ∀ J, P.OddCurrent J → 0 < P.second J →
      max (binaryCost (Real.sqrt (P.mean J ^ 2 / P.second J)))
        (seen + 2 * tv q.mass (recover P.reversedMass W q.mass) ^ 2) ≤ gap

theorem feedback_precision_budget : FeedbackPrecisionBudget.{u,v,w} := by
  intro X M Y _ _ _ q rev twice positive rows β drop hβ
  let P := sourcePathLaw q rev twice positive
  let work := pathWork P β drop
  let W := fun z => (rows z).mass
  have hex (z) : excess q.mass β drop work z = -P.sigma z := by
    change β * ((drop + (pointInfo q.mass z - P.sigma z) / β) - drop) - pointInfo q.mass z = _
    field_simp [hβ.ne']
    ring
  have extract : ExtractionRelation q.mass β drop work := by
    unfold ExtractionRelation
    simp_rw [hex]
    exact P.mean_exp_neg_sigma
  have channel : IsChannel W := fun z => (rows z).isProbabilityOn
  have calibrated (z) : |excess P.mass β drop work z + P.sigma z| ≤ 0 := by
    change |excess q.mass β drop work z + P.sigma z| ≤ 0
    simp [hex z]
  obtain ⟨err, recovery, current⟩ :=
    perturbed_feedback_precision_budget P W channel β drop 0 work calibrated
  have gap : mutualInformation q.mass * Real.log 2 - β * (mean q.mass work - drop) = P.entropy :=
    sub_eq_zero.mp (abs_nonpos_iff.mp err)
  have prior : IsProbabilityOn Finset.univ P.reversedMass :=
    ⟨fun z _ => (positive (rev z)).le, P.reversed_normalized⟩
  have full : ∀ z, 0 < P.reversedMass z := fun z => positive (rev z)
  have entropyKL : P.entropy = kl q.mass P.reversedMass := P.entropy_eq_KL
  refine ⟨fun f hf => (sagawa_ueda_work_bound q.isProbabilityOn hf).trans_eq
      (infoNats_eq_bits q.mass), extract, gap, ?_, ?_⟩
  · change (_ - _ = kl (outputMass q.mass W) (outputMass P.reversedMass W)) ↔ _
    rw [gap, entropyKL]
    exact petz_exact_recovery_iff prior full channel q.isProbabilityOn
  · intro J odd second
    exact (max_le (current J odd second) recovery).trans_eq (add_zero _)

/-- A noisy readout selects a reversible drive between two finite energy
spectra. The backward experiment samples a fresh final Gibbs state and a
readout drawn independently with its observed forward frequency. -/
structure FeedbackTransition (X M : Type*) where
  initialEnergy : X → ℝ
  finalEnergy : X → ℝ
  readout : X → Source M
  readout_pos : ∀ x m, 0 < (readout x).mass m
  drive : M → X ≃ X

namespace FeedbackTransition

open DDF.DeepReality.NonEquilibriumFluctuationTheorems
  (gibbsMass gibbsMass_eq_exp gibbsMass_probability freeEnergy)

variable {X M : Type*} [Fintype X] [Nonempty X] [Fintype M] (T : FeedbackTransition X M)

/-- Extracted work is measured at the two endpoints of the selected drive. -/
def extractedWork (z : X × M) : ℝ := T.initialEnergy z.1 - T.finalEnergy (T.drive z.2 z.1)

def freeEnergyDrop (β : ℝ) : ℝ := freeEnergy T.initialEnergy β - freeEnergy T.finalEnergy β

def forwardMass (β : ℝ) : X × M → ℝ :=
  channelJoint (gibbsMass T.initialEnergy β) (fun x => (T.readout x).mass)

private theorem forward_probability (β : ℝ) : IsProbabilityOn Finset.univ (T.forwardMass β) :=
  channelJoint_isProbabilityOn (gibbsMass_probability _ _) (fun x => (T.readout x).isProbabilityOn)

private theorem thermal_pos (E : X → ℝ) {β : ℝ} (hβ : 0 < β) (x : X) : 0 < gibbsMass E β x := by
  rw [gibbsMass_eq_exp E hβ]
  exact Real.exp_pos _

omit [Fintype M] in
private theorem forward_pos {β : ℝ} (hβ : 0 < β) (z : X × M) : 0 < T.forwardMass β z :=
  mul_pos (thermal_pos _ hβ _) (T.readout_pos _ _)

omit [Fintype M] in
private theorem readout_mass_pos {β : ℝ} (hβ : 0 < β) (m : M) :
    0 < secondMarginal (T.forwardMass β) m := by
  let x : X := Classical.choice ‹Nonempty X›
  exact (T.forward_pos hβ (x, m)).trans_le
    (joint_le_secondMarginal (fun z => (T.forward_pos hβ z).le) x m)

/-- The reverse label records the final state and the selected drive. Its
inverse reconstructs the initial state by undoing that drive. -/
def protocols {β : ℝ} (hβ : 0 < β) : ProtocolPair (X × M) (X × M) where
  reverse := {
    toFun := fun (x, m) => (T.drive m x, m)
    invFun := fun (y, m) => ((T.drive m).symm y, m)
    left_inv := by rintro ⟨x, m⟩; simp
    right_inv := by rintro ⟨y, m⟩; simp }
  forward := T.forwardMass β
  backward := fun (y, m) => gibbsMass T.finalEnergy β y * secondMarginal (T.forwardMass β) m
  forward_pos := T.forward_pos hβ
  backward_pos := fun z => mul_pos (thermal_pos _ hβ z.1) (T.readout_mass_pos hβ z.2)
  forward_sum := (T.forward_probability β).2
  backward_sum := (product_isProbabilityOn (gibbsMass_probability T.finalEnergy β)
    (secondMarginal_isProbabilityOn (T.forward_probability β))).2

/-- The readout likelihood cancels against point information. The remaining
log ratio is the difference of the two Gibbs log weights at the endpoints. -/
theorem excess_eq_log_ratio {β : ℝ} (hβ : 0 < β) (z : X × M) :
    let D := T.protocols hβ
    excess D.forward β (T.freeEnergyDrop β) T.extractedWork z =
      -Real.log (D.forward z / D.backward (D.reverse z)) := by
  obtain ⟨x, m⟩ := z
  have initial : firstMarginal (T.forwardMass β) x = gibbsMass T.initialEnergy β x := by
    simp only [firstMarginal, forwardMass, channelJoint, ← Finset.mul_sum,
      (T.readout x).isProbabilityOn.2, mul_one]
  have h₀ := thermal_pos T.initialEnergy hβ x
  have h₁ := thermal_pos T.finalEnergy hβ (T.drive m x)
  have hm := T.readout_mass_pos hβ m
  have hf := T.forward_pos hβ (x, m)
  change β * (T.extractedWork (x, m) - T.freeEnergyDrop β) -
    Real.log (T.forwardMass β (x, m) /
      (firstMarginal (T.forwardMass β) x * secondMarginal (T.forwardMass β) m)) =
    -Real.log (T.forwardMass β (x, m) /
      (gibbsMass T.finalEnergy β (T.drive m x) * secondMarginal (T.forwardMass β) m))
  rw [initial, Real.log_div hf.ne' (mul_pos h₀ hm).ne', Real.log_div hf.ne' (mul_pos h₁ hm).ne',
    Real.log_mul h₀.ne' hm.ne', Real.log_mul h₁.ne' hm.ne',
    gibbsMass_eq_exp T.initialEnergy hβ x, gibbsMass_eq_exp T.finalEnergy hβ (T.drive m x),
    Real.log_exp, Real.log_exp]
  unfold extractedWork freeEnergyDrop
  ring

/-- The integral feedback identity follows by summing the backward path masses. -/
theorem extraction_relation {β : ℝ} (hβ : 0 < β) :
    ExtractionRelation (T.forwardMass β) β (T.freeEnergyDrop β) T.extractedWork := by
  let D := T.protocols hβ
  change (∑ z, D.forward z *
    Real.exp (excess D.forward β (T.freeEnergyDrop β) T.extractedWork z)) = 1
  calc
    _ = ∑ z, D.backward (D.reverse z) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [T.excess_eq_log_ratio hβ z, Real.exp_neg,
        Real.exp_log (div_pos (D.forward_pos z) (D.backward_pos (D.reverse z)))]
      field_simp [(D.forward_pos z).ne']
    _ = 1 := (D.reverse.sum_comp D.backward).trans D.backward_sum

/-- A meter may report any work table within the stated energy tolerance on
each transition. The forward work gap pays for recovery up to ε. With distinct
protocols the current costs the average of the two directed entropies, so the
backward relative entropy appears explicitly in its bound. -/
theorem measured_work_budget {Y : Type*} [Fintype Y] {β ε : ℝ} (hβ : 0 < β)
    (meter : X × M → ℝ) (accuracy : ∀ z, β * |meter z - T.extractedWork z| ≤ ε)
    (W : X × M → Y → ℝ) (channel : IsChannel W) :
    let D := T.protocols hβ
    let r := D.backward ∘ D.reverse
    let gap := feedbackGap D.forward β (T.freeEnergyDrop β) meter
    |gap - kl D.forward r| ≤ ε ∧
      kl (outputMass D.forward W) (outputMass r W) +
        2 * tv D.forward (recover r W D.forward) ^ 2 ≤ gap + ε ∧
      ∀ J K, (∀ z, K (D.reverse z) = -J z) →
        0 < D.average (fun z => J z ^ 2) (fun z => K z ^ 2) →
        2 * binaryCost (Real.sqrt (D.average J K ^ 2 /
          D.average (fun z => J z ^ 2) (fun z => K z ^ 2))) -
          kl D.backward (D.forward ∘ D.reverse.symm) ≤ gap + ε := by
  let D := T.protocols hβ
  let r := D.backward ∘ D.reverse
  let gap := feedbackGap D.forward β (T.freeEnergyDrop β) meter
  have localError (z) :
      |excess D.forward β (T.freeEnergyDrop β) meter z + Real.log (D.forward z / r z)| ≤ ε := by
    have balance := T.excess_eq_log_ratio hβ z
    change excess D.forward β (T.freeEnergyDrop β) T.extractedWork z =
      -Real.log (D.forward z / r z) at balance
    have diff : excess D.forward β (T.freeEnergyDrop β) meter z + Real.log (D.forward z / r z) =
        β * (meter z - T.extractedWork z) := by
      unfold excess at balance ⊢
      linarith only [balance]
    rw [diff, abs_mul, abs_of_pos hβ]
    exact accuracy z
  have err : |gap - kl D.forward r| ≤ ε := feedback_gap_error (T.forward_probability β) localError
  have upper : kl D.forward r ≤ gap + ε := by linarith [(abs_le.mp err).1]
  have full : ∀ z, 0 < r z := fun z => D.backward_pos (D.reverse z)
  have prior : IsProbabilityOn Finset.univ r :=
    ⟨fun z _ => (full z).le, (D.reverse.sum_comp D.backward).trans D.backward_sum⟩
  refine ⟨err, (le_sub_iff_add_le'.mp
    (recovery_pinsker prior full channel (T.forward_probability β))).trans upper, ?_⟩
  intro J K odd second
  have current := D.two_protocol_TUR J K odd second
  change _ ≤ (kl D.forward r + kl D.backward (D.forward ∘ D.reverse.symm)) / 2 at current
  change _ - kl D.backward (D.forward ∘ D.reverse.symm) ≤ gap + ε
  linarith only [current, upper]

end FeedbackTransition

end Thermodynamics

section Operators

open DDF.FrontierDiscovery.NonCommutativeOperatorInequalitiesAndTraceBounds
open DDF.Physics.QuantumStatesAndObservables (ProjectiveMeasurement)
open DDF.PhysicsAndCosmology (Descends)
open scoped MatrixOrder ComplexOrder

/-- For positive trace-preserving updates, observational stability characterizes
closed coarse dynamics with a Hayashi upper bound. -/
def PinchedDynamics : Prop :=
  ∀ {n k : ℕ} (P : ProjectiveMeasurement (Fin n) (Fin k)) (step : Operator n → Operator n),
    (∀ A, A.PosSemidef → (step A).PosSemidef) →
    (∀ A, (step A).trace = A.trace) →
    ((∃ law, Descends (pinch P) step law ∧
      ∀ A, A.PosSemidef → step A ≤ (k : ℝ) • law (pinch P A)) ↔
      ∀ A, pinch P (step A) = pinch P (step (pinch P A)))

/-- A stable update induces a coarse law that itself preserves trace. -/
theorem pinched_dynamics_trace_law {n k : ℕ} (P : ProjectiveMeasurement (Fin n) (Fin k))
    (step : Operator n → Operator n) (positive : ∀ A, A.PosSemidef → (step A).PosSemidef)
    (preserves : ∀ A, (step A).trace = A.trace)
    (stable : ∀ A, pinch P (step A) = pinch P (step (pinch P A))) :
    ∃ law, Descends (pinch P) step law ∧ (∀ A, (law A).trace = A.trace) ∧
      ∀ A, A.PosSemidef → step A ≤ (k : ℝ) • law (pinch P A) := by
  refine ⟨fun record => pinch P (step record), stable,
    fun A => (trace_pinch P (step A)).trans (preserves A), ?_⟩
  intro A hA
  simpa only [← stable A] using hayashi_pinching P (positive A hA)

theorem pinched_dynamics : PinchedDynamics := by
  intro n k P step positive preserves
  constructor
  · rintro ⟨law, descends, _⟩ A
    rw [descends A, descends (pinch P A), pinch_idempotent]
  · intro stable
    obtain ⟨law, descends, _, bound⟩ := pinched_dynamics_trace_law P step positive preserves stable
    exact ⟨law, descends, bound⟩

/-- Doubling a unit-trace input violates the trace premise. -/
theorem doubling_changes_unit_trace {n : ℕ} (A : Operator n) (unitTrace : A.trace = 1) :
    (A + A).trace ≠ A.trace := by
  rw [Matrix.trace_add, unitTrace]
  norm_num

end Operators

section Continuum

open DDF.Physics.SpacetimeCausalityAndRelativity
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness

/-- Give a plane event its occurrence in the core causal history. -/
def planeOccurrence : Minkowski11 ≃ (causalHistory ℝ).Occurrence where
  toFun p := ⟨p⟩
  invFun o := o.stage
  left_inv _ := rfl
  right_inv _ := rfl

/-- Read an automorphism of the occurrence order in plane coordinates. -/
def planeMotion (e : (causalHistory ℝ).Occurrence ≃o (causalHistory ℝ).Occurrence) :
    Minkowski11 ≃ Minkowski11 :=
  (planeOccurrence.trans e.toEquiv).trans planeOccurrence.symm

private theorem motion_preserves_future (e : (causalHistory ℝ).Occurrence ≃o
    (causalHistory ℝ).Occurrence) (p q : Minkowski11) :
    CausalFuture (planeMotion e p) (planeMotion e q) ↔ CausalFuture p q := by
  have closed : CausalLE (planeMotion e p) (planeMotion e q) ↔ CausalLE p q :=
    ((occurrence_le_iff (e (planeOccurrence p)) (e (planeOccurrence q))).symm.trans
      e.le_iff_le).trans (occurrence_le_iff (planeOccurrence p) (planeOccurrence q))
  have strict (x y : Minkowski11) : CausalFuture x y ↔ CausalLE x y ∧ x ≠ y := by
    rw [causalLE_iff_eq_or_future]
    exact ⟨fun h => ⟨Or.inr h, fun eq => causalFuture_irrefl y (eq ▸ h)⟩,
      fun ⟨h, ne⟩ => h.resolve_left ne⟩
  rw [strict, strict, closed, (planeMotion e).injective.ne_iff]

/-- The occurrence order determines both closed diamonds and null separation.
In null coordinates its full freedom is reparametrizing each axis and swapping them. -/
def OccurrenceGeometry : Prop :=
  ∀ e : (causalHistory ℝ).Occurrence ≃o (causalHistory ℝ).Occurrence,
    let f := planeMotion e
    (∀ p q, f '' causalDiamond p q = causalDiamond (f p) (f q) ∧
      (Null (f q - f p) ↔ Null (q - p))) ∧
    ((∃ g h : ℝ ≃o ℝ, ∀ p, nullChart (f p) = (g (nullChart p).1, h (nullChart p).2)) ∨
     (∃ g h : ℝ ≃o ℝ, ∀ p, nullChart (f p) = (h (nullChart p).2, g (nullChart p).1)))

theorem occurrence_geometry : OccurrenceGeometry := by
  intro e
  let f : CausalAut := { toEquiv := planeMotion e, map_rel_iff' := motion_preserves_future e _ _ }
  exact ⟨fun p q => ⟨causalAut_closed_diamond f p q, causalAut_null_iff f p q⟩,
    (causal_bijection_normal_form (planeMotion e)).mp (motion_preserves_future e)⟩

end Continuum

section Discrete

open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.Reality.TimeCausationAndPersistence (CausalHistory)
open DDF.Groundings.PhyslibRelativityCausalityBridge
open DDF.Physics.SpacetimeCausalityAndRelativity (causalFuture_trans)
open Lorentz.Vector (causallyFollows)

/-- The strict physical order restricted to sampled Lorentz events. -/
def sampleCauset {d : ℕ} (s : Finset (Lorentz.Vector d)) : CausalSet {p // p ∈ s} where
  before p q := StrictStep p.1 q.1
  irrefl _ h := h.2 rfl
  trans := fun {p q r} h k => (strictFollows_iff_causalFuture p.1 r.1).mpr
    (causalFuture_trans ((strictFollows_iff_causalFuture p.1 q.1).mp h)
      ((strictFollows_iff_causalFuture q.1 r.1).mp k))
  finiteDiamond := fun _ _ => Set.toFinite _

/-- Keep only empty-interval links and use the physical sample rank as clock. -/
def sampleLinkHistory {d : ℕ} (s : Finset (Lorentz.Vector d)) :
    CausalHistory {p // p ∈ s} ℕ where
  step := (sampleCauset s).Link
  date := (sampleDAG s).rank
  advances := fun h => (sampleDAG s).toCausalHistory.advances h.1

def SampleReconstruction : Prop :=
  ∀ {d} (s : Finset (Lorentz.Vector d)) (p q : {r // r ∈ s}),
    causallyFollows p.1 q.1 ↔
      (⟨p⟩ : (sampleLinkHistory s).Occurrence) ≤ ⟨q⟩

theorem sample_reconstruction : SampleReconstruction := by
  intro d s p q
  change causallyFollows p.1 q.1 ↔ Relation.ReflTransGen (sampleCauset s).Link p q
  constructor
  · intro follows
    by_cases eq : p = q
    · subst q
      exact .refl
    · exact ((sampleCauset s).before_iff_link_path p q |>.mp
        ⟨follows, fun h => eq (Subtype.ext h)⟩).to_reflTransGen
  · intro path
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp path with eq | strict
    · subst q
      exact (sample_reach_iff s p p).mp .refl
    · exact (((sampleCauset s).before_iff_link_path p q).mpr strict).1

/-- All chain lengths and all interval sizes, with endpoint labels discarded. -/
def countRecord {α : Type*} [Fintype α] [DecidableEq α] (C : CausalSet α)
    [DecidableRel C.before] : (ℕ → ℕ) × (ℕ → ℕ) :=
  (chainHistogram C.before, intervalAbundance C.before)

/-- Even a decision rule given both entire spectra of both inputs cannot
recognize isomorphism of ten-event orders. -/
def CountObstruction : Prop :=
  ¬ ∃ classify : ((ℕ → ℕ) × (ℕ → ℕ)) → ((ℕ → ℕ) × (ℕ → ℕ)) → Prop,
    ∀ (A B : CausalSet (Fin 10)) [DecidableRel A.before] [DecidableRel B.before],
      classify (countRecord A) (countRecord B) ↔ Nonempty (A.before ≃r B.before)

theorem count_obstruction : CountObstruction := by
  rintro ⟨classify, correct⟩
  obtain ⟨A, B, da, db, chains, intervals, noIso, _⟩ := same_abundance_non_isomorphic
  let _ : DecidableRel A.before := da
  let _ : DecidableRel B.before := db
  have collision : countRecord A = countRecord B := Prod.ext (funext chains) (funext intervals)
  have self := (correct A A).mpr ⟨RelIso.refl _⟩
  have pair : classify (countRecord A) (countRecord B) := collision ▸ self
  exact (correct A B).mp pair |>.elim noIso.false

end Discrete

section Expansion

open Set MeasureTheory
open DDF.PhysicsAndCosmology (hubble_flow)
open DDF.DeepReality.BGVGeodesicIncompleteness

/-- The fractional recession measured at a fixed positive comoving separation. -/
def recessionRate (a : ℝ → ℝ) (χ x : ℝ) : ℝ :=
  deriv (fun u => a u * χ) x / (a x * χ)

private theorem recessionRate_eq_hubble {a : ℝ → ℝ} {χ x : ℝ} (hχ : 0 < χ)
    (pos : 0 < a x) (diff : DifferentiableAt ℝ a x) :
    recessionRate a χ x = hubble a x := by
  rw [recessionRate, (hubble_flow χ diff.hasDerivAt pos).deriv]
  exact mul_div_cancel_right₀ _ (mul_pos pos hχ).ne'

/-- Only sufficiently long segments need meet the positive average.
The observed recession is weighted by the geodesic proper-time density. -/
def AveragedComovingPastBoundary : Prop :=
  ∀ (a : ℝ → ℝ) (t χ p h cutoff : ℝ), 0 < χ → 0 < p → 0 < h →
    (∀ s < t, RegularOn a (uIcc s t)) →
    (∀ s < t, cutoff < properTime a p s t →
      h * properTime a p s t ≤ ∫ x in s..t, recessionRate a χ x * properDensity a p x) →
    (∀ s < t, properTime a p s t ≤ max cutoff (timelikeF (lorentz a p t) / h)) ∧
      ¬ PastComplete (Iio t) (fun s => properTime a p s t)

theorem averaged_comoving_past_boundary : AveragedComovingPastBoundary := by
  intro a t χ p h cutoff hχ hp hh regular observed
  apply finite_past_of_sustained_average (a := a) (t := t) (starts := Iio t)
    (L₀ := cutoff) hp hh (fun _ hs => hs) regular
  intro s hs long
  have ha := regular s hs
  have same : (∫ x in s..t, recessionRate a χ x * properDensity a p x) =
      expansionIntegral a p s t := by
    apply intervalIntegral.integral_congr
    intro x hx
    exact congrArg (fun r : ℝ => r * properDensity a p x)
      (recessionRate_eq_hubble hχ (ha.pos x hx) (ha.diff x hx))
  apply (le_div_iff₀ (properTime_pos ha hs)).mpr
  exact (observed s hs long).trans_eq same

/-- A lower bound on measured recession per comoving separation, throughout
the past patch, bounds proper time on each geodesic of positive momentum. -/
def ComovingPastBoundary : Prop :=
  ∀ (a : ℝ → ℝ) (t χ h : ℝ), 0 < χ → 0 < h →
    (∀ s < t, RegularOn a (uIcc s t)) →
    (∀ x ≤ t, h * (a x * χ) ≤ deriv (fun u => a u * χ) x) →
    ∀ p : ℝ, 0 < p →
      (∀ s < t, properTime a p s t < timelikeF (lorentz a p t) / h) ∧
      ¬ PastComplete (Iio t) (fun s => properTime a p s t)

theorem comoving_past_boundary : ComovingPastBoundary := by
  intro a t χ h hχ hh regular recession p hp
  have segment (s : ℝ) (hst : s < t) :
      properTime a p s t < timelikeF (lorentz a p t) / h := by
    have ha := regular s hst
    apply timelike_length_bound ha hp hst hh
    apply (le_div_iff₀ (properTime_pos ha hst)).mpr
    have point (x : ℝ) (hx : x ∈ Icc s t) : h * properDensity a p x ≤
        hubble a x * properDensity a p x := by
      have mem : x ∈ uIcc s t := (uIcc_of_le hst.le).symm ▸ hx
      have ax := ha.pos x mem
      have speed := recession x hx.2
      rw [(hubble_flow χ (ha.diff x mem).hasDerivAt ax).deriv] at speed
      have rate := (mul_le_mul_iff_left₀ (mul_pos ax hχ)).mp speed
      exact mul_le_mul_of_nonneg_right rate (one_div_pos.mpr (lorentz_pos a p x)).le
    have integrated := intervalIntegral.integral_mono_on (μ := volume)
      (f := fun x => h * properDensity a p x)
      (g := fun x => hubble a x * properDensity a p x) hst.le
      ((ha.continuousDensity p).const_mul h).intervalIntegrable
      (ha.continuousHubble.mul (ha.continuousDensity p)).intervalIntegrable point
    simpa only [intervalIntegral.integral_const_mul, expansionIntegral, properTime] using integrated
  refine ⟨segment, ?_⟩
  intro complete
  obtain ⟨s, hs, long⟩ := complete (timelikeF (lorentz a p t) / h)
  exact (segment s hs).asymm long

end Expansion

/-- Joint constraints on local explanations, coarse observations and causal history. -/
theorem QuantumPhysicsFrontierBridgeTheorem :
    GroundedContextLimits.{u,v} ∧ CorrelationLimits.{u,v,w} ∧ ChannelRedress.{u,v} ∧
    FeedbackPrecisionBudget.{u,v,w} ∧ PinchedDynamics ∧ OccurrenceGeometry ∧
    SampleReconstruction ∧ CountObstruction ∧
    AveragedComovingPastBoundary ∧ ComovingPastBoundary :=
  ⟨grounded_context_limits, correlation_limits, channel_redress, feedback_precision_budget,
    pinched_dynamics, occurrence_geometry, sample_reconstruction, count_obstruction,
    averaged_comoving_past_boundary, comoving_past_boundary⟩

#print axioms QuantumPhysicsFrontierBridgeTheorem

end

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, info) in (← getEnv).constants.map₂ do
    if info.isTheorem then
      for dep in ← collectAxioms name do
        unless allowed.contains dep do
          throwError "{name} depends on unexpected foundation {dep}"
      count := count + 1
  logInfo m!"Checked foundational dependencies of {count} local theorems."

end DDF.UnifiedReality.DomainSynthesisBridges.QuantumAndPhysicsBridge
