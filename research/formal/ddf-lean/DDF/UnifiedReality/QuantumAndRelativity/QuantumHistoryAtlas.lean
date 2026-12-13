import DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordNoise
import Lean.Util.CollectAxioms

/-!
# Quantum histories in the One Reality atlas

The access relation is the existing addressed, causal delivery model.
The physical data are an instrument, a source, and individually tested
pointers. The transfers below never substitute uniqueness of a reconstructed
record for a law selecting one actual event.
-/

namespace DDF.UnifiedReality.QuantumAndRelativity.QuantumHistoryAtlas

open DDF.Physics.QuantumCore
open scoped Matrix
open DDF.Physics.QuantumDecoherenceAndMeasurement (qubitState)
open DDF.UnifiedReality.QuantumAndRelativity.ThreePlusOneRelativityAndHorizons
open DDF.UnifiedReality.QuantumAndRelativity.CausalAccess
open DDF.UnifiedReality.QuantumAndRelativity.PersonalActuality
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement
open DDF.UnifiedReality.QuantumAndRelativity.QuantumHistoryDynamics
open DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordNoise
open DDF.UnifiedReality.CrossLayerSpine.OntologyToPhysics
open DDF.Reality.TypedBridgeConstitution

noncomputable section

/-- An exact criterion for one unrestricted binary reconstruction of
a supported record in the existing addressed light-cone model. No prior
overlap agreement, global observation point, or superluminal link. -/
theorem addressed_iff {S R W I E : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype W] {D : Device S R W} {P : E → ProjectiveMeasurement S Bool}
    {f : I → E → W → Bool} (site : E → Event31) (now : I → Event31)
    (eligible : E → I → Prop) (ρ : Density S) {w : W} (hw : 0 < D.prob ρ w) :
    let see := fun i p => Influences31 (addressed (eligible p) i) (site p) (now i)
    Accurate D see f P → ((∃! x, Fits see (report f w) x) ↔
      ∀ p, ∃ i, eligible p i ∧ CausalFuture31 (site p) (now i)) := by
  classical
  intro see h
  have reach (p : E) (i : I) : see i p ↔ eligible p i ∧ CausalFuture31 (site p) (now i) :=
    (selective_access _ _).2.2 _ _
  constructor
  · rintro ⟨x, fit, unique⟩ p
    by_contra missing
    let y := fun q => if q = p then !(x q) else x q
    have fy : Fits see (report f w) y := by
      intro i q hi
      have ne : q ≠ p := by
        intro e
        subst q
        exact missing ⟨i, (reach p i).mp hi⟩
      simpa only [y, ite_eq_right ne] using fit i q hi
    have diff := congrFun (unique y fy) p
    simp [y] at diff
  · intro cover
    apply one_reconstruction h _ ρ hw
    intro p
    obtain ⟨i, hi⟩ := cover p
    exact ⟨i, (reach p i).mpr hi⟩

/-- Agreement can be perfect while the collective answer remains
undetermined. The result holds for every jointly calibrated device
measuring the indicated qubit, independent of any internal refinement. -/
theorem two_shared_answers {W R : Type*} [Fintype W] [Fintype R]
    {D : Device Bool R W} {f g : W → Bool}
    (hf : D.Calibrated f Z) (hg : D.Calibrated g Z) (a : Bool) :
    ∃ w, 0 < D.prob (qubitState false) w ∧ f w = a ∧ g w = a := by
  have hz := balanced_probability a
  change (qubitState false).expect ((Z.proj a)ᴴ * Z.proj a) = _ at hz
  rw [(Z.hermitian a).eq, Z.idempotent, ← hf.born_marginal] at hz
  by_contra! miss
  have zero := Finset.sum_nonpos (s := Finset.univ)
    (f := fun w => if f w = a then D.prob (qubitState false) w else 0) (by
      intro w _
      split
      · rename_i ha
        apply le_of_not_gt
        intro hw
        have ne : f w ≠ g w := fun e => miss w hw ha (e.symm.trans ha)
        exact hw.ne' ((D.zero_iff _ _).mpr (by rw [hf.agreement hg ne, Matrix.zero_mul]))
      · exact le_rfl)
  linarith

/-- Exact upper envelope for all binary instruments, with an attaining
qubit instrument at each value of the total calibration error. -/
theorem sharp_envelope {S R W : Type*} [Fintype S] [DecidableEq S] [Fintype R] [Fintype W]
    (D : Device S R W) (ρ : Density S) (P : ProjectiveMeasurement S Bool)
    (f g : W → Bool) {e : ℝ} (he : e ∈ Set.Icc (0:ℝ) 2)
    (cost : D.errorRate ρ P f + D.errorRate ρ P g = e) :
    D.disagreement ρ f g ≤ 1 - (1-e)^2 ∧
    ∃ N : Device Bool Unit (Option Bool),
      N.errorRate (qubitState false) Z Tight.first + N.errorRate (qubitState false) Z Tight.second = e ∧
      N.disagreement (qubitState false) Tight.first Tight.second = 1 - (1-e)^2 := by
  refine ⟨?_, Tight.attainable he⟩
  have b := quadratic_bound D ρ P f g
  rw [cost] at b
  linarith

def historyTransfers : List ConstraintTransfer :=
  [ { bridgeId := "XFER.QH.AGREEMENT"
      sourceNode := .r1_disposition
      targetNode := .r2_causalRole
      sourceLawName := (``Device.Calibrated.agreement).toString
      targetConsequenceName := (``compatible).toString
      kind := .forbids
      eliminates := ["Positive probability of conflicting perfect records of the same sharp question"]
      pricesOrShapes := "Agreement follows from testing each pointer on its eigenspaces in the joint device."
      leavesOpen := "Unperformed settings, unreliable pointers and erased records."
      regime := "Finite instruments with individually calibrated retained pointers." }
  , { bridgeId := "XFER.QH.RECEPTION"
      sourceNode := .informationalQuantumSubstrate
      targetNode := .r2_causalRole
      sourceLawName := (``compatible).toString
      targetConsequenceName := (``addressed_iff).toString
      kind := .prices
      eliminates := ["Unique unrestricted reconstruction of an uncovered binary coordinate"]
      pricesOrShapes := "Each coordinate needs a causally reachable eligible reader."
      leavesOpen := "Inferring unseen coordinates from additional physical laws."
      regime := "Supported joint records with the addressed light-cone access relation." }
  , { bridgeId := "XFER.QH.SUPPORT"
      sourceNode := .informationalQuantumSubstrate
      targetNode := .r2_causalRole
      sourceLawName := (``history_support_iff).toString
      targetConsequenceName := (``personal_completion_iff).toString
      kind := .shapes
      eliminates := ["Treating individual marginal possibilities as freely combinable"]
      pricesOrShapes := "Accessible records restrict the joint spectral support of the source."
      leavesOpen := "Which member of the remaining support is realized."
      regime := "Accurate pointers covering one sharp measurement context." }
  , { bridgeId := "XFER.QH.CERTAINTY"
      sourceNode := .informationalQuantumSubstrate
      targetNode := .r1_disposition
      sourceLawName := (``Device.Calibrated.certain_iff).toString
      targetConsequenceName := (``unique_prediction_iff).toString
      kind := .prices
      eliminates := ["Predicting a unique full profile from reconstruction alone"]
      pricesOrShapes := "The input must be supported on a common eigenspace."
      leavesOpen := "A mechanism for individual outcomes in every other preparation."
      regime := "Covered sharp questions, allowing multiple output labels per profile." }
  , { bridgeId := "XFER.QH.CONDITIONING"
      sourceNode := .informationalQuantumSubstrate
      targetNode := .r2_causalRole
      sourceLawName := (``coarse_chain).toString
      targetConsequenceName := (``personal_future_iff).toString
      kind := .shapes
      eliminates := ["Using a hidden fine record to justify a definite prediction from coarse access"]
      pricesOrShapes := "Condition on all branches consistent with the available information."
      leavesOpen := "Adaptive choices using extra private records."
      regime := "Positive coarse record, fixed subsequent experiment and calibrated future pointer." }
  , { bridgeId := "XFER.QH.COVARIANCE"
      sourceNode := .informationalQuantumSubstrate
      targetNode := .r1_disposition
      sourceLawName := (``related_prob).toString
      targetConsequenceName := (``physical_selector_iff).toString
      kind := .shapes
      eliminates := ["Assuming every covariant distribution has a covariant deterministic representative"]
      pricesOrShapes := "Each stabilizer must fix at least one supported outcome."
      leavesOpen := "Measurability, dynamics and dependence on further run data."
      regime := "Specified group actions and unitary transformations of complete instruments." }
  , { bridgeId := "XFER.QH.SELECTION"
      sourceNode := .informationalQuantumSubstrate
      targetNode := .r1_disposition
      sourceLawName := (``balanced_symmetry).toString
      targetConsequenceName := (``no_natural_choice).toString
      kind := .leavesOpen
      eliminates := ["A universal covariant outcome rule using only the density and labeled instrument"]
      pricesOrShapes := "A qubit symmetry exchanges the two outcomes while preserving the experimental inputs."
      leavesOpen := "Stochastic realizations or a rule using additional variables."
      regime := "Determinism and single-outcome covariance under unitary changes and relabeling." }
  , { bridgeId := "XFER.QH.NOISE"
      sourceNode := .r1_disposition
      targetNode := .r2_causalRole
      sourceLawName := (``quadratic_bound).toString
      targetConsequenceName := (``sharp_envelope).toString
      kind := .forbids
      eliminates := ["Binary disagreement above the quadratic calibration envelope"]
      pricesOrShapes := "A qubit isometry attains the full upper curve."
      leavesOpen := "Calibration drift, finite samples and larger alphabets."
      regime := "Same preparation and downstream device, with a preceding sharp reference in calibration trials." } ]

theorem transfers_valid :
    (historyTransfers.map ConstraintTransfer.bridgeId).Nodup ∧ historyTransfers.length = 8 ∧
    (∀ k : TransferKind, (historyTransfers.map ConstraintTransfer.kind).contains k) ∧
    (∀ t ∈ historyTransfers,
      t.sourceNode = .informationalQuantumSubstrate →
        t.targetNode = .r1_disposition ∨ t.targetNode = .r2_causalRole) ∧
    (∀ t ∈ historyTransfers,
      t.targetNode = .r1_disposition ∨ t.targetNode = .r2_causalRole) := by
  refine ⟨by decide, rfl, ?_, by decide, by decide⟩
  intro k
  cases k <;> decide

/-- The individual results are universe-polymorphic. The atlas records
their ordinary small-type instances along with the closed witnesses. -/
structure Results : Prop where
  joint : type_of% (@Device.recordable_iff.{0,0,0})
  causal : type_of% (@addressed_iff.{0,0,0,0,0})
  prior : type_of% (@unique_prediction_iff.{0,0,0,0,0,0})
  posterior : type_of% (@personal_future_iff.{0,0,0,0,0,0})
  support : type_of% (@personal_completion_iff.{0,0,0,0,0,0})
  statistics : type_of% (@allocations_same_law.{0,0,0,0,0,0,0,0,0})
  symmetry : type_of% (@physical_selector_iff.{0,0,0,0})
  obstruction : type_of% no_natural_choice
  alternatives : type_of% (@two_shared_answers.{0,0})
  noise : type_of% (@sharp_envelope.{0,0,0})
  incoherent : type_of% (@incoherent_bound.{0,0,0})
  audited : type_of% transfers_valid

theorem quantum_history_master : Results :=
  ⟨@Device.recordable_iff, @addressed_iff, @unique_prediction_iff, @personal_future_iff,
    @personal_completion_iff, @allocations_same_law, @physical_selector_iff, no_natural_choice,
    @two_shared_answers, @sharp_envelope, @incoherent_bound, transfers_valid⟩


end

end DDF.UnifiedReality.QuantumAndRelativity.QuantumHistoryAtlas

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
