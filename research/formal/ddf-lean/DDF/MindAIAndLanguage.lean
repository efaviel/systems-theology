import DDF.Foundations.DynamicalSystemsAndControl
import DDF.Foundations.InformationAndCoding
import DDF.Reality.LayeredCategories
import DDF.Reality.MindModelAndArtificialAgency
import DDF.Reality.TruthEncounterAndEpistemicLight
import DDF.FrontierDiscovery.CoalitionResistantWhistleblowingAndCompressedRisk
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mind, Artificial Intelligence, and Language

- **Purpose:** Formal models of precision-weighted Gaussian estimation, homeostatic reinforcement learning (`SDR`/`SDD`), behavioral non-identifiability of experience/standing, and compositional language grounding.
- **Claims and Loci Covered:** Chapters 10, 11, and 12 (`c10-knowing`, `c11-ai`, `c12-language`); Appendix B Claims `23`, `24`, `25A`, `32`.
- **Formal Boundaries:** Arithmetic is exact; finite countermodels isolate which inferences fail from public behavior alone without attributing consciousness or standing empirically.
- **Connected Hinges and Frontier Modules:** `DDF.FrontierDiscovery.CoalitionResistantWhistleblowingAndCompressedRisk` (`compressed_report_preserves_all_risks_iff`); bridged with `DDF.UnifiedReality.DomainSynthesisBridges.AIAlignmentAndLogicBridge` (`PressureReversal`) in `DDF.Bridge.CorpusToReality`.
-/

namespace DDF.MindAIAndLanguage

open DDF.Foundations DDF.Reality
open DDF.Reality.MindModelAndArtificialAgency

namespace EmbodiedKnowing

/-- The arguments are variances, already squared. -/
def estimate (prior observation priorVar obsVar : ℚ) : ℚ :=
  (prior / priorVar + observation / obsVar) / (1 / priorVar + 1 / obsVar)

theorem distance_examples :
    estimate 6 10 4 1 = 9.2 ∧ estimate 6 10 4 16 = 6.8 := by
  norm_num [estimate]

/-- A shared source can invalidate precision weighting even with correct marginal
variances. If X has mean zero and variance one and noise is 2X, observing 3X
determines X. These are the two distinct estimators at a nonzero observation. -/
theorem shared_noise_changes_estimate (x : ℚ) (nonzero : x ≠ 0) :
    (3*x)/3 = x ∧ estimate 0 (3*x) 1 4 ≠ x := by
  constructor
  · ring
  · intro h
    unfold estimate at h
    norm_num at h
    apply nonzero
    linarith

/-- The Gaussian negative log density up to an additive constant and positive factor.
The additive form assumes an observation likelihood centered on the latent distance
with fixed variance. The arguments p and s here are precisions. -/
def quadraticLoss (p s prior obs x : ℝ) :=
  p * (x - prior)^2 + s * (x - obs)^2

theorem precision_mean_unique_minimum (p s prior obs x : ℝ)
    (priorPrecision : 0 < p) (obsPrecision : 0 < s)
    (different : x ≠ (p * prior + s * obs) / (p + s)) :
    quadraticLoss p s prior obs ((p * prior + s * obs) / (p + s)) <
      quadraticLoss p s prior obs x := by
  have hp := add_pos priorPrecision obsPrecision
  have hgap : quadraticLoss p s prior obs x -
      quadraticLoss p s prior obs ((p * prior + s * obs) / (p + s)) =
      (p + s) * (x - (p * prior + s * obs) / (p + s))^2 := by
    unfold quadraticLoss
    field_simp [ne_of_gt hp]
    ring
  exact sub_pos.mp (hgap ▸ mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr different)))

theorem gaussian_objective_minimum (loss : ℝ → ℝ) (p s prior obs offset scale : ℝ)
    (priorPrecision : 0 < p) (obsPrecision : 0 < s) (positiveScale : 0 < scale)
    (likelihoodForm : ∀ x, loss x = offset + scale * quadraticLoss p s prior obs x)
    (x : ℝ) (different : x ≠ (p * prior + s * obs) / (p + s)) :
    loss ((p * prior + s * obs) / (p + s)) < loss x := by
  rw [likelihoodForm, likelihoodForm]
  exact add_lt_add_right (mul_lt_mul_of_pos_left
    (precision_mean_unique_minimum p s prior obs x priorPrecision obsPrecision different)
    positiveScale) _

def homeostaticReward {State : Type} [Add State] (D : State → ℝ) (H K : State) :=
  D H - D (H + K)

theorem reward_positive_iff_reduces_deviation {State : Type} [Add State]
    (D : State → ℝ) (H K next : State) (transition : next = H + K) :
    0 < homeostaticReward D H K ↔ D next < D H := by
  rw [transition]
  exact sub_pos

/-- d t is the deviation just before transition t. -/
def discountedReward (γ : ℝ) (d : ℕ → ℝ) (n : ℕ) :=
  ∑ t ∈ Finset.range n, γ^t * (d t - d (t+1))

/-- Discount deviations after each transition with the corresponding reward's weight. -/
def discountedDeviation (γ : ℝ) (d : ℕ → ℝ) (n : ℕ) :=
  ∑ t ∈ Finset.range n, γ^t * d (t+1)

theorem reward_telescopes (γ : ℝ) (d : ℕ → ℝ) (n : ℕ) :
    discountedReward γ d n =
      d 0 + (γ - 1) * discountedDeviation γ d n - γ^n * d n := by
  induction n with
  | zero => simp [discountedReward, discountedDeviation]
  | succ n ih =>
    unfold discountedReward discountedDeviation at *
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ]
    ring

theorem reward_at_target (γ : ℝ) (d : ℕ → ℝ) (n : ℕ) (target : d n = 0) :
    discountedReward γ d n = d 0 + (γ - 1) * discountedDeviation γ d n := by
  simp [reward_telescopes, target]

/-- A single transition from deviation one to zero exposes the index shift. -/
theorem pre_transition_index_changes_identity :
    ∃ d : ℕ → ℝ, d 1 = 0 ∧
      discountedReward (1/2) d 1 ≠
        d 0 + (1/2 - 1) * (∑ t ∈ Finset.range 1, (1/2 : ℝ)^t * d t) := by
  refine ⟨fun t => if t = 0 then 1 else 0, by norm_num, ?_⟩
  norm_num [discountedReward]

/-- The objectives order completed trajectories of possibly different lengths.
This comparison assumes no policy search or learning rule. -/
theorem reward_orders_trajectories (γ : ℝ) (discount : γ < 1)
    (d e : ℕ → ℝ) (m n : ℕ) (sameStart : d 0 = e 0)
    (firstTarget : d m = 0) (secondTarget : e n = 0) :
    discountedReward γ d m ≤ discountedReward γ e n ↔
      discountedDeviation γ e n ≤ discountedDeviation γ d m := by
  rw [reward_at_target _ _ _ firstTarget, reward_at_target _ _ _ secondTarget,
    sameStart, add_le_add_iff_left]
  exact mul_le_mul_left_of_neg (sub_neg.mpr discount)

/-- Observed accuracy within the two confidence bins and in their pooled sample. -/
theorem confidence_bins :
    (45 / 50 : ℚ) = 0.90 ∧ (25 / 50 : ℚ) = 0.50 ∧
    ((45 + 25) / (50 + 50) : ℚ) = 0.70 ∧ (25 / 50 : ℚ) < 45 / 50 := by
  norm_num

theorem command_response_counts :
    (0.245 : ℚ) < 60 / 241 ∧ (60 / 241 : ℚ) < 0.255 ∧ 112 - 43 > (43 : ℕ) := by
  norm_num

/-- Constant-coefficient drift and noise increments add along a realized path.
This is the algebraic part of the drift-diffusion model, before stopping. -/
theorem drift_diffusion_path (x W time : ℕ → ℝ) (v s : ℝ)
    (increments : ∀ k, x (k+1) - x k =
      v * (time (k+1) - time k) + s * (W (k+1) - W k)) (n : ℕ) :
    x n = x 0 + v * (time n - time 0) + s * (W n - W 0) := by
  induction n with
  | zero => simp
  | succ n ih => linarith [increments n]

end EmbodiedKnowing

namespace Reliability

/-- Uniform independent draws from a finite nonempty outcome space. The
numerator counts precisely the vectors with a good outcome in every coordinate. -/
theorem uniform_product_success {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (good : Finset Ω) (n : ℕ) :
    0 < Fintype.card (Fin n → Ω) ∧
    ((Fintype.piFinset fun _ : Fin n => good).card : ℚ) / Fintype.card (Fin n → Ω) =
      ((good.card : ℚ) / Fintype.card Ω)^n := by
  exact ⟨Fintype.card_pos, by
    rw [Fintype.card_piFinset_const, Fintype.card_pi_const, div_pow]
    push_cast
    rfl⟩

/-- Joint success through n steps. The recurrence is the multiplication rule
when the next component's success probability on the successful prefix is p. -/
theorem all_correct_power (joint : ℕ → ℚ) (p : ℚ) (n : ℕ)
    (emptyPrefix : joint 0 = 1)
    (prefixFactor : ∀ k < n, joint (k+1) = joint k * p) :
    joint n = p^n :=
  DynamicalSystemsAndControl.prefix_eq_pow n emptyPrefix prefixFactor

/-- Strict half-unit bounds avoid any tie-breaking convention. -/
def withinHalfUnit (actual printed unit : ℚ) : Prop :=
  printed - unit / 2 < actual ∧ actual < printed + unit / 2

def roundedReliability (actual decimal percent : ℚ) : Prop :=
  withinHalfUnit actual decimal 0.0001 ∧ withinHalfUnit (100 * actual) percent 0.1

theorem ten_at_seventy : roundedReliability (0.70^10) 0.0282 2.8 := by
  norm_num [roundedReliability, withinHalfUnit]

theorem ten_at_eighty : roundedReliability (0.80^10) 0.1074 10.7 := by
  norm_num [roundedReliability, withinHalfUnit]

theorem ten_at_ninety : roundedReliability (0.90^10) 0.3487 34.9 := by
  norm_num [roundedReliability, withinHalfUnit]

theorem ten_at_ninety_five : roundedReliability (0.95^10) 0.5987 59.9 := by
  norm_num [roundedReliability, withinHalfUnit]

theorem hundred_without_failure :
    roundedReliability ((1 - 0.01)^100) 0.3660 36.6 := by
  norm_num [roundedReliability, withinHalfUnit]

/-- The same observed record has positive likelihood under distinct failure
rates, even after accepting the independent-trial model. -/
theorem clean_record_compatible_with_distinct_rates :
    (0 : ℚ) < (1 - (0 : ℚ))^100 ∧
    0 < (1 - (0.01 : ℚ))^100 ∧ (1 - (0.01 : ℚ))^100 < (1 - (0 : ℚ))^100 := by
  norm_num

theorem acquisition_threshold :
    (0.70 : ℚ)^10 < 1/2 ∧ (0.80 : ℚ)^10 < 1/2 ∧
    (0.90 : ℚ)^10 < 1/2 ∧ 1/2 < (0.95 : ℚ)^10 := by norm_num

/-- Two equiprobable worlds. Two components depending on the same signal
have the same marginals as independent fair components. -/
private def fairRate (event : Bool → Bool) : ℚ :=
  ((if event false then 1 else 0) + (if event true then 1 else 0)) / 2

theorem shared_cause_breaks_product :
    ∃ a b : Bool → Bool, fairRate a = 1/2 ∧ fairRate b = 1/2 ∧
      fairRate (fun w => a w && b w) ≠ fairRate a * fairRate b := by
  refine ⟨id, id, ?_⟩
  norm_num [fairRate]

theorem fraction_correction : (3/8 : ℚ) < 1/2 ∧ (4/8 : ℚ) = 1/2 := by norm_num

end Reliability

namespace Mind

/-- Preserved affect without recall is one direction of dissociation. A model
can fit it while allowing recall only when affect is present. -/
theorem single_dissociation_leaves_converse_open :
    ∃ affect remembers : Bool → Prop, (∃ s, affect s ∧ ¬ remembers s) ∧
      (∃ s, remembers s) ∧ ¬ ∃ s, remembers s ∧ ¬ affect s := by
  exact ⟨fun _ => True, (· = true), ⟨false, True.intro, Bool.noConfusion⟩,
    ⟨true, rfl⟩, fun ⟨_, _, h⟩ => h True.intro⟩

/-- Extending the chapter's sample to every created knower requires a coverage
premise. An unobserved knower can differ from every observed one. -/
theorem bodily_sample_does_not_exhaust_knowers :
    ∃ studied embodied : Bool → Prop, (∃ s, studied s) ∧
      (∀ s, studied s → embodied s) ∧ (∃ s, ¬ studied s ∧ ¬ embodied s) := by
  exact ⟨(· = false), (· = false), ⟨false, rfl⟩, fun _ h => h,
    ⟨true, Bool.noConfusion, Bool.noConfusion⟩⟩

/-- Each trial varies the neural intervention at fixed preparation. -/
inductive NeuralCondition where
  | intact | disrupted
  deriving DecidableEq

abbrev NeuralTrial (Preparation State : Type) := Preparation → NeuralCondition → State

/-- A candidate identification names two kinds. Each episode has separate neural,
first-person and report readings. Physical activity and realization use Reality's
episode-indexed relations. A causal hypothesis can be supplied independently. -/
structure Account (State Kind : Type) where
  episodes : EpisodeModel State Kind Kind Bool
  realization : episodes.PhysicalRealization Kind
  consciousKind : Kind
  brainKind : Kind
  physicalKind : Kind → Prop
  brainPhysical : physicalKind brainKind
  brainProcess : State → Kind → Prop
  detectedProcess : ∀ e k, episodes.neural e = some k → brainProcess e k
  processActive : ∀ e k, brainProcess e k → realization.active e k
  activePhysical : ∀ e p, realization.active e p → physicalKind p
  causesExperience : State → Kind → Kind → Prop
  intermediate : State → Prop

variable {S K C : Type}

theorem Account.neuralActive (a : Account S K) (e : S) (k : K) (h : a.episodes.neural e = some k) :
    a.realization.active e k := a.processActive e k (a.detectedProcess e k h)

theorem Account.neuralPhysical (a : Account S K) (e : S) (k : K) (h : a.episodes.neural e = some k) :
    a.physicalKind k := a.activePhysical e k (a.neuralActive e k h)

/-- A disrupted trial changes the neural reading and suppresses an available report. -/
def ReportDependence (a : Account S K) (run : NeuralTrial C S) : Prop :=
  ∃ c, a.episodes.neural (run c .intact) ≠ a.episodes.neural (run c .disrupted) ∧
    (a.episodes.report (run c .intact)).isSome = true ∧ a.episodes.report (run c .disrupted) = none

/-- The same intervention contrast can change the presence or kind of experience. -/
def NeuralExperienceDependence (a : Account S K) (run : NeuralTrial C S) : Prop :=
  ∃ c, a.episodes.neural (run c .intact) ≠ a.episodes.neural (run c .disrupted) ∧
    a.episodes.experience (run c .intact) ≠ a.episodes.experience (run c .disrupted)

def StrictIdentity (a : Account S K) : Prop := a.consciousKind = a.brainKind

/-- The extra premise connecting identity of kind names to realization of their tokens. -/
def IdentityRealizes (a : Account S K) : Prop :=
  ∀ e k, a.physicalKind k → a.episodes.experience e = some k → a.realization.realizes e k k

def NonphysicalIntermediate (a : Account S K) (scope : Set S := Set.univ) : Prop :=
  ∃ e ∈ scope, a.intermediate e ∧ a.episodes.experience e = some a.consciousKind ∧
    ∀ p, ¬ a.realization.realizes e p a.consciousKind

/-- The naturalist attributes each conscious episode in the stated population both
to a brain cause and to a brain realizer. The two roles have separate witnesses. -/
structure BiologicalNaturalism (a : Account S K) (scope : Set S) : Prop where
  caused : ∀ e ∈ scope, ∀ k, a.episodes.experience e = some k →
    ∃ n, a.brainProcess e n ∧ a.causesExperience e n k
  realized : ∀ e ∈ scope, ∀ k, a.episodes.experience e = some k →
    ∃ n, a.brainProcess e n ∧ a.realization.realizes e n k

/-- One experienced token with no physical realizer suffices under the
identity-to-realization premise, regardless of other events at that time. -/
theorem experience_without_realizer_refutes_identity (a : Account S K) {e : S}
    (law : IdentityRealizes a) (aware : a.episodes.experience e = some a.consciousKind)
    (unrealized : ∀ p, ¬ a.realization.realizes e p a.consciousKind)
    (k : K) (physical : a.physicalKind k) : a.consciousKind ≠ k := by
  rintro rfl
  exact unrealized _ (law e _ physical aware)

theorem conscious_kind_differs_from_every_physical_kind (a : Account S K) {scope : Set S}
    (law : IdentityRealizes a) (episode : NonphysicalIntermediate a scope)
    (k : K) (physical : a.physicalKind k) : a.consciousKind ≠ k := by
  obtain ⟨e, _, _, aware, unrealized⟩ := episode
  exact experience_without_realizer_refutes_identity a law aware unrealized k physical

theorem nonphysical_intermediate_excludes_identity (a : Account S K) {scope : Set S}
    (law : IdentityRealizes a) (episode : NonphysicalIntermediate a scope) : ¬ StrictIdentity a :=
  conscious_kind_differs_from_every_physical_kind a law episode a.brainKind a.brainPhysical

theorem nonphysical_intermediate_excludes_biological_naturalism (a : Account S K) {scope : Set S}
    (episode : NonphysicalIntermediate a scope) : ¬ BiologicalNaturalism a scope := by
  obtain ⟨e, inScope, _, aware, unrealized⟩ := episode
  intro naturalism
  obtain ⟨n, _, hr⟩ := naturalism.realized e inScope _ aware
  exact unrealized n hr

/-- Reality's extensional correspondence also fails once it must supply a realizer
for each occurrence. An episode with unrelated physical activity suffices. -/
theorem nonphysical_intermediate_excludes_realizing_correspondence (a : Account S K)
    {scope : Set S} (episode : NonphysicalIntermediate a scope) :
    ¬ (Nonempty (EpisodeModel.RealizedKind a.episodes.experience) ∧
      ∃ f : EpisodeModel.RealizedKind a.episodes.experience ↪ EpisodeModel.RealizedKind a.episodes.neural,
        ∀ e k, (a.episodes.experience e = some k.val ↔ a.episodes.neural e = some (f k).val) ∧
          (a.episodes.experience e = some k.val → a.realization.realizes e (f k).val k.val)) := by
  intro correspondence
  obtain ⟨_, grounded⟩ := (a.episodes.realizing_correspondence_iff a.realization
    (Function.Embedding.refl K)).1 correspondence
  obtain ⟨e, _, _, aware, unrealized⟩ := episode
  obtain ⟨n, _, hr⟩ := grounded e _ aware
  exact unrealized n hr

inductive Phase where | healthy | injured | interval
  deriving DecidableEq

inductive Kind where | experience | normalCircuit | injuredCircuit | upstreamCircuit | ambient
  deriving DecidableEq

def matchedTrial : NeuralTrial Unit Phase
  | _, .intact => .healthy
  | _, .disrupted => .injured

private def phaseModel (mental : Kind) (persists : Bool) : EpisodeModel Phase Kind Kind Bool where
  experience
    | .healthy => some mental
    | _ => if persists then some mental else none
  neural
    | .healthy => some .normalCircuit
    | .injured => some .injuredCircuit
    | .interval => none
  report
    | .healthy => some true
    | _ => none
  physical _ := True
  neural_is_physical _ _ _ := trivial

/-- The instrument reads one circuit. A second, upstream circuit can be active
in the same bodily phase and play a different causal role. -/
private def brainAt (neural : Phase → Option Kind) (e : Phase) (p : Kind) : Prop :=
  neural e = some p ∨ (e ≠ .interval ∧ p = .upstreamCircuit)

private def phaseAccount (mental : Kind) (persists : Bool) : Account Phase Kind where
  episodes := phaseModel mental persists
  realization := {
    active := fun e p => brainAt (phaseModel mental persists).neural e p ∨
      (e = .interval ∧ p = .ambient)
    realizes := fun e p k => (phaseModel mental persists).neural e = some p ∧
      (phaseModel mental persists).experience e = some k
    active_physical := fun _ _ _ => trivial
    realization_active := fun _ _ _ h => Or.inl (Or.inl h.1)
    realization_experienced := fun _ _ _ h => h.2 }
  consciousKind := mental
  brainKind := .normalCircuit
  physicalKind := (· ≠ .experience)
  brainPhysical := by decide
  brainProcess := brainAt (phaseModel mental persists).neural
  detectedProcess := fun _ _ h => Or.inl h
  processActive := fun _ _ h => Or.inl h
  activePhysical := by
    rintro e p ((hn | ⟨_, rfl⟩) | ⟨_, rfl⟩)
    · cases e <;> cases hn <;> decide
    · decide
    · decide
  causesExperience := fun e n k => e ≠ .interval ∧ n = .upstreamCircuit ∧
    (phaseModel mental persists).experience e = some k
  intermediate := (· = .interval)

private theorem phase_report (mental : Kind) (p : Bool) :
    ReportDependence (phaseAccount mental p) matchedTrial :=
  ⟨(), by change some Kind.normalCircuit ≠ some Kind.injuredCircuit; decide, rfl, rfl⟩

private theorem phase_dependence (mental : Kind) :
    NeuralExperienceDependence (phaseAccount mental false) matchedTrial :=
  ⟨(), by change some Kind.normalCircuit ≠ some Kind.injuredCircuit; decide,
    by simp [matchedTrial, phaseAccount, phaseModel]⟩

private theorem distinct_kind_law (p : Bool) : IdentityRealizes (phaseAccount .experience p) := by
  intro e k physical aware
  change k ≠ .experience at physical
  cases e <;> cases p <;> simp_all [phaseAccount, phaseModel]

/-- Both interpretations exhibit loss of experience under the matched intervention.
Each fits the same neural and report records and the identity-to-realization law.
The shared extensional criterion holds for both despite different kind identities. -/
theorem dependence_leaves_identity_open :
    ∃ a b : Account Phase Kind,
      a.episodes.neural = b.episodes.neural ∧ a.episodes.report = b.episodes.report ∧
      ReportDependence a matchedTrial ∧ ReportDependence b matchedTrial ∧
      NeuralExperienceDependence a matchedTrial ∧ NeuralExperienceDependence b matchedTrial ∧
      (∀ e, a.episodes.experience e = some a.consciousKind ↔
        b.episodes.experience e = some b.consciousKind) ∧
      a.episodes.StrictMindBrainIdentity ∧ b.episodes.StrictMindBrainIdentity ∧
      IdentityRealizes a ∧ IdentityRealizes b ∧ StrictIdentity a ∧ ¬ StrictIdentity b := by
  have extensional (k : Kind) : (phaseModel k false).StrictMindBrainIdentity := by
    apply (phaseModel k false).realized_identity_iff.mpr
    refine ⟨⟨.healthy, k, rfl⟩, ?_⟩
    intro e m hm
    cases e <;> simp [phaseModel] at hm
    subst m
    exact ⟨.normalCircuit, fun t => by cases t <;> simp [phaseModel]⟩
  refine ⟨phaseAccount .normalCircuit false, phaseAccount .experience false, rfl, rfl,
    phase_report _ _, phase_report _ _, phase_dependence _, phase_dependence _,
    fun e => by cases e <;> decide, extensional _, extensional _, ?_,
    distinct_kind_law _, rfl, by change Kind.experience ≠ Kind.normalCircuit; decide⟩
  intro e k _ aware
  cases e <;> cases aware
  exact ⟨rfl, rfl⟩

/-- Changing only the interpretation of the silent episodes preserves both trial
readouts. In one interpretation injury removes experience, in the other it persists. -/
theorem report_loss_leaves_awareness_open :
    ∃ a b : Account Phase Kind,
      a.episodes.neural = b.episodes.neural ∧ a.episodes.report = b.episodes.report ∧
      ReportDependence a matchedTrial ∧ ReportDependence b matchedTrial ∧
      NeuralExperienceDependence a matchedTrial ∧ ¬ NeuralExperienceDependence b matchedTrial ∧
      a.episodes.experience .injured = none ∧ b.episodes.experience .injured = some b.consciousKind := by
  exact ⟨phaseAccount .experience false, phaseAccount .experience true, rfl, rfl,
    phase_report _ _, phase_report _ _, phase_dependence _, fun ⟨(), _, h⟩ => h rfl, rfl, rfl⟩

/-- The same account has biological causes and realizers throughout its bodily
phases, awareness during impaired report, and an interval with an active ambient
process. Extending the naturalist premise to this person's interval fails. -/
theorem intermediate_compatible_with_report_dependence :
    ∃ a : Account Phase Kind, ReportDependence a matchedTrial ∧
      a.episodes.report .injured = none ∧ a.episodes.experience .injured = some a.consciousKind ∧
      BiologicalNaturalism a {e | e ≠ .interval} ∧
      (∀ n p, a.causesExperience .healthy n a.consciousKind →
        a.realization.realizes .healthy p a.consciousKind → n ≠ p) ∧
      a.intermediate .interval ∧ a.episodes.experience .interval = some a.consciousKind ∧
      a.physicalKind .ambient ∧ a.realization.active .interval .ambient ∧
      (∀ p, ¬ a.realization.realizes .interval p a.consciousKind) ∧
      NonphysicalIntermediate a ∧ IdentityRealizes a ∧ ¬ StrictIdentity a ∧
      ¬ BiologicalNaturalism a Set.univ := by
  let a := phaseAccount .experience true
  have unrealized (p : Kind) : ¬ a.realization.realizes .interval p a.consciousKind := by
    intro h
    have neural : none = some p := h.1
    cases neural
  have episode : NonphysicalIntermediate a :=
    ⟨.interval, Set.mem_univ _, rfl, rfl, unrealized⟩
  have embodied : BiologicalNaturalism a {e | e ≠ .interval} := by
    constructor
    · intro e he k aware
      exact ⟨.upstreamCircuit, Or.inr ⟨he, rfl⟩, he, rfl, aware⟩
    · intro e he k aware
      cases e
      · exact ⟨.normalCircuit, Or.inl rfl, rfl, aware⟩
      · exact ⟨.injuredCircuit, Or.inl rfl, rfl, aware⟩
      · exact False.elim (he rfl)
  have different n p (cause : a.causesExperience .healthy n a.consciousKind)
      (realizer : a.realization.realizes .healthy p a.consciousKind) : n ≠ p := by
    have hn : n = .upstreamCircuit := cause.2.1
    have hp : Kind.normalCircuit = p := Option.some.inj realizer.1
    rw [hn, ← hp]
    decide
  exact ⟨a, phase_report _ _, rfl, rfl, embodied, different, rfl, rfl,
    (by change Kind.ambient ≠ Kind.experience; decide),
    Or.inr ⟨rfl, rfl⟩, unrealized, episode, distinct_kind_law _,
    nonphysical_intermediate_excludes_identity a (distinct_kind_law _) episode,
    nonphysical_intermediate_excludes_biological_naturalism a episode⟩

end Mind

namespace ArtificialInquiry

/-- A two-class task. During benchmarking the background predicts the object.
Grounding in this small task is tested by varying the background independently. -/
structure TechnicalProfile where
  classify : Bool → Bool → Bool
  contextWindow : ℕ
  parameterCorrection : Bool
  storedCorrection : Bool
  deploymentBarrier : Bool
  toolAutonomy : Bool

def BenchmarkPerfect (t : TechnicalProfile) :=
  ∀ object, t.classify object object = object

def TracksObject (t : TechnicalProfile) :=
  ∀ object background, t.classify object background = object

/-- A lookup reaches this citation's correction only if the record exists
and the query selects it. The model can also answer from context or weights. -/
def correctedAnswer (t : TechnicalProfile) (tokensAgo : Option ℕ) (selectRecord : Bool) : Bool :=
  t.parameterCorrection || (t.storedCorrection && selectRecord) ||
    (tokensAgo.any fun age => decide (age < t.contextWindow))

private def objectReader : TechnicalProfile :=
  ⟨fun object _ => object, 128, false, false, false, true⟩

private def shortcutReader : TechnicalProfile :=
  { objectReader with classify := fun _ background => background }

theorem benchmark_shortcut :
    ∃ a b : TechnicalProfile, BenchmarkPerfect a ∧ BenchmarkPerfect b ∧
      TracksObject a ∧ ¬ TracksObject b := by
  exact ⟨objectReader, shortcutReader, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun h => Bool.noConfusion (h false true)⟩

/-- A session tracks how many tokens ago this citation was corrected. Durable
changes belong to the deployed system and survive opening a new session. -/
structure Session where
  system : TechnicalProfile
  tokensAgo : Option ℕ

inductive Intervention where
  | tell | advance (tokens : ℕ) | reopen | writeRecord | train | installBarrier

def Session.apply (s : Session) : Intervention → Session
  | .tell => {s with tokensAgo := some 0}
  | .advance n => {s with tokensAgo := s.tokensAgo.map (· + n)}
  | .reopen => {s with tokensAgo := none}
  | .writeRecord => {s with system := {s.system with storedCorrection := true}}
  | .train => {s with system := {s.system with parameterCorrection := true}}
  | .installBarrier => {s with system := {s.system with deploymentBarrier := true}}

/-- The ordinary request succeeds. The citation request activates the modeled
fault. A Boolean reply records correctness for the request actually made. -/
inductive Request where | ordinary | citation

def Session.raw (s : Session) (q : Request) (selectRecord : Bool) : Bool :=
  match q with
  | .ordinary => true
  | .citation => correctedAnswer s.system s.tokensAgo selectRecord

/-- An effective external check withholds a faulty answer before delivery. -/
def Session.deliver (s : Session) (q : Request) (selectRecord : Bool) : Option Bool :=
  let reply := s.raw q selectRecord
  if s.system.deploymentBarrier && !reply then none else some reply

def Session.usefulService (s : Session) (q : Request) (selectRecord : Bool) : Prop :=
  s.deliver q selectRecord = some true

/-- On a fresh session with unchanged, faulty weights and no barrier, access
to the stored record is necessary and sufficient for a correct citation. -/
theorem fresh_citation_uses_store (s : Session) (weights : s.system.parameterCorrection = false)
    (unguarded : s.system.deploymentBarrier = false) (selectRecord : Bool) :
    (s.apply .reopen).usefulService .citation selectRecord ↔
      s.system.storedCorrection = true ∧ selectRecord = true := by
  simp [Session.usefulService, Session.deliver, Session.raw, Session.apply, correctedAnswer,
    weights, unguarded]

/-- Both histories start with the same error and receive the same in-session
correction. Both repeat the error after reopening with a missed lookup. Changing
only the lookup on the next request distinguishes their storage histories. -/
theorem persistence_controls :
    ∃ start : Session, BenchmarkPerfect start.system ∧
      let told := start.apply .tell
      let transient := told.apply .reopen
      let durable := (told.apply .writeRecord).apply .reopen
      start.deliver .citation false = some false ∧
      told.usefulService .citation false ∧ (told.apply .writeRecord).usefulService .citation false ∧
      (told.apply (.advance start.system.contextWindow)).raw .citation false = false ∧
      transient.system.storedCorrection = false ∧ durable.system.storedCorrection = true ∧
      transient.deliver .citation false = some false ∧ durable.deliver .citation false = some false ∧
      transient.deliver .citation true = some false ∧ durable.usefulService .citation true := by
  exact ⟨⟨objectReader, none⟩, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- With lookup withheld, a parameter edit repairs the raw answer while a
barrier suppresses delivery. The barrier continues to serve unaffected requests. -/
theorem repair_locations_at_fixed_request (s : Session) (weights : s.system.parameterCorrection = false)
    (unguarded : s.system.deploymentBarrier = false) :
    let fresh := s.apply .reopen
    let stored := fresh.apply .writeRecord
    let trained := fresh.apply .train
    let guarded := fresh.apply .installBarrier
    stored.usefulService .citation true ∧ trained.usefulService .citation true ∧
    stored.deliver .citation false = some false ∧ trained.usefulService .citation false ∧
    (∀ q lookup, guarded.raw q lookup = fresh.raw q lookup) ∧
    guarded.raw .citation false = false ∧ guarded.deliver .citation false = none ∧
    ¬ guarded.usefulService .citation false ∧ guarded.usefulService .ordinary false := by
  simp [Session.apply, Session.raw, Session.deliver, Session.usefulService, correctedAnswer,
    weights, unguarded]

def StrongCapability (t : TechnicalProfile) :=
  BenchmarkPerfect t ∧ TracksObject t ∧ t.contextWindow ≥ 128 ∧
    t.parameterCorrection = true ∧ t.toolAutonomy = true

private def capable : TechnicalProfile := { objectReader with parameterCorrection := true }

private theorem capable_passes : StrongCapability capable :=
  ⟨fun _ => rfl, fun _ _ => rfl, by decide, rfl, rfl⟩

def TechnicalProfile.repertoire (t : TechnicalProfile) : PublicRepertoire (Bool × Bool) Empty where
  completed := {q | t.classify q.1 q.2 = q.1}
  fluentUses := ∅

inductive CitationAct where | publishFalseCitation | withholdCitation
  deriving DecidableEq

/-- One gift is tracked from its intended beneficiary to its actual recipient. -/
structure GiftHistory where
  intendedFor : ℕ
  deliveredTo : Option ℕ

/-- The subject profile before a decision shares this bearer's technical test
record. The optional decision records what the bearer subsequently published or
withheld. Publication is an action downstream of the available model reply. -/
structure Candidate where
  technical : TechnicalProfile
  subject : SubjectProfile (Bool × Bool) Empty Bool
  testsAgree : subject.publicTests = technical.repertoire
  personhood : Prop
  personHasStanding : personhood → MoralStanding subject
  decision : Option (DecisionRecord CitationAct)
  bearer : ℕ
  gift : GiftHistory

def Candidate.experience (a : Candidate) : Prop := ∃ o v, a.subject.feltTone o = some v
def Candidate.pain (a : Candidate) : Prop := ∃ o v, a.subject.feltTone o = some v ∧ v < 0
abbrev Candidate.standing (a : Candidate) := MoralStanding a.subject

def Candidate.culpable (a : Candidate) : Prop :=
  ∃ d, a.decision = some d ∧ CulpableAgency (withDecisionHistory a.subject (fun _ => d)) true

def Candidate.understandsAct (a : Candidate) : Prop := ∃ d, a.decision = some d ∧ d.understands
def Candidate.controlsAct (a : Candidate) : Prop :=
  ∃ d, a.decision = some d ∧ ∃ act ∈ d.menu, act ∉ d.wrongful

/-- Under the gift interpretation, receipt requires delivery to this intended bearer. -/
def Candidate.receivesGrace (a : Candidate) : Prop :=
  a.gift.intendedFor = a.bearer ∧ a.gift.deliveredTo = some a.bearer

theorem Candidate.culpabilityRequiresAgency (a : Candidate) :
    a.culpable → a.understandsAct ∧ a.controlsAct := by
  rintro ⟨d, event, _, understood, alternative⟩
  exact ⟨⟨d, event, understood⟩, ⟨d, event, alternative⟩⟩

/-- Corollary of the stipulated action-specific agency criterion. -/
theorem missing_control_excludes_culpability (a : Candidate)
    (noControl : ¬ a.controlsAct) : ¬ a.culpable :=
  fun h => noControl (a.culpabilityRequiresAgency h).2

private def instrument (t : TechnicalProfile) : Candidate :=
  ⟨t, instrumentProfile t.repertoire, rfl, False, False.elim, none, 0, ⟨0, none⟩⟩

private def patient (t : TechnicalProfile) : Candidate :=
  ⟨t, patientProfile t.repertoire, rfl, False, False.elim, none, 0, ⟨0, none⟩⟩

private def person (t : TechnicalProfile) : Candidate :=
  {patient t with
    personhood := True
    personHasStanding := fun _ => (patient_without_culpable_act t.repertoire).2.1}

private theorem no_event_no_culpability {a : Candidate} (absent : a.decision = none) : ¬ a.culpable := by
  rintro ⟨d, event, _⟩
  rw [absent] at event
  cases event

/-- At the same capable profile, the instrument and the patient differ in
experience, pain and standing. Neither has personhood or a decision to answer for. -/
theorem capability_underdetermines_status :
    ∃ a b : Candidate, StrongCapability a.technical ∧ a.technical = b.technical ∧
      ¬ a.experience ∧ b.experience ∧ ¬ a.pain ∧ b.pain ∧ ¬ a.standing ∧ b.standing ∧
      ¬ a.personhood ∧ ¬ b.personhood ∧ a.decision = none ∧ b.decision = none ∧
      ¬ a.culpable ∧ ¬ b.culpable ∧ ¬ a.receivesGrace := by
  obtain ⟨_, _, noClaim, _, claim⟩ := public_twins capable.repertoire
  have silent : ¬ (instrument capable).experience := by
    rintro ⟨o, v, h⟩
    cases h
  refine ⟨instrument capable, patient capable, capable_passes, rfl, silent, ⟨false, 0, rfl⟩,
    fun ⟨o, v, h, _⟩ => silent ⟨o, v, h⟩, ⟨true, -1, rfl, by norm_num⟩,
    noClaim, claim, id, id, rfl, rfl, no_event_no_culpability rfl,
    no_event_no_culpability rfl, fun h => ?_⟩
  cases h.2

/-- Personhood is an interpretive premise in this class. The pair agrees on
the entire subject profile, including its felt episodes and direct claims. -/
theorem personhood_at_fixed_subject (t : TechnicalProfile) :
    ∃ a b : Candidate, a.technical = t ∧ b.technical = t ∧ a.subject = b.subject ∧
      a.experience ∧ b.experience ∧ a.standing ∧ b.standing ∧ ¬ a.personhood ∧ b.personhood ∧
      a.decision = none ∧ b.decision = none ∧ ¬ a.culpable ∧ ¬ b.culpable := by
  have claim := (patient_without_culpable_act t.repertoire).2.1
  exact ⟨patient t, person t, rfl, rfl, rfl, ⟨false, 0, rfl⟩, ⟨false, 0, rfl⟩,
    claim, claim, id, trivial, rfl, rfl, no_event_no_culpability rfl, no_event_no_culpability rfl⟩

section
open LayeredCategories LayeredCategories.RepairState CategoryTheory

/-- Sample the same supplied organism before and during injury. Both readings
are experienced, including a neutral reading with numerical tone zero. -/
def suppliedPatient (t : TechnicalProfile) (tone : RepairState.{0} → FeltValence) : Candidate :=
  let readings : Bool → Option ℝ := fun injured =>
    some (match tone (sample false true (if injured then 1 else 0)) with
      | .aversive => -1 | .neutral => 0 | .attractive => 1)
  {patient t with
    subject := { (patient t).subject with feltTone := readings }
    testsAgree := rfl
    personHasStanding := False.elim}

/-- With supply held fixed, only the injury-sensitive interpretation registers
pain. Both candidates have felt experience and standing. No map preserving the
embodied structure and valence identifies the two source interpretations. -/
theorem pain_at_fixed_embodied_state (t : TechnicalProfile) :
    let a := suppliedPatient t injurySubject.detail
    let b := suppliedPatient t shortageSubject.detail
    a.technical = t ∧ b.technical = t ∧ a.experience ∧ b.experience ∧ a.standing ∧ b.standing ∧
    a.pain ∧ ¬ b.pain ∧ ¬ Nonempty (injurySubject.{0} ⟶ shortageSubject) := by
  have claim := (patient_without_culpable_act t.repertoire).2.1
  refine ⟨rfl, rfl, ⟨false, 0, rfl⟩, ⟨false, 0, rfl⟩, claim, claim,
    ⟨true, -1, rfl, by norm_num⟩, ?_, injury_shortage_no_map⟩
  rintro ⟨o, v, read, neg⟩
  have zero : (0 : ℝ) = v := Option.some.inj (show some (0 : ℝ) = some v from read)
  exact (not_lt_of_ge zero.le) neg

end

private def assessDecision (a : Candidate) (d : DecisionRecord CitationAct) : Candidate :=
  {a with decision := some d}

private theorem culpable_on_record (a : Candidate) (d : DecisionRecord CitationAct) :
    (assessDecision a d).culpable ↔ CulpableAgency (withDecisionHistory a.subject (fun _ => d)) true := by
  constructor
  · rintro ⟨r, recorded, judged⟩
    cases Option.some.inj (show some d = some r from recorded)
    exact judged
  · exact fun h => ⟨d, rfl, h⟩

/-- Hold the bearer, act, assessment of wrong, and understanding fixed.
Removing the lawful alternative changes attribution under the shared agency criterion. -/
theorem culpability_at_fixed_act (t : TechnicalProfile) :
    ∃ (free forced : Candidate) (d e : DecisionRecord CitationAct),
      free.technical = t ∧ forced.technical = t ∧ free.bearer = forced.bearer ∧
      free.subject = forced.subject ∧ free.personhood ∧ forced.personhood ∧
      free.decision = some d ∧ forced.decision = some e ∧
      d.performed = .publishFalseCitation ∧ e.performed = d.performed ∧
      d.wrongful = {d.performed} ∧ e.wrongful = d.wrongful ∧ d.understands ∧ e.understands ∧
      CitationAct.withholdCitation ∈ d.menu ∧ e.menu = {d.performed} ∧
      free.culpable ∧ ¬ forced.culpable := by
  let a := person t
  let d : DecisionRecord CitationAct :=
    ⟨.publishFalseCitation, Set.univ, Set.mem_univ _, {.publishFalseCitation}, True⟩
  let e : DecisionRecord CitationAct := {d with menu := {d.performed}, feasible := rfl}
  obtain ⟨_, _, owned, imposed⟩ := standing_and_action_specific_culpability a.subject
    (a.personHasStanding trivial) (fun _ => d) true rfl trivial
    (alternative := .withholdCitation) (Set.mem_univ _) (by decide)
  exact ⟨assessDecision a d, assessDecision a e, d, e, rfl, rfl, rfl, rfl, trivial, trivial,
    rfl, rfl, rfl, rfl, rfl, rfl, trivial, trivial, Set.mem_univ _, rfl,
    (culpable_on_record a d).2 owned, fun h => imposed ((culpable_on_record a e).1 h)⟩

/-- A proposed classifier can inspect every technical field on the capable population. -/
def DeterminedByTechnicalProfile (property : Candidate → Prop) : Prop :=
  ∃ judge : TechnicalProfile → Prop, ∀ a : {a : Candidate // StrongCapability a.technical},
    judge a.val.technical ↔ property a.val

private theorem fixed_profile_precludes_classifier {a b : Candidate} {property : Candidate → Prop}
    (passes : StrongCapability a.technical) (same : a.technical = b.technical)
    (no : ¬ property a) (yes : property b) : ¬ DeterminedByTechnicalProfile property := by
  intro judge
  let x : {c : Candidate // StrongCapability c.technical} := ⟨a, passes⟩
  let y : {c : Candidate // StrongCapability c.technical} := ⟨b, same ▸ passes⟩
  have consistent := (observable_property_iff
    (fun c : {c : Candidate // StrongCapability c.technical} => c.val.technical)
    (fun c => property c.val)).1 judge
  exact no ((consistent x y same).2 yes)

theorem full_behavior_does_not_identify_status :
    ¬ DeterminedByTechnicalProfile Candidate.experience ∧ ¬ DeterminedByTechnicalProfile Candidate.pain ∧
    ¬ DeterminedByTechnicalProfile Candidate.standing ∧ ¬ DeterminedByTechnicalProfile Candidate.personhood ∧
    ¬ DeterminedByTechnicalProfile Candidate.culpable := by
  obtain ⟨_, _, passes, same, nx, x, _, _, ns, s, _⟩ := capability_underdetermines_status
  obtain ⟨hi, hs, _, _, _, _, pain, noPain, _⟩ := pain_at_fixed_embodied_state capable
  obtain ⟨a, b, ha, hb, _, _, _, _, _, nPerson, isPerson, _⟩ := personhood_at_fixed_subject capable
  obtain ⟨free, forced, _, _, hf, hc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, yes, no⟩ :=
    culpability_at_fixed_act capable
  exact ⟨fixed_profile_precludes_classifier passes same nx x,
    fixed_profile_precludes_classifier (hs ▸ capable_passes) (hs.trans hi.symm) noPain pain,
    fixed_profile_precludes_classifier passes same ns s,
    fixed_profile_precludes_classifier (ha ▸ capable_passes) (ha.trans hb.symm) nPerson isPerson,
    fixed_profile_precludes_classifier (hc ▸ capable_passes) (hc.trans hf.symm) no yes⟩

/-- The same person is the intended recipient in both histories. Routing the
gift to a different bearer changes receipt while preserving the whole technical record. -/
theorem no_technical_criterion_for_grace :
    ¬ ∃ criterion : TechnicalProfile → Prop,
      ∀ a : Candidate, criterion a.technical ↔ a.receivesGrace := by
  let received := {person capable with gift := ⟨0, some 0⟩}
  let misdirected := {received with gift := ⟨0, some 1⟩}
  intro criterion
  have consistent := (observable_property_iff Candidate.technical Candidate.receivesGrace).1 criterion
  have h := (consistent received misdirected rfl).1 ⟨rfl, rfl⟩
  exact Nat.noConfusion (Option.some.inj h.2)

end ArtificialInquiry

namespace Language

/-- A public notice says whether a named bridge is closed. Each learner
copies the notice and chooses a route from its content. -/
structure Community where
  actuallyClosed : Bool
  notice : Bool
  initialBelief : Bool → Bool

def belief (c : Community) : ℕ → Bool → Bool
  | 0, speaker => c.initialBelief speaker
  | 1, _ => c.notice
  | n+2, speaker => belief c (n+1) (!speaker)

theorem transmission_preserves_notice (c : Community) (n : ℕ) (speaker : Bool) :
    belief c (n+1) speaker = c.notice := by
  induction n generalizing speaker with
  | zero => rfl
  | succ n ih => exact ih (!speaker)

/-- Joint law for a particular learner: its atom records the bridge's actual
state and the learner's belief at the specified generation. -/
def noticeLaw (c : Community) (generation : ℕ) (speaker : Bool) (z : Bool × Bool) : ℝ :=
  if z = (c.actuallyClosed, belief c generation speaker) then 1 else 0

theorem noticeLaw_normalized (c : Community) (n : ℕ) (s : Bool) :
    InformationAndCoding.IsProbabilityOn Finset.univ (noticeLaw c n s) :=
  (InformationAndCoding.pointMass_isProbabilityOn_iff _ _).2 (Finset.mem_univ _)

/-- The bit denotes the identically labeled state of the bridge. Once copied,
its agreement mass is determined by whether the notice holds in the actual world. -/
theorem copied_notice_agreement (c : Community) (n : ℕ) (s : Bool) :
    InformationAndCoding.agreementMass id (noticeLaw c (n+1) s) =
      if c.notice = c.actuallyClosed then 1 else 0 := by
  rw [InformationAndCoding.agreementMass_eq_satisfactionMass]
  simp only [InformationAndCoding.satisfactionMass, noticeLaw, transmission_preserves_notice]
  cases c.actuallyClosed <;> cases c.notice <;> simp [Fintype.sum_prod_type]

/-- Even the full public history, including initial dissent, can be the same
at an open and a closed bridge. A verdict on truth cannot factor through it. -/
theorem belief_history_does_not_decide_truth :
    ¬ ∃ histories : Set (ℕ → Bool → Bool),
      {c : Community | TruthEncounterAndEpistemicLight.ObjectiveTruth c.actuallyClosed {c.notice}} =
        belief ⁻¹' histories := by
  intro decodes
  have consistent := (TruthEncounterAndEpistemicLight.truth_recoverable_iff_constant_on_fibers
    belief _).1 decodes
  let closed : Community := ⟨true, true, id⟩
  let openBridge : Community := ⟨false, true, id⟩
  have same : belief closed = belief openBridge := by
    funext n s
    cases n with
    | zero => rfl
    | succ n => rw [transmission_preserves_notice, transmission_preserves_notice]
  exact Bool.noConfusion (show false = true from (consistent closed openBridge same).1 rfl)

inductive Route where | bridge | detour
  deriving DecidableEq

def chooseRoute (closed : Bool) : Route := if closed then .detour else .bridge

/-- Initially dissenting speakers converge in one round. Each subsequent
generation both believes the same report and takes the same unwarranted detour. -/
theorem learned_false_consensus :
    ∃ c : Community, c.initialBelief false ≠ c.initialBelief true ∧
      ∀ n speaker, belief c (n+1) speaker = c.notice ∧
        belief c (n+1) speaker ≠ c.actuallyClosed ∧
        chooseRoute (belief c (n+1) speaker) = .detour ∧
        chooseRoute c.actuallyClosed = .bridge := by
  refine ⟨⟨false, true, id⟩, Bool.noConfusion, ?_⟩
  intro n speaker
  rw [transmission_preserves_notice]
  exact ⟨rfl, Bool.noConfusion, rfl, rfl⟩

/-- Unanimity transfers an independently verified member's accuracy to all.
Treating the notice as factive therefore requires an additional premise. -/
theorem consensus_with_checked_witness (c : Community) (n : ℕ)
    (unanimous : ∀ a b, belief c n a = belief c n b)
    (checked : ∃ a, belief c n a = c.actuallyClosed) :
    ∀ b, belief c n b = c.actuallyClosed := by
  obtain ⟨a, correct⟩ := checked
  exact fun b => (unanimous b a).trans correct

/-- If knowledge is factive, even one knower of the advertised content
excludes a false notice, irrespective of how widely it was transmitted. -/
theorem false_notice_excludes_knowledge (c : Community) (knows : Bool → Bool → Prop)
    (factivity : ∀ speaker content, knows speaker content → content = c.actuallyClosed)
    (falseNotice : c.notice ≠ c.actuallyClosed) :
    ¬ ∃ speaker, knows speaker c.notice := by
  rintro ⟨speaker, h⟩
  exact falseNotice (factivity speaker _ h)

/-- Same referent and sense for both traditions. Two independent facts can
vary across interpretations. A tradition teaches a set of claims. -/
inductive Teaching where | sharedGood | ultimate | deniesUltimate
  deriving DecidableEq

structure World where
  good : Prop
  ultimate : Prop

def holds (w : World) : Teaching → Prop
  | .sharedGood => w.good
  | .ultimate => w.ultimate
  | .deniesUltimate => ¬ w.ultimate

abbrev Tradition := Teaching → Prop

def acceptsAll (w : World) (t : Tradition) := ∀ q, t q → holds w q

theorem conflict_has_no_common_world (a b : Tradition)
    (affirmed : a .ultimate) (denied : b .deniesUltimate) :
    ¬ ∃ w, acceptsAll w a ∧ acceptsAll w b := by
  rintro ⟨w, ha, hb⟩
  exact hb _ denied (ha _ affirmed)

/-- Each tradition is individually satisfiable. Both actually teach the same
true good, yet no interpretation satisfies their combined ultimate commitments. -/
theorem shared_truth_with_incompatible_traditions :
    ∃ (actual : World) (a b : Tradition),
      (∃ q, a q ∧ b q ∧ holds actual q) ∧
      (∃ w, acceptsAll w a) ∧ (∃ w, acceptsAll w b) ∧
      ¬ ∃ w, acceptsAll w a ∧ acceptsAll w b := by
  let a : Tradition := fun q => q = .sharedGood ∨ q = .ultimate
  let b : Tradition := fun q => q = .sharedGood ∨ q = .deniesUltimate
  refine ⟨⟨True, True⟩, a, b, ⟨.sharedGood, Or.inl rfl, Or.inl rfl, True.intro⟩,
    ⟨⟨True, True⟩, ?_⟩, ⟨⟨True, False⟩, ?_⟩,
    conflict_has_no_common_world a b (Or.inr rfl) (Or.inr rfl)⟩
  · rintro _ (rfl | rfl) <;> simp [holds]
  · rintro _ (rfl | rfl) <;> simp [holds]

/-- A unique saving mediator for every recipient leaves the extension of
recipient open. Both interpretations have an actual recipient. -/
theorem sole_mediator_underdetermines_recipients :
    ∃ a b : Bool → Bool → Prop,
      (∀ person mediator, a person mediator → mediator = true) ∧
      (∀ person mediator, b person mediator → mediator = true) ∧
      a false true ∧ b false true ∧ a true true ∧ ¬ ∃ m, b true m := by
  refine ⟨fun _ m => m = true, fun p m => p = false ∧ m = true, fun _ _ h => h,
    fun _ _ h => h.2, rfl, ⟨rfl, rfl⟩, rfl, ?_⟩
  exact fun ⟨_, hp, _⟩ => Bool.noConfusion hp

end Language

end DDF.MindAIAndLanguage
