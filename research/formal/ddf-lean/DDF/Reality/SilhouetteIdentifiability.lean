import DDF.Foundations.ModalAndOntology
import DDF.Interop.MeasureTheoreticFineTuning
import DDF.Reality.CanonicalPurposeTower
import DDF.Reality.TypedBridgeConstitution
import Mathlib.Tactic

/-!
# Multi-Domain Silhouette Identifiability, Observer Selection, and Triadic Projections

## Big Picture: What Is This File Doing and Why?

Imagine trying to infer who lives in a house without ever stepping inside to
meet them directly. Instead, you inspect clues across multiple independent
channels ("domains"): chair heights, doorknob heights, desk clearances, wear
patterns, and sampled hazards. Some occupant traits can be **uniquely
reconstructed** from overlapping clues (`identified`), some can only be narrowed
to a range (`bounded`), and others (like the occupant's blood type) remain
**provably invisible (`free`)** no matter how carefully you measure the furniture.

This module turns that intuition into a rigorous Lean 4 **tomography and
identifiability calculus** covering six core boundaries:

1. **What Observations Can Reconstruct vs. What Stays Provably `Free` (`Room(S, D)`):**
   Connects multi-domain observation channels directly to
   `ModalAndOntology.factors_through_fun_iff` and `no_functional_of_fiber_separation`:
   - `identifiable_iff_const_on_classes`: A latent trait is uniquely recoverable
     IF AND ONLY IF it is constant on every observational equivalence class.
   - `hidden_factor_never_identified`: If states split as `Shape × Hidden` and
     every channel reads only `Shape`, NO non-constant property of `Hidden` can
     ever be recovered by any downstream estimator!
   - Also proves monotonicity of adding channels (`feasible_antitone_insert`),
     strict shrinkage vs. redundant channels (`strict_shrinkage_iff_witness`,
     `zero_global_refinement_iff_redundant`), finite pigeonhole capacity bounds
     (`card_le_of_identifies`), and independent overlap ceilings (`overlap_agreement_bound`).
2. **Shared-Nuisance Intersection & Why Adverse Realities Can Never Be Filtered Out:**
   - `short_chair_tall_doorknob_conflict`: Passing each domain separately using
     mutually contradictory excuses (`z = short` for the chair, `z = tall` for
     the doorknob) passes marginal feasibility yet fails joint feasibility under
     ONE shared occupant.
   - `adverse_not_filterable` & `sampled_adverse_retains_positive_weight`:
     While a commemorative 98-foot chair monument can be excluded from sitting-height
     averages solely because of its independently recorded non-use, **NO adverse
     empirical reality** (such as historical child mortality or deep-time
     predation) can EVER be filtered out or downweighted below its actual
     sampled frequency!
3. **Worked Linear Reconstruction (`linearRoom`):**
   Concrete rational example where `h + r` and `h - r` uniquely reconstruct
   seated height `h` and arm reach `r`, adding the redundant channel `2 * (h + r)`
   produces exact zero refinement, and hidden blood type `t` remains provably `free`.
4. **Observer-Selection Screening, Selection Twins, & Continuous Measure Bridge:**
   - `selection_screens_off_finite`: Any condition entailed by observer existence
     receives conditional likelihood ratio `1` between competing observer-permitting
     models (statistical overlap, NEVER implying embodiment lies outside purpose!).
   - `surplus_needed_for_discrimination`: Distinguishing two observer-permitting
     models requires two observer worlds disagreeing on a model-divergent feature.
   - `selection_twin_exists` vs. `selection_converse_recovery`: Zero-weight
     truncation creates identical selected laws, whereas strictly positive known
     selection weights allow exact recovery of the unselected prior `P`.
   - `measure_theoretic_observer_posterior_bridge`: Bridges to continuous measure
     theory via `MeasureTheoreticFineTuning.observerPosterior_event`.
5. **Layered Triadic Factorization (`U -> L -> Obs`) & The Three Mandatory Fixtures:**
   Models an origin `U` issuing a distribution over shaped orders `L`, followed
   by downstream dynamics/measurement `L -> Obs`:
   - **Fixture 1 (`erased_direction_fixture`):** Two distinct origins issue
     strictly DIFFERENT orders (`issue` is even injective!), yet a lossy
     downstream channel erases the difference completely (`observableLaw` identical).
   - **Fixture 2 (`visible_direction_hidden_fullness_fixture`):** Source splits
     as `(direction, fullness)`: observations cleanly detect `direction` (`3/4`
     vs. `1/4`) while intrinsic `fullness` stays completely hidden (`free`).
   - **Fixture 3 (`same_history_different_decompositions_fixture` &
     `same_history_nonisomorphic_decompositions_fixture`):** Two genuinely
     distinct *through* / *by* decompositions (even over non-isomorphic latent
     spaces `Bool` vs. `Fin 3`!) induce the EXACT SAME observable law for every
     origin `u`, showing evidence for a directional pattern can be strictly
     stronger than evidence for one unique internal split.
6. **Anti-Relabeling Gate, `no_free_gain`, Provenance Neutrality, & `PayingConstraint`:**
   - `no_free_gain`: Under any positive-support rival `Q`, the average likelihood
     ratio equals `1`, so ANY hypothesis that can gain (`> 1`) on some outcome
     MUST risk losing (`< 1`) on another.
   - `relabeling_bf_one` & `score_independent_of_provenance`: Mere relabeling or
     citing a hypothesis's historical origin (Scripture, Stoic, Dao, Kantian, or
     Naturalist) earns ZERO automatic evidential weight (`BF = 1`).
   - `PayingConstraint` (`paying_constraint_forbids_vacuous_absorption`): Any
     constraint invoked to absorb an adverse observation MUST pay its way in
     another testable channel by forbidding at least one concrete outcome.

## Scope

This module maps exact identifiability ceilings (which hidden coordinates are
uniquely reconstructed, which are narrowed, and which stay provably `free` under
given channels) and proves joint-nuisance intersection, non-filtering of adverse
records, `no_free_gain`, and provenance invariance for discovery queries.
-/

namespace DDF.Reality.SilhouetteIdentifiability

open DDF.Foundations.ModalAndOntology
open DDF.Interop.MeasureTheoreticFineTuning
open DDF.Reality.CanonicalPurposeTower
open DDF.Reality.TypedBridgeConstitution
open MeasureTheory
open scoped ENNReal NNReal BigOperators

/-! ## 1. Generic Multi-Domain `Room(S, D)` Tomography Engine -/

/-- A multi-domain observation room mapping latent states `S` to domain-specific
observations `Obs d` for each domain `d : D`. Think of `S` as the unknown hidden
configuration inside a room and each `d : D` as a distinct measurement angle. -/
structure Room (S D : Type) where
  /-- Outcome type produced by observation channel `d`. -/
  Obs : D → Type
  /-- Forward observation map reading channel `d` from hidden state `s`. -/
  read : (d : D) → S → Obs d

/-- Joint readout restricted to an active subset of observation channels `A ⊆ D`. -/
def Room.jointRead {S D : Type} (R : Room S D) (A : Set D) (s : S) :
    ∀ d : A, R.Obs d.1 :=
  fun d => R.read d.1 s

/-- Observational equivalence on active domains `A`: two latent states `s` and
`t` are indistinguishable (`R.equiv A s t`) iff EVERY channel in `A` gives them
the exact same reading. -/
def Room.equiv {S D : Type} (R : Room S D) (A : Set D) (s t : S) : Prop :=
  ∀ d ∈ A, R.read d s = R.read d t

/-- Feasible set ("visual hull" or silhouette): all hidden states `s` consistent
with observed data `o` across every active domain `d ∈ A`. -/
def Room.feasible {S D : Type} (R : Room S D) (A : Set D) (o : ∀ d, R.Obs d) : Set S :=
  {s | ∀ d ∈ A, R.read d s = o d}

/-- Three-way identifiability status of a hidden trait relative to the active
observation channels `A`. -/
inductive TraitIdentifiability where
  /-- Uniquely reconstructed from the observations (constant on every equivalence class). -/
  | identified
  /-- Narrowed to a proper subset of possible values, though not pinned to a single value. -/
  | bounded
  /-- Completely unconstrained by the active channels (any value fits the exact same data). -/
  | free
  deriving DecidableEq, Repr, Inhabited

/-- Human-readable label for each `TraitIdentifiability` status. -/
def TraitIdentifiability.label : TraitIdentifiability → String
  | .identified => "Identified (Constant on Equivalence Classes)"
  | .bounded => "Bounded (Proper Subset of Full Range)"
  | .free => "Free (Unconstrained by Active Channels)"

/-- Helper equivalence: two states produce the same dependent function
`jointRead A` iff they agree pointwise on every domain `d ∈ A`. -/
theorem Room.jointRead_eq_iff_equiv {S D : Type} (R : Room S D) (A : Set D) (s t : S) :
    R.jointRead A s = R.jointRead A t ↔ R.equiv A s t := by
  constructor
  · intro h d hd
    exact congrFun h ⟨d, hd⟩
  · intro h
    funext ⟨d, hd⟩
    exact h d hd

/-- **Fundamental Tomography Theorem (`identifiable_iff_const_on_classes`).**
Plain English: A hidden property `π : S → T` can be uniquely reconstructed by
SOME function `f` of the observed readings on `A` IF AND ONLY IF `π` never
changes inside an `A`-equivalence class (any two states that look identical on
`A` must share the exact same value of `π`).
Boundary: Guarantees existence of an abstract recovery function `f`; it does not
by itself guarantee computational simplicity or noise robustness of `f`. -/
theorem identifiable_iff_const_on_classes {S D T : Type} [Nonempty T]
    (R : Room S D) (A : Set D) (π : S → T) :
    (∃ f : (∀ d : A, R.Obs d.1) → T, ∀ s, f (R.jointRead A s) = π s) ↔
      ∀ s t, R.equiv A s t → π s = π t := by
  rw [factors_through_fun_iff (R.jointRead A) π]
  constructor
  · intro h s t hEq
    exact h s t ((R.jointRead_eq_iff_equiv A s t).mpr hEq)
  · intro h s t hEq
    exact h s t ((R.jointRead_eq_iff_equiv A s t).mp hEq)

/-- **Unidentifiability Witness Theorem (`not_identifiable_of_equiv_diff`).**
Plain English: Finding just ONE pair of states `s, t` that look identical on
all active channels `A` (`R.equiv A s t`) yet have different hidden trait values
(`π s ≠ π t`) mathematically kills EVERY possible downstream estimator of `π`. -/
theorem not_identifiable_of_equiv_diff {S D T : Type}
    (R : Room S D) (A : Set D) (π : S → T) {s t : S}
    (hEq : R.equiv A s t) (hDiff : π s ≠ π t) :
    ¬ ∃ f : (∀ d : A, R.Obs d.1) → T, ∀ x, f (R.jointRead A x) = π x :=
  no_functional_of_fiber_separation ((R.jointRead_eq_iff_equiv A s t).mpr hEq) hDiff

/-- **Monotonicity of Adding Domains (`feasible_antitone_insert`).**
Plain English: Adding a new observation channel `d` can only shrink (or leave
equal) the feasible set; new true observations never expand what is compatible. -/
theorem feasible_antitone_insert {S D : Type} (R : Room S D) (A : Set D)
    (d : D) (o : ∀ x, R.Obs x) :
    R.feasible (insert d A) o ⊆ R.feasible A o := by
  intro s hs x hx
  exact hs x (Set.mem_insert_of_mem d hx)

/-- **Zero-Shrinkage Criterion (`zero_shrinkage_iff_subset`).**
Plain English: Adding channel `d` fails to shrink the feasible set for data `o`
IF AND ONLY IF every previously feasible state already predicted `o d` anyway. -/
theorem zero_shrinkage_iff_subset {S D : Type} (R : Room S D) (A : Set D)
    (d : D) (o : ∀ x, R.Obs x) :
    R.feasible (insert d A) o = R.feasible A o ↔
      ∀ s ∈ R.feasible A o, R.read d s = o d := by
  constructor
  · intro h s hs
    have hs' : s ∈ R.feasible (insert d A) o := h.symm ▸ hs
    exact hs' d (Set.mem_insert d A)
  · intro h
    apply Set.Subset.antisymm (feasible_antitone_insert R A d o)
    intro s hs x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hxA
    · exact h s hs
    · exact hs x hxA

/-- **Strict-Shrinkage Criterion (`strict_shrinkage_iff_witness`).**
Plain English: Adding channel `d` genuinely narrows the silhouette IF AND ONLY
IF at least one previously feasible candidate state `s` is actually ruled out
(`R.read d s ≠ o d`). -/
theorem strict_shrinkage_iff_witness {S D : Type} (R : Room S D) (A : Set D)
    (d : D) (o : ∀ x, R.Obs x) :
    R.feasible (insert d A) o ⊂ R.feasible A o ↔
      ∃ s ∈ R.feasible A o, R.read d s ≠ o d := by
  rw [Set.ssubset_iff_subset_ne]
  constructor
  · rintro ⟨_, hNe⟩
    by_contra hAll
    push Not at hAll
    exact hNe ((zero_shrinkage_iff_subset R A d o).mpr hAll)
  · rintro ⟨s, hs, hBad⟩
    refine ⟨feasible_antitone_insert R A d o, ?_⟩
    intro hEq
    exact hBad ((zero_shrinkage_iff_subset R A d o).mp hEq s hs)

/-- **Global Redundancy Criterion (`zero_global_refinement_iff_redundant`).**
Plain English: Globally across all states, adding channel `d` yields zero new
distinguishing power IF AND ONLY IF `R.read d` is already determined by the
existing channels `A` (constant on every `A`-equivalence class). -/
theorem zero_global_refinement_iff_redundant {S D : Type} (R : Room S D)
    (A : Set D) (d : D) :
    (∀ s t, R.equiv (insert d A) s t ↔ R.equiv A s t) ↔
      (∀ s t, R.equiv A s t → R.read d s = R.read d t) := by
  constructor
  · intro h s t hEq
    exact ((h s t).mpr hEq) d (Set.mem_insert d A)
  · intro h s t
    constructor
    · intro hIns x hx
      exact hIns x (Set.mem_insert_of_mem d hx)
    · intro hEq x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hxA
      · exact h s t hEq
      · exact hEq x hxA

/-- **Pigeonhole Capacity Bound (`card_le_of_identifies`).**
Plain English: You cannot uniquely distinguish more finite hidden states `S`
than the total number of distinct joint observation tuples available across all
channels `D`. -/
theorem card_le_of_identifies {S D : Type} [Fintype S] [Fintype D] [DecidableEq D]
    (R : Room S D) [∀ d, Fintype (R.Obs d)]
    (hSep : ∀ s t, R.equiv Set.univ s t → s = t) :
    Fintype.card S ≤ Fintype.card (∀ d : D, R.Obs d) := by
  refine Fintype.card_le_of_injective (fun s d => R.read d s) ?_
  intro s t h
  exact hSep s t (fun d _ => congrFun h d)

/-- **Hidden-Factor Unidentifiability (`hidden_factor_never_identified`).**
Plain English: If hidden states split into `(Shape, Hidden)` and every channel
reads only `Shape`, then (1) swapping `Hidden` freely never moves a state in or
out of any feasible set, and (2) NO non-constant trait of `Hidden` can EVER be
reconstructed from any subset of channels `A`! Every `Hidden` trait stays `free`. -/
theorem hidden_factor_never_identified {Shape Hidden D T : Type}
    (R : Room (Shape × Hidden) D)
    (hFact : ∀ d sh h₁ h₂, R.read d (sh, h₁) = R.read d (sh, h₂))
    (A : Set D) (o : ∀ d, R.Obs d) :
    (∀ sh h₁ h₂, (sh, h₁) ∈ R.feasible A o → (sh, h₂) ∈ R.feasible A o) ∧
    (∀ (_sh : Shape) (h₁ h₂ : Hidden) (π : Hidden → T), π h₁ ≠ π h₂ →
      ¬ ∃ f : (∀ d : A, R.Obs d.1) → T, ∀ x, f (R.jointRead A x) = π x.2) := by
  refine ⟨?_, ?_⟩
  · intro sh h₁ h₂ hMem d hd
    rw [← hFact d sh h₁ h₂]
    exact hMem d hd
  · intro sh h₁ h₂ π hDiff
    exact not_identifiable_of_equiv_diff R A (fun x => π x.2)
      (fun d _ => hFact d sh h₁ h₂) hDiff

/-- **Exact Silhouette of Noiseless Truth (`feasible_of_truth_eq_class`).**
Plain English: On noiseless data produced by true state `s₀`, the feasible set
is literally the observational equivalence class of `s₀` (nothing more, nothing less). -/
theorem feasible_of_truth_eq_class {S D : Type} (R : Room S D) (A : Set D) (s₀ : S) :
    R.feasible A (fun d => R.read d s₀) = {s | R.equiv A s s₀} := by
  ext s
  rfl

/-- **Independent Overlap Agreement Bound (`overlap_agreement_bound`).**
Plain English: If two independent domains draw values from `p₁` and `p₂` and
no single outcome has `p₂`-probability above `M`, then the probability that the
two independent draws accidentally coincide (`∑_v p₁(v) * p₂(v)`) is at most `M`. -/
theorem overlap_agreement_bound {α : Type} [Fintype α] [DecidableEq α]
    (p₁ p₂ : FinDist α) (M : Rat) (hMax : ∀ v, p₂.prob v ≤ M) :
    (∑ v : α, p₁.prob v * p₂.prob v) ≤ M := by
  calc (∑ v : α, p₁.prob v * p₂.prob v)
      ≤ ∑ v : α, p₁.prob v * M := by
          apply Finset.sum_le_sum
          intro v _
          exact mul_le_mul_of_nonneg_left (hMax v) (p₁.nonneg v)
    _ = (∑ v : α, p₁.prob v) * M := by rw [Finset.sum_mul]
    _ = 1 * M := by rw [p₁.sum_one]
    _ = M := one_mul M

/-! ## 2. Shared-Nuisance Intersection & Functional Use Attribution -/

/-- Joint feasibility with shared nuisance `z`: a hypothesis `m` survives ONLY
if there exists ONE single admissible nuisance parameter `z` explaining EVERY
active domain `d ∈ Dset` simultaneously. -/
def JointFeasibleWithNuisance {M Z D Obs : Type}
    (Adm : M → Z → Prop) (Compat : M → Z → D → Obs → Prop)
    (Dset : Set D) (y : D → Obs) : Set M :=
  {m | ∃ z, Adm m z ∧ ∀ d ∈ Dset, Compat m z d (y d)}

/-- Marginal domain-by-domain feasibility: allows each domain `d` to pick its
own separate ad-hoc nuisance `z` (strictly weaker than joint feasibility). -/
def MarginalFeasibleWithNuisance {M Z D Obs : Type}
    (Adm : M → Z → Prop) (Compat : M → Z → D → Obs → Prop)
    (Dset : Set D) (y : D → Obs) : Set M :=
  {m | ∀ d ∈ Dset, ∃ z, Adm m z ∧ Compat m z d (y d)}

/-- **Shared-Nuisance Tightening Theorem (`joint_nuisance_subset_marginal`).**
Plain English: Requiring ONE shared nuisance `z` across all domains is always
at least as strict as checking each domain marginally with separate excuses. -/
theorem joint_nuisance_subset_marginal {M Z D Obs : Type}
    (Adm : M → Z → Prop) (Compat : M → Z → D → Obs → Prop)
    (Dset : Set D) (y : D → Obs) :
    JointFeasibleWithNuisance Adm Compat Dset y ⊆
      MarginalFeasibleWithNuisance Adm Compat Dset y := by
  rintro m ⟨z, hAdm, hAll⟩ d hd
  exact ⟨z, hAdm, hAll d hd⟩

/-- **Short-Chair / Tall-Doorknob Conflict Fixture.**
Plain English: A concrete proof that joint feasibility is STRICTLY tighter than
marginal feasibility! A room has a short chair (`false`) and a tall doorknob
(`true`). Looking at one item at a time, you can excuse the chair by imagining
a short occupant (`z = false`) and excuse the doorknob by imagining a tall
occupant (`z = true`), passing marginally, yet NO single occupant `z` satisfies
both simultaneously! -/
theorem short_chair_tall_doorknob_conflict :
    let Adm : Unit → Bool → Prop := fun _ _ => True
    let Compat : Unit → Bool → Bool → Bool → Prop := fun _ z _ obs => z = obs
    let y : Bool → Bool := id
    () ∈ MarginalFeasibleWithNuisance Adm Compat Set.univ y ∧
    () ∉ JointFeasibleWithNuisance Adm Compat Set.univ y := by
  refine ⟨?_, ?_⟩
  · intro d _
    exact ⟨d, trivial, rfl⟩
  · rintro ⟨z, _, hAll⟩
    have h0 : z = false := hAll false trivial
    have h1 : z = true := hAll true trivial
    exact Bool.noConfusion (h0.symm.trans h1)

/-- Independently recorded functional use of an artifact or empirical datum
(classified prior to inferring the target user, preventing cherry-picking). -/
inductive ObservedUse where
  /-- Regular daily functional use by a resident (e.g., an occupied chair or powered wheelchair). -/
  | residentDaily
  /-- Functional item stored for occasional visitor use. -/
  | visitorStored
  /-- Non-functional monument (e.g., a 98-foot sculpture of a chair; zero actual sitting use). -/
  | commemorativeMonument
  /-- Observed adverse empirical reality (e.g., disease, predation, suffering; NEVER filterable!). -/
  | adverseReality
  deriving DecidableEq, Repr, Inhabited

/-- Empirical artifact record separating its nominal name from its independently
recorded functional use and measured population frequency. -/
structure ArtifactRecord where
  /-- Unique record identifier. -/
  artifactId : String
  /-- Nominal human label (e.g., `"98-foot commemorative chair sculpture"`). -/
  nominalLabel : String
  /-- Independently observed functional category (`ObservedUse`). -/
  observedUse : ObservedUse
  /-- Observed empirical frequency in the population or sample. -/
  frequency : Rat
  /-- Non-negativity witness for `frequency`. -/
  freqNonneg : 0 ≤ frequency

/-- Inclusion gate deciding whether an artifact enters population-level
inference: ONLY `.commemorativeMonument` (independently verified non-use) is
excluded; daily use, stored use, and `.adverseReality` ALWAYS stay included. -/
def contributesToPopulationTarget (r : ArtifactRecord) : Bool :=
  match r.observedUse with
  | .residentDaily => true
  | .visitorStored => true
  | .commemorativeMonument => false
  | .adverseReality => true

/-- Population weight retained by `r`: equals `r.frequency` if included, `0` otherwise. -/
def retainedPopulationWeight (r : ArtifactRecord) : Rat :=
  if contributesToPopulationTarget r then r.frequency else 0

/-- **Anti-Cherry-Picking Guardrail (`adverse_not_filterable`).**
Plain English: Any empirical record tagged `.adverseReality` (such as historical
child mortality, neurological tragedy, or deep-time predation) ALWAYS enters the
population target (`true`) and retains 100% of its actual observed frequency
(`retainedPopulationWeight r = r.frequency`). Adverse realities can NEVER be
dismissed as "non-functional monuments" or filtered out! -/
theorem adverse_not_filterable (r : ArtifactRecord)
    (hAdv : r.observedUse = .adverseReality) :
    contributesToPopulationTarget r = true ∧
    retainedPopulationWeight r = r.frequency := by
  simp [contributesToPopulationTarget, retainedPopulationWeight, hAdv]

/-- Explicit sampling-protocol record tying an adverse count (`0 < adverseCount`)
to a real non-empty sample size (`0 < sampleSize`), preventing vacuous
`frequency = 0` loopholes. -/
structure SamplingProtocolRecord where
  /-- Identifier of the empirical sampling protocol. -/
  protocolId : String
  /-- Total number of observed cases in the sample. -/
  sampleSize : Nat
  /-- Proof that the sample is non-empty (`0 < sampleSize`). -/
  samplePos : 0 < sampleSize
  /-- Number of adverse cases observed in the sample. -/
  adverseCount : Nat
  /-- Count cannot exceed sample size (`adverseCount ≤ sampleSize`). -/
  adverseLeSample : adverseCount ≤ sampleSize
  /-- At least one adverse case was actually observed (`0 < adverseCount`). -/
  adversePresent : 0 < adverseCount

/-- Converts a real `SamplingProtocolRecord` directly into an `.adverseReality`
`ArtifactRecord` with exact observed sampling frequency `adverseCount / sampleSize`. -/
def SamplingProtocolRecord.toAdverseArtifact (s : SamplingProtocolRecord) : ArtifactRecord where
  artifactId := s.protocolId
  nominalLabel := "Sampled adverse empirical record"
  observedUse := .adverseReality
  frequency := (s.adverseCount : Rat) / (s.sampleSize : Rat)
  freqNonneg := by positivity

/-- **Positive Weight Guarantee for Sampled Adverse Realities.**
Plain English: Whenever at least one adverse case occurs in a real sample, the
converted record enters population inference with STRICTLY POSITIVE weight equal
to `adverseCount / sampleSize`. -/
theorem sampled_adverse_retains_positive_weight (s : SamplingProtocolRecord) :
    contributesToPopulationTarget s.toAdverseArtifact = true ∧
    0 < retainedPopulationWeight s.toAdverseArtifact ∧
    retainedPopulationWeight s.toAdverseArtifact = (s.adverseCount : Rat) / (s.sampleSize : Rat) := by
  have hRet := adverse_not_filterable s.toAdverseArtifact rfl
  refine ⟨hRet.1, ?_, hRet.2⟩
  rw [hRet.2]
  unfold SamplingProtocolRecord.toAdverseArtifact
  have hNum : (0 : Rat) < (s.adverseCount : Rat) := Nat.cast_pos.mpr s.adversePresent
  have hDen : (0 : Rat) < (s.sampleSize : Rat) := Nat.cast_pos.mpr s.samplePos
  exact div_pos hNum hDen

/-- Concrete fixture 1: a daily-used powered wheelchair (strong individual-room
mobility signal, retained at its true `1/100` population share). -/
def dailyWheelchairRecord : ArtifactRecord where
  artifactId := "ART.WHEELCHAIR.01"
  nominalLabel := "Powered wheelchair"
  observedUse := .residentDaily
  frequency := 1 / 100
  freqNonneg := by norm_num

/-- Concrete fixture 2: a 98-foot commemorative chair sculpture (excluded from
human-sitting averages solely because its observed use is `.commemorativeMonument`). -/
def giantMonumentChairRecord : ArtifactRecord where
  artifactId := "ART.MONUMENT.01"
  nominalLabel := "98-foot commemorative chair sculpture"
  observedUse := .commemorativeMonument
  frequency := 1 / 1000000
  freqNonneg := by norm_num

/-- Verifies clean separation between a daily-used minority mobility aid
(retained at `1/100`) and a non-functional giant monument (weight `0`). -/
theorem wheelchair_vs_monument_functional_separation :
    contributesToPopulationTarget dailyWheelchairRecord = true ∧
    retainedPopulationWeight dailyWheelchairRecord = 1 / 100 ∧
    contributesToPopulationTarget giantMonumentChairRecord = false ∧
    retainedPopulationWeight giantMonumentChairRecord = 0 := by
  simp [dailyWheelchairRecord, giantMonumentChairRecord,
        contributesToPopulationTarget, retainedPopulationWeight]

/-! ## 3. Exact Worked Linear Reconstruction Over `Rat` -/

/-- Three observation channels on a worked linear room with hidden occupant
coordinates `(h, r, t)` where `h` = seated leg height, `r` = arm reach, and
`t` = blood type (completely invisible to furniture measurements). -/
inductive LinearDomain where
  /-- Channel 1: observes the sum `h + r` (chair-to-desk clearance). -/
  | chairDeskSum     -- reads `h + r`
  /-- Channel 2: observes the difference `h - r` (bed-to-handle offset). -/
  | bedHandleDiff    -- reads `h - r`
  /-- Channel 3: observes `2 * (h + r)` (a redundant rescaling of Channel 1). -/
  | redundantDouble  -- reads `2 * (h + r)` (adds zero new information)
  deriving DecidableEq, Repr, Inhabited

/-- Worked rational `Room` implementing the three channels above. -/
def linearRoom : Room (Rat × Rat × Rat) LinearDomain where
  Obs _ := Rat
  read
    | .chairDeskSum, (h, r, _) => h + r
    | .bedHandleDiff, (h, r, _) => h - r
    | .redundantDouble, (h, r, _) => 2 * (h + r)

/-- The two complementary non-redundant channels `{chairDeskSum, bedHandleDiff}`. -/
def baseLinearDomains : Set LinearDomain :=
  {.chairDeskSum, .bedHandleDiff}

/-- **Worked Recovery Theorem (`linear_room_recovers_h_and_r`).**
Plain English: Measuring `h + r` and `h - r` together uniquely reconstructs
BOTH seated height `h` and arm reach `r` (`h = ((h+r)+(h-r))/2`, `r = ((h+r)-(h-r))/2`). -/
theorem linear_room_recovers_h_and_r :
    (∃ f : (∀ d : baseLinearDomains, linearRoom.Obs d.1) → Rat × Rat,
      ∀ s, f (linearRoom.jointRead baseLinearDomains s) = (s.1, s.2.1)) := by
  refine (identifiable_iff_const_on_classes linearRoom baseLinearDomains
    (fun s => (s.1, s.2.1))).mpr ?_
  rintro ⟨h₁, r₁, t₁⟩ ⟨h₂, r₂, t₂⟩ hEq
  have hSum : h₁ + r₁ = h₂ + r₂ := hEq .chairDeskSum (by simp [baseLinearDomains])
  have hDiff : h₁ - r₁ = h₂ - r₂ := hEq .bedHandleDiff (by simp [baseLinearDomains])
  ext <;> linarith

/-- **Worked Redundancy Theorem (`linear_room_d3_zero_refinement`).**
Plain English: Adding `redundantDouble` (`2 * (h + r)`) creates ZERO new
distinguishing power beyond `{chairDeskSum, bedHandleDiff}`, illustrating why
sheer channel count does not guarantee finer identifiability. -/
theorem linear_room_d3_zero_refinement :
    ∀ s t, linearRoom.equiv (insert .redundantDouble baseLinearDomains) s t ↔
      linearRoom.equiv baseLinearDomains s t := by
  refine (zero_global_refinement_iff_redundant linearRoom baseLinearDomains .redundantDouble).mpr ?_
  rintro ⟨h₁, r₁, t₁⟩ ⟨h₂, r₂, t₂⟩ hEq
  have hSum : h₁ + r₁ = h₂ + r₂ := hEq .chairDeskSum (by simp [baseLinearDomains])
  simp [linearRoom, hSum]

/-- **Worked Hidden-Coordinate Theorem (`linear_room_blood_type_free`).**
Plain English: Two occupants with identical `(h, r)` and ANY distinct blood
types `t₁ ≠ t₂` produce identical readings on all three channels, so NO function
of the room's readings can ever recover blood type `t` (`t` stays provably `free`). -/
theorem linear_room_blood_type_free (h r t₁ t₂ : Rat) (hNe : t₁ ≠ t₂) :
    linearRoom.equiv Set.univ (h, r, t₁) (h, r, t₂) ∧
    ¬ ∃ f : (∀ d : (Set.univ : Set LinearDomain), linearRoom.Obs d.1) → Rat,
      ∀ s, f (linearRoom.jointRead Set.univ s) = s.2.2 := by
  have hEq : linearRoom.equiv Set.univ (h, r, t₁) (h, r, t₂) := by
    intro d _
    cases d <;> rfl
  exact ⟨hEq, not_identifiable_of_equiv_diff linearRoom Set.univ (fun s => s.2.2) hEq hNe⟩

/-! ## 4. Observer-Selection Screening, Selection Twins, & Measure Bridge -/

/-- Exact probability `P(E)` of a Boolean event `E : W → Bool` under finite
distribution `P`. -/
def eventProb {W : Type} [Fintype W] [DecidableEq W]
    (P : FinDist W) (E : W → Bool) : Rat :=
  ∑ w : W, if E w then P.prob w else 0

/-- Non-negativity of `eventProb`. -/
theorem eventProb_nonneg {W : Type} [Fintype W] [DecidableEq W]
    (P : FinDist W) (E : W → Bool) :
    0 ≤ eventProb P E := by
  unfold eventProb
  apply Finset.sum_nonneg
  intro w _
  split_ifs
  · exact P.nonneg w
  · exact le_rfl

/-- Conditional probability `P(C | O) = P(C ∧ O) / P(O)` for finite
distributions (well-defined whenever `eventProb P O > 0`). -/
def condProb {W : Type} [Fintype W] [DecidableEq W]
    (P : FinDist W) (C O : W → Bool) : Rat :=
  eventProb P (fun w => C w && O w) / eventProb P O

/-- **Observer-Selection Screening Theorem (`selection_screens_off_finite`).**
Plain English: If observer existence `O` strictly requires condition `B`
(`O w = true → B w = true`), then EVERY observer-permitting model `P₁, P₂`
assigns conditional probability `1` to `B` given `O`, so the conditional
likelihood ratio `P₁(B | O) / P₂(B | O)` is strictly `1`.
Boundary (One-Reality Anti-Dualism): A `1:1` ratio means ONLY that both models
overlap statistically on observer-necessary traits; it NEVER implies that
embodied biology or life-permitting laws lie "outside purpose." -/
theorem selection_screens_off_finite {W : Type} [Fintype W] [DecidableEq W]
    (P₁ P₂ : FinDist W) (O B : W → Bool)
    (hEnt : ∀ w, O w = true → B w = true)
    (hPos₁ : 0 < eventProb P₁ O) (hPos₂ : 0 < eventProb P₂ O) :
    condProb P₁ B O = 1 ∧ condProb P₂ B O = 1 ∧
    condProb P₁ B O / condProb P₂ B O = 1 := by
  have hEq : ∀ P : FinDist W, eventProb P (fun w => B w && O w) = eventProb P O := by
    intro P
    unfold eventProb
    apply Finset.sum_congr rfl
    intro w _
    cases hO : O w with
    | false => simp [hO]
    | true => simp [hO, hEnt w hO]
  have h1 : condProb P₁ B O = 1 := by
    unfold condProb
    rw [hEq P₁, div_self hPos₁.ne']
  have h2 : condProb P₂ B O = 1 := by
    unfold condProb
    rw [hEq P₂, div_self hPos₂.ne']
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- **Discrimination Surplus Requirement (`surplus_needed_for_discrimination`).**
Plain English: If two observer-permitting models actually assign DIFFERENT
conditional probabilities to feature `C` given observer existence `O`, then
there MUST exist two observer-permitting worlds `w₁, w₂` where `C w₁ ≠ C w₂`
(meaning `C` is genuinely contingent among observer worlds, neither forced nor
forbidden by observer selection).
Boundary: Records a mathematical necessity for statistical discrimination; never
treats observer-necessary traits as purposeless. -/
theorem surplus_needed_for_discrimination {W : Type} [Fintype W] [DecidableEq W]
    (P₁ P₂ : FinDist W) (O C : W → Bool)
    (hPos₁ : 0 < eventProb P₁ O) (hPos₂ : 0 < eventProb P₂ O)
    (hDiff : condProb P₁ C O ≠ condProb P₂ C O) :
    ∃ w₁ w₂ : W, O w₁ = true ∧ O w₂ = true ∧ C w₁ ≠ C w₂ := by
  by_contra hNo
  push Not at hNo
  -- Either no `w` with `O w = true` satisfies `C w = true`, or all of them do.
  by_cases hEx : ∃ w, O w = true ∧ C w = true
  · rcases hEx with ⟨w₀, hOw₀, hCw₀⟩
    have hAll : ∀ w, O w = true → C w = true := by
      intro w hOw
      have hEqC := hNo w w₀ hOw hOw₀
      rw [hEqC, hCw₀]
    have hScr := selection_screens_off_finite P₁ P₂ O C hAll hPos₁ hPos₂
    exact hDiff (hScr.1.trans hScr.2.1.symm)
  · push Not at hEx
    have hZero : ∀ P : FinDist W, eventProb P (fun w => C w && O w) = 0 := by
      intro P
      unfold eventProb
      apply Finset.sum_eq_zero
      intro w _
      cases hO : O w with
      | false => simp [hO]
      | true =>
        have hC : C w = false := Bool.eq_false_iff.mpr (hEx w hO)
        simp [hO, hC]
    have h1 : condProb P₁ C O = 0 := by unfold condProb; rw [hZero P₁, zero_div]
    have h2 : condProb P₂ C O = 0 := by unfold condProb; rw [hZero P₂, zero_div]
    exact hDiff (h1.trans h2.symm)

/-- Normalized observer-selected distribution `Q(w) = s(w) * P(w) / Z` obtained
by weighting prior world distribution `P` by observer production rate `s(w) ≥ 0`. -/
def selectedLaw {W : Type} [Fintype W] [DecidableEq W]
    (P : FinDist W) (s : W → Rat)
    (hsNonneg : ∀ w, 0 ≤ s w)
    (hZPos : 0 < ∑ w : W, s w * P.prob w) : FinDist W where
  prob w := (s w * P.prob w) / (∑ u : W, s u * P.prob u)
  nonneg w := div_nonneg (mul_nonneg (hsNonneg w) (P.nonneg w)) hZPos.le
  sum_one := by
    rw [← Finset.sum_div, div_self hZPos.ne']

/-- **Selection-Twin Obstruction (`selection_twin_exists`).**
Plain English: World A produces only short habitats (`false`) with uniform
selection (`sAll = 1`); World B produces short and tall habitats equally (`1/2, 1/2`),
but observers only arise in short habitats (`sShort false = 1, sShort true = 0`).
Both yield the EXACT SAME observed selected law! Zero selection weight erases
information about the unseen tall habitats. -/
theorem selection_twin_exists :
    let worldA : FinDist Bool := diracBool false
    let worldB : FinDist Bool := {
      prob := fun _ => 1 / 2
      nonneg := fun _ => by norm_num
      sum_one := by simp }
    let sShort : Bool → Rat := fun b => if b then 0 else 1
    let sAll : Bool → Rat := fun _ => 1
    ∀ (hA : 0 < ∑ w : Bool, sAll w * worldA.prob w)
      (hB : 0 < ∑ w : Bool, sShort w * worldB.prob w),
      (selectedLaw worldA sAll (fun _ => by norm_num) hA).prob =
      (selectedLaw worldB sShort (fun b => by cases b <;> simp [sShort]) hB).prob := by
  intro worldA worldB sShort sAll hA hB
  funext b
  cases b <;> simp [selectedLaw, worldA, worldB, sShort, sAll, diracBool]

/-- **Converse Prior Recovery Under Positive Selection (`selection_converse_recovery`).**
Plain English: Whenever selection weights `s(w)` are known AND strictly positive
everywhere (`0 < s w`, no blind spots), renormalizing `Q(w) / s(w)` recovers the
EXACT original unselected prior `P(w)`. Selection bias only hides regions where
`s(w) = 0` or `s` is unknown. -/
theorem selection_converse_recovery {W : Type} [Fintype W] [DecidableEq W]
    (P : FinDist W) (s : W → Rat)
    (hsPos : ∀ w, 0 < s w)
    (hZPos : 0 < ∑ w : W, s w * P.prob w) :
    let Q := selectedLaw P s (fun w => (hsPos w).le) hZPos
    ∀ w : W, (Q.prob w / s w) / (∑ u : W, Q.prob u / s u) = P.prob w := by
  intro Q w
  have hEach : ∀ u : W, Q.prob u / s u = P.prob u / (∑ x : W, s x * P.prob x) := by
    intro u
    change ((s u * P.prob u) / (∑ x : W, s x * P.prob x)) / s u = _
    have hsu : s u ≠ 0 := (hsPos u).ne'
    have hZ : (∑ x : W, s x * P.prob x) ≠ 0 := hZPos.ne'
    field_simp [hsu, hZ]
  have hSum : ∑ u : W, Q.prob u / s u = 1 / (∑ x : W, s x * P.prob x) := by
    calc (∑ u : W, Q.prob u / s u)
        = ∑ u : W, P.prob u / (∑ x : W, s x * P.prob x) :=
            Finset.sum_congr rfl (fun u _ => hEach u)
      _ = (∑ u : W, P.prob u) / (∑ x : W, s x * P.prob x) := by rw [← Finset.sum_div]
      _ = 1 / (∑ x : W, s x * P.prob x) := by rw [P.sum_one]
  rw [hEach w, hSum]
  have hZ : (∑ x : W, s x * P.prob x) ≠ 0 := hZPos.ne'
  field_simp [hZ]

/-- **Continuous Measure-Theoretic Observer Posterior Bridge.**
Plain English: Extends finite observer screening directly to arbitrary
continuous probability spaces via `MeasureTheoreticFineTuning.observerPosterior_event`:
if observers arise strictly inside measurable region `s` (rate `u > 0` inside,
`0` outside) and `μ.real s > 0`, the observer posterior concentrates probability
`1` inside `s`. -/
theorem measure_theoretic_observer_posterior_bridge {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s)
    (u : ℝ≥0) (hu : (0 : ℝ) < u) (hμ : 0 < μ.real s) :
    IsProbabilityMeasure (observerPosterior μ (productionRate s u 0)) ∧
    (observerPosterior μ (productionRate s u 0)).real s = 1 := by
  have hZ : 0 < (u : ℝ) * μ.real s + ((0 : ℝ≥0) : ℝ) * (1 - μ.real s) := by
    simp only [NNReal.coe_zero, zero_mul, add_zero]
    exact mul_pos hu hμ
  have hPost := observerPosterior_event μ hs u 0 hZ
  refine ⟨hPost.1, ?_⟩
  rw [hPost.2]
  simp only [NNReal.coe_zero, zero_mul, add_zero]
  exact div_self (mul_pos hu hμ).ne'

/-! ## 5. Layered Triadic Factorization, Downstream Erasure & 3 Fixtures -/

/-- Two-stage layered generative channel `U -> L -> Obs` modeling triadic
mediation: an ultimate source/origin `U` issues a distribution over shaped
intermediate orders `L` (`issue`), and downstream dynamics, measurement, and
selection (`downstream`) map each order `l : L` to observable outcomes `Obs`. -/
structure LayeredChannel (U L Obs : Type) [Fintype L] [DecidableEq L]
    [Fintype Obs] [DecidableEq Obs] where
  /-- Stage 1 (*from*): probability distribution over intermediate orders `L` issued by origin `u`. -/
  issue : U → FinDist L
  /-- Stage 2 (*through* / *by*): observable distribution over `Obs` generated by intermediate order `l`. -/
  downstream : L → FinDist Obs

/-- Exact marginalized observable law induced by origin `u`:
`Q_D(u)(y) = ∑_l issue(u)(l) * downstream(l)(y)`. -/
def LayeredChannel.observableLaw {U L Obs : Type} [Fintype L] [DecidableEq L]
    [Fintype Obs] [DecidableEq Obs] (C : LayeredChannel U L Obs) (u : U) : FinDist Obs where
  prob y := ∑ l : L, (C.issue u).prob l * (C.downstream l).prob y
  nonneg y := Finset.sum_nonneg fun l _ =>
    mul_nonneg ((C.issue u).nonneg l) ((C.downstream l).nonneg y)
  sum_one := by
    calc (∑ y : Obs, ∑ l : L, (C.issue u).prob l * (C.downstream l).prob y)
        = ∑ l : L, ∑ y : Obs, (C.issue u).prob l * (C.downstream l).prob y := Finset.sum_comm
      _ = ∑ l : L, (C.issue u).prob l * (∑ y : Obs, (C.downstream l).prob y) := by
            apply Finset.sum_congr rfl; intro l _; rw [← Finset.mul_sum]
      _ = ∑ l : L, (C.issue u).prob l * 1 := by
            apply Finset.sum_congr rfl; intro l _; rw [(C.downstream l).sum_one]
      _ = ∑ l : L, (C.issue u).prob l := by simp
      _ = 1 := (C.issue u).sum_one

/-- Extensionality helper: two `FinDist`s with identical pointwise probabilities are equal. -/
theorem finDist_eq_of_prob {α : Type} [Fintype α] [DecidableEq α]
    {P Q : FinDist α} (h : ∀ a, P.prob a = Q.prob a) : P = Q := by
  cases P
  cases Q
  congr
  exact funext h

/-- **Issue-Fiber Equivalence Theorem (`source_identified_up_to_issue_fiber`).**
Plain English: If two origins `u` and `v` issue the exact same distribution over
intermediate orders (`C.issue u = C.issue v`), they produce the EXACT SAME
observable law `C.observableLaw u = C.observableLaw v`, so observations can at
best identify `u` up to its `issue`-fiber. -/
theorem source_identified_up_to_issue_fiber {U L Obs : Type} [Fintype L] [DecidableEq L]
    [Fintype Obs] [DecidableEq Obs] (C : LayeredChannel U L Obs) {u v : U}
    (hFiber : C.issue u = C.issue v) :
    C.observableLaw u = C.observableLaw v := by
  apply finDist_eq_of_prob
  intro y
  change (∑ l : L, (C.issue u).prob l * (C.downstream l).prob y) =
         (∑ l : L, (C.issue v).prob l * (C.downstream l).prob y)
  rw [hFiber]

/-- **Mediated Source Freedom & Zero Evidence Corollary.**
Plain English: When `issue` is constant across origins `U` (every origin issues
the same intermediate order distribution), then (1) NO non-constant property of
`U` can be inferred from observations, and (2) comparing any two origins `u, v`
gives exact likelihood ratio `1` on every positive-mass outcome! -/
theorem mediated_source_is_free_and_earns_no_evidence {U L Obs T : Type}
    [Fintype L] [DecidableEq L] [Fintype Obs] [DecidableEq Obs]
    (C : LayeredChannel U L Obs)
    (hConst : ∀ u v : U, C.issue u = C.issue v) :
    (∀ (u v : U) (π : U → T), π u ≠ π v →
      ¬ ∃ f : FinDist Obs → T, ∀ x, f (C.observableLaw x) = π x) ∧
    (∀ (u v : U) (y : Obs), 0 < (C.observableLaw v).prob y →
      (C.observableLaw u).prob y / (C.observableLaw v).prob y = 1) := by
  refine ⟨?_, ?_⟩
  · intro u v π hDiff
    exact no_functional_of_fiber_separation
      (source_identified_up_to_issue_fiber C (hConst u v)) hDiff
  · intro u v y hPos
    have hLaw := source_identified_up_to_issue_fiber C (hConst u v)
    rw [hLaw, div_self hPos.ne']

/-- **Necessity of the Replacement-Admissibility Premise.**
Plain English: Why do unidentifiability theorems require that swapping `u` stays
admissible? Even if an observation function `obs (u, l) = l` ignores `u`
completely, an external admissibility constraint tying `u = l` still lets you
uniquely recover `u` from `l`! Thus hiddenness always requires checking that
alternative `u` values remain admissible. -/
theorem replacement_premise_necessary_counterexample :
    let Admissible : Bool × Bool → Prop := fun p => p.1 = p.2
    let obs : Bool × Bool → Bool := fun p => p.2
    ∀ p : Bool × Bool, Admissible p → obs p = p.1 := by
  intro Admissible obs
  rintro ⟨u, l⟩ hAdm
  exact hAdm.symm

/-- **Single-Draw Hyperparameter Idleness (`single_draw_hyperparameter_idle`).**
Plain English: On a SINGLE realized draw of an order `L`, putting a two-level
prior `π` over origins `U` issuing `issue(u)` generates the EXACT SAME marginal
observable probability as a flat one-level prior `l ↦ ∑_u π(u) * issue(u)(l)`
directly on `L`. Extra hierarchical levels earn no separate single-draw evidence
unless they constrain multiple draws or distinct domains! -/
theorem single_draw_hyperparameter_idle {U L Obs : Type}
    [Fintype U] [DecidableEq U] [Fintype L] [DecidableEq L]
    [Fintype Obs] [DecidableEq Obs]
    (π : FinDist U) (C : LayeredChannel U L Obs) (y : Obs) :
    (∑ u : U, π.prob u * (C.observableLaw u).prob y) =
      ∑ l : L, (∑ u : U, π.prob u * (C.issue u).prob l) * (C.downstream l).prob y := by
  calc (∑ u : U, π.prob u * (∑ l : L, (C.issue u).prob l * (C.downstream l).prob y))
      = ∑ u : U, ∑ l : L, π.prob u * ((C.issue u).prob l * (C.downstream l).prob y) := by
          apply Finset.sum_congr rfl; intro u _; rw [Finset.mul_sum]
    _ = ∑ l : L, ∑ u : U, π.prob u * ((C.issue u).prob l * (C.downstream l).prob y) :=
          Finset.sum_comm
    _ = ∑ l : L, (∑ u : U, π.prob u * (C.issue u).prob l) * (C.downstream l).prob y := by
          apply Finset.sum_congr rfl
          intro l _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro u _
          ring

/-- **Triadic Fixture 1 Channel (`erasedDirectionChannel`):**
`issue` is injective (`false ↦ dirac false`, `true ↦ dirac true`), yet
`downstream` ignores `l` and outputs a uniform `1/2, 1/2` coin flip. -/
def erasedDirectionChannel : LayeredChannel Bool Bool Bool where
  issue u := diracBool u
  downstream _ := {
    prob := fun _ => 1 / 2
    nonneg := fun _ => by norm_num
    sum_one := by simp }

/-- **Triadic Fixture 1 Theorem (`erased_direction_fixture`):**
Plain English: Even when two origins issue strictly DIFFERENT intermediate
orders (`issue` is injective!), a noisy or lossy downstream channel can erase
the signal completely so both origins look 100% identical in the data. -/
theorem erased_direction_fixture :
    Function.Injective erasedDirectionChannel.issue ∧
    erasedDirectionChannel.issue false ≠ erasedDirectionChannel.issue true ∧
    erasedDirectionChannel.observableLaw false = erasedDirectionChannel.observableLaw true := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v h
    have hv := congrFun (congrArg FinDist.prob h) u
    cases u <;> cases v <;> simp [erasedDirectionChannel, diracBool] at hv ⊢
  · intro h
    have hv := congrFun (congrArg FinDist.prob h) false
    simp [erasedDirectionChannel, diracBool] at hv
  · apply finDist_eq_of_prob
    intro y
    cases y <;> simp [LayeredChannel.observableLaw, erasedDirectionChannel, diracBool]

/-- **Triadic Fixture 2 Channel (`visibleDirectionHiddenFullnessChannel`):**
Source splits as `(direction, fullness) : Bool × Bool`. `issue` forwards ONLY
`direction`, and `downstream` emits `3/4` on matching outcomes vs. `1/4` on
mismatched outcomes. -/
def visibleDirectionHiddenFullnessChannel : LayeredChannel (Bool × Bool) Bool Bool where
  issue u := diracBool u.1
  downstream l := {
    prob := fun y => if y == l then 3 / 4 else 1 / 4
    nonneg := fun y => by cases y <;> cases l <;> norm_num
    sum_one := by cases l <;> simp <;> norm_num }

/-- **Triadic Fixture 2 Theorem (`visible_direction_hidden_fullness_fixture`):**
Plain English: Observations cleanly distinguish `direction = true` (`P(true) = 3/4`)
from `direction = false` (`P(true) = 1/4`), YET intrinsic `fullness` inside
either direction leaves the observable law completely unchanged! Thus a
silhouette can identify directional posture while leaving intrinsic fullness `free`. -/
theorem visible_direction_hidden_fullness_fixture :
    (visibleDirectionHiddenFullnessChannel.observableLaw (true, false)).prob true = 3 / 4 ∧
    (visibleDirectionHiddenFullnessChannel.observableLaw (false, false)).prob true = 1 / 4 ∧
    visibleDirectionHiddenFullnessChannel.observableLaw (true, false) =
      visibleDirectionHiddenFullnessChannel.observableLaw (true, true) ∧
    visibleDirectionHiddenFullnessChannel.observableLaw (false, false) =
      visibleDirectionHiddenFullnessChannel.observableLaw (false, true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [LayeredChannel.observableLaw, visibleDirectionHiddenFullnessChannel, diracBool]
  · simp [LayeredChannel.observableLaw, visibleDirectionHiddenFullnessChannel, diracBool]
  · exact source_identified_up_to_issue_fiber visibleDirectionHiddenFullnessChannel rfl
  · exact source_identified_up_to_issue_fiber visibleDirectionHiddenFullnessChannel rfl

/-- **Triadic Fixture 3A Channel (`decompositionChannelA`):**
Baseline factorization `u ↦ dirac u` followed by `3/4` match kernel. -/
def decompositionChannelA : LayeredChannel Bool Bool Bool where
  issue u := diracBool u
  downstream l := {
    prob := fun y => if y == l then 3 / 4 else 1 / 4
    nonneg := fun y => by cases y <;> cases l <;> norm_num
    sum_one := by cases l <;> simp <;> norm_num }

/-- **Triadic Fixture 3B Channel (`decompositionChannelB`):**
Swapped factorization `u ↦ dirac (!u)` with `downstream` undoing the swap (`!l`). -/
def decompositionChannelB : LayeredChannel Bool Bool Bool where
  issue u := diracBool (!u)
  downstream l := {
    prob := fun y => if y == (!l) then 3 / 4 else 1 / 4
    nonneg := fun y => by cases y <;> cases l <;> norm_num
    sum_one := by cases l <;> simp <;> norm_num }

/-- **Triadic Fixture 3 Theorem (`same_history_different_decompositions_fixture`):**
Plain English: `decompositionChannelA` and `decompositionChannelB` have strictly
different `issue` maps AND strictly different `downstream` maps, yet produce the
EXACT SAME observable law `Q_D(u)` for every `u`. Evidence for an overall
directional pattern can therefore be strictly stronger than evidence for one
unique *through* vs. *by* split! -/
theorem same_history_different_decompositions_fixture :
    decompositionChannelA.issue false ≠ decompositionChannelB.issue false ∧
    decompositionChannelA.downstream false ≠ decompositionChannelB.downstream false ∧
    ∀ u : Bool, decompositionChannelA.observableLaw u = decompositionChannelB.observableLaw u := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hv := congrFun (congrArg FinDist.prob h) false
    simp [decompositionChannelA, decompositionChannelB, diracBool] at hv
  · intro h
    have hv := congrFun (congrArg FinDist.prob h) false
    simp [decompositionChannelA, decompositionChannelB] at hv
    norm_num at hv
  · intro u
    apply finDist_eq_of_prob
    intro y
    cases u <;> cases y <;>
      simp [LayeredChannel.observableLaw, decompositionChannelA, decompositionChannelB, diracBool]

/-- **Stronger Non-Isomorphic Decomposition Channel (`decompositionChannelFin3`):**
Factors through a 3-state latent space `L₂ = Fin 3` (splitting `true` equally
into sub-states `1` and `2`), unlike `decompositionChannelA`'s 2-state `Bool`. -/
def decompositionChannelFin3 : LayeredChannel Bool (Fin 3) Bool where
  issue u :=
    { prob := fun l =>
        if u then (if l = 1 then 1 / 2 else if l = 2 then 1 / 2 else 0)
        else (if l = 0 then 1 else 0)
      nonneg := fun l => by cases u <;> fin_cases l <;> norm_num
      sum_one := by
        cases u
        · simp [Fin.sum_univ_three]
        · simp [Fin.sum_univ_three]; norm_num }
  downstream l :=
    { prob := fun y =>
        if l = 0 then (if y then 1 / 4 else 3 / 4)
        else (if y then 3 / 4 else 1 / 4)
      nonneg := fun y => by fin_cases l <;> cases y <;> norm_num
      sum_one := by fin_cases l <;> simp <;> norm_num }

/-- **Non-Isomorphic Decomposition Equivalence (`same_history_nonisomorphic_decompositions_fixture`):**
Plain English: Even up to arbitrary relabeling, `Bool` (size 2) and `Fin 3`
(size 3) are NOT isomorphic (`¬ Nonempty (Bool ≃ Fin 3)`), yet
`decompositionChannelA` and `decompositionChannelFin3` generate the EXACT SAME
observable probability distribution for every `u`! Proves that identical
observable histories can arise from structurally non-isomorphic internal factorizations. -/
theorem same_history_nonisomorphic_decompositions_fixture :
    ¬ Nonempty (Bool ≃ Fin 3) ∧
    ∀ u : Bool, decompositionChannelA.observableLaw u = decompositionChannelFin3.observableLaw u := by
  refine ⟨?_, ?_⟩
  · rintro ⟨e⟩
    have hCard := Fintype.card_congr e
    simp at hCard
  · intro u
    apply finDist_eq_of_prob
    intro y
    cases u <;> cases y <;>
      simp [LayeredChannel.observableLaw, decompositionChannelA, decompositionChannelFin3,
            diracBool, Fin.sum_univ_three] <;> norm_num

/-! ## 6. Anti-Relabeling Gate, Provenance Independence & Constraint Origins -/

/-- **Unfalsifiable Saturation Theorem (`saturated_excludes_nothing`).**
Plain English: If a forward model `f : L → Obs` is surjective onto all possible
outcomes `Obs`, then it forbids zero outcomes (anything that happens can be
accommodated). -/
theorem saturated_excludes_nothing {L Obs : Type} (f : L → Obs)
    (hSurj : Function.Surjective f) :
    ∀ o : Obs, ∃ l : L, f l = o :=
  hSurj

/-- **Riskiness Criterion (`risky_iff_image_proper`).**
Plain English: A deterministic model takes real falsification risk (forbids at
least one outcome `o`) IF AND ONLY IF its range is a proper subset of `Obs`. -/
theorem risky_iff_image_proper {L Obs : Type} (f : L → Obs) :
    (∃ o : Obs, ∀ l : L, f l ≠ o) ↔ Set.range f ≠ Set.univ := by
  constructor
  · rintro ⟨o, hNo⟩ hEq
    have hMem : o ∈ Set.range f := by rw [hEq]; trivial
    rcases hMem with ⟨l, hl⟩
    exact hNo l hl
  · intro hNe
    by_contra hAll
    push Not at hAll
    apply hNe
    ext o
    exact ⟨fun _ => trivial, fun _ => hAll o⟩

/-- **Pigeonhole Risk Guarantee (`card_lt_implies_risky`).**
Plain English: If a finite model has strictly fewer internal configurations `L`
than possible observable outcomes `Obs`, it is mathematically forced to forbid
at least one outcome. -/
theorem card_lt_implies_risky {L Obs : Type} [Fintype L] [Fintype Obs]
    (f : L → Obs) (hLt : Fintype.card L < Fintype.card Obs) :
    ∃ o : Obs, ∀ l : L, f l ≠ o := by
  by_contra hAll
  push Not at hAll
  have hLe : Fintype.card Obs ≤ Fintype.card L := Fintype.card_le_of_surjective f hAll
  omega

/-- **Conservation of Evidential Risk (`no_free_gain`).**
Plain English: Under ANY positive-support rival `Q`, the expected likelihood
ratio `∑_a Q(a) * (P(a) / Q(a))` equals strictly `1`. Consequently, ANY
normalized probabilistic model `P` that can earn a Bayes factor `> 1` on some
outcome `a` is MATHEMATICALLY FORCED to risk a penalty `< 1` on at least one
other outcome `b`! There is no such thing as a free evidential win without risk. -/
theorem no_free_gain {α : Type} [Fintype α] [DecidableEq α]
    (P Q : FinDist α) (hQPos : ∀ a, 0 < Q.prob a) :
    (∑ a : α, Q.prob a * (P.prob a / Q.prob a)) = 1 ∧
    ((∃ a : α, 1 < P.prob a / Q.prob a) → ∃ b : α, P.prob b / Q.prob b < 1) := by
  have hAvg : (∑ a : α, Q.prob a * (P.prob a / Q.prob a)) = 1 := by
    calc (∑ a : α, Q.prob a * (P.prob a / Q.prob a))
        = ∑ a : α, P.prob a := by
            apply Finset.sum_congr rfl
            intro a _
            exact mul_div_cancel₀ (P.prob a) (hQPos a).ne'
      _ = 1 := P.sum_one
  refine ⟨hAvg, ?_⟩
  rintro ⟨a₀, hGain⟩
  by_contra hNoLoss
  push Not at hNoLoss
  have hTermGe : ∀ a : α, Q.prob a ≤ Q.prob a * (P.prob a / Q.prob a) := by
    intro a
    calc Q.prob a = Q.prob a * 1 := (mul_one _).symm
      _ ≤ Q.prob a * (P.prob a / Q.prob a) :=
          mul_le_mul_of_nonneg_left (hNoLoss a) (hQPos a).le
  have hTermGt : Q.prob a₀ < Q.prob a₀ * (P.prob a₀ / Q.prob a₀) := by
    calc Q.prob a₀ = Q.prob a₀ * 1 := (mul_one _).symm
      _ < Q.prob a₀ * (P.prob a₀ / Q.prob a₀) :=
          mul_lt_mul_of_pos_left hGain (hQPos a₀)
  have hSumGt : (∑ a : α, Q.prob a) < ∑ a : α, Q.prob a * (P.prob a / Q.prob a) :=
    Finset.sum_lt_sum (fun a _ => hTermGe a) ⟨a₀, Finset.mem_univ a₀, hTermGt⟩
  rw [Q.sum_one, hAvg] at hSumGt
  exact lt_irrefl 1 hSumGt

/-- **Anti-Relabeling Theorem (`relabeling_bf_one`).**
Plain English: Renaming a model's internal states via a bijection `e : L ≃ L'`
without changing what outcomes it predicts produces exact Bayes factor `1` on
every positive-probability outcome. Cosmetic redescription never creates evidence. -/
theorem relabeling_bf_one {L L' Obs : Type} [Fintype Obs] [DecidableEq Obs]
    (e : L ≃ L') (pred : L → FinDist Obs) (pred' : L' → FinDist Obs)
    (hPres : ∀ l, pred' (e l) = pred l) (l : L) (y : Obs)
    (hPos : 0 < (pred l).prob y) :
    (pred' (e l)).prob y / (pred l).prob y = 1 := by
  rw [hPres l, div_self hPos.ne']

/-- Coupled cross-domain joint distribution on `Bool × Bool`: puts `1/2` on
matched pairs `(true, true)` and `(false, false)` and `0` on mismatched pairs. -/
def coupledJointDist : FinDist (Bool × Bool) where
  prob p := if p.1 == p.2 then 1 / 2 else 0
  nonneg p := by rcases p with ⟨a, b⟩; cases a <;> cases b <;> norm_num
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp

/-- Independent product distribution on `Bool × Bool`: puts uniform `1/4` on
all four pairs `(X, Y)`. -/
def independentJointDist : FinDist (Bool × Bool) where
  prob _ := 1 / 4
  nonneg _ := by norm_num
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp
    norm_num

/-- **Cross-Domain Joint-Coupling Fixture (`cross_domain_joint_coupling_fixture`).**
Plain English: Demonstrates how a unified model can look identical to an
independent rival in EVERY single domain alone (`1/2, 1/2` marginals on `X` and
on `Y`), yet earn genuine testable separation (`2:1` on `(true, true)`) precisely
because it puts its neck on the block with real falsification risk (`BF = 0`) on
mismatches `(true, false)`. -/
theorem cross_domain_joint_coupling_fixture :
    (∀ x : Bool, (∑ y : Bool, coupledJointDist.prob (x, y)) =
                 (∑ y : Bool, independentJointDist.prob (x, y))) ∧
    (∀ y : Bool, (∑ x : Bool, coupledJointDist.prob (x, y)) =
                 (∑ x : Bool, independentJointDist.prob (x, y))) ∧
    coupledJointDist.prob (true, true) / independentJointDist.prob (true, true) = 2 ∧
    coupledJointDist.prob (true, false) / independentJointDist.prob (true, false) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x; cases x <;> simp [coupledJointDist, independentJointDist] <;> norm_num
  · intro y; cases y <;> simp [coupledJointDist, independentJointDist] <;> norm_num
  · simp [coupledJointDist, independentJointDist]; norm_num
  · simp [coupledJointDist, independentJointDist]

/-- Historical or philosophical discovery origin of a candidate order hypothesis. -/
inductive HypothesisProvenance where
  /-- Motivated or discovered via biblical/scriptural texts. -/
  | scripturalStartingPoint
  /-- Motivated via Stoic Logos philosophy. -/
  | stoicLogos
  /-- Motivated via Daoist cosmic-order philosophy. -/
  | daoistOrder
  /-- Motivated via Philo or Plotinian Platonism. -/
  | philoPlotinus
  /-- Motivated via Kantian or secular deontological philosophy. -/
  | kantianSecular
  /-- Motivated via emergent naturalism. -/
  | emergentNaturalism
  deriving DecidableEq, Repr, Inhabited

/-- Bundles a hypothesis's historical discovery origin (`provenance`) alongside
its normalized predictive distribution (`forecast`). -/
structure ProvenanceTaggedForecast (α : Type) [Fintype α] [DecidableEq α] where
  /-- Historical or intellectual tradition where the hypothesis was first proposed. -/
  provenance : HypothesisProvenance
  /-- Normalized predictive probability distribution over `α`. -/
  forecast : FinDist α

/-- Provenance-blind scoring function returning a zero-support-safe
`ForecastRatioOutcome`: reads ONLY `h.forecast` and never `h.provenance`. -/
def scoreTaggedAgainstRival {α : Type} [Fintype α] [DecidableEq α]
    (h : ProvenanceTaggedForecast α) (rival : FinDist α) (obs : α) : ForecastRatioOutcome :=
  (TypedForecastPair.mk h.forecast rival).evalRatio obs

/-- **Provenance Neutrality Theorem (`score_independent_of_provenance`).**
Plain English: Two hypotheses making the exact same predictive forecast `F` get
the EXACT SAME evidential score regardless of whether they originated in
Scripture, Stoicism, Daoism, Platonism, Kantianism, or Naturalism. Context of
discovery earns zero free likelihood credit. -/
theorem score_independent_of_provenance {α : Type} [Fintype α] [DecidableEq α]
    (p₁ p₂ : HypothesisProvenance) (F rival : FinDist α) (obs : α) :
    scoreTaggedAgainstRival ⟨p₁, F⟩ rival obs =
      scoreTaggedAgainstRival ⟨p₂, F⟩ rival obs :=
  rfl

/-- Epistemic origin of a constraint invoked to explain why an adverse
observation occurred:
- `logical`: pure mathematical or information-theoretic necessity.
- `fromSource`: fixed structural orientation of the ultimate source.
- `selfChosen`: freely chosen design constraint (retains explanatory pressure). -/
inductive ConstraintOrigin where
  /-- Pure logical or mathematical necessity. -/
  | logical
  /-- Determinate structural character of the ultimate source. -/
  | fromSource
  /-- Voluntarily chosen constraint (bears full explanatory accountability). -/
  | selfChosen
  deriving DecidableEq, Repr, Inhabited

/-- **Non-Vacuous Paying Constraint (`PayingConstraint`).**
Plain English: To prevent post-hoc excuses that explain away adverse data for
free, any constraint invoked to absorb an adverse observation in channel `Obs₁`
MUST simultaneously pay its way in a testable channel `Obs₂` by permitting at
least one concrete outcome (`permittedWitness`) AND forbidding at least one
concrete falsifying outcome (`forbiddenWitness`). -/
structure PayingConstraint (Obs₁ Obs₂ : Type) where
  /-- Human-readable name of the invoked constraint. -/
  name : String
  /-- Epistemic source of the constraint (`logical`, `fromSource`, or `selfChosen`). -/
  origin : ConstraintOrigin
  /-- Predicate describing which adverse observations in `Obs₁` this constraint absorbs. -/
  absorbsAdverse : Obs₁ → Prop
  /-- Concrete witness of an adverse observation actually absorbed. -/
  adverseWitness : Obs₁
  /-- Proof that `adverseWitness` is absorbed. -/
  adverseAbsorbed : absorbsAdverse adverseWitness
  /-- Testable restriction imposed by the same constraint on channel `Obs₂`. -/
  permitsOtherChannel : Obs₂ → Prop
  /-- Concrete outcome in `Obs₂` permitted by the constraint. -/
  permittedWitness : Obs₂
  /-- Proof that `permittedWitness` is permitted. -/
  permitsInOtherChannel : permitsOtherChannel permittedWitness
  /-- Concrete falsifying outcome in `Obs₂` forbidden by the constraint. -/
  forbiddenWitness : Obs₂
  /-- Proof that `forbiddenWitness` is strictly forbidden (real falsification risk!). -/
  forbidsInOtherChannel : ¬ permitsOtherChannel forbiddenWitness

/-- Concrete `PayingConstraint` instance: committing to stable secondary laws
absorbs observed secondary-law tragedy (`Obs₁ = true`) while paying its way in
the regularity channel (`Obs₂`) by permitting unbroken lawful regularity (`true`)
and forbidding arbitrary on-demand law-suspension miracles (`false`). -/
def canonicalPayingConstraint : PayingConstraint Bool Bool where
  name := "Stable secondary-law constraint"
  origin := .fromSource
  absorbsAdverse := fun suffered => suffered = true
  adverseWitness := true
  adverseAbsorbed := rfl
  permitsOtherChannel := fun lawful => lawful = true
  permittedWitness := true
  permitsInOtherChannel := rfl
  forbiddenWitness := false
  forbidsInOtherChannel := by decide

/-- **Ban on Vacuous Post-Hoc Absorption (`paying_constraint_forbids_vacuous_absorption`).**
Plain English: No constraint that permits every outcome in `Obs₂` can ever
inhabit `PayingConstraint`: if an excuse rules nothing out, it cannot pay its way. -/
theorem paying_constraint_forbids_vacuous_absorption {Obs₁ Obs₂ : Type}
    (c : PayingConstraint Obs₁ Obs₂) :
    ¬ (∀ o : Obs₂, c.permitsOtherChannel o) :=
  fun hAll => c.forbidsInOtherChannel (hAll c.forbiddenWitness)

/-- Master Silhouette Identifiability verification theorem certifying every
clause of `K.ONT.027`: `adverse_not_filterable`, linear reconstruction of
`(h, r)` with invisible blood type `t`, finite observer-selection screening
(`BF = 1`), all three mandatory triadic fixtures PLUS non-isomorphic `Bool` vs.
`Fin 3` decomposition, `no_free_gain` averaging law, cross-domain joint-coupling
separation (`2:1` match, `BF = 0` mismatch), `score_independent_of_provenance`,
and non-vacuous `PayingConstraint`. -/
theorem silhouetteIdentifiability_master_verified :
    (∀ r : ArtifactRecord, r.observedUse = .adverseReality →
      contributesToPopulationTarget r = true ∧ retainedPopulationWeight r = r.frequency) ∧
    (∃ f : (∀ d : baseLinearDomains, linearRoom.Obs d.1) → Rat × Rat,
      ∀ s, f (linearRoom.jointRead baseLinearDomains s) = (s.1, s.2.1)) ∧
    (linearRoom.equiv Set.univ (5, 3, 0) (5, 3, 1)) ∧
    (∀ (P Q : FinDist Bool) (O C : Bool → Bool),
      (∀ w, O w = true → C w = true) → (0 < eventProb P O) → (0 < eventProb Q O) →
      condProb P C O / condProb Q C O = 1) ∧
    (erasedDirectionChannel.observableLaw false = erasedDirectionChannel.observableLaw true) ∧
    ((visibleDirectionHiddenFullnessChannel.observableLaw (true, false)).prob true = 3 / 4 ∧
     visibleDirectionHiddenFullnessChannel.observableLaw (true, false) =
       visibleDirectionHiddenFullnessChannel.observableLaw (true, true)) ∧
    (∀ u : Bool, decompositionChannelA.observableLaw u = decompositionChannelB.observableLaw u) ∧
    (¬ Nonempty (Bool ≃ Fin 3) ∧
     ∀ u : Bool, decompositionChannelA.observableLaw u = decompositionChannelFin3.observableLaw u) ∧
    (∀ (P Q : FinDist Bool), (∀ x, 0 < Q.prob x) →
      (∑ x : Bool, Q.prob x * (P.prob x / Q.prob x)) = 1 ∧
      ((∃ x, 1 < P.prob x / Q.prob x) → (∃ y, P.prob y / Q.prob y < 1))) ∧
    (coupledJointDist.prob (true, true) / independentJointDist.prob (true, true) = 2 ∧
     coupledJointDist.prob (true, false) / independentJointDist.prob (true, false) = 0) ∧
    (∀ (p₁ p₂ : HypothesisProvenance) (F rival : FinDist Bool) (obs : Bool),
      scoreTaggedAgainstRival ⟨p₁, F⟩ rival obs = scoreTaggedAgainstRival ⟨p₂, F⟩ rival obs) ∧
    (¬ ∀ o : Bool, canonicalPayingConstraint.permitsOtherChannel o) :=
  ⟨adverse_not_filterable,
   linear_room_recovers_h_and_r,
   (linear_room_blood_type_free 5 3 0 1 (by norm_num)).1,
   fun P Q O C hSub hP hQ => (selection_screens_off_finite P Q O C hSub hP hQ).2.2,
   erased_direction_fixture.2.2,
   ⟨visible_direction_hidden_fullness_fixture.1, visible_direction_hidden_fullness_fixture.2.2.1⟩,
   same_history_different_decompositions_fixture.2.2,
   same_history_nonisomorphic_decompositions_fixture,
   fun P Q hQ => no_free_gain P Q hQ,
   ⟨cross_domain_joint_coupling_fixture.2.2.1, cross_domain_joint_coupling_fixture.2.2.2⟩,
   fun p₁ p₂ F rival obs => score_independent_of_provenance p₁ p₂ F rival obs,
   paying_constraint_forbids_vacuous_absorption canonicalPayingConstraint⟩

end DDF.Reality.SilhouetteIdentifiability
