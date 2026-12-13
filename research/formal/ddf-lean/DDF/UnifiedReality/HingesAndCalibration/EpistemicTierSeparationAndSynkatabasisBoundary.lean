import DDF.Reality.TypedBridgeConstitution
import DDF.Kernel.TwoStageHermeneuticsAndTensions
import DDF.UnifiedReality.HingesAndCalibration.EmpiricalRealDataCrossLayer

/-!
# Verification tiers and the boundary of synkatabasis

A proof about a family of claims can hold throughout the family even when a
particular empirical verdict or equilibrium sign changes. The Qumran example
uses the registered upper census endpoint. Additional unclassified manuscripts
are counterfactual updates to that inventory.

The harm scale represents an ordering supplied by an interpretation. The
concession examples use ordinal scores. The 1 Samuel application reads its
philological outcome and revision paths from the existing tension board.
-/

namespace DDF.UnifiedReality.HingesAndCalibration.EpistemicTierSeparationAndSynkatabasisBoundary

open DDF.Reality.TypedBridgeConstitution
open DDF.Kernel.TwoStageHermeneutics
open DDF.UnifiedReality.HingesAndCalibration.EmpiricalRealDataCrossLayer
  (multiUpper abakuks2012_synoptic_conditional_dependence_and_manski)

universe u v

set_option genSizeOfSpec false in
inductive FormalAnchorTier where
  | pureTheorem
  | empiricalCalibration
  | modelCheck
  deriving DecidableEq, Repr

def FormalAnchorTier.rank : FormalAnchorTier → ℕ
  | .pureTheorem => 2
  | .empiricalCalibration => 1
  | .modelCheck => 0

abbrev FormalClaim (Data : Type u) (Param : Type v) := Data → Param → Prop

variable {Data : Type u} {Param : Type v}

def IsPureInvariant (c : FormalClaim Data Param) : Prop :=
  ∀ d₁ d₂ θ₁ θ₂, c d₁ θ₁ ↔ c d₂ θ₂

def IsDataBoundOnly (c : FormalClaim Data Param) : Prop :=
  ∀ d θ₁ θ₂, c d θ₁ ↔ c d θ₂

def IsParamSensitive (c : FormalClaim Data Param) : Prop :=
  ∃ d θ₁ θ₂, c d θ₁ ∧ ¬ c d θ₂

def HasDataFlip (c : FormalClaim Data Param) : Prop :=
  ∃ d₁ d₂ θ, c d₁ θ ∧ ¬ c d₂ θ

/-- A pure anchor must have universal truth. A strictly empirical anchor needs
a positive and a negative dataset at the same parameter. -/
def FormalAnchorTier.Realizes (t : FormalAnchorTier) (c : FormalClaim Data Param) : Prop :=
  match t with
  | .pureTheorem => ∀ d θ, c d θ
  | .empiricalCalibration => IsDataBoundOnly c ∧ HasDataFlip c
  | .modelCheck => IsParamSensitive c

theorem data_bound_iff_no_parameter_flip (c : FormalClaim Data Param) :
    IsDataBoundOnly c ↔ ¬ IsParamSensitive c := by
  classical
  constructor
  · rintro h ⟨d, θ, φ, yes, no⟩
    exact no ((h d θ φ).mp yes)
  · intro h d θ φ
    constructor <;> intro yes <;> by_contra no
    · exact h ⟨d, θ, φ, yes, no⟩
    · exact h ⟨d, φ, θ, yes, no⟩

theorem pure_invariance_of_one_witness (c : FormalClaim Data Param)
    (w : ∃ d θ, c d θ) : IsPureInvariant c ↔ FormalAnchorTier.pureTheorem.Realizes c := by
  obtain ⟨d, θ, yes⟩ := w
  exact ⟨fun h d' θ' => (h d d' θ θ').mp yes,
    fun h d₁ d₂ θ₁ θ₂ => ⟨fun _ => h d₂ θ₂, fun _ => h d₁ θ₁⟩⟩

/-- Satisfiable claims have exactly one tier. The positive witness excludes
constant falsehoods from the class of universally verified assertions. -/
theorem unique_tier_of_satisfiable_claim (c : FormalClaim Data Param) (w : ∃ d θ, c d θ) :
    ∃! t : FormalAnchorTier, t.Realizes c := by
  classical
  obtain ⟨d₀, θ₀, yes⟩ := w
  by_cases sensitive : IsParamSensitive c
  · refine ⟨.modelCheck, sensitive, ?_⟩
    intro t ht
    cases t with
    | pureTheorem =>
      obtain ⟨d, _, φ, _, no⟩ := sensitive
      exact (no (ht d φ)).elim
    | empiricalCalibration =>
      exact ((data_bound_iff_no_parameter_flip c).mp ht.1 sensitive).elim
    | modelCheck => rfl
  · have bound := (data_bound_iff_no_parameter_flip c).mpr sensitive
    by_cases pure : ∀ d θ, c d θ
    · refine ⟨.pureTheorem, pure, ?_⟩
      intro t ht
      cases t with
      | pureTheorem => rfl
      | empiricalCalibration =>
        obtain ⟨_, d, φ, _, no⟩ := ht.2
        exact (no (pure d φ)).elim
      | modelCheck => exact (sensitive ht).elim
    · obtain ⟨d₁, θ₁, no⟩ := not_forall.mp pure |>.imp fun d h => not_forall.mp h
      refine ⟨.empiricalCalibration, ⟨bound, d₀, d₁, θ₁, (bound d₀ θ₀ θ₁).mp yes, no⟩, ?_⟩
      intro t ht
      cases t with
      | pureTheorem => exact (pure ht).elim
      | empiricalCalibration => rfl
      | modelCheck => exact (sensitive ht).elim

private def censusUpper : ℚ :=
  multiUpper "SRC.EMPM.TOV.QUMRAN_CENSUS.2012" "qumran_biblical_scrolls"

/-- Width of the worst-case affiliation interval with 121 classified manuscripts. -/
def qumranWidth (additionalUnclassified : ℕ) : ℚ :=
  let total := censusUpper + additionalUnclassified
  (total - 121) / total

/-- At the upper inventory endpoint the thirtieth additional unclassified
manuscript is exactly where the width reaches one half. -/
theorem qumran_coverage_tipping_point :
    qumranWidth 0 = 91 / 212 ∧ qumranWidth 30 = 1 / 2 ∧
    ∀ n : ℕ, qumranWidth n < 1 / 2 ↔ n < 30 := by
  have width := abakuks2012_synoptic_conditional_dependence_and_manski.2.2.2.2.2.2.1
  change (censusUpper - 121) / censusUpper = 91 / 212 at width
  have nonzero : censusUpper ≠ 0 := by
    intro hz
    rw [hz] at width
    norm_num at width
  have total : censusUpper = 212 := by
    have h := (div_eq_iff nonzero).mp width
    linarith
  refine ⟨by simpa [qumranWidth] using width, by norm_num [qumranWidth, total], ?_⟩
  intro n
  have pos : (0 : ℚ) < 212 + (n : ℚ) := by positivity
  rw [qumranWidth, total, div_lt_iff₀ pos]
  have castLt : (n : ℚ) < 30 ↔ n < 30 := by exact_mod_cast Iff.rfl
  rw [← castLt]
  constructor <;> intro h <;> linarith

def coverageClaim : FormalClaim ℕ (Fin 3) := fun n _ => qumranWidth n < 1 / 2

/-- Three parameter values select negative, neutral and positive forcing in
the affine update x ↦ (x + forcing)/2. -/
def toyUpdate (θ : Fin 3) (x : ℚ) : ℚ := (x + ((θ.val : ℚ) - 1)) / 2

def positiveEquilibrium : FormalClaim ℕ (Fin 3) :=
  fun _ θ => ∃ x : ℚ, toyUpdate θ x = x ∧ 0 < x

theorem toy_equilibrium_phase (θ : Fin 3) :
    (∀ x : ℚ, toyUpdate θ x = x ↔ x = (θ.val : ℚ) - 1) ∧
    (∀ d, positiveEquilibrium d θ ↔ 1 < θ.val) := by
  have fixed : ∀ x : ℚ, toyUpdate θ x = x ↔ x = (θ.val : ℚ) - 1 := by
    intro x
    unfold toyUpdate
    constructor <;> intro h <;> linarith
  refine ⟨fixed, fun _ => ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx, pos⟩
    rw [(fixed x).mp hx] at pos
    exact_mod_cast (sub_pos.mp pos)
  · intro h
    refine ⟨_, (fixed _).mpr rfl, sub_pos.mpr ?_⟩
    exact_mod_cast h

theorem three_tier_semantic_perturbation_separation :
    (∀ c : FormalClaim Data Param, IsPureInvariant c →
      IsDataBoundOnly c ∧ ¬ IsParamSensitive c) ∧
    (∃ c : FormalClaim ℕ (Fin 3), FormalAnchorTier.pureTheorem.Realizes c ∧
      IsPureInvariant c) ∧
    (∃ c : FormalClaim ℕ (Fin 3), IsDataBoundOnly c ∧ HasDataFlip c ∧ ¬ IsPureInvariant c) ∧
    (∃ c : FormalClaim ℕ (Fin 3), IsParamSensitive c ∧ ¬ IsDataBoundOnly c) := by
  have universal : ∀ (_ : ℕ) (θ : Fin 3), ∃! x, toyUpdate θ x = x := by
    intro _ θ
    exact ⟨_, ((toy_equilibrium_phase θ).1 _).mpr rfl,
      fun y hy => ((toy_equilibrium_phase θ).1 y).mp hy⟩
  have yes : coverageClaim 0 0 := (qumran_coverage_tipping_point.2.2 0).mpr (by decide)
  have no : ¬ coverageClaim 30 0 := fun h => (Nat.lt_irrefl 30)
    ((qumran_coverage_tipping_point.2.2 30).mp h)
  have flip : IsParamSensitive positiveEquilibrium :=
    ⟨0, 2, 0, ((toy_equilibrium_phase 2).2 0).mpr (by decide),
      fun h => (by decide : ¬ 1 < (0 : Fin 3).val) (((toy_equilibrium_phase 0).2 0).mp h)⟩
  refine ⟨?_, ⟨_, universal, ?_⟩, ⟨coverageClaim, fun _ _ _ => Iff.rfl,
    ⟨0, 30, 0, yes, no⟩, fun inv => no ((inv 0 30 0 0).mp yes)⟩,
    ⟨positiveEquilibrium, flip, fun h => (data_bound_iff_no_parameter_flip _).mp h flip⟩⟩
  · intro c inv
    have bound : IsDataBoundOnly c := fun d => inv d d
    exact ⟨bound, (data_bound_iff_no_parameter_flip c).mp bound⟩
  · exact fun d e θ φ => ⟨fun _ => universal e φ, fun _ => universal d θ⟩

def composeAnchorTier (a b : FormalAnchorTier) : FormalAnchorTier :=
  if a.rank ≤ b.rank then a else b

theorem anchor_meet_laws (a b c : FormalAnchorTier) :
    (composeAnchorTier a b).rank = min a.rank b.rank ∧
    composeAnchorTier (composeAnchorTier a b) c = composeAnchorTier a (composeAnchorTier b c) ∧
    composeAnchorTier a b = composeAnchorTier b a ∧ composeAnchorTier a a = a ∧
    composeAnchorTier .pureTheorem a = a ∧ composeAnchorTier a .pureTheorem = a ∧
    composeAnchorTier .modelCheck a = .modelCheck ∧ composeAnchorTier a .modelCheck = .modelCheck := by
  cases a <;> cases b <;> cases c <;> decide

def FormalAnchorTier.toBridge : FormalAnchorTier → BridgeWarrantTier
  | .pureTheorem => .sharedStructuralLaw
  | .empiricalCalibration => .empiricalCausalBridge
  | .modelCheck => .analogyOnly

/-- The embedding reflects the chain order. Held-out prediction is a separate
warrant outside its image. -/
theorem anchor_bridge_meet_embedding (a b : FormalAnchorTier) :
    (composeAnchorTier a b).toBridge = composeBridgeTier a.toBridge b.toBridge ∧
    (a.toBridge.chainRank ≤ b.toBridge.chainRank ↔ a.rank ≤ b.rank) ∧
    (a.toBridge = b.toBridge ↔ a = b) ∧ a.toBridge ≠ .preRegisteredHeldOutForecast := by
  rw [composeBridgeTier_eq_min]
  cases a <;> cases b <;> decide

def chainAnchorTier : List FormalAnchorTier → FormalAnchorTier
  | [] => .pureTheorem
  | t :: ts => composeAnchorTier t (chainAnchorTier ts)

/-- A chain takes the model tier exactly when it contains a model check.
It takes the pure tier exactly when every link is pure. -/
theorem chain_anchor_boundaries (ts : List FormalAnchorTier) :
    (chainAnchorTier ts = .modelCheck ↔ FormalAnchorTier.modelCheck ∈ ts) ∧
    (chainAnchorTier ts = .pureTheorem ↔ ∀ t ∈ ts, t = .pureTheorem) := by
  have bottom (a b : FormalAnchorTier) : composeAnchorTier a b = .modelCheck ↔
      a = .modelCheck ∨ b = .modelCheck := by cases a <;> cases b <;> decide
  have top (a b : FormalAnchorTier) : composeAnchorTier a b = .pureTheorem ↔
      a = .pureTheorem ∧ b = .pureTheorem := by cases a <;> cases b <;> decide
  induction ts with
  | nil => simp [chainAnchorTier]
  | cons a rest ih =>
    constructor
    · rw [chainAnchorTier, bottom, ih.1, List.mem_cons]
      exact or_congr_left eq_comm
    · rw [chainAnchorTier, top, ih.2, List.forall_mem_cons]

/-- An empirical conjunct preserves a model flip precisely on datasets where
its own verdict holds. This also identifies exactly when it can mask the flip. -/
theorem conjunction_sensitivity_iff (p q : FormalClaim Data Param) (hp : IsDataBoundOnly p) :
    IsParamSensitive (fun d θ => p d θ ∧ q d θ) ↔
      ∃ d θ φ, p d θ ∧ q d θ ∧ ¬ q d φ := by
  constructor
  · rintro ⟨d, θ, φ, ⟨pθ, qθ⟩, no⟩
    exact ⟨d, θ, φ, pθ, qθ, fun qφ => no ⟨(hp d θ φ).mp pθ, qφ⟩⟩
  · rintro ⟨d, θ, φ, pθ, qθ, no⟩
    exact ⟨d, θ, φ, ⟨pθ, qθ⟩, fun h => no h.2⟩

theorem conjunction_of_pure_and_param_sensitive_is_param_sensitive
    (p q : FormalClaim Data Param) (hp : FormalAnchorTier.pureTheorem.Realizes p)
    (hq : IsParamSensitive q) :
    IsParamSensitive (fun d θ => p d θ ∧ q d θ) := by
  obtain ⟨d, θ, φ, yes, no⟩ := hq
  exact ⟨d, θ, φ, ⟨hp d θ, yes⟩, fun h => no h.2⟩

/-! ## Reachable harm levels -/

def IsMonotoneSynkatabasis (cStar baseline statute : ℚ) : Prop :=
  cStar ≤ statute ∧ statute < baseline

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- There are k + 1 edges. Adjacent inequalities permit later plateaus, and
the first edge must reduce harm strictly. -/
structure PedagogicalTrajectory (cStar baseline : ℚ) (k : ℕ) where
  harm : Fin (k + 2) → ℚ
  start : harm 0 = baseline
  finish : harm (Fin.last (k + 1)) = cStar
  descent : ∀ i : Fin (k + 1), harm i.succ ≤ harm i.castSucc
  firstDrop : harm 1 < harm 0

def OccursAfterStart (cStar baseline statute : ℚ) : Prop :=
  ∃ (k : ℕ) (p : PedagogicalTrajectory cStar baseline k) (i : Fin (k + 2)),
    0 < i ∧ p.harm i = statute

private def viaStatute {c b s : ℚ} (lower : c ≤ s) (upper : s < b) :
    PedagogicalTrajectory c b 1 where
  harm := ![b, s, c]
  start := rfl
  finish := rfl
  descent := by intro i; fin_cases i <;> first | exact upper.le | exact lower
  firstDrop := upper

theorem trajectory_tail_bounds {c b : ℚ} {k : ℕ} (p : PedagogicalTrajectory c b k)
    (i : Fin (k + 2)) (hi : 0 < i) : IsMonotoneSynkatabasis c b (p.harm i) := by
  have decreasing := Fin.antitone_iff_succ_le.mpr p.descent
  have hOne : (1 : Fin (k + 2)) ≤ i := by
    change 0 < i.val at hi
    change 1 ≤ i.val
    omega
  exact ⟨by simpa only [p.finish] using decreasing (Fin.le_last i),
    by simpa only [p.start] using lt_of_le_of_lt (decreasing hOne) p.firstDrop⟩

/-- The post-initial reachable set is exactly the half-open interval [c,b).
The closed endpoint can be attained before the last point by a plateau. -/
theorem reachable_harm_iff (c b s : ℚ) :
    OccursAfterStart c b s ↔ IsMonotoneSynkatabasis c b s := by
  constructor
  · rintro ⟨k, p, i, hi, rfl⟩
    exact trajectory_tail_bounds p i hi
  · rintro ⟨lower, upper⟩
    exact ⟨1, viaStatute lower upper, 1, by decide, rfl⟩

theorem synkatabasis_impossible_for_literal_maximal_harm {c b hLit : ℚ} (extreme : b ≤ hLit) :
    ¬ OccursAfterStart c b hLit := fun h => (not_lt_of_ge extreme) ((reachable_harm_iff c b hLit).mp h).2

/-! ## The two interpretive decisions on a standing-N board row -/

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- A direct instruction endorses its intended content. A report distinguishes
the content of the reported command from the norm the interpreter endorses. -/
inductive StatuteReading where
  | divineDirective (intended : ℚ)
  | recordedPerspective (reported endorsed : ℚ)
  deriving DecidableEq, Repr

def StatuteReading.intendedHarm : StatuteReading → ℚ
  | .divineDirective s => s
  | .recordedPerspective s _ => s

def StatuteReading.endorsedHarm : StatuteReading → ℚ
  | .divineDirective s => s
  | .recordedPerspective _ s => s

def StatuteReading.usesLever2 (r : StatuteReading) (literal : ℚ) : Prop := r.intendedHarm ≠ literal

def StatuteReading.usesLever3 : StatuteReading → Prop
  | .divineDirective _ => False
  | .recordedPerspective _ _ => True

/-- Holding N fixed requires the endorsed content to respect the ideal or
belong to a pedagogical trajectory. The same test applies to both readings. -/
def StatuteReading.CoherentWithN (r : StatuteReading) (c b : ℚ) : Prop :=
  r.endorsedHarm ≤ c ∨ OccursAfterStart c b r.endorsedHarm

/-- A directly attributed concession with its literal content intact has a
three-point strictly decreasing trajectory through the statute. -/
theorem synkatabasis_resolves_regulated_concessions {c b s : ℚ} (lower : c < s) (upper : s < b) :
    ∃ p : PedagogicalTrajectory c b 1, StrictAnti p.harm ∧ p.harm 1 = s ∧
      ∃ r : StatuteReading, r.CoherentWithN c b ∧ ¬ r.usesLever2 s ∧ ¬ r.usesLever3 := by
  let p := viaStatute lower.le upper
  refine ⟨p, Fin.strictAnti_iff_succ_lt.mpr ?_, rfl, .divineDirective s,
    Or.inr ⟨1, p, 1, by decide, rfl⟩, fun h => h rfl, id⟩
  intro i
  fin_cases i <;> first | exact upper | exact lower

set_option genSizeOfSpec false in
inductive RegulatedConcession where
  | divorce  -- Deut 24:1-4 and Matt 19:8
  | debtService  -- Exod 21:2
  | retaliationCap  -- Exod 21:24
  deriving DecidableEq, Repr

/-- Independent ordinal illustrations use common endpoints 0 and 4.
The intermediate scores encode the assumed ordering for each example. -/
def RegulatedConcession.score : RegulatedConcession → ℚ
  | .divorce => 1
  | .debtService => 2
  | .retaliationCap => 3

theorem three_regulated_concession_models (e : RegulatedConcession) :
    ∃ p : PedagogicalTrajectory 0 4 1, StrictAnti p.harm ∧ p.harm 1 = e.score ∧
      ∃ r : StatuteReading, r.CoherentWithN 0 4 ∧ ¬ r.usesLever2 e.score ∧ ¬ r.usesLever3 :=
  synkatabasis_resolves_regulated_concessions (by cases e <;> decide) (by cases e <;> decide)

/-- The entire coherent range of endorsed harm is the open lower ray at b.
Reporting a high-harm command still requires an independently coherent norm. -/
theorem directive_coherence_iff {c b : ℚ} (gap : c < b) (r : StatuteReading) :
    r.CoherentWithN c b ↔ r.endorsedHarm < b := by
  constructor
  · rintro (ideal | step)
    · exact lt_of_le_of_lt ideal gap
    · exact ((reachable_harm_iff ..).mp step).2
  · intro below
    by_cases ideal : r.endorsedHarm ≤ c
    · exact Or.inl ideal
    · exact Or.inr ((reachable_harm_iff ..).mpr ⟨(lt_of_not_ge ideal).le, below⟩)

private theorem board_status_of_mem {t : TensionRecord} (ht : t ∈ hardTextTensionCatalog) :
    t.computedOutcome = .inTension ∧ t.revisionPaths = allThreeSymmetricRevisionPaths := by
  obtain ⟨hlen, paths, count, _⟩ := hardTextTensionCatalog_preserves_symmetric_revisions
  have h := List.countP_eq_length.mp (count.trans hlen.symm) t ht
  exact ⟨beq_iff_eq.mp h, beq_iff_eq.mp (List.all_eq_true.mp paths t ht)⟩

/-- The interpretive disjunction applies to any wording at the wall. Catalog
membership enters only when determining the registered outcome and paths. -/
theorem coherent_reading_at_wall {c b literal : ℚ} (gap : c < b) (extreme : b ≤ literal)
    (r : StatuteReading) (holds : r.CoherentWithN c b) :
    r.usesLever2 literal ∨ r.usesLever3 := by
  cases r with
  | recordedPerspective _ _ => exact Or.inr True.intro
  | divineDirective intended =>
    left
    intro same
    change intended = literal at same
    subst intended
    rcases holds with ideal | pedagogy
    · exact not_lt_of_ge extreme (lt_of_le_of_lt ideal gap)
    · exact synkatabasis_impossible_for_literal_maximal_harm extreme pedagogy

/-- The genre branch changes the illocution under new philological evidence.
The perspective branch retains the wording while withholding endorsement of
the reported command. Both are revisions permitted by the live board. -/
theorem hard_text_synkatabasis_wall_forces_lever2_or_lever3
    (t : TensionRecord) (ht : t ∈ hardTextTensionCatalog)
    (standing : t.conflictTarget = .normativeStandingN) {c b literal : ℚ}
    (gap : c < b) (extreme : b ≤ literal) (r : StatuteReading)
    (holds : t.conflictTarget = .normativeStandingN → r.CoherentWithN c b) :
    t.computedOutcome = .inTension ∧
      ((r.usesLever2 literal ∧ .reviseReadingOnNewPhilology ∈ t.revisionPaths) ∨
       (r.usesLever3 ∧ .acknowledgeTextAssertsFalsehood ∈ t.revisionPaths)) := by
  obtain ⟨outcome, paths⟩ := board_status_of_mem ht
  refine ⟨outcome, ?_⟩
  rw [paths]
  rcases coherent_reading_at_wall gap extreme r (holds standing) with genre | perspective
  · exact Or.inl ⟨genre, by decide⟩
  · exact Or.inr ⟨perspective, by decide⟩

/-- Independent one-lever models for the same norm, baseline, and literal
wording. Symmetry is realizability of each decision, with philological ranking
supplied separately by the board. -/
def SingleLeverModels (c b literal : ℚ) : Prop :=
  (∃ r : StatuteReading, r.endorsedHarm = c ∧ r.CoherentWithN c b ∧
    r.usesLever2 literal ∧ ¬ r.usesLever3) ∧
  (∃ r : StatuteReading, r.endorsedHarm = c ∧ r.CoherentWithN c b ∧
    ¬ r.usesLever2 literal ∧ r.usesLever3)

theorem independent_single_lever_models {c b literal : ℚ} (gap : c < b) (extreme : b ≤ literal) :
    SingleLeverModels c b literal := by
  exact ⟨⟨.divineDirective c, rfl, Or.inl le_rfl, (lt_of_lt_of_le gap extreme).ne, id⟩,
    ⟨.recordedPerspective literal c, rfl, Or.inl le_rfl, fun h => h rfl, True.intro⟩⟩

theorem samuel_board_and_both_models {c b literal : ℚ} (gap : c < b) (extreme : b ≤ literal) :
    ∃ t ∈ hardTextTensionCatalog, t.tensionId = "TEN.OT.1SAM15" ∧
      t.relatedDossierId? = some "PHIL.HTQ.014" ∧ t.conflictTarget = .normativeStandingN ∧
      t.computedOutcome = .inTension ∧ t.revisionPaths = allThreeSymmetricRevisionPaths ∧
      ¬ OccursAfterStart c b literal ∧ SingleLeverModels c b literal := by
  have row := List.getElem_mem (l := hardTextTensionCatalog) (n := 1) (by decide)
  obtain ⟨outcome, paths⟩ := board_status_of_mem row
  exact ⟨_, row, rfl, rfl, rfl, outcome, paths, synkatabasis_impossible_for_literal_maximal_harm extreme,
    independent_single_lever_models gap extreme⟩

private def etsTransfer := ConstraintTransfer.mkPrefixed "XFER.W20ETS."

/-- Four checked links from imported source laws to their local consequences. -/
def epistemicTierSynkatabasisTransfers : List ConstraintTransfer :=
  [ etsTransfer "COMPOSITION" .informationalQuantumSubstrate .r2_causalRole
      ``composeBridgeTier_eq_min ``anchor_bridge_meet_embedding .shapes
      ["Inflating a chain above its weakest anchor"]
      "Anchor meet embeds into the existing bridge chain order."
      "Held-out forecasts have a separate bridge warrant." "Three formal anchor tiers."
  , etsTransfer "COVERAGE" .informationalQuantumSubstrate .r2_causalRole
      ``abakuks2012_synoptic_conditional_dependence_and_manski ``qumran_coverage_tipping_point .prices
      ["Preserving a sub-half width under arbitrary inventory expansion"]
      "Thirty additional unclassified manuscripts exhaust the margin to one half."
      "Future classification may also change the reviewed count." "Fixed 121 classified, upper census endpoint."
  , etsTransfer "LITERAL_WALL" .r7_consciousWelfare .r8_moralObligation
      ``hardTextTensionCatalog_preserves_symmetric_revisions
      ``hard_text_synkatabasis_wall_forces_lever2_or_lever3 .forbids
      ["An unrevised literal directive at or above ambient harm with N held fixed"]
      "At least one interpretive decision must change for normative coherence."
      "Which revision the historical evidence supports." "Standing-N rows with a strict initial drop."
  , etsTransfer "SAMUEL" .r8_moralObligation .r9_ultimateTelos
      ``hardTextTensionCatalog_preserves_symmetric_revisions ``samuel_board_and_both_models .leavesOpen
      ["Selecting a unique revision from harm order alone"]
      "The registered 1 Samuel dossier stays in tension and both one-lever models exist."
      "Genre reassessment and recorded perspective remain available for evaluation."
      "PHIL.HTQ.014 with the norm held fixed." ]

theorem epistemicTierSynkatabasisTransfers_verified :
    ConstraintTransfer.CatalogOk "XFER.W20ETS." 4 epistemicTierSynkatabasisTransfers :=
  ConstraintTransfer.catalogOk_of_bool (by decide +kernel)

/-- Monomorphic summary of the semantic, order-theoretic, and board results. -/
theorem epistemic_tier_separation_and_synkatabasis_boundary_master :
    (type_of% @data_bound_iff_no_parameter_flip.{0,0}) ∧
    (type_of% @pure_invariance_of_one_witness.{0,0}) ∧
    (type_of% @unique_tier_of_satisfiable_claim.{0,0}) ∧
    (type_of% @qumran_coverage_tipping_point) ∧
    (type_of% @toy_equilibrium_phase) ∧
    (type_of% @three_tier_semantic_perturbation_separation.{0,0}) ∧
    (type_of% @anchor_meet_laws) ∧
    (type_of% @anchor_bridge_meet_embedding) ∧
    (type_of% @chain_anchor_boundaries) ∧
    (type_of% @conjunction_sensitivity_iff.{0,0}) ∧
    (type_of% @conjunction_of_pure_and_param_sensitive_is_param_sensitive.{0,0}) ∧
    (type_of% @trajectory_tail_bounds) ∧
    (type_of% @reachable_harm_iff) ∧
    (type_of% @synkatabasis_impossible_for_literal_maximal_harm) ∧
    (type_of% @synkatabasis_resolves_regulated_concessions) ∧
    (type_of% @three_regulated_concession_models) ∧
    (type_of% @directive_coherence_iff) ∧
    (type_of% @coherent_reading_at_wall) ∧
    (type_of% @hard_text_synkatabasis_wall_forces_lever2_or_lever3) ∧
    (type_of% @independent_single_lever_models) ∧
    (type_of% @samuel_board_and_both_models) ∧
    (type_of% @epistemicTierSynkatabasisTransfers_verified) ∧
    (∀ {c b : ℚ} {k : ℕ} (p : PedagogicalTrajectory c b k),
      p.harm 0 = b ∧ p.harm (Fin.last (k + 1)) = c ∧
      (∀ i : Fin (k + 1), p.harm i.succ ≤ p.harm i.castSucc) ∧ p.harm 1 < p.harm 0) ∧
    (type_of% @FormalAnchorTier.ofNat_ctorIdx) ∧
    (type_of% @RegulatedConcession.ofNat_ctorIdx) :=
  ⟨@data_bound_iff_no_parameter_flip.{0,0},
   @pure_invariance_of_one_witness.{0,0},
   @unique_tier_of_satisfiable_claim.{0,0},
   @qumran_coverage_tipping_point,
   @toy_equilibrium_phase,
   @three_tier_semantic_perturbation_separation.{0,0},
   @anchor_meet_laws,
   @anchor_bridge_meet_embedding,
   @chain_anchor_boundaries,
   @conjunction_sensitivity_iff.{0,0},
   @conjunction_of_pure_and_param_sensitive_is_param_sensitive.{0,0},
   @trajectory_tail_bounds,
   @reachable_harm_iff,
   @synkatabasis_impossible_for_literal_maximal_harm,
   @synkatabasis_resolves_regulated_concessions,
   @three_regulated_concession_models,
   @directive_coherence_iff,
   @coherent_reading_at_wall,
   @hard_text_synkatabasis_wall_forces_lever2_or_lever3,
   @independent_single_lever_models,
   @samuel_board_and_both_models,
   @epistemicTierSynkatabasisTransfers_verified,
   fun p => ⟨p.start, p.finish, p.descent, p.firstDrop⟩,
   @FormalAnchorTier.ofNat_ctorIdx,
   @RegulatedConcession.ofNat_ctorIdx⟩

#ddf_witness epistemic_tier_separation_and_synkatabasis_boundary_master :
    coverageClaim 29 0 ∧ ¬ coverageClaim 30 0 ∧
    positiveEquilibrium 0 2 ∧ ¬ positiveEquilibrium 0 0 ∧
    OccursAfterStart 0 4 3 ∧ ¬ OccursAfterStart 0 4 4 ∧
    ¬ OccursAfterStart 0 4 5 ∧ SingleLeverModels 0 4 5 := by
  obtain ⟨_, _, _, coverage, phase, _⟩ := epistemic_tier_separation_and_synkatabasis_boundary_master
  exact ⟨(coverage.2.2 29).mpr (by decide),
    fun h => (Nat.lt_irrefl 30) ((coverage.2.2 30).mp h),
    ((phase 2).2 0).mpr (by decide),
    fun h => (by decide : ¬ 1 < (0 : Fin 3).val) (((phase 0).2 0).mp h),
    (reachable_harm_iff 0 4 3).mpr ⟨by decide, by decide⟩,
    synkatabasis_impossible_for_literal_maximal_harm le_rfl,
    synkatabasis_impossible_for_literal_maximal_harm (by decide),
    independent_single_lever_models (by decide) (by decide)⟩

open DDF.Meta.KernelHygieneAndVacuityAudit in
#ddf_audit_frontier_module {
  label := "Epistemic tier separation and synkatabasis boundary"
  master := some ``epistemic_tier_separation_and_synkatabasis_boundary_master
  requireMasterWitness := true
  requireMasterCoversPublic := true
  auditNonVacuous := true
  auditPrivateTheorems := true
  checkAllLocalStructures := true
  transfers := AuditTransfer.ofList epistemicTierSynkatabasisTransfers
  bridgeIdPrefix := "XFER.W20ETS."
  requireImportedSources := true
  requireAllFourKinds := true
  requireUniqueTargets := true
  expectedTransferCount := some 4
  reachabilityMode := .transitiveLocalThmPruned
}

end DDF.UnifiedReality.HingesAndCalibration.EpistemicTierSeparationAndSynkatabasisBoundary
