import Duper
import DDF.Rivals
import DDF.Meta
import Lean.Util.CollectAxioms

/-!
# Consequence tests for twenty rival models

Comparisons below specify the common observable: an enacted history, a
machine output, a vector of payoffs, or a dated event of restoration.
The witnesses distinguish agreement on those data from stronger claims
about counterfactuals, bearers, selection, and the time of settlement.
-/

namespace DDF.FormalTests.DuperTwentyRivalsSuite

open DDF.Rivals DDF.Meta
open DDF.Reality.DisputeResolutionEngine
open scoped BigOperators NNReal

section Creation
open MolinismAndMiddleKnowledge PanentheismAndCosmicMind ModalCollapseMasterTaxonomy
open DDF.Reality.GroundAndContingency (CreativeAgency CreativeFreedom)

/-- All decrees test exactly the on-path response pairs, even when each
table also supplies responses to unrealized first acts. -/
theorem enactment_equivalent_iff_trace {C A B : Type*} (t u : CCF C A B) :
    (∀ d w, Enacts t d w ↔ Enacts u d w) ↔ t.trace = u.trace := by
  constructor
  · intro indistinguishable
    funext c
    let w := actualize t (some c)
    have enacted : Enacts t (some c) w := (enacts_iff_actualize ..).2 rfl
    have same : actualize u (some c) = w := by
      duper [enacted, indistinguishable (some c) w, enacts_iff_actualize u (some c) w]
    exact (congrArg Prod.snd (Option.some.inj same)).symm
  · intro same d w
    have outcomes : actualize t d = actualize u d := by
      cases d <;> simp [actualize, same]
    duper [outcomes, enacts_iff_actualize t d w, enacts_iff_actualize u d w]

/-- One table copies the first act and the other always answers false.
They disagree on a specified counterfactual despite identical enactments. -/
theorem unchosen_reply_escapes_every_decree :
    ∃ t u : CCF Unit Bool Bool, (∀ d w, Enacts t d w ↔ Enacts u d w) ∧
      MiddleKnowledge t (.second () true true) ∧ ¬ MiddleKnowledge u (.second () true true) := by
  let t : CCF Unit Bool Bool := ⟨fun _ => false, fun _ a => a⟩
  let u : CCF Unit Bool Bool := ⟨fun _ => false, fun _ _ => false⟩
  refine ⟨t, u, ?_, rfl, Bool.false_ne_true⟩
  have same : t.trace = u.trace := rfl
  duper [same, enactment_equivalent_iff_trace t u]

/-- When all accessible worlds are perfect divine lives, the panentheist's
essential cosmos and level two have the same fitting-menu test. -/
theorem essential_cosmos_iff_level_two {W G : Type*} (A : CreativeAgency W G)
    (divine : Set W) (w : W) (menu : Option G → Prop)
    (freedom : CreativeFreedom A w menu) (perfect : w ∈ A.frame.box A.perfect)
    (lives : w ∈ A.frame.box divine) :
    EssentialCosmos A divine w ↔ (ofCreativeAgency A).L2 w := by
  duper [essential_iff_refraining_unfitting A divine w freedom perfect lives,
    l2_iff_refraining_unfitting A w menu freedom perfect]

/-- Refraining belongs to every fixed middle table's feasible menu. Neither
the essential cosmos nor level two holds, at any decree of that agency. -/
theorem molinist_menu_allows_no_creation {C A B : Type*} (t : CCF C A B) (d : Option C) :
    ¬ EssentialCosmos (agency t) Set.univ d ∧ ¬ (ofCreativeAgency (agency t)).L2 d := by
  have freedom := (creativeFreedom_iff_feasible t d (Feasible t)).2 (fun _ => Iff.rfl)
  have perfect : d ∈ (agency t).frame.box (agency t).perfect := fun _ _ => trivial
  have lives : d ∈ (agency t).frame.box Set.univ := fun _ _ => trivial
  have refrain : Feasible t none := trivial
  duper [essential_cosmos_iff_level_two (agency t) Set.univ d (Feasible t) freedom perfect lives,
    l2_iff_refraining_unfitting (agency t) d (Feasible t) freedom perfect, refrain]

open ClassicalThomisticSimplicity ClassicalThomisticSimplicity.Models

/-- A simple agency creates at both Boolean worlds. No creature occurs in
both, so necessary creation is strictly weaker than roster collapse. -/
theorem thomistic_variable_gift (w : Bool) :
    let A := mixedAgency (some : Bool → Option Bool)
    DivineSimplicity A ∧ (ofAgency A).L2 w ∧ ¬ (ofAgency A).L3 w ∧
      ¬ ∃ c, Necessary (fun v => A.created v c) := by
  let A := mixedAgency (some : Bool → Option Bool)
  obtain ⟨inhabited, varies, escapes⟩ := necessary_some_without_necessary_particular
  have levelTwo : (ofAgency A).L2 w := fun v _ => inhabited v
  have simple := mixed_simple (some : Bool → Option Bool)
  change DivineSimplicity A ∧ _ ∧ _ ∧ _
  duper [simple, levelTwo, varies, escapes, l3_iff_agency_collapse A w]

open IslamicClassicalKalamAndTawhid

/-- With an effective sovereign already present, the independent-wills
premise is equivalent to uniqueness. This also covers an empty world type. -/
theorem effective_independence_iff_unique {W E : Type*} (D : Decrees W E)
    (effective : Effective D) {g : E} (present : g ∈ D.sovereign) :
    IndependentWills D ↔ D.sovereign = {g} := by
  constructor
  · exact fun independent => unique_sovereign effective independent present
  · intro single a ha b hb different
    have ha' : a = g := Set.mem_singleton_iff.mp (single ▸ ha : a ∈ ({g} : Set E))
    have hb' : b = g := Set.mem_singleton_iff.mp (single ▸ hb : b ∈ ({g} : Set E))
    duper [ha', hb', different]

/-- The creator exists at both worlds in the kalam model. At the accessible
world without a cosmos the same creator effectively refrains. -/
theorem tawhid_without_essential_cosmos :
    let divine := {w | exampleCosmos.ground.existsAt w Being.creator}
    Tawhid exampleCosmos exampleDecrees 0 Being.creator ∧
      FreeToRefrain exampleAgency divine true ∧ ¬ EssentialCosmos exampleAgency divine true := by
  let divine := {w | exampleCosmos.ground.existsAt w Being.creator}
  have refrain : FreeToRefrain exampleAgency divine true :=
    ⟨false, trivial, Or.inl rfl, rfl, rfl⟩
  have unity := one_creator_vindicates_a_contingent_envoy.1
  duper [unity, refrain, essential_excludes_free_refraining exampleAgency divine true]

end Creation

section Observation
open ReductivePhysicalism NonDualismAndAnatta SimulationAndComputationalism

/-- A quantity supervenes on the physical record precisely when every
equality test for that quantity can be answered from the record. -/
theorem supervenience_iff_readable_levels {W M Q : Type*} (micro : W → M) (q : W → Q) :
    SupervenienceOnMicrophysics micro q ↔ ∀ k, Readable micro (fun w => q w = k) := by
  constructor
  · intro determined k
    apply (readable_iff ..).2
    intro x y same
    duper [determined x y same]
  · intro levels x y same
    have test := (readable_iff ..).1 (levels (q x)) x y same
    duper [test]

/-- For a simulation these yes/no tests suffice for one unique, total guest
law. The implementation supplies a host realization of every guest state. -/
theorem guest_law_iff_readable_levels {S H I O Q : Type*}
    {g : Machine S I O} {h : Machine H I O} (a : Implementation g h) (value : H → Q) :
    (∃! law : S → Q, ∀ x, law (a.decode x) = value x) ↔
      ∀ k, Readable a.decode (fun x => value x = k) := by
  constructor
  · rintro ⟨law, explains, _⟩ k
    refine ⟨fun s => law s = k, fun x => ?_⟩
    duper [explains x]
  · intro levels
    exact (bridge_law_iff a value).2 ((supervenience_iff_readable_levels a.decode value).2 levels)

/-- Reading the final output of either faithful copy cannot identify the
left endpoint, even after an arbitrarily long common input word. -/
theorem copy_endpoint_unreadable {S I O : Type*} (m : Machine S I O) (s : S) (word : List I) :
    ¬ Readable (copies m).read (fun x => x = (copies m).run (false, s) word) := by
  let left := (copies m).run (false, s) word
  let right := (copies m).run (true, s) word
  obtain ⟨distinct, _, equalOutput⟩ := faithful_fork m s word
  intro readable
  have test := (readable_iff ..).1 readable left right equalOutput
  change (left = left ↔ right = left) at test
  have apart : left ≠ right := distinct
  duper [test, apart]

open StoicVirtueAndDeterminism

/-- Even at a fixed virtuous faculty, an intrinsic score cannot answer
whether the stock of a specified external good is positive. -/
theorem stoic_value_hides_positive_stock {P : Type*} (city : Cosmopolis P)
    (value : Situation P → ℝ) (ethic : SoleIntrinsicGood city value) (p : P) :
    ¬ Readable value (fun x => 0 < x.preferredIndifferents p) := by
  let empty : Situation P := ⟨rightAssent, fun _ => 0⟩
  let supplied : Situation P := ⟨rightAssent, fun _ => 1⟩
  have same := (dichotomy_of_control city ethic).1 empty supplied rfl
  intro readable
  have test := (readable_iff ..).1 readable empty supplied same
  change ((0 : ℝ) < 0 ↔ 0 < (1 : ℝ)) at test
  duper [test, (lt_irrefl (0 : ℝ)), (zero_lt_one : (0 : ℝ) < 1)]

end Observation

section Selection
open AxiarchicImpersonalism WorldviewParetoFrontier
open WorldviewParetoFrontier.Countermodels

/-- A frontier point can be selected against each challenger by some
positive weights. The choice of weights may depend on the challenger. -/
theorem pareto_iff_pairwise_selection {A I : Type*} [Fintype I] (E : WorldviewEval A I) (a : A) :
    E.IsParetoOptimal a ↔ ∀ b, ∃ w, PositiveWeights w ∧
      AxiarchicPrinciple (fun x => x = a ∨ x = b) (E.total w) a := by
  classical
  have pairwise (w : I → ℚ) (b : A) :
      AxiarchicPrinciple (fun x => x = a ∨ x = b) (E.total w) a ↔ E.total w b ≤ E.total w a := by
    unfold AxiarchicPrinciple
    duper [le_refl (E.total w a)]
  constructor
  · intro frontier b
    have escape := mt (E.strictlyDominates_iff_forall_total_lt b a).2 (frontier b)
    push Not at escape
    obtain ⟨w, positive, comparison⟩ := escape
    exact ⟨w, positive, (pairwise w b).2 comparison⟩
  · intro selections b dominance
    obtain ⟨w, positive, selected⟩ := selections b
    have strict := E.total_lt_of_strictlyDominates positive dominance
    duper [not_le_of_gt strict, (pairwise w b).1 selected]

/-- The middle point of the explicit table (3,0), (1,1), (0,3) separates
pairwise selection from selection under a single positive weighting. -/
theorem pairwise_weights_have_no_common_selector :
    (∀ b, ∃ w, PositiveWeights w ∧
      AxiarchicPrinciple (fun x : Fin 3 => x = 1 ∨ x = b) (unsupported.total w) 1) ∧
    ¬ ∃ w, PositiveWeights w ∧ AxiarchicPrinciple (fun _ => True) (unsupported.total w) 1 := by
  obtain ⟨frontier, unsupportedAt⟩ := pareto_without_positive_support
  refine ⟨(pareto_iff_pairwise_selection unsupported 1).1 frontier, ?_⟩
  rintro ⟨w, positive, selected⟩
  have maximum : unsupported.Maximizes w 1 := fun b => selected.2 b trivial
  duper [maximum, unsupportedAt w positive]

open RawlsianContractualismAndScanlon TotalUtilitarianismAndLongtermism

/-- With arbitrarily large total gains, adopting can be the unique
utilitarian choice while keeping is the sole complaint-free alternative. -/
theorem unbounded_conflict_of_choice_rules (target : ℝ) :
    ∃ n : ℕ, let offer := sacrifice (B := Fin n) 1 2
      let safe : Option (Fin n) → ℝ := fun _ => 0
      target < total offer ∧ (∀ b, BinaryChoice (total safe) (total offer) b ↔ b = true) ∧
        NoReasonableComplaint Set.univ safe offer ∧ ¬ NoReasonableComplaint Set.univ offer safe := by
  obtain ⟨n, gain, _, keep, reject⟩ := unbounded_aggregate_premium (max target 0)
  let offer := sacrifice (B := Fin n) 1 2
  let safe : Option (Fin n) → ℝ := fun _ => 0
  change max target 0 < total offer at gain
  have exceeds := lt_of_le_of_lt (le_max_left target 0) gain
  have zero : total safe = 0 := by simp [total, safe]
  have strict : total safe < total offer := zero ▸ lt_of_le_of_lt (le_max_right target 0) gain
  refine ⟨n, exceeds, ?_, keep, reject⟩
  duper [unique_adoption_iff (total safe) (total offer), strict]

open KantianDeontologyAndMoralPostulates

/-- Respect for a protected set entails respect throughout a care network's
first extension exactly when the set covers the agents and their dependents. -/
theorem humanity_entails_care_iff {P : Type*} (protectedSet active : Set P) (care : P → P → Prop) :
    (∀ a : Act P, Humanity protectedSet a → Humanity (careStanding active care) a) ↔
      active ⊆ protectedSet ∧ ∀ q ∈ active, ∀ p, care q p → p ∈ protectedSet := by
  have coverage := careStanding_least active protectedSet care
  constructor
  · intro respects
    exact coverage.1 ((respect_entails_iff_subset protectedSet (careStanding active care)).1 respects)
  · intro covered a human p standing
    have protectedPerson := coverage.2 covered standing
    duper [protectedPerson, human p]

end Selection

section Futures
open OpenAndProcessTheism

/-- For ordinary persuasive aid, separate guarantees on two classes of
futures combine into one policy on their union. -/
theorem ordinary_guarantee_on_union {I : Type*} (injured : Set I) (left right : Future I → Prop) :
    CanGuarantee (finalActs false false) (Triumph injured) (fun w => left w ∨ right w) ↔
      CanGuarantee (finalActs false false) (Triumph injured) left ∧
      CanGuarantee (finalActs false false) (Triumph injured) right := by
  rw [ordinary_guarantee_iff_hospitable, ordinary_guarantee_iff_hospitable,
    ordinary_guarantee_iff_hospitable]
  constructor
  · intro both
    exact ⟨fun w hw => both w (.inl hw), fun w hw => both w (.inr hw)⟩
  · rintro ⟨hl, hr⟩ w hw
    duper [hw, hl w, hr w] {preprocessing := no_preprocessing}

open NaturalisticMoralRealism

/-- The closed continuation and all possible continuations give the same
unconditional guarantee exactly when nobody has an outstanding claim. -/
theorem all_continuations_complete_iff {P : Type*} {f : Circumstances P}
    (m : Realism f) (h : Record P) :
    (∀ (E : Type) (k : Continuation P E), RedressComplete m h k) ↔ ¬ ∃ v, Outstanding m h v := by
  constructor
  · intro guaranteed ⟨v, claim⟩
    duper [guaranteed Empty (closedHistory P), (closed_history_gap claim).2]
  · intro settled E k
    apply (complete_iff_shortfalls_delivered m h k).2
    duper [settled]

open ExistentialismAndAbsurdism
open DDF.Reality.GoodPrivationAndSuffering (IndividualRedress)

/-- Any review after the recipient's last opportunity decides whether
redress ever occurred, including at a date before that review. -/
theorem late_review_decides_ever_repaired {I : Type*} (h : MortalHistory I) (s : I)
    (n : ℕ) (late : h.closes s ≤ n) :
    IndividualRedress (h.review n) s ↔ ∃ k, IndividualRedress (h.review k) s := by
  have balance := h.received_at_close s late
  have never := h.permanently_unredressed_iff s
  have atReview := h.redress_iff_loss_covered s n
  have short := not_le (α := ℝ) (a := (h.review 0).loss s) (b := h.received s (h.closes s))
  duper [balance, never, atReview, short]

open TheravadaKarmaAndRebirth (Training Nibbana CommunionTelos PeaceFrom
  eternal_communion_possible_iff nibbana_iff_training)

/-- A permanently reciprocal, peaceful history at one starting date gives
one at every starting date. Its exact conditions concern training and cost. -/
theorem reciprocal_peace_at_every_date (cost : ℝ≥0) (q : Training)
    (work : List TheravadaKarmaAndRebirth.Practice) :
    (∀ start, ∃ h, CommunionTelos h start ∧ PeaceFrom cost h start (q.train work)) ↔
      Nibbana (q.train work) ∧ cost = 0 := by
  have criterion := eternal_communion_possible_iff cost q work
  have trained := nibbana_iff_training q work
  constructor
  · intro all
    duper [all 0, criterion 0, trained]
  · intro ready start
    apply (criterion start).2
    duper [ready, trained] {preprocessing := no_preprocessing}

end Futures

section Evidence
open CognitiveDebunkingOfReligion MeasureTheory

/-- If a report has a neutral marginal factor, updating on it after another
observation is adverse exactly when the joint factor is below the first
observation's factor. Both conditional likelihoods are defined. -/
theorem marginally_neutral_report_can_undercut {Ω : Type*} [MeasurableSpace Ω]
    (t f : Measure Ω) [IsProbabilityMeasure t] [IsProbabilityMeasure f]
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) {a j : ℝ} (positive : 0 < a)
    (first : (eventChannel t f A hA).HasFactor a) (report : (eventChannel t f B hB).HasFactor 1)
    (joint : (eventChannel t f (A ∩ B) (hA.inter hB)).HasFactor j) :
    ∃ (ht : 0 < t.real A) (hf : 0 < f.real A),
      (eventChannel t f B hB).TruthInsensitive ∧
      let c := conditionalChannel t f hA ht hf B hB
      ∃ _hs : c.Supported, (c.hit.val < c.falseAlarm.val ↔ j < a) := by
  obtain ⟨ht, hf, hs, factor⟩ := incremental_factor_of_joint t f hA hB positive first joint
  obtain ⟨support, one⟩ := report
  refine ⟨ht, hf, (genuine_debunking _ support).1 one, hs, ?_⟩
  have threshold : j / a < 1 ↔ j < a := by rw [div_lt_iff₀ positive, one_mul]
  duper [factor, threshold, adverse_evidence_iff _ hs]

/-- Reverse the two laws of the finite correlated-coins experiment. Each
single heads report has factor one, but the second heads report becomes
adverse once the first heads report is known. -/
theorem two_neutral_reports_with_adverse_update :
    let A : Set (Bool × Bool) := {true} ×ˢ Set.univ
    let B : Set (Bool × Bool) := Set.univ ×ˢ {true}
    ∃ t f : ProbabilityMeasure (Bool × Bool),
      (eventChannel t f A).HasFactor 1 ∧ (eventChannel t f B).HasFactor 1 ∧
      ∃ (ht : 0 < (t : Measure _).real A) (hf : 0 < (f : Measure _).real A),
        let c := conditionalChannel t f .of_discrete ht hf B
        c.hit.val < c.falseAlarm.val := by
  let A : Set (Bool × Bool) := {true} ×ˢ Set.univ
  let B : Set (Bool × Bool) := Set.univ ×ˢ {true}
  obtain ⟨t, f, hA, hB, hAB⟩ := neutral_marginals_informative_pair
  have swap (s : Set (Bool × Bool)) {k : ℝ} (hk : 0 < k) (h : (eventChannel t f s).HasFactor k) :
      (eventChannel f t s).HasFactor k⁻¹ := by
    obtain ⟨den, eqn⟩ := (hasFactor_iff _ _).1 h
    change 0 < (f : Measure _).real s at den
    change (t : Measure _).real s = k * (f : Measure _).real s at eqn
    apply (hasFactor_iff _ _).2
    change 0 < (t : Measure _).real s ∧ (f : Measure _).real s = k⁻¹ * (t : Measure _).real s
    constructor
    · duper [eqn, mul_pos hk den]
    · rw [eqn, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
  have first : (eventChannel f t A).HasFactor 1 := by simpa using swap A one_pos hA
  have report : (eventChannel f t B).HasFactor 1 := by simpa using swap B one_pos hB
  have joint := swap (A ∩ B) (by norm_num : (0 : ℝ) < 2) hAB
  obtain ⟨ht, hf, _, _, comparison⟩ :=
    marginally_neutral_report_can_undercut f t (A := A) (B := B)
      .of_discrete .of_discrete (a := 1) (j := (2 : ℝ)⁻¹) one_pos first report joint
  refine ⟨f, t, first, report, ht, hf, ?_⟩
  exact comparison.2 (by norm_num)

end Evidence

section Finality
open ConditionalImmortalitySteelman

/-- Failure of universal restoration is witnessed by a particular permanent
loss. The dichotomy uses the two decisive replies in the conditional rule. -/
theorem restoration_fails_iff_someone_lost {P : Type*} (f : Facts P) (w : History P) :
    ¬ UniversalRestoration f conditional w ↔ ∃ p, PermanentLoss f conditional w p := by
  have opposed (p : P) : (w p).decisive = .refuse ↔ (w p).decisive ≠ .accept := by
    cases (w p).decisive <;> decide
  simp only [restoration_iff_universal_assent, not_forall, permanent_loss_iff]
  apply exists_congr
  intro p
  duper [opposed p] {preprocessing := no_preprocessing}

open UniversalReconciliationSteelman

/-- A date starts an unbroken tail of free communion on the pilgrimage
exactly when it exceeds or meets the sum of healing time and response delay. -/
theorem pilgrimage_settlement_time (depth delay start : ℕ) :
    (∀ t ≥ start, FreeCommunionAt (pilgrimage depth delay) byConsent t) ↔ depth + delay ≤ start := by
  obtain ⟨_, _, _, _, dates⟩ := pilgrimage_witness depth delay
  constructor
  · intro tail
    duper [dates start, tail start le_rfl]
  · intro settled t later
    duper [dates t, Nat.le_trans settled later]

/-- On the restorative background the final-choice hinge is exact: the
pilgrimage settles and the perpetually deliberating will supplies a refusal. -/
theorem consent_has_witnessed_final_choice_hinge :
    ExactHinge Background (fun w => FreelyReconciled w byConsent) NoClearEyedFinalChoiceOfEvil := by
  have criterion (w : FiniteRationalWill) (hw : Background w) :
      FreelyReconciled w byConsent ↔ NoClearEyedFinalChoiceOfEvil w :=
    freelyReconciled_iff_noClearEyedFinalChoice (eventually_lucid hw.attraction hw.grace hw.judgment)
      hw.fidelity reception_by_consent.1 reception_by_consent.2
  obtain ⟨_, background, _, _, _, refuses, _⟩ := always_deliberating_countermodel
  let pilgrim := pilgrimage 1 2
  have yes := pilgrimage_hinge 1 2
  have admissible : Background pilgrim := pilgrimage_background 1 2
  apply exactHinge_iff.mpr
  refine ⟨⟨⟨pilgrim, admissible, ?_⟩,
    ⟨libertarianLife alwaysDeliberating, background, refuses byConsent⟩⟩, ?_⟩
  · duper [criterion pilgrim admissible, yes]
  · intro w hw
    duper [criterion w hw]

open AugustinianReformedECT

/-- When a shared life records precisely free communion as restoration and
persists at every date, the Augustinian good end has the universalist hinge. -/
theorem restorative_good_end_iff_final_choice (l : Life) (w : FiniteRationalWill)
    (background : Background w) (sustained : ∀ t, l.sustained t)
    (record : ∀ t, l.restored t ↔ FreeCommunionAt w byConsent t) :
    RestorativeGoodEnd l ↔ NoClearEyedFinalChoiceOfEvil w := by
  have aligned : SecureRestoration l ↔ FreelyReconciled w byConsent := by
    simp only [SecureRestoration, FreelyReconciled, sustained, true_and, record]
  have hinge := (exactHinge_iff.mp consent_has_witnessed_final_choice_hinge).2 w background
  duper [good_end_under_unending_sustenance sustained, aligned, hinge]
    {preprocessing := no_preprocessing}

/-- Even the one-way bridge from free communion to restoration at a date
excludes the final-choice hinge for an embodied life under perpetual punishment. -/
theorem unending_punishment_excludes_hinge (l : Life) (w : FiniteRationalWill)
    (embodied : Embodiment l) (punished : ECT l) (background : Background w)
    (received : ∀ t, FreeCommunionAt w byConsent t → l.restored t) :
    ¬ NoClearEyedFinalChoiceOfEvil w := by
  intro hinge
  have settled := ((exactHinge_iff.mp consent_has_witnessed_final_choice_hinge).2 w background).1 hinge
  obtain ⟨t, after⟩ := settled
  have released := embodied.released t (received t (after t le_rfl))
  duper [released, (punished t).2.2, Bool.false_ne_true]

end Finality

section Safeguards
open SafeguardingFormalVerificationSuite CompleteDisputeDecisionCatalog

/-- Every assignment of the twelve invariants is realized by a single
protocol assembled from the reference and faulty policies. -/
theorem all_safeguard_profiles_realized :
    RealizesAll (fun _ : SafeguardingProtocol => True) (fun i p => Invariant p i) := by
  intro bits
  let checks := Finset.univ.filter fun i => bits i = true
  refine ⟨protocolFor checks, trivial, fun i => ?_⟩
  have kept : i ∈ checks ↔ bits i = true := by simp [checks]
  duper [protocolFor_exact checks i, kept]

/-- Fix any eleven outcomes, including failures. Two protocols still
disagree on the twelfth while matching all of the fixed outcomes. -/
theorem remaining_check_underdetermined (i : Fin 12) (bits : Fin 12 → Bool) :
    UnderdeterminedBy (fun p => ∀ j, j ≠ i → (Invariant p j ↔ bits j = true))
      (fun p => Invariant p i) := by
  obtain ⟨⟨yes, hy⟩, ⟨no, hn⟩⟩ := all_safeguard_profiles_realized.underdetermined_fiber i bits
  exact ⟨⟨yes, by duper [hy]⟩, ⟨no, by duper [hn]⟩⟩

/-- Among protocols that pass a checklist, one test decides full compliance
with witnesses on both sides precisely when the checklist omits only that test. -/
theorem last_check_is_exact_iff (checks : Finset (Fin 12)) (i : Fin 12) :
    ExactHinge (fun p => ∀ j ∈ checks, Invariant p j) AllTwelve (fun p => Invariant p i) ↔
      checks = Finset.univ.erase i := by
  constructor
  · intro exactness
    obtain ⟨⟨_, ⟨fails, passed, incomplete⟩⟩, decides⟩ := exactHinge_iff.mp exactness
    have missing : i ∉ checks := fun hi => incomplete ((decides fails passed).1 (passed i hi))
    have covers (j : Fin 12) (other : j ≠ i) : j ∈ checks := by
      by_contra absent
      let p := countermodel j
      have legal (k : Fin 12) (hk : k ∈ checks) : Invariant p k :=
        (countermodel_exact j k).2 (fun eq => absent (eq ▸ hk))
      have complete := (decides p legal).1 ((countermodel_exact j i).2 other.symm)
      exact (countermodel_exact j j).1 (complete j) rfl
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    duper [missing, covers j]
  · rintro rfl
    have legal (j : Fin 12) (hj : j ∈ Finset.univ.erase i) : Invariant (countermodel i) j :=
      (countermodel_exact i j).2 (Finset.mem_erase.mp hj).1
    have fails : ¬ AllTwelve (countermodel i) :=
      fun all => (countermodel_exact i i).1 (all i) rfl
    apply exactHinge_iff.mpr
    refine ⟨⟨⟨referenceProtocol, fun j _ => reference_satisfies_all j, reference_satisfies_all⟩,
      ⟨countermodel i, legal, fails⟩⟩, ?_⟩
    intro p passed
    constructor
    · intro last j
      by_cases same : j = i
      · duper [same, last]
      · exact passed j (Finset.mem_erase.mpr ⟨same, Finset.mem_univ _⟩)
    · intro all
      exact all i

end Safeguards

/- Check every public theorem, including the foundations of its imported lemmas. -/
run_cmd do
  let suite := `DDF.FormalTests.DuperTwentyRivalsSuite
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  for (name, info) in (← Lean.getEnv).constants.map₂.toList do
    if name.getPrefix == suite && info matches .thmInfo _ then
      count := count + 1
      for dep in ← Lean.collectAxioms name do
        unless allowed.contains dep do
          throwError "{name} depends on {dep}"
  unless count ≥ 20 do
    throwError "Expected at least 20 suite theorems, found {count}"
  Lean.logInfo m!"Checked foundational dependencies of {count} suite theorems."

end DDF.FormalTests.DuperTwentyRivalsSuite
