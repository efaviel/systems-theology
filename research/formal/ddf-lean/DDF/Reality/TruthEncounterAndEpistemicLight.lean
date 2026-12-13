import DDF.Foundations.InformationAndCoding
import DDF.Foundations.ProbabilityAndBayesianInference
import Mathlib.CategoryTheory.Category.Preorder

/-!
# Truth, encounter, and epistemic light

A claim denotes the worlds in which it holds. Public presentations, personal access to
testimony, and responses to a good supply three different kinds of data. A final model
compares evidence policies against observed outcomes using binary squared loss.
-/

namespace DDF.Reality.TruthEncounterAndEpistemicLight

open DDF.Foundations
export DDF.Foundations.InformationAndCoding (brierLoss brier_excess)

universe u v

/-- Truth at the actual world, for an interpretation of the claim held fixed. -/
def ObjectiveTruth {World : Type u} (actual : World) (claim : Set World) : Prop :=
  actual ∈ claim

inductive SurrogateSignal where
  | SocialConsensus | AestheticForce | EmotionalIntensity | InternalCoherence
  | InstitutionalConfidence
  deriving DecidableEq, Repr

/-- A three-member panel, two intensity scales, a background theory represented by its
models, and an institutional endorsement. The scales use a declared salience threshold. -/
structure PublicPresentation (World : Type u) where
  claim : Set World
  votes : Fin 3 → Bool
  aestheticRating : ℕ
  emotionalRating : ℕ
  backgroundModels : Set World
  endorsement : Bool

def PublicPresentation.signal {World : Type u} (p : PublicPresentation World) :
    SurrogateSignal → Prop
  | .SocialConsensus => (p.votes 0 && p.votes 1) || (p.votes 0 && p.votes 2) ||
      (p.votes 1 && p.votes 2)
  | .AestheticForce => 1 < p.aestheticRating
  | .EmotionalIntensity => 1 < p.emotionalRating
  | .InternalCoherence => (p.claim ∩ p.backgroundModels).Nonempty
  | .InstitutionalConfidence => p.endorsement

private def presentationWith (s : SurrogateSignal → Bool) : PublicPresentation Bool where
  claim := {true}
  votes := fun i => if i = 2 then !s .SocialConsensus else s .SocialConsensus
  aestheticRating := if s .AestheticForce then 2 else 1
  emotionalRating := if s .EmotionalIntensity then 2 else 1
  backgroundModels := {s .InternalCoherence}
  endorsement := s .InstitutionalConfidence

private theorem presentationWith_signals (s : SurrogateSignal → Bool) (i : SurrogateSignal) :
    (presentationWith s).signal i ↔ s i = true := by
  cases i with
  | SocialConsensus => cases h : s .SocialConsensus <;> simp [PublicPresentation.signal, presentationWith, h]
  | AestheticForce => cases h : s .AestheticForce <;> simp [PublicPresentation.signal, presentationWith, h]
  | EmotionalIntensity => cases h : s .EmotionalIntensity <;> simp [PublicPresentation.signal, presentationWith, h]
  | InternalCoherence => cases h : s .InternalCoherence <;> simp [PublicPresentation.signal, presentationWith, h]
  | InstitutionalConfidence => rfl

/-- All 32 joint signal patterns occur with the same contingent claim, true in one world and
false in another. Even the background theory in the incoherent case has a model. -/
theorem every_signal_profile_straddles_truth (s : SurrogateSignal → Bool) :
    ∃ p : PublicPresentation Bool, (∀ i, p.signal i ↔ s i = true) ∧
      p.backgroundModels.Nonempty ∧ ObjectiveTruth true p.claim ∧ ¬ ObjectiveTruth false p.claim :=
  ⟨presentationWith s, presentationWith_signals s, ⟨s .InternalCoherence, rfl⟩,
    rfl, Bool.noConfusion⟩

/-- Each named signal and truth realize all four combinations. -/
theorem truth_independent_of_each_signal (i : SurrogateSignal) (truth signal : Bool) :
    ∃ (w : Bool) (p : PublicPresentation Bool),
      (ObjectiveTruth w p.claim ↔ truth = true) ∧ (p.signal i ↔ signal = true) :=
  ⟨truth, presentationWith (fun _ => signal), Iff.rfl, presentationWith_signals _ i⟩

theorem no_signal_classifier_decides_truth :
    ¬ ∃ classify : (SurrogateSignal → Prop) → Prop,
      ∀ (p : PublicPresentation Bool) (w : Bool), classify p.signal ↔ ObjectiveTruth w p.claim := by
  rintro ⟨classify, correct⟩
  obtain ⟨p, _, _, ht, hf⟩ := every_signal_profile_straddles_truth (fun _ => true)
  exact InformationAndCoding.no_readout_of_collision
    (observe := fun _ : Bool => p.signal) (target := fun w => ObjectiveTruth w p.claim)
    (x := true) (y := false) rfl (fun same => hf (same ▸ ht))
    ⟨classify, fun w => propext (correct p w)⟩

/-- A classifier on summaries exists exactly when truth is constant among cases
with the same summary. Extend the readout on the observed range by assigning
false to profiles outside that range. -/
theorem truth_recoverable_iff_constant_on_fibers {Case Profile : Type*}
    (summary : Case → Profile) (truth : Set Case) :
    (∃ decoded : Set Profile, truth = summary ⁻¹' decoded) ↔
      ∀ x y, summary x = summary y → (x ∈ truth ↔ y ∈ truth) := by
  constructor
  · rintro ⟨decoded, rfl⟩ x y same
    change summary x ∈ decoded ↔ summary y ∈ decoded
    rw [same]
  · intro constant
    obtain ⟨readout, decodes⟩ :=
      (InformationAndCoding.readout_exists_iff summary (fun x => x ∈ truth)).2
        (fun x y same => propext (constant x y same))
    refine ⟨{z | ∃ hz : z ∈ Set.range summary, readout ⟨z, hz⟩}, ?_⟩
    ext x
    exact ⟨fun hx => ⟨⟨x, rfl⟩, (decodes x).symm ▸ hx⟩,
      fun ⟨_, h⟩ => (decodes x) ▸ h⟩

/-- A truth-tracking panel is a genuine boundary case for consensus. -/
theorem consensus_of_accurate_votes {World : Type u} (p : PublicPresentation World) (w : World)
    (accurate : ∀ i, p.votes i = true ↔ ObjectiveTruth w p.claim) :
    p.signal .SocialConsensus ↔ ObjectiveTruth w p.claim := by
  by_cases h : ObjectiveTruth w p.claim
  · simp [PublicPresentation.signal, (accurate 0).mpr h, (accurate 1).mpr h, h]
  · have noVote (i) : p.votes i = false := by
      cases hv : p.votes i <;> simp_all
    simp [PublicPresentation.signal, noVote, h]

structure Tradition (World : Type u) where
  ultimate : Set World
  moralTeachings : Set (Set World)

def Tradition.soundAt {World : Type u} (t : Tradition World) (w : World) : Prop :=
  w ∈ t.ultimate ∧ ∀ m ∈ t.moralTeachings, w ∈ m

def SharedTrueInsight {World : Type u} (a b : Tradition World) (w : World) : Prop :=
  ∃ m ∈ a.moralTeachings ∩ b.moralTeachings, w ∈ m ∧ m ≠ Set.univ

theorem disjoint_ultimates_exclude_joint_soundness {World : Type u} {a b : Tradition World}
    (incompatible : Disjoint a.ultimate b.ultimate) (w : World) :
    ¬ (a.soundAt w ∧ b.soundAt w) := fun h =>
  Set.disjoint_left.mp incompatible h.1.1 h.2.1

private def moralConstraint : Set (Bool × Bool) := {w | w.2 = true}

private def traditionWith (u : Set (Bool × Bool)) : Tradition (Bool × Bool) :=
  ⟨u, {moralConstraint}⟩

private theorem shared_moral_constraint (a b : Set (Bool × Bool)) (x : Bool) :
    SharedTrueInsight (traditionWith a) (traditionWith b) (x, true) := by
  refine ⟨moralConstraint, ⟨rfl, rfl⟩, rfl, ?_⟩
  intro h
  have hw : (false, false) ∈ moralConstraint := h ▸ Set.mem_univ _
  cases hw

/-- The moral claim can fail in other worlds. Either rival can be fully sound in a
world satisfying it, while their ultimate assertions contradict at every world. -/
theorem shared_insight_with_contradictory_ultimates :
    ∃ a b : Tradition (Bool × Bool),
      b.ultimate = a.ultimateᶜ ∧
      (∀ x, SharedTrueInsight a b (x, true)) ∧
      a.soundAt (true, true) ∧ b.soundAt (false, true) ∧
      ∀ w, ¬ (a.soundAt w ∧ b.soundAt w) := by
  let u : Set (Bool × Bool) := {w | w.1 = true}
  refine ⟨traditionWith u, traditionWith uᶜ, rfl, shared_moral_constraint _ _, ?_, ?_,
    disjoint_ultimates_exclude_joint_soundness (Set.disjoint_left.mpr fun _ hu hnu => hnu hu)⟩
  · exact ⟨rfl, fun _ hm => (Set.mem_singleton_iff.mp hm) ▸ rfl⟩
  · exact ⟨Bool.noConfusion, fun _ hm => (Set.mem_singleton_iff.mp hm) ▸ rfl⟩

theorem different_ultimates_can_be_jointly_sound :
    ∃ (a b : Tradition (Bool × Bool)) (w : Bool × Bool),
      a.ultimate ≠ b.ultimate ∧ SharedTrueInsight a b w ∧ a.soundAt w ∧ b.soundAt w := by
  let u : Set (Bool × Bool) := {w | w.1 = true}
  refine ⟨traditionWith u, traditionWith moralConstraint, (true, true), ?_,
    shared_moral_constraint _ _ _, ?_, ?_⟩
  · intro h
    change u = moralConstraint at h
    have hw : (false, true) ∈ u := h ▸ (show (false, true) ∈ moralConstraint from rfl)
    cases hw
  all_goals exact ⟨rfl, fun _ hm => (Set.mem_singleton_iff.mp hm) ▸ rfl⟩

/-! ## What a particular person could encounter -/

inductive WitnessCondition where
  | intact | distorted | abusive
  deriving DecidableEq, Repr

/-- An intact channel supplies a warranted constraint for this hearer. Other channels
can say true things, but their words alone cannot safely eliminate a possibility. -/
structure WitnessEnvironment (World : Type u) (Channel : Type v) where
  actual : World
  condition : Channel → WitnessCondition
  report : Channel → Set World
  accurate : ∀ i, condition i = .intact → actual ∈ report i

variable {W : Type u} {I : Type v}

def WitnessEnvironment.liveWorlds (e : WitnessEnvironment W I) (heard : Set I) : Set W :=
  {w | ∀ i ∈ heard, e.condition i = .intact → w ∈ e.report i}

theorem actual_remains_live (e : WitnessEnvironment W I) (heard : Set I) :
    e.actual ∈ e.liveWorlds heard := fun i _ hi => e.accurate i hi

theorem liveWorlds_antitone (e : WitnessEnvironment W I) : Antitone e.liveWorlds :=
  fun _ _ inclusion _ hw i hi => hw i (inclusion hi)

/-- Extending hearing histories maps to reverse inclusion of the remaining worlds. -/
def liveWorldsFunctor (e : WitnessEnvironment W I) :
    CategoryTheory.Functor (Set I) (Set W)ᵒᵈ :=
  (liveWorlds_antitone e).dual_right.functor

/-- Joining two hearing histories intersects the possibilities left by them. -/
theorem liveWorlds_union (e : WitnessEnvironment W I) (a b : Set I) :
    e.liveWorlds (a ∪ b) = e.liveWorlds a ∩ e.liveWorlds b := by
  ext w
  constructor
  · exact fun h => ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
  · rintro ⟨ha, hb⟩ i (hi | hi)
    · exact ha i hi
    · exact hb i hi

theorem impaired_only_leaves_every_world_live (e : WitnessEnvironment W I) (heard : Set I)
    (impaired : ∀ i ∈ heard, e.condition i ≠ .intact) : e.liveWorlds heard = Set.univ := by
  ext w
  exact ⟨fun _ => Set.mem_univ _, fun _ i hi good => (impaired i hi good).elim⟩

/-- Dependence is the ontic relation of this recipient to the source. Capacity and
opportunity concern this occasion. Heard channels may deliver only a partial distinction. -/
structure EncounterContext (W : Type u) (I : Type v) where
  env : WitnessEnvironment W I
  claim : Set W
  dependenceWorlds : Set W
  heard : Set I
  capable : Prop
  opportunity : Prop

inductive PracticalAnswer where
  | receive | defer | refuse
  deriving DecidableEq, Repr

/-- A recorded attribution and answer. The encounter determines whether the
recorded answer could be put into practice on this occasion. -/
structure PersonalResponse (W : Type u) where
  attribution : Option (Set W)
  answer : PracticalAnswer

def ExistentialDependence (c : EncounterContext W I) : Prop := c.env.actual ∈ c.dependenceWorlds

/-- At least one specific counterpossibility for the claim has been ruled out. -/
def ExcludesSomeCounterworld (c : EncounterContext W I) : Prop :=
  ∃ w, w ∉ c.claim ∧ w ∉ c.env.liveWorlds c.heard

/-- The testimony rules out a counterworld and leaves a claim-world live.
This qualitative criterion makes no comparison of probability weights. -/
def AvailableLight (c : EncounterContext W I) : Prop :=
  ExcludesSomeCounterworld c ∧ (c.env.liveWorlds c.heard ∩ c.claim).Nonempty

theorem refutation_precludes_light {c : EncounterContext W I}
    (refuted : Disjoint (c.env.liveWorlds c.heard) c.claim) : ¬ AvailableLight c :=
  fun ⟨_, _, live, supports⟩ => Set.disjoint_left.mp refuted live supports

theorem empty_claim_precludes_light {c : EncounterContext W I} (empty : c.claim = ∅) :
    ¬ AvailableLight c :=
  refutation_precludes_light (by simp [empty])

/-- An intact report identifying world zero eliminates a counterworld of the claim
that world one is actual, while eliminating the only world satisfying the claim. -/
theorem counterworld_elimination_can_coexist_with_refutation :
    ∃ c : EncounterContext (Fin 3) Unit, c.heard.Nonempty ∧
      ExcludesSomeCounterworld c ∧ Disjoint (c.env.liveWorlds c.heard) c.claim ∧
      ¬ AvailableLight c := by
  let e : WitnessEnvironment (Fin 3) Unit :=
    ⟨0, fun _ => .intact, fun _ => {0}, fun _ _ => rfl⟩
  let c : EncounterContext (Fin 3) Unit := ⟨e, {1}, Set.univ, Set.univ, True, True⟩
  have identifies {w} (live : w ∈ c.env.liveWorlds c.heard) : w = 0 := live () trivial rfl
  have refuted : Disjoint (c.env.liveWorlds c.heard) c.claim :=
    Set.disjoint_left.mpr fun _ live supports =>
      (by decide : (0 : Fin 3) ≠ 1) ((identifies live).symm.trans supports)
  exact ⟨c, ⟨(), trivial⟩, ⟨2, by decide, fun h => (by decide : (2 : Fin 3) ≠ 0) (identifies h)⟩,
    refuted, refutation_precludes_light refuted⟩

/-- The person explicitly identifies the source under a true description.
The grounds supplied by testimony are assessed separately at the same occasion. -/
def ExplicitRecognition (c : EncounterContext W I) (r : PersonalResponse W) : Prop :=
  r.attribution = some c.claim ∧ ObjectiveTruth c.env.actual c.claim

def NonBelief (c : EncounterContext W I) (r : PersonalResponse W) : Prop :=
  r.attribution ≠ some c.claim

def PracticalFidelity (c : EncounterContext W I) (r : PersonalResponse W) : Prop :=
  ObjectiveTruth c.env.actual c.claim ∧ c.capable ∧ c.opportunity ∧ r.answer = .receive

/-- The available testimony determines a contingent claim. -/
def Recognizable (c : EncounterContext W I) : Prop :=
  c.claimᶜ.Nonempty ∧ c.env.liveWorlds c.heard ⊆ c.claim

/-- The claim must distinguish worlds, every live alternative must support it, and
the hearer must be able to exercise a response on this occasion. -/
def AdequateEncounter (c : EncounterContext W I) : Prop :=
  c.claimᶜ.Nonempty ∧ c.env.liveWorlds c.heard ⊆ c.claim ∧ c.capable ∧ c.opportunity

theorem adequate_encounter_iff (c : EncounterContext W I) :
    AdequateEncounter c ↔ Recognizable c ∧ c.capable ∧ c.opportunity :=
  ⟨fun ⟨counter, determines, agency⟩ => ⟨⟨counter, determines⟩, agency⟩,
   fun ⟨⟨counter, determines⟩, agency⟩ => ⟨counter, determines, agency⟩⟩

def CulpableKnowingRefusal (c : EncounterContext W I) (r : PersonalResponse W) : Prop :=
  AdequateEncounter c ∧ ExplicitRecognition c r ∧ r.answer = .refuse

theorem adequate_encounter_supplies_truth_and_light {c : EncounterContext W I}
    (h : AdequateEncounter c) : ObjectiveTruth c.env.actual c.claim ∧ AvailableLight c := by
  obtain ⟨⟨w, hw⟩, determined, _, _⟩ := h
  have live := actual_remains_live c.env c.heard
  exact ⟨determined live, ⟨w, hw, fun h => hw (determined h)⟩,
    c.env.actual, live, determined live⟩

theorem impaired_only_precludes_light {c : EncounterContext W I}
    (damaged : ∀ i ∈ c.heard, c.env.condition i ≠ .intact) : ¬ AvailableLight c := by
  rintro ⟨⟨w, _, excluded⟩, _⟩
  apply excluded
  rw [impaired_only_leaves_every_world_live _ _ damaged]
  exact Set.mem_univ _

theorem no_light_precludes_knowing_refusal {c : EncounterContext W I}
    (dark : ¬ AvailableLight c) (r : PersonalResponse W) : ¬ CulpableKnowingRefusal c r :=
  fun h => dark (adequate_encounter_supplies_truth_and_light h.1).2

/-- A consequence of the attribution fields at the assessed occasion. -/
theorem nonbelief_excludes_present_recognition_and_refusal {c : EncounterContext W I}
    {r : PersonalResponse W} (unconvinced : NonBelief c r) :
    ¬ ExplicitRecognition c r ∧ ¬ CulpableKnowingRefusal c r :=
  ⟨fun h => unconvinced h.1, fun h => unconvinced h.2.1.1⟩

theorem absent_or_impaired_witness_precludes_knowing_refusal {c : EncounterContext W I}
    (lack : c.heard = ∅ ∨ ∀ i ∈ c.heard, c.env.condition i ≠ .intact)
    (r : PersonalResponse W) : ¬ CulpableKnowingRefusal c r := by
  apply no_light_precludes_knowing_refusal
  apply impaired_only_precludes_light
  rcases lack with empty | impaired
  · simp [empty]
  · exact impaired

/-- In the same context, even explicit recognition leaves reception and deliberate
refusal open. Suspension of identification and action remains a third response. -/
theorem adequate_encounter_has_open_responses {c : EncounterContext W I} (h : AdequateEncounter c) :
    (∃ r, ExplicitRecognition c r ∧ PracticalFidelity c r) ∧
    (∃ r, CulpableKnowingRefusal c r ∧ ¬ PracticalFidelity c r) ∧
    (∃ r, r.answer = .defer ∧ NonBelief c r ∧ ¬ CulpableKnowingRefusal c r) := by
  have truth := (adequate_encounter_supplies_truth_and_light h).1
  exact ⟨⟨⟨some c.claim, .receive⟩, ⟨rfl, truth⟩, truth, h.2.2.1, h.2.2.2, rfl⟩,
    ⟨⟨some c.claim, .refuse⟩, ⟨h, ⟨rfl, truth⟩, rfl⟩, fun hf => by cases hf.2.2.2⟩,
    ⟨⟨none, .defer⟩, rfl, by simp [NonBelief], fun hr => by cases hr.2.1.1⟩⟩

/-- One reliable channel identifies the source. The other presents a false description
and can be designated either distorted or abusive. -/
private def mixedWitness (damage : WitnessCondition) (hd : damage ≠ .intact) :
    WitnessEnvironment Bool Bool where
  actual := true
  condition := fun i => if i then .intact else damage
  report := fun i => {i}
  accurate := by
    intro i hi
    cases i <;> simp_all

private def mixedContext (damage : WitnessCondition) (hd : damage ≠ .intact)
    (heard : Set Bool) : EncounterContext Bool Bool :=
  ⟨mixedWitness damage hd, {true}, Set.univ, heard, True, True⟩

private theorem mixed_adequate (d : WitnessCondition) (hd : d ≠ .intact) :
    AdequateEncounter (mixedContext d hd Set.univ) :=
  ⟨⟨false, Bool.noConfusion⟩, fun _ hw => hw true (Set.mem_univ _) rfl, trivial, trivial⟩

/-- Dependence and truth can both hold for someone who has received no testimony at
all and remains unconvinced. -/
theorem nonbelief_under_absent_evidence :
    ∃ (c : EncounterContext Bool Bool) (r : PersonalResponse Bool),
      ExistentialDependence c ∧ ObjectiveTruth c.env.actual c.claim ∧ c.heard = ∅ ∧
      NonBelief c r ∧ ¬ AvailableLight c ∧ ¬ CulpableKnowingRefusal c r := by
  let c := mixedContext .distorted (by decide) ∅
  have dark : ¬ AvailableLight c := impaired_only_precludes_light (fun _ hi => False.elim hi)
  exact ⟨c, ⟨none, .defer⟩, trivial, rfl, rfl, by simp [NonBelief], dark,
    no_light_precludes_knowing_refusal dark _⟩

/-- A dependent and willing hearer can be faithful before identification. Enlarging
the very same person's hearing history later supplies the missing recognition grounds. -/
theorem fidelity_before_recognition (d : WitnessCondition) (hd : d ≠ .intact) :
    ∃ (early late : EncounterContext Bool Bool) (first later : PersonalResponse Bool),
      early.env = late.env ∧ early.claim = late.claim ∧ early.heard ⊂ late.heard ∧
      (∃ i ∈ early.heard, early.env.condition i = d) ∧
      ExistentialDependence early ∧ NonBelief early first ∧ ¬ AvailableLight early ∧
      PracticalFidelity early first ∧ ¬ CulpableKnowingRefusal early first ∧
      AdequateEncounter late ∧ ExplicitRecognition late later ∧ PracticalFidelity late later := by
  let early := mixedContext d hd {false}
  let late := mixedContext d hd Set.univ
  have dark : ¬ AvailableLight early := by
    apply impaired_only_precludes_light
    intro i hi
    obtain rfl : i = false := hi
    exact hd
  refine ⟨early, late, ⟨none, .receive⟩, ⟨some late.claim, .receive⟩, rfl, rfl,
    ⟨Set.subset_univ _, fun h => Bool.noConfusion (h (Set.mem_univ true))⟩,
    ⟨false, rfl, rfl⟩, trivial, ?_, dark, ⟨rfl, trivial, trivial, rfl⟩,
    no_light_precludes_knowing_refusal dark _, mixed_adequate d hd,
    ⟨rfl, rfl⟩, rfl, trivial, trivial, rfl⟩
  simp [NonBelief]

theorem mixed_witness_can_still_allow_knowing_refusal :
    ∃ (c : EncounterContext Bool Bool) (r : PersonalResponse Bool),
      (∃ i ∈ c.heard, c.env.condition i = .abusive) ∧ CulpableKnowingRefusal c r := by
  let c := mixedContext .abusive (by decide) Set.univ
  obtain ⟨r, hr, _⟩ := (adequate_encounter_has_open_responses (mixed_adequate .abusive (by decide))).2.1
  exact ⟨c, r, ⟨false, trivial, rfl⟩, hr⟩

/-- Identical true words can reach two hearers with different warrant. Even a literally
correct message from an impaired channel need not provide recognizable grounds. -/
theorem identical_reports_can_give_unequal_access (d : WitnessCondition) (hd : d ≠ .intact) :
    ∃ (clear impaired : EncounterContext Bool Unit) (r : PersonalResponse Bool),
      clear.env.actual = impaired.env.actual ∧ clear.env.report = impaired.env.report ∧
      clear.heard = impaired.heard ∧ clear.claim = impaired.claim ∧ clear.heard.Nonempty ∧
      (∃ i ∈ impaired.heard, clear.env.condition i = .intact ∧ impaired.env.condition i = d) ∧
      AdequateEncounter clear ∧ NonBelief impaired r ∧ ¬ AvailableLight impaired ∧
      ¬ CulpableKnowingRefusal impaired r := by
  let env : WitnessEnvironment Bool Unit := ⟨true, fun _ => .intact, fun _ => {true}, fun _ _ => rfl⟩
  let clear : EncounterContext Bool Unit := ⟨env, {true}, Set.univ, Set.univ, True, True⟩
  let impaired : EncounterContext Bool Unit :=
    {clear with env := {env with condition := fun _ => d, accurate := fun _ _ => rfl}}
  have dark : ¬ AvailableLight impaired := impaired_only_precludes_light (fun _ _ => hd)
  exact ⟨clear, impaired, ⟨none, .defer⟩, rfl, rfl, rfl, rfl, ⟨(), trivial⟩,
    ⟨(), trivial, rfl, rfl⟩,
    ⟨⟨false, Bool.noConfusion⟩, fun _ hw => hw () trivial rfl, trivial, trivial⟩,
    by simp [NonBelief], dark, no_light_precludes_knowing_refusal dark _⟩

/-- The hearer can distinguish each coordinate separately. Neither channel settles the
conjunction alone, though their join does. -/
theorem partial_light_can_combine_into_adequate_encounter :
    ∃ (c : EncounterContext (Bool × Bool) Bool) (a b : Set Bool),
      AvailableLight {c with heard := a} ∧ ¬ AdequateEncounter {c with heard := a} ∧
      AvailableLight {c with heard := b} ∧ ¬ AdequateEncounter {c with heard := b} ∧
      AdequateEncounter {c with heard := a ∪ b} := by
  let env : WitnessEnvironment (Bool × Bool) Bool :=
    ⟨(true, true), fun _ => .intact,
      fun i => {w : Bool × Bool | if i then w.2 = true else w.1 = true},
      by intro i _; cases i <;> rfl⟩
  let c : EncounterContext (Bool × Bool) Bool :=
    ⟨env, {(true, true)}, Set.univ, ∅, True, True⟩
  let a : Set Bool := {false}
  let b : Set Bool := {true}
  have left (w) : w ∈ env.liveWorlds a ↔ w.1 = true := by
    constructor
    · exact fun h => h false rfl rfl
    · intro h i hi _
      obtain rfl : i = false := hi
      exact h
  have right (w) : w ∈ env.liveWorlds b ↔ w.2 = true := by
    constructor
    · exact fun h => h true rfl rfl
    · intro h i hi _
      obtain rfl : i = true := hi
      exact h
  refine ⟨c, a, b, ⟨⟨(false, true), by decide, fun h => Bool.noConfusion ((left _).mp h)⟩,
      (true, true), actual_remains_live env a, rfl⟩,
    fun h => ?_, ⟨⟨(true, false), by decide, fun h => Bool.noConfusion ((right _).mp h)⟩,
      (true, true), actual_remains_live env b, rfl⟩,
    fun h => ?_, ⟨⟨(false, false), by decide⟩, ?_, trivial, trivial⟩⟩
  · exact (by decide : (true, false) ≠ (true, true)) (h.2.1 ((left _).mpr rfl))
  · exact (by decide : (false, true) ≠ (true, true)) (h.2.1 ((right _).mpr rfl))
  · intro w hw
    have both : w ∈ env.liveWorlds a ∩ env.liveWorlds b := (liveWorlds_union env a b) ▸ hw
    exact Prod.ext ((left _).mp both.1) ((right _).mp both.2)

/-- Each judgment is an event in the powerset lattice of possible encounters. Set
intersection expresses joint observations, and inclusion expresses valid implication. -/
inductive EncounterStage where
  | dependence | light | recognition | fidelity | refusal
  deriving DecidableEq, Repr

def EncounterStage.region (stage : EncounterStage) (W : Type u) (I : Type v) :
    Set (EncounterContext W I × PersonalResponse W) :=
  match stage with
  | .dependence => {x | ExistentialDependence x.1}
  | .light => {x | AvailableLight x.1}
  | .recognition => {x | ExplicitRecognition x.1 x.2}
  | .fidelity => {x | PracticalFidelity x.1 x.2}
  | .refusal => {x | CulpableKnowingRefusal x.1 x.2}

private theorem refusal_requires (c : EncounterContext W I) (r : PersonalResponse W)
    (h : CulpableKnowingRefusal c r) :
    AvailableLight c ∧ ExplicitRecognition c r ∧ ¬ PracticalFidelity c r := by
  refine ⟨(adequate_encounter_supplies_truth_and_light h.1).2, h.2.1, fun hf => ?_⟩
  exact PracticalAnswer.noConfusion (h.2.2.symm.trans hf.2.2.2)

/-- An exact finite model theorem for the five events. Every pattern consistent with
the three displayed restrictions is already realized on two worlds and two channels. -/
theorem encounter_profile_realizable_iff (p : Set EncounterStage) :
    (∃ (c : EncounterContext Bool Bool) (r : PersonalResponse Bool),
      ∀ s : EncounterStage, (c, r) ∈ s.region Bool Bool ↔ s ∈ p) ↔
    (.refusal ∈ p → .light ∈ p ∧ .recognition ∈ p ∧ .fidelity ∉ p) := by
  classical
  constructor
  · rintro ⟨c, r, realizes⟩ hr
    obtain ⟨hl, hk, hf⟩ := refusal_requires c r ((realizes .refusal).mpr hr)
    exact ⟨(realizes .light).mp hl, (realizes .recognition).mp hk, fun h => hf ((realizes .fidelity).mpr h)⟩
  · intro consistent
    let heard : Set Bool := if .light ∈ p then Set.univ else ∅
    let base := mixedContext .abusive (by decide) heard
    let c : EncounterContext Bool Bool :=
      {base with dependenceWorlds := if .dependence ∈ p then Set.univ else ∅}
    let r : PersonalResponse Bool :=
      ⟨if .recognition ∈ p then some c.claim else none,
       if .refusal ∈ p then .refuse else if .fidelity ∈ p then .receive else .defer⟩
    have ha : AdequateEncounter c ↔ .light ∈ p := by
      by_cases hl : .light ∈ p
      · refine iff_of_true ?_ hl
        change AdequateEncounter (mixedContext .abusive (by decide) heard)
        simpa [heard, hl] using mixed_adequate .abusive (by decide)
      · refine iff_of_false (fun h => ?_) hl
        apply impaired_only_precludes_light (c := c) _ (adequate_encounter_supplies_truth_and_light h).2
        simp [c, base, mixedContext, heard, hl]
    have light : AvailableLight c ↔ .light ∈ p := by
      refine ⟨fun h => ?_, fun h => (adequate_encounter_supplies_truth_and_light (ha.mpr h)).2⟩
      by_contra hn
      apply impaired_only_precludes_light (c := c) _ h
      simp [c, base, mixedContext, heard, hn]
    have recog : ExplicitRecognition c r ↔ .recognition ∈ p := by
      have truth : ObjectiveTruth c.env.actual c.claim := rfl
      by_cases hk : .recognition ∈ p <;> simp [ExplicitRecognition, r, hk, truth]
    refine ⟨c, r, fun s => ?_⟩
    cases s with
    | dependence =>
      change ExistentialDependence c ↔ _
      by_cases hd : .dependence ∈ p <;> simp [ExistentialDependence, c, hd]
    | light => exact light
    | recognition => exact recog
    | fidelity =>
      change PracticalFidelity c r ↔ _
      have truth : ObjectiveTruth c.env.actual c.claim := rfl
      by_cases hr : .refusal ∈ p
      · simp [PracticalFidelity, r, hr, (consistent hr).2.2]
      · have cap : c.capable := trivial
        have opp : c.opportunity := trivial
        by_cases hf : .fidelity ∈ p <;> simp [PracticalFidelity, r, hr, hf, truth, cap, opp]
    | refusal =>
      change CulpableKnowingRefusal c r ↔ _
      by_cases hr : .refusal ∈ p
      · exact iff_of_true ⟨ha.mpr (consistent hr).1, recog.mpr (consistent hr).2.1,
          by simp [r, hr]⟩ hr
      · apply iff_of_false _ hr
        intro h
        have acted := h.2.2
        by_cases hf : .fidelity ∈ p <;> simp [r, hr, hf] at acted

/-- The two exclusions project the agency requirements of the refusal criterion.
The witness supplies a recognized address and an executable refusal. -/
theorem agency_conditions_matter_for_attribution :
    ∃ (c : EncounterContext Bool Bool) (r : PersonalResponse Bool),
      CulpableKnowingRefusal c r ∧
      (¬ CulpableKnowingRefusal {c with capable := False} r) ∧
      (¬ CulpableKnowingRefusal {c with opportunity := False} r) := by
  let c := mixedContext .abusive (by decide) Set.univ
  obtain ⟨r, hr, _⟩ := (adequate_encounter_has_open_responses (mixed_adequate .abusive (by decide))).2.1
  exact ⟨c, r, hr, fun h => h.1.2.2.1, fun h => h.1.2.2.2⟩

/-- Hold the testimony fixed and derive the two agency conditions from an
agent's repertoire and the options offered on this occasion. Voluntary uptake
in this model requires that taking and declining the offer are both feasible. -/
def EncounterContext.withOptions (c : EncounterContext W I)
    (repertoire offered : Finset PracticalAnswer) : EncounterContext W I :=
  {c with
    capable := .receive ∈ repertoire ∧ .refuse ∈ repertoire
    opportunity := .receive ∈ offered ∧ .refuse ∈ offered}

/-- Two people can record the same accurate identification and acceptance on
hearing the same words. Removing the option to decline, or the ability to
exercise it, prevents the acceptance from counting as voluntary reception. -/
theorem same_record_with_different_practical_options :
    ∃ (c : EncounterContext Bool Bool) (r : PersonalResponse Bool),
      let choice : Finset PracticalAnswer := {.receive, .refuse}
      let forced := c.withOptions choice {.receive}
      let unable := c.withOptions {.receive} choice
      Recognizable c ∧ r.answer = .receive ∧ PracticalFidelity (c.withOptions choice choice) r ∧
      Recognizable forced ∧ ExplicitRecognition forced r ∧ forced.capable ∧
        ¬ forced.opportunity ∧ ¬ PracticalFidelity forced r ∧
      Recognizable unable ∧ ExplicitRecognition unable r ∧ unable.opportunity ∧
        ¬ unable.capable ∧ ¬ PracticalFidelity unable r := by
  let c := mixedContext .abusive (by decide) Set.univ
  have clear := ((adequate_encounter_iff c).mp (mixed_adequate .abusive (by decide))).1
  refine ⟨c, ⟨some c.claim, .receive⟩, clear, rfl, ⟨rfl, ?_, ?_, rfl⟩,
    clear, ⟨rfl, rfl⟩, ?_, ?_, ?_, clear, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  all_goals simp [PracticalFidelity, EncounterContext.withOptions]

/-! ## Evidence-sensitive trust and the cost of suppressing a distinction -/

noncomputable section

/-- Counts of independently adjudicated binary outcomes in a reference class. The
positive denominator makes the empirical proportion meaningful even at either endpoint. -/
structure EvidenceCounts where
  positive : ℕ
  negative : ℕ
  populated : 0 < positive + negative

def EvidenceCounts.total (e : EvidenceCounts) : ℝ := e.positive + (e.negative : ℝ)

def EvidenceCounts.rate (e : EvidenceCounts) : ℝ := e.positive / e.total

theorem EvidenceCounts.total_pos (e : EvidenceCounts) : 0 < e.total := by
  unfold EvidenceCounts.total
  exact_mod_cast e.populated

theorem EvidenceCounts.rate_mem_unit (e : EvidenceCounts) : e.rate ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) e.total_pos.le
  · apply (div_le_iff₀ e.total_pos).mpr
    simp [EvidenceCounts.total]

/-- Observe another negative outcome in the same reference class. -/
def EvidenceCounts.addNegative (e : EvidenceCounts) : EvidenceCounts :=
  ⟨e.positive, e.negative + 1, by omega⟩

theorem adverse_outcome_lowers_rate_iff (e : EvidenceCounts) :
    e.addNegative.rate < e.rate ↔ 0 < e.positive := by
  rw [EvidenceCounts.rate, EvidenceCounts.rate, div_lt_div_iff₀ e.addNegative.total_pos e.total_pos]
  simp [EvidenceCounts.addNegative, EvidenceCounts.total, mul_add]

/-- Two strata split the same audited population by whether an adverse observation was
recorded. The data are free to make this marker helpful, irrelevant, or misleading. -/
structure EvidenceAudit where
  marked : EvidenceCounts
  unmarked : EvidenceCounts

def EvidenceAudit.markedShare (a : EvidenceAudit) : ℝ :=
  a.marked.total / (a.marked.total + a.unmarked.total)

theorem EvidenceAudit.share_interior (a : EvidenceAudit) : a.markedShare ∈ Set.Ioo (0 : ℝ) 1 := by
  have hm := a.marked.total_pos
  have hu := a.unmarked.total_pos
  exact ⟨div_pos hm (add_pos hm hu), (div_lt_one (add_pos hm hu)).mpr (by linarith)⟩

def EvidenceAudit.pooledRate (a : EvidenceAudit) : ℝ :=
  a.markedShare * a.marked.rate + (1 - a.markedShare) * a.unmarked.rate

theorem pooled_rate_is_population_proportion (a : EvidenceAudit) :
    a.pooledRate = (a.marked.positive + (a.unmarked.positive : ℝ)) /
      (a.marked.total + a.unmarked.total) := by
  have hm := a.marked.total_pos
  have hu := a.unmarked.total_pos
  rw [EvidenceAudit.pooledRate, EvidenceAudit.markedShare, EvidenceCounts.rate, EvidenceCounts.rate]
  field_simp [hm.ne', hu.ne', (add_pos hm hu).ne']
  ring

/-- The likelihood of the marker among positive outcomes, estimated from both strata. -/
def EvidenceAudit.markerAmongPositive (a : EvidenceAudit)
    (h : 0 < a.marked.positive + a.unmarked.positive) : EvidenceCounts :=
  ⟨a.marked.positive, a.unmarked.positive, h⟩

/-- The likelihood of the same marker among negative outcomes. -/
def EvidenceAudit.markerAmongNegative (a : EvidenceAudit)
    (h : 0 < a.marked.negative + a.unmarked.negative) : EvidenceCounts :=
  ⟨a.marked.negative, a.unmarked.negative, h⟩

/-- Conditioning the pooled population on a marker recovers the marked success rate.
Both competing outcome classes must be populated for both likelihoods to be estimable. -/
theorem marked_rate_bayes_update (a : EvidenceAudit)
    (hp : 0 < a.marked.positive + a.unmarked.positive)
    (hn : 0 < a.marked.negative + a.unmarked.negative) :
    let p := a.pooledRate
    let yes := (a.markerAmongPositive hp).rate
    let no := (a.markerAmongNegative hn).rate
    a.marked.rate = p * yes / (p * yes + (1 - p) * no) ∧
      (p < a.marked.rate ↔ no < yes) := by
  let total := a.marked.total + a.unmarked.total
  have ht : 0 < total := add_pos a.marked.total_pos a.unmarked.total_pos
  have hpos := (a.markerAmongPositive hp).total_pos
  have hneg := (a.markerAmongNegative hn).total_pos
  let yes := (a.markerAmongPositive hp).rate
  let no := (a.markerAmongNegative hn).rate
  have prior : a.pooledRate = (a.markerAmongPositive hp).total / total :=
    pooled_rate_is_population_proportion a
  have complement : 1 - a.pooledRate = (a.markerAmongNegative hn).total / total := by
    rw [prior]
    field_simp [ht.ne']
    dsimp [total, EvidenceAudit.markerAmongPositive, EvidenceAudit.markerAmongNegative,
      EvidenceCounts.total]
    ring
  have jointYes : a.pooledRate * yes = a.marked.positive / total := by
    rw [prior]
    dsimp only [yes, EvidenceCounts.rate]
    field_simp [hpos.ne', ht.ne']
    rfl
  have jointNo : (1 - a.pooledRate) * no = a.marked.negative / total := by
    rw [complement]
    dsimp only [no, EvidenceCounts.rate]
    field_simp [hneg.ne', ht.ne']
    rfl
  have evidence : a.pooledRate * yes + (1 - a.pooledRate) * no = a.marked.total / total := by
    rw [jointYes, jointNo, ← add_div]
    rfl
  have posterior : a.marked.rate = a.pooledRate * yes /
      (a.pooledRate * yes + (1 - a.pooledRate) * no) := by
    rw [evidence, jointYes, EvidenceCounts.rate]
    field_simp [ht.ne', a.marked.total_pos.ne']
  have ppos : 0 < a.pooledRate := prior ▸ div_pos hpos ht
  have plt : a.pooledRate < 1 := sub_pos.mp (complement ▸ div_pos hneg ht)
  refine ⟨posterior, ?_⟩
  rw [posterior]
  exact ProbabilityAndBayesianInference.viability_evidence_favors_iff
    ⟨a.pooledRate, ppos.le, plt.le⟩ ⟨yes, (a.markerAmongPositive hp).rate_mem_unit⟩
    ⟨no, (a.markerAmongNegative hn).rate_mem_unit⟩ ppos plt
    (evidence ▸ div_pos a.marked.total_pos ht)

def EvidenceAudit.loss (a : EvidenceAudit) (markedForecast unmarkedForecast : ℝ) : ℝ :=
  a.markedShare * brierLoss a.marked.rate markedForecast +
    (1 - a.markedShare) * brierLoss a.unmarked.rate unmarkedForecast

/-- Suppression erases the observed distinction. For every remaining constant forecast,
excess error decomposes into miscalibration of its mean and between-stratum variation. -/
theorem suppression_loss_decomposition (a : EvidenceAudit) (q : ℝ) :
    a.loss q q - a.loss a.marked.rate a.unmarked.rate =
      (q - a.pooledRate) ^ 2 +
        a.markedShare * (1 - a.markedShare) * (a.marked.rate - a.unmarked.rate) ^ 2 := by
  unfold EvidenceAudit.loss EvidenceAudit.pooledRate brierLoss
  ring

theorem pooling_is_optimal_under_suppression (a : EvidenceAudit) (q : ℝ) :
    a.loss q q - a.loss a.pooledRate a.pooledRate = (q - a.pooledRate) ^ 2 := by
  linarith [suppression_loss_decomposition a q, suppression_loss_decomposition a a.pooledRate]

/-- Strict improvement over the best suppressed forecast occurs exactly when the
recorded distinction separates different outcome rates. -/
theorem recording_strictly_improves_iff (a : EvidenceAudit) :
    a.loss a.marked.rate a.unmarked.rate < a.loss a.pooledRate a.pooledRate ↔
      a.marked.rate ≠ a.unmarked.rate := by
  have gap := suppression_loss_decomposition a a.pooledRate
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_add] at gap
  rw [← sub_pos, gap]
  have weight := mul_pos a.share_interior.1 (sub_pos.mpr a.share_interior.2)
  rw [mul_pos_iff_of_pos_left weight, sq_pos_iff, sub_ne_zero]

theorem informative_record_beats_every_suppressed_forecast (a : EvidenceAudit)
    (informative : a.marked.rate ≠ a.unmarked.rate) (q : ℝ) :
    a.loss a.marked.rate a.unmarked.rate < a.loss q q := by
  have strict := (recording_strictly_improves_iff a).mpr informative
  linarith [pooling_is_optimal_under_suppression a q, sq_nonneg (q - a.pooledRate)]

/-- Evaluate forecasts on independently supplied outcome counts. Each squared term
measures the cost of miscalibration in the corresponding evaluation stratum. -/
theorem conditional_forecast_regret (a : EvidenceAudit) (m u : ℝ) :
    a.loss m u - a.loss a.marked.rate a.unmarked.rate =
      a.markedShare * (m - a.marked.rate) ^ 2 +
      (1 - a.markedShare) * (u - a.unmarked.rate) ^ 2 := by
  unfold EvidenceAudit.loss
  linear_combination a.markedShare * brier_excess a.marked.rate m +
    (1 - a.markedShare) * brier_excess a.unmarked.rate u

/-- Exact transfer criterion for a separately estimated pair of rates. The cost of
its two estimation errors must fit inside the benefit of retaining the marker. -/
theorem forecasts_beat_pooling_on_new_audit_iff (a : EvidenceAudit) (m u : ℝ) :
    a.loss m u < a.loss a.pooledRate a.pooledRate ↔
      a.markedShare * (m - a.marked.rate) ^ 2 +
      (1 - a.markedShare) * (u - a.unmarked.rate) ^ 2 <
        a.markedShare * (1 - a.markedShare) * (a.marked.rate - a.unmarked.rate) ^ 2 := by
  have suppressed := suppression_loss_decomposition a a.pooledRate
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_add] at suppressed
  have calibrated := conditional_forecast_regret a m u
  constructor <;> intro h <;> linarith

/-- A genuinely nondiagnostic marker affords no correction, even when the two strata
have different sizes and both contain examples of both outcomes. -/
theorem nondiagnostic_record_can_tie :
    ∃ a : EvidenceAudit, a.marked.total ≠ a.unmarked.total ∧
      0 < a.marked.rate ∧ a.marked.rate < 1 ∧
      a.loss a.marked.rate a.unmarked.rate = a.loss a.pooledRate a.pooledRate := by
  refine ⟨⟨⟨1, 1, by decide⟩, ⟨2, 2, by decide⟩⟩, ?_⟩
  norm_num [EvidenceAudit.loss, EvidenceAudit.pooledRate, EvidenceAudit.markedShare,
    EvidenceCounts.rate, EvidenceCounts.total, brierLoss]

/-- A registered falsifier is different from a troubling finding or a question still
open. Commitment records an agent's undertaking, independently of any probability. -/
structure TrustInquiry (Finding : Type u) (Objection : Type v) where
  committed : Bool
  falsifiers : Finset Finding
  adverseFindings : Finset Finding
  observed : Finset Finding
  openObjections : Finset Objection

variable {Finding : Type u} {Objection : Type v} [DecidableEq Finding]

/-- An independent check certifies particular findings against the facts of the
case. The index lets a refutation theorem use the same world for truth and verification. -/
structure FindingVerification (facts : Set Finding) where
  confirmed : Finset Finding
  sound : ∀ f ∈ confirmed, f ∈ facts

def FindingVerification.empty (facts : Set Finding) : FindingVerification facts :=
  ⟨∅, by simp⟩

def FindingVerification.confirm {facts : Set Finding} (v : FindingVerification facts)
    (f : Finding) (checked : f ∈ facts) : FindingVerification facts :=
  ⟨insert f v.confirmed, by
    intro g hg
    obtain rfl | prior := Finset.mem_insert.mp hg
    · exact checked
    · exact v.sound _ prior⟩

variable {facts : Set Finding}

abbrev TrustInquiry.Triggered (r : TrustInquiry Finding Objection)
    (v : FindingVerification facts) : Prop :=
  ((r.observed ∩ r.falsifiers) ∩ v.confirmed).Nonempty

abbrev TrustInquiry.AdverseRecorded (r : TrustInquiry Finding Objection) : Prop :=
  (r.observed ∩ r.adverseFindings).Nonempty

def TrustInquiry.observe (r : TrustInquiry Finding Objection) (f : Finding) : TrustInquiry Finding Objection :=
  {r with observed := insert f r.observed}

/-- A verified decisive result retires the tested claim. Otherwise confidence uses
the outcome fraction among cases sharing the observation status of this inquiry. -/
def TrustInquiry.confidence (r : TrustInquiry Finding Objection) (a : EvidenceAudit)
    (v : FindingVerification facts) : ℝ :=
  if r.Triggered v then 0 else if r.AdverseRecorded then a.marked.rate else a.unmarked.rate

theorem confidence_mem_unit (r : TrustInquiry Finding Objection) (a : EvidenceAudit)
    (v : FindingVerification facts) : r.confidence a v ∈ Set.Icc (0 : ℝ) 1 := by
  unfold TrustInquiry.confidence
  split
  · exact ⟨le_rfl, zero_le_one⟩
  · split
    · exact a.marked.rate_mem_unit
    · exact a.unmarked.rate_mem_unit

/-- An active inquiry with a recorded marker issues the Bayesian update from the
pooled population. Its direction depends on the two measured marker likelihoods. -/
theorem marked_confidence_bayes_update (r : TrustInquiry Finding Objection) (a : EvidenceAudit)
    (v : FindingVerification facts) (active : ¬ r.Triggered v) (marked : r.AdverseRecorded)
    (hp : 0 < a.marked.positive + a.unmarked.positive)
    (hn : 0 < a.marked.negative + a.unmarked.negative) :
    let p := a.pooledRate
    let yes := (a.markerAmongPositive hp).rate
    let no := (a.markerAmongNegative hn).rate
    r.confidence a v = p * yes / (p * yes + (1 - p) * no) ∧
      (p < r.confidence a v ↔ no < yes) := by
  simpa only [TrustInquiry.confidence, ite_eq_right active, ite_eq_left marked] using
    marked_rate_bayes_update a hp hn

/-- For active inquiries on opposite sides of the marker, the actual forecasts
outperform pooling on the fitting population exactly when the two rates differ. -/
theorem active_confidences_beat_pooling_iff (a : EvidenceAudit)
    (m u : TrustInquiry Finding Objection) {mf uf : Set Finding}
    (mv : FindingVerification mf) (uv : FindingVerification uf)
    (hm : m.AdverseRecorded) (hu : ¬ u.AdverseRecorded)
    (hmv : ¬ m.Triggered mv) (huv : ¬ u.Triggered uv) :
    a.loss (m.confidence a mv) (u.confidence a uv) < a.loss a.pooledRate a.pooledRate ↔
      a.marked.rate ≠ a.unmarked.rate := by
  simpa only [TrustInquiry.confidence, ite_eq_right hmv, ite_eq_right huv, ite_eq_left hm, ite_eq_right hu] using
    recording_strictly_improves_iff a

/-- Payoffs of actually relying on the tested claim, relative to abstention. Both
success and failure have practical consequences. -/
structure RelianceTerms where
  gain : ℝ
  cost : ℝ
  gain_pos : 0 < gain
  cost_pos : 0 < cost

def RelianceTerms.expectedNet (t : RelianceTerms) (q : ℝ) : ℝ :=
  q * t.gain - (1 - q) * t.cost

theorem reliance_profitable_iff (t : RelianceTerms) (q : ℝ) :
    0 < t.expectedNet q ↔ t.cost / (t.gain + t.cost) < q := by
  rw [div_lt_iff₀ (add_pos t.gain_pos t.cost_pos)]
  unfold RelianceTerms.expectedNet
  constructor <;> intro h <;> linarith only [h]

theorem observing_registered_falsifier_retires_claim (r : TrustInquiry Finding Objection)
    {f : Finding} (registered : f ∈ r.falsifiers) (a : EvidenceAudit)
    (v : FindingVerification facts) (checked : f ∈ v.confirmed) :
    (r.observe f).confidence a v = 0 := by
  have hit : (r.observe f).Triggered v :=
    ⟨f, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, registered⟩,
      checked⟩⟩
  exact ite_eq_left hit

/-- A registration is sound if no world satisfying the claim can produce the finding. -/
def SoundFalsifiers (r : TrustInquiry Finding Objection) (claim : Set W)
    (possible : W → Set Finding) : Prop :=
  ∀ w ∈ claim, ∀ f ∈ r.falsifiers, f ∉ possible w

/-- Verification refers to established facts. The compatibility premise connects
those facts to the possible findings at the world whose truth is assessed. -/
theorem triggered_sound_falsifier_excludes_truth (r : TrustInquiry Finding Objection)
    {claim : Set W} {possible : W → Set Finding} {w : W}
    (sound : SoundFalsifiers r claim possible) (v : FindingVerification facts)
    (compatible : facts ⊆ possible w)
    (hit : r.Triggered v) : ¬ ObjectiveTruth w claim := by
  obtain ⟨f, both⟩ := hit
  obtain ⟨record, checked⟩ := Finset.mem_inter.mp both
  exact fun truth => sound w truth f (Finset.mem_inter.mp record).2 (compatible (v.sound f checked))

/-- Score each issued forecast against its adjudicated outcome. A sound verified
retirement saves exactly the square of the otherwise issued forecast on that
case. The identity also covers cohorts with different triggers within a stratum. -/
theorem cohort_score_after_verified_retirements {Case : Type*} (cohort : Finset Case)
    (a : EvidenceAudit) (inquiry : Case → TrustInquiry Finding Objection)
    (actual : Case → W) (claim : Case → Set W) (possible : Case → W → Set Finding)
    (established : Case → Set Finding) (checks : ∀ i, FindingVerification (established i))
    (outcome : Case → Bool) (compatible : ∀ i ∈ cohort, established i ⊆ possible i (actual i))
    (sound : ∀ i ∈ cohort, SoundFalsifiers (inquiry i) (claim i) (possible i))
    (adjudicated : ∀ i ∈ cohort, outcome i = true ↔ ObjectiveTruth (actual i) (claim i)) :
    let baseline := fun i => if (inquiry i).AdverseRecorded then a.marked.rate else a.unmarked.rate
    (∑ i ∈ cohort, InformationAndCoding.brierOutcomeLoss (baseline i) (outcome i)) -
      (∑ i ∈ cohort, InformationAndCoding.brierOutcomeLoss
        ((inquiry i).confidence a (checks i)) (outcome i)) =
      ∑ i ∈ cohort, if (inquiry i).Triggered (checks i) then (baseline i) ^ 2 else 0 := by
  dsimp only
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hit : (inquiry i).Triggered (checks i)
  · have refuted := triggered_sound_falsifier_excludes_truth (inquiry i) (sound i hi)
      (checks i) (compatible i hi) hit
    have negative : outcome i = false := by
      cases h : outcome i
      · rfl
      · exact (refuted ((adjudicated i hi).mp h)).elim
    simp [TrustInquiry.confidence, hit, negative, InformationAndCoding.brierOutcomeLoss]
  · simp [TrustInquiry.confidence, hit]

/-- The observed marker lowers confidence in this audit, even though three of five
marked cases turn out true. Both forecasts are tested against the same outcomes. -/
def discrepancyAudit : EvidenceAudit := ⟨⟨3, 2, by decide⟩, ⟨9, 1, by decide⟩⟩

inductive TestFinding where
  | pressureDrop | brokenSeal
  deriving DecidableEq, Repr

/-- A marker whose association reverses on a new audit can hurt an agent who
transfers the old rates. Both classes still contain both outcomes. -/
theorem shifted_rates_can_make_pooling_better :
    ∃ training evaluation : EvidenceAudit,
      training.marked.rate < training.unmarked.rate ∧
      evaluation.unmarked.rate < evaluation.marked.rate ∧
      evaluation.loss training.pooledRate training.pooledRate <
        evaluation.loss training.marked.rate training.unmarked.rate := by
  refine ⟨⟨⟨1, 3, by decide⟩, ⟨3, 1, by decide⟩⟩, ⟨⟨3, 1, by decide⟩, ⟨1, 3, by decide⟩⟩, ?_⟩
  norm_num [EvidenceAudit.loss, EvidenceAudit.pooledRate, EvidenceAudit.markedShare,
    EvidenceCounts.rate, EvidenceCounts.total, brierLoss]

inductive MeasurementObjection where
  | possibleSensorDrift
  deriving DecidableEq, Repr

/-- A person proceeds on the working claim that a seal is intact, records a pressure
drop, and leaves sensor drift open. A directly verified break would retire the claim. -/
def committedInquiry : TrustInquiry TestFinding MeasurementObjection where
  committed := true
  falsifiers := {.brokenSeal}
  adverseFindings := {.pressureDrop}
  observed := {.pressureDrop}
  openObjections := {.possibleSensorDrift}

/-- The facts used in the seal inspection. A pressure drop is possible in both states. -/
def sealFindings (sealed : Bool) : Set TestFinding :=
  if sealed then {.pressureDrop} else Set.univ

def pressureCheck (sealed : Bool) : FindingVerification (sealFindings sealed) :=
  (FindingVerification.empty _).confirm .pressureDrop (by cases sealed <;> simp [sealFindings])

def breakCheck : FindingVerification (sealFindings false) :=
  (pressureCheck false).confirm .brokenSeal (by trivial)

def initialInquiry : TrustInquiry TestFinding MeasurementObjection :=
  {committedInquiry with observed := ∅}

/-- The operational forecast moves from 9/10 to 3/5 when the drop is recorded.
The population benchmark is 4/5. A subsequently verified break retires the claim. -/
theorem committed_trust_with_adverse_evidence_and_doubt :
    initialInquiry.observe .pressureDrop = committedInquiry ∧
      committedInquiry.committed = true ∧ committedInquiry.openObjections.Nonempty ∧
      committedInquiry.AdverseRecorded ∧ ¬ committedInquiry.Triggered (pressureCheck false) ∧
      initialInquiry.confidence discrepancyAudit (FindingVerification.empty (sealFindings false)) =
        9 / 10 ∧
      committedInquiry.confidence discrepancyAudit (pressureCheck false) = 3 / 5 ∧
      discrepancyAudit.pooledRate = 4 / 5 ∧
      (committedInquiry.observe .brokenSeal).confidence discrepancyAudit breakCheck = 0 ∧
      ∀ q, discrepancyAudit.loss (committedInquiry.confidence discrepancyAudit (pressureCheck false))
          (initialInquiry.confidence discrepancyAudit (FindingVerification.empty (sealFindings false)))
        < discrepancyAudit.loss q q := by
  have after : committedInquiry.confidence discrepancyAudit (pressureCheck false) = 3 / 5 := by
    rw [TrustInquiry.confidence, ite_eq_right (by decide), ite_eq_left (by decide)]
    norm_num [discrepancyAudit, EvidenceCounts.rate, EvidenceCounts.total]
  have before :
      initialInquiry.confidence discrepancyAudit (FindingVerification.empty (sealFindings false)) =
        9 / 10 := by
    rw [TrustInquiry.confidence, ite_eq_right (by decide), ite_eq_right (by decide)]
    norm_num [discrepancyAudit, EvidenceCounts.rate, EvidenceCounts.total]
  refine ⟨by simp [initialInquiry, committedInquiry, TrustInquiry.observe], rfl, ⟨.possibleSensorDrift, by decide⟩, by decide, by decide,
    before, after, ?_, observing_registered_falsifier_retires_claim _ (by decide) _ _ (by decide), ?_⟩
  · rw [pooled_rate_is_population_proportion]
    norm_num [discrepancyAudit, EvidenceCounts.total]
  · intro q
    rw [TrustInquiry.confidence, ite_eq_right (by decide), ite_eq_left (by decide),
      TrustInquiry.confidence, ite_eq_right (by decide), ite_eq_right (by decide)]
    apply informative_record_beats_every_suppressed_forecast
    norm_num [discrepancyAudit, EvidenceCounts.rate, EvidenceCounts.total]

/-- An aggregate improvement can worsen the realized score of an individual true case,
even when the marked class contains actual positive outcomes. -/
theorem recording_can_cost_on_a_true_case :
    0 < discrepancyAudit.marked.positive ∧
    brierLoss 1 discrepancyAudit.pooledRate < brierLoss 1 discrepancyAudit.marked.rate := by
  rw [pooled_rate_is_population_proportion]
  norm_num [discrepancyAudit, brierLoss, EvidenceCounts.rate, EvidenceCounts.total]

/-- Increasing the cost reverses the decision at the same confidence. -/
theorem honest_doubt_can_support_costly_reliance :
    ∃ accept cautious : RelianceTerms,
      committedInquiry.committed = true ∧ committedInquiry.openObjections.Nonempty ∧
      accept.gain = cautious.gain ∧ accept.cost < cautious.cost ∧
      0 < accept.expectedNet (committedInquiry.confidence discrepancyAudit (pressureCheck false)) ∧
      cautious.expectedNet (committedInquiry.confidence discrepancyAudit (pressureCheck false)) < 0 ∧
      accept.expectedNet ((committedInquiry.observe .brokenSeal).confidence discrepancyAudit breakCheck) < 0 := by
  obtain ⟨_, undertaking, doubt, _, _, _, rate, _, retired, _⟩ :=
    committed_trust_with_adverse_evidence_and_doubt
  refine ⟨⟨1, 1, by norm_num, by norm_num⟩, ⟨1, 2, by norm_num, by norm_num⟩,
    undertaking, doubt, rfl, ?_⟩
  rw [rate, retired]
  norm_num [RelianceTerms.expectedNet]

/-- The same recorded break gives different outcomes under different checks.
In an intact seal no sound inspection can certify the report. In a broken seal
the independent inspection certifies it and the registered test refutes the claim. -/
theorem verified_break_refutes_intact_seal :
    let r := committedInquiry.observe .brokenSeal
    SoundFalsifiers r {true} sealFindings ∧
      (∀ v : FindingVerification (sealFindings true),
        ¬ r.Triggered v ∧ r.confidence discrepancyAudit v = 3 / 5) ∧
      r.Triggered breakCheck ∧ r.confidence discrepancyAudit breakCheck = 0 ∧
      ¬ ObjectiveTruth false ({true} : Set Bool) := by
  let r := committedInquiry.observe .brokenSeal
  have sound : SoundFalsifiers r {true} sealFindings := by
    intro w hw f hf
    obtain rfl : w = true := hw
    obtain rfl : f = .brokenSeal := Finset.mem_singleton.mp hf
    exact (by decide : TestFinding.brokenSeal ≠ .pressureDrop)
  have hit : r.Triggered breakCheck := by decide
  refine ⟨sound, ?_, hit, ite_eq_left hit,
    triggered_sound_falsifier_excludes_truth r sound breakCheck Set.Subset.rfl hit⟩
  intro v
  have active : ¬ r.Triggered v :=
    fun retired => triggered_sound_falsifier_excludes_truth r sound v Set.Subset.rfl retired rfl
  refine ⟨active, ?_⟩
  change r.confidence discrepancyAudit v = _
  rw [TrustInquiry.confidence, ite_eq_right active, ite_eq_left (by decide)]
  norm_num [discrepancyAudit, EvidenceCounts.rate, EvidenceCounts.total]

/-- In a two-case audit a false break report in the sole positive case cannot
erase its correct marked forecast. Both policy scores use those same two outcomes. -/
theorem false_break_report_two_case_scores :
    let a : EvidenceAudit := ⟨⟨1, 0, by decide⟩, ⟨0, 1, by decide⟩⟩
    let marked := committedInquiry.observe .brokenSeal
    let unmarked := initialInquiry
    let pending := FindingVerification.empty (sealFindings false)
    ∀ v : FindingVerification (sealFindings true),
      .brokenSeal ∈ marked.observed ∧ marked.AdverseRecorded ∧
      marked.confidence a v = 1 ∧ unmarked.confidence a pending = 0 ∧
      a.loss (marked.confidence a v) (unmarked.confidence a pending) = 0 ∧
      a.loss a.pooledRate a.pooledRate = 1 / 4 := by
  intro a marked unmarked pending v
  have active := (verified_break_refutes_intact_seal.2.1 v).1
  change ¬ marked.Triggered v at active
  have yes : marked.confidence a v = 1 := by
    rw [TrustInquiry.confidence, ite_eq_right active, ite_eq_left (by decide)]
    norm_num [a, EvidenceCounts.rate, EvidenceCounts.total]
  have no : unmarked.confidence a pending = 0 := by
    rw [TrustInquiry.confidence, ite_eq_right (by decide), ite_eq_right (by decide)]
    norm_num [a, EvidenceCounts.rate, EvidenceCounts.total]
  refine ⟨by decide, by decide, yes, no, ?_⟩
  rw [yes, no]
  norm_num [a, EvidenceAudit.loss, EvidenceAudit.pooledRate, EvidenceAudit.markedShare,
    EvidenceCounts.rate, EvidenceCounts.total, brierLoss]

/-- Correctly checking a finding cannot repair an unsound choice of falsifier. -/
theorem unsound_registration_can_retire_truth :
    ∃ (r : TrustInquiry Bool Unit) (claim : Set Bool) (possible : Bool → Set Bool) (w : Bool)
      (v : FindingVerification (possible w)),
      r.Triggered v ∧ ¬ SoundFalsifiers r claim possible ∧ ObjectiveTruth w claim ∧
      r.confidence discrepancyAudit v = 0 := by
  let r : TrustInquiry Bool Unit := ⟨true, {true}, {false}, {true}, ∅⟩
  let possible : Bool → Set Bool := fun w => {w}
  let checked := (FindingVerification.empty (possible true)).confirm true rfl
  have hit : r.Triggered checked := by decide
  exact ⟨r, {true}, possible, true, checked, hit,
    fun h => h true rfl true (by decide) rfl, rfl, ite_eq_left hit⟩

end

end DDF.Reality.TruthEncounterAndEpistemicLight
