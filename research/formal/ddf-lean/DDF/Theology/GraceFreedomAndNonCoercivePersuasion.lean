import DDF.Foundations.AgencyChoiceAndIncentives
import DDF.CorruptionAndFormation.AddictionCompulsionAndAgencyErosion
import Mathlib

/-!
# Grace, freedom and non-coercive persuasion

A person faces a finite menu. Performing an action uses some executive reserve,
and judging its reasons can tolerate only so much epistemic error. These are
independent tests. For instance, the reasons for postponing a decision may be
clear even when the reasons for undertaking a commitment are still obscure.

Assistance changes the circumstances under which the person deliberates. The
response actually made is a separate argument to the consent assessment.
Strict growth requires an obstruction that the intervention really overcomes.
-/

namespace DDF.Theology.GraceFreedomAndNonCoercivePersuasion

open DDF.Foundations.AgencyChoiceAndIncentives (Agreement)
open DDF.CorruptionAndFormation.AddictionCompulsionAndAgencyErosion (Care)
open scoped NNReal

noncomputable section

variable {Action Fact : Type*}

/-- Features of the decision held fixed across interventions. Effort is the
intrinsic cost of the action. Tolerance bounds the error under which the
person can still appraise the action's reasons reliably. -/
structure Decision (Action Fact : Type*) where
  assent : Action
  refuse : Action
  distinct : assent ≠ refuse
  effort : Action → ℝ≥0
  tolerance : Action → ℝ≥0
  reserve : ℝ≥0
  facts : Set Fact
  material : Set Fact

structure Situation (Action Fact : Type*) where
  menu : Finset Action
  bondage : Action → ℝ≥0
  distortion : ℝ≥0
  disclosed : Set Fact
  reprisals : Set Action

variable (q : Decision Action Fact) (s : Situation Action Fact)

/-- An authentic option must be available, leave some executive reserve, and
have reasons that the agent can appraise at the current level of distortion. -/
def authentic : Finset Action :=
  s.menu.filter fun a =>
    (s.bondage a : ℝ) + q.effort a < q.reserve ∧ s.distortion ≤ q.tolerance a

def openResponses : Prop :=
  q.assent ∈ authentic q s ∧ q.refuse ∈ authentic q s

/-- Assess a particular performed response. An informed commitment requires
clear understanding, even when some actions were intelligible through the fog. -/
def terms (chosen : Action) : Agreement Fact Action where
  facts := q.facts
  material := q.material
  disclosed := s.disclosed
  understood := s.distortion = 0
  assented := chosen = q.assent ∧ chosen ∈ authentic q s
  exits := {q.refuse}
  usable := ↑(authentic q s)
  reprisals := s.reprisals

/-- The exit and reprisal clauses of free agreement reduce to concrete tests
on refusal. Even a clear and accurate offer still needs an actual assent. -/
theorem free_iff (chosen : Action) :
    (terms q s chosen).Free ↔ chosen = q.assent ∧ openResponses q s ∧
      s.distortion = 0 ∧ s.disclosed ⊆ q.facts ∧
      q.material ∩ q.facts ⊆ s.disclosed ∧ q.refuse ∉ s.reprisals := by
  constructor
  · intro h
    obtain ⟨hc, ha⟩ := h.assent
    obtain ⟨x, hx, hu⟩ := h.exit
    have he : x = q.refuse := hx
    exact ⟨hc, ⟨hc ▸ ha, he ▸ hu⟩, h.informed, h.truthful, h.complete,
      Set.disjoint_left.mp h.noReprisal (Set.mem_singleton _)⟩
  · rintro ⟨rfl, ⟨ha, hr⟩, clear, truthful, complete, safe⟩
    refine ⟨⟨rfl, ha⟩, clear, truthful, complete, ⟨q.refuse, rfl, hr⟩, ?_⟩
    exact Set.disjoint_left.mpr fun _ hx => (Set.mem_singleton_iff.mp hx) ▸ safe

section Override

/-- A directive leaves only the displayed target on the menu. -/
def force (target : s.menu) : Situation Action Fact :=
  { s with menu := {target.val} }

theorem forced_mem_iff (target : s.menu) (a : Action) :
    a ∈ authentic q (force s target) ↔ a = target.val ∧ a ∈ authentic q s := by
  constructor
  · intro ha
    obtain ⟨hm, fit⟩ := Finset.mem_filter.mp ha
    have eq : a = target.val := Finset.mem_singleton.mp hm
    exact ⟨eq, Finset.mem_filter.mpr ⟨eq ▸ target.property, fit⟩⟩
  · rintro ⟨rfl, ha⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, (Finset.mem_filter.mp ha).2⟩

/-- Restricting a two-response menu rules out free assent even if the directive
itself is impossible to carry out. -/
theorem override_restricts_menu (target : s.menu)
    (ha : q.assent ∈ s.menu) (hr : q.refuse ∈ s.menu) :
    (force s target).menu ⊂ s.menu ∧
      (∀ a ∈ authentic q (force s target), a = target.val) ∧
      ¬ openResponses q (force s target) ∧ ∀ a, ¬ (terms q (force s target) a).Free := by
  have only {a : Action} (h : a ∈ (force s target).menu) : a = target.val :=
    Finset.mem_singleton.mp h
  have forced : ∀ a ∈ authentic q (force s target), a = target.val :=
    fun _ h => only (Finset.mem_filter.mp h).1
  have closed : ¬ openResponses q (force s target) :=
    fun h => q.distinct ((forced _ h.1).trans (forced _ h.2).symm)
  refine ⟨?_, forced, closed, fun a h => closed ((free_iff ..).mp h).2.1⟩
  exact ⟨Finset.singleton_subset_iff.mpr target.property,
    fun back => q.distinct ((only (back ha)).trans (only (back hr)).symm)⟩

/-- Directing an executable target forces exactly that outcome. -/
theorem override_forces_outcome (target : s.menu)
    (ha : q.assent ∈ s.menu) (hr : q.refuse ∈ s.menu) (executable : target.val ∈ authentic q s) :
    (force s target).menu ⊂ s.menu ∧ authentic q (force s target) = {target.val} ∧
      ¬ openResponses q (force s target) ∧ ∀ a, ¬ (terms q (force s target) a).Free := by
  obtain ⟨smaller, _, closed, unfree⟩ := override_restricts_menu q s target ha hr
  refine ⟨smaller, ?_, closed, unfree⟩
  ext a
  rw [forced_mem_iff, Finset.mem_singleton]
  exact ⟨And.left, fun h => ⟨h, h ▸ executable⟩⟩

end Override

section Deception

/-- A deceptive message carries a false assertion and a strictly positive
increment to epistemic error. -/
structure DeceptiveMessage (q : Decision Action Fact) where
  assertion : Fact
  falsehood : assertion ∉ q.facts
  increment : ℝ≥0
  positive : 0 < increment

def deceive (m : DeceptiveMessage q) : Situation Action Fact :=
  { s with distortion := s.distortion + m.increment, disclosed := insert m.assertion s.disclosed }

/-- Distortion can only remove authentic options. Loss occurs precisely when
the error crosses the tolerance of some previously authentic action. The false
disclosure independently defeats free agreement for every performed response. -/
theorem deception_effect (m : DeceptiveMessage q) :
    let t := deceive q s m
    t.menu = s.menu ∧ s.distortion < t.distortion ∧ authentic q t ⊆ authentic q s ∧
      (authentic q t ⊂ authentic q s ↔
        ∃ a ∈ authentic q s, q.tolerance a < t.distortion) ∧
      ∀ a, ¬ (terms q t a).Free := by
  dsimp only
  have larger : s.distortion < (deceive q s m).distortion :=
    lt_add_of_pos_right _ m.positive
  have sub : authentic q (deceive q s m) ⊆ authentic q s := by
    intro a ha
    obtain ⟨hm, hb, hd⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hm, hb, larger.le.trans hd⟩
  refine ⟨rfl, larger, sub, ?_, fun a h => m.falsehood (h.truthful (Set.mem_insert m.assertion _))⟩
  rw [Finset.ssubset_iff_of_subset sub]
  apply exists_congr
  intro a
  apply and_congr_right
  intro ha
  obtain ⟨hm, hb, _⟩ := Finset.mem_filter.mp ha
  change (a ∉ s.menu.filter (fun x =>
    (s.bondage x : ℝ) + q.effort x < q.reserve ∧ s.distortion + m.increment ≤ q.tolerance x)) ↔
    q.tolerance a < s.distortion + m.increment
  simp only [Finset.mem_filter, hm, hb, true_and, not_le]

end Deception

section Assistance

/-- Care removes a fraction of trigger pressure, then offsets the residual load. -/
def applyCare (u : Care) : Situation Action Fact :=
  { s with bondage := fun a => ⟨u.barrier (s.bondage a), le_max_left _ _⟩ }

/-- An update withdraws and asserts specified facts. An optional residual
distortion records the effect on understanding. -/
structure InformationUpdate (Fact : Type*) where
  withdraw : Set Fact
  assertFacts : Set Fact
  distortion : Option ℝ≥0

def inform (i : InformationUpdate Fact) : Situation Action Fact :=
  { s with disclosed := (s.disclosed \ i.withdraw) ∪ i.assertFacts,
           distortion := i.distortion.getD s.distortion }

def InformationUpdate.unchanged : InformationUpdate Fact := ⟨∅, ∅, none⟩

theorem applyCare_unaided : applyCare s Care.unaided = s := by
  have hb : (applyCare s Care.unaided).bondage = s.bondage := by
    funext a
    apply Subtype.ext
    change max 0 ((1 - (0 : ℝ)) * (s.bondage a : ℝ) - 0) = (s.bondage a : ℝ)
    simp
  change { s with bondage := (applyCare s Care.unaided).bondage } = s
  rw [hb]

theorem no_intervention : inform (applyCare s Care.unaided) InformationUpdate.unchanged = s := by
  rw [applyCare_unaided]
  change { s with disclosed := (s.disclosed \ ∅) ∪ ∅ } = s
  simp

/-- The full informational offer corrects false assertions, supplies material
truths and clears distortion. Previously disclosed truths are retained. -/
def clearOffer : InformationUpdate Fact := ⟨q.factsᶜ, q.material ∩ q.facts, some 0⟩

def enable (u : Care) : Situation Action Fact := inform (applyCare s u) (clearOffer q)

theorem enabled_disclosed_iff (u : Care) (f : Fact) :
    f ∈ (enable q s u).disclosed ↔ f ∈ q.facts ∧ (f ∈ s.disclosed ∨ f ∈ q.material) := by
  classical
  simp only [enable, inform, applyCare, clearOffer, Set.mem_union, Set.mem_sdiff,
    Set.mem_compl_iff, not_not, Set.mem_inter_iff]
  tauto

/-- Two primitive budget inequalities describe which actions the care can
unlock. No amount of support can make an intrinsically exhausting act affordable. -/
def affordableWith (u : Care) (a : Action) : Prop :=
  (q.effort a : ℝ) < q.reserve ∧
    (1 - u.separation.val) * (s.bondage a : ℝ) + q.effort a < (q.reserve : ℝ) + u.support

theorem enabled_mem_iff (u : Care) (a : Action) :
    a ∈ authentic q (enable q s u) ↔ a ∈ s.menu ∧ affordableWith q s u a := by
  rw [authentic, Finset.mem_filter]
  change (_ ∧ max 0 (_ - _) + _ < _ ∧ (0 : ℝ≥0) ≤ _) ↔ _
  rw [and_iff_left (show (0 : ℝ≥0) ≤ q.tolerance a from bot_le), ← lt_sub_iff_add_lt, max_lt_iff]
  apply and_congr_right
  intro _
  unfold affordableWith
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- No authentic option is lost. On each action, separation weakens pressure
and nonnegative support weakens it further, even at the zero floor. -/
theorem authentic_subset_enabled (u : Care) : authentic q s ⊆ authentic q (enable q s u) := by
  intro a ha
  obtain ⟨hm, hb, _⟩ := Finset.mem_filter.mp ha
  have hscale : (1 - u.separation.val) * (s.bondage a : ℝ) ≤ s.bondage a := by
    calc
      _ ≤ 1 * (s.bondage a : ℝ) := mul_le_mul_of_nonneg_right
        (sub_le_self _ u.separation.property.1) (s.bondage a).property
      _ = _ := one_mul _
  apply (enabled_mem_iff ..).2
  refine ⟨hm, ?_, ?_⟩ <;> linarith [(s.bondage a).property, u.support.property]

/-- The old physical and epistemic obstructions can overlap in the same newly
accessible action. Equality at the executive threshold counts as an obstruction. -/
theorem restored_iff (u : Care) (a : Action) :
    (a ∈ authentic q (enable q s u) ∧ a ∉ authentic q s) ↔
      a ∈ s.menu ∧ affordableWith q s u a ∧
        ((q.reserve : ℝ) ≤ s.bondage a + (q.effort a : ℝ) ∨ q.tolerance a < s.distortion) := by
  rw [enabled_mem_iff, authentic, Finset.mem_filter]
  by_cases hm : a ∈ s.menu
  · simp only [hm, true_and, not_and_or, not_lt, not_le]
  · simp [hm]

open scoped Classical in
/-- The gain counts every newly affordable action obstructed by pressure or
error exactly once, including actions that suffered both obstructions. -/
theorem gain_count (u : Care) :
    (authentic q (enable q s u)).card = (authentic q s).card +
      (s.menu.filter fun a => affordableWith q s u a ∧
        ((q.reserve : ℝ) ≤ s.bondage a + (q.effort a : ℝ) ∨ q.tolerance a < s.distortion)).card := by
  classical
  have diff : authentic q (enable q s u) \ authentic q s =
      s.menu.filter fun a => affordableWith q s u a ∧
        ((q.reserve : ℝ) ≤ s.bondage a + (q.effort a : ℝ) ∨ q.tolerance a < s.distortion) := by
    ext a
    rw [Finset.mem_sdiff, Finset.mem_filter]
    exact restored_iff q s u a
  rw [← diff, add_comm, Finset.card_sdiff_add_card_eq_card (authentic_subset_enabled q s u)]

/-- In a finite menu weak relief yields strict growth exactly when an action
inside the new budget was outside at least one of the old thresholds. -/
theorem strict_gain_iff (u : Care) :
    authentic q s ⊂ authentic q (enable q s u) ↔
      ∃ a ∈ s.menu, affordableWith q s u a ∧
        ((q.reserve : ℝ) ≤ s.bondage a + (q.effort a : ℝ) ∨ q.tolerance a < s.distortion) := by
  rw [Finset.ssubset_iff_of_subset (authentic_subset_enabled q s u)]
  exact exists_congr (restored_iff q s u)

open scoped Classical in
/-- The protected part of the displayed menu excludes actions carrying reprisals. -/
def protectedMenu : Finset Action := s.menu.filter fun a => a ∉ s.reprisals

theorem mem_protectedMenu (a : Action) :
    a ∈ protectedMenu s ↔ a ∈ s.menu ∧ a ∉ s.reprisals := by
  classical
  exact Finset.mem_filter

def protectedOptions : Finset Action := authentic q { s with menu := protectedMenu s }

open scoped Classical in
/-- Restricting the count to the protected menu excludes every punished gain. -/
theorem protected_gain_count (u : Care) :
    (protectedOptions q (enable q s u)).card = (protectedOptions q s).card +
      ((protectedMenu s).filter fun a => affordableWith q s u a ∧
        ((q.reserve : ℝ) ≤ s.bondage a + (q.effort a : ℝ) ∨ q.tolerance a < s.distortion)).card :=
  gain_count q { s with menu := protectedMenu s } u

theorem protected_strict_gain_iff (u : Care) :
    protectedOptions q s ⊂ protectedOptions q (enable q s u) ↔
      ∃ a ∈ protectedMenu s, affordableWith q s u a ∧
        ((q.reserve : ℝ) ≤ s.bondage a + (q.effort a : ℝ) ∨ q.tolerance a < s.distortion) :=
  strict_gain_iff q { s with menu := protectedMenu s } u

theorem enabled_free_iff (u : Care) (a : Action) :
    (terms q (enable q s u) a).Free ↔
      a = q.assent ∧ openResponses q (enable q s u) ∧ q.refuse ∉ s.reprisals := by
  rw [free_iff]
  constructor
  · rintro ⟨chosen, both, _, _, _, safe⟩
    exact ⟨chosen, both, safe⟩
  · rintro ⟨chosen, both, safe⟩
    exact ⟨chosen, both, rfl, fun f hf => ((enabled_disclosed_iff q s u f).1 hf).1,
      fun f hf => (enabled_disclosed_iff q s u f).2 ⟨hf.2, Or.inr hf.1⟩, safe⟩

/-- A free assent remains free under assistance. This also covers a menu whose
authentic options were already saturated. -/
theorem preserves_free_agreement (u : Care) {a : Action} (h : (terms q s a).Free) :
    (terms q (enable q s u) a).Free := by
  obtain ⟨chosen, ⟨ha, hr⟩, _, _, _, safe⟩ := (free_iff ..).1 h
  have sub := authentic_subset_enabled q s u
  exact (enabled_free_iff ..).2 ⟨chosen, ⟨sub ha, sub hr⟩, safe⟩

/-- A fixed offer admits one decision run for each executable choice. -/
structure AdmissibleRun where
  chosen : Action
  executable : chosen ∈ authentic q s

/-- A protected option becomes executable through relief of pressure, error, or both. -/
structure EnablingOffer (u : Care) : Prop where
  responses : openResponses q (enable q s u)
  protectedExit : q.refuse ∉ s.reprisals
  release : ∃ a ∈ protectedMenu s, affordableWith q s u a ∧
    ((q.reserve : ℝ) ≤ s.bondage a + (q.effort a : ℝ) ∨ q.tolerance a < s.distortion)

theorem EnablingOffer.protected_growth {u : Care} (h : EnablingOffer q s u) :
    (protectedOptions q s).card < (protectedOptions q (enable q s u)).card :=
  Finset.card_lt_card ((protected_strict_gain_iff q s u).2 h.release)

/-- These histories share the entire predecision situation. Their distinct
performed choices determine whether the proposal receives free assent. -/
theorem EnablingOffer.admits_both_runs {u : Care} (h : EnablingOffer q s u) :
    let t := enable q s u
    ∃ yes no : AdmissibleRun q t, yes ≠ no ∧ yes.chosen = q.assent ∧ no.chosen = q.refuse ∧
      (terms q t yes.chosen).Free ∧ ¬ (terms q t no.chosen).Free := by
  let yes : AdmissibleRun q (enable q s u) := ⟨q.assent, h.responses.1⟩
  let no : AdmissibleRun q (enable q s u) := ⟨q.refuse, h.responses.2⟩
  exact ⟨yes, no, fun eq => q.distinct (congrArg AdmissibleRun.chosen eq), rfl, rfl,
    (enabled_free_iff ..).2 ⟨rfl, h.responses, h.protectedExit⟩,
    fun hf => q.distinct ((enabled_free_iff ..).1 hf).1.symm⟩

/-- Conditions on the offer before a response is made. Both replies fit its
budget, refusal is protected, and some protected executable act had been physically
blocked. The released act may be a third option such as asking for evidence. -/
structure EnablingGrace (u : Care) : Prop where
  assentAvailable : q.assent ∈ s.menu
  refusalAvailable : q.refuse ∈ s.menu
  assentBudget : affordableWith q s u q.assent
  refusalBudget : affordableWith q s u q.refuse
  protectedExit : q.refuse ∉ s.reprisals
  release : ∃ a ∈ protectedMenu s, affordableWith q s u a ∧
    (q.reserve : ℝ) ≤ s.bondage a + (q.effort a : ℝ)

theorem EnablingGrace.toEnablingOffer {u : Care} (h : EnablingGrace q s u) :
    EnablingOffer q s u := by
  obtain ⟨a, hm, budget, blocked⟩ := h.release
  exact ⟨⟨(enabled_mem_iff ..).2 ⟨h.assentAvailable, h.assentBudget⟩,
    (enabled_mem_iff ..).2 ⟨h.refusalAvailable, h.refusalBudget⟩⟩,
    h.protectedExit, a, hm, budget, Or.inl blocked⟩

/-- Enabling grace strictly widens rational choice, really lowers a compulsive
barrier, and leaves two live responses. For this very same offer, free agreement
holds exactly in the history in which the person actually assents. -/
theorem enabling_grace_expands_freedom (u : Care) (h : EnablingGrace q s u) :
    let t := enable q s u
    t.menu = s.menu ∧ t.distortion = 0 ∧
      (∃ a ∈ s.menu, t.bondage a < s.bondage a) ∧
      authentic q s ⊂ authentic q t ∧ (authentic q s).card < (authentic q t).card ∧
      openResponses q t ∧ ∀ a, (terms q t a).Free ↔ a = q.assent := by
  dsimp only
  obtain ⟨a, protectedAct, budget, blocked⟩ := h.release
  have hm := ((mem_protectedMenu s a).1 protectedAct).1
  have gained := (enabled_mem_iff ..).2 ⟨hm, budget⟩
  have ready := (Finset.mem_filter.mp gained).2.1
  have drop : (enable q s u).bondage a < s.bondage a := by
    change ((enable q s u).bondage a : ℝ) < (s.bondage a : ℝ)
    linarith
  have strict := (strict_gain_iff ..).2 ⟨a, hm, budget, Or.inl blocked⟩
  have both := (h.toEnablingOffer q s).responses
  refine ⟨rfl, rfl, ⟨a, hm, drop⟩, strict, Finset.card_lt_card strict, both, fun x => ?_⟩
  exact ⟨fun hx => ((enabled_free_iff ..).1 hx).1, fun hx =>
    (enabled_free_iff ..).2 ⟨hx, both, h.protectedExit⟩⟩

/-- The original situation determines whether an enabling offer exists. Full trigger
separation constructs a single offer that covers both replies and every act
whose intrinsic effort leaves reserve. It cannot remedy an intrinsic shortfall. -/
theorem exists_enabling_grace_iff :
    (∃ u, EnablingGrace q s u) ↔
      q.assent ∈ s.menu ∧ q.refuse ∈ s.menu ∧ q.refuse ∉ s.reprisals ∧
      q.effort q.assent < q.reserve ∧ q.effort q.refuse < q.reserve ∧
      ∃ a ∈ protectedMenu s, q.effort a < q.reserve ∧
        (q.reserve : ℝ) ≤ s.bondage a + (q.effort a : ℝ) := by
  constructor
  · rintro ⟨u, h⟩
    obtain ⟨a, hm, budget, blocked⟩ := h.release
    exact ⟨h.assentAvailable, h.refusalAvailable, h.protectedExit, h.assentBudget.1,
      h.refusalBudget.1, a, hm, budget.1, blocked⟩
  · rintro ⟨ha, hr, safe, ea, er, a, hm, spare, blocked⟩
    let u : Care := ⟨0, ⟨1, by norm_num⟩⟩
    have fits (x : Action) (hx : q.effort x < q.reserve) : affordableWith q s u x := by
      have bound : (q.effort x : ℝ) < q.reserve := hx
      simpa [affordableWith, u] using bound
    exact ⟨u, ha, hr, fits _ ea, fits _ er, safe, a, hm, fits _ spare, blocked⟩

end Assistance

namespace Witnesses

inductive Reply where
  | assent | refuse | examine | exhaustiveReview
  deriving DecidableEq

open Reply

/-- The person can assent, decline, examine one piece of evidence, or attempt
an exhaustive review. The last action would consume the entire reserve. -/
def decision : Decision Reply Bool where
  assent := assent
  refuse := refuse
  distinct := by decide
  effort
    | examine => 2
    | exhaustiveReview => 4
    | _ => 1
  tolerance
    | assent | refuse => 2
    | _ => 0
  reserve := 4
  facts := {true}
  material := Set.univ

def initial : Situation Reply Bool where
  menu := {assent, refuse, examine, exhaustiveReview}
  bondage a := if a = examine then 5 else 0
  distortion := 2
  disclosed := ∅
  reprisals := ∅

def care : Care := ⟨2, ⟨1 / 2, by norm_num⟩⟩

/-- At the same positive initial distortion both replies are intelligible.
Examining evidence is too demanding until both pressure and fog are relieved. -/
theorem offer_is_enabling : EnablingGrace decision initial care := by
  refine ⟨by simp [decision, initial], by simp [decision, initial], ?_, ?_, by simp [initial], ?_⟩
  · norm_num [affordableWith, care, decision, initial]
  · norm_num [affordableWith, care, decision, initial]
  · refine ⟨examine, by simp [mem_protectedMenu, initial], ?_, ?_⟩
    · norm_num [affordableWith, care, decision, initial]
    · norm_num [decision, initial]

/-- The two authentic replies become three options. Both single-factor repairs
still leave examination inaccessible. Exhaustive review remains too costly. -/
theorem both_repairs_needed :
    authentic decision initial = {assent, refuse} ∧
      authentic decision (enable decision initial care) = {assent, refuse, examine} ∧
      examine ∉ authentic decision (enable decision initial Care.unaided) ∧
      examine ∉ authentic decision (applyCare initial care) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext a
    cases a <;> norm_num [authentic, decision, initial]
  · ext a
    cases a <;> norm_num [enabled_mem_iff, affordableWith, decision, initial, care]
  · norm_num [enabled_mem_iff, affordableWith, decision, initial, Care.unaided]
  · norm_num [authentic, decision, initial, applyCare, care, Care.barrier]

/-- Directing the displayed but exhausting review leaves no executable action. -/
theorem impossible_directive :
    authentic decision (force initial ⟨exhaustiveReview, by simp [initial]⟩) = ∅ := by
  ext a
  cases a <;> simp [forced_mem_iff, both_repairs_needed.1]

/-- With no pressure to remove, clearing error alone releases examination. -/
theorem clarity_only_offer :
    let s := { initial with bondage := fun _ => 0 }
    EnablingOffer decision s Care.unaided ∧ ¬ ∃ u, EnablingGrace decision s u := by
  dsimp only
  constructor
  · refine ⟨?_, by simp [initial], examine, ?_, ?_, Or.inr ?_⟩
    · norm_num [openResponses, enabled_mem_iff, affordableWith, decision, initial, Care.unaided]
    · simp [mem_protectedMenu, initial]
    · norm_num [affordableWith, decision, Care.unaided]
    · norm_num [decision, initial]
  · rintro ⟨u, h⟩
    obtain ⟨a, _, budget, blocked⟩ := h.release
    exact (not_lt_of_ge (by simpa using blocked)) budget.1

/-- If examination alone carries a reprisal, the gain in executable options
still occurs, but no offer can release a protected option in this situation. -/
theorem punished_gain :
    let s := { initial with reprisals := {examine} }
    authentic decision s ⊂ authentic decision (enable decision s care) ∧
      ¬ ∃ u, EnablingOffer decision s u := by
  dsimp only
  constructor
  · exact (enabling_grace_expands_freedom decision initial care offer_is_enabling).2.2.2.1
  · rintro ⟨u, h⟩
    obtain ⟨a, hm, budget, blocked⟩ := h.release
    have spare := budget.1
    cases a with
    | assent | refuse => norm_num [initial, decision] at blocked
    | examine => simp [mem_protectedMenu] at hm
    | exhaustiveReview => norm_num [decision] at spare

def falseReport : DeceptiveMessage decision where
  assertion := false
  falsehood := by simp [decision]
  increment := 3
  positive := by norm_num

/-- Start with a situation in which assent is free. A lie leaves all four
actions on the menu yet eliminates every authentic option. Directing assent
leaves exactly one authentic option, while the person still knows the truth. -/
theorem forced_and_deceived_histories :
    let clear := enable decision initial care
    let t := deceive decision clear falseReport
    let c := force clear ⟨assent, by simp [clear, enable, inform, applyCare, initial]⟩
    (terms decision clear assent).Free ∧ t.menu = clear.menu ∧ authentic decision t = ∅ ∧
      authentic decision c = {assent} ∧
      ¬ (terms decision t assent).Free ∧ ¬ (terms decision c assent).Free := by
  dsimp only
  let clear := enable decision initial care
  obtain ⟨_, _, _, _, _, both, free⟩ :=
    enabling_grace_expands_freedom decision initial care offer_is_enabling
  have lie := deception_effect decision clear falseReport
  have ha := (Finset.mem_filter.mp both.1).1
  have hr := (Finset.mem_filter.mp both.2).1
  have override := override_forces_outcome decision clear ⟨assent, ha⟩ ha hr both.1
  refine ⟨(free assent).2 rfl, rfl, ?_, override.2.1, lie.2.2.2.2 _, override.2.2.2 _⟩
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have tolerable := (Finset.mem_filter.mp ha).2.2
  change (0 : ℝ≥0) + 3 ≤ decision.tolerance a at tolerable
  cases a <;> norm_num [decision] at tolerable

/-- Clearing positive fog and strictly lowering pressure need not enlarge an
already saturated menu. The strict threshold hypothesis has mathematical force. -/
theorem saturation_countermodel :
    let s := { initial with menu := {assent, refuse}, bondage := fun _ => 1 }
    let t := enable decision s care
    0 < s.distortion ∧ t.distortion = 0 ∧ t.bondage assent < s.bondage assent ∧
      authentic decision s = authentic decision t ∧ openResponses decision t := by
  dsimp only
  refine ⟨by norm_num [initial], rfl, ?_, ?_, ?_⟩
  · change max 0 ((1 - (1 / 2 : ℝ)) * 1 - 2) < 1
    norm_num
  · ext a
    rw [enabled_mem_iff]
    cases a <;> norm_num [affordableWith, authentic, decision, initial, care]
  · norm_num [openResponses, enabled_mem_iff, affordableWith, decision, initial, care]

end Witnesses

#print axioms free_iff
#print axioms forced_mem_iff
#print axioms override_restricts_menu
#print axioms override_forces_outcome
#print axioms deception_effect
#print axioms applyCare_unaided
#print axioms no_intervention
#print axioms enabled_disclosed_iff
#print axioms enabled_mem_iff
#print axioms authentic_subset_enabled
#print axioms restored_iff
#print axioms gain_count
#print axioms strict_gain_iff
#print axioms mem_protectedMenu
#print axioms protected_gain_count
#print axioms protected_strict_gain_iff
#print axioms enabled_free_iff
#print axioms preserves_free_agreement
#print axioms EnablingOffer.protected_growth
#print axioms EnablingOffer.admits_both_runs
#print axioms EnablingGrace.toEnablingOffer
#print axioms enabling_grace_expands_freedom
#print axioms exists_enabling_grace_iff
#print axioms Witnesses.offer_is_enabling
#print axioms Witnesses.both_repairs_needed
#print axioms Witnesses.impossible_directive
#print axioms Witnesses.clarity_only_offer
#print axioms Witnesses.punished_gain
#print axioms Witnesses.forced_and_deceived_histories
#print axioms Witnesses.saturation_countermodel

end

end DDF.Theology.GraceFreedomAndNonCoercivePersuasion
