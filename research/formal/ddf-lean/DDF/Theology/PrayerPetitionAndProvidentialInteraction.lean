import DDF.Foundations.AgencyChoiceAndIncentives
import DDF.Foundations.ModalAndOntology

/-!
# Petition and providential response

A grant can realize a partnership through a free petition or through prior
authorization that remains in force. An uninvited grant can incur a cost to
agency. Withholding is the reference outcome. The petition-only comparison
assumes no prior authorization and holds the material benefit fixed.

Two readings of providence share this decision problem. On a complete course,
the whole sequence of responses can be known in advance. At a finite history,
knowledge ranges over truths about that history, including which continuations
are possible or settled. The two readings use different types of worlds.
-/

namespace DDF.Theology.PrayerPetitionAndProvidentialInteraction

open DDF.Foundations.AgencyChoiceAndIncentives (Agreement)
open DDF.Foundations.ModalAndOntology (KripkeFrame)

inductive Petition
  | silent | unfree | free
  deriving DecidableEq

inductive Reply
  | withhold | grant
  deriving DecidableEq

/-- A request qualifies as an invitation when assent is informed and declining
is a usable, protected alternative. An uttered request can fail this test. -/
noncomputable def petitionOf {Fact Exit : Type*} (a : Agreement Fact Exit) : Petition := by
  classical
  exact if a.Free then .free else if a.assented then .unfree else .silent

theorem petitionOf_free_iff {Fact Exit : Type*} (a : Agreement Fact Exit) :
    petitionOf a = .free ↔ a.Free := by
  classical
  by_cases hf : a.Free
  · simp [petitionOf, hf]
  · by_cases ha : a.assented <;> simp [petitionOf, hf, ha]

theorem threatened_request_is_unfree {Fact Exit : Type*} {a : Agreement Fact Exit}
    (ha : a.assented) {x : Exit} (hx : x ∈ a.exits) (hr : x ∈ a.reprisals) :
    petitionOf a = .unfree := by
  classical
  simp [petitionOf, a.not_free_of_reprisal hx hr, ha]

inductive Outcome
  | withheld | imposedGift | sharedGift
  deriving DecidableEq

/-- Standing authorization is independent of the current petition. -/
def outcomeWithAuthorization (authorized : Bool) (p : Petition) : Reply → Outcome
  | .withhold => .withheld
  | .grant => if authorized then .sharedGift else
      match p with
      | .free => .sharedGift
      | .silent | .unfree => .imposedGift

def outcome (p : Petition) (r : Reply) : Outcome := outcomeWithAuthorization false p r

/-- The benefit is net of ordinary material costs. Intrusion and partnership
measure the two relational contributions on the same utility scale. -/
structure Valuation where
  benefit : ℤ
  intrusion : ℕ
  partnership : ℕ

namespace Valuation

def goodValue (v : Valuation) : Outcome → ℤ
  | .withheld => 0
  | .imposedGift => v.benefit - v.intrusion
  | .sharedGift => v.benefit + v.partnership

def OptimalWithAuthorization (v : Valuation) (authorized : Bool) (p : Petition) (r : Reply) : Prop :=
  ∀ other, v.goodValue (outcomeWithAuthorization authorized p other) ≤
    v.goodValue (outcomeWithAuthorization authorized p r)

def Optimal (v : Valuation) (p : Petition) (r : Reply) : Prop :=
  v.OptimalWithAuthorization false p r

/-- This open interval is expressed entirely in terms of values, independently
of any petition, response rule, or epistemic assumption. -/
def InRange (v : Valuation) : Prop :=
  -(v.partnership : ℤ) < v.benefit ∧ v.benefit < (v.intrusion : ℤ)

theorem relational_gain_iff (v : Valuation) :
    v.goodValue .imposedGift < v.goodValue .sharedGift ↔
      0 < v.intrusion ∨ 0 < v.partnership := by
  dsimp [goodValue]
  omega

/-- Each relational effect contributes strictly exactly when its own weight is positive. -/
theorem both_relational_effects_iff (v : Valuation) :
    v.goodValue .imposedGift < v.benefit ∧ v.benefit < v.goodValue .sharedGift ↔
      0 < v.intrusion ∧ 0 < v.partnership := by
  dsimp [goodValue]
  omega

theorem strict_rankings_iff (v : Valuation) :
    v.goodValue .imposedGift < v.goodValue .withheld ∧
      v.goodValue .withheld < v.goodValue .sharedGift ↔ v.InRange := by
  dsimp [goodValue, InRange]
  omega

end Valuation

/-- The conditional response whose justification is to be tested. -/
def responsive : Petition → Reply
  | .free => .grant
  | .silent | .unfree => .withhold

theorem optimal_iff_responsive {v : Valuation} (hv : v.InRange) (p : Petition) (r : Reply) :
    v.Optimal p r ↔ r = responsive p := by
  obtain ⟨hi, hs⟩ := v.strict_rankings_iff.mpr hv
  constructor
  · intro opt
    have comparison := opt (responsive p)
    cases p <;> cases r <;> first
      | rfl
      | exact (hi.not_ge comparison).elim
      | exact (hs.not_ge comparison).elim
  · rintro rfl other
    cases p <;> cases other <;> first | exact le_rfl | exact hi.le | exact hs.le

/-- With standing authorization, even silence can uniquely favor a grant. -/
theorem optimal_with_authorization_iff {v : Valuation} (hv : v.InRange)
    (authorized : Bool) (p : Petition) (r : Reply) :
    v.OptimalWithAuthorization authorized p r ↔ r = (if authorized then .grant else responsive p) := by
  cases authorized with
  | false => exact optimal_iff_responsive hv p r
  | true => exact optimal_iff_responsive hv .free r

/-- Conversely, uniqueness in both situations forces both strict margins.
At either endpoint the discarded response is also optimal. -/
theorem unique_response_iff (v : Valuation) :
    (∀ p r, v.Optimal p r ↔ r = responsive p) ↔ v.InRange := by
  refine ⟨?_, fun hv => optimal_iff_responsive hv⟩
  intro rule
  apply v.strict_rankings_iff.mp
  constructor
  · by_contra! h
    have opt : v.Optimal .silent .grant := by
      intro r
      cases r
      · exact h
      · exact le_rfl
    exact Reply.noConfusion ((rule _ _).mp opt)
  · by_contra! h
    have opt : v.Optimal .free .withhold := by
      intro r
      cases r
      · exact le_rfl
      · exact h
    exact Reply.noConfusion ((rule _ _).mp opt)

/-- If a description of the situation erases the difference between silence
and free petition, no decision rule using only that description is good. -/
theorem no_good_rule_of_same_observation {O : Type*} {v : Valuation} (hv : v.InRange)
    (observe : Petition → O) (same : observe .silent = observe .free) :
    ¬ ∃ rule : O → Reply, ∀ p, v.Optimal p (rule (observe p)) := by
  rintro ⟨rule, hg⟩
  have no := (optimal_iff_responsive hv .silent _).mp (hg .silent)
  have yes := (optimal_iff_responsive hv .free _).mp (hg .free)
  exact Reply.noConfusion (no.symm.trans ((congrArg rule same).trans yes))

/-- Knowledge is indexed by an evaluation time and a world. Character and
response rule belong to the agent and are fixed across both indices. -/
structure Agent (World : Type*) where
  character : Valuation
  respond : Petition → Reply
  knows : ℕ → World → Set World → Prop

namespace Agent

variable {W : Type*}

def Omniscient (a : Agent W) : Prop :=
  ∀ t w fact, a.knows t w fact ↔ w ∈ fact

def Good (a : Agent W) : Prop :=
  ∀ p, a.character.Optimal p (a.respond p)

/-- Extensional truth supplies a knowledge relation for every choice of worlds. -/
def partner (W : Type*) (v : Valuation) : Agent W where
  character := v
  respond := responsive
  knows := fun _ w fact => w ∈ fact

theorem partner_good (v : Valuation) (hv : v.InRange) : (partner W v).Good :=
  fun p => (optimal_iff_responsive hv p _).mpr rfl

theorem partner_good_omniscient (v : Valuation) (hv : v.InRange) (w : W) :
    (partner W v).Good ∧ (partner W v).Omniscient ∧
      ∀ t, (partner W v).knows t w {w} :=
  ⟨partner_good v hv, fun _ _ _ => Iff.rfl, fun _ => Set.mem_singleton w⟩

theorem response_forced {a : Agent W} (hg : a.Good) (hv : a.character.InRange) :
    a.respond = responsive := by
  funext p
  exact (optimal_iff_responsive hv p _).mp (hg p)

theorem knowledge_stable {a : Agent W} (hk : a.Omniscient) (s t : ℕ) (w : W) :
    a.knows s w = a.knows t w := by
  funext fact
  exact propext ((hk s w fact).trans (hk t w fact).symm)

/-- The singleton of either world distinguishes the two bodies of complete knowledge. -/
theorem knowledge_eq_iff {a : Agent W} (hk : a.Omniscient) (s t : ℕ) (x y : W) :
    a.knows s x = a.knows t y ↔ x = y := by
  constructor
  · intro heq
    have hx := (hk s x {x}).mpr (Set.mem_singleton x)
    rw [heq] at hx
    exact (Set.mem_singleton_iff.mp ((hk t y {x}).mp hx)).symm
  · rintro rfl
    exact knowledge_stable hk s t x

end Agent

/-- At the supplied world the agent knows its singleton at every time. Its
character fixes the response to each petition, and every good agent with that
character follows the same policy. -/
theorem nonCapriciousResponsiveness (W : Type*) (v : Valuation) (hv : v.InRange) (w : W) :
    ∃ a : Agent W, a.character = v ∧ a.Omniscient ∧ a.Good ∧
      a.respond .free = .grant ∧ a.respond .silent = .withhold ∧
      a.respond .unfree = .withhold ∧
      v.goodValue (outcome .silent .grant) < v.goodValue (outcome .free .grant) ∧
      (∀ t, a.knows t w {w}) ∧ (∀ s t x, a.knows s x = a.knows t x) ∧
      (∀ b : Agent W, b.character = v → b.Good → b.respond = a.respond) := by
  obtain ⟨hg, hk, hw⟩ := Agent.partner_good_omniscient v hv w
  obtain ⟨hi, hs⟩ := v.strict_rankings_iff.mpr hv
  refine ⟨Agent.partner W v, rfl, hk, hg, rfl, rfl, rfl, hi.trans hs, hw,
    Agent.knowledge_stable hk, ?_⟩
  intro b hb hgood
  exact Agent.response_forced hgood (hb.symm ▸ hv)

/-! ## Complete courses and open histories -/

abbrev Course := ℕ → Petition
abbrev History := List (Petition × Reply)

/-- A course fixes the entire sequence of petitions. A providential plan
assigns an optimal response at every date on that course. -/
def IsPlan (v : Valuation) (c : Course) (plan : ℕ → Reply) : Prop :=
  ∀ n, v.Optimal (c n) (plan n)

/-- The same course fixes one good plan. At every evaluation time, including
time zero, its actual responses at all dates are known. -/
theorem classicalProvidence {a : Agent Course} (hk : a.Omniscient) (hg : a.Good)
    (hv : a.character.InRange) (c : Course) :
    ∃ plan : ℕ → Reply, IsPlan a.character c plan ∧
      (∀ other, IsPlan a.character c other → other = plan) ∧
      ∀ t n, a.knows t c {w | a.respond (w n) = plan n} := by
  refine ⟨fun n => a.respond (c n), fun n => hg (c n), ?_, ?_⟩
  · intro other hplan
    funext n
    exact ((optimal_iff_responsive hv _ _).mp (hplan n)).trans
      (congrFun (Agent.response_forced hg hv) (c n)).symm
  · intro t n
    exact (hk t c _).mpr rfl

def allPetitions (_ : History) (_ : Petition) : Prop := True

/-- Events are stored newest first. Each event records an available petition
and the reply the rule actually gives to it. -/
inductive Reachable (rule : Petition → Reply) (allowed : History → Petition → Prop) : History → Prop
  | nil : Reachable rule allowed []
  | step {past p} : Reachable rule allowed past → allowed past p →
      Reachable rule allowed ((p, rule p) :: past)

def responseFrame (rule : Petition → Reply) (allowed := allPetitions) : KripkeFrame History where
  access past next := Reachable rule allowed past ∧
    ∃ p, allowed past p ∧ next = (p, rule p) :: past

def endsIn (r : Reply) : Set History := { h | match h with
  | [] => False
  | (_, last) :: _ => last = r }

def justResponse (v : Valuation) : Set History := { h | match h with
  | [] => False
  | (p, r) :: _ => v.Optimal p r }

/-- At a reachable past, both replies are possible if a free petition and a
non-inviting petition are available there. Every immediate continuation is good. -/
theorem openResponse {a : Agent History} (hk : a.Omniscient) (hg : a.Good)
    (hv : a.character.InRange) (t : ℕ) (past : History) {allowed : History → Petition → Prop}
    (reachable : Reachable a.respond allowed past) (free : allowed past .free)
    (other : ∃ p, allowed past p ∧ p ≠ .free) :
    let F := responseFrame a.respond allowed
    a.knows t past (F.box (justResponse a.character)) ∧
      a.knows t past (F.dia (endsIn .grant) ∩ F.dia (endsIn .withhold)) ∧
      ¬ a.knows t past (F.box (endsIn .grant)) ∧
      ¬ a.knows t past (F.box (endsIn .withhold)) := by
  dsimp only
  have rule := Agent.response_forced hg hv
  obtain ⟨p, hp, hne⟩ := other
  have yes : a.respond .free = .grant := congrFun rule .free
  have no : a.respond p = .withhold := by
    rw [rule]
    cases p with
    | silent | unfree => rfl
    | free => exact (hne rfl).elim
  have grantEdge : (responseFrame a.respond allowed).access past ((.free, a.respond .free) :: past) :=
    ⟨reachable, .free, free, rfl⟩
  have withholdEdge : (responseFrame a.respond allowed).access past ((p, a.respond p) :: past) :=
    ⟨reachable, p, hp, rfl⟩
  refine ⟨(hk _ _ _).mpr ?_, (hk _ _ _).mpr ⟨⟨_, grantEdge, yes⟩, ⟨_, withholdEdge, no⟩⟩, ?_, ?_⟩
  · rintro _ ⟨_, q, _, rfl⟩
    exact hg q
  · intro known
    have settled := (hk _ _ _).mp known
    have wrong : a.respond p = .grant := settled _ withholdEdge
    exact Reply.noConfusion (no.symm.trans wrong)
  · intro known
    have settled := (hk _ _ _).mp known
    have wrong : a.respond .free = .withhold := settled _ grantEdge
    exact Reply.noConfusion (yes.symm.trans wrong)

/-- The first n events of a prospective complete course and response plan. -/
def prefixHistory (c : Course) (plan : ℕ → Reply) : ℕ → History
  | 0 => []
  | n + 1 => (c n, plan n) :: prefixHistory c plan n

/-- Changing only the petition at a single date preserves the entire earlier
history. At that date every optimal pair of plans gives different replies. -/
theorem same_date_counterfactual {v : Valuation} (hv : v.InRange) (c : Course) (n : ℕ) :
    let invited := Function.update c n Petition.free
    let silent := Function.update c n Petition.silent
    (∀ m, m ≠ n → invited m = c m ∧ silent m = c m) ∧
      ∀ f g, IsPlan v invited f → IsPlan v silent g →
        prefixHistory invited f n = prefixHistory silent g n ∧ f n = .grant ∧ g n = .withhold := by
  dsimp only
  have unchanged (m : ℕ) (hm : m ≠ n) := And.intro
    (Function.update_of_ne hm Petition.free c) (Function.update_of_ne hm Petition.silent c)
  refine ⟨unchanged, ?_⟩
  intro f g hf hg
  have fr m := (optimal_iff_responsive hv _ _).mp (hf m)
  have gr m := (optimal_iff_responsive hv _ _).mp (hg m)
  have past (k : ℕ) (hk : k ≤ n) :
      prefixHistory (Function.update c n .free) f k =
        prefixHistory (Function.update c n .silent) g k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      obtain ⟨hf', hg'⟩ := unchanged k (by omega)
      simp only [prefixHistory, ih (by omega), fr k, gr k, hf', hg']
  exact ⟨past n le_rfl, by simpa only [Function.update_self, responsive] using fr n,
    by simpa only [Function.update_self, responsive] using gr n⟩

/-- The complete plans that are good at every date are exactly the infinite
paths through the open frame over the given course of petitions. -/
theorem plan_iff_path {W : Type*} {a : Agent W} (hg : a.Good)
    (hv : a.character.InRange) (c : Course) (plan : ℕ → Reply) :
    IsPlan a.character c plan ↔ ∀ n, (responseFrame a.respond).access
      (prefixHistory c plan n) (prefixHistory c plan (n + 1)) := by
  have rule := Agent.response_forced hg hv
  constructor
  · intro h
    have reply (n : ℕ) : plan n = a.respond (c n) := by
      rw [rule]
      exact (optimal_iff_responsive hv _ _).mp (h n)
    have reached (n : ℕ) : Reachable a.respond allPetitions (prefixHistory c plan n) := by
      induction n with
      | zero => exact .nil
      | succ n ih =>
        rw [prefixHistory, reply n]
        exact .step ih trivial
    intro n
    exact ⟨reached n, c n, trivial, by rw [prefixHistory, reply n]⟩
  · intro h n
    obtain ⟨_, p, _, hp⟩ := h n
    obtain ⟨hpet, hreply⟩ : c n = p ∧ plan n = a.respond p := by
      simpa [prefixHistory] using hp
    rw [← hpet] at hreply
    exact hreply ▸ hg (c n)

/-! ## Witnesses and limits -/

namespace Examples

/-- One disclosed fact and one usable exit give a concrete participation test. -/
def invitation (asks : Bool) : Agreement Unit Unit where
  facts := Set.univ
  material := Set.univ
  disclosed := Set.univ
  understood := True
  assented := asks = true
  exits := Set.univ
  usable := Set.univ
  reprisals := ∅

/-- The same offer realizes free assent, silence, or assent under threat.
Only the last case changes the protection attached to the offered exit. -/
theorem three_petition_states :
    petitionOf (invitation true) = .free ∧
      petitionOf (invitation false) = .silent ∧
      petitionOf { invitation true with reprisals := Set.univ } = .unfree := by
  refine ⟨(petitionOf_free_iff _).mpr ?_, ?_, ?_⟩
  · exact ⟨rfl, trivial, fun _ h => h, fun _ h => h.2,
      ⟨(), trivial, trivial⟩, disjoint_bot_right⟩
  · have hs : ¬ (invitation false).assented := Bool.noConfusion
    have hf : ¬ (invitation false).Free := fun h => hs h.assent
    simp [petitionOf, hf, hs]
  · apply threatened_request_is_unfree (x := ())
    · rfl
    · trivial
    · trivial

def sharedGood : Valuation := ⟨2, 5, 1⟩

/-- A single fixed course contains both responses. Its preknown plan is also
a path through a frame allowing both next outcomes after every prefix. -/
theorem both_trajectories_realized :
    let c : Course := fun n => if n = 0 then .silent else .free
    let a := Agent.partner Course sharedGood
    let b := Agent.partner History sharedGood
    ∃ plan : ℕ → Reply, IsPlan sharedGood c plan ∧
      plan 0 = .withhold ∧ plan 1 = .grant ∧
      (∀ n, a.knows 0 c {w | a.respond (w n) = plan n}) ∧
      (∀ n, (responseFrame b.respond).access
        (prefixHistory c plan n) (prefixHistory c plan (n + 1))) ∧
      (∀ past, Reachable b.respond allPetitions past →
        b.knows 0 past ((responseFrame b.respond).dia (endsIn .grant) ∩
        (responseFrame b.respond).dia (endsIn .withhold))) := by
  dsimp only
  let c : Course := fun n => if n = 0 then .silent else .free
  have range : sharedGood.InRange := by
    change -(1 : ℤ) < 2 ∧ (2 : ℤ) < 5
    decide
  have hg := Agent.partner_good (W := Course) sharedGood range
  obtain ⟨hbg, hbk, _⟩ := Agent.partner_good_omniscient sharedGood range ([] : History)
  let plan := fun n => responsive (c n)
  have hp : IsPlan sharedGood c plan := fun n => hg (c n)
  exact ⟨plan, hp, rfl, rfl, fun _ => rfl, (plan_iff_path hbg range c plan).mp hp,
    fun past reachable =>
      (openResponse hbk hbg range 0 past reachable trivial ⟨.silent, trivial, by decide⟩).2.1⟩

/-- Valuing partnership can coexist with an overriding material reason to
give unasked. At the exact threshold, withholding and granting tie. -/
theorem gain_alone_insufficient :
    (∃ v : Valuation, v.goodValue .imposedGift < v.goodValue .sharedGift ∧
      ¬ v.Optimal .silent .withhold) ∧
    (∃ v : Valuation, v.goodValue .imposedGift < v.goodValue .sharedGift ∧
      v.Optimal .silent .withhold ∧ v.Optimal .silent .grant) := by
  constructor
  · refine ⟨⟨4, 2, 1⟩, by decide, fun h => ?_⟩
    exact (by decide : ¬ ((4 : ℤ) - 2 ≤ 0)) (h .grant)
  · refine ⟨⟨2, 2, 1⟩, by decide, ?_, ?_⟩ <;> intro r <;> cases r <;> decide

end Examples

end DDF.Theology.PrayerPetitionAndProvidentialInteraction
