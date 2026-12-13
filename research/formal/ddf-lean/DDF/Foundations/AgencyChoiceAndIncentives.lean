import DDF.Foundations.OrderAndLattices
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Linarith

/-!
# Agency, choice and incentives

A review game conditional on a true adverse fact, a finite welfare comparison, and
holder-specific releases of remedies. Institutional rights constrain the principal's
strategy space. Preferences, standing requirements and authority to waive are separate inputs.
-/

namespace DDF.Foundations.AgencyChoiceAndIncentives

open scoped BigOperators

noncomputable section

/-! ## Independent review -/

/-- Each lever can be exercised unilaterally in the inquiry under consideration. -/
inductive Lever
  | budget | evidence | retaliation
  deriving DecidableEq

instance : Fintype Lever where
  elems := {.budget, .evidence, .retaliation}
  complete l := by cases l <;> simp

/-- An action beats every other action against each possible response. With a single
available action the universal comparison is vacuous. -/
def StrictDominance {Action Response Value : Type*} [LT Value]
    (payoff : Action → Response → Value) (a : Action) : Prop :=
  ∀ response b, b ≠ a → payoff b response < payoff a response

/-- Roles are already separated. Rights record practical control over another actor's inquiry. -/
structure Review (Actor : Type*) where
  principal : Actor
  investigator : Actor
  recused : principal ≠ investigator
  /-- Effective control includes every intervention the actor can compel through others. -/
  rights : Actor → Actor → Set Lever

namespace Review

variable {Actor : Type*} (R : Review Actor)

/-- The levers still available to the investigated principal. -/
abbrev controls := R.rights R.principal R.investigator

/-- The principal stands aside or commits to exercising one available lever. -/
abbrev Policy := Option R.controls

/-- The investigator knows the adverse fact and chooses whether to file it. -/
inductive Filing
  | file | withhold
  deriving DecidableEq

/-- Withdrawing indispensable funding or evidence blocks publication. A threat leaves it open. -/
def recordOpen : R.Policy → Bool
  | none => true
  | some ⟨.retaliation, _⟩ => true
  | some ⟨.budget, _⟩ | some ⟨.evidence, _⟩ => false

/-- Whether the principal has committed to a reprisal for filing. -/
def threatens : R.Policy → Bool
  | some ⟨.retaliation, _⟩ => true
  | _ => false

/-- The public adverse finding requires both filing and a functioning publication route. -/
def recorded (a : R.Policy) : Filing → Bool
  | .file => R.recordOpen a
  | .withhold => false

/-- Investigator utility credits a recorded truth, charges for attempting to file, and
charges an additional loss for filing under a credible threat. -/
def investigatorPayoff (credit effort reprisal : ℝ) (a : R.Policy) : Filing → ℝ
  | .withhold => 0
  | .file => (if R.recordOpen a then credit else 0) - effort -
      (if R.threatens a then reprisal else 0)

/-- Principal utility includes a private policy return and liability for a recorded finding. -/
def principalPayoff (privateReturn : R.Policy → ℝ) (liability : ℝ)
    (a : R.Policy) (response : R.Policy → Filing) : ℝ :=
  privateReturn a - (if R.recorded a (response a) then liability else 0)

/-- Dominance is against all contingent responses, including off-path behavior. -/
def StrictlyDominant (privateReturn : R.Policy → ℝ) (liability : ℝ) (a : R.Policy) : Prop :=
  StrictDominance (R.principalPayoff privateReturn liability) a

/-- Exact threshold for a credible reprisal to induce silence. Equality permits a tie. -/
theorem retaliation_prefers_silence_iff (h : Lever.retaliation ∈ R.controls)
    (credit effort reprisal : ℝ) :
    let u := R.investigatorPayoff credit effort reprisal (some ⟨.retaliation, h⟩)
    u .file < u .withhold ↔ credit < effort + reprisal := by
  dsimp [investigatorPayoff, recordOpen, threatens]
  constructor <;> intro h' <;> linarith

/-- A hard veto wastes filing effort. For a reprisal, the penalty must outweigh the
net return to a successful filing. -/
theorem control_prefers_silence (c : R.controls) {credit effort reprisal : ℝ}
    (he : 0 < effort) (hr : credit < effort + reprisal) :
    let u := R.investigatorPayoff credit effort reprisal (some c)
    u .file < u .withhold := by
  obtain ⟨c, hc⟩ := c
  cases c <;> dsimp [investigatorPayoff, recordOpen, threatens] <;> linarith

/-- At a retained lever meeting these bounds every best response withholds. -/
theorem best_response_suppresses (c : R.controls) {credit effort reprisal : ℝ}
    (he : 0 < effort) (hr : credit < effort + reprisal) (r : Filing)
    (hb : IsMaxOn (R.investigatorPayoff credit effort reprisal (some c)) Set.univ r) :
    r = .withhold ∧ R.recorded (some c) r = false := by
  cases r with
  | file =>
    exact False.elim ((R.control_prefers_silence c he hr).not_ge
      (isMaxOn_iff.mp hb .withhold (Set.mem_univ _)))
  | withhold => exact ⟨rfl, rfl⟩

/-- Exact private advantage required for dominance. A veto eliminates exposure under
the chosen policy. A reprisal leaves the entire liability at stake if the investigator files. -/
theorem strictlyDominant_iff {privateReturn : R.Policy → ℝ} {liability : ℝ}
    (hl : 0 ≤ liability) (a : R.Policy) :
    R.StrictlyDominant privateReturn liability a ↔ ∀ b, b ≠ a →
      privateReturn b + (if R.recordOpen a then liability else 0) < privateReturn a := by
  classical
  constructor
  · intro h b hb
    have hw := h (fun x => if x = a then .file else .withhold) b hb
    simpa [principalPayoff, hb, recorded, lt_sub_iff_add_lt] using hw
  · intro h response b hb
    have hgap := h b hb
    unfold principalPayoff
    cases hresp : response a <;> cases ho : R.recordOpen a <;>
      cases R.recorded b (response b) <;> simp [recorded, ho] at * <;> linarith

/-- Unrestricted private returns can reward any designated policy, including standing aside. -/
theorem exists_privateReturn_strictlyDominant {liability : ℝ} (hl : 0 ≤ liability)
    (a : R.Policy) : ∃ income, R.StrictlyDominant income liability a := by
  classical
  refine ⟨fun b => if b = a then liability + 1 else 0, (R.strictlyDominant_iff hl a).2 ?_⟩
  intro b hb
  cases R.recordOpen a <;> simp [hb]
  linarith

/-- A private bonus can select a suppression policy. At that policy the investigator's
own payoffs make withholding uniquely optimal, while ordinary filing is profitable. -/
theorem exists_dominant_suppression
    (h : Lever.budget ∈ R.controls ∨ Lever.evidence ∈ R.controls ∨
      Lever.retaliation ∈ R.controls) {liability : ℝ} (hl : 0 ≤ liability) :
    ∃ (c : R.controls) (privateReturn : R.Policy → ℝ),
      R.StrictlyDominant privateReturn liability (some c) ∧
      R.investigatorPayoff 2 1 2 none .withhold < R.investigatorPayoff 2 1 2 none .file ∧
      ∀ r, IsMaxOn (R.investigatorPayoff 2 1 2 (some c)) Set.univ r ↔
        r = .withhold ∧ R.recorded (some c) r = false := by
  classical
  have hc : R.controls.Nonempty := by
    rcases h with hb | he | hr
    · exact ⟨_, hb⟩
    · exact ⟨_, he⟩
    · exact ⟨_, hr⟩
  obtain ⟨l, hl'⟩ := hc
  let c : R.controls := ⟨l, hl'⟩
  obtain ⟨income, hdom⟩ := R.exists_privateReturn_strictlyDominant hl (some c)
  refine ⟨c, income, hdom, ?_, ?_⟩
  · norm_num [investigatorPayoff, recordOpen, threatens]
  · intro r
    constructor
    · exact R.best_response_suppresses c (by norm_num) (by norm_num) r
    · rintro ⟨rfl, _⟩
      apply isMaxOn_iff.mpr
      intro other _
      cases other with
      | file => exact (R.control_prefers_silence c (by norm_num) (by norm_num)).le
      | withhold => exact le_rfl

/-- With equal private returns, an always-silent response ties intervention and recusal.
Avoiding liability alone cannot make any intervention strictly dominant. -/
theorem no_strict_dominance_of_equal_returns (c : R.controls) (income liability : ℝ) :
    ¬ R.StrictlyDominant (fun _ => income) liability (some c) := by
  intro h
  have hlt := h (fun _ => .withhold) none (by simp)
  exact (lt_irrefl _ hlt)

/-- With strong enough threats and profitable ordinary filing, this contingent plan
files exactly when the principal stands aside. -/
def fileUnlessControlled : R.Policy → Filing
  | none => .file
  | some _ => .withhold

/-- Backward induction in the investigator's subgames identifies a unique contingent plan. -/
theorem optimal_response_iff {credit effort reprisal : ℝ} (he : 0 < effort)
    (hc : effort < credit) (hr : credit < effort + reprisal) (response : R.Policy → Filing) :
    (∀ a, IsMaxOn (R.investigatorPayoff credit effort reprisal a) Set.univ (response a)) ↔
      response = R.fileUnlessControlled := by
  constructor
  · intro h
    funext a
    cases a with
    | none =>
      have hfile := isMaxOn_iff.mp (h none) .file (Set.mem_univ _)
      cases hr' : response none with
      | file => rfl
      | withhold =>
        rw [hr'] at hfile
        dsimp [investigatorPayoff, recordOpen, threatens] at hfile
        linarith
    | some c => exact (R.best_response_suppresses c he hr _ (h (some c))).1
  · rintro rfl a
    apply isMaxOn_iff.mpr
    intro r _
    cases a with
    | none =>
      cases r <;> dsimp [fileUnlessControlled, investigatorPayoff, recordOpen, threatens] <;> linarith
    | some c =>
      cases r with
      | file => exact (R.control_prefers_silence c he hr).le
      | withhold => exact le_rfl

/-- When intervention costs less than the liability it avoids, every optimal principal
policy intervenes against the optimal contingent plan, even when intervention has a cost.
The witness makes the comparison with standing aside nonvacuous. -/
theorem optimal_costly_intervention_iff (available : R.controls) {cost liability : ℝ}
    (hnet : cost < liability) (a : R.Policy) :
    let income : R.Policy → ℝ := fun b => if b.isSome then -cost else 0
    IsMaxOn (fun b => R.principalPayoff income liability b R.fileUnlessControlled) Set.univ a ↔
      a.isSome = true := by
  dsimp only
  cases a with
  | none =>
    constructor
    · intro h
      have hc := isMaxOn_iff.mp h (some available) (Set.mem_univ _)
      simp [principalPayoff, fileUnlessControlled, recorded, recordOpen] at hc
      linarith
    · simp
  | some c =>
    refine ⟨fun _ => rfl, fun _ => isMaxOn_iff.mpr ?_⟩
    intro b _
    cases b <;> simp [principalPayoff, fileUnlessControlled, recorded, recordOpen, hnet.le]

/-- With a positive intervention cost below liability, an optimal contingent response
and an optimal principal policy coexist. Every such pair suppresses the finding,
even though intervention earns strictly less private income than standing aside. -/
theorem costly_suppression_by_backward_induction (available : R.controls)
    {credit effort reprisal cost liability : ℝ} (he : 0 < effort) (hc : effort < credit)
    (hr : credit < effort + reprisal) (hcost : 0 < cost) (hnet : cost < liability) :
    let income : R.Policy → ℝ := fun a => if a.isSome then -cost else 0
    let optimal := fun (a : R.Policy) (response : R.Policy → Filing) =>
      (∀ b, IsMaxOn (R.investigatorPayoff credit effort reprisal b) Set.univ (response b)) ∧
      IsMaxOn (fun b => R.principalPayoff income liability b response) Set.univ a
    (∃ a response, optimal a response) ∧ ∀ a response, optimal a response →
      income a < income none ∧ response none = .file ∧
      response a = .withhold ∧ R.recorded a (response a) = false := by
  dsimp only
  constructor
  · exact ⟨some available, R.fileUnlessControlled,
      (R.optimal_response_iff he hc hr _).2 rfl,
      (R.optimal_costly_intervention_iff available hnet _).2 rfl⟩
  · rintro a response ⟨hinv, hprincipal⟩
    obtain rfl := (R.optimal_response_iff he hc hr response).1 hinv
    have ha := (R.optimal_costly_intervention_iff available hnet a).1 hprincipal
    cases a with
    | none => contradiction
    | some c => exact ⟨neg_lt_zero.mpr hcost, rfl, rfl, rfl⟩

/-- Robust accountability requires successful, incentive-compatible adverse reporting
under every authorized policy, for all investigators with profitable ordinary filing. -/
def RobustTruthful : Prop :=
  ∀ credit effort reprisal : ℝ, 0 < effort → effort < credit → 0 ≤ reprisal →
    ∀ a : R.Policy, IsMaxOn (R.investigatorPayoff credit effort reprisal a) Set.univ .file ∧
      R.recorded a .file = true

/-- The three protections are jointly necessary and sufficient for robust truthful
reporting in this game. The necessity direction uses a single adverse payoff profile. -/
theorem robustTruthful_iff : R.RobustTruthful ↔
    Lever.budget ∉ R.controls ∧ Lever.evidence ∉ R.controls ∧
      Lever.retaliation ∉ R.controls := by
  constructor
  · intro h
    have absent (l : Lever) (hl : l ∈ R.controls) : False := by
      let c : R.controls := ⟨l, hl⟩
      have hb := (h 2 1 2 (by norm_num) (by norm_num) (by norm_num) (some c)).1
      exact (R.control_prefers_silence c (by norm_num) (by norm_num)).not_ge
        (isMaxOn_iff.mp hb .withhold (Set.mem_univ _))
    exact ⟨absent _, absent _, absent _⟩
  · rintro ⟨hb, he, hr⟩ credit effort reprisal _ hce _ (_ | ⟨c, hc⟩)
    · refine ⟨isMaxOn_iff.mpr ?_, rfl⟩
      intro r _
      cases r <;> dsimp [investigatorPayoff, recordOpen, threatens] <;> linarith
    · cases c with
      | budget => exact (hb hc).elim
      | evidence => exact (he hc).elim
      | retaliation => exact (hr hc).elim

/-- A recused principal permits robust reporting exactly when effective control is empty. -/
theorem robustTruthful_iff_controls_empty : R.RobustTruthful ↔ R.controls = ∅ := by
  rw [R.robustTruthful_iff, Set.eq_empty_iff_forall_notMem]
  exact ⟨fun ⟨hb, he, hr⟩ l => by cases l <;> assumption, fun h => ⟨h _, h _, h _⟩⟩

/-- Build effective rights from direct intervention and chains of enforceable commands.
The reflexive path includes the principal's own rights. -/
def ofDelegation (p i : Actor) (separate : p ≠ i) (compels : Actor → Actor → Prop)
    (direct : Actor → Actor → Set Lever) : Review Actor where
  principal := p
  investigator := i
  recused := separate
  rights a b := {l | ∃ d, Relation.ReflTransGen compels a d ∧ l ∈ direct d b}

/-- A delegated review is robust precisely when no reachable actor can intervene. -/
theorem robustTruthful_ofDelegation_iff (p i : Actor) (separate : p ≠ i)
    (compels : Actor → Actor → Prop) (direct : Actor → Actor → Set Lever) :
    (ofDelegation p i separate compels direct).RobustTruthful ↔
      ∀ d, Relation.ReflTransGen compels p d → direct d i = ∅ := by
  rw [robustTruthful_iff_controls_empty, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h d path
    exact Set.eq_empty_iff_forall_notMem.mpr fun l hl => h l ⟨d, path, hl⟩
  · rintro h l ⟨d, path, hl⟩
    exact Set.eq_empty_iff_forall_notMem.mp (h d path) l hl

/-- A recused principal has no direct lever over the investigator. Compelling an
intermediary who holds any one lever suffices to defeat robust reporting. -/
theorem capture_through_intermediary (l : Lever) :
    ∃ (direct : Fin 3 → Fin 3 → Set Lever) (compels : Fin 3 → Fin 3 → Prop),
      direct 0 2 = ∅ ∧ direct 1 2 = {l} ∧
      (Review.mk 0 2 (by decide) direct).RobustTruthful ∧
      ¬ (ofDelegation 0 2 (by decide) compels direct).RobustTruthful := by
  let direct (a b : Fin 3) : Set Lever := if a = 1 ∧ b = 2 then {l} else ∅
  let compels (a b : Fin 3) := a = 0 ∧ b = 1
  have h02 : direct 0 2 = ∅ := ite_eq_right (by decide)
  have h12 : direct 1 2 = {l} := ite_eq_left ⟨rfl, rfl⟩
  refine ⟨direct, compels, h02, h12, (robustTruthful_iff_controls_empty _).2 h02, ?_⟩
  intro h
  have path : Relation.ReflTransGen compels 0 1 := .single ⟨rfl, rfl⟩
  have empty := (robustTruthful_ofDelegation_iff ..).1 h 1 path
  exact Set.eq_empty_iff_forall_notMem.mp empty l (h12 ▸ Set.mem_singleton l)

end Review

/-! ## Bearer floors on finite populations -/

section Welfare

variable {ι : Type*}

/-- Each member of the population meets the given standing requirement. -/
abbrev FloorOn {α : Type*} [LE α] (s : Finset ι) (floor : α) (u : ι → α) : Prop :=
  DDF.Foundations.OrderAndLattices.FloorOn s floor u

@[simp] theorem floorOn_univ {α : Type*} [LE α] [Fintype ι] {floor : α} {u : ι → α} :
    FloorOn Finset.univ floor u ↔ ∀ i, floor ≤ u i := by simp [FloorOn]

/-- Exact tradeoff for arbitrary profiles. The aggregate prefers the second profile
precisely when the rest of the population gains more than this bearer loses. -/
theorem sum_lt_iff_loss_lt_others_gain [DecidableEq ι] {s : Finset ι} {a : ι}
    (ha : a ∈ s) (u v : ι → ℝ) :
    (∑ i ∈ s, u i) < ∑ i ∈ s, v i ↔
      u a - v a < ∑ i ∈ s.erase a, (v i - u i) := by
  rw [Finset.sum_sub_distrib, ← s.sum_erase_add u ha, ← s.sum_erase_add v ha]
  constructor <;> intro h <;> linarith

/-- For any designated bearer, prescribed depth below the floor, and positive total
gain, a transfer to one other member realizes both quantities. Everyone else weakly
improves relative to the initial feasible profile. -/
theorem exists_sacrifice_with_gain {s : Finset ι} (hn : 2 ≤ s.card) {a : ι} (ha : a ∈ s)
    {u : ι → ℝ} {floor depth gain : ℝ} (hu : FloorOn s floor u)
    (hd : 0 < depth) (hg : 0 < gain) :
    ∃ v : ι → ℝ, v a = floor - depth ∧ (∀ i, i ≠ a → u i ≤ v i) ∧
      (∑ i ∈ s, v i) = (∑ i ∈ s, u i) + gain := by
  classical
  obtain ⟨b, hb, hba⟩ := s.exists_mem_ne hn a
  let v (i : ι) := u i + (if i = a then floor - depth - u a else 0) +
    (if i = b then u a - (floor - depth) + gain else 0)
  refine ⟨v, ?_, ?_, ?_⟩
  · simp [v, hba.symm]
  · intro i hi
    by_cases hib : i = b
    · simp [v, hib, hba]
      linarith [hu a ha]
    · simp [v, hi, hib]
  · simp only [v, Finset.sum_add_distrib, Finset.sum_ite_eq', ha, hb, ite_true]
    linarith

/-- A two-option feasible menu has a unique sum maximizer and a different unique
floor-feasible profile. The discrepancy is about choice on a menu, even when a safe
alternative exists. -/
theorem exists_menu_conflict {s : Finset ι} (hn : 2 ≤ s.card) {a : ι} (ha : a ∈ s)
    {u : ι → ℝ} {floor : ℝ} (hu : FloorOn s floor u) :
    ∃ v : ι → ℝ, v a < floor ∧
      (∀ w ∈ ({u, v} : Set (ι → ℝ)), IsMaxOn (fun x => ∑ i ∈ s, x i) {u, v} w ↔ w = v) ∧
      {w ∈ ({u, v} : Set (ι → ℝ)) | FloorOn s floor w} = {u} := by
  obtain ⟨v, hva, _, hsum⟩ := exists_sacrifice_with_gain hn ha hu
    (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 1 by norm_num)
  have hv : v a < floor := by linarith
  have hlt : (∑ i ∈ s, u i) < ∑ i ∈ s, v i := by linarith
  refine ⟨v, hv, ?_, ?_⟩
  · intro w hw
    constructor
    · intro hmax
      rcases hw with rfl | hv'
      · exact (hlt.not_ge (isMaxOn_iff.mp hmax v (by simp))).elim
      · exact hv'
    · rintro rfl
      apply isMaxOn_iff.mpr
      rintro x (rfl | hx)
      · exact hlt.le
      · exact le_of_eq (congrArg (fun w => ∑ i ∈ s, w i) hx)
  · ext w
    change ((w = u ∨ w = v) ∧ FloorOn s floor w) ↔ w = u
    constructor
    · rintro ⟨h | rfl, hfloor⟩
      · exact h
      · exact (hv.not_ge (hfloor a ha)).elim
    · rintro rfl
      exact ⟨Or.inl rfl, hu⟩

/-- Utilities use a common cardinal scale and equal weights. No choice rule on pairs
of these real profiles can always select a menu member,
maximize its sum, and meet the floor whenever a menu member meets it. -/
theorem no_floor_preserving_sum_selector {s : Finset ι} (hn : 2 ≤ s.card) (floor : ℝ) :
    ¬ ∃ choose : (ι → ℝ) → (ι → ℝ) → (ι → ℝ), ∀ u v,
      choose u v ∈ ({u, v} : Set (ι → ℝ)) ∧
      IsMaxOn (fun x => ∑ i ∈ s, x i) {u, v} (choose u v) ∧
      ((FloorOn s floor u ∨ FloorOn s floor v) → FloorOn s floor (choose u v)) := by
  rintro ⟨choose, hchoose⟩
  obtain ⟨a, ha, _, _, _⟩ := Finset.one_lt_card.mp hn
  let u : ι → ℝ := fun _ => floor
  have hu : FloorOn s floor u := fun _ _ => le_rfl
  obtain ⟨v, hv, hmax, _⟩ := exists_menu_conflict hn ha hu
  obtain ⟨hmem, hopt, hsafe⟩ := hchoose u v
  have hfloor := hsafe (Or.inl hu) a ha
  rw [(hmax _ hmem).mp hopt] at hfloor
  exact hv.not_ge hfloor

end Welfare

/-! ## Consent and scoped releases -/

/-- Disclosure lists affirmative factual assertions. Material true facts must be
disclosed, and every disclosed assertion must be true. Exits are concrete alternatives. -/
structure Agreement (Fact Exit : Type*) where
  facts : Set Fact
  material : Set Fact
  disclosed : Set Fact
  understood : Prop
  assented : Prop
  exits : Set Exit
  usable : Set Exit
  reprisals : Set Exit

/-- Free agreement to the proposal requires informed assent, an available usable exit,
and protection against punishment for declining through an offered exit. -/
structure Agreement.Free {Fact Exit : Type*} (a : Agreement Fact Exit) : Prop where
  assent : a.assented
  informed : a.understood
  truthful : a.disclosed ⊆ a.facts
  complete : a.material ∩ a.facts ⊆ a.disclosed
  exit : (a.exits ∩ a.usable).Nonempty
  noReprisal : Disjoint a.exits a.reprisals

/-- The no-reprisal field rules out every threatened offered exit. -/
theorem Agreement.not_free_of_reprisal {Fact Exit : Type*} {a : Agreement Fact Exit}
    {x : Exit} (hx : x ∈ a.exits) (hr : x ∈ a.reprisals) : ¬ a.Free :=
  fun h => Set.disjoint_left.mp h.noReprisal hx hr

/-- Starting from a free agreement, adding threats preserves free agreement exactly
when every newly threatened exit is outside the offer. -/
theorem Agreement.free_add_reprisals_iff {Fact Exit : Type*} {a : Agreement Fact Exit}
    (h : a.Free) (threatened : Set Exit) :
    ({ a with reprisals := a.reprisals ∪ threatened } : Agreement Fact Exit).Free ↔
      Disjoint a.exits threatened :=
  ⟨fun h' => (Set.disjoint_union_right.mp h'.noReprisal).2,
    fun hd => { h with noReprisal := Set.disjoint_union_right.mpr ⟨h.noReprisal, hd⟩ }⟩

/-- A remedy owed by reason of a particular incident. The occurrence distinguishes
successive obligations with the same bearer, incident and remedy. -/
structure Claim (Person Wrong Remedy : Type*) where
  bearer : Person
  wrong : Wrong
  remedy : Remedy
  occurrence : ℕ
  deriving DecidableEq

/-- Remove a specified scope from a set of outstanding obligations. -/
def removeScope {C : Type*} (owed scope : Set C) : Set C := owed \ scope

/-- Issuances and discharges are recorded separately. Every issued obligation has a
recorded incident and an occurrence below the next available serial number. -/
@[ext] structure Ledger (Person Wrong Remedy : Type*) where
  history : Set (Person × Wrong)
  nextOccurrence : ℕ
  issued : Set (Claim Person Wrong Remedy)
  discharged : Set (Claim Person Wrong Remedy)
  recorded : ∀ c ∈ issued, (c.bearer, c.wrong) ∈ history
  beforeNext : ∀ c ∈ issued, c.occurrence < nextOccurrence
  discharged_issued : discharged ⊆ issued

namespace Ledger

variable {Person Wrong Remedy : Type*} (L : Ledger Person Wrong Remedy)

/-- Issued occurrences remain outstanding until discharged. -/
def owed : Set (Claim Person Wrong Remedy) := L.issued \ L.discharged

theorem owed_recorded {c} (hc : c ∈ L.owed) : (c.bearer, c.wrong) ∈ L.history :=
  L.recorded c hc.1

/-- The key assigned on the next issuance, including reinstatement of the same remedy. -/
def freshClaim (p : Person) (w : Wrong) (r : Remedy) : Claim Person Wrong Remedy :=
  ⟨p, w, r, L.nextOccurrence⟩

theorem freshClaim_not_issued (p : Person) (w : Wrong) (r : Remedy) :
    L.freshClaim p w r ∉ L.issued := fun hi => (lt_irrefl _) (L.beforeNext _ hi)

/-- Issue a fresh occurrence and record its incident. Earlier discharges remain in force
for their original occurrences. -/
def issue (p : Person) (w : Wrong) (r : Remedy) : Ledger Person Wrong Remedy where
  history := insert (p, w) L.history
  nextOccurrence := L.nextOccurrence + 1
  issued := insert (L.freshClaim p w r) L.issued
  discharged := L.discharged
  recorded c hc := by
    rcases hc with rfl | hc
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (L.recorded c hc)
  beforeNext c hc := by
    rcases hc with rfl | hc
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (L.beforeNext c hc)
  discharged_issued _ hc := Set.mem_insert_of_mem _ (L.discharged_issued hc)

theorem freshClaim_owed_issue (p : Person) (w : Wrong) (r : Remedy) :
    L.freshClaim p w r ∈ (L.issue p w r).owed :=
  ⟨Set.mem_insert _ _, fun h => L.freshClaim_not_issued p w r (L.discharged_issued h)⟩

/-- Record the discharge of the issued occurrences in a scope. -/
def discharge (s : Set (Claim Person Wrong Remedy)) : Ledger Person Wrong Remedy :=
  { L with
    discharged := L.discharged ∪ (L.issued ∩ s)
    discharged_issued := fun _ h => h.elim (fun hc => L.discharged_issued hc) And.left }

theorem owed_discharge (s : Set (Claim Person Wrong Remedy)) :
    (L.discharge s).owed = removeScope L.owed s := by
  ext c
  change (_ ∧ ¬ (_ ∨ _ ∧ _)) ↔ (_ ∧ ¬ _) ∧ ¬ _
  tauto

theorem discharge_discharge (s t : Set (Claim Person Wrong Remedy)) :
    (L.discharge s).discharge t = L.discharge (s ∪ t) := by
  apply Ledger.ext <;> try rfl
  change (L.discharged ∪ (L.issued ∩ s)) ∪ (L.issued ∩ t) = L.discharged ∪ (L.issued ∩ (s ∪ t))
  rw [Set.union_assoc, Set.inter_union_distrib_left]

end Ledger

/-- A signed record identifies its signer, the incident, the exact proposed set of
occurrences, and the circumstances in which the signer assented. -/
structure SignedRelease (Person Wrong Remedy Fact Exit : Type*) where
  signer : Person
  incident : Wrong
  scope : Set (Claim Person Wrong Remedy)
  terms : Agreement Fact Exit
  incidentScoped : ∀ c ∈ scope, c.wrong = incident

/-- The policy and signed records available at a ledger snapshot. Validation checks
the proposed occurrences against what was outstanding at signing. -/
structure ReleasePolicy (Person Wrong Remedy Fact Exit : Type*) where
  atSigning : Ledger Person Wrong Remedy
  signed : Set (SignedRelease Person Wrong Remedy Fact Exit)
  waivable : Set (Claim Person Wrong Remedy)

namespace ReleasePolicy

variable {Person Wrong Remedy Fact Exit : Type*} (P : ReleasePolicy Person Wrong Remedy Fact Exit)

/-- A matching signed act of free assent and authority over every outstanding occurrence
in its scope certify a release. -/
structure Valid (signer : Person) (scope : Set (Claim Person Wrong Remedy)) : Prop where
  approved : ∃ e ∈ P.signed, e.signer = signer ∧ e.scope = scope ∧ e.terms.Free
  within : scope ⊆ P.waivable
  holder : ∀ c ∈ scope, c.bearer = signer
  outstanding : scope ⊆ P.atSigning.owed

variable {P} {p q : Person} {s t : Set (Claim Person Wrong Remedy)}

/-- A register containing one assent can certify only the signer and scope of that act. -/
theorem Valid.matches_only_assent (h : P.Valid p s) {e} (onlyAct : P.signed = {e}) :
    p = e.signer ∧ s = e.scope := by
  obtain ⟨a, ha, hp, hs, _⟩ := h.approved
  rw [onlyAct, Set.mem_singleton_iff] at ha
  exact ha ▸ ⟨hp.symm, hs.symm⟩

/-- Apply a certified release to the outstanding occurrences. -/
def Valid.release (_h : P.Valid p s) (L : Ledger Person Wrong Remedy) : Ledger Person Wrong Remedy :=
  L.discharge s

/-- History projection for a certified discharge. -/
@[simp] theorem Valid.history_release (h : P.Valid p s) (L : Ledger Person Wrong Remedy) :
    (h.release L).history = L.history := rfl

theorem Valid.owed_release (h : P.Valid p s) (L : Ledger Person Wrong Remedy) :
    (h.release L).owed = removeScope L.owed s := L.owed_discharge s

@[simp] theorem Valid.mem_owed_release_iff (h : P.Valid p s) (L : Ledger Person Wrong Remedy)
    (c : Claim Person Wrong Remedy) : c ∈ (h.release L).owed ↔ c ∈ L.owed ∧ c ∉ s := by
  rw [h.owed_release]
  rfl

/-- The released occurrence leaves the outstanding set. Every distinct sibling retains
its prior status, including other remedies for the same bearer and incident. -/
theorem Valid.release_singleton {c : Claim Person Wrong Remedy} (h : P.Valid p {c})
    (L : Ledger Person Wrong Remedy) :
    (h.release L).history = L.history ∧
      ∀ d, d ∈ (h.release L).owed ↔ d ∈ L.owed ∧ d ≠ c :=
  ⟨h.history_release L, h.mem_owed_release_iff L⟩

/-- A signer cannot change another bearer's outstanding claims, even in a bulk release. -/
theorem Valid.owed_other_bearer (h : P.Valid p s) (L : Ledger Person Wrong Remedy)
    {d : Claim Person Wrong Remedy} (hd : d.bearer ≠ p) :
    d ∈ (h.release L).owed ↔ d ∈ L.owed := by
  rw [h.mem_owed_release_iff]
  exact ⟨And.left, fun hx => ⟨hx, fun hs => hd (h.holder d hs)⟩⟩

/-- Even a bulk release leaves the same bearer's claims from other incidents unchanged. -/
theorem Valid.owed_other_incident (h : P.Valid p s) (L : Ledger Person Wrong Remedy)
    {c d : Claim Person Wrong Remedy} (hc : c ∈ s) (hd : d.wrong ≠ c.wrong) :
    d ∈ (h.release L).owed ↔ d ∈ L.owed := by
  obtain ⟨e, _, _, rfl, _⟩ := h.approved
  rw [h.mem_owed_release_iff]
  exact ⟨And.left, fun hx => ⟨hx, fun hs =>
    hd ((e.incidentScoped d hs).trans (e.incidentScoped c hc).symm)⟩⟩

/-- Release, reissue, and replay the original certificate. The new occurrence survives
for every bearer, incident and remedy, including the very remedy just released. -/
theorem Valid.reissue_survives_replay (h : P.Valid p s) (L : Ledger Person Wrong Remedy)
    (later : P.atSigning.nextOccurrence ≤ L.nextOccurrence) (b : Person) (w : Wrong) (r : Remedy) :
    L.freshClaim b w r ∈ (h.release ((h.release L).issue b w r)).owed := by
  apply (h.mem_owed_release_iff ..).2
  refine ⟨(h.release L).freshClaim_owed_issue b w r, ?_⟩
  intro hs
  exact (Nat.not_lt_of_ge later) (P.atSigning.beforeNext _ (h.outstanding hs).1)

/-- Independent certificates remove the union without requiring a joint assent. -/
theorem Valid.release_release (hs : P.Valid p s) (ht : P.Valid q t) (L : Ledger Person Wrong Remedy) :
    ht.release (hs.release L) = L.discharge (s ∪ t) := L.discharge_discharge s t

/-- Certified releases commute, including when their scopes overlap. -/
theorem Valid.release_comm (hs : P.Valid p s) (ht : P.Valid q t) (L : Ledger Person Wrong Remedy) :
    ht.release (hs.release L) = hs.release (ht.release L) := by
  rw [hs.release_release ht, ht.release_release hs, Set.union_comm]

/-- Reapplying the same certified release leaves the ledger fixed. -/
theorem Valid.release_idempotent (h : P.Valid p s) (L : Ledger Person Wrong Remedy) :
    h.release (h.release L) = h.release L := by
  rw [h.release_release h, Set.union_self]
  rfl

/-- Two outstanding remedies share the same bearer, incident and serial. Both are
waivable. One signed singleton discharges its remedy, leaves its sibling owed, and
certifies neither the sibling nor the pair. Reissuing the released remedy survives replay. -/
theorem two_remedy_single_assent :
    let c : Claim Unit Unit Bool := ⟨(), (), false, 0⟩
    let d : Claim Unit Unit Bool := ⟨(), (), true, 0⟩
    ∃ (P : ReleasePolicy Unit Unit Bool Unit Unit) (h : P.Valid () {c}),
      {c, d} ⊆ P.waivable ∧ {c, d} ⊆ P.atSigning.owed ∧
      ¬ P.Valid () {d} ∧ ¬ P.Valid () {c, d} ∧
      c ∉ (h.release P.atSigning).owed ∧ d ∈ (h.release P.atSigning).owed ∧
      ((), ()) ∈ (h.release P.atSigning).history ∧
      P.atSigning.freshClaim () () false ∈
        (h.release ((h.release P.atSigning).issue () () false)).owed := by
  let c : Claim Unit Unit Bool := ⟨(), (), false, 0⟩
  let d : Claim Unit Unit Bool := ⟨(), (), true, 0⟩
  have hdc : d ≠ c := by decide
  let L : Ledger Unit Unit Bool := {
    history := {((), ())}
    nextOccurrence := 1
    issued := {c, d}
    discharged := ∅
    recorded := fun _ _ => rfl
    beforeNext := by
      rintro x (rfl | hx)
      · decide
      · exact hx ▸ (show d.occurrence < 1 by decide)
    discharged_issued := Set.empty_subset _ }
  have both : ({c, d} : Set _) ⊆ L.owed := fun _ hx => ⟨hx, Set.notMem_empty _⟩
  let terms : Agreement Unit Unit := {
    facts := Set.univ, material := Set.univ, disclosed := Set.univ,
    understood := True, assented := True, exits := Set.univ, usable := Set.univ, reprisals := ∅ }
  have free : terms.Free :=
    ⟨trivial, trivial, Set.Subset.rfl, fun _ hx => hx.2, ⟨(), trivial, trivial⟩, Set.disjoint_empty _⟩
  let e : SignedRelease Unit Unit Bool Unit Unit := ⟨(), (), {c}, terms, fun _ _ => rfl⟩
  let P : ReleasePolicy Unit Unit Bool Unit Unit := ⟨L, {e}, Set.univ⟩
  have hc : c ∈ L.owed := both (Set.mem_insert _ _)
  have hd : d ∈ L.owed := both (by simp)
  have h : P.Valid () {c} :=
    ⟨⟨e, rfl, rfl, rfl, free⟩, Set.subset_univ _, fun _ _ => rfl, Set.singleton_subset_iff.mpr hc⟩
  have reject {s : Set (Claim Unit Unit Bool)} (hs : d ∈ s) (v : P.Valid () s) : False := by
    have eqScope := (v.matches_only_assent (e := e) rfl).2
    exact hdc (show d ∈ e.scope from eqScope ▸ hs)
  exact ⟨P, h, Set.subset_univ _, both, reject rfl, reject (Or.inr rfl),
    fun hx => ((h.mem_owed_release_iff L c).1 hx).2 rfl,
    (h.mem_owed_release_iff L d).2 ⟨hd, hdc⟩, L.owed_recorded hc,
    h.reissue_survives_replay L le_rfl () () false⟩

end ReleasePolicy

end

end DDF.Foundations.AgencyChoiceAndIncentives
