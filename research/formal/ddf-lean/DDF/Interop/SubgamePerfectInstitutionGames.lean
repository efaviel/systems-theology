import DDF.Foundations.AgencyChoiceAndIncentives
import DDF.Reality.InstitutionsPowerAndAccountability
import Mathlib.Data.Finset.Max

/-!
# Subgame perfection and institutional accountability

Moves are observed, information is perfect, and strategies are pure. A terminal
label can retain facts about the play in addition to the players' utilities.
Every decision has a finite inhabited menu. A profile specifies a move even at
histories that its own play bypasses.
-/

namespace DDF.Interop.SubgamePerfectInstitutionGames

universe u v w

/-- Inductive generation supplies well-founded play. Finite menus give finite trees. -/
inductive GameTree (Player : Type u) (Payoff : Type v) : Type (max 1 u v) where
  | terminal (value : Payoff)
  | decision (owner : Player) (Action : Type) [Fintype Action] [Nonempty Action]
      (next : Action → GameTree Player Payoff)

variable {P : Type u} {X : Type v} {V : Type w}

/-- The continuation at each action is a profile of that particular child. -/
abbrev Profile : GameTree P X → Type
  | .terminal _ => Unit
  | @GameTree.decision _ _ _ A _ _ next => A × ((a : A) → Profile (next a))

def outcome : (g : GameTree P X) → Profile g → X
  | .terminal x, _ => x
  | @GameTree.decision _ _ _ _ _ _ next, s => outcome (next s.1) (s.2 s.1)

/-- A player may revise all of their moves, including moves at unreached nodes.
Every other player's moves must agree throughout the tree. -/
def Unilateral (p : P) : (g : GameTree P X) → Profile g → Profile g → Prop
  | .terminal _, _, _ => True
  | @GameTree.decision _ _ q _ _ _ next, s, t =>
    (p ≠ q → t.1 = s.1) ∧ ∀ a, Unilateral p (next a) (s.2 a) (t.2 a)

theorem unilateral_refl (p : P) (g : GameTree P X) (s : Profile g) :
    Unilateral p g s s := by
  induction g with
  | terminal => trivial
  | decision q A next ih => exact ⟨fun _ => rfl, fun a => ih a (s.2 a)⟩

section Preferences

variable [Preorder V] (utility : P → X → V)

def IsNash (g : GameTree P X) (s : Profile g) : Prop :=
  ∀ p t, Unilateral p g s t → utility p (outcome g t) ≤ utility p (outcome g s)

/-- At each history the prescribed move maximizes the mover's continuation
value. The equivalence with Nash equilibrium at every history is proved below. -/
def IsSPNE : (g : GameTree P X) → Profile g → Prop
  | .terminal _, _ => True
  | @GameTree.decision _ _ q _ _ _ next, s =>
    (∀ a, utility q (outcome (next a) (s.2 a)) ≤
      utility q (outcome (next s.1) (s.2 s.1))) ∧
    ∀ a, IsSPNE (next a) (s.2 a)

/-- The deviator may control several decisions on the same path. The child
equilibrium bounds the entire continuation deviation before the root comparison. -/
theorem spne_implies_nash (g : GameTree P X) (s : Profile g) :
    IsSPNE utility g s → IsNash utility g s := by
  induction g with
  | terminal => exact fun _ _ _ _ => le_rfl
  | decision q A next ih =>
    rintro ⟨best, sub⟩ p t ⟨fixed, dev⟩
    have child := ih t.1 (s.2 t.1) (sub t.1) p (t.2 t.1) (dev t.1)
    by_cases owner : p = q
    · subst p
      exact child.trans (best t.1)
    · exact child.trans (le_of_eq (congrArg (fun a => utility p (outcome (next a) (s.2 a)))
        (fixed owner)))

/-- A history identifies an occurrence of a subgame, including when distinct
actions lead to identical trees. -/
inductive History : GameTree P X → GameTree P X → Type (max 1 u v) where
  | root (g) : History g g
  | descend {q : P} {A : Type} [Fintype A] [Nonempty A] {next : A → GameTree P X}
      (a : A) {h} (rest : History (next a) h) : History (.decision q A next) h

def History.restrict {g h : GameTree P X} (path : History g h) : Profile g → Profile h :=
  match g, h, path with
  | _, _, .root _ => id
  | _, _, @History.descend _ _ _ _ _ _ _ a _ rest => fun s => rest.restrict (s.2 a)

theorem spne_iff_nash_at_every_history (g : GameTree P X) (s : Profile g) :
    IsSPNE utility g s ↔ ∀ (h : GameTree P X) (path : History g h),
      IsNash utility h (path.restrict s) := by
  constructor
  · intro perfect h path
    induction path with
    | root => exact spne_implies_nash utility _ _ perfect
    | descend a rest ih => exact ih (s.2 a) (perfect.2 a)
  · intro every
    induction g with
    | terminal => trivial
    | decision q A next ih =>
      constructor
      · intro a
        exact every _ (.root _) q (a, s.2)
          ⟨fun h => (h rfl).elim, fun b => unilateral_refl q _ (s.2 b)⟩
      · exact fun a => ih a (s.2 a) (fun h path => every h (.descend a path))

end Preferences

section BackwardInduction

variable [LinearOrder V] (utility : P → X → V)

private theorem exists_best_move {A : Type} [Fintype A] [Nonempty A] (score : A → V) :
    ∃ a, ∀ b, score b ≤ score a := by
  obtain ⟨a, _, best⟩ := Finset.univ.exists_max_image score Finset.univ_nonempty
  exact ⟨a, fun b => best b (Finset.mem_univ b)⟩

/-- Solve all children, then select a maximizing move. Choice breaks ties on
an arbitrary finite menu, which need not have an order on its action labels. -/
noncomputable def backwardInduction : (g : GameTree P X) → Profile g
  | .terminal _ => ()
  | @GameTree.decision _ _ q _ _ _ next =>
    let children := fun a => backwardInduction (next a)
    let score := fun a => utility q (outcome (next a) (children a))
    ((exists_best_move score).choose, children)

theorem backward_induction_is_spne (g : GameTree P X) :
    IsSPNE utility g (backwardInduction utility g) := by
  induction g with
  | terminal => trivial
  | decision q A next ih =>
    exact ⟨(exists_best_move (fun a => utility q
      (outcome (next a) (backwardInduction utility (next a))))).choose_spec, ih⟩

end BackwardInduction

section Binary

/-- A named pair of branches is convenient for the reporting game. -/
abbrev fork (p : P) (left right : GameTree P X) : GameTree P X :=
  .decision p Bool (fun | false => left | true => right)

def forkPlan {p : P} {l r : GameTree P X} (move : Bool) (left : Profile l)
    (right : Profile r) : Profile (fork p l r) :=
  (move, fun | false => left | true => right)

theorem forkPlan_eta {p : P} {l r : GameTree P X} (s : Profile (fork p l r)) :
    forkPlan s.1 (s.2 false) (s.2 true) = s := by
  apply Prod.ext
  · rfl
  · funext b
    cases b <;> rfl

@[simp] theorem outcome_forkPlan {p : P} {l r : GameTree P X} (b : Bool)
    (sl : Profile l) (sr : Profile r) :
    outcome (fork p l r) (forkPlan b sl sr) = if b then outcome r sr else outcome l sl := by
  cases b <;> rfl

theorem unilateral_forkPlan {p q : P} {l r : GameTree P X} (a b : Bool)
    (sl tl : Profile l) (sr tr : Profile r) :
    Unilateral p (fork q l r) (forkPlan a sl sr) (forkPlan b tl tr) ↔
      (p ≠ q → b = a) ∧ Unilateral p l sl tl ∧ Unilateral p r sr tr := by
  change (_ ∧ ∀ i : Bool, _) ↔ _
  rw [Bool.forall_bool]
  rfl

theorem spne_forkPlan [Preorder V] (utility : P → X → V) {p : P} {l r : GameTree P X}
    (b : Bool) (sl : Profile l) (sr : Profile r) :
    IsSPNE utility (fork p l r) (forkPlan b sl sr) ↔
      (if b then utility p (outcome l sl) ≤ utility p (outcome r sr)
       else utility p (outcome r sr) ≤ utility p (outcome l sl)) ∧
      IsSPNE utility l sl ∧ IsSPNE utility r sr := by
  cases b <;> simp [IsSPNE, forkPlan, Bool.forall_bool]

end Binary

namespace Whistleblowing

open DDF.Foundations.AgencyChoiceAndIncentives (Lever Review)
open DDF.Reality.InstitutionsPowerAndAccountability

inductive Role
  | reporter | oversight
  deriving DecidableEq

/-- A true adverse fact is known to the reporter. A challenge is a costly
personal appeal after a reprisal. It is distinct from routine external intake. -/
inductive Disposition
  | silent | safeguarded | reprisal | challenged
  deriving DecidableEq

def Disposition.filing : Disposition → Review.Filing
  | .silent => .withhold
  | _ => .file

/-- The reporter chooses whether to file. After filing, oversight may protect
or retaliate. After retaliation, the reporter may acquiesce or challenge. -/
def inquiry : GameTree Role Disposition :=
  fork .reporter (.terminal .silent)
    (fork .oversight (.terminal .safeguarded)
      (fork .reporter (.terminal .reprisal) (.terminal .challenged)))

def plan (file retaliate challenge : Bool) : Profile inquiry :=
  forkPlan file () (forkPlan retaliate () (forkPlan challenge () ()))

theorem outcome_plan (f r c : Bool) : outcome inquiry (plan f r c) =
    (if f then (if r then (if c then .challenged else .reprisal) else .safeguarded)
     else .silent) := by
  cases f <;> cases r <;> cases c <;> rfl

/-- The three bits exhaust the entire strategy space, including off-path play. -/
theorem plan_exhaustive (s : Profile inquiry) : ∃ f r c, s = plan f r c := by
  refine ⟨s.1, (s.2 true).1, ((s.2 true).2 true).1, ?_⟩
  apply Prod.ext
  · rfl
  · funext b
    cases b
    · rfl
    · apply Prod.ext
      · rfl
      · funext a
        cases a
        · rfl
        · exact (forkPlan_eta ((s.2 true).2 true)).symm

/-- Oversight gains one from an unchallenged reprisal, before the external
penalty. A personal challenge costs both parties, even if the penalty is zero. -/
def utility (penalty : ℝ) : Role → Disposition → ℝ
  | .reporter, .silent => 0
  | .reporter, .safeguarded => 2
  | .reporter, .reprisal => -1
  | .reporter, .challenged => -2
  | .oversight, .silent => 0
  | .oversight, .safeguarded => 0
  | .oversight, .reprisal => 1 - penalty
  | .oversight, .challenged => -1 - penalty

/-- The last mover always drops a costly appeal. The oversight comparison
then depends only on the collectible penalty. At equality both moves survive. -/
theorem spne_plan_iff (d : ℝ) (f r c : Bool) :
    IsSPNE (utility d) inquiry (plan f r c) ↔
      c = false ∧ f = !r ∧ (if r then d ≤ 1 else 1 ≤ d) := by
  unfold inquiry plan
  rw [spne_forkPlan]
  simp only [spne_forkPlan, outcome_forkPlan, IsSPNE.eq_1, outcome.eq_1]
  cases f <;> cases r <;> cases c <;> norm_num [utility, sub_nonpos, sub_nonneg]

abbrev silencePlan := plan false true false
abbrev disclosurePlan := plan true false false
abbrev threatPlan := plan true false true

theorem spne_iff_silence_of_low_penalty {d : ℝ} (low : d < 1) (s : Profile inquiry) :
    IsSPNE (utility d) inquiry s ↔ s = silencePlan := by
  obtain ⟨f, r, c, rfl⟩ := plan_exhaustive s
  constructor
  · intro h
    obtain ⟨rfl, rfl, best⟩ := (spne_plan_iff d f r c).1 h
    cases r with
    | false => exact (low.not_ge best).elim
    | true => rfl
  · rintro h
    rw [h]
    exact (spne_plan_iff ..).2 ⟨rfl, rfl, low.le⟩

theorem spne_iff_disclosure_of_high_penalty {d : ℝ} (high : 1 < d) (s : Profile inquiry) :
    IsSPNE (utility d) inquiry s ↔ s = disclosurePlan := by
  obtain ⟨f, r, c, rfl⟩ := plan_exhaustive s
  constructor
  · intro h
    obtain ⟨rfl, rfl, best⟩ := (spne_plan_iff d f r c).1 h
    cases r with
    | false => rfl
    | true => exact (high.not_ge best).elim
  · rintro h
    rw [h]
    exact (spne_plan_iff ..).2 ⟨rfl, rfl, high.le⟩

/-- At the exact enforcement threshold, two different reports can result
from sequentially rational play despite strict preferences at both reporter nodes. -/
theorem threshold_allows_both_outcomes :
    IsSPNE (utility 1) inquiry silencePlan ∧ IsSPNE (utility 1) inquiry disclosurePlan ∧
    outcome inquiry silencePlan ≠ outcome inquiry disclosurePlan :=
  ⟨(spne_plan_iff ..).2 ⟨rfl, rfl, le_rfl⟩,
   (spne_plan_iff ..).2 ⟨rfl, rfl, le_rfl⟩, by decide⟩

/-- Against a threatened appeal, oversight prefers to protect the reporter.
After an actual reprisal the reporter strictly prefers to abandon the appeal. -/
theorem noncredible_appeal_supports_reporting :
    IsNash (utility 0) inquiry threatPlan ∧ ¬ IsSPNE (utility 0) inquiry threatPlan ∧
      outcome inquiry threatPlan = .safeguarded := by
  refine ⟨?_, fun h => Bool.noConfusion ((spne_plan_iff ..).1 h).1, rfl⟩
  intro p t dev
  obtain ⟨f, r, c, rfl⟩ := plan_exhaustive t
  change utility 0 p (outcome inquiry (plan f r c)) ≤ utility 0 p .safeguarded
  rw [outcome_plan]
  cases p with
  | reporter =>
    cases f <;> cases r <;> cases c <;> norm_num [utility]
  | oversight =>
    have file : f = true := dev.1 (by decide)
    have challenge : c = true := ((dev.2 true).2 true).1 (by decide)
    subst f
    subst c
    cases r <;> norm_num [utility]

/-! ## Operational meaning of a terminal outcome -/

/-- The case creates a safeguarding obligation at intake, even if it goes unreported. -/
def alerts (t : ℕ) : Finset TriageSignal :=
  if t = 0 then {.coerciveDanger} else ∅

/-- Protection starts a handoff at intake. A personal appeal secures it one tick later. -/
def dispatch (o : Disposition) (t : ℕ) : Finset CareLane :=
  if (o = .safeguarded ∧ t = 0) ∨ (o = .challenged ∧ t = 1) then {.safeguarding} else ∅

def Timely (o : Disposition) : Prop :=
  Triage.NonDelaying protectiveIndication alerts (dispatch o)

theorem timely_iff_protected (o : Disposition) : Timely o ↔ o = .safeguarded := by
  constructor
  · intro onTime
    have due : CareLane.safeguarding ∈ Triage.required protectiveIndication (alerts 0) := by
      decide
    have started := onTime 0 due
    cases o <;> simp_all [Triage.carried, dispatch]
  · rintro rfl t
    by_cases atIntake : t = 0
    · subst t
      decide
    · simp [alerts, atIntake, Triage.required]

/-! ## Collectible penalties and institutional review routes -/

/-- An independent body can collect a two-unit penalty if a commissioned
route can transmit the case while the budget and retaliation gates are closed.
The penalty is an incentive assumption about this institution. -/
noncomputable def collectible {A B : Type*} (g : EntrustedInstitution A B) (p : A) (b : B) : ℝ := by
  classical
  exact if g.ReviewAvailable p b ({.budget, .retaliation} : Set Lever) then 2 else 0

variable {A B : Type*} (g : EntrustedInstitution A B) (p : A) (b : B)

/-- Either common lever suffices. Its presence on every route defeats the
two-gate closure even when the commissioned roster contains several reviewers. -/
theorem capture_prevents_collection
    (capture : g.BudgetControl p b ∨ g.RetaliationChannel p b) : collectible g p b = 0 := by
  have blocks (l : Lever) (power : g.ControlsEveryRoute p b l)
      (closed : l ∈ ({.budget, .retaliation} : Set Lever)) :
      ¬ g.ReviewAvailable p b ({.budget, .retaliation} : Set Lever) := by
    rintro ⟨i, commissioned, survives⟩
    exact Set.disjoint_left.mp survives (power.2 i commissioned) closed
  rcases capture with budget | reprisal
  · exact ite_eq_right (blocks .budget budget (by simp))
  · exact ite_eq_right (blocks .retaliation reprisal (by simp))

/-- An independent route remains available under simultaneous gate closures. -/
theorem independent_enables_collection (independent : g.IndependentAccountability p b) :
    collectible g p b = 2 := by
  exact ite_eq_left (g.independent_implies_operationallyRobust p b independent _)

/-- Every subgame-perfect profile suppresses the known fact. In a Nash
equilibrium of the same game the reporter files and threatens a costly appeal. -/
theorem captured_reporting_game (capture : g.BudgetControl p b ∨ g.RetaliationChannel p b) :
    (∀ s, IsSPNE (utility (collectible g p b)) inquiry s →
      (outcome inquiry s).filing = .withhold ∧ ¬ Timely (outcome inquiry s)) ∧
    IsNash (utility (collectible g p b)) inquiry threatPlan ∧
    ¬ IsSPNE (utility (collectible g p b)) inquiry threatPlan ∧
    (outcome inquiry threatPlan).filing = .file := by
  rw [capture_prevents_collection g p b capture]
  refine ⟨?_, noncredible_appeal_supports_reporting.1,
    noncredible_appeal_supports_reporting.2.1, rfl⟩
  intro s hs
  obtain rfl := (spne_iff_silence_of_low_penalty (by norm_num) s).1 hs
  exact ⟨rfl, fun timely => Disposition.noConfusion ((timely_iff_protected _).1 timely)⟩

/-- Uniqueness concerns the full contingent profile. In particular it fixes
the reporter's response to retaliation even though protection prevents that history. -/
theorem independent_reporting_game (independent : g.IndependentAccountability p b) :
    (∃! s, IsSPNE (utility (collectible g p b)) inquiry s) ∧
    ∀ s, IsSPNE (utility (collectible g p b)) inquiry s →
      s = disclosurePlan ∧ (outcome inquiry s).filing = .file ∧ Timely (outcome inquiry s) := by
  rw [independent_enables_collection g p b independent]
  have classify := spne_iff_disclosure_of_high_penalty (d := 2) (by norm_num)
  refine ⟨⟨disclosurePlan, (classify _).2 rfl, fun s hs => (classify s).1 hs⟩, ?_⟩
  intro s hs
  obtain rfl := (classify s).1 hs
  exact ⟨rfl, rfl, (timely_iff_protected _).2 rfl⟩

inductive Office
  | principal | internalReview | externalReview
  deriving DecidableEq

/-- The internal desk keeps its original exposures in both charters. The
amendment commissions an external desk with independent funding and no
principal-controlled evidence or retaliation gate. -/
def charter (commissionExternal : Bool) : EntrustedInstitution Office Unit where
  commissioned := fun _ _ => if commissionExternal then {.internalReview, .externalReview}
    else {.internalReview}
  eligible := fun _ _ i => i ≠ .principal
  exposure := fun _ _ i => if i = .externalReview then ∅ else {.budget, .retaliation}

theorem internal_charter_captured :
    (charter false).BudgetControl .principal () ∧
      (charter false).RetaliationChannel .principal () := by
  constructor <;> simp [EntrustedInstitution.ControlsEveryRoute, charter]

/-- The very desk that witnesses independent accountability is a Foundation
review with robust truthful filing under every authorized policy. -/
theorem external_charter_independent :
    (charter true).IndependentAccountability .principal () ∧
    ((charter true).reviewGame .principal () .externalReview (by decide)).RobustTruthful := by
  constructor
  · apply (EntrustedInstitution.independent_iff_protected_route ..).2
    exact ⟨.externalReview, by decide, Office.noConfusion, by decide, rfl⟩
  · exact (Review.robustTruthful_iff_controls_empty _).2 rfl

/-- Keep the tree, reporting preferences, and private gain from reprisal fixed.
Commissioning the funded external desk changes the entire equilibrium profile. -/
theorem external_channel_flips_equilibrium (s : Profile inquiry) :
    (IsSPNE (utility (collectible (charter false) .principal ())) inquiry s ↔ s = silencePlan) ∧
    (IsSPNE (utility (collectible (charter true) .principal ())) inquiry s ↔ s = disclosurePlan) := by
  rw [capture_prevents_collection _ _ _ (Or.inl internal_charter_captured.1),
    independent_enables_collection _ _ _ external_charter_independent.1]
  exact ⟨spne_iff_silence_of_low_penalty (by norm_num) s,
    spne_iff_disclosure_of_high_penalty (by norm_num) s⟩

end Whistleblowing

end DDF.Interop.SubgamePerfectInstitutionGames
