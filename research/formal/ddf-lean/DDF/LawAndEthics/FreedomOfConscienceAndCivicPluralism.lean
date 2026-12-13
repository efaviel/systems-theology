import DDF.Extensions.PluralismAndCivicCoexistence
import DDF.Foundations.AgencyChoiceAndIncentives

/-!
# Freedom of conscience and civic pluralism

A demand for a signature has two possible effects. Observing it can supply
evidence about the proposition, and refusing it can carry a penalty. These
channels have different units. Likelihood weights update evidence, while a
penalty enters the loss attached to a public act.

In the civic model each community chooses a declaration and a vector of
burdens imposed on individual residents. A resident's safety margin depends
on the combined conduct of all communities. A declaration can name any
worldview or remain silent.
-/

namespace DDF.LawAndEthics.FreedomOfConscienceAndCivicPluralism

open DDF.Foundations.AgencyChoiceAndIncentives (FloorOn floorOn_univ)

namespace Conscience

/-- Unnormalized evidential weights for and against one proposition. -/
structure Evidence where
  support : ℕ
  opposition : ℕ

/-- Genuine assent requires a strict balance of evidence. A tie withholds assent. -/
def InnerAssent (e : Evidence) : Bool := decide (e.opposition < e.support)

/-- Observing an event multiplies each weight by its own likelihood factor. -/
def Evidence.update (e : Evidence) (yes no : ℕ) : Evidence :=
  ⟨e.support * yes, e.opposition * no⟩

/-- The precise informational assumption for an intervention to preserve every
prior judgment. Equal positive factors represent an observation equally likely
on either hypothesis. The quantifier includes tied and strictly divided priors. -/
theorem preserves_all_assent_iff (yes no : ℕ) :
    (∀ e : Evidence, InnerAssent (e.update yes no) = InnerAssent e) ↔
      yes = no ∧ 0 < no := by
  constructor
  · intro invariant
    have test (s o : ℕ) : o * no < s * yes ↔ o < s := by
      exact decide_eq_decide.mp (invariant ⟨s, o⟩)
    have lower : yes ≤ no := by
      simpa using (test 1 1).not.mpr (lt_irrefl _)
    have upper : ¬ yes < no := by
      intro h
      have clash := (test no yes).mpr h
      simp [Nat.mul_comm] at clash
    have pos : 0 < yes := by simpa using (test 1 0).mpr (by decide)
    exact ⟨by omega, by omega⟩
  · rintro ⟨rfl, pos⟩ e
    simp [InnerAssent, Evidence.update, Nat.mul_lt_mul_right pos]

/-- Signing a statement contrary to one's judgment costs integrity. Refusing
to sign incurs the threat. Both losses are measured on the same scale. -/
def reportingLoss (assent sign : Bool) (integrity threat : ℕ) : ℕ :=
  (if sign = assent then 0 else integrity) + (if sign then 0 else threat)

/-- A possible public response minimizes loss over both available reports.
At indifference the observer must allow either response. -/
def PublicSign (e : Evidence) (integrity threat : ℕ) (sign : Bool) : Prop :=
  ∀ alternative : Bool, reportingLoss (InnerAssent e) sign integrity threat ≤
    reportingLoss (InnerAssent e) alternative integrity threat

/-- Both response correspondences, including the equality boundary. -/
theorem optimal_reports (e : Evidence) {integrity : ℕ} (cost : 0 < integrity) (threat : ℕ) :
    (PublicSign e integrity threat true ↔ InnerAssent e = true ∨ integrity ≤ threat) ∧
    (PublicSign e integrity threat false ↔ InnerAssent e = false ∧ threat ≤ integrity) := by
  cases h : InnerAssent e <;> simp [PublicSign, Bool.forall_bool, reportingLoss, h]
  omega

/-- A pure penalty has an uninformative likelihood multiplier. For a
dissenter, crossing the integrity cost makes signing uniquely optimal while
the posterior remains on the dissenting side. -/
theorem lockean_noncoercion {e : Evidence} (dissent : InnerAssent e = false)
    {integrity threat weight : ℕ} (cost : 0 < integrity) (pressure : integrity < threat)
    (observed : 0 < weight) :
    let after := e.update weight weight
    0 < threat ∧ InnerAssent after = InnerAssent e ∧
      (∀ s, PublicSign e integrity 0 s ↔ s = false) ∧
      (∀ s, PublicSign after integrity threat s ↔ s = true) ∧
      InnerAssent after ≠ true := by
  dsimp only
  have stable := (preserves_all_assent_iff weight weight).2 ⟨rfl, observed⟩ e
  have before := optimal_reports e cost 0
  have after := optimal_reports (e.update weight weight) cost threat
  rw [dissent] at before
  rw [stable, dissent] at after
  refine ⟨by omega, stable, ?_, ?_, by simp [stable, dissent]⟩
  · intro s
    cases s <;> simp_all [Nat.ne_of_gt cost]
  · intro s
    cases s <;> simp_all [Nat.le_of_lt pressure, Nat.not_le_of_lt pressure]

/-- A single decoder recovers every private judgment from every optimal
report precisely below the integrity threshold. At or above it the same
signature is compatible with two strictly opposed evidential balances. -/
theorem public_identifies_assent_iff {integrity threat : ℕ} (cost : 0 < integrity) :
    (∃ decode : Bool → Bool, ∀ e s, PublicSign e integrity threat s →
      decode s = InnerAssent e) ↔ threat < integrity := by
  constructor
  · rintro ⟨decode, reads⟩
    by_contra! high
    let pro : Evidence := ⟨2, 1⟩
    let con : Evidence := ⟨1, 2⟩
    have a := reads pro true ((optimal_reports pro cost threat).1.mpr (Or.inl rfl))
    have b := reads con true ((optimal_reports con cost threat).1.mpr (Or.inr high))
    exact Bool.noConfusion (show true = false from a.symm.trans b)
  · intro low
    refine ⟨id, fun e s best => ?_⟩
    obtain ⟨signs, refuses⟩ := optimal_reports e cost threat
    cases s with
    | false => exact ((refuses.mp best).1).symm
    | true => exact ((signs.mp best).resolve_right (Nat.not_le_of_lt low)).symm

/-- A dissenting witness for every positive integrity cost. At the exact
price of dissent either report is optimal. One further unit forces a public
signature with no change in genuine assent. -/
theorem positive_threat_witness (n : ℕ) :
    ∃ e : Evidence, InnerAssent e = false ∧
      PublicSign e (n + 1) 0 false ∧ ¬ PublicSign e (n + 1) 0 true ∧
      (∀ s, PublicSign e (n + 1) (n + 1) s) ∧
      (∀ s, PublicSign (e.update 2 2) (n + 1) (n + 2) s ↔ s = true) ∧
      InnerAssent (e.update 2 2) = false := by
  let e : Evidence := ⟨1, 3⟩
  have hd : InnerAssent e = false := rfl
  have hc : 0 < n + 1 := by omega
  obtain ⟨_, stable, free, forced, _⟩ :=
    lockean_noncoercion hd hc (show n + 1 < n + 2 by omega) (show 0 < 2 by decide)
  obtain ⟨left, right⟩ := optimal_reports e hc (n + 1)
  refine ⟨e, hd, (free false).2 rfl, fun h => Bool.noConfusion ((free true).1 h),
    ?_, forced, stable.trans hd⟩
  intro s
  cases s
  · exact right.2 ⟨hd, le_rfl⟩
  · exact left.2 (Or.inr le_rfl)

end Conscience

namespace Civic

variable {C R V : Type*}

/-- Each community chooses its public declaration and its burden on each
resident. Silence is available even when all named positions are contested. -/
abbrev Profile (C R V : Type*) := C → Option V × (R → ℕ)

def burden [Fintype C] (p : Profile C R V) (r : R) : ℕ := ∑ c, (p c).2 r

/-- Zero is the universal lower bound on each resident's remaining margin. -/
def Safe [Fintype C] [Fintype R] (cap : R → ℕ) (p : Profile C R V) : Prop :=
  FloorOn Finset.univ (0 : ℤ) fun r => (cap r : ℤ) - (burden p r : ℤ)

theorem safe_iff [Fintype C] [Fintype R] (cap : R → ℕ) (p : Profile C R V) :
    Safe cap p ↔ ∀ r, burden p r ≤ cap r := by
  simp [Safe, floorOn_univ]

/-- The largest individual overrun, with value zero on an empty population. -/
def excess [Fintype C] [Fintype R] (cap : R → ℕ) (p : Profile C R V) : ℕ :=
  Finset.univ.sup fun r => burden p r - cap r

/-- The sanction is exactly the smallest uniform increase in capacity that
would cover every resident's exposure. Spare capacity cannot be transferred
from one resident to cover another resident's overrun. -/
theorem excess_le_iff [Fintype C] [Fintype R] (cap : R → ℕ) (p : Profile C R V) (k : ℕ) :
    excess cap p ≤ k ↔ ∀ r, burden p r ≤ cap r + k := by
  simp [excess, Finset.sup_le_iff, Nat.add_comm]

/-- A civic law assigns the same sanction to the same conduct at all
declaration profiles. A profile incurs no sanction exactly when all
individual safety margins meet their floor. -/
structure NeutralLaw [Fintype C] [Fintype R] (cap : R → ℕ) (fine : Profile C R V → ℕ) : Prop where
  equalTreatment : ∀ p q, (∀ c, (p c).2 = (q c).2) → fine p = fine q
  enforcement : ∀ p, fine p = 0 ↔ Safe cap p

theorem neutral_excess [Fintype C] [Fintype R] (cap : R → ℕ) :
    NeutralLaw cap (excess (V := V) (C := C) cap) := by
  constructor
  · intro p q same
    have loads : burden p = burden q := by
      funext r
      exact Finset.sum_congr rfl fun c _ => congrFun (same c) r
    simp only [excess, loads]
  · intro p
    simpa [safe_iff] using excess_le_iff cap p 0

/-- Under any neutral law a whole population may simultaneously revise its
declarations or fall silent. Every violation attracts a positive sanction
even if the new declarations are unanimous. -/
theorem free_declarations_and_floor [Fintype C] [Fintype R] {cap : R → ℕ}
    {fine : Profile C R V → ℕ} (law : NeutralLaw cap fine) (p : Profile C R V)
    (voice : C → Option V) :
    let q : Profile C R V := fun c => (voice c, (p c).2)
    fine q = fine p ∧ (fine q = 0 ↔ Safe cap p) ∧
      (0 < fine q ↔ ∃ r, cap r < burden p r) := by
  dsimp only
  rw [law.equalTreatment (fun c => (voice c, (p c).2)) p (fun _ => rfl)]
  refine ⟨rfl, law.enforcement p, ?_⟩
  simp only [Nat.pos_iff_ne_zero, ne_eq, law.enforcement, safe_iff, not_forall, not_le]

/-- An oath adds a surcharge to a selected community for every response
except public endorsement of the prescribed worldview. -/
def oathFine [DecidableEq V] (base : Profile C R V → ℕ) (target : C)
    (creed : V) (rate : ℕ) (p : Profile C R V) : ℕ :=
  base p + if (p target).1 = some creed then 0 else rate

/-- A surcharge for refusing an oath preserves the law exactly at rate zero.
The target and the prescribed creed are arbitrary. Silence supplies a
counterprofile even in the absence of a second named position. -/
theorem oath_neutral_iff [DecidableEq V] [Fintype C] [Fintype R] {cap : R → ℕ}
    {fine : Profile C R V → ℕ} (law : NeutralLaw cap fine) (target : C) (creed : V) (rate : ℕ) :
    NeutralLaw cap (oathFine fine target creed rate) ↔ rate = 0 := by
  constructor
  · intro amended
    let silent : Profile C R V := fun _ => (none, fun _ => 0)
    let signed : Profile C R V := fun _ => (some creed, fun _ => 0)
    have same := amended.equalTreatment silent signed (fun _ => rfl)
    have base := law.equalTreatment silent signed (fun _ => rfl)
    simpa [oathFine, silent, signed, base] using same
  · rintro rfl
    have zero : oathFine fine target creed 0 = fine := by
      funext p
      simp [oathFine]
    rw [zero]
    exact law

/-- Only the target chooses between signing the prescribed statement and
declining. Each resident bears exactly the same load at both profiles. -/
def ballot [DecidableEq C] (p : Profile C R V) (target : C) (creed : V) (sign : Bool) :
    Profile C R V := fun c =>
  (if c = target then (if sign then some creed else none) else (p c).1, (p c).2)

/-- The target compares the personal integrity loss and the applicable civic
fine, measured in common units. A preexisting conduct fine may be positive. -/
def OptimalBallot [DecidableEq C] (fine : Profile C R V → ℕ) (p : Profile C R V)
    (target : C) (creed : V) (e : Conscience.Evidence) (integrity : ℕ) (s : Bool) : Prop :=
  ∀ t : Bool, Conscience.reportingLoss (Conscience.InnerAssent e) s integrity 0 +
    fine (ballot p target creed s) ≤
    Conscience.reportingLoss (Conscience.InnerAssent e) t integrity 0 + fine (ballot p target creed t)

/-- The common conduct fine cancels. The oath surcharge is exactly the
effective threat in the reporting model, even on an unsafe starting profile. -/
theorem optimal_ballot_iff_public_sign [DecidableEq C] [DecidableEq V] [Fintype C] [Fintype R]
    {cap : R → ℕ} {fine : Profile C R V → ℕ} (law : NeutralLaw cap fine) (p : Profile C R V)
    (target : C) (creed : V) (e : Conscience.Evidence) (integrity rate : ℕ) (s : Bool) :
    OptimalBallot (oathFine fine target creed rate) p target creed e integrity s ↔
      Conscience.PublicSign e integrity rate s := by
  have loss (t : Bool) : Conscience.reportingLoss (Conscience.InnerAssent e) t integrity 0 +
      oathFine fine target creed rate (ballot p target creed t) =
      Conscience.reportingLoss (Conscience.InnerAssent e) t integrity rate + fine p := by
    have same := law.equalTreatment (ballot p target creed t) p (fun _ => rfl)
    unfold oathFine
    rw [same]
    cases t <;> simp [ballot, Conscience.reportingLoss, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  simp only [OptimalBallot, loss, Nat.add_le_add_iff_right, Conscience.PublicSign]

/-- One community may amend its conduct and its declaration. The resulting
profile must pass the floor test. -/
def Step [Fintype C] [Fintype R] (cap : R → ℕ) (p q : Profile C R V) : Prop :=
  Safe cap q ∧ ∃ c, ∀ j, j ≠ c → q j = p j

abbrev Reachable [Fintype C] [Fintype R] (cap : R → ℕ) :=
  Relation.ReflTransGen (Step (C := C) (V := V) cap)

/-- If a single safe budget dominates both profiles community by community,
every mixture also fits. Replacing one community at a time constructs a
lawful path even if all declarations change. -/
private theorem path_under_budget [Fintype C] [Fintype R] {cap : R → ℕ}
    (p q b : Profile C R V) (safe : Safe cap b)
    (hp : ∀ c r, (p c).2 r ≤ (b c).2 r) (hq : ∀ c r, (q c).2 r ≤ (b c).2 r) :
    Reachable cap p q := by
  classical
  let mix (s : Finset C) : Profile C R V := fun c => if c ∈ s then q c else p c
  have within (s : Finset C) : Safe cap (mix s) := by
    apply (safe_iff ..).2
    intro r
    apply le_trans _ ((safe_iff ..).1 safe r)
    apply Finset.sum_le_sum
    intro c _
    by_cases hc : c ∈ s
    · simpa [mix, hc] using hq c r
    · simpa [mix, hc] using hp c r
  have assemble (s : Finset C) : Reachable cap p (mix s) := by
    induction s using Finset.induction_on with
    | empty => simpa [mix] using (Relation.ReflTransGen.refl : Reachable cap p p)
    | @insert c s _ ih =>
      refine ih.tail ⟨within _, c, fun j hj => ?_⟩
      simp [mix, hj]
  simpa [mix] using assemble Finset.univ

/-- The safe region is closed under lawful amendments and connected by them.
First withdraw burdens, then introduce the destination's burdens. There is
no assumption of spare capacity at either endpoint. -/
theorem reachable_iff_safe [Fintype C] [Fintype R] {cap : R → ℕ}
    {p : Profile C R V} (start : Safe cap p) (q : Profile C R V) :
    Reachable cap p q ↔ Safe cap q := by
  constructor
  · intro path
    induction path with
    | refl => exact start
    | tail _ step _ => exact step.1
  · intro finish
    let clear : Profile C R V := fun c => ((p c).1, fun _ => 0)
    exact (path_under_budget p clear p start (fun _ _ => le_rfl) (fun _ _ => Nat.zero_le _)).trans
      (path_under_budget clear q q finish (fun _ _ => Nat.zero_le _) (fun _ _ => le_rfl))

end Civic

namespace DividedCouncil

open Civic
open DDF.Extensions.PluralismAndCivicCoexistence.DividedTown

/-- The two communities take opposite positions on a public religious profession. -/
inductive Worldview where
  | religious
  | secular
  deriving DecidableEq

abbrev Council := Profile Bool Bool Worldview

def voice : Bool → Option Worldview
  | false => some .religious
  | true => some .secular

/-- Each resident can bear one unit. Initially each community uses a
different resident's capacity. In the destination the assignments reverse. -/
def capacity (_ : Bool) : ℕ := 1

def allocation (swap : Bool) : Council := fun c =>
  (voice c, fun r => if r = (if swap then !c else c) then 1 else 0)

def crowd (v : Worldview) : Council := fun _ =>
  (some v, fun r => if r = false then 1 else 0)

/-- Opposed declarations, two saturated but connected allocations, sanctions
for a unanimously supported overrun, and rejection of both possible oaths
all hold for the same explicit law. -/
theorem neutral_harm_floor_pluralism :
    ∃ fine : Council → ℕ, NeutralLaw capacity fine ∧
      (allocation false false).1 ≠ (allocation false true).1 ∧
      fine (allocation false) = 0 ∧ fine (allocation true) = 0 ∧
      Reachable capacity (allocation false) (allocation true) ∧
      (∀ v, fine (crowd v) = 1) ∧
      (∀ c v t, 0 < t → ¬ NeutralLaw capacity (oathFine fine c v t)) := by
  let fine : Council → ℕ := excess capacity
  have law : NeutralLaw capacity fine := neutral_excess capacity
  have fits (s : Bool) : Safe capacity (allocation s) := by
    apply (safe_iff ..).2
    intro r
    cases s <;> cases r <;> decide
  refine ⟨fine, law, by decide, (law.enforcement _).2 (fits false),
    (law.enforcement _).2 (fits true), (reachable_iff_safe (fits false) _).2 (fits true),
    ?_, fun c v t ht h => (Nat.ne_of_gt ht) ((oath_neutral_iff law c v t).1 h)⟩
  intro v
  cases v <;> decide

/-- An exemption for unanimous endorsement permits the very same overload
for either creed. Its failure concerns an identified resident even though
total burdens equal total capacity. -/
theorem unanimity_exemption_fails (v : Worldview) :
    let exempt : Council → ℕ := fun p =>
      if (p false).1 = some v ∧ (p true).1 = some v then 0 else excess capacity p
    (∑ r, burden (crowd v) r) = ∑ r, capacity r ∧
      capacity false < burden (crowd v) false ∧ ¬ NeutralLaw capacity exempt := by
  dsimp only
  have injury : capacity false < burden (crowd v) false := by cases v <;> decide
  refine ⟨by cases v <;> decide, injury, ?_⟩
  intro law
  have allowed := (law.enforcement (crowd v)).1 (by simp [crowd])
  exact (Nat.not_le_of_lt injury) ((safe_iff ..).1 allowed false)

/-- The same floor law can govern declarations in a five-person divided
electorate with voluntary protection. Every actual declaration profile has
a safe realization and the funded host coalition resists joint deviations. -/
theorem floor_with_voluntary_protection :
    (¬ ∃ v, ∀ i, conviction i = v) ∧
      (∀ speech : Citizen → Option Bool,
        ∃ p : Profile Citizen Bool Bool, (∀ i, (p i).1 = speech i) ∧ excess capacity p = 0) ∧
      town.Guarantees hosts ∧
      (∀ t, t ≠ hosts → ∃ i, ((i ∈ hosts ∧ i ∉ t) ∨ (i ∈ t ∧ i ∉ hosts)) ∧
        (preferences 3).payoff town.Guarantees i t ≤ (preferences 3).payoff town.Guarantees i hosts) := by
  obtain ⟨divided, guarantee, nash, _⟩ := coexistence_under_disagreement
  refine ⟨divided, ?_, guarantee,
    (preferences 3).winning_nash_resists_coalitions _ town.guarantees_mono guarantee nash⟩
  intro speech
  let p : Profile Citizen Bool Bool := fun i => (speech i, fun r => if i = 0 ∧ r then 1 else 0)
  refine ⟨p, fun _ => rfl, ((neutral_excess capacity).enforcement p).2 ((safe_iff ..).2 ?_)⟩
  intro r
  cases r <;> change (∑ i : Citizen, if i = 0 ∧ _ then 1 else 0) ≤ 1 <;> simp

end DividedCouncil

end DDF.LawAndEthics.FreedomOfConscienceAndCivicPluralism
