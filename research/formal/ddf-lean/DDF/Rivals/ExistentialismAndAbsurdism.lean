import DDF.Foundations.AgencyChoiceAndIncentives
import DDF.Reality.GoodPrivationAndSuffering
import Mathlib

/-!
# Situated freedom, revolt and the authority of a verdict

A situation fixes practical possibilities. A project ranks them. Sartrean authorship
is modeled by varying the commitment while holding the situation fixed. The account
of bad faith below concerns one particular evasion, a false plea of necessity.

The Camusian agent continues to ask for a ground, acknowledges the silence and
acts in resistance throughout a finite life. Meaning measures the difference the
commitment makes by the agent's own lights. Respect for the freedom of others has
determinate practical content when the agent adopts it as a reciprocal ethic.

Two questions then arise. What settles a dispute for both parties when their
projects conflict? What reaches an injured person before the opportunity for
repair closes? The first question concerns authority, the second actual delivery.
-/

namespace DDF.Rivals.ExistentialismAndAbsurdism

open DDF.Foundations.AgencyChoiceAndIncentives (Agreement)
open DDF.Reality.GoodPrivationAndSuffering (WelfareHistory IndividualRedress SubsequentRestoration)
open scoped BigOperators
open scoped NNReal

noncomputable section

variable {A F X I : Type*}

abbrev Project (A : Type*) := A → ℝ

structure Situation (A : Type*) where
  available : Set A
  adoptable : Set (Project A)
  cosmicEnd : Option A

/-- Acting from a commitment means choosing an available act for which every
other available act is strictly worse according to that commitment. Indifference
alone does not count as an authored reason for this particular choice. -/
def Enacts (s : Situation A) (p : Project A) (a : A) : Prop :=
  p ∈ s.adoptable ∧ a ∈ s.available ∧ ∀ b ∈ s.available, b ≠ a → p b < p a

def attainable (s : Situation A) : Set A := {a | ∃ p, Enacts s p a}

/-- Every practical possibility can be made one's end, in the same circumstances,
and there are genuinely different possibilities. -/
def existencePrecedesEssence (s : Situation A) : Prop :=
  s.cosmicEnd = none ∧ (∃ a ∈ s.available, ∃ b ∈ s.available, a ≠ b) ∧
    ∀ a ∈ s.available, a ∈ attainable s

def silentSituation (menu : Set A) : Situation A := ⟨menu, Set.univ, none⟩

def favor [DecidableEq A] (a : A) : Project A := fun b => if b = a then 1 else 0

/-- Explicit self-authorship with arbitrary restrictions on which actions are feasible. -/
theorem freedom_of_open_projects [DecidableEq A] {menu : Set A}
    (plural : ∃ a ∈ menu, ∃ b ∈ menu, a ≠ b) :
    existencePrecedesEssence (silentSituation menu) := by
  refine ⟨rfl, plural, fun a ha => ⟨favor a, Set.mem_univ _, ha, ?_⟩⟩
  intro b _ hb
  simp [favor, hb]

/-- Coherence is internal to a commitment. Its strict reason for acting rules
out a different act on the same occasion under the same commitment. -/
theorem enacts_unique {s : Situation A} {p : Project A} {a b : A}
    (ha : Enacts s p a) (hb : Enacts s p b) : a = b := by
  by_contra h
  exact lt_asymm (hb.2.2 a ha.2.1 h) (ha.2.2 b hb.2.1 (Ne.symm h))

structure Avowal (A : Type*) where
  perceivedEnd : Option A
  alternatives : Set A

/-- The agent avows the project they enact, accurately describing both the
world's answer and the alternatives they could have made their own. -/
def Authentic (s : Situation A) (p : Project A) (a : A) (v : Avowal A) : Prop :=
  Enacts s p a ∧ v.perceivedEnd = s.cosmicEnd ∧ v.alternatives = attainable s

def mauvaiseFoi (s : Situation A) (a : A) (v : Avowal A) : Prop :=
  v.alternatives = {a} ∧ ∃ b ∈ attainable s, b ≠ a

/-- An accurate avowal remains possible, while a plea that the chosen act was
inevitable misrepresents the very same decision. -/
theorem authentic_choice_exposes_necessity_plea {s : Situation A}
    (hf : existencePrecedesEssence s) {p : Project A} {a : A} (ha : Enacts s p a) :
    Authentic s p a ⟨none, s.available⟩ ∧
    mauvaiseFoi s a ⟨none, {a}⟩ ∧ ¬ Authentic s p a ⟨none, {a}⟩ := by
  have field : s.available = attainable s :=
    Set.Subset.antisymm hf.2.2 (fun _ ⟨_, hp⟩ => hp.2.1)
  obtain ⟨x, hx, y, hy, hxy⟩ := hf.2.1
  have other : ∃ b ∈ attainable s, b ≠ a := by
    by_cases h : x = a
    · exact ⟨y, hf.2.2 y hy, h ▸ Ne.symm hxy⟩
    · exact ⟨x, hf.2.2 x hx, h⟩
  refine ⟨⟨ha, hf.1.symm, field⟩, ⟨rfl, other⟩, ?_⟩
  intro claimed
  obtain ⟨b, hb, hba⟩ := other
  have singleton : ({a} : Set A) = attainable s := claimed.2.2
  rw [← singleton] at hb
  exact hba (Set.mem_singleton_iff.mp hb)

/-- Accumulated personal meaning relative to acquiescing on the same occasions.
The unit is internal to one project. No interpersonal scale is assumed. -/
def livedMargin (p : Project A) (days : Finset ℕ) (deed : ℕ → A) (acquiesce : A) : ℝ :=
  ∑ t ∈ days, (p (deed t) - p acquiesce)

structure LucidRevolt (scene : ℕ → Situation A) (p : Project A) (v : ℕ → Avowal A)
    (seeksGround : ℕ → Bool) (days : Finset ℕ) (deed : ℕ → A) (acquiesce : A) : Prop where
  demand : ∀ t ∈ days, seeksGround t = true
  silence : ∀ t ∈ days, (scene t).cosmicEnd = none
  lived : days.Nonempty
  canAcquiesce : ∀ t ∈ days, acquiesce ∈ (scene t).available
  persists : ∀ t ∈ days, Authentic (scene t) p (deed t) (v t) ∧ deed t ≠ acquiesce

/-- Renewal yields a positive finite margin. Changing the origin of personal
value cancels, and changing its positive unit preserves the sign. -/
theorem revolt_margin {scene : ℕ → Situation A} {p : Project A} {v : ℕ → Avowal A} {asks : ℕ → Bool}
    {days : Finset ℕ} {deed : ℕ → A} {yielding : A}
    (h : LucidRevolt scene p v asks days deed yielding) (unit offset : ℝ) (hu : 0 < unit) :
    0 < livedMargin p days deed yielding ∧
    livedMargin (fun a => unit * p a + offset) days deed yielding =
      unit * livedMargin p days deed yielding ∧
    0 < livedMargin (fun a => unit * p a + offset) days deed yielding := by
  have positive : 0 < livedMargin p days deed yielding := by
    apply Finset.sum_pos _ h.lived
    intro t ht
    obtain ⟨act, resists⟩ := h.persists t ht
    exact sub_pos.mpr (act.1.2.2 yielding (h.canAcquiesce t ht) resists.symm)
  have scale : livedMargin (fun a => unit * p a + offset) days deed yielding =
      unit * livedMargin p days deed yielding := by
    unfold livedMargin
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  exact ⟨positive, scale, scale ▸ mul_pos hu positive⟩

/-- Reciprocal authenticity gives priority to informed assent with a usable,
unpunished refusal over any agreement that fails the free consent test. -/
def ConsentPriority (offer : A → Agreement F X) (p : Project A) : Prop :=
  ∀ a b, (offer a).Free → ¬ (offer b).Free → p b < p a

/-- Even one threatened exit disqualifies an otherwise attractive act whenever
a free alternative is available and the decision maker has adopted reciprocity. -/
theorem reciprocity_excludes_reprisal {s : Situation A} {offer : A → Agreement F X}
    {p : Project A} (ethic : ConsentPriority offer p)
    {a b : A} (act : Enacts s p a) (hb : b ∈ s.available) (free : (offer b).Free)
    {x : X} (exit : x ∈ (offer a).exits) : x ∉ (offer a).reprisals := by
  intro reprisal
  have coercive := Agreement.not_free_of_reprisal exit reprisal
  have diff : b ≠ a := fun e => coercive (e ▸ free)
  exact lt_asymm (ethic b a free coercive) (act.2.2 b hb diff)

inductive Practice
  | respect | compel
  deriving DecidableEq

inductive Party
  | oppressor | oppressed
  deriving DecidableEq

open Practice Party

def encounter : Situation Practice := silentSituation Set.univ

/-- Both proposals secure declared assent and offer the same usable refusal.
Only the exercise of that refusal attracts a reprisal under compulsion. -/
def proposal (a : Practice) : Agreement Unit Unit where
  facts := Set.univ
  material := Set.univ
  disclosed := Set.univ
  understood := True
  assented := True
  exits := Set.univ
  usable := Set.univ
  reprisals := if a = compel then Set.univ else ∅

theorem proposal_free_iff (a : Practice) : (proposal a).Free ↔ a = respect := by
  cases a with
  | respect =>
    refine ⟨fun _ => rfl, fun _ => ⟨trivial, trivial, Set.Subset.rfl, ?_, ?_, ?_⟩⟩
    · exact fun _ _ => trivial
    · exact ⟨(), trivial, trivial⟩
    · simp [proposal]
  | compel =>
    refine ⟨fun h => ?_, fun h => Practice.noConfusion h⟩
    exact (Agreement.not_free_of_reprisal (a := proposal compel) (x := ())
      (by trivial) (by simp [proposal]) h).elim

/-- At every positive finite lifetime, the same silent world supports responsible
resistance and a freely authored oppressive alternative. The reciprocal project's
ranking survives the other party's outward assent to compulsion. -/
theorem agency_under_silence (life : ℕ) (alive : 0 < life) :
    existencePrecedesEssence encounter ∧
    ConsentPriority proposal (favor respect) ∧
    LucidRevolt (fun _ => encounter) (favor respect) (fun _ => ⟨none, Set.univ⟩) (fun _ => true)
      (Finset.range life) (fun _ => respect) compel ∧
    livedMargin (favor respect) (Finset.range life) (fun _ => respect) compel = life ∧
    Authentic encounter (favor compel) compel ⟨none, Set.univ⟩ ∧
    mauvaiseFoi encounter compel ⟨none, {compel}⟩ := by
  have freedom : existencePrecedesEssence encounter :=
    freedom_of_open_projects ⟨respect, trivial, compel, trivial, by decide⟩
  have owned (a : Practice) : Enacts encounter (favor a) a := by
    refine ⟨trivial, trivial, fun b _ hb => ?_⟩
    simp [favor, hb]
  have avows := fun a => authentic_choice_exposes_necessity_plea freedom (owned a)
  refine ⟨freedom, ?_, ⟨fun _ _ => rfl, fun _ _ => rfl, ⟨0, Finset.mem_range.mpr alive⟩,
    fun _ _ => trivial, ?_⟩, ?_,
    (avows compel).1, (avows compel).2.1⟩
  · intro a b ha hb
    obtain rfl := (proposal_free_iff a).mp ha
    have diff : b ≠ respect := fun e => hb ((proposal_free_iff b).mpr e)
    simp [favor, diff]
  · exact fun _ _ => ⟨(avows respect).1, by decide⟩
  · simp [livedMargin, favor]

/-! ## The authority of an intersubjective verdict -/

def conflict : Party → Project Practice
  | oppressor => favor compel
  | oppressed => favor respect

def Practice.reverse : Practice → Practice
  | respect => compel
  | compel => respect

def Party.exchange : Party → Party
  | oppressor => oppressed
  | oppressed => oppressor

abbrev Tribunal := (Party → Project Practice) → Option Practice

/-- No person's index carries authority by itself. -/
def Anonymous (judge : Tribunal) : Prop :=
  ∀ p, judge (fun i => p i.exchange) = judge p

/-- A procedure reading only project scores has no intrinsic priority for the
name of an act. A substantive liberty principle can break this symmetry. -/
def Neutral (judge : Tribunal) : Prop :=
  ∀ p, judge (fun i a => p i a.reverse) = (judge p).map Practice.reverse

/-- Exchanging persons in the conflict has the same effect as exchanging acts.
A determinate choice would therefore have to be a fixed point of reversal. -/
theorem project_only_tribunal_abstains (judge : Tribunal)
    (anon : Anonymous judge) (neutral : Neutral judge) : judge conflict = none := by
  have symmetry : (fun i => conflict i.exchange) = (fun i a => conflict i a.reverse) := by
    funext i a
    cases i <;> cases a <;> simp [Party.exchange, Practice.reverse, conflict, favor]
  have fixed := (anon conflict).symm.trans (symmetry ▸ neutral conflict)
  cases h : judge conflict with
  | none => rfl
  | some a => cases a <;> simp [h, Practice.reverse] at fixed

/-- With self-posited value each party can change the numerical representation
of their own ranking without thereby changing the available reasons. -/
def Ordinal (judge : Tribunal) : Prop :=
  ∀ p q, (∀ i a b, p i a < p i b ↔ q i a < q i b) → judge p = judge q

/-- The impasse persists for arbitrarily unequal numerical margins of preference
when each person's project supplies an ordinal ranking on the two practices. -/
theorem opposed_rankings_abstain (judge : Tribunal) (anon : Anonymous judge)
    (neutral : Neutral judge) (ordinal : Ordinal judge) (p : Party → Project Practice)
    (dominates : p oppressor respect < p oppressor compel)
    (resists : p oppressed compel < p oppressed respect) : judge p = none := by
  have ranks : ∀ i a b, p i a < p i b ↔ conflict i a < conflict i b := by
    intro i a b
    cases i <;> cases a <;> cases b <;>
      simp [conflict, favor, dominates, resists, dominates.not_gt, resists.not_gt]
  exact (ordinal p conflict ranks).trans (project_only_tribunal_abstains judge anon neutral)

def unanimousFor (p : Party → Project Practice) (a : Practice) : Prop :=
  p oppressor a.reverse < p oppressor a ∧ p oppressed a.reverse < p oppressed a

/-- Accepting unanimous strict reasons and otherwise suspending judgment gives
an actual tribunal that reaches verdicts on other profiles. -/
def unanimous (p : Party → Project Practice) : Option Practice := by
  classical
  exact if unanimousFor p respect then some respect
    else if unanimousFor p compel then some compel else none

theorem unanimous_tribunal :
    Anonymous unanimous ∧ Neutral unanimous ∧ Ordinal unanimous ∧
    unanimous (fun _ => favor respect) = some respect ∧ unanimous conflict = none := by
  have anon : Anonymous unanimous := by
    intro p
    have swap (a : Practice) : unanimousFor (fun i => p i.exchange) a ↔ unanimousFor p a :=
      and_comm
    unfold unanimous
    split_ifs <;> first | rfl | grind only [swap respect, swap compel]
  have neutral : Neutral unanimous := by
    intro p
    have rev (a : Practice) :
        unanimousFor (fun i b => p i b.reverse) a ↔ unanimousFor p a.reverse := by
      cases a <;> rfl
    have exclusive : ¬ (unanimousFor p respect ∧ unanimousFor p compel) :=
      fun ⟨hr, hc⟩ => lt_asymm hr.1 hc.1
    have flipR : unanimousFor (fun i b => p i b.reverse) respect ↔ unanimousFor p compel := rev _
    have flipC : unanimousFor (fun i b => p i b.reverse) compel ↔ unanimousFor p respect := rev _
    unfold unanimous
    split_ifs <;> first | rfl | grind only
  refine ⟨anon, neutral, ?_, ?_, project_only_tribunal_abstains _ anon neutral⟩
  · intro p q ranks
    have same (a : Practice) : unanimousFor p a ↔ unanimousFor q a :=
      and_congr (ranks oppressor _ _) (ranks oppressed _ _)
    unfold unanimous
    split_ifs <;> first | rfl | grind only [same respect, same compel]
  · simp [unanimous, unanimousFor, Practice.reverse, favor]

/-- A binding public norm supplies the same admissible set to both parties.
Each then chooses a best admissible act by their own project. Weak preference
retains every genuine tie. The norm expresses authority over conduct, without
requiring either party to change their private ranking. -/
def BestPermitted (permitted : Set A) (p : Project A) (a : A) : Prop :=
  a ∈ permitted ∧ ∀ b ∈ permitted, p b ≤ p a

def BindsAll (norm : Set A) (p : I → Project A) (act : A) : Prop :=
  ∀ i, (∃ a, BestPermitted norm (p i) a) ∧ ∀ a, BestPermitted norm (p i) a → a = act

/-- Exact content needed to bind both parties to respect at the opposed profile.
The existence clause rules out the spurious solution of forbidding everything. -/
theorem universal_respect_iff (norm : Set Practice) (p : Party → Project Practice)
    (dominates : p oppressor respect < p oppressor compel) :
    BindsAll norm p respect ↔ norm = {respect} := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (h oppressed).1
    have hr : respect ∈ norm := (h oppressed).2 a ha ▸ ha.1
    have hc : compel ∉ norm := by
      intro hc
      have best : BestPermitted norm (p oppressor) compel := by
        refine ⟨hc, fun b _ => ?_⟩
        cases b with
        | respect => exact dominates.le
        | compel => exact le_rfl
      exact Practice.noConfusion ((h oppressor).2 compel best)
    ext b
    cases b <;> simp [hr, hc]
  · rintro rfl i
    exact ⟨⟨respect, Set.mem_singleton _, fun b hb => (Set.mem_singleton_iff.mp hb) ▸ le_rfl⟩,
      fun _ ha => Set.mem_singleton_iff.mp ha.1⟩

/-- At every strict conflict an ordinal procedure with both symmetries must
suspend. Respect nevertheless becomes binding under exactly the public norm
that permits all and only the practices preserving free agreement. -/
theorem intersubjective_hinge (p : Party → Project Practice)
    (dominates : p oppressor respect < p oppressor compel)
    (resists : p oppressed compel < p oppressed respect) :
    (∀ judge, Anonymous judge → Neutral judge → Ordinal judge → judge p = none) ∧
    (∀ norm, BindsAll norm p respect ↔ ∀ a, a ∈ norm ↔ (proposal a).Free) ∧
    BindsAll {a | (proposal a).Free} p respect ∧ ¬ BindsAll Set.univ p respect := by
  have criterion (norm : Set Practice) :
      BindsAll norm p respect ↔ ∀ a, a ∈ norm ↔ (proposal a).Free := by
    rw [universal_respect_iff norm p dominates, Set.ext_iff]
    simp only [Set.mem_singleton_iff, proposal_free_iff]
  refine ⟨fun j ha hn ho => opposed_rankings_abstain j ha hn ho p dominates resists,
    criterion, (criterion _).2 (fun _ => Iff.rfl), ?_⟩
  intro binds
  have free := ((criterion _).1 binds compel).1 (Set.mem_univ _)
  exact Practice.noConfusion ((proposal_free_iff compel).1 free)

/-! ## Mortal recipients and historical repair -/

/-- Time counts completed opportunities after an injury. An entry in slot
`t` can reach the recipient precisely while `t < closes s`. The amounts are
increments of the injured good delivered to the specified bearer. -/
structure MortalHistory (I : Type*) where
  baseline : I → ℝ
  acute : I → ℝ
  closes : I → ℕ
  transfer : ℕ → I → ℝ≥0

namespace MortalHistory

def received (h : MortalHistory I) (s : I) (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (min n (h.closes s)), (h.transfer t s : ℝ)

def review (h : MortalHistory I) (n : ℕ) : WelfareHistory I :=
  ⟨h.baseline, h.acute, fun s => h.acute s + h.received s n⟩

theorem received_mono (h : MortalHistory I) (s : I) : Monotone (h.received s) := by
  intro m n hmn
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_mono (min_le_min_right _ hmn)
  · exact fun t _ _ => (h.transfer t s).coe_nonneg

/-- For a recipient with a closed horizon, all later reviews give exactly the
same received amount. An arbitrary promise dated after death contributes zero. -/
theorem received_at_close (h : MortalHistory I) (s : I) {n : ℕ} (hn : h.closes s ≤ n) :
    h.received s n = h.received s (h.closes s) := by
  simp [received, min_eq_right hn]

/-- At any review the original acute loss is fixed. Recipient-specific repair
is equivalent to covering that loss, including when the acute loss was zero. -/
theorem redress_iff_loss_covered (h : MortalHistory I) (s : I) (n : ℕ) :
    IndividualRedress (h.review n) s ↔ (h.review 0).loss s ≤ h.received s n := by
  have nonneg : 0 ≤ h.received s n := Finset.sum_nonneg fun t _ => (h.transfer t s).coe_nonneg
  change h.baseline s ≤ h.acute s + h.received s n ↔
    max 0 (h.baseline s - h.acute s) ≤ h.received s n
  rw [max_le_iff]
  constructor
  · intro covered
    exact ⟨nonneg, by linarith⟩
  · intro covered
    linarith [covered.2]

/-- Finite mortality makes the last shortfall permanent exactly when the total
that reached this bearer before closure is strictly less than the original loss. -/
theorem permanently_unredressed_iff (h : MortalHistory I) (s : I) :
    (∀ n, ¬ IndividualRedress (h.review n) s) ↔
      h.received s (h.closes s) < (h.review 0).loss s := by
  constructor
  · intro all
    exact lt_of_not_ge (fun enough => all _ ((h.redress_iff_loss_covered s _).2 enough))
  · intro short n repaired
    have cap : h.received s n ≤ h.received s (h.closes s) := by
      rcases le_total n (h.closes s) with early | late
      · exact h.received_mono s early
      · exact (h.received_at_close s late).le
    exact short.not_ge (((h.redress_iff_loss_covered s n).1 repaired).trans cap)

end MortalHistory

/-- In this encounter compulsion deprives the oppressed party of one unit of
the specified good. A single unit is available for repair in the last usable
slot. The practice and the subsequent recipient are independent choices. -/
def aftermath (practice : Practice) (payee : Party) : MortalHistory Party where
  baseline := fun _ => 1
  acute := fun i => if practice = compel ∧ i = oppressed then 0 else 1
  closes := fun _ => 2
  transfer := fun t i => if t = 1 ∧ i = payee then 1 else 0

/-- Paying somebody else can exhaust the same budget and leave the original
injustice forever unpaid. Payment to the injured party exactly at the last
opportunity yields restoration under the same mortality and historical loss. -/
theorem equal_transfers_opposite_redress :
    let diverted := aftermath compel oppressor
    let repaired := aftermath compel oppressed
    ¬ (proposal compel).Free ∧
    (∀ payee, ((aftermath respect payee).review 0).loss oppressed = 0) ∧
    (∀ n, diverted.received oppressor n + diverted.received oppressed n =
      repaired.received oppressor n + repaired.received oppressed n) ∧
    (diverted.review 0).loss oppressed = 1 ∧ (repaired.review 0).loss oppressed = 1 ∧
    (∀ n, ¬ IndividualRedress (diverted.review n) oppressed) ∧
    ¬ IndividualRedress (repaired.review 1) oppressed ∧
    ∀ n ≥ 2, SubsequentRestoration (repaired.review n) oppressed := by
  dsimp only
  have loss (i : Party) (n : ℕ) : ((aftermath compel i).review n).loss oppressed = 1 := by
    norm_num [MortalHistory.review, WelfareHistory.loss, aftermath]
  refine ⟨fun h => Practice.noConfusion ((proposal_free_iff compel).1 h), ?_, ?_,
    loss _ _, loss _ _, ?_, ?_, ?_⟩
  · intro payee
    norm_num [MortalHistory.review, WelfareHistory.loss, aftermath]
  · intro n
    simp [MortalHistory.received, aftermath]
  · apply ((aftermath compel oppressor).permanently_unredressed_iff oppressed).2
    rw [loss]
    simp [MortalHistory.received, aftermath]
  · rw [MortalHistory.redress_iff_loss_covered, loss]
    norm_num [MortalHistory.received, aftermath, Finset.sum_range_succ]
  · intro n hn
    refine ⟨by rw [loss]; norm_num, ?_⟩
    rw [MortalHistory.redress_iff_loss_covered, loss,
      MortalHistory.received_at_close _ _
        (show (aftermath compel oppressed).closes oppressed ≤ n from hn)]
    norm_num [MortalHistory.received, aftermath, Finset.sum_range_succ]

end

end DDF.Rivals.ExistentialismAndAbsurdism
