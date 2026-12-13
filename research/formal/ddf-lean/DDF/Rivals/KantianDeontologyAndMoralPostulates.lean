import DDF.Foundations.ResourceAllocationAndFairness
import DDF.Reality.JusticeRedressAndFinality
import Mathlib

/-!
# Kantian deontology, a kingdom of ends, and practical postulates

A maxim is tested under common adoption, and each affected bearer has a separate
claim to respect. The distributive example uses one index for both individual
provision and the social sum. Its units measure provision, never the price of a person.

For the Highest Good we fix a virtue profile independently of the distribution of
happiness. Positive proportionality models the distributive component of the ideal.
The practical argument takes both a duty and a possibility principle as premises.

Two boundary questions are independent of the distribution of happiness. Who is
covered by the prohibition on instrumentalization? What can later dutiful action
change about an outstanding claim and a missed occasion of service?
-/

namespace DDF.Rivals.KantianDeontologyAndMoralPostulates

open DDF.Foundations.ResourceAllocationAndFairness (FloorOn)
open DDF.Reality.JusticeRedressAndFinality
open scoped BigOperators

variable {P : Type*}

/-! ## Humanity and deliberate sacrifice -/

/-- Affected participants whose agency the act uses, those who could freely share
its end on truthful terms, and the provision each person actually receives. -/
structure Act (P : Type*) where
  used : Set P
  couldShareEnd : Set P
  provision : P → ℝ

def MerelyAsMeans (a : Act P) (p : P) : Prop :=
  p ∈ a.used ∧ p ∉ a.couldShareEnd

def Humanity (standing : Set P) (a : Act P) : Prop :=
  ∀ p ∈ standing, ¬ MerelyAsMeans a p

/-- The material bridge for choices that deliberately finance other ends from
protected provision. An accidental loss or a freely undertaken burden need not
satisfy this premise. -/
def ShortfallsAreImposed (s : Finset P) (floor : ℝ) (a : Act P) : Prop :=
  ∀ p ∈ s, a.provision p < floor → MerelyAsMeans a p

/-- Testing the prohibition one bearer at a time characterizes exactly the bridge
needed to infer a material floor, even when other participants are mistreated. -/
theorem individual_floor_iff (s : Finset P) (floor : ℝ) (a : Act P) :
    (∀ p ∈ s, Humanity {p} a → floor ≤ a.provision p) ↔
      ShortfallsAreImposed s floor a := by
  classical
  constructor
  · intro h p hp short
    by_contra free
    exact short.not_ge (h p hp (by simpa [Humanity] using free))
  · intro h p hp respect
    exact le_of_not_gt fun short => respect p rfl (h p hp short)

theorem humanity_protects_floor {s : Finset P} {standing : Set P} {floor : ℝ}
    {a : Act P} (covered : ↑s ⊆ standing) (respect : Humanity standing a)
    (imposed : ShortfallsAreImposed s floor a) : FloorOn s floor a.provision := by
  intro p hp
  exact le_of_not_gt fun short => respect p (covered hp) (imposed p hp short)

/-- A two-option menu. The proposed use of an innocent bearer produces any prescribed
positive net gain. The other option preserves universal respect and the material floor.
Innocence is an input about the bearer, independent of anyone's payoff. -/
theorem strict_gain_still_rules_out_sacrifice {s : Finset P} (size : 2 ≤ s.card)
    {innocent : Set P} {p : P} (hp : p ∈ s) (blameless : p ∈ innocent)
    {baseline : P → ℝ} {floor depth gain : ℝ} (safe : FloorOn s floor baseline)
    (hd : 0 < depth) (hg : 0 < gain) :
    ∃ keep take : Act P, Humanity Set.univ keep ∧ FloorOn s floor keep.provision ∧
      ShortfallsAreImposed s floor take ∧
      (∃ i ∈ innocent, i ∈ s ∧ MerelyAsMeans take i ∧ take.provision i = floor - depth) ∧
      (∀ q ≠ p, keep.provision q ≤ take.provision q) ∧
      (∑ q ∈ s, take.provision q) = (∑ q ∈ s, keep.provision q) + gain ∧
      (∑ q ∈ s, keep.provision q) < (∑ q ∈ s, take.provision q) ∧
      ¬ Humanity (↑s) take ∧ ¬ FloorOn s floor take.provision := by
  obtain ⟨v, victim, others, total⟩ :=
    DDF.Foundations.AgencyChoiceAndIncentives.exists_sacrifice_with_gain size hp safe hd hg
  let keep : Act P := ⟨Set.univ, Set.univ, baseline⟩
  let take : Act P := ⟨{p}, ∅, v⟩
  have used : MerelyAsMeans take p := ⟨rfl, Set.notMem_empty _⟩
  refine ⟨keep, take, fun i _ h => h.2 (Set.mem_univ i), safe, ?_,
    ⟨p, blameless, hp, used, victim⟩, others, total, ?_, fun h => h p hp used, ?_⟩
  · intro q hq short
    by_cases e : q = p
    · exact e ▸ used
    · exact False.elim (short.not_ge ((safe q hq).trans (others q e)))
  · change (∑ q ∈ s, baseline q) < ∑ q ∈ s, v q
    rw [total]
    linarith
  · intro h
    have ok : floor ≤ v p := h p hp
    linarith

/-! ## Common legislation and the possibility of the maxim's end -/

/-- Adopters follow one rule whenever its stated occasion applies. The efficacy
test asks whether their proposed end can still be achieved. The willing test
asks whether each legislator can rationally will the resulting practice. -/
structure Maxim (P : Type*) where
  occasion : Set P
  achieves : Set P → P → Prop
  canWill : P → Set P → Prop
  practice : Set P → Act P

def Universalizable (legislators : Set P) (m : Maxim P) : Prop :=
  (∀ p ∈ m.occasion, m.achieves m.occasion p) ∧
    ∀ p ∈ legislators, m.canWill p m.occasion

def KingdomOfEnds (legislators bearers : Set P) (m : Maxim P) : Prop :=
  Universalizable legislators m ∧ Humanity bearers (m.practice m.occasion)

/-- In this credit practice a deceptive assurance can obtain credit only while
someone remains a reliable promisor. The assurance uses the lender's agency
on terms the lender could not share if the deception were disclosed. -/
def falseAssurance (lender : P) : Maxim P where
  occasion := Set.univ
  achieves adopters _ := ∃ q, q ∉ adopters
  canWill p adopters := p = lender → adopters = ∅
  practice adopters := ⟨{p | p = lender ∧ adopters.Nonempty}, ∅, fun _ => 1⟩

theorem private_success_defeated_by_common_adoption {borrower lender : P}
    (different : borrower ≠ lender) :
    (falseAssurance lender).achieves {borrower} borrower ∧
      MerelyAsMeans ((falseAssurance lender).practice {borrower}) lender ∧
      ¬ (falseAssurance lender).achieves Set.univ borrower ∧
      ¬ Universalizable Set.univ (falseAssurance lender) := by
  have fails : ¬ (falseAssurance lender).achieves Set.univ borrower := by
    rintro ⟨q, hq⟩
    exact hq (Set.mem_univ _)
  exact ⟨⟨lender, different.symm⟩, ⟨⟨rfl, borrower, rfl⟩, Set.notMem_empty _⟩,
    fails, fun h => fails (h.1 borrower (Set.mem_univ _))⟩

/-- Each participant needs an undertaking from a distinct partner. Universal
participation supplies such a partner and everyone could share the agreement. -/
def mutualAssurance : Maxim P where
  occasion := Set.univ
  achieves adopters p := ∃ q ∈ adopters, q ≠ p
  canWill p adopters := p ∈ adopters → ∃ q ∈ adopters, q ≠ p
  practice adopters := ⟨adopters, adopters, fun _ => 1⟩

theorem mutual_assurance_kingdom_iff [Nonempty P] :
    KingdomOfEnds Set.univ Set.univ (mutualAssurance (P := P)) ↔ Nontrivial P := by
  constructor
  · intro h
    obtain ⟨p⟩ := ‹Nonempty P›
    obtain ⟨q, _, ne⟩ := h.1.1 p (Set.mem_univ _)
    exact ⟨q, p, ne⟩
  · intro h
    let : Nontrivial P := h
    have partner (p : P) : ∃ q ∈ (Set.univ : Set P), q ≠ p := by
      obtain ⟨q, hq⟩ := exists_ne p
      exact ⟨q, Set.mem_univ _, hq⟩
    exact ⟨⟨fun p _ => partner p, fun p _ _ => partner p⟩, fun _ _ use => use.2 use.1⟩

/-- A maxim of withholding aid achieves its immediate end of retaining one's
resources. A legislator who needs help to pursue indispensable ends must also
be able to will that some capable helper remains available. -/
def refuseAid (needs : Set P) (canHelp : P → P → Prop) : Maxim P where
  occasion := Set.univ
  achieves adopters p := p ∈ adopters
  canWill p adopters := p ∈ needs → ∃ q, q ∉ adopters ∧ canHelp q p
  practice _ := ⟨∅, ∅, fun _ => 1⟩

/-- Universal refusal is a coherent practice. Exactly the legislators who may
need aid obstruct willing it as law, even if nobody is instrumentally used. -/
theorem refusal_of_aid_test (legislators needs : Set P) (canHelp : P → P → Prop) :
    (∀ p, (refuseAid needs canHelp).achieves Set.univ p) ∧
      Humanity Set.univ ((refuseAid needs canHelp).practice Set.univ) ∧
      (Universalizable legislators (refuseAid needs canHelp) ↔ Disjoint legislators needs) := by
  refine ⟨Set.mem_univ, fun _ _ h => h.1, ?_⟩
  rw [Set.disjoint_left]
  constructor
  · intro law p legislator needy
    obtain ⟨q, outside, _⟩ := law.2 p legislator needy
    exact outside (Set.mem_univ q)
  · intro separate
    exact ⟨fun p _ => Set.mem_univ p,
      fun _ legislator needy => (separate legislator needy).elim⟩

/-- The practical exercise of freedom in a two-option menu. The legislator can
choose either maxim. When deception is more lucrative, the unique lawful choice
forgoes the greater reward. The incentive does not enter either test of the law. -/
theorem free_choice_against_incentive [Nontrivial P] (lender : P) (reward : Maxim P → ℝ)
    (premium : reward mutualAssurance < reward (falseAssurance lender)) :
    ∃ m ∈ ({mutualAssurance, falseAssurance lender} : Set (Maxim P)),
      KingdomOfEnds Set.univ Set.univ m ∧ reward m < reward (falseAssurance lender) ∧
      ∀ n ∈ ({mutualAssurance, falseAssurance lender} : Set (Maxim P)),
        KingdomOfEnds Set.univ Set.univ n ↔ n = m := by
  have lawful := (mutual_assurance_kingdom_iff (P := P)).2 inferInstance
  obtain ⟨other, ne⟩ := exists_ne lender
  have fails := (private_success_defeated_by_common_adoption (borrower := other) ne).2.2.2
  refine ⟨mutualAssurance, Set.mem_insert _ _, lawful, premium, ?_⟩
  rintro n (rfl | rfl)
  · exact iff_of_true lawful rfl
  · exact ⟨fun h => (fails h.1).elim, fun eqn => eqn ▸ lawful⟩

/-! ## Standing and the limits of an exercise criterion -/

/-- This witness can exploit precisely one person, while providing everyone with
the very same quantity. Its wrong lies in the terms of participation. -/
def targetedUse (p : P) : Act P := ⟨{p}, ∅, fun _ => 1⟩

/-- Enlarging the class of protected bearers strengthens the law. Conversely,
every missing bearer can be singled out by an otherwise respectful practice. -/
theorem respect_entails_iff_subset (S T : Set P) :
    (∀ a : Act P, Humanity S a → Humanity T a) ↔ T ⊆ S := by
  constructor
  · intro h p hp
    by_contra outside
    have allowed : Humanity S (targetedUse p) := by
      intro q hq used
      exact outside ((show q = p from used.1) ▸ hq)
    exact h _ allowed p hp ⟨rfl, Set.notMem_empty _⟩
  · exact fun incl a h p hp => h p (incl hp)

/-- These are stipulated individual cases. Diagnosis alone is no test of agency. -/
inductive LifeCase
  | legislator | infant | personWithAdvancedDementia
  deriving DecidableEq

open LifeCase in
/-- In this community the adult can legislate now and has obligations of care
toward both dependent bearers. Each dependent has embodied standing independently
of whether anyone actually fulfils those obligations. -/
def careOf (carer dependent : LifeCase) : Prop :=
  carer = legislator ∧ (dependent = infant ∨ dependent = personWithAdvancedDementia)

def activeNow : Set LifeCase := {.legislator}

def embodied : Set LifeCase := Set.univ

/-- The least standing rule extending the exercise criterion and protecting
everyone to whom a current legislator owes care. -/
def careStanding (active : Set P) (care : P → P → Prop) : Set P :=
  active ∪ {p | ∃ q ∈ active, care q p}

theorem careStanding_least (active T : Set P) (care : P → P → Prop) :
    careStanding active care ⊆ T ↔
      active ⊆ T ∧ ∀ q ∈ active, ∀ p, care q p → p ∈ T := by
  constructor
  · intro h
    exact ⟨fun _ hp => h (Or.inl hp), fun q hq p hc => h (Or.inr ⟨q, hq, hc⟩)⟩
  · rintro ⟨inc, closed⟩ p (hp | ⟨q, hq, hc⟩)
    · exact inc hp
    · exact closed q hq p hc

open LifeCase in
theorem dependent_bearers_witness :
    careStanding activeNow careOf = embodied ∧
      ∃ a : Act LifeCase, Humanity activeNow a ∧
        MerelyAsMeans a infant ∧ MerelyAsMeans a personWithAdvancedDementia ∧
        ¬ Humanity (careStanding activeNow careOf) a ∧ ¬ Humanity embodied a := by
  have allCovered : careStanding activeNow careOf = embodied := by
    apply Set.eq_univ_of_forall
    intro p
    cases p with
    | legislator => exact Or.inl rfl
    | infant => exact Or.inr ⟨legislator, rfl, rfl, Or.inl rfl⟩
    | personWithAdvancedDementia => exact Or.inr ⟨legislator, rfl, rfl, Or.inr rfl⟩
  let a : Act LifeCase := ⟨{p | p ≠ legislator}, ∅, fun _ => 1⟩
  have baby : MerelyAsMeans a infant := ⟨by decide, Set.notMem_empty _⟩
  have elder : MerelyAsMeans a personWithAdvancedDementia := ⟨by decide, Set.notMem_empty _⟩
  have forbidden : ¬ Humanity embodied a := fun h => h infant (Set.mem_univ _) baby
  refine ⟨allCovered, a, ?_, baby, elder, allCovered ▸ forbidden, forbidden⟩
  intro p hp used
  exact used.1 (show p = legislator from hp)

/-! ## Virtue, happiness and the practical possibility of the Highest Good -/

section Distribution

variable [Fintype P]

/-- Cardinal, nonnegative measurements on a common scale. A positive total makes
the proportionality factor identifiable. Virtue is given before happiness is chosen. -/
def PositiveVirtue (v : P → ℝ) : Prop :=
  (∀ p, 0 ≤ v p) ∧ 0 < ∑ p, v p

def Proportionate (v h : P → ℝ) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ p, h p = k * v p

/-- A concrete order distributing the available happiness in proportion to virtue. -/
noncomputable def proportionalShare (pool : ℝ) (v : P → ℝ) (p : P) : ℝ :=
  (pool / ∑ q, v q) * v p

/-- Conservation and positive proportionality determine the distribution uniquely. -/
theorem proportionate_iff_share {v h : P → ℝ} {pool : ℝ} (hv : PositiveVirtue v)
    (positive : 0 < pool) (conserved : ∑ p, h p = pool) :
    Proportionate v h ↔ h = proportionalShare pool v := by
  constructor
  · rintro ⟨k, _, factor⟩
    have total : pool = k * ∑ p, v p := by
      rw [← conserved, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => factor p
    have scale := (div_eq_iff hv.2.ne').2 total
    funext p
    exact (factor p).trans (congrArg (· * v p) scale.symm)
  · rintro rfl
    exact ⟨_, div_pos positive hv.2, fun _ => rfl⟩

theorem share_feasible {pool : ℝ} (positive : 0 < pool) {v : P → ℝ}
    (hv : PositiveVirtue v) :
    (∀ p, 0 ≤ proportionalShare pool v p) ∧ (∑ p, proportionalShare pool v p) = pool ∧
      Proportionate v (proportionalShare pool v) := by
  have k := div_pos positive hv.2
  refine ⟨fun p => mul_nonneg k.le (hv.1 p), ?_, _, k, fun _ => rfl⟩
  unfold proportionalShare
  rw [← Finset.mul_sum, div_mul_cancel₀ _ hv.2.ne']

/-- With a protected common base, only the surplus is apportioned by merit.
Even a bearer with zero measured virtue receives the entire base. -/
theorem unique_distribution_above_floor (floor : ℝ) {pool : ℝ} (positive : 0 < pool)
    {v : P → ℝ} (hv : PositiveVirtue v) :
    ∃! h : P → ℝ, FloorOn Finset.univ floor h ∧
      (∑ p, (h p - floor)) = pool ∧ Proportionate v (fun p => h p - floor) := by
  obtain ⟨nonneg, conserved, prop⟩ := share_feasible positive hv
  let h (p : P) := floor + proportionalShare pool v p
  have surplus (p : P) : h p - floor = proportionalShare pool v p := by dsimp [h]; ring
  refine ⟨h, ⟨fun p _ => le_add_of_nonneg_right (nonneg p), ?_, ?_⟩, ?_⟩
  · simpa only [surplus] using conserved
  · simpa only [surplus] using prop
  · rintro other ⟨_, spent, aligned⟩
    have eqn := (proportionate_iff_share hv positive spent).1 aligned
    funext p
    have atPerson := congrFun eqn p
    change other p - floor = proportionalShare pool v p at atPerson
    dsimp [h]
    linarith

omit [Fintype P] in
/-- This empirical obstruction includes ties in happiness between unequally
virtuous persons. A strictly positive proportionality factor preserves strict order. -/
theorem empirical_reversal_excludes_alignment {v h : P → ℝ} {i j : P}
    (merit : v i < v j) (fortune : h j ≤ h i) : ¬ Proportionate v h := by
  rintro ⟨k, hk, factor⟩
  rw [factor i, factor j] at fortune
  exact (not_lt_of_ge fortune) (mul_lt_mul_of_pos_left merit hk)

/-- Feasible outcomes and required ends are different parts of a practical standpoint.
An end is a set of possible happiness profiles at the given level of virtue. -/
structure PracticalHorizon (P : Type*) where
  possible : (P → ℝ) → Set (P → ℝ)
  required : (P → ℝ) → Set (Set (P → ℝ))

def OughtImpliesCan (H : PracticalHorizon P) : Prop :=
  ∀ v, PositiveVirtue v → ∀ goal ∈ H.required v, ∃ h ∈ H.possible v, h ∈ goal

def HighestGoodMandate (H : PracticalHorizon P) : Prop :=
  ∀ v, PositiveVirtue v → {h | Proportionate v h} ∈ H.required v

def ConservesPool (H : PracticalHorizon P) (pool : ℝ) : Prop :=
  ∀ v, PositiveVirtue v → ∀ h ∈ H.possible v, (∑ p, h p) = pool

/-- What practical commitment requires of a horizon: one explicit common rule
must be possible for every eligible virtue profile. Wherever empirical fortune
reverses merit, the required possibility differs from the observed outcome. -/
theorem highestGood_requires_moralOrder (H : PracticalHorizon P) {pool : ℝ}
    (positive : 0 < pool) (budget : ConservesPool H pool)
    (duty : HighestGoodMandate H) (can : OughtImpliesCan H) :
    ∀ v, PositiveVirtue v →
      proportionalShare pool v ∈ H.possible v ∧
      ∀ (observed : P → ℝ) (i j : P), v i < v j → observed j ≤ observed i →
        proportionalShare pool v ≠ observed := by
  intro v hv
  obtain ⟨h, feasible, aligned⟩ := can v hv _ (duty v hv)
  have eqn := (proportionate_iff_share hv positive (budget v hv h feasible)).1 aligned
  refine ⟨eqn ▸ feasible, ?_⟩
  rintro observed i j merit fortune rfl
  exact empirical_reversal_excludes_alignment merit fortune (share_feasible positive hv).2.2

/-- Two possible completions share one empirical distribution. The switch changes
the horizon of possibility while leaving the requirement and the observation fixed. -/
def distributionHorizon (extendsFortune : Bool) (pool : ℝ) (observed : P → ℝ) :
    PracticalHorizon P where
  possible v := {h | h = observed ∨ (extendsFortune = true ∧ h = proportionalShare pool v)}
  required v := {{h | Proportionate v h}}

theorem practical_antinomy_witness :
    ∃ (v fortune : Fin 2 → ℝ), PositiveVirtue v ∧ (∑ p, fortune p) = 3 ∧
      v 0 < v 1 ∧ fortune 1 < fortune 0 ∧ ¬ Proportionate v fortune ∧
      HighestGoodMandate (distributionHorizon false 3 fortune) ∧
      ¬ OughtImpliesCan (distributionHorizon false 3 fortune) ∧
      HighestGoodMandate (distributionHorizon true 3 fortune) ∧
      ConservesPool (distributionHorizon true 3 fortune) 3 ∧
      OughtImpliesCan (distributionHorizon true 3 fortune) := by
  let v : Fin 2 → ℝ := ![1, 2]
  let fortune : Fin 2 → ℝ := ![2, 1]
  have hv : PositiveVirtue v := by
    constructor
    · intro p
      fin_cases p <;> norm_num [v]
    · norm_num [v, Fin.sum_univ_succ]
  have pool : (∑ p, fortune p) = 3 := by norm_num [fortune, Fin.sum_univ_succ]
  have merit : v 0 < v 1 := by norm_num [v]
  have luck : fortune 1 < fortune 0 := by norm_num [fortune]
  have skew := empirical_reversal_excludes_alignment merit luck.le
  refine ⟨v, fortune, hv, pool, merit, luck, skew, fun _ _ => rfl, ?_, fun _ _ => rfl, ?_, ?_⟩
  · intro can
    obtain ⟨h, possible, aligned⟩ := can v hv _ (show
      {h | Proportionate v h} ∈ (distributionHorizon false 3 fortune).required v from rfl)
    rcases possible with rfl | ⟨impossible, _⟩
    · exact skew aligned
    · contradiction
  · intro u hu h possible
    rcases possible with rfl | ⟨_, rfl⟩
    · exact pool
    · exact (share_feasible (by norm_num : (0 : ℝ) < 3) hu).2.1
  · rintro u hu goal (rfl : goal = {h | Proportionate u h})
    exact ⟨_, Or.inr ⟨rfl, rfl⟩, (share_feasible (by norm_num : (0 : ℝ) < 3) hu).2.2⟩

end Distribution

/-! ## The horizon of continued moral progress -/

/-- The practical premise behind indefinite progress: at every lived, unfinished
stage a strictly better later stage of the same life must still be possible. -/
def FurtherProgress (days : Set ℕ) (attained : ℕ → ℝ) (ideal : ℝ) : Prop :=
  ∀ t ∈ days, attained t < ideal → ∃ s ∈ days, t < s ∧ attained t < attained s

/-- For a strictly improving life that is unfinished at every lived stage,
continued progress is possible exactly when the lived horizon is unbounded.
This is the temporal condition in the practical postulate of immortality. -/
theorem progress_iff_unbounded {days : Set ℕ} (lived : days.Nonempty)
    {attained : ℕ → ℝ} {ideal : ℝ} (growth : StrictMono attained)
    (unfinished : ∀ t ∈ days, attained t < ideal) :
    FurtherProgress days attained ideal ↔ ∀ n, ∃ t ∈ days, n < t := by
  constructor
  · intro further
    have reach (n : ℕ) : ∃ t ∈ days, n ≤ t := by
      induction n with
      | zero =>
        obtain ⟨t, ht⟩ := lived
        exact ⟨t, ht, Nat.zero_le _⟩
      | succ n ih =>
        obtain ⟨t, ht, lb⟩ := ih
        obtain ⟨s, hs, later, _⟩ := further t ht (unfinished t ht)
        exact ⟨s, hs, Nat.succ_le_of_lt (lb.trans_lt later)⟩
    exact fun n => reach (n + 1)
  · intro unbounded t _ _
    obtain ⟨s, hs, later⟩ := unbounded t
    exact ⟨s, hs, later, growth later⟩

/-- A bounded degree of attainment approaches its ideal over unbounded time.
Every finite stage remains improvable, including the initial stage. -/
theorem indefinite_progress_witness :
    ∃ v : ℕ → ℝ, v 0 = 0 ∧ StrictMono v ∧ (∀ n, v n < 1) ∧
      Filter.Tendsto v Filter.atTop (nhds 1) ∧ FurtherProgress Set.univ v 1 := by
  let v (n : ℕ) := finiteParticipation n - 1
  have growth : StrictMono v := fun _ _ h => sub_lt_sub_right (finite_participation_strictly_grows h) _
  have unfinished (n : ℕ) : v n < 1 := by
    dsimp [v]
    linarith [(finite_participation_bounds n).2]
  refine ⟨v, by norm_num [v, finiteParticipation], growth, unfinished, ?_, ?_⟩
  · have limit := finite_participation_limit.sub (tendsto_const_nhds (x := (1 : ℝ)))
    norm_num at limit
    exact limit
  · exact (progress_iff_unbounded Set.univ_nonempty growth (fun t _ => unfinished t)).2
      fun n => ⟨n + 1, Set.mem_univ _, Nat.lt_succ_self _⟩

/-! ## The power to legislate, the authority to pardon, and renewed conduct -/

section Grace

variable {E G C R D : Type*}

/-- Only work beyond an already due obligation is available to repay an earlier
debt. A release is measured in the same units as that debt. -/
def CanSettle (days : Finset ℕ) (due work : ℕ → ℕ) (debt released : ℕ) : Prop :=
  ∃ payment : ℕ → ℕ, (∀ t ∈ days, payment t ≤ work t - due t) ∧
    debt ≤ released + ∑ t ∈ days, payment t

/-- Sharp lower bound on the release required after all transferable surplus is
credited. Equality is attainable by applying the full available surplus. -/
theorem canSettle_iff (days : Finset ℕ) (due work : ℕ → ℕ) (debt released : ℕ) :
    CanSettle days due work debt released ↔
      debt - (∑ t ∈ days, (work t - due t)) ≤ released := by
  constructor
  · rintro ⟨payment, cap, covered⟩
    have limit := Finset.sum_le_sum cap
    omega
  · intro enough
    refine ⟨fun t => work t - due t, fun _ _ => le_rfl, ?_⟩
    change debt ≤ released + ∑ t ∈ days, (work t - due t)
    omega

/-- With no surplus, perfect compliance at every later date leaves the whole
earlier debt to be released. The result holds at every finite horizon. -/
theorem dutiful_work_leaves_principal (days : Finset ℕ) (due : ℕ → ℕ) (debt released : ℕ) :
    CanSettle days due due debt released ↔ debt ≤ released := by
  simp [canSettle_iff]

/-- Each attempted release is evaluated against the ledger left by its predecessors. -/
noncomputable def hearRequests (l : AccountabilityLedger P E G C R) :
    List (WaiverRequest P E G C R) → AccountabilityLedger P E G C R
  | [] => l
  | w :: rest => hearRequests (l.release w) rest

/-- However many declarations an agent makes, a distinct victim's claim retains
exactly its original status. Even valid releases of the agent's own claims may
be interleaved with unsuccessful attempts to release the victim's claim. -/
theorem self_legislation_preserves_victim_claim (agent : P)
    (c : RemedyClaim P E G C R) (other : agent ≠ c.wrong.wrong.victim)
    (l : AccountabilityLedger P E G C R) (requests : List (WaiverRequest P E G C R))
    (own : ∀ w ∈ requests, w.signer = agent) :
    c ∈ (hearRequests l requests).accounts.owed ↔ c ∈ l.accounts.owed := by
  induction requests generalizing l with
  | nil => rfl
  | cons w rest ih =>
    have tail := ih (l.release w) (fun u hu => own u (List.mem_cons_of_mem _ hu))
    change c ∈ (hearRequests (l.release w) rest).accounts.owed ↔ _
    rw [tail]
    by_cases valid : ScopedVoluntaryWaiver l w
    · have different : c ≠ w.claim := by
        rintro rfl
        exact other ((own w (List.mem_cons_self ..)).symm.trans valid.victim)
      rw [valid_release_scope l w valid]
      exact ⟨fun h => h.1, fun h => ⟨h, different⟩⟩
    · rw [invalid_release_inert l w valid]

/-- Renewal is measured by actual performance of every subsequently entrusted duty. -/
def RenewedAfter (h : ServiceHistory P D) (day : ℕ) (p : P) : Prop :=
  ∀ t > day, h.entrusted t p ⊆ h.performed t p

def reformFrom (h : ServiceHistory P D) (day : ℕ) : ServiceHistory P D :=
  h.continueAfter ⟨h.entrusted, h.entrusted⟩ day

/-- Even complete future fidelity cannot perform an omitted duty on its original
date. The concrete continuation preserves each entry of the earlier record. -/
theorem renewal_preserves_dated_loss (h : ServiceHistory P D) (day : ℕ) (p : P) :
    RenewedAfter (reformFrom h day) day p ∧
      ∀ t ≤ day, ∀ d, HistoricalLoss (reformFrom h day) t p d ↔ HistoricalLoss h t p d := by
  obtain ⟨past, future⟩ :=
    arbitrary_continuation_preserves_record h (⟨h.entrusted, h.entrusted⟩ : ServiceHistory P D) day
  constructor
  · intro t ht
    obtain ⟨duties, work⟩ := future t ht
    simpa only [reformFrom, duties, work] using (Set.Subset.rfl : h.entrusted t p ⊆ h.entrusted t p)
  · exact fun _ ht d => historical_loss_invariant past ht p d

/-- A specific injured person's release can coexist with renewed care, a truthful
record and an outstanding alternative remedy. The offender's own declarations,
even with a completely reformed future, leave the original claim outstanding. -/
theorem pardon_and_renewal_witness :
    ∃ (l : AccountabilityLedger Bool Bool Bool Bool Bool)
      (w : WaiverRequest Bool Bool Bool Bool Bool) (past : ServiceHistory Bool EntrustedService),
      w.claim.wrong = deniedCare ∧ ScopedVoluntaryWaiver l w ∧
      (∀ requests : List (WaiverRequest Bool Bool Bool Bool Bool),
        (∀ u ∈ requests, u.signer = w.claim.wrong.wrong.offender) →
        w.claim ∈ (hearRequests l requests).accounts.owed) ∧
      w.claim ∉ (l.release w).accounts.owed ∧ w.alternative ∈ (l.release w).accounts.owed ∧
      (w.signer, w.claim.wrong) ∈ (l.release w).accounts.history ∧
      ¬ RenewedAfter past 0 w.claim.wrong.wrong.offender ∧
      RenewedAfter (reformFrom past 0) 0 w.claim.wrong.wrong.offender ∧
      HistoricalLoss (reformFrom past 0) 0 w.claim.wrong.wrong.offender .care ∧
      EntrustedService.care ∈ (reformFrom past 0).performed 1 w.claim.wrong.wrong.offender := by
  obtain ⟨l, w, _, _, _, event, _, _, valid, _⟩ := waiver_without_repair_possible
  let agent := w.claim.wrong.wrong.offender
  have distinct : agent ≠ w.claim.wrong.wrong.victim := by
    dsimp [agent]
    rw [event]
    decide
  have release := release_preserves_accountability l w valid
  let past : ServiceHistory Bool EntrustedService := ⟨fun _ _ => {.care}, fun _ _ => ∅⟩
  have renewed := renewal_preserves_dated_loss past 0 agent
  have omitted : HistoricalLoss past 0 agent .care := ⟨rfl, Set.notMem_empty _⟩
  refine ⟨l, w, past, event, valid, ?_, release.2.1, release.2.2.1, release.1,
    ?_, renewed.1, (renewed.2 0 le_rfl _).2 omitted, ?_⟩
  · intro requests own
    exact (self_legislation_preserves_victim_claim agent w.claim distinct l requests own).2
      (valid.certified.outstanding rfl)
  · intro later
    exact Set.notMem_empty _ (later 1 (by decide) (show EntrustedService.care ∈ past.entrusted 1 agent from rfl))
  · exact renewed.1 1 (by decide) (by simp [reformFrom, ServiceHistory.continueAfter, past])

end Grace

end DDF.Rivals.KantianDeontologyAndMoralPostulates
