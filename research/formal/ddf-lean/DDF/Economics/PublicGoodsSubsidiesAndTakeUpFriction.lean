import DDF.Foundations.ResourceAllocationAndFairness
import DDF.Reality.InstitutionsPowerAndAccountability

/-!
# Subsidy take-up, the unit of entitlement, and renewal

A filing requirement consumes time at a claimant-specific price. In a pool already
cleared to receive payment on filing, actual entitlement and willingness to file
are separate attributes. Type I counts eligible nonrecipients and Type II counts
ineligible recipients. Indifference is resolved in favor of filing.

For means testing, the statutory unit is a person and the observed unit can be a
household. For renewal, welfare is the incumbent's value of continued receipt net
of compliance costs, with the option to forgo the benefit worth zero.
-/

namespace DDF.Economics.PublicGoodsSubsidiesAndTakeUpFriction

open DDF.Foundations.ResourceAllocationAndFairness (weightedTotal)
open DDF.Reality.InstitutionsPowerAndAccountability (DecisionFootprint)
open scoped NNReal

noncomputable section

variable {ι : Type*}

/-- The private value of receipt need not reveal legal eligibility. The time price
includes earnings forgone or the cost of replacing care during compliance. -/
structure FilingProfile (ι : Type*) where
  eligible : ι → Bool
  value : ι → ℝ≥0
  timePrice : ι → ℝ≥0

namespace FilingProfile

variable (p : FilingProfile ι)

abbrev Files (f : ℝ≥0) (i : ι) : Prop := f * p.timePrice i ≤ p.value i

def typeI (s : Finset ι) (f : ℝ≥0) : Finset ι :=
  s.filter fun i => p.eligible i = true ∧ ¬ p.Files f i

def typeII (s : Finset ι) (f : ℝ≥0) : Finset ι :=
  s.filter fun i => p.eligible i = false ∧ p.Files f i

/-- The open upper cost boundary accounts for filing at indifference. -/
def crossers (s : Finset ι) (entitled : Bool) (f g : ℝ≥0) : Finset ι :=
  s.filter fun i => p.eligible i = entitled ∧ p.Files f i ∧ p.value i < g * p.timePrice i

theorem files_antitone (i : ι) {f g : ℝ≥0} (h : f ≤ g) (hg : p.Files g i) :
    p.Files f i :=
  (mul_le_mul_of_nonneg_right h zero_le).trans hg

theorem typeI_mono (s : Finset ι) {f g : ℝ≥0} (h : f ≤ g) :
    p.typeI s f ⊆ p.typeI s g := by
  intro i hi
  obtain ⟨hs, he, hf⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hs, he, fun hg => hf (p.files_antitone i h hg)⟩

theorem typeII_anti (s : Finset ι) {f g : ℝ≥0} (h : f ≤ g) :
    p.typeII s g ⊆ p.typeII s f := by
  intro i hi
  obtain ⟨hs, he, hg⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hs, he, p.files_antitone i h hg⟩

/-- Both movements in the error ledger count the people who cross the same
participation boundary, partitioned by their true entitlement. -/
theorem error_counts (s : Finset ι) {f g : ℝ≥0} (h : f ≤ g) :
    (p.typeI s g).card = (p.typeI s f).card + (p.crossers s true f g).card ∧
    (p.typeII s f).card = (p.typeII s g).card + (p.crossers s false f g).card := by
  classical
  have newly : p.typeI s g \ p.typeI s f = p.crossers s true f g := by
    ext i
    simp only [typeI, crossers, Finset.mem_sdiff, Finset.mem_filter, Files, not_le]
    exact ⟨fun ⟨⟨hs, he, hg⟩, hn⟩ => ⟨hs, he, le_of_not_gt (fun hf => hn ⟨hs, he, hf⟩), hg⟩,
      fun ⟨hs, he, hf, hg⟩ => ⟨⟨hs, he, hg⟩, fun old => (not_lt_of_ge hf) old.2.2⟩⟩
  have removed : p.typeII s f \ p.typeII s g = p.crossers s false f g := by
    ext i
    simp only [typeII, crossers, Finset.mem_sdiff, Finset.mem_filter, Files]
    exact ⟨fun ⟨⟨hs, he, hf⟩, hn⟩ => ⟨hs, he, hf, lt_of_not_ge (fun hg => hn ⟨hs, he, hg⟩)⟩,
      fun ⟨hs, he, hf, hg⟩ => ⟨⟨hs, he, hf⟩, fun old => (not_le_of_gt hg) old.2.2⟩⟩
  obtain h₁ := Finset.card_sdiff_add_card_eq_card (p.typeI_mono s h)
  obtain h₂ := Finset.card_sdiff_add_card_eq_card (p.typeII_anti s h)
  rw [newly, add_comm] at h₁
  rw [removed, add_comm] at h₂
  exact ⟨h₁.symm, h₂.symm⟩

theorem exclusion_strict_iff (s : Finset ι) {f g : ℝ≥0} (h : f ≤ g) :
    (p.typeI s f).card < (p.typeI s g).card ↔
      ∃ i ∈ s, p.eligible i = true ∧ f * p.timePrice i ≤ p.value i ∧
        p.value i < g * p.timePrice i := by
  rw [(p.error_counts s h).1, Nat.lt_add_right_iff_pos, Finset.card_pos]
  simp [crossers, Finset.Nonempty, Files]

/-- Holding the value of receipt fixed, or lowering it, propagates nonfiling
from a lower time price to a higher one. -/
theorem exclusion_of_higher_time_price {f : ℝ≥0} {i j : ι} (s : Finset ι)
    (hj : j ∈ s) (eligible : p.eligible j = true) (price : p.timePrice i ≤ p.timePrice j)
    (value : p.value j ≤ p.value i) (absent : ¬ p.Files f i) : j ∈ p.typeI s f := by
  apply Finset.mem_filter.mpr
  exact ⟨hj, eligible, fun filed =>
    absent ((mul_le_mul_of_nonneg_left price zero_le).trans (filed.trans value))⟩

/-- A continuum of eligible claimants with identical unit benefits and all
nonnegative time prices. One fixed population witnesses every strict increase. -/
def equalBenefitPopulation : FilingProfile ℝ≥0 := ⟨fun _ => true, fun _ => 1, id⟩

theorem equal_benefit_exclusions_strictMono :
    StrictMono (fun f : ℝ≥0 => {t : ℝ≥0 | ¬ equalBenefitPopulation.Files f t}) := by
  intro f g h
  obtain ⟨q, fq, qg⟩ := exists_between h
  have pos : 0 < q := zero_le.trans_lt fq
  have filed : equalBenefitPopulation.Files f q⁻¹ := by
    change f * q⁻¹ ≤ 1
    exact (mul_inv_le_iff₀ pos).2 (by simpa using fq.le)
  have leaves : ¬ equalBenefitPopulation.Files g q⁻¹ := by
    intro hg
    change g * q⁻¹ ≤ 1 at hg
    apply qg.not_ge
    simpa using (mul_inv_le_iff₀ pos).1 hg
  change {t | ¬ equalBenefitPopulation.Files f t} ⊂ {t | ¬ equalBenefitPopulation.Files g t}
  refine (Set.ssubset_iff_of_subset ?_).2 ⟨q⁻¹, leaves, fun denied => denied filed⟩
  intro t absent high
  exact absent (equalBenefitPopulation.files_antitone t h.le high)

/-- Two eligible households value receipt equally. The third claimant is
ineligible but can initially collect. -/
def exampleRoster : FilingProfile (Fin 3) where
  eligible := ![true, true, false]
  value := ![4, 4, 3]
  timePrice := ![3, 1, 2]

theorem targeted_screen_countermodel :
    exampleRoster.typeI .univ 0 = exampleRoster.typeI .univ 1 ∧
    exampleRoster.typeI .univ 1 = ∅ ∧
    exampleRoster.typeI .univ 2 = {0} ∧
    exampleRoster.typeII .univ 1 = {2} ∧
    exampleRoster.typeII .univ 2 = ∅ ∧
    (∀ j, j ≠ 0 → exampleRoster.timePrice j < exampleRoster.timePrice 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (apply Finset.ext; intro i
       simp only [typeI, typeII, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton]
       fin_cases i <;> norm_num [Files, exampleRoster])
    | (intro j; fin_cases j <;> norm_num [exampleRoster])

end FilingProfile

/-! ## Household observations and individual entitlement -/

structure HouseholdRegister (Person Household : Type*) where
  home : Person → Household
  income : Person → ℕ

namespace HouseholdRegister

variable {P H : Type*} (r : HouseholdRegister P H)

def Entitled (limit : ℕ) (i : P) : Prop := r.income i ≤ limit

def WrongfulDenial (report : H → ℕ) (limit : ℕ) (i : P) : Prop :=
  r.Entitled limit i ∧ ¬ report (r.home i) ≤ limit

/-- A verdict shared by all members represents personal entitlements exactly
if and only if entitlement is constant within each household. -/
theorem household_rule_exists_iff (limit : ℕ) :
    (∃ award : H → Prop, ∀ i, award (r.home i) ↔ r.Entitled limit i) ↔
      ∀ i j, r.home i = r.home j → (r.Entitled limit i ↔ r.Entitled limit j) := by
  constructor
  · rintro ⟨award, exactAt⟩ i j same
    rw [← exactAt i, ← exactAt j, same]
  · intro homogeneous
    refine ⟨fun h => ∃ i, r.home i = h ∧ r.Entitled limit i, fun j => ⟨?_, ?_⟩⟩
    · rintro ⟨i, same, yes⟩
      exact (homogeneous i j same).mp yes
    · exact fun yes => ⟨j, rfl, yes⟩

variable [Fintype P] [DecidableEq H]

def residents (h : H) : Finset P := Finset.univ.filter fun i => r.home i = h

def total (h : H) : ℕ := ∑ i ∈ r.residents h, r.income i

def Accurate (report : H → ℕ) : Prop := ∀ h, report h = r.total h

variable [DecidableEq P]

def otherIncome (i : P) : ℕ := ∑ j ∈ (r.residents (r.home i)).erase i, r.income j

theorem total_eq_own_add_others (i : P) :
    r.total (r.home i) = r.income i + r.otherIncome i :=
  (Finset.add_sum_erase _ r.income (by simp [residents] : i ∈ r.residents (r.home i))).symm

/-- The remaining personal allowance is an exact threshold for co-resident
income even if every recorded household total is correct. -/
theorem accurate_denial_iff {report : H → ℕ} (accurate : r.Accurate report)
    (limit : ℕ) (i : P) :
    r.WrongfulDenial report limit i ↔
      r.income i ≤ limit ∧ limit - r.income i < r.otherIncome i := by
  rw [WrongfulDenial, Entitled, accurate, r.total_eq_own_add_others]
  omega

/-- Corroboration across every operative source can make a wrongful denial
reproducible. Each source supplies exactly the household income. -/
theorem corroborated_wrongful_denial {Record Rule : Type*} (foot : DecisionFootprint Record Rule)
    (reports : Record ⊕ Rule → H → ℕ) (live : foot.operative.Nonempty)
    (accurate : ∀ src ∈ foot.operative, r.Accurate (reports src))
    {limit : ℕ} {i : P} (personal : r.income i ≤ limit)
    (others : limit - r.income i < r.otherIncome i) :
    r.Entitled limit i ∧
      foot.ReliableDecision (fun src => decide (reports src (r.home i) ≤ limit)) false := by
  refine ⟨personal, (foot.reliable_iff_live_and_agrees _ _).2 ⟨live, ?_⟩⟩
  intro src hs
  exact decide_eq_false ((r.accurate_denial_iff (accurate src hs) limit i).2 ⟨personal, others⟩).2

def twoResidents : HouseholdRegister Bool Unit where
  home := fun _ => ()
  income := fun earner => if earner then 9 else 2

theorem exact_data_mixed_household :
    twoResidents.Accurate (fun _ => 11) ∧
    twoResidents.WrongfulDenial (fun _ => 11) 5 false ∧
    ¬ ∃ award : Unit → Prop, ∀ i, award (twoResidents.home i) ↔ twoResidents.Entitled 5 i := by
  refine ⟨?_, by norm_num [WrongfulDenial, Entitled, twoResidents], ?_⟩
  · intro h
    cases h
    decide
  · intro possible
    have same := (twoResidents.household_rule_exists_iff 5).1 possible false true rfl
    norm_num [Entitled, twoResidents] at same

end HouseholdRegister

/-! ## Renewal defaults and beneficiary welfare -/

/-- Both statuses describe genuinely entitled incumbents. A missing return at
the deadline may still be resolved by assisted review. -/
inductive RenewalRecord
  | verified
  | missing
  deriving DecidableEq

structure RenewalCase where
  record : RenewalRecord
  benefit : ℝ
  cost : ℝ
  benefit_pos : 0 < benefit
  cost_nonneg : 0 ≤ cost

namespace RenewalCase

/-- Assisted renewal permits either completing a review at private cost or
declining. Someone facing a cost above the award can walk away. -/
def assisted (c : RenewalCase) : ℝ := max 0 (c.benefit - c.cost)

/-- The switches govern separate decisions. With either switch off, the
corresponding group retains access to the assisted review procedure. -/
def welfare (c : RenewalCase) (continueVerified terminateMissing : Bool) : ℝ :=
  match c.record with
  | .verified => if continueVerified then c.benefit else c.assisted
  | .missing => if terminateMissing then 0 else c.assisted

def saving (c : RenewalCase) : ℝ :=
  if c.record = .verified then min c.benefit c.cost else 0

def loss (c : RenewalCase) : ℝ :=
  if c.record = .missing then c.assisted else 0

theorem continuation_gain (c : RenewalCase) :
    c.welfare true false - c.assisted = c.saving := by
  cases h : c.record with
  | missing => simp [welfare, saving, h]
  | verified =>
    by_cases affordable : c.cost ≤ c.benefit
    · simp [welfare, saving, assisted, h, min_eq_right affordable,
        max_eq_right (sub_nonneg.mpr affordable)]
    · simp [welfare, saving, assisted, h, min_eq_left (le_of_not_ge affordable),
        max_eq_left (sub_nonpos.mpr (le_of_not_ge affordable))]

theorem termination_loss (c : RenewalCase) :
    c.assisted - c.welfare false true = c.loss := by
  cases h : c.record <;> simp [welfare, loss, h]

theorem continuation_strict_iff (c : RenewalCase) :
    c.assisted < c.welfare true false ↔ c.record = .verified ∧ 0 < c.cost := by
  rw [← sub_pos, c.continuation_gain]
  cases h : c.record <;> simp [saving, h, lt_min_iff, c.benefit_pos]

theorem termination_strict_iff (c : RenewalCase) :
    c.welfare false true < c.assisted ↔ c.record = .missing ∧ c.cost < c.benefit := by
  rw [← sub_pos, c.termination_loss]
  cases h : c.record <;> simp [loss, assisted, h, lt_max_iff]

theorem combined_change (c : RenewalCase) :
    c.welfare true true - c.assisted = c.saving - c.loss := by
  cases h : c.record with
  | verified => simpa [welfare, loss, h] using c.continuation_gain
  | missing => simp [welfare, saving, loss, h]

end RenewalCase

section PopulationWelfare

variable (s : Finset ι) (mass : ι → ℝ) (cases : ι → RenewalCase)

/-- With nonnegative population weights, a strict individual effect is strict
in aggregate whenever the affected case carries positive weight. -/
theorem renewal_asymmetry (weights : ∀ i ∈ s, 0 ≤ mass i)
    (verified : ∃ i ∈ s, 0 < mass i ∧ (cases i).record = .verified ∧ 0 < (cases i).cost)
    (missing : ∃ i ∈ s, 0 < mass i ∧ (cases i).record = .missing ∧
      (cases i).cost < (cases i).benefit) :
    weightedTotal s mass (fun i => (cases i).welfare false true) <
        weightedTotal s mass (fun i => (cases i).assisted) ∧
    weightedTotal s mass (fun i => (cases i).assisted) <
        weightedTotal s mass (fun i => (cases i).welfare true false) := by
  obtain ⟨v, hv, wv, vr, vc⟩ := verified
  obtain ⟨m, hm, wm, mr, mc⟩ := missing
  unfold weightedTotal
  constructor
  · refine Finset.sum_lt_sum (fun i hi => ?_) ⟨m, hm, mul_lt_mul_of_pos_left
      ((cases m).termination_strict_iff.mpr ⟨mr, mc⟩) wm⟩
    apply mul_le_mul_of_nonneg_left _ (weights i hi)
    rw [← sub_nonneg, (cases i).termination_loss]
    unfold RenewalCase.loss
    split
    · exact le_max_left _ _
    · exact le_rfl
  · refine Finset.sum_lt_sum (fun i hi => ?_) ⟨v, hv, mul_lt_mul_of_pos_left
      ((cases v).continuation_strict_iff.mpr ⟨vr, vc⟩) wv⟩
    apply mul_le_mul_of_nonneg_left _ (weights i hi)
    rw [← sub_nonneg, (cases i).continuation_gain]
    unfold RenewalCase.saving
    split
    · exact le_min (cases i).benefit_pos.le (cases i).cost_nonneg
    · exact le_rfl

/-- With both defaults in force, the change in welfare is exactly the saving
on verified records less the collectible surplus lost on missing returns. -/
theorem combined_welfare_balance :
    weightedTotal s mass (fun i => (cases i).welfare true true) -
        weightedTotal s mass (fun i => (cases i).assisted) =
      weightedTotal s mass (fun i => (cases i).saving) -
        weightedTotal s mass (fun i => (cases i).loss) := by
  simp only [weightedTotal, ← Finset.sum_sub_distrib, ← mul_sub, RenewalCase.combined_change]

theorem combined_improves_iff :
    weightedTotal s mass (fun i => (cases i).assisted) <
        weightedTotal s mass (fun i => (cases i).welfare true true) ↔
      weightedTotal s mass (fun i => (cases i).loss) <
        weightedTotal s mass (fun i => (cases i).saving) := by
  rw [← sub_pos, combined_welfare_balance, sub_pos]

end PopulationWelfare

/-- The incumbent missing paperwork faces the higher compliance cost. -/
def renewalPair : Bool → RenewalCase
  | false => ⟨.verified, 10, 3, by norm_num, by norm_num⟩
  | true => ⟨.missing, 12, 7, by norm_num, by norm_num⟩

/-- One verified incumbent saves three units, while one missing-return
incumbent loses five. A second verified incumbent reverses the aggregate sign
with the same individual loss. -/
theorem aggregate_gain_can_coexist_with_individual_loss :
    let change := fun (n : ℝ) =>
      weightedTotal .univ (fun i : Bool => if i then 1 else n)
        (fun i => (renewalPair i).welfare true true) -
      weightedTotal .univ (fun i : Bool => if i then 1 else n)
        (fun i => (renewalPair i).assisted)
    (renewalPair false).cost < (renewalPair true).cost ∧
      (renewalPair true).welfare true true < (renewalPair true).assisted ∧
      change 1 = -2 ∧ change 2 = 1 := by
  norm_num [weightedTotal, Fintype.sum_bool, renewalPair, RenewalCase.welfare, RenewalCase.assisted]

end

end DDF.Economics.PublicGoodsSubsidiesAndTakeUpFriction
