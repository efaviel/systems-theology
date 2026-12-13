import DDF.Reality.GoodPrivationAndSuffering
import DDF.Reality.JusticeRedressAndFinality
import DDF.Foundations.ResourceAllocationAndFairness

/-!
# Real wounds and personal redress

A wound is a shortfall of a due good at a dated occasion in a particular life.
The historical reading is indexed by occasion. Settlement uses the full remedy
claim, distinct dated receipts and the bearer's functioning at review. A good's
unit size converts shipment counts to the units of the historical reading.
Population utility is considered in the special case of unit marginal utility
from a transfer, already sufficient to test an aggregate criterion.

The evidential experiment starts with an observed horror. Its second observation
is whether a search reveals a justifying good. Search sensitivities are conditional
on the first observation, so multiplying the two likelihood ratios requires no
assumption that horror and detection are independent.
-/

namespace DDF.CorruptionAndFormation.SufferingWoundAndNonFungibleRedress

noncomputable section

open scoped BigOperators NNReal
open DDF.Reality.GoodPrivationAndSuffering
open DDF.Reality.JusticeRedressAndFinality
open DDF.Foundations.ResourceAllocationAndFairness (Pipeline)
open DDF.Foundations.ProbabilityAndBayesianInference (BayesFactor PosteriorOdds)

variable {P G : Type*}

abbrev Life (P G : Type*) := ℕ → GoodProfile P G
abbrev Occasion (P G : Type*) := LossKey ℕ P G

def wound (life : Life P G) (k : Occasion P G) : ℝ :=
  damage (life k.event) k.bearer k.good

/-- A past reading is retained through the cutoff. Any later readings may be supplied. -/
def continueLife (past future : Life P G) (cutoff : ℕ) : Life P G :=
  fun t => if t ≤ cutoff then past t else future t

/-- The positive part is taken at each date before adding up lost occasions.
For a relational good this measures the shortfall in access during the window. -/
def windowLoss (life : Life P G) (dates : Finset ℕ) (p : P) (g : G) : ℝ :=
  ∑ t ∈ dates, wound life ⟨t, p, g⟩

theorem windowLoss_pos_iff (life : Life P G) (dates : Finset ℕ) (p : P) (g : G) :
    0 < windowLoss life dates p g ↔ ∃ t ∈ dates, Privation (life t) p g := by
  unfold windowLoss
  have hn (t : ℕ) (_ : t ∈ dates) : 0 ≤ wound life ⟨t, p, g⟩ := le_max_left _ _
  rw [Finset.sum_pos_iff_of_nonneg hn]
  simp only [wound, damage_pos_iff_privation]

/-- Even flourishing above the due level at a later date leaves the original
magnitude in the history and as a lower bound on the entire observation window. -/
theorem later_flourishing_preserves_wound (past future : Life P G) (k : Occasion P G)
    {review : ℕ} (later : k.event < review) (hurt : Privation (past k.event) k.bearer k.good)
    (flourishes : (future review).due k.bearer k.good < (future review).realized k.bearer k.good)
    {dates : Finset ℕ} (includes : k.event ∈ dates) :
    let life := continueLife past future k.event
    wound life k = wound past k ∧ 0 < wound life k ∧
      wound life ⟨review, k.bearer, k.good⟩ = 0 ∧
      wound past k ≤ windowLoss life dates k.bearer k.good := by
  dsimp only
  have same : wound (continueLife past future k.event) k = wound past k := by
    simp [wound, continueLife]
  refine ⟨same, same.symm ▸ (damage_pos_iff_privation ..).2 hurt, ?_, ?_⟩
  · simp only [wound, continueLife, ite_eq_right (Nat.not_le.mpr later), damage]
    exact max_eq_left (sub_nonpos.mpr (by exact_mod_cast flourishes.le))
  · rw [← same]
    exact Finset.single_le_sum
      (f := fun t => wound (continueLife past future k.event) ⟨t, k.bearer, k.good⟩)
      (fun _ _ => le_max_left _ _) includes

/-- A unit of access is due each period. Access doubles the due level once it begins. -/
def delayedAccess (delay : ℕ) : Life Unit Unit :=
  fun t => GoodProfile.atLevels 2 1 (if t < delay then 0 else 2) (by split <;> norm_num)

theorem hidden_periods_cost_their_full_duration (delay : ℕ) :
    windowLoss (delayedAccess delay) (Finset.range delay) () () = (delay : ℝ) ∧
      ∀ t ≥ delay, (delayedAccess delay t).due () () < (delayedAccess delay t).realized () () := by
  constructor
  · calc
      _ = ∑ _t ∈ Finset.range delay, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro t ht
        norm_num [wound, damage, delayedAccess, GoodProfile.atLevels, Finset.mem_range.mp ht]
      _ = _ := by simp
  · intro t ht
    norm_num [delayedAccess, GoodProfile.atLevels, Nat.not_lt.mpr ht]

section Transfers

/-- An occasion-level account for aggregate transfers. Its gap compares historical
loss with earmarked receipts. Individual obligations are assessed by `claimOwed`. -/
def account (life : Life P G) (receipts : Occasion P G → ℝ≥0) (k : Occasion P G) : Pipeline ℝ :=
  Pipeline.capped (wound life k) (wound life k) (receipts k)
    (le_max_left _ _) (receipts k).coe_nonneg le_rfl

def owed (life : Life P G) (receipts : Occasion P G → ℝ≥0) (k : Occasion P G) : ℝ :=
  (account life receipts k).totalGap

structure Grant (P G : Type*) where
  purpose : Occasion P G
  amount : ℝ≥0

def Grant.credit [DecidableEq P] [DecidableEq G] (grant : Grant P G)
    (receipts : Occasion P G → ℝ≥0) (k : Occasion P G) : ℝ≥0 :=
  receipts k + if k = grant.purpose then grant.amount else 0

def Grant.utility [DecidableEq P] (grant : Grant P G) (before : P → ℝ) (p : P) : ℝ :=
  before p + if p = grant.purpose.bearer then (grant.amount : ℝ) else 0

theorem owed_eq_shortfall (life : Life P G) (receipts : Occasion P G → ℝ≥0) (k : Occasion P G) :
    owed life receipts k = max 0 (wound life k - receipts k) := by
  change wound life k - min (wound life k) (receipts k : ℝ) = _
  rcases le_total (wound life k) (receipts k : ℝ) with h | h
  · rw [min_eq_left h, sub_self, max_eq_left (sub_nonpos.mpr h)]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]

variable [DecidableEq P] [DecidableEq G]

/-- This also distinguishes two dates or two goods of the same injured person. -/
theorem credit_at_another_occasion (life : Life P G) (receipts : Occasion P G → ℝ≥0)
    (grant : Grant P G) {k : Occasion P G} (distinct : k ≠ grant.purpose) :
    owed life (grant.credit receipts) k = owed life receipts k ∧
      (0 < owed life (grant.credit receipts) k ↔ (receipts k : ℝ) < wound life k) := by
  simp [owed_eq_shortfall, Grant.credit, distinct, lt_max_iff, sub_pos]

/-- A transfer reduces the remaining gap at its own occasion, down to zero. -/
theorem personal_payment (life : Life P G) (receipts : Occasion P G → ℝ≥0) (grant : Grant P G) :
    let k := grant.purpose
    owed life (grant.credit receipts) k = max 0 (owed life receipts k - grant.amount) ∧
      (owed life (grant.credit receipts) k = 0 ↔ owed life receipts k ≤ grant.amount) := by
  dsimp only
  have applyGrant : owed life (grant.credit receipts) grant.purpose =
      max 0 (owed life receipts grant.purpose - grant.amount) := by
    simp only [owed_eq_shortfall, Grant.credit, ite_true, NNReal.coe_add]
    rcases le_total (wound life grant.purpose) (receipts grant.purpose : ℝ) with h | h
    · rw [max_eq_left (sub_nonpos.mpr h)]
      have ha := grant.amount.coe_nonneg
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    · rw [max_eq_right (sub_nonneg.mpr h), sub_add_eq_sub_sub]
  exact ⟨applyGrant, by rw [applyGrant]; simp⟩

/-- The very same transfer generates the measured utility gain and the personal
credit entry. The gain can be prescribed at any nonnegative real magnitude. -/
theorem arbitrary_bystander_gain_preserves_debt (life : Life P G) (receipts : Occasion P G → ℝ≥0)
    (before : P → ℝ) (population : Finset P) (victim target : Occasion P G)
    (bystander : target.bearer ≠ victim.bearer) (present : target.bearer ∈ population)
    (unpaid : 0 < owed life receipts victim) (M : ℝ≥0) :
    let grant : Grant P G := ⟨target, M⟩
    (∑ p ∈ population, grant.utility before p) = (∑ p ∈ population, before p) + M ∧
      grant.credit receipts target = receipts target + M ∧
      owed life (grant.credit receipts) victim = owed life receipts victim ∧
      0 < owed life (grant.credit receipts) victim := by
  let grant : Grant P G := ⟨target, M⟩
  have distinct : victim ≠ target := fun e => bystander (congrArg LossKey.bearer e.symm)
  have fixed := (credit_at_another_occasion life receipts grant distinct).1
  refine ⟨?_, by simp [Grant.credit], fixed, fixed.symm ▸ unpaid⟩
  simp [Grant.utility, Finset.sum_add_distrib, Finset.sum_ite_eq', present]

end Transfers

section Evidence

/-- Under each hypothesis this is the probability of a positive search report,
given the already observed horror. A positive rival rate allows false reports. -/
def silenceFactor (detect rival : unitInterval) (supported : (rival : ℝ) < 1) : ℝ :=
  BayesFactor (1 - detect) (1 - rival) (sub_nonneg.mpr detect.2.2) (sub_pos.mpr supported)

/-- With false reports, the direction compares the two detectors on the same observation. -/
theorem silence_lowers_odds_iff (detect rival : unitInterval) (supported : (rival : ℝ) < 1)
    {prior : ℝ} (live : 0 < prior) :
    PosteriorOdds prior [silenceFactor detect rival supported] < prior ↔
      (rival : ℝ) < detect := by
  simp only [PosteriorOdds, List.prod_cons, List.prod_nil, mul_one,
    mul_lt_iff_lt_one_right live, silenceFactor, BayesFactor,
    div_lt_one (sub_pos.mpr supported), sub_lt_sub_iff_left]

/-- A rival forecasting certain silence makes the factor exactly the miss probability.
Even a perfectly sensitive search is covered by the posterior at zero. -/
theorem noseeum_likelihood (detect : unitInterval) {prior : ℝ} (live : 0 < prior) :
    let factor := silenceFactor detect 0 (by norm_num)
    factor = 1 - detect ∧ factor ∈ Set.Icc (0 : ℝ) 1 ∧
      (factor < 1 ↔ 0 < (detect : ℝ)) ∧
      (PosteriorOdds prior [factor] < prior ↔ 0 < (detect : ℝ)) := by
  have formula : silenceFactor detect 0 (by norm_num) = 1 - detect := by
    simp [silenceFactor, BayesFactor]
  refine ⟨formula, ?_, ?_, ?_⟩
  · rw [formula]
    exact ⟨sub_nonneg.mpr detect.2.2, sub_le_self _ detect.2.1⟩
  · rw [formula]
    constructor <;> intro h <;> linarith
  · exact silence_lowers_odds_iff detect 0 (by norm_num) live

/-- All posterior odds in the interval are attained. Inverting the update
constructs the sensitivity of a detector for each proposed posterior. -/
theorem sharp_silence_bounds {prior : ℝ} (live : 0 < prior) (lo hi : unitInterval) (y : ℝ) :
    (∃ p : unitInterval, lo ≤ p ∧ p ≤ hi ∧
      PosteriorOdds prior [silenceFactor p 0 (by norm_num)] = y) ↔
      prior * (1 - (hi : ℝ)) ≤ y ∧ y ≤ prior * (1 - (lo : ℝ)) := by
  have update (p : unitInterval) :
      PosteriorOdds prior [silenceFactor p 0 (by norm_num)] = prior * (1 - p) := by
    simp [PosteriorOdds, silenceFactor, BayesFactor]
  constructor
  · rintro ⟨p, lower, upper, rfl⟩
    rw [update]
    exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub_left (show (p : ℝ) ≤ hi from upper) 1) live.le,
      mul_le_mul_of_nonneg_left (sub_le_sub_left (show (lo : ℝ) ≤ p from lower) 1) live.le⟩
  · rintro ⟨lower, upper⟩
    have a : 1 - (hi : ℝ) ≤ y / prior := (le_div_iff₀ live).2 (by linarith)
    have b : y / prior ≤ 1 - (lo : ℝ) := (div_le_iff₀ live).2 (by linarith)
    let p : unitInterval := ⟨1 - y / prior, by
      constructor <;> linarith [lo.2.1, hi.2.2]⟩
    refine ⟨p, show (lo : ℝ) ≤ 1 - y / prior by linarith,
      show 1 - y / prior ≤ (hi : ℝ) by linarith, ?_⟩
    rw [update]
    change prior * (1 - (1 - y / prior)) = y
    field_simp
    ring

/-- The odds are computed directly from the joint likelihoods of an unanswered
horror and a silent search. Search sensitivity is conditional on that outcome. -/
theorem horror_then_silence {protocol : ObservationProtocol P}
    (design rival : SufferingForecast protocol) (detect : unitInterval) {prior : ℝ}
    (live : 0 < prior) (possible : 0 < design.mass .uncompensatedHorror)
    (supported : 0 < rival.mass .uncompensatedHorror) :
    let d := design.mass .uncompensatedHorror
    let r := rival.mass .uncompensatedHorror
    let joint := prior * (d * (1 - detect) / r)
    joint = PosteriorOdds prior [finiteBayesFactor design rival _ supported,
      silenceFactor detect 0 (by norm_num)] ∧
      (joint < prior * (d / r) ↔ 0 < (detect : ℝ)) := by
  dsimp only
  have factorize (d r : ℝ) : prior * (d * (1 - detect) / r) =
      (prior * (d / r)) * (1 - detect) := by ring
  rw [factorize]
  constructor
  · simp [PosteriorOdds, finiteBayesFactor, silenceFactor, BayesFactor, mul_assoc]
  · rw [mul_lt_iff_lt_one_right (mul_pos live (div_pos possible supported))]
    constructor <;> intro h <;> linarith

/-- An observed unanswered horror takes odds of four to two. A follow-up search
can lower them further while leaving the original hypothesis favored. The precise
sensitivity needed for silence to tip the comparison is one half. -/
theorem observed_horror_search_threshold (detect : unitInterval) :
    let protocol := CommunityMember.animalProtocol
    let design : SufferingForecast protocol := ⟨⟨1/2, by norm_num⟩, ⟨3/4, by norm_num⟩⟩
    let rival : SufferingForecast protocol := ⟨⟨1/2, by norm_num⟩, ⟨1/2, by norm_num⟩⟩
    let e := SufferingOutcome.uncompensatedHorror
    let horror := finiteBayesFactor design rival e (by norm_num [rival, e, SufferingForecast.mass])
    let odds := PosteriorOdds 4 [horror, silenceFactor detect 0 (by norm_num)]
    classifyAtReview protocol (CommunityMember.animalTrace 1) = some e ∧
      odds = 2 * (1 - detect) ∧ (odds < 1 ↔ 1 / 2 < (detect : ℝ)) := by
  have threshold {x : ℝ} (h : x = 2 * (1 - detect)) :
      x = 2 * (1 - detect) ∧ (x < 1 ↔ 1 / 2 < (detect : ℝ)) := by
    refine ⟨h, ?_⟩
    rw [h]
    constructor <;> intro bound <;> linarith
  refine ⟨compatible_horror_halves_odds.1, threshold ?_⟩
  norm_num [finiteBayesFactor, SufferingForecast.mass, BayesFactor, PosteriorOdds, silenceFactor]
  ring

end Evidence

section Defeat

variable {C R : Type*}

def incident (loss : VictimLoss P ℕ G C) : Occasion P G :=
  ⟨loss.wrong.event, loss.wrong.victim, loss.deprivedGood⟩

/-- A unit is fixed for each good across its receipts and reviews. Stock, assigned
credits and the required quantity are counts of that same positive unit. -/
abbrev MeasurementUnit := {size : ℝ // 0 < size}

def MeasuredIn (life : Life P G) (loss : VictimLoss P ℕ G C) (unit : MeasurementUnit) : Prop :=
  wound life (incident loss) = (loss.required : ℝ) * unit.val

/-- At a specified scale the historical reading must give the recorded count exactly. -/
theorem measuredIn_iff (life : Life P G) (loss : VictimLoss P ℕ G C) (unit : MeasurementUnit) :
    MeasuredIn life loss unit ↔ wound life (incident loss) / unit.val = loss.required :=
  (div_eq_iff unit.property.ne').symm

/-- Every positive reading has a scale for the given positive count. The scale
used at adjudication is the one recorded in the schedule. -/
theorem exists_measurement_unit_iff (life : Life P G) (loss : VictimLoss P ℕ G C) :
    (∃ unit, MeasuredIn life loss unit) ↔
      Privation (life loss.wrong.event) loss.wrong.victim loss.deprivedGood := by
  have count : (0 : ℝ) < loss.required := by exact_mod_cast loss.nonzero
  rw [← damage_pos_iff_privation]
  change _ ↔ 0 < wound life (incident loss)
  constructor
  · rintro ⟨unit, measured⟩
    exact measured.symm ▸ mul_pos count unit.property
  · intro hurt
    refine ⟨⟨_, div_pos hurt count⟩, ?_⟩
    unfold MeasuredIn
    dsimp only
    field_simp

/-- A serial identifies one physical delivery. Identical cargo may be delivered
twice under different serials. Each serial can occur on only one date. -/
structure ReceiptSchedule (P G C R : Type*) where
  unitSize : G → MeasurementUnit
  verdict : Verdict P ℕ
  shipment : ℕ → Redress P ℕ G C R
  delivered : ℕ → Finset ℕ
  uniqueDate : ∀ {i s t}, i ∈ delivered s → i ∈ delivered t → s = t

def ReceiptSchedule.serials (care : ReceiptSchedule P G C R) (start review : ℕ) : Finset ℕ :=
  (Finset.Icc start review).biUnion care.delivered

/-- A known receipt counts exactly on review windows containing its delivery date. -/
theorem ReceiptSchedule.mem_serials_iff (care : ReceiptSchedule P G C R) {i date start review : ℕ}
    (sent : i ∈ care.delivered date) :
    i ∈ care.serials start review ↔ start ≤ date ∧ date ≤ review := by
  constructor
  · intro hi
    obtain ⟨t, bounds, delivered⟩ := Finset.mem_biUnion.mp hi
    exact care.uniqueDate delivered sent ▸ Finset.mem_Icc.mp bounds
  · intro bounds
    exact Finset.mem_biUnion.mpr ⟨date, Finset.mem_Icc.mpr bounds, sent⟩

theorem ReceiptSchedule.serials_mono (care : ReceiptSchedule P G C R) {s t u v : ℕ}
    (starts : u ≤ s) (ends : t ≤ v) : care.serials s t ⊆ care.serials u v := by
  intro i hi
  obtain ⟨date, bounds, delivered⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp bounds
  exact Finset.mem_biUnion.mpr ⟨date, Finset.mem_Icc.mpr ⟨starts.trans lo, hi.trans ends⟩, delivered⟩

/-- Eligibility tests the actual shipment as well as ownership of the named claim.
Partial deliveries must reach the victim in usable form and restore the lost choice. -/
structure DirectedReceipt (r : Redress P ℕ G C R) (c : RemedyClaim P ℕ G C R) : Prop where
  owner : c.bearer = c.wrong.wrong.victim
  recipient : r.deliveredTo = c.wrong.wrong.victim
  good : r.good = c.wrong.deprivedGood
  usable : r.canUse c.wrong.wrong.victim c.wrong.deprivedGood
  agency : c.wrong.lostChoice ∈ r.available c.wrong.wrong.victim

def directedCredit (r : Redress P ℕ G C R) (c : RemedyClaim P ℕ G C R) : ℕ := by
  classical
  exact if DirectedReceipt r c then r.credit c else 0

def ReceiptSchedule.creditFor (care : ReceiptSchedule P G C R) (c : RemedyClaim P ℕ G C R)
    (serials : Finset ℕ) : ℕ := ∑ i ∈ serials, directedCredit (care.shipment i) c

theorem ReceiptSchedule.creditFor_mono (care : ReceiptSchedule P G C R) (c : RemedyClaim P ℕ G C R)
    {a b : Finset ℕ} (included : a ⊆ b) : care.creditFor c a ≤ care.creditFor c b :=
  Finset.sum_le_sum_of_subset_of_nonneg included (fun _ _ _ => Nat.zero_le _)

/-- Across any finite selection of claims, their directed shares fit in the
combined stock of the distinct shipments. -/
theorem ReceiptSchedule.creditFor_budget (care : ReceiptSchedule P G C R)
    (claims : Finset (RemedyClaim P ℕ G C R)) (ids : Finset ℕ) :
    ∑ c ∈ claims, care.creditFor c ids ≤ ∑ i ∈ ids, (care.shipment i).quantity := by
  classical
  unfold ReceiptSchedule.creditFor
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  refine le_trans ?_ ((care.shipment i).budget claims)
  apply Finset.sum_le_sum
  intro c _
  by_cases directed : DirectedReceipt (care.shipment i) c <;> simp [directedCredit, directed]

/-- The posting ledger retains receipt identities separately for each full remedy claim. -/
abbrev ClaimReceipts (P G C R : Type*) := RemedyClaim P ℕ G C R → Finset ℕ

def deliveryGrant (c : RemedyClaim P ℕ G C R) (batch : Finset ℕ)
    (posted : ClaimReceipts P G C R) : ClaimReceipts P G C R := by
  classical
  exact Function.update posted c (posted c ∪ batch)

/-- Only posted receipts actually delivered from the incident through review can
reduce the outstanding count. Each serial contributes its directed share once. -/
def claimOwed (care : ReceiptSchedule P G C R) (review : ℕ) (posted : ClaimReceipts P G C R)
    (c : RemedyClaim P ℕ G C R) : ℕ :=
  c.wrong.required - care.creditFor c (care.serials c.wrong.wrong.event review ∩ posted c)

/-- Some posting can settle the claim exactly when its own eligible receipts
cover the amount due. Even an unrestricted posting cannot manufacture credit. -/
theorem exists_settling_posting_iff (care : ReceiptSchedule P G C R) (review : ℕ)
    (c : RemedyClaim P ℕ G C R) :
    (∃ posted, claimOwed care review posted c = 0) ↔
      c.wrong.required ≤ care.creditFor c (care.serials c.wrong.wrong.event review) := by
  constructor
  · rintro ⟨posted, settled⟩
    exact (Nat.sub_eq_zero_iff_le.mp settled).trans (care.creditFor_mono c Finset.inter_subset_left)
  · intro covered
    refine ⟨fun _ => care.serials c.wrong.wrong.event review, ?_⟩
    simpa [claimOwed] using Nat.sub_eq_zero_of_le covered

theorem posting_preserves_distinct_claim (care : ReceiptSchedule P G C R) (review : ℕ)
    (posted : ClaimReceipts P G C R) (c d : RemedyClaim P ℕ G C R) (different : d ≠ c)
    (batch : Finset ℕ) :
    claimOwed care review (deliveryGrant c batch posted) d = claimOwed care review posted d := by
  classical
  simp [claimOwed, deliveryGrant, Function.update_of_ne different]

theorem posting_same_receipts_twice (posted : ClaimReceipts P G C R)
    (c : RemedyClaim P ℕ G C R) (batch : Finset ℕ) :
    deliveryGrant c batch (deliveryGrant c batch posted) = deliveryGrant c batch posted := by
  classical
  funext d
  by_cases h : d = c <;> simp [deliveryGrant, h]

/-- Defeat requires acknowledgment, recovery to the historical baseline at
review, and sufficient directed receipts for this claim by that date. -/
structure DefeatedAt (life : Life P G) (c : RemedyClaim P ℕ G C R)
    (care : ReceiptSchedule P G C R) (review : ℕ) : Prop where
  later : c.wrong.wrong.event < review
  measured : MeasuredIn life c.wrong (care.unitSize c.wrong.deprivedGood)
  restored : (life c.wrong.wrong.event).due c.wrong.wrong.victim c.wrong.deprivedGood ≤
    (life review).realized c.wrong.wrong.victim c.wrong.deprivedGood
  acknowledged : TruthfulCondemnation care.verdict c.wrong.wrong
  covered : c.wrong.required ≤ care.creditFor c (care.serials c.wrong.wrong.event review)

open Classical in
/-- A positive balance of directed credits has a physical witness. The combined
stock of usable deliveries for the named victim and good bounds the total due. -/
theorem defeat_identifies_wound_and_recipient {life : Life P G} {c : RemedyClaim P ℕ G C R}
    {care : ReceiptSchedule P G C R} {review : ℕ} (h : DefeatedAt life c care review) :
    let ids := care.serials c.wrong.wrong.event review
    Privation (life c.wrong.wrong.event) c.wrong.wrong.victim c.wrong.deprivedGood ∧
      TruthfulCondemnation care.verdict c.wrong.wrong ∧
      (∃ i ∈ ids, DirectedReceipt (care.shipment i) c ∧ 0 < (care.shipment i).credit c) ∧
      c.wrong.required ≤ ∑ i ∈ ids with DirectedReceipt (care.shipment i) c, (care.shipment i).quantity := by
  classical
  dsimp only
  refine ⟨(exists_measurement_unit_iff ..).1 ⟨_, h.measured⟩, h.acknowledged, ?_, ?_⟩
  · obtain ⟨i, mem, pos⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).1
      (c.wrong.nonzero.trans_le h.covered)
    by_cases eligible : DirectedReceipt (care.shipment i) c
    · exact ⟨i, mem, eligible, by simpa [directedCredit, eligible] using pos⟩
    · simp [directedCredit, eligible] at pos
  · apply h.covered.trans
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i _
    by_cases directed : DirectedReceipt (care.shipment i) c
    · simpa [directedCredit, directed] using (care.shipment i).budget {c}
    · simp [directedCredit, directed]

/-- Posting the receipts clears the named claim at review. It leaves the original
wound positive and every distinct claim at its own previous balance. -/
theorem defeat_discharges_measured_claim {life : Life P G} {c : RemedyClaim P ℕ G C R}
    {care : ReceiptSchedule P G C R} {review : ℕ} (h : DefeatedAt life c care review)
    (posted : ClaimReceipts P G C R) :
    let afterPosting := deliveryGrant c (care.serials c.wrong.wrong.event review) posted
    claimOwed care review afterPosting c = 0 ∧ 0 < wound life (incident c.wrong) ∧
      ∀ d ≠ c, claimOwed care review afterPosting d = claimOwed care review posted d := by
  classical
  refine ⟨?_, (damage_pos_iff_privation ..).2 (defeat_identifies_wound_and_recipient h).1,
    fun d ne => posting_preserves_distinct_claim care review posted c d ne _⟩
  simpa [claimOwed, deliveryGrant, Finset.inter_eq_left.mpr Finset.subset_union_right] using
    (Nat.sub_eq_zero_of_le h.covered)

/-- Accumulated receipts persist. At a later review only the new functioning
reading can prevent continued defeat under the same public verdict. -/
theorem defeat_at_later_review_iff {life : Life P G} {c : RemedyClaim P ℕ G C R}
    {care : ReceiptSchedule P G C R} {earlier later : ℕ} (h : DefeatedAt life c care earlier)
    (advances : earlier ≤ later) :
    DefeatedAt life c care later ↔ (life c.wrong.wrong.event).due c.wrong.wrong.victim c.wrong.deprivedGood ≤
      (life later).realized c.wrong.wrong.victim c.wrong.deprivedGood := by
  refine ⟨fun atReview => atReview.restored, fun restored => ⟨h.later.trans_le advances,
    h.measured, restored, h.acknowledged, h.covered.trans ?_⟩⟩
  exact care.creditFor_mono c (care.serials_mono le_rfl advances)

/-- Two distinct obligations paid from one shipment must share its recipient and
fit together in its stock, even when the obligations name the same loss. -/
theorem two_defeats_one_shipment {life : Life P G} {a b : RemedyClaim P ℕ G C R}
    {care : ReceiptSchedule P G C R} {review i : ℕ}
    (onlyShipment : care.serials 0 review = {i}) (different : a ≠ b)
    (first : DefeatedAt life a care review) (second : DefeatedAt life b care review) :
    a.wrong.wrong.victim = b.wrong.wrong.victim ∧
      a.wrong.required + b.wrong.required ≤ (care.shipment i).quantity := by
  classical
  have paid {c} (h : DefeatedAt life c care review) :
      DirectedReceipt (care.shipment i) c ∧ c.wrong.required ≤ (care.shipment i).credit c := by
    have bounds := care.serials_mono (Nat.zero_le c.wrong.wrong.event) (le_refl review)
    rw [onlyShipment] at bounds
    have covers := h.covered.trans (care.creditFor_mono c bounds)
    simp only [ReceiptSchedule.creditFor, Finset.sum_singleton] at covers
    by_cases directed : DirectedReceipt (care.shipment i) c
    · exact ⟨directed, by simpa [directedCredit, directed] using covers⟩
    · have positive := c.wrong.nonzero.trans_le covers
      simp [directedCredit, directed] at positive
  obtain ⟨ha, qa⟩ := paid first
  obtain ⟨hb, qb⟩ := paid second
  exact ⟨ha.recipient.symm.trans hb.recipient, (Nat.add_le_add qa qb).trans
    (by simpa [different] using (care.shipment i).budget {a, b})⟩

theorem defeat_under_revised_verdict {life : Life P G} {c : RemedyClaim P ℕ G C R}
    {care : ReceiptSchedule P G C R} {review : ℕ} (h : DefeatedAt life c care review)
    (verdict : Verdict P ℕ) :
    DefeatedAt life c {care with verdict := verdict} review ↔ c.wrong.wrong ∈ verdict :=
  ⟨fun revised => revised.acknowledged,
    fun acknowledged => ⟨h.later, h.measured, h.restored, acknowledged, h.covered⟩⟩

end Defeat

section Countermodels

/-! Two available actions either expose a patient or spare them. The alternative
can independently secure the required protection. The patient is assessed again
after treatment. Both actions read their outcomes from the same dated histories. -/

def patientLoss : VictimLoss Bool ℕ Unit Unit :=
  ⟨⟨true, false, 0⟩, (), 1, by decide, ()⟩

def treatmentLife (recovers exposed : Bool) : Life Bool Unit := fun t => {
  capacity := fun _ _ => 2
  due := fun _ _ => 1
  realized := fun p _ => if exposed && !p then
    (if t = 0 then 0 else if recovers then 2 else 0) else 1
  realized_le_capacity := by
    intro p g
    split
    · split
      · norm_num
      · split <;> norm_num
    · norm_num }

def treatmentOptions (recovers saferDelivers : Bool) : CausalMechanism Bool Bool Unit where
  benefits := {
    delivered := fun a p => if p then ∅ else (protectionDeliveries saferDelivers).delivered a ()
    value := fun _ => 2 }
  feasible := Set.univ
  baseline p := ((treatmentLife recovers true 0).due p () : ℝ)
  acute a p := ((treatmentLife recovers a 0).realized p () : ℝ)
  review a p := ((treatmentLife recovers a 1).realized p () : ℝ)

def treatmentStandard : PermissionStandard Bool := ⟨fun _ => 2, fun _ => by norm_num⟩

def patientClaim : RemedyClaim Bool ℕ Unit Unit Unit := ⟨false, patientLoss, (), 0⟩

/-- Each listed date carries a separate one-unit shipment assigned to the named
claim. The date itself serves as the serial in this example schedule. -/
private def installments (unit : MeasurementUnit) (dates : Finset ℕ)
    (c : RemedyClaim P ℕ G C R) (recipient : P) : ReceiptSchedule P G C R := by
  classical
  exact {
    unitSize := fun _ => unit
    verdict := {c.wrong.wrong}
    shipment := fun _ => {
      deliveredTo := recipient
      good := c.wrong.deprivedGood
      quantity := 1
      credit := fun d => if d = c then 1 else 0
      budget := fun cs => by by_cases h : c ∈ cs <;> simp [Finset.sum_ite_eq', h]
      canUse := fun _ _ => True
      available := fun _ => Set.univ }
    delivered := fun t => {t} ∩ dates
    uniqueDate := fun hs ht =>
      (Finset.mem_singleton.mp (Finset.mem_inter.mp hs).1).symm.trans
        (Finset.mem_singleton.mp (Finset.mem_inter.mp ht).1) }

private theorem installment_serials (unit : MeasurementUnit) (dates : Finset ℕ)
    (c : RemedyClaim P ℕ G C R) (recipient : P) (start review : ℕ) :
    (installments unit dates c recipient).serials start review = Finset.Icc start review ∩ dates := by
  ext i
  constructor
  · intro hi
    obtain ⟨t, bounds, hit⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨same, sent⟩ := Finset.mem_inter.mp hit
    exact Finset.mem_inter.mpr ⟨Finset.mem_singleton.mp same ▸ bounds, sent⟩
  · intro hi
    obtain ⟨bounds, sent⟩ := Finset.mem_inter.mp hi
    exact Finset.mem_biUnion.mpr ⟨i, bounds, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, sent⟩⟩

open Classical in
private theorem installment_credit (unit : MeasurementUnit) (dates ids : Finset ℕ)
    (c : RemedyClaim P ℕ G C R) (recipient : P) (owner : c.bearer = c.wrong.wrong.victim) :
    (installments unit dates c recipient).creditFor c ids =
      if recipient = c.wrong.wrong.victim then ids.card else 0 := by
  classical
  by_cases reaches : recipient = c.wrong.wrong.victim
  · have directed (i) : DirectedReceipt ((installments unit dates c recipient).shipment i) c :=
      ⟨owner, reaches, rfl, trivial, Set.mem_univ _⟩
    simp only [ReceiptSchedule.creditFor, directedCredit, ite_eq_left (directed _), ite_eq_left reaches]
    simp [installments]
  · have fails (i) : ¬ DirectedReceipt ((installments unit dates c recipient).shipment i) c :=
      fun h => reaches h.recipient
    simp [ReceiptSchedule.creditFor, directedCredit, fails, reaches]

def patientCare (recipient : Bool) : ReceiptSchedule Bool Unit Unit Unit :=
  installments ⟨1, by norm_num⟩ {1} patientClaim recipient

private theorem treatment_permitted_iff (recovers safer : Bool) :
    MoralPermissionJustification treatmentStandard (treatmentOptions recovers safer) true false ↔
      safer = false := by
  cases safer with
  | false =>
    constructor
    · intro _
      rfl
    · intro _
      refine ⟨Set.mem_univ _, ?_, ?_, ?_⟩
      · norm_num [treatmentStandard, treatmentOptions, BenefitRecord.secured, protectionDeliveries]
      · norm_num [treatmentOptions, treatmentLife, CausalMechanism.course, WelfareHistory.loss,
          BenefitRecord.secured, protectionDeliveries]
      · intro b _ hb
        cases b with
        | true => exact le_rfl
        | false =>
          norm_num [treatmentStandard, treatmentOptions, BenefitRecord.secured, protectionDeliveries] at hb
  | true =>
    apply iff_of_false _ (by decide)
    apply safer_delivery_excludes_permission _ (b := false) (Set.mem_univ _)
    · rfl
    · norm_num [treatmentOptions, treatmentLife, CausalMechanism.course, WelfareHistory.loss]

/-- Acknowledged injury, full stock and restored functioning still require the
shipment to reach the patient. Each direction has a concrete delivery record. -/
theorem treatment_defeated_iff (recovers recipient : Bool) :
    DefeatedAt (treatmentLife recovers true) patientClaim (patientCare recipient) 1 ↔
      recovers = true ∧ recipient = false := by
  have credited : (patientCare recipient).creditFor patientClaim
      ((patientCare recipient).serials 0 1) = (if recipient = false then 1 else 0) := by
    rw [patientCare, installment_credit _ _ _ _ _ rfl, installment_serials]
    simp [patientClaim, patientLoss]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have restored := h.restored
      cases recovers with
      | true => rfl
      | false => norm_num [patientClaim, patientLoss, treatmentLife] at restored
    · have covered := h.covered
      change 1 ≤ (patientCare recipient).creditFor patientClaim ((patientCare recipient).serials 0 1) at covered
      rw [credited] at covered
      cases recipient <;> simp_all
  · rintro ⟨rfl, rfl⟩
    refine ⟨by decide, ?_, ?_, Set.mem_singleton _, ?_⟩
    · norm_num [MeasuredIn, wound, incident, damage, treatmentLife, patientCare, installments,
        patientClaim, patientLoss]
    · norm_num [treatmentLife, patientClaim, patientLoss]
    · simpa [patientClaim, patientLoss] using credited.ge

/-- All four permission and defeat profiles occur at the same severity and for
the same victim. The safer alternative controls permission. Recovery controls
defeat when the patient has received the correctly credited delivery. -/
theorem permission_and_defeat_vary_independently (permitted defeated : Bool) :
    let m := treatmentOptions defeated (!permitted)
    HorrificInjury (m.course true) false 1 ∧
      (MoralPermissionJustification treatmentStandard m true false ↔ permitted = true) ∧
      (DefeatedAt (treatmentLife defeated true) patientClaim (patientCare false) 1 ↔
        defeated = true) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [HorrificInjury, WelfareHistory.loss, CausalMechanism.course, treatmentOptions,
      treatmentLife]
  · simpa using treatment_permitted_iff defeated (!permitted)
  · simp [treatment_defeated_iff]

/-- With two named people and a wholly unpaid wound, any real bound on public
gain is exceeded while the patient still has exactly one unit outstanding. -/
theorem unbounded_gain_with_one_unpaid_wound (bound : ℝ) :
    let life := treatmentLife false true
    let k := incident patientLoss
    ∃ grant : Grant Bool Unit, grant.purpose.bearer ≠ k.bearer ∧
      bound < ∑ p : Bool, grant.utility (fun _ => 0) p ∧
      owed life (grant.credit (fun _ => 0)) k = 1 := by
  let k := incident patientLoss
  let b : Occasion Bool Unit := ⟨0, true, ()⟩
  let M : ℝ≥0 := ⟨max 0 bound + 1, by positivity⟩
  have balance : owed (treatmentLife false true) (fun _ => 0) k = 1 := by
    norm_num [owed_eq_shortfall, k, incident, patientLoss, wound, damage, treatmentLife]
  obtain ⟨total, _, fixed, _⟩ := arbitrary_bystander_gain_preserves_debt
    (treatmentLife false true) (fun _ => 0) (fun _ => 0) Finset.univ k b
    (by decide) (Finset.mem_univ _) (by rw [balance]; norm_num) M
  refine ⟨⟨b, M⟩, Bool.noConfusion, ?_, fixed.trans balance⟩
  rw [total]
  simp only [Finset.sum_const_zero, zero_add]
  exact (le_max_right 0 bound).trans_lt (lt_add_one _)

/-- A half-unit wound is measured in quarter units. The two losses have the same
parties, date, good and amount. They differ in the choice that was lost. -/
def choiceClaim (choice : Bool) : RemedyClaim Unit ℕ Unit Bool Unit :=
  ⟨(), ⟨⟨(), (), 0⟩, (), 2, by decide, choice⟩, (), 0⟩

def fractionalLife : Life Unit Unit := fun t =>
  GoodProfile.atLevels 1 (1 / 2) (if t = 0 then 0 else 1) (by split <;> norm_num)

def fractionalCare : ReceiptSchedule Unit Unit Bool Unit :=
  installments ⟨1 / 4, by norm_num⟩ {1, 2} (choiceClaim false) ()

/-- The first installment leaves a positive balance. The second settles its
own claim, and a later review with no shipment still finds the patient restored.
The other lost choice remains wholly unpaid even if all receipts are posted to it. -/
theorem fractional_installments_preserve_distinct_claim :
    let a := choiceClaim false
    let b := choiceClaim true
    let care := fractionalCare
    let posted := deliveryGrant a (care.serials 0 2) (fun _ => ∅)
    incident a.wrong = incident b.wrong ∧ a ≠ b ∧
      wound fractionalLife (incident a.wrong) = 1 / 2 ∧
      (∀ i, (care.shipment i).quantity < a.wrong.required) ∧
      claimOwed care 1 posted a = 1 ∧ ¬ DefeatedAt fractionalLife a care 1 ∧
      DefeatedAt fractionalLife a care 2 ∧
      (∀ review ≥ 2, DefeatedAt fractionalLife a care review) ∧
      claimOwed care 2 posted a = 0 ∧ (∀ ledger, claimOwed care 2 ledger b = 2) ∧
      ¬ DefeatedAt fractionalLife b care 2 := by
  classical
  intro a b care posted
  have different : b ≠ a := by decide
  have half : wound fractionalLife (incident a.wrong) = 1 / 2 := by
    norm_num [fractionalLife, GoodProfile.atLevels, wound, damage, a, choiceClaim, incident]
  have one : care.serials 0 1 = {1} := by
    change fractionalCare.serials 0 1 = {1}
    rw [fractionalCare, installment_serials]
    decide
  have two : care.serials 0 2 = {1, 2} := by
    change fractionalCare.serials 0 2 = {1, 2}
    rw [fractionalCare, installment_serials]
    decide
  have count (ids : Finset ℕ) : care.creditFor a ids = ids.card := by
    change fractionalCare.creditFor (choiceClaim false) ids = ids.card
    unfold fractionalCare
    exact (installment_credit _ _ ids (choiceClaim false) () rfl).trans (ite_eq_left rfl)
  have restored (t : ℕ) (ht : 0 < t) :
      (fractionalLife a.wrong.wrong.event).due a.wrong.wrong.victim a.wrong.deprivedGood ≤
        (fractionalLife t).realized a.wrong.wrong.victim a.wrong.deprivedGood := by
    norm_num [fractionalLife, GoodProfile.atLevels, Nat.ne_of_gt ht]
  have atTwo : DefeatedAt fractionalLife a care 2 := by
    refine ⟨by decide, ?_, restored 2 (by decide), Set.mem_singleton _, ?_⟩
    · change wound fractionalLife (incident a.wrong) = (2 : ℝ) * (1 / 4)
      rw [half]
      norm_num
    · change 2 ≤ care.creditFor a (care.serials 0 2)
      simp [two, count]
  have noCredit (ids : Finset ℕ) : care.creditFor b ids = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    unfold directedCredit
    split
    · have unpaid : b ≠ choiceClaim false := different
      simp [care, fractionalCare, installments, unpaid]
    · rfl
  refine ⟨rfl, different.symm, half, fun _ => (by decide : 1 < 2), ?_, ?_, atTwo,
    fun t ht => (defeat_at_later_review_iff atTwo ht).2 (restored t (by omega)),
    (defeat_discharges_measured_claim atTwo _).1,
    fun ledger => by change 2 - care.creditFor b _ = 2; rw [noCredit], ?_⟩
  · change 2 - care.creditFor a (care.serials 0 1 ∩ posted a) = 1
    simp [posted, deliveryGrant, one, two, count]
  · intro h
    have short := h.covered
    change 2 ≤ care.creditFor a (care.serials 0 1) at short
    simp [one, count] at short
  · intro h
    have short := h.covered
    change 2 ≤ care.creditFor b _ at short
    simp [noCredit] at short

end Countermodels

end

end DDF.CorruptionAndFormation.SufferingWoundAndNonFungibleRedress
