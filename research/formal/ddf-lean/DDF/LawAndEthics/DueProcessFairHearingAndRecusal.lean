import DDF.Reality.InstitutionsPowerAndAccountability
import DDF.Foundations.ProbabilityAndBayesianInference
import Mathlib.Probability.Independence.Basic

/-!
# Due process, fair hearing, and recusal

A hearing assigns rights to the parties and an office to the adjudicator. A
review can preserve those rights under reassignment. Its effect on error also
depends on the joint law of the decisions. The probability of interest is that
an initial error survives review, an event requiring both bodies to err.

A public docket records the disposition of a complaint. Whether a particular
factual allegation holds is a question about the underlying world.
-/

namespace DDF.LawAndEthics.DueProcessFairHearingAndRecusal

open Set MeasureTheory ProbabilityTheory
open DDF.Reality.InstitutionsPowerAndAccountability (ReviewRoutes)

section Procedure

variable {Actor Record Gate : Type*}

/-- The affected parties are specified independently of the entered party list,
just as the primary dossier is specified independently of each party's file. -/
structure Hearing (Actor Record : Type*) where
  affected : Set Actor
  parties : Set Actor
  notified : Set Actor
  canRespond : Set Actor
  primary : Set Record
  accessible : Actor → Set Record
  implicated : Set Actor
  adjudicator : Actor

/-- A contested hearing must list every affected party. Each listed party is
owed notice, an opportunity to respond, and access to every primary item. -/
structure FairHearing (h : Hearing Actor Record) : Prop where
  contested : h.affected.Nonempty
  includes_affected : h.affected ⊆ h.parties
  notice : h.parties ⊆ h.notified
  response : h.parties ⊆ h.canRespond
  access : ∀ a ∈ h.parties, h.primary ⊆ h.accessible a
  impartial : h.adjudicator ∉ h.parties ∪ h.implicated

theorem FairHearing.parties_nonempty {h : Hearing Actor Record} (fair : FairHearing h) :
    h.parties.Nonempty :=
  fair.contested.mono fair.includes_affected

/-- Reassign the case and supplement each party's file. -/
def Hearing.reassign (h : Hearing Actor Record) (judge : Actor)
    (supplement : Actor → Set Record) : Hearing Actor Record :=
  { h with adjudicator := judge, accessible := fun a => h.accessible a ∪ supplement a }

/-- The missing primary items are the exact disclosure obligation for each
party. A different adjudicator can remedy a conflict even if the former one
remains implicated in the case. -/
theorem fair_reassignment_iff (h : Hearing Actor Record) (judge : Actor)
    (supplement : Actor → Set Record) :
    FairHearing (h.reassign judge supplement) ↔
      h.affected.Nonempty ∧ h.affected ⊆ h.parties ∧
      h.parties ⊆ h.notified ∧ h.parties ⊆ h.canRespond ∧
      (∀ a ∈ h.parties, h.primary \ h.accessible a ⊆ supplement a) ∧
      judge ∉ h.parties ∪ h.implicated := by
  constructor
  · intro fair
    refine ⟨fair.contested, fair.includes_affected, fair.notice, fair.response, ?_, fair.impartial⟩
    intro a ha item missing
    exact (fair.access a ha missing.1).resolve_left missing.2
  · rintro ⟨contested, listed, notice, response, fill, apart⟩
    refine ⟨contested, listed, notice, response, ?_, apart⟩
    intro a ha item primary
    by_cases shown : item ∈ h.accessible a
    · exact Or.inl shown
    · exact Or.inr (fill a ha ⟨primary, shown⟩)

/-- A route is eligible when the candidate is on the roster and can hear
this case fairly after disclosure. Exposure lists the gates that can bar it. -/
def fairRoutes (h : Hearing Actor Record) (roster : Set Actor)
    (supplement : Actor → Set Record) (exposure : Actor → Set Gate) :
    ReviewRoutes Actor Gate where
  eligible := {judge | judge ∈ roster ∧ FairHearing (h.reassign judge supplement)}
  exposure := exposure

/-- A fair assignment survives every simultaneous gate closure exactly when
the parties' rights are secured and some eligible outsider has no exposed gate. -/
theorem robust_fair_reassignment_iff (h : Hearing Actor Record) (roster : Set Actor)
    (supplement : Actor → Set Record) (exposure : Actor → Set Gate) :
    (fairRoutes h roster supplement exposure).Robust ↔
      h.affected.Nonempty ∧ h.affected ⊆ h.parties ∧
      h.parties ⊆ h.notified ∧ h.parties ⊆ h.canRespond ∧
      (∀ a ∈ h.parties, h.primary \ h.accessible a ⊆ supplement a) ∧
      ∃ judge ∈ roster, judge ∉ h.parties ∪ h.implicated ∧ exposure judge = ∅ := by
  rw [ReviewRoutes.robust_iff_protected_route]
  constructor
  · rintro ⟨judge, ⟨onRoster, fair⟩, noExposure⟩
    obtain ⟨contested, listed, notice, response, fill, apart⟩ := (fair_reassignment_iff ..).1 fair
    exact ⟨contested, listed, notice, response, fill, judge, onRoster, apart, noExposure⟩
  · rintro ⟨contested, listed, notice, response, fill, judge, onRoster, apart, noExposure⟩
    exact ⟨judge, ⟨onRoster, (fair_reassignment_iff ..).2
      ⟨contested, listed, notice, response, fill, apart⟩⟩, noExposure⟩

/-- Actor 0 is the sole party and has received only one of two primary
records. Actor 1 is the implicated adjudicator. Actor 2 can replace them. -/
def disputedHearing : Hearing (Fin 3) Bool where
  affected := {0}
  parties := {0}
  notified := {0}
  canRespond := {0}
  primary := univ
  accessible := fun _ => {false}
  implicated := {1}
  adjudicator := 1

/-- On the same docket, the two single repairs fail for different reasons
and the combined repair produces a fair hearing. -/
theorem recusal_and_disclosure_witness :
    ¬ FairHearing (disputedHearing.reassign 2 (fun _ => ∅)) ∧
    ¬ FairHearing (disputedHearing.reassign 1 (fun _ => {true})) ∧
    FairHearing (disputedHearing.reassign 2 (fun _ => {true})) := by
  refine ⟨?_, fun fair => fair.impartial (Or.inr rfl), ?_⟩
  · intro fair
    have shown := fair.access 0 rfl (show true ∈ disputedHearing.primary from trivial)
    simp [Hearing.reassign, disputedHearing] at shown
  · refine ⟨⟨0, rfl⟩, Subset.rfl, Subset.rfl, Subset.rfl, ?_, ?_⟩
    · intro a _ item _
      cases item with
      | false => exact Or.inl rfl
      | true => exact Or.inr rfl
    · change ¬ ((2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1)
      decide

end Procedure

section ErrorRates

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {first second : Set Ω}

/-- Monotonicity bounds the real outer measure of an intersection for any
two sets in a finite measure space. -/
theorem measureReal_inter_le_min (μ : Measure Ω) [IsFiniteMeasure μ] (first second : Set Ω) :
    μ.real (first ∩ second) ≤ min (μ.real first) (μ.real second) :=
  le_min (measureReal_mono inter_subset_left) (measureReal_mono inter_subset_right)

/-- The real-valued measure identity following from independence of two sets. -/
theorem measureReal_inter_eq_mul_of_indepSet (independent : IndepSet first second μ) :
    μ.real (first ∩ second) = μ.real first * μ.real second := by
  simp only [measureReal_def, independent.measure_inter_eq_mul, ENNReal.toReal_mul]

/-- With no dependency assumption, surviving both checks is at most as
likely as failing the more accurate one. -/
theorem unchecked_le_min (μ : Measure Ω) [IsProbabilityMeasure μ] (first second : Set Ω)
    (_hFirst : MeasurableSet first) (_hSecond : MeasurableSet second) :
    μ.real (first ∩ second) ≤ min (μ.real first) (μ.real second) :=
  measureReal_inter_le_min μ first second

/-- Statistical independence of measurable error events gives the exact
residual probability, including when one reviewer is infallible. -/
theorem independent_unchecked_rate [IsProbabilityMeasure μ] (independent : IndepSet first second μ)
    (_hFirst : MeasurableSet first) (_hSecond : MeasurableSet second) :
    μ.real (first ∩ second) = μ.real first * μ.real second :=
  measureReal_inter_eq_mul_of_indepSet independent

/-- A second check partitions initial errors into those it catches
and those it misses. Independence determines the mass of each part. -/
theorem independent_correction_rate [IsProbabilityMeasure μ] (independent : IndepSet first second μ)
    (hSecond : MeasurableSet second) (hFirst : MeasurableSet first) :
    μ.real (first \ second) = μ.real first * (1 - μ.real second) := by
  have partition := measureReal_sdiff_add_inter (μ := μ) (s := first) hSecond
  rw [independent_unchecked_rate independent hFirst hSecond] at partition
  linarith

/-- Appellate error includes both joint errors and errors unique to the
appeal. Independence gives the exact probability of the latter event. -/
theorem independent_appellate_error_decomposition [IsProbabilityMeasure μ]
    (independent : IndepSet first second μ)
    (hFirst : MeasurableSet first) (hSecond : MeasurableSet second) :
    μ.real (second \ first) = μ.real second * (1 - μ.real first) ∧
    μ.real second = μ.real (first ∩ second) + μ.real (second \ first) := by
  refine ⟨independent_correction_rate independent.symm hFirst hSecond, ?_⟩
  simpa only [inter_comm second first] using
    (measureReal_inter_add_sdiff (μ := μ) (s := second) hFirst).symm

/-- Joint error is strictly rarer than either independent error exactly
when both marginal probabilities are strictly between zero and one. -/
theorem independent_strict_reduction_iff_interior [IsProbabilityMeasure μ]
    (independent : IndepSet first second μ)
    (hFirst : MeasurableSet first) (hSecond : MeasurableSet second) :
    μ.real (first ∩ second) < min (μ.real first) (μ.real second) ↔
      (0 < μ.real first ∧ μ.real first < 1) ∧
      (0 < μ.real second ∧ μ.real second < 1) := by
  rw [independent_unchecked_rate independent hFirst hSecond, lt_min_iff]
  constructor
  · rintro ⟨ltFirst, ltSecond⟩
    have nonneg : 0 ≤ μ.real first * μ.real second :=
      mul_nonneg measureReal_nonneg measureReal_nonneg
    have posFirst := nonneg.trans_lt ltFirst
    have posSecond := nonneg.trans_lt ltSecond
    refine ⟨⟨posFirst, (mul_lt_mul_iff_left₀ posSecond).mp ?_⟩,
      ⟨posSecond, (mul_lt_mul_iff_right₀ posFirst).mp ?_⟩⟩
    · simpa only [one_mul] using ltSecond
    · simpa only [mul_one] using ltFirst
  · rintro ⟨⟨posFirst, ltOneFirst⟩, ⟨posSecond, ltOneSecond⟩⟩
    exact ⟨by simpa using mul_lt_mul_of_pos_left ltOneSecond posFirst,
      by simpa using mul_lt_mul_of_pos_right ltOneFirst posSecond⟩

/-- Below one half, strict improvement on both bodies is equivalent to both
having positive error probability. -/
theorem independent_strict_reduction_iff [IsProbabilityMeasure μ]
    (independent : IndepSet first second μ)
    (h₁ : μ.real first < 1 / 2) (h₂ : μ.real second < 1 / 2)
    (hFirst : MeasurableSet first) (hSecond : MeasurableSet second) :
    μ.real (first ∩ second) < min (μ.real first) (μ.real second) ↔
      0 < μ.real first ∧ 0 < μ.real second := by
  rw [independent_strict_reduction_iff_interior independent hFirst hSecond]
  simp [show μ.real first < 1 by linarith, show μ.real second < 1 by linarith]

/-- If either reviewer is infallible, the unchecked rate and the better
individual rate are both exactly zero, even with dependent errors. -/
theorem unchecked_of_zero_margin [IsProbabilityMeasure μ]
    (zero : μ.real first = 0 ∨ μ.real second = 0)
    (hFirst : MeasurableSet first) (hSecond : MeasurableSet second) :
    μ.real (first ∩ second) = 0 ∧ min (μ.real first) (μ.real second) = 0 := by
  have minimum : min (μ.real first) (μ.real second) = 0 := by
    rcases zero with h | h
    · rw [h, min_eq_left measureReal_nonneg]
    · rw [h, min_eq_right measureReal_nonneg]
  exact ⟨le_antisymm ((unchecked_le_min μ first second hFirst hSecond).trans_eq minimum)
    measureReal_nonneg, minimum⟩

/-- A decision errs in the worlds in which it differs from the warranted
verdict. The warranted verdict may itself vary across worlds. -/
def errors (warranted decision : Ω → Bool) : Set Ω := {ω | decision ω ≠ warranted ω}

theorem measurableSet_errors {warranted decision : Ω → Bool}
    (hw : Measurable warranted) (hd : Measurable decision) :
    MeasurableSet (errors warranted decision) :=
  (measurableSet_eq_fun hd hw).compl

/-- The implicated adjudicator controls the review disposition: at each
world the appellate ruling repeats that adjudicator's initial ruling. -/
structure RubberStamp {Actor Record : Type*} (h : Hearing Actor Record)
    (ruling : Actor → Ω → Bool) (appellate : Ω → Bool) : Prop where
  conflict : h.adjudicator ∈ h.implicated
  copies : ∀ ω, appellate ω = ruling h.adjudicator ω

/-- Copying the same verdict preserves every initial error. An independent
alternative removes exactly the indicated share. This excess is positive
whenever the initial error rate is positive and the alternative can correct. -/
theorem conflicted_review_comparison [IsProbabilityMeasure μ]
    {Actor Record : Type*} {h : Hearing Actor Record}
    {ruling : Actor → Ω → Bool} {appellate : Ω → Bool}
    (stamp : RubberStamp h ruling appellate) (warranted alternative : Ω → Bool)
    (independent : IndepSet (errors warranted (ruling h.adjudicator))
      (errors warranted alternative) μ)
    (hInitial : MeasurableSet (errors warranted (ruling h.adjudicator)))
    (hOther : MeasurableSet (errors warranted alternative)) :
    let initial := errors warranted (ruling h.adjudicator)
    let copied := errors warranted appellate
    let other := errors warranted alternative
    ¬ FairHearing h ∧ μ.real (initial ∩ copied) = μ.real initial ∧
      μ.real (initial ∩ copied) - μ.real (initial ∩ other) =
        μ.real initial * (1 - μ.real other) ∧
      (μ.real (initial ∩ other) < μ.real (initial ∩ copied) ↔
        0 < μ.real initial ∧ μ.real other < 1) := by
  dsimp only
  have same : appellate = ruling h.adjudicator := funext stamp.copies
  rw [same, inter_self, independent_unchecked_rate independent hInitial hOther]
  refine ⟨fun fair => fair.impartial (Or.inr stamp.conflict), rfl, by ring, ?_⟩
  rw [← sub_pos, ← mul_one_sub]
  constructor
  · intro gap
    rcases (mul_pos_iff.mp gap) with both | both
    · exact ⟨both.1, sub_pos.mp both.2⟩
    · exact (not_lt_of_ge measureReal_nonneg both.1).elim
  · rintro ⟨pos, correct⟩
    exact mul_pos pos (sub_pos.mpr correct)

end ErrorRates

section FiniteModels

/-- Independent binary error indicators on four possible outcomes. -/
noncomputable abbrev reviewLaw (p q : unitInterval) : Measure (Bool × Bool) :=
  (bernoulliMeasure true false p).prod (bernoulliMeasure true false q)

def firstError : Set (Bool × Bool) := ({true} : Set Bool) ×ˢ univ

def secondError : Set (Bool × Bool) := (univ : Set Bool) ×ˢ {true}

/-- Every pair of prescribed marginal error rates is realized on four
outcomes, with independence proved from their product measure. -/
theorem reviewLaw_realizes (p q : unitInterval) :
    IndepSet firstError secondError (reviewLaw p q) ∧
    (reviewLaw p q).real firstError = p.val ∧
    (reviewLaw p q).real secondError = q.val := by
  have measurable : MeasurableSet ({true} : Set Bool) := measurableSet_singleton _
  have marginal (r : unitInterval) : (bernoulliMeasure true false r).real {true} = r.val :=
    bernoulliMeasure_real_apply_of_mem_of_notMem r measurable rfl (by decide)
  refine ⟨?_, ?_, ?_⟩
  · apply (indepSet_iff_measure_inter_eq_mul (measurable.prod MeasurableSet.univ)
      (MeasurableSet.univ.prod measurable) (reviewLaw p q)).2
    simp only [reviewLaw, prod_inter_prod, inter_univ, univ_inter, Measure.prod_prod,
      measure_univ, mul_one, one_mul]
  · simp [reviewLaw, firstError, marginal]
  · simp [reviewLaw, secondError, marginal]

/-- On one population, each reviewer errs in a quarter of cases. The initial
error survives a copied ruling in a quarter of cases and an independent
ruling in one sixteenth of cases. -/
theorem quarter_rate_comparison :
    ∃ (μ : Measure (Bool × Bool)) (_ : IsProbabilityMeasure μ)
      (ruling : Fin 3 → Bool × Bool → Bool) (copy other : Bool × Bool → Bool),
      let wrong := errors (fun _ => false)
      let initial := wrong (ruling disputedHearing.adjudicator)
      RubberStamp disputedHearing ruling copy ∧ IndepSet initial (wrong other) μ ∧
      μ.real initial = 1 / 4 ∧ μ.real (wrong other) = 1 / 4 ∧
      μ.real (initial ∩ wrong copy) = 1 / 4 ∧ μ.real (initial ∩ wrong other) = 1 / 16 := by
  let quarter : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
  let μ := reviewLaw quarter quarter
  obtain ⟨independent, left, right⟩ := reviewLaw_realizes quarter quarter
  have first : errors (fun _ => false) Prod.fst = firstError := by
    ext ⟨bit, _⟩
    cases bit <;> simp [errors, firstError]
  have second : errors (fun _ => false) Prod.snd = secondError := by
    ext ⟨_, bit⟩
    cases bit <;> simp [errors, secondError]
  refine ⟨μ, inferInstanceAs (IsProbabilityMeasure (reviewLaw quarter quarter)),
    (fun _ => Prod.fst), Prod.fst, Prod.snd, ⟨rfl, fun _ => rfl⟩, ?_⟩
  dsimp only
  rw [first, second, inter_self]
  refine ⟨independent, left, right, left, ?_⟩
  rw [independent_unchecked_rate independent .of_discrete .of_discrete, left, right]
  norm_num [quarter]

/-- On the same quarter-rate law, joint errors account for one sixteenth
of all cases and errors unique to the appeal account for three sixteenths. -/
theorem quarter_rate_appellate_decomposition (p : unitInterval) (hp : p.val = 1 / 4) :
    let μ := reviewLaw p p
    μ.real (firstError ∩ secondError) = 1 / 16 ∧
    μ.real (secondError \ firstError) = 3 / 16 ∧
    μ.real secondError = μ.real (firstError ∩ secondError) + μ.real (secondError \ firstError) := by
  dsimp only
  obtain ⟨indep, first, second⟩ := reviewLaw_realizes p p
  obtain ⟨onlyAppeal, partition⟩ :=
    independent_appellate_error_decomposition indep .of_discrete .of_discrete
  refine ⟨?_, ?_, partition⟩
  · rw [independent_unchecked_rate indep .of_discrete .of_discrete, first, second, hp]
    norm_num
  · rw [onlyAppeal, first, second, hp]
    norm_num

end FiniteModels

section Withdrawal

/-- The same allegation can be filed in worlds with different receipts.
Checking the receipt accurately updates the claimant's initial belief.
Pressure is a separate possible cause of withdrawal. -/
structure Complaint where
  alleged : ℕ
  received : ℕ
  checkedReceipt : Bool
  pressured : Bool

def Complaint.Accurate (c : Complaint) : Prop := c.alleged = c.received

inductive DocketStatus
  | pending
  | withdrawn
  deriving DecidableEq

/-- Until the receipt is examined, the claimant continues to endorse the
amount originally alleged. -/
def Complaint.endorses (c : Complaint) : Bool :=
  !c.checkedReceipt || decide (c.alleged = c.received)

def Complaint.status (c : Complaint) : DocketStatus :=
  if c.pressured || !c.endorses then .withdrawn else .pending

/-- The docket entry identifies a disjunction of causes. The inference from
an unpressured withdrawal to an inaccurate claim uses the receipt mechanism. -/
theorem withdrawn_iff (c : Complaint) :
    c.status = .withdrawn ↔
      c.pressured = true ∨ (c.checkedReceipt = true ∧ ¬ c.Accurate) := by
  rcases c with ⟨alleged, received, checked, pressured⟩
  cases checked <;> cases pressured <;> by_cases same : alleged = received <;>
    simp [Complaint.status, Complaint.endorses, Complaint.Accurate, same]

/-- Both claimants file the same amount and inspect their receipts. -/
def coercedComplaint : Complaint := ⟨2, 2, true, true⟩

def correctedComplaint : Complaint := ⟨2, 1, true, false⟩

/-- Removing pressure reopens the true allegation. Withholding the receipt
check from the unpressured claimant leaves the mistaken allegation pending. -/
theorem withdrawal_countermodels :
    coercedComplaint.alleged = correctedComplaint.alleged ∧
    coercedComplaint.Accurate ∧ coercedComplaint.endorses = true ∧
    coercedComplaint.status = .withdrawn ∧
    ({ coercedComplaint with pressured := false } : Complaint).status = .pending ∧
    ¬ correctedComplaint.Accurate ∧ correctedComplaint.pressured = false ∧
    correctedComplaint.status = .withdrawn ∧
    ({ correctedComplaint with checkedReceipt := false } : Complaint).status = .pending := by
  unfold Complaint.Accurate
  decide

/-- The public amount and disposition together cannot determine factual
accuracy. In particular a withdrawn entry cannot certify falsity. -/
theorem withdrawal_does_not_determine_truth :
    (¬ ∀ c : Complaint, c.status = .withdrawn → ¬ c.Accurate) ∧
    ¬ ∃ classify : ℕ → DocketStatus → Prop,
      ∀ c : Complaint, classify c.alleged c.status ↔ c.Accurate := by
  obtain ⟨amount, trueClaim, _, withdrawnTrue, _, falseClaim, _, withdrawnFalse, _⟩ :=
    withdrawal_countermodels
  refine ⟨fun inferFalse => inferFalse _ withdrawnTrue trueClaim, ?_⟩
  rintro ⟨classify, exactFor⟩
  have accepts := (exactFor coercedComplaint).2 trueClaim
  rw [amount, withdrawnTrue, ← withdrawnFalse] at accepts
  exact falseClaim ((exactFor correctedComplaint).1 accepts)

end Withdrawal

end DDF.LawAndEthics.DueProcessFairHearingAndRecusal
