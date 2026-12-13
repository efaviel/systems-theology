import DDF.Foundations.ProbabilityAndBayesianInference
import DDF.Reality.TruthEncounterAndEpistemicLight
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Evolutionary reliability, evidence, and rational reliance

Consider a binary task with fixed truth conditions. A faithful faculty returns the
true answer and an inverting faculty returns its opposite. Reliability is the
frequency of the faithful type in the population under consideration. Type persists
along a lineage. A decoder can implement either answer as an action.

The naturalistic account below selects through action and survival. The paired
teleological account also filters by type, with explicitly specified retention
rates. These are candidate mechanisms. Their names impose no numerical priors.
Model comparison concerns a sample from the respective survivor populations.
An audit of correctness and a faculty's report about its own origin are different
observations with different likelihoods.
-/

namespace DDF.Extensions.EvolutionaryReliabilityAndEAAN

open DDF.Foundations.ProbabilityAndBayesianInference (viability_evidence_favors_iff)
open DDF.Reality.TruthEncounterAndEpistemicLight (RelianceTerms reliance_profitable_iff)
open unitInterval renaming symm → complementProb

noncomputable section

/-- Conditional pass probabilities on the two alternatives of a binary partition. -/
structure Channel where
  onFirst : unitInterval
  onSecond : unitInterval

/-- Marginal probability of a pass at first-type frequency `p`. -/
def Channel.predict (s : Channel) (p : unitInterval) : unitInterval :=
  ⟨p.val * s.onFirst.val + (1 - p.val) * s.onSecond.val, by
    have hc := sub_nonneg.mpr p.property.2
    constructor
    · exact add_nonneg (mul_nonneg p.property.1 s.onFirst.property.1)
        (mul_nonneg hc s.onSecond.property.1)
    · linarith [mul_le_mul_of_nonneg_left s.onFirst.property.2 p.property.1,
        mul_le_mul_of_nonneg_left s.onSecond.property.2 hc]⟩

/-- First-type frequency among those passing. The support proof rules out conditioning
on an empty class, including when the prior is concentrated on an excluded type. -/
def Channel.posterior (s : Channel) (p : unitInterval) (h : 0 < (s.predict p).val) :
    unitInterval :=
  ⟨p.val * s.onFirst.val / (s.predict p).val, unitInterval.div_mem
    (mul_nonneg p.property.1 s.onFirst.property.1) h.le
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr p.property.2) s.onSecond.property.1))⟩

private theorem positive_product {x y : ℝ} (hx : 0 ≤ x) :
    0 < x * y ↔ 0 < x ∧ 0 < y := by
  rw [mul_pos_iff]
  simp only [not_lt_of_ge hx, false_and, or_false]

/-- A positive marginal requires a supported type with a positive conditional rate. -/
theorem Channel.support_iff (s : Channel) (p : unitInterval) :
    0 < (s.predict p).val ↔
      (0 < p.val ∧ 0 < s.onFirst.val) ∨ (p.val < 1 ∧ 0 < s.onSecond.val) := by
  change 0 < _ * _ + _ * _ ↔ _
  have hc := sub_nonneg.mpr p.property.2
  rw [show p.val < 1 ↔ 0 < 1 - p.val from sub_pos.symm,
    ← positive_product p.property.1, ← positive_product hc]
  constructor
  · intro h
    by_contra! neither
    linarith [neither.1, neither.2]
  · rintro (ha | hb)
    · exact add_pos_of_pos_of_nonneg ha (mul_nonneg hc s.onSecond.property.1)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg p.property.1 s.onFirst.property.1) hb

/-- A threshold test on survivors can be performed directly on the two joint masses. -/
theorem Channel.threshold_iff (s : Channel) (p : unitInterval) (h) (q : ℝ) :
    q < (s.posterior p h).val ↔
      q * ((1 - p.val) * s.onSecond.val) < (1 - q) * (p.val * s.onFirst.val) := by
  change q < _ / _ ↔ _
  rw [lt_div_iff₀ h]
  change q * (_ * _ + _ * _) < _ ↔ _
  constructor <;> intro bound <;> linarith only [bound]

/-- Conditioning strictly improves the prior exactly on mixed populations with
a strictly diagnostic channel. Both dogmatic priors are included in the statement. -/
theorem Channel.gain_iff (s : Channel) (p : unitInterval) (h) :
    p.val < (s.posterior p h).val ↔
      0 < p.val ∧ p.val < 1 ∧ s.onSecond.val < s.onFirst.val := by
  by_cases hp : 0 < p.val
  · by_cases hq : p.val < 1
    · simp only [hp, hq, true_and]
      exact viability_evidence_favors_iff p s.onFirst s.onSecond hp hq h
    · have e := le_antisymm p.property.2 (le_of_not_gt hq)
      exact iff_of_false (by linarith [(s.posterior p h).property.2]) (fun k => hq k.2.1)
  · have e := le_antisymm (le_of_not_gt hp) p.property.1
    simp [Channel.posterior, e]

/-- Comparing two survivor populations cancels the common prior odds. Cross products
also cover filters that exclude one type completely. -/
theorem Channel.compare_iff (s t : Channel) (p : unitInterval) (hs ht) :
    (s.posterior p hs).val < (t.posterior p ht).val ↔
      0 < p.val ∧ p.val < 1 ∧ s.onFirst.val * t.onSecond.val < t.onFirst.val * s.onSecond.val := by
  change _ / _ < _ / _ ↔ _
  rw [div_lt_div_iff₀ hs ht]
  change _ * (_ * _ + _ * _) < _ * (_ * _ + _ * _) ↔ _
  have hp := p.property.1
  have hq := sub_nonneg.mpr p.property.2
  let d := t.onFirst.val * s.onSecond.val - s.onFirst.val * t.onSecond.val
  have factor : 0 < p.val * (1 - p.val) * d ↔
      0 < p.val ∧ p.val < 1 ∧ s.onFirst.val * t.onSecond.val < t.onFirst.val * s.onSecond.val := by
    rw [positive_product (mul_nonneg hp hq), positive_product hp, sub_pos, and_assoc]
    exact Iff.rfl.and (Iff.rfl.and sub_pos)
  rw [← factor]
  dsimp [d]
  constructor <;> intro bound <;> linarith only [bound]

/-- Retention by both stages. The second rates are conditional on passing the first
stage, so this definition does not require marginal independence. -/
def Channel.andThen (s t : Channel) : Channel :=
  ⟨s.onFirst * t.onFirst, s.onSecond * t.onSecond⟩

/-- The two-stage sampling probability is the first-stage yield times the second
yield *in the selected population*. -/
theorem Channel.chain_rule (s t : Channel) (p : unitInterval) (hs) :
    ((s.andThen t).predict p).val = (s.predict p).val * (t.predict (s.posterior p hs)).val := by
  change p.val * (s.onFirst.val * t.onFirst.val) + (1 - p.val) * (s.onSecond.val * t.onSecond.val) =
    (s.predict p).val * ((p.val * s.onFirst.val / (s.predict p).val) * t.onFirst.val +
      (1 - p.val * s.onFirst.val / (s.predict p).val) * t.onSecond.val)
  field_simp [ne_of_gt hs]
  unfold Channel.predict
  ring

/-- Selecting twice and conditioning once produces the same population as updating
after each stage. Positive successive yields construct joint support. -/
theorem Channel.sequential_update (s t : Channel) (p : unitInterval) (hs ht) :
    ∃ h, (s.andThen t).posterior p h = t.posterior (s.posterior p hs) ht := by
  have joint := s.chain_rule t p hs
  refine ⟨joint ▸ mul_pos hs ht, Subtype.ext ?_⟩
  change p.val * (s.onFirst.val * t.onFirst.val) / ((s.andThen t).predict p).val =
    (p.val * s.onFirst.val / (s.predict p).val) * t.onFirst.val / (t.predict (s.posterior p hs)).val
  rw [joint]
  ring

/-- Passing every one of `n` rounds when the type-specific conditional rates are
stationary along the history of passes. -/
def Channel.rounds (s : Channel) (n : ℕ) : Channel :=
  ⟨s.onFirst ^ n, s.onSecond ^ n⟩

/-- With both types initially present, repeated stationary selection exceeds every
interior target exactly when the faithful type has a strict retention advantage. -/
theorem Channel.arbitrarily_reliable_iff (s : Channel) (p : unitInterval)
    (hp : 0 < p.val) (hq : p.val < 1) :
    (∀ q : unitInterval, q.val < 1 → ∃ (n : ℕ) (h : 0 < ((s.rounds n).predict p).val),
      q.val < ((s.rounds n).posterior p h).val) ↔ s.onSecond.val < s.onFirst.val := by
  constructor
  · intro reach
    obtain ⟨n, h, better⟩ := reach p hq
    have adv := (((s.rounds n).gain_iff p h).mp better).2.2
    change s.onSecond.val ^ n < s.onFirst.val ^ n at adv
    exact lt_of_not_ge (fun le => (not_lt_of_ge (pow_le_pow_left₀ s.onFirst.property.1 le n)) adv)
  · intro advantage q htarget
    have ha := s.onSecond.property.1.trans_lt advantage
    have hw := sub_pos.mpr hq
    have eps := div_pos (mul_pos (sub_pos.mpr htarget) hp) hw
    obtain ⟨n, small⟩ := exists_pow_lt_of_lt_one eps ((div_lt_one ha).mpr advantage)
    have hn := pow_pos ha n
    have support := ((s.rounds n).support_iff p).mpr (Or.inl ⟨hp, hn⟩)
    refine ⟨n, support, ((s.rounds n).threshold_iff p support q.val).mpr ?_⟩
    rw [div_pow, div_lt_div_iff₀ hn hw] at small
    change q.val * ((1 - p.val) * s.onSecond.val ^ n) < (1 - q.val) * (p.val * s.onFirst.val ^ n)
    linarith only [small, mul_le_mul_of_nonneg_right q.property.2
      (mul_nonneg hw.le (pow_nonneg s.onSecond.property.1 n))]

/-- Survival conditional on the decoded action matching or missing the environmental
state. A literal decoder acts on the answer given. A reversing decoder acts on its
opposite. The chance of using the literal decoder is common to both types. -/
structure Ecology where
  onMatch : unitInterval
  onMiss : unitInterval

/-- The binary faculty answers the question with the given truth value. -/
def facultyAnswer (faithful truth : Bool) : Bool := if faithful then truth else !truth

/-- A literal decoder acts on the report and a reversing decoder acts on its
opposite. The ecology rewards the resulting action according to the actual state. -/
def Ecology.actionSurvival (e : Ecology) (state faithful literal : Bool) : unitInterval :=
  let report := facultyAnswer faithful state
  let action := if literal then report else !report
  if action = state then e.onMatch else e.onMiss

def Ecology.naturalistic (e : Ecology) (literal : unitInterval) : Channel :=
  ⟨(Channel.mk e.onMatch e.onMiss).predict literal,
   (Channel.mk e.onMiss e.onMatch).predict literal⟩

/-- Averaging the action-level survival outcomes reproduces the selection channel
in either world, so its rates apply to any distribution of the binary state. -/
theorem Ecology.naturalistic_from_actions (e : Ecology) (d : unitInterval) (state faithful : Bool) :
    (Channel.mk (e.actionSurvival state faithful true) (e.actionSurvival state faithful false)).predict d =
      (if faithful then (e.naturalistic d).onFirst else (e.naturalistic d).onSecond) := by
  cases state <;> cases faithful <;> rfl

/-- Type-dependent decoder choice. The two entries are probabilities of following
the report conditional on the faithful and inverting types, respectively. -/
def Ecology.withDecoders (e : Ecology) (decoders : Channel) : Channel :=
  ⟨(e.naturalistic decoders.onFirst).onFirst, (e.naturalistic decoders.onSecond).onSecond⟩

/-- The ecological preference for faithful types factors into two empirical
contrasts, decoder orientation and the fitness value of a matching action. -/
theorem Ecology.selection_gradient (e : Ecology) (d : unitInterval) :
    (e.naturalistic d).onFirst.val - (e.naturalistic d).onSecond.val =
      (2 * d.val - 1) * (e.onMatch.val - e.onMiss.val) := by
  change (_ * _ + _ * _) - (_ * _ + _ * _) = _
  ring

/-- The two strictly improving regimes include joint reversal of both contrasts. -/
theorem Ecology.reliability_gain_iff (e : Ecology) (p d : unitInterval) (h) :
    p.val < ((e.naturalistic d).posterior p h).val ↔
      0 < p.val ∧ p.val < 1 ∧
      ((1 / 2 < d.val ∧ e.onMiss.val < e.onMatch.val) ∨
       (d.val < 1 / 2 ∧ e.onMatch.val < e.onMiss.val)) := by
  rw [Channel.gain_iff, show (e.naturalistic d).onSecond.val < (e.naturalistic d).onFirst.val ↔
    0 < (e.naturalistic d).onFirst.val - (e.naturalistic d).onSecond.val from sub_pos.symm,
    e.selection_gradient, mul_pos_iff]
  constructor <;> rintro ⟨hp, hq, ha | hb⟩
  · exact ⟨hp, hq, Or.inl ⟨by linarith [ha.1], by linarith [ha.2]⟩⟩
  · exact ⟨hp, hq, Or.inr ⟨by linarith [hb.1], by linarith [hb.2]⟩⟩
  · exact ⟨hp, hq, Or.inl ⟨by linarith [ha.1], by linarith [ha.2]⟩⟩
  · exact ⟨hp, hq, Or.inr ⟨by linarith [hb.1], by linarith [hb.2]⟩⟩

/-- The full list of one-round fixed points includes both pure populations, a
fair decoder, and an environment in which the two actions have equal fitness. -/
theorem Ecology.reliability_fixed_iff (e : Ecology) (p d : unitInterval) (h) :
    (e.naturalistic d).posterior p h = p ↔
      p.val = 0 ∨ p.val = 1 ∨ d.val = 1 / 2 ∨ e.onMatch = e.onMiss := by
  have fixed : (e.naturalistic d).posterior p h = p ↔
      p.val * (1 - p.val) * ((2 * d.val - 1) * (e.onMatch.val - e.onMiss.val)) = 0 := by
    rw [← e.selection_gradient d, Subtype.ext_iff]
    change _ / _ = p.val ↔ _
    rw [div_eq_iff (ne_of_gt h)]
    change _ = p.val * (_ * _ + _ * _) ↔ _
    constructor <;> intro he <;> linarith only [he]
  have pure : 1 - p.val = 0 ↔ p.val = 1 := by constructor <;> intro he <;> linarith
  have fair : 2 * d.val - 1 = 0 ↔ d.val = 1 / 2 := by constructor <;> intro he <;> linarith
  have flat : e.onMatch.val - e.onMiss.val = 0 ↔ e.onMatch = e.onMiss :=
    sub_eq_zero.trans Subtype.ext_iff.symm
  rw [fixed]
  simp only [mul_eq_zero, pure, fair, flat, or_assoc]

/-- An additional type-dependent retention stage after ecological selection.
The hypothesis of truth-directedness is the testable parameter restriction
`aim.onSecond < aim.onFirst`. -/
def Ecology.teleological (e : Ecology) (d : unitInterval) (aim : Channel) : Channel :=
  (e.naturalistic d).andThen aim

/-- Even a strictly truth-directed stage needs surviving representatives of both
types to yield a *strict* improvement over the matched ecology. -/
theorem Ecology.teleological_premium_iff (e : Ecology) (d p : unitInterval) (aim : Channel)
    (hn ht) :
    ((e.naturalistic d).posterior p hn).val < ((e.teleological d aim).posterior p ht).val ↔
      0 < p.val ∧ p.val < 1 ∧ 0 < (e.naturalistic d).onFirst.val ∧
      0 < (e.naturalistic d).onSecond.val ∧ aim.onSecond.val < aim.onFirst.val := by
  rw [Channel.compare_iff]
  let s := e.naturalistic d
  change (_ ∧ _ ∧ s.onFirst.val * (s.onSecond.val * aim.onSecond.val) <
    s.onFirst.val * aim.onFirst.val * s.onSecond.val) ↔ _
  rw [show s.onFirst.val * (s.onSecond.val * aim.onSecond.val) =
        (s.onFirst.val * s.onSecond.val) * aim.onSecond.val by ring,
      show s.onFirst.val * aim.onFirst.val * s.onSecond.val =
        (s.onFirst.val * s.onSecond.val) * aim.onFirst.val by ring,
      show s.onFirst.val * s.onSecond.val * aim.onSecond.val <
          s.onFirst.val * s.onSecond.val * aim.onFirst.val ↔
        0 < s.onFirst.val * s.onSecond.val * (aim.onFirst.val - aim.onSecond.val) by
          rw [mul_sub, sub_pos],
      positive_product (mul_nonneg s.onFirst.property.1 s.onSecond.property.1),
      positive_product s.onFirst.property.1, sub_pos, and_assoc]

/-- Reversing population composition and decoder orientation preserves the entire
survival curve. At every supported time the two survivor reliabilities sum to one. -/
theorem Ecology.reflected_histories (e : Ecology) (p d : unitInterval) (n : ℕ) :
    ((e.naturalistic (complementProb d)).rounds n).predict (complementProb p) = ((e.naturalistic d).rounds n).predict p ∧
    ∀ h k, (((e.naturalistic (complementProb d)).rounds n).posterior (complementProb p) h).val +
      (((e.naturalistic d).rounds n).posterior p k).val = 1 := by
  have first : (e.naturalistic (complementProb d)).onFirst.val = (e.naturalistic d).onSecond.val := by
    change (1 - d.val) * _ + (1 - (1 - d.val)) * _ = _ * _ + _ * _
    ring
  have second : (e.naturalistic (complementProb d)).onSecond.val = (e.naturalistic d).onFirst.val := by
    change (1 - d.val) * _ + (1 - (1 - d.val)) * _ = _ * _ + _ * _
    ring
  have mass : (((e.naturalistic (complementProb d)).rounds n).predict (complementProb p)).val =
      (((e.naturalistic d).rounds n).predict p).val := by
    change (1 - p.val) * (e.naturalistic (complementProb d)).onFirst.val ^ n +
      (1 - (1 - p.val)) * (e.naturalistic (complementProb d)).onSecond.val ^ n =
      p.val * (e.naturalistic d).onFirst.val ^ n + (1 - p.val) * (e.naturalistic d).onSecond.val ^ n
    rw [first, second]
    ring
  refine ⟨Subtype.ext mass, fun h k => ?_⟩
  change (1 - p.val) * (e.naturalistic (complementProb d)).onFirst.val ^ n / _ +
    p.val * (e.naturalistic d).onFirst.val ^ n / _ = 1
  rw [mass, first, ← add_div, div_eq_iff (ne_of_gt k), one_mul]
  exact add_comm _ _

/-- Probability of surviving to each horizon from the prescreen population. -/
def Ecology.survivalCurve (e : Ecology) (p d : unitInterval) (n : ℕ) : unitInterval :=
  ((e.naturalistic d).rounds n).predict p

/-- Sharp identification limit for estimators with access to the whole survival
curve. On a reflected pair, worst-case absolute error is at least half the
reliability gap. Reporting one half attains this bound simultaneously at every horizon. -/
theorem Ecology.survival_only_minimax_error (e : Ecology) (p d : unitInterval) (n : ℕ) (h k)
    (estimate : (ℕ → unitInterval) → ℝ) :
    let x := (((e.naturalistic d).rounds n).posterior p h).val
    let y := (((e.naturalistic (complementProb d)).rounds n).posterior (complementProb p) k).val
    |x - y| / 2 ≤ max |estimate (e.survivalCurve p d) - x|
      |estimate (e.survivalCurve (complementProb p) (complementProb d)) - y| ∧
      max |1 / 2 - x| |1 / 2 - y| = |x - y| / 2 := by
  intro x y
  have curve : e.survivalCurve (complementProb p) (complementProb d) = e.survivalCurve p d :=
    funext fun i => (e.reflected_histories p d i).1
  have sums : y + x = 1 := (e.reflected_histories p d n).2 k h
  rw [curve]
  let z := estimate (e.survivalCurve p d)
  constructor
  · have hx := abs_le.mp (le_max_left |z - x| |z - y|)
    have hy := abs_le.mp (le_max_right |z - x| |z - y|)
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    apply abs_le.mpr
    constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2]
  · have left : 1 / 2 - x = -((x - y) / 2) := by linarith
    have right : 1 / 2 - y = (x - y) / 2 := by linarith
    rw [left, right, abs_neg, max_self, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private abbrev quarter : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
private abbrev eighth : unitInterval := ⟨1 / 8, by constructor <;> norm_num⟩

/-- Even with maximally action-sensitive survival, every prior reliability persists
for arbitrarily many rounds if the decoder is equally likely to reverse or follow. -/
theorem neutral_decoder_realizes_every_reliability :
    ∃ (e : Ecology) (d : unitInterval), e.onMiss.val < e.onMatch.val ∧
      ∀ (p : unitInterval) (n : ℕ), ∃ h, ((e.naturalistic d).rounds n).posterior p h = p ∧
        (((e.naturalistic d).rounds n).predict p).val = (1 / 2 : ℝ) ^ n := by
  let e : Ecology := ⟨1, 0⟩
  refine ⟨e, half, zero_lt_one, fun p n => ?_⟩
  have a : (e.naturalistic half).onFirst.val = 1 / 2 := by
    norm_num [e, Ecology.naturalistic, Channel.predict, half]
  have b : (e.naturalistic half).onSecond.val = 1 / 2 := by
    norm_num [e, Ecology.naturalistic, Channel.predict, half]
  have mass : (((e.naturalistic half).rounds n).predict p).val = (1 / 2 : ℝ) ^ n := by
    change p.val * (e.naturalistic half).onFirst.val ^ n +
      (1 - p.val) * (e.naturalistic half).onSecond.val ^ n = _
    rw [a, b]
    ring
  have h := mass.symm ▸ pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n
  refine ⟨h, Subtype.ext ?_, mass⟩
  change p.val * (e.naturalistic half).onFirst.val ^ n / _ = p.val
  rw [div_eq_iff (ne_of_gt h), a, mass]

/-- The same correctness audit is administered after sampling a survivor under
each account. The first model alternative is teleology, the second naturalism. -/
def auditEvidence (audit : Channel) (teleologicalRate naturalisticRate : unitInterval) : Channel :=
  ⟨audit.predict teleologicalRate, audit.predict naturalisticRate⟩

/-- The account likelihood gap factors into a reliability contrast and an audit
contrast. Either a tied prediction or a nondiagnostic audit erases the evidence. -/
theorem audit_likelihood_gap (audit : Channel) (t n : unitInterval) :
    (auditEvidence audit t n).onFirst.val - (auditEvidence audit t n).onSecond.val =
      (t.val - n.val) * (audit.onFirst.val - audit.onSecond.val) := by
  change (_ * _ + _ * _) - (_ * _ + _ * _) = _
  ring

/-- A positive audit can favor either account. Strict confirmation requires an
interior account prior and matching signs for the two contrasts. -/
theorem audit_favors_teleology_iff (audit : Channel) (t n prior : unitInterval) (h) :
    prior.val < ((auditEvidence audit t n).posterior prior h).val ↔
      0 < prior.val ∧ prior.val < 1 ∧
        ((n.val < t.val ∧ audit.onSecond.val < audit.onFirst.val) ∨
         (t.val < n.val ∧ audit.onFirst.val < audit.onSecond.val)) := by
  let s := auditEvidence audit t n
  rw [Channel.gain_iff, show s.onSecond.val < s.onFirst.val ↔ 0 < s.onFirst.val - s.onSecond.val
    from sub_pos.symm, audit_likelihood_gap, mul_pos_iff, sub_pos, sub_pos, sub_neg, sub_neg]

/-- A positive answer to a question whose truth may itself depend on faculty type. -/
def answerChannel (truthIfFaithful truthIfInverting : Bool) : Channel :=
  ⟨if facultyAnswer true truthIfFaithful then 1 else 0,
   if facultyAnswer false truthIfInverting then 1 else 0⟩

/-- Both types affirm their own faithfulness. The self-test passes with certainty
at every base rate and leaves the posterior equal to that base rate. -/
theorem self_endorsement_is_uninformative (p : unitInterval) :
    ((answerChannel true false).predict p).val = 1 ∧
      ∃ h, (answerChannel true false).posterior p h = p := by
  have mass : ((answerChannel true false).predict p).val = 1 := by
    change p.val * 1 + (1 - p.val) * 1 = 1
    ring
  refine ⟨mass, mass.symm ▸ zero_lt_one, Subtype.ext ?_⟩
  change p.val * 1 / ((answerChannel true false).predict p).val = p.val
  rw [mass, mul_one, div_one]

/-- A sampled faculty reports that naturalism is true. Here naturalism is the
first model alternative. The specified rates apply to this origin question.
Within naturalism its answer is true, and within the competing account it is false. -/
def naturalismReport (n t : unitInterval) : Channel :=
  ⟨(answerChannel true true).predict n, (answerChannel false false).predict t⟩

/-- A naturalism report raises credence in naturalism exactly when the two
account-conditional accuracies sum to more than one, for an interior account prior. -/
theorem naturalism_report_confirms_iff (n t prior : unitInterval) (h) :
    prior.val < ((naturalismReport n t).posterior prior h).val ↔
      0 < prior.val ∧ prior.val < 1 ∧ 1 < n.val + t.val := by
  rw [Channel.gain_iff]
  change (_ ∧ _ ∧ t.val * 0 + (1 - t.val) * 1 < n.val * 1 + (1 - n.val) * 0) ↔ _
  exact Iff.rfl.and (Iff.rfl.and (by constructor <;> intro hn <;> linarith))

/-- Follow the report, reverse it on this binary task, or take the outside option. -/
inductive Policy where
  | follow | reverse | abstain
  deriving DecidableEq

/-- Gain for a correct decision and cost for an incorrect decision are the same
under reversal. Payoffs are measured relative to abstention. -/
def Policy.utility (terms : RelianceTerms) (q : unitInterval) : Policy → ℝ
  | .follow => terms.expectedNet q.val
  | .reverse => terms.expectedNet (1 - q.val)
  | .abstain => 0

/-- A selected faculty pays to follow exactly when the faithful joint mass times
the gain exceeds the inverting joint mass times the error cost. -/
theorem selected_reliance_profitable_iff (terms : RelianceTerms) (s : Channel) (p : unitInterval) (h) :
    0 < Policy.utility terms (s.posterior p h) .follow ↔
      ((1 - p.val) * s.onSecond.val) * terms.cost < (p.val * s.onFirst.val) * terms.gain := by
  rw [Policy.utility, reliance_profitable_iff]
  change _ / _ < _ / _ ↔ _
  rw [div_lt_div_iff₀ (add_pos terms.gain_pos terms.cost_pos) h]
  change _ * (_ * _ + _ * _) < _ ↔ _
  constructor <;> intro bound <;> linarith only [bound]

/-- Given symmetric stakes for the two answers, decoder orientation depends only
on which type is more frequent. The outside option still depends on the stakes. -/
theorem follow_beats_reverse_iff (terms : RelianceTerms) (q : unitInterval) :
    Policy.utility terms q .reverse < Policy.utility terms q .follow ↔ 1 / 2 < q.val := by
  have gap : Policy.utility terms q .follow - Policy.utility terms q .reverse =
      (terms.gain + terms.cost) * (2 * q.val - 1) := by
    unfold Policy.utility RelianceTerms.expectedNet
    ring
  rw [← sub_pos, gap, mul_pos_iff_of_pos_left (add_pos terms.gain_pos terms.cost_pos)]
  constructor <;> intro h <;> linarith

/-- Closed bounds include both ties. When errors are cheaper than successes are
valuable the interval is empty, and some use of the report strictly beats abstention. -/
theorem abstention_optimal_iff (terms : RelianceTerms) (q : unitInterval) :
    (∀ a, Policy.utility terms q a ≤ Policy.utility terms q .abstain) ↔
      1 - terms.cost / (terms.gain + terms.cost) ≤ q.val ∧
      q.val ≤ terms.cost / (terms.gain + terms.cost) := by
  have prof := reliance_profitable_iff terms
  constructor
  · intro best
    have hf : ¬ 0 < terms.expectedNet q.val := not_lt_of_ge (best .follow)
    have hr : ¬ 0 < terms.expectedNet (1 - q.val) := not_lt_of_ge (best .reverse)
    rw [prof, not_lt] at hf hr
    exact ⟨by linarith, hf⟩
  · rintro ⟨lo, hi⟩ a
    cases a with
    | follow => exact le_of_not_gt (fun h => (not_lt_of_ge hi) ((prof _).mp h))
    | reverse => exact le_of_not_gt (fun h => (not_lt_of_ge (by linarith)) ((prof _).mp h))
    | abstain => exact le_rfl

/-- Sharp bounds for transfer to a second task. Given survival probability `s` and
population accuracy `base` on that task, a proposed survivor accuracy `q` is compatible
exactly on this closed interval. The witness gives the accuracy among nonsurvivors. -/
theorem attainable_transfer_iff (s base q : unitInterval) (hs : 0 < s.val) :
    (∃ outside : unitInterval, (Channel.mk q outside).predict s = base) ↔
      max 0 ((base.val + s.val - 1) / s.val) ≤ q.val ∧
        q.val ≤ min 1 (base.val / s.val) := by
  rw [max_le_iff, le_min_iff, div_le_iff₀ hs, le_div_iff₀ hs]
  have hc := sub_nonneg.mpr s.property.2
  constructor
  · rintro ⟨outside, fits⟩
    have mass := congrArg Subtype.val fits
    change s.val * q.val + (1 - s.val) * outside.val = base.val at mass
    exact ⟨⟨q.property.1, by linarith [mul_le_mul_of_nonneg_left outside.property.2 hc]⟩,
      q.property.2, by linarith [mul_nonneg hc outside.property.1]⟩
  · rintro ⟨⟨_, lo⟩, _, hi⟩
    by_cases certain : s.val = 1
    · refine ⟨0, Subtype.ext ?_⟩
      change s.val * q.val + (1 - s.val) * 0 = base.val
      rw [certain] at lo hi ⊢
      linarith
    · have positive := sub_pos.mpr (lt_of_le_of_ne s.property.2 certain)
      let outside : unitInterval := ⟨(base.val - s.val * q.val) / (1 - s.val),
        unitInterval.div_mem (by linarith) hc (by linarith)⟩
      refine ⟨outside, Subtype.ext ?_⟩
      change s.val * q.val + (1 - s.val) * ((base.val - s.val * q.val) / (1 - s.val)) = base.val
      field_simp [positive.ne']
      ring

/-- One fixed ecology raises adaptive-task accuracy to 11/16. At the same survival
rate and the same second-task base rate, every second-task accuracy among survivors
is possible, including zero and one. -/
theorem adaptive_success_allows_every_origin_accuracy :
    ∃ (e : Ecology) (p d : unitInterval), let s := e.naturalistic d
      ∃ h, e.onMiss.val < e.onMatch.val ∧ p.val = 1 / 2 ∧
      (s.predict p).val = 1 / 2 ∧ (s.posterior p h).val = 11 / 16 ∧
      ∀ q : unitInterval, ∃ outside : unitInterval, ((Channel.mk q outside).predict (s.predict p)).val = 1 / 2 := by
  let e : Ecology := ⟨complementProb eighth, eighth⟩
  let s := e.naturalistic (complementProb quarter)
  have mass : (s.predict half).val = 1 / 2 := by
    norm_num [s, e, Ecology.naturalistic, Channel.predict, complementProb, half, quarter, eighth]
  refine ⟨e, half, complementProb quarter, mass.symm ▸ (by norm_num : (0 : ℝ) < 1 / 2),
    by norm_num [e, complementProb, eighth], rfl, mass, ?_, fun q => ?_⟩
  · norm_num [Channel.posterior, mass, s, e, Ecology.naturalistic, Channel.predict, complementProb, half,
      quarter, eighth]
  · refine ⟨complementProb q, ?_⟩
    change (s.predict half).val * q.val + (1 - (s.predict half).val) * (1 - q.val) = _
    rw [mass]
    ring

/-- The same marginal decoder usage can produce opposite selection effects.
With type-dependent usage the inverting type is especially likely to compensate
for its errors. All decoder and survival rates in this witness are interior. -/
theorem common_decoder_assumption_matters :
    ∃ (e : Ecology) (p : unitInterval) (decoders : Channel), let d := decoders.predict p
      ∃ hc ht, e.onMiss.val < e.onMatch.val ∧ p.val = 3 / 4 ∧ d.val = 5 / 8 ∧
        ((e.naturalistic d).posterior p hc).val = 57 / 70 ∧
        ((e.withDecoders decoders).posterior p ht).val = 141 / 194 := by
  let literalFaithful : unitInterval := ⟨13 / 16, by constructor <;> norm_num⟩
  let literalInverting : unitInterval := ⟨1 / 16, by constructor <;> norm_num⟩
  refine ⟨⟨complementProb eighth, eighth⟩, complementProb quarter, ⟨literalFaithful, literalInverting⟩,
    ?_, ?_, ?_⟩ <;>
    norm_num [Ecology.naturalistic, Ecology.withDecoders, Channel.posterior, Channel.predict,
      literalFaithful, literalInverting, complementProb, eighth, quarter]

/-- Either kind of initially absent type remains absent in every supported round.
An impossible pass instead has zero marginal and supplies no posterior. -/
theorem pure_priors_and_impossible_evidence (s : Channel) :
    (∀ h, s.posterior 0 h = 0) ∧ (∀ h, s.posterior 1 h = 1) ∧
    ((s.predict 0).val = 0 ↔ s.onSecond.val = 0) ∧
    ((s.predict 1).val = 0 ↔ s.onFirst.val = 0) := by
  refine ⟨fun h => Subtype.ext ?_, fun h => Subtype.ext ?_, ?_, ?_⟩
  · simp [Channel.posterior]
  · have pos : 0 < s.onFirst.val := by simpa [Channel.predict] using h
    simp [Channel.posterior, Channel.predict, div_self pos.ne']
  · simp [Channel.predict]
  · simp [Channel.predict]

/-- A re-read of a fixed observation passes with conditional probability one.
Counting it as a fresh observation would inflate reliability from 3/4 to 9/10. -/
theorem repeat_observation_countermodel :
    ∃ (s : Channel) (p : unitInterval) (first copied fresh : unitInterval),
      (∃ h, s.posterior p h = first) ∧
      (∃ h, (s.andThen ⟨1, 1⟩).posterior p h = copied) ∧
      (∃ h, (s.rounds 2).posterior p h = fresh) ∧
      first.val = 3 / 4 ∧ copied = first ∧ fresh.val = 9 / 10 := by
  let s : Channel := ⟨complementProb quarter, quarter⟩
  let fresh : unitInterval := ⟨9 / 10, by constructor <;> norm_num⟩
  refine ⟨s, half, complementProb quarter, complementProb quarter, fresh, ?_, ?_, ?_, by norm_num [complementProb, quarter], rfl, rfl⟩
  all_goals
    refine ⟨?_, Subtype.ext ?_⟩ <;>
      norm_num [s, fresh, Channel.andThen, Channel.rounds, Channel.predict, Channel.posterior,
        complementProb, half, quarter]

/-- A strict truth-directed preference cannot change reliability after selection
has eliminated one type. Both possible directions of extinction occur. -/
theorem extinction_blocks_truth_directed_gain :
    ∃ (e : Ecology) (p : unitInterval) (aim : Channel), aim.onSecond.val < aim.onFirst.val ∧
      ∀ d : Bool, let orientation : unitInterval := if d then 1 else 0
      ∃ hn ht, ((e.naturalistic orientation).posterior p hn).val = (if d then 1 else 0) ∧
        (e.teleological orientation aim).posterior p ht = (e.naturalistic orientation).posterior p hn := by
  refine ⟨⟨1, 0⟩, half, ⟨complementProb quarter, quarter⟩, by norm_num [complementProb, quarter], ?_⟩
  intro d
  cases d <;> dsimp only <;> refine ⟨?_, ?_, ?_, Subtype.ext ?_⟩ <;>
    norm_num [Ecology.naturalistic, Ecology.teleological, Channel.andThen, Channel.posterior,
      Channel.predict, complementProb, half, quarter]

private def evenStakes : RelianceTerms := ⟨1, 1, by norm_num, by norm_num⟩
private def costlyError : RelianceTerms := ⟨1, 3, by norm_num, by norm_num⟩

/-- Initially profitable reliance becomes unprofitable under both accounts.
The rival's truth-directed stage strictly improves on naturalistic selection,
but the improvement is too small to restore profitable reliance. -/
theorem truth_directed_premium_can_leave_reliance_defeated :
    ∃ (e : Ecology) (p d : unitInterval) (aim : Channel) (terms : RelianceTerms), ∃ hn ht,
      e.onMiss.val < e.onMatch.val ∧ aim.onSecond.val < aim.onFirst.val ∧
      0 < Policy.utility terms p .follow ∧
      ((e.naturalistic d).posterior p hn).val = 21 / 71 ∧
      ((e.teleological d aim).posterior p ht).val = 63 / 163 ∧
      Policy.utility terms ((e.teleological d aim).posterior p ht) .follow < 0 := by
  let p : unitInterval := ⟨3 / 5, by constructor <;> norm_num⟩
  refine ⟨⟨complementProb eighth, eighth⟩, p, eighth, ⟨complementProb quarter, half⟩, evenStakes, ?_, ?_, ?_⟩ <;>
    norm_num [Ecology.teleological, Ecology.naturalistic, Channel.andThen, Channel.posterior,
      Channel.predict, Policy.utility, RelianceTerms.expectedNet, complementProb, p, evenStakes, eighth, quarter, half]

/-- A truth-directed rival leads when ecology and prior are matched. Changing
only its decoder, or only its founding population, separately reverses that lead. -/
theorem unmatched_accounts_can_reverse_premium :
    ∃ (e : Ecology) (p d otherPrior : unitInterval) (aim : Channel), ∃ hn hm hd hp,
      aim.onSecond.val < aim.onFirst.val ∧
      ((e.naturalistic d).posterior p hn).val = 11 / 16 ∧
      ((e.teleological d aim).posterior p hm).val = 33 / 43 ∧
      ((e.teleological (complementProb d) aim).posterior p hd).val = 15 / 37 ∧
      ((e.teleological d aim).posterior otherPrior hp).val = 11 / 21 := by
  refine ⟨⟨complementProb eighth, eighth⟩, half, complementProb quarter, quarter,
    ⟨complementProb quarter, half⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [Ecology.naturalistic, Ecology.teleological, Channel.andThen, Channel.predict,
      Channel.posterior, complementProb, eighth, quarter, half]

/-- With the same pair of model predictions and the same prior, a diagnostic,
reversed, or neutral audit respectively confirms, disconfirms, or leaves the prior
fixed. Even confirmation can leave the favored account in the minority. -/
theorem audit_direction_and_prior_countermodels :
    ∃ (t n prior : unitInterval) (good bad neutral : Channel), ∃ hg hb hu,
      n.val < t.val ∧ prior.val = 1 / 4 ∧
      good.onSecond.val < good.onFirst.val ∧ bad.onFirst.val < bad.onSecond.val ∧
      neutral.onFirst = neutral.onSecond ∧
      ((auditEvidence good t n).posterior prior hg).val = 5 / 14 ∧
      ((auditEvidence bad t n).posterior prior hb).val = 1 / 6 ∧
      (auditEvidence neutral t n).posterior prior hu = prior := by
  refine ⟨complementProb quarter, quarter, quarter, ⟨complementProb quarter, quarter⟩, ⟨quarter, complementProb quarter⟩,
    ⟨half, half⟩, ?_, ?_, ?_, ?_, rfl, ?_, ?_, rfl, ?_, ?_, Subtype.ext ?_⟩ <;>
    norm_num [auditEvidence, Channel.predict, Channel.posterior, complementProb, quarter, half]

/-- With naturalistic accuracy fixed at 1/4, reporting naturalism can raise, lower,
or preserve its initially even odds. Only accuracy under the alternative changes. -/
theorem low_accuracy_allows_three_origin_verdicts :
    ∃ (n prior t₁ t₂ t₃ : unitInterval), ∃ h₁ h₂ h₃, n.val = 1 / 4 ∧ prior.val = 1 / 2 ∧
      ((naturalismReport n t₁).posterior prior h₁).val = 2 / 3 ∧
      ((naturalismReport n t₂).posterior prior h₂).val = 1 / 3 ∧
      (naturalismReport n t₃).posterior prior h₃ = prior := by
  refine ⟨quarter, half, complementProb eighth, half, complementProb quarter, ?_, ?_, ?_, rfl, rfl, ?_, ?_,
    Subtype.ext ?_⟩ <;>
    norm_num [naturalismReport, answerChannel, facultyAnswer, Channel.predict, Channel.posterior,
      complementProb, quarter, half, eighth]

/-- Strict optimality compares a policy with each of the other available actions. -/
def Policy.StrictlyBest (a : Policy) (terms : RelianceTerms) (q : unitInterval) : Prop :=
  ∀ b, b ≠ a → Policy.utility terms q b < Policy.utility terms q a

/-- In one noisy ecology, two mixed populations have identical survival
probabilities at every horizon. Their one-round survivor samples call for opposite
unique decisions at the same stakes, even with the option to abstain. -/
theorem indistinguishable_survival_opposite_policies :
    ∃ (e : Ecology) (p d : unitInterval) (terms : RelianceTerms), ∃ h k,
      (∀ n, ((e.naturalistic d).rounds n).predict p =
        ((e.naturalistic (complementProb d)).rounds n).predict (complementProb p)) ∧
      ((e.naturalistic d).posterior p h).val = 33 / 38 ∧
      ((e.naturalistic (complementProb d)).posterior (complementProb p) k).val = 5 / 38 ∧
      Policy.follow.StrictlyBest terms ((e.naturalistic d).posterior p h) ∧
      Policy.reverse.StrictlyBest terms ((e.naturalistic (complementProb d)).posterior (complementProb p) k) := by
  let e : Ecology := ⟨complementProb eighth, eighth⟩
  let p := complementProb quarter
  have h : 0 < ((e.naturalistic p).predict p).val := by
    norm_num [e, p, Ecology.naturalistic, Channel.predict, complementProb, eighth, quarter]
  have k : 0 < ((e.naturalistic (complementProb p)).predict (complementProb p)).val := by
    norm_num [e, p, Ecology.naturalistic, Channel.predict, complementProb, eighth, quarter]
  have high : ((e.naturalistic p).posterior p h).val = 33 / 38 := by
    norm_num [e, p, Ecology.naturalistic, Channel.posterior, Channel.predict, complementProb, eighth, quarter]
  have low : ((e.naturalistic (complementProb p)).posterior (complementProb p) k).val = 5 / 38 := by
    norm_num [e, p, Ecology.naturalistic, Channel.posterior, Channel.predict, complementProb, eighth, quarter]
  refine ⟨e, p, p, costlyError, h, k, fun n => (e.reflected_histories p p n).1.symm, high, low, ?_, ?_⟩
  all_goals
    intro other different
    cases other <;> norm_num [Policy.utility, RelianceTerms.expectedNet, costlyError, high, low] at *

/-- At accuracy 3/4 the expensive-error policy breaks even. At 2/3 abstention
uniquely wins under those stakes, while following uniquely wins after lowering
only the error cost. -/
theorem abstention_boundary_and_stakes_reversal :
    ∃ (q boundary : unitInterval) (cautious ordinary : RelianceTerms),
      cautious.gain = ordinary.gain ∧ ordinary.cost < cautious.cost ∧ q.val = 2 / 3 ∧
      boundary.val = 3 / 4 ∧ Policy.abstain.StrictlyBest cautious q ∧
      Policy.follow.StrictlyBest ordinary q ∧
      Policy.utility cautious boundary .follow = Policy.utility cautious boundary .abstain ∧
      Policy.utility cautious boundary .reverse < Policy.utility cautious boundary .abstain := by
  let q : unitInterval := ⟨2 / 3, by constructor <;> norm_num⟩
  refine ⟨q, complementProb quarter, costlyError, evenStakes, rfl, by norm_num [costlyError, evenStakes],
    rfl, by norm_num [complementProb, quarter], ?_, ?_, ?_, ?_⟩
  all_goals first
    | intro other different
      cases other <;> norm_num [Policy.utility, RelianceTerms.expectedNet, costlyError, evenStakes, q] at *
    | norm_num [Policy.utility, RelianceTerms.expectedNet, costlyError, quarter, complementProb]

end

end DDF.Extensions.EvolutionaryReliabilityAndEAAN
