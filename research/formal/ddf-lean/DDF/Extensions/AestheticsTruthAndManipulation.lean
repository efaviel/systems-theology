import DDF.Foundations.InformationAndCoding
import DDF.Reality.TruthEncounterAndEpistemicLight

/-!
# Aesthetic valuation, emotional salience, and strategic endorsement

An observer supplies a beauty rating on forms. Emotional salience is measured by
the weight a viewer gives the literal cue when forming a forecast. A fair binary
experiment independently measures how often that cue agrees with the world.
Quadratic loss evaluates forecasts against outcomes under this joint law.

The model of manipulative propaganda gives a sponsor a choice after a positive
cue. It can disclose the audited posterior or pay to stage the literal reading.
A viewer compares the payoff of endorsement with the payoff of refusal,
declining ties. A refusal penalty lowers the latter payoff. The sponsor earns
a bounty for endorsement and bears the expense of staging.
-/

namespace DDF.Extensions.AestheticsTruthAndManipulation

open DDF.Foundations.InformationAndCoding
open DDF.Reality.TruthEncounterAndEpistemicLight (ObjectiveTruth RelianceTerms)
open scoped NNReal

noncomputable section

abbrev Rate := Set.Icc (0 : ℝ) 1

/-- Reversing a binary cue exchanges agreement and error. -/
def complement (e : Rate) : Rate :=
  ⟨1 - e.val, sub_nonneg.mpr e.property.2, sub_le_self _ e.property.1⟩

/-- A rendering has a visible form and a measured strength of emotional uptake. -/
structure Rendering (Form : Type*) where
  form : Form
  salience : Rate

/-- The literal reading gives the cue weight `s` and the fair prior weight `1 - s`. -/
def literalForecast (s : Rate) (cue : Bool) : Rate :=
  ⟨if cue then (1 + s.val) / 2 else (1 - s.val) / 2, by
    have lo := s.property.1
    have hi := s.property.2
    cases cue <;> constructor <;> dsimp <;> linarith⟩

/-- Probability that the proposition conveyed by the cue holds in the actual world. -/
def truthContact (e : Rate) : ℝ :=
  satisfactionMass (fun cue : Bool => {w | ObjectiveTruth w {cue}}) (bscJoint fairBit e.val)

/-- Population loss integrates a cue-dependent forecast over world and cue. -/
def forecastRisk (e : Rate) (report : Bool → Rate) : ℝ :=
  ∑ z : Bool × Bool, bscJoint fairBit e.val z * brierOutcomeLoss (report z.2).val z.1

def audienceRisk (e s : Rate) : ℝ := forecastRisk e (literalForecast s)

/-- Forecast of the positive world using the audited orientation of the cue. -/
def auditedForecast (e : Rate) (cue : Bool) : Rate := if cue then complement e else e

/-- For a fair symmetric channel the population agreement rate is also the
posterior probability of the positive state after a positive cue. -/
theorem audited_contact (e : Rate) :
    IsProbabilityOn Finset.univ (bscJoint fairBit e.val) ∧
      truthContact e = (complement e).val ∧
      posteriorMass (bscJoint fairBit e.val) true true = (complement e).val := by
  refine ⟨bscJoint_isProbabilityOn fairBit_isProbabilityOn e.property, ?_, ?_⟩
  · change satisfactionMass (fun y : Bool => {id y}) _ = 1 - e.val
    rw [← agreementMass_eq_satisfactionMass, agreementMass_fair_bscJoint]
  · simp [posteriorMass, posterior_fair_bscJoint, complement]

/-- The very same positive cue can occur with a true or a false assertion
exactly at the interior error rates. Both witnesses must carry positive mass. -/
theorem positive_cue_straddles_truth_iff (e : Rate) :
    ((∃ w, ObjectiveTruth w {true} ∧ 0 < bscJoint fairBit e.val (w, true)) ∧
      (∃ w, ¬ ObjectiveTruth w {true} ∧ 0 < bscJoint fairBit e.val (w, true))) ↔
      0 < e.val ∧ e.val < 1 := by
  simp [ObjectiveTruth, bscJoint, channelJoint, bscRow, fairBit, and_comm]

theorem audited_forecast_is_posterior (e : Rate) (cue : Bool) :
    (auditedForecast e cue).val = posteriorMass (bscJoint fairBit e.val) true cue := by
  cases cue <;> simp [auditedForecast, complement, posteriorMass, posterior_fair_bscJoint]

/-- The two output classes each carry half the population. Each contributes its
own squared deviation from its conditional probability, including at perfect cues. -/
theorem forecast_risk_decomposition (e : Rate) (q : Bool → Rate) :
    forecastRisk e q = e.val * (1 - e.val) +
      (((q false).val - e.val) ^ 2 + ((q true).val - (1 - e.val)) ^ 2) / 2 := by
  simp [forecastRisk, Fintype.sum_prod_type, bscJoint, channelJoint, fairBit, bscRow,
    brierOutcomeLoss]
  ring

/-- Disclosure uniquely minimizes loss among all binary forecast policies,
including policies that can reverse the literal cue. -/
theorem audited_policy_optimal_iff (e : Rate) (q : Bool → Rate) :
    forecastRisk e q ≤ forecastRisk e (auditedForecast e) ↔ q = auditedForecast e := by
  constructor
  · intro h
    rw [forecast_risk_decomposition, forecast_risk_decomposition] at h
    dsimp [auditedForecast, complement] at h
    have both : ((q false).val - e.val) ^ 2 + ((q true).val - (1 - e.val)) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((q false).val - e.val), sq_nonneg ((q true).val - (1 - e.val))]
    obtain ⟨no, yes⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp both
    funext cue
    apply Subtype.ext
    cases cue
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp no)
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp yes)
  · rintro rfl
    exact le_rfl

/-- Irreducible posterior uncertainty plus the squared error of literal uptake. -/
theorem risk_decomposition (e s : Rate) :
    audienceRisk e s = e.val * (1 - e.val) + (s.val - (1 - 2 * e.val)) ^ 2 / 4 := by
  rw [audienceRisk, forecast_risk_decomposition]
  dsimp [literalForecast]
  ring

/-- Exact improvement over always issuing the fair prior. -/
theorem gain_over_pooling (e s : Rate) :
    1 / 4 - audienceRisk e s = s.val * (2 * (1 - 2 * e.val) - s.val) / 4 := by
  rw [risk_decomposition]
  ring

theorem beats_pooling_iff (e s : Rate) :
    audienceRisk e s < 1 / 4 ↔ 0 < s.val ∧ s.val < 2 * (1 - 2 * e.val) := by
  rw [← sub_pos, gain_over_pooling, div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 4)]
  constructor
  · intro h
    obtain ⟨hs, ht⟩ | ⟨hs, _⟩ := mul_pos_iff.mp h
    · exact ⟨hs, sub_pos.mp ht⟩
    · exact (hs.not_ge s.property.1).elim
  · exact fun ⟨hs, ht⟩ => mul_pos hs (sub_pos.mpr ht)

/-- Increasing salience helps exactly below a cutoff on the two uptake levels'
midpoint. Equality at the cutoff gives identical risks. -/
theorem salience_comparison (e a b : Rate) :
    audienceRisk e a - audienceRisk e b =
      (b.val - a.val) * (2 * (1 - 2 * e.val) - (a.val + b.val)) / 4 := by
  rw [risk_decomposition, risk_decomposition]
  ring

theorem stronger_salience_helps_iff (e a b : Rate) (increases : a.val < b.val) :
    audienceRisk e b < audienceRisk e a ↔ a.val + b.val < 2 * (1 - 2 * e.val) := by
  rw [← sub_pos, salience_comparison, div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 4),
    mul_pos_iff_of_pos_left (sub_pos.mpr increases), sub_pos]

/-- A viewer restricted to literal uptake can ignore an inverted channel. -/
def optimalSalience (e : Rate) : Rate :=
  ⟨max 0 (1 - 2 * e.val), le_max_left _ _,
    max_le zero_le_one (by linarith [e.property.1])⟩

/-- The constrained optimum is unique, including at independence and inversion. -/
theorem optimal_salience_iff (e s : Rate) :
    (∀ t : Rate, audienceRisk e s ≤ audienceRisk e t) ↔ s = optimalSalience e := by
  have improves (t : Rate) (hne : t ≠ optimalSalience e) :
      audienceRisk e (optimalSalience e) < audienceRisk e t := by
    have hv : t.val ≠ (optimalSalience e).val := fun h => hne (Subtype.ext h)
    rw [risk_decomposition, risk_decomposition]
    by_cases h : 0 ≤ 1 - 2 * e.val
    · simp only [optimalSalience, max_eq_right h] at hv ⊢
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hv)]
    · simp only [optimalSalience, max_eq_left (le_of_not_ge h)] at hv ⊢
      have ht := lt_of_le_of_ne t.property.1 (Ne.symm hv)
      nlinarith [mul_neg_of_pos_of_neg ht (lt_of_not_ge h), sq_nonneg t.val]
  constructor
  · intro best
    by_contra h
    exact (improves s h).not_ge (best _)
  · rintro rfl t
    by_cases h : t = optimalSalience e
    · rw [h]
    · exact (improves t h).le

/-- Opposite readings preserve mutual information. The signed difference in
proper loss is the product of uptake and the original channel's agreement bias. -/
theorem inversion_collision (e s : Rate) :
    mutualInformation (bscJoint fairBit (complement e).val) =
        mutualInformation (bscJoint fairBit e.val) ∧
      truthContact e - truthContact (complement e) = 1 - 2 * e.val ∧
      audienceRisk (complement e) s - audienceRisk e s = s.val * (1 - 2 * e.val) := by
  refine ⟨?_, ?_, ?_⟩
  · change mutualInformation (bscJoint fairBit (1 - e.val)) = _
    rw [← relabel_output_not_fair_bscJoint, mutualInformation_relabel]
  · rw [(audited_contact e).2.1, (audited_contact (complement e)).2.1]
    dsimp [complement]
    ring
  · rw [risk_decomposition, risk_decomposition]
    dsimp [complement]
    ring

/-- For noisy, informative channels, form, beauty, uptake, and information in
bits determine the scored loss across orientations exactly at zero uptake. -/
theorem risk_readout_iff_zero_salience {Form : Type*} (beauty : Form → ℝ)
    (r : Rendering Form) :
    (∃ readout : Form → ℝ → ℝ → ℝ → ℝ, ∀ e : Rate, 0 < e.val → e.val < 1 → e.val ≠ 1 / 2 →
      readout r.form (beauty r.form) r.salience.val (mutualInformation (bscJoint fairBit e.val)) =
        audienceRisk e r.salience) ↔ r.salience.val = 0 := by
  constructor
  · rintro ⟨readout, predicts⟩
    let e : Rate := ⟨1 / 4, by constructor <;> norm_num⟩
    obtain ⟨bits, _, gap⟩ := inversion_collision e r.salience
    have same := predicts (complement e) (by norm_num [e, complement])
      (by norm_num [e, complement]) (by norm_num [e, complement])
    rw [bits, predicts e (by norm_num [e]) (by norm_num [e]) (by norm_num [e])] at same
    norm_num [e] at gap
    linarith
  · intro zero
    refine ⟨fun _ _ _ _ => 1 / 4, fun e _ _ _ => ?_⟩
    have gain := gain_over_pooling e r.salience
    rw [zero, zero_mul, zero_div] at gain
    exact sub_eq_zero.mp gain

/-- An observer values the visible form and assigns a price to expected forecast loss. -/
def Rendering.value {Form : Type*} (r : Rendering Form) (beauty : Form → ℝ)
    (price : ℝ≥0) (e : Rate) : ℝ :=
  beauty r.form - price.val * audienceRisk e r.salience

/-- When the preferred form has higher risk, its beauty premium determines the
exact price of accuracy at which the observer switches renderings. -/
theorem aesthetic_premium_cutoff {Form : Type*} (beauty : Form → ℝ) (a b : Rendering Form)
    (price : ℝ≥0) (e : Rate) (riskier : audienceRisk e a.salience < audienceRisk e b.salience) :
    a.value beauty price e < b.value beauty price e ↔
      price.val < (beauty b.form - beauty a.form) /
        (audienceRisk e b.salience - audienceRisk e a.salience) := by
  rw [lt_div_iff₀ (sub_pos.mpr riskier)]
  unfold Rendering.value
  constructor <;> intro h <;> linarith only [h]

/-- Fix any strict beauty ranking. With the same forms and saliences the more
beautiful rendering wins on accuracy in one informative environment and loses
in another. Both channels agree with the world more often than chance. -/
theorem same_beauty_ranking_opposite_accuracy {Form : Type*} (beauty : Form → ℝ)
    {plain ornate : Form} (pref : beauty plain < beauty ornate) :
    ∃ (a b : Rendering Form) (e f : Rate),
      a.form = plain ∧ b.form = ornate ∧ beauty a.form < beauty b.form ∧
      a.salience.val < b.salience.val ∧ 1 / 2 < truthContact e ∧ 1 / 2 < truthContact f ∧
      audienceRisk e b.salience < audienceRisk e a.salience ∧
      audienceRisk f a.salience < audienceRisk f b.salience := by
  let a : Rendering Form := ⟨plain, ⟨1 / 4, by constructor <;> norm_num⟩⟩
  let b : Rendering Form := ⟨ornate, ⟨3 / 4, by constructor <;> norm_num⟩⟩
  let e : Rate := ⟨1 / 8, by constructor <;> norm_num⟩
  let f : Rate := ⟨3 / 8, by constructor <;> norm_num⟩
  refine ⟨a, b, e, f, rfl, rfl, pref, ?_⟩
  rw [(audited_contact e).2.1, (audited_contact f).2.1]
  norm_num [a, b, e, f, complement, risk_decomposition]

/-- At any chosen rating and uptake, all truth-contact rates occur. The
form and its emotional salience stay fixed throughout the experiment. -/
theorem contact_range_at_fixed_rendering {Form : Type*} (r : Rendering Form)
    (beauty : Form → ℝ) :
    Set.range (fun e : Rate => (beauty r.form, r.salience.val, truthContact e)) =
      {p | p.1 = beauty r.form ∧ p.2.1 = r.salience.val ∧ p.2.2 ∈ Set.Icc 0 1} := by
  ext p
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨rfl, rfl, ?_⟩
    change truthContact e ∈ Set.Icc 0 1
    rw [(audited_contact e).2.1]
    exact (complement e).property
  · obtain ⟨b, s, c⟩ := p
    rintro ⟨rfl, rfl, hc⟩
    let e := complement (⟨c, hc⟩ : Rate)
    refine ⟨e, ?_⟩
    dsimp only
    rw [(audited_contact e).2.1]
    simp [e, complement]

/-- Removing either strict improvement condition admits a tie. The second
example has a positively oriented channel and nonzero uptake. -/
theorem pooling_boundary_witnesses :
    (∃ e s : Rate, s.val = 0 ∧ s.val < 2 * (1 - 2 * e.val) ∧ audienceRisk e s = 1 / 4) ∧
    (∃ e s : Rate, 0 < s.val ∧ s.val = 2 * (1 - 2 * e.val) ∧
      1 / 2 < truthContact e ∧ audienceRisk e s = 1 / 4) := by
  let e : Rate := ⟨3 / 8, by constructor <;> norm_num⟩
  constructor
  · refine ⟨e, ⟨0, by constructor <;> norm_num⟩, ?_⟩
    norm_num [e, risk_decomposition]
  · refine ⟨e, ⟨1 / 2, by constructor <;> norm_num⟩, ?_⟩
    rw [(audited_contact e).2.1]
    norm_num [e, complement, risk_decomposition]

/-! ## A concrete aesthetic evaluator

One observer prizes bilateral balance and responds emotionally to mean stimulus
intensity. Both measurements now come from the same two components of the form.
-/

structure PairedForm where
  left : Rate
  right : Rate

def PairedForm.balance (f : PairedForm) : ℝ := 1 - |f.left.val - f.right.val|

def PairedForm.excitation (f : PairedForm) : Rate :=
  ⟨(f.left.val + f.right.val) / 2, by
    constructor <;> linarith [f.left.property.1, f.left.property.2,
      f.right.property.1, f.right.property.2]⟩

/-- Exact attainable pairs of beauty and salience for this observer. The inverse
construction places the two component intensities symmetrically around the mean. -/
theorem balance_excitation_iff (b s : Rate) :
    (∃ f : PairedForm, f.balance = b.val ∧ f.excitation = s) ↔
      (1 - b.val) / 2 ≤ s.val ∧ s.val ≤ (1 + b.val) / 2 := by
  constructor
  · rintro ⟨f, hb, rfl⟩
    dsimp [PairedForm.balance] at hb
    dsimp [PairedForm.excitation]
    rcases le_total f.left.val f.right.val with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hb
      constructor <;> linarith [f.left.property.1, f.right.property.2]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hb
      constructor <;> linarith [f.right.property.1, f.left.property.2]
  · rintro ⟨lo, hi⟩
    let left : Rate := ⟨s.val + (1 - b.val) / 2, by
      constructor <;> linarith [s.property.1, b.property.2]⟩
    let right : Rate := ⟨s.val - (1 - b.val) / 2, by
      constructor <;> linarith [s.property.2, b.property.2]⟩
    refine ⟨⟨left, right⟩, ?_, Subtype.ext ?_⟩
    · dsimp [PairedForm.balance, left, right]
      rw [abs_of_nonneg (by linarith [b.property.2])]
      ring
    · dsimp [PairedForm.excitation, left, right]
      ring

/-- Fixed beauty can constrain the loss-minimizing response even if both
components of the display are freely adjustable. -/
theorem optimal_uptake_at_fixed_balance_iff (e b : Rate) :
    (∃ f : PairedForm, f.balance = b.val ∧
      ∀ s : Rate, audienceRisk e f.excitation ≤ audienceRisk e s) ↔
      (1 - b.val) / 2 ≤ (optimalSalience e).val ∧
        (optimalSalience e).val ≤ (1 + b.val) / 2 := by
  simp_rw [optimal_salience_iff]
  exact balance_excitation_iff b _

/-- Full balance permits any excitation. At zero balance the two distinct
components must average one half, ruling out both dimmer and brighter targets. -/
theorem balance_extremes (s : Rate) :
    (∃ f : PairedForm, f.balance = 1 ∧ f.excitation = s) ∧
      ((∃ f : PairedForm, f.balance = 0 ∧ f.excitation = s) ↔ s.val = 1 / 2) := by
  constructor
  · apply (balance_excitation_iff ⟨1, by constructor <;> norm_num⟩ s).2
    norm_num
    exact s.property
  · rw [balance_excitation_iff ⟨0, by constructor <;> norm_num⟩ s]
    norm_num
    exact le_antisymm_iff.symm.trans eq_comm

/-- Two physically realizable forms have a fixed beauty premium of one half.
The price of accuracy can reinforce, preserve, or overturn that preference
as the orientation and reliability of the cue vary. -/
theorem balance_premium_across_channels :
    ∃ a b : Rendering PairedForm,
      a.salience = a.form.excitation ∧ b.salience = b.form.excitation ∧
      a.form.balance = 1 / 2 ∧ b.form.balance = 1 ∧
      a.salience.val = 1 / 4 ∧ b.salience.val = 3 / 4 ∧
      ∀ (e : Rate) (k : ℝ≥0), b.value PairedForm.balance k e - a.value PairedForm.balance k e =
        1 / 2 + k.val * (1 - 4 * e.val) / 8 := by
  let a : PairedForm := ⟨⟨0, by constructor <;> norm_num⟩, ⟨1 / 2, by constructor <;> norm_num⟩⟩
  let v : Rate := ⟨3 / 4, by constructor <;> norm_num⟩
  let b : PairedForm := ⟨v, v⟩
  refine ⟨⟨a, a.excitation⟩, ⟨b, b.excitation⟩, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [a, PairedForm.balance]
  · simp [b, PairedForm.balance]
  · norm_num [a, PairedForm.excitation]
  · norm_num [b, v, PairedForm.excitation]
  · intro e k
    norm_num [Rendering.value, risk_decomposition, a, b, v, PairedForm.balance, PairedForm.excitation]
    ring

/-! ## Endorsement incentives after a positive cue -/

/-- Endorsement earns the expected return of reliance. Refusal pays the negative
of the sanction. The viewer declines when the two returns tie. -/
def Assents (terms : RelianceTerms) (forecast : Rate) (sanction : ℝ≥0) : Prop :=
  -sanction.val < terms.expectedNet forecast.val

def endorsementCutoff (terms : RelianceTerms) (sanction : ℝ≥0) : ℝ :=
  (terms.cost - sanction.val) / (terms.gain + terms.cost)

theorem assents_iff (terms : RelianceTerms) (q : Rate) (k : ℝ≥0) :
    Assents terms q k ↔ endorsementCutoff terms k < q.val := by
  unfold Assents endorsementCutoff RelianceTerms.expectedNet
  rw [div_lt_iff₀ (add_pos terms.gain_pos terms.cost_pos)]
  constructor <;> intro h <;> linarith only [h]

/-- The viewer would decline voluntarily and endorses under the sanction. -/
def Coerced (terms : RelianceTerms) (q : Rate) (k : ℝ≥0) : Prop :=
  ¬ Assents terms q 0 ∧ Assents terms q k

theorem coerced_iff (terms : RelianceTerms) (q : Rate) (k : ℝ≥0) :
    Coerced terms q k ↔
      0 ≤ -terms.expectedNet q.val ∧ -terms.expectedNet q.val < k.val := by
  change (¬ -(0 : ℝ) < terms.expectedNet q.val) ∧ -k.val < terms.expectedNet q.val ↔ _
  rw [neg_zero, not_lt]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

/-- The staging expense is paid regardless of the viewer's response. -/
def sponsorPayoff (terms : RelianceTerms) (q : Rate) (k bounty expense : ℝ≥0) : ℝ := by
  classical
  exact (if Assents terms q k then bounty.val else 0) - expense.val

/-- Staging substitutes literal uptake for disclosure of the audited positive
posterior. Compare the two sponsor payoffs under the same refusal penalty. -/
def ProfitableStaging (terms : RelianceTerms) (e s : Rate) (k bounty expense : ℝ≥0) : Prop :=
  sponsorPayoff terms (complement e) k bounty 0 <
    sponsorPayoff terms (literalForecast s true) k bounty expense

/-- The sponsor strictly prefers staging exactly when it crosses the viewer's
decision threshold and the bounty covers the expense strictly. -/
theorem profitable_staging_iff (terms : RelianceTerms) (e s : Rate) (k b c : ℝ≥0) :
    ProfitableStaging terms e s k b c ↔
      (complement e).val ≤ endorsementCutoff terms k ∧
        endorsementCutoff terms k < (literalForecast s true).val ∧ c < b := by
  classical
  rw [← not_lt, ← assents_iff, ← assents_iff]
  unfold ProfitableStaging sponsorPayoff
  change ((if Assents terms (complement e) k then (b : ℝ) else 0) - 0 <
    (if Assents terms (literalForecast s true) k then (b : ℝ) else 0) - (c : ℝ)) ↔ _
  have hb := b.coe_nonneg
  have hc := c.coe_nonneg
  by_cases hp : Assents terms (complement e) k <;>
    by_cases hq : Assents terms (literalForecast s true) k <;>
    simp [hp, hq]
  linarith

/-- The penalty must lie in a half-open interval. Above its upper end a candid
report already wins endorsement, eliminating the sponsor's strict incentive. -/
theorem staging_sanction_window (terms : RelianceTerms) (e s : Rate) (k b c : ℝ≥0) :
    ProfitableStaging terms e s k b c ↔
      -terms.expectedNet (literalForecast s true).val < k.val ∧
        k.val ≤ -terms.expectedNet (complement e).val ∧ c < b := by
  rw [profitable_staging_iff, ← not_lt, ← assents_iff, ← assents_iff]
  unfold Assents
  constructor <;> rintro ⟨h, h', fee⟩ <;>
    exact ⟨by linarith, by linarith, fee⟩

/-- The same distortion has a conditional and a population interpretation.
Symmetry makes the excess loss on either cue equal to population regret. -/
theorem staging_regret (e s : Rate) :
    audienceRisk e s - e.val * (1 - e.val) =
      brierLoss (complement e).val (literalForecast s true).val -
        brierLoss (complement e).val (complement e).val := by
  rw [risk_decomposition, brier_excess]
  dsimp [literalForecast, complement]
  ring

/-- Staging just the positive cue leaves the negative posterior intact. Its
population cost is exactly half the regret of literal uptake on both cues. -/
theorem positive_only_staging_regret (e s : Rate) :
    forecastRisk e (fun cue => if cue then literalForecast s true else auditedForecast e false) -
        forecastRisk e (auditedForecast e) =
      (audienceRisk e s - e.val * (1 - e.val)) / 2 := by
  rw [forecast_risk_decomposition, forecast_risk_decomposition, risk_decomposition]
  dsimp [auditedForecast, literalForecast, complement]
  ring

/-- Profitable staging inflates confidence in the sponsored proposition and
strictly worsens the viewer's population score relative to posterior disclosure. -/
theorem profitable_staging_harms_accuracy {terms : RelianceTerms} {e s : Rate} {k b c : ℝ≥0}
    (wins : ProfitableStaging terms e s k b c) :
    (complement e).val < (literalForecast s true).val ∧
      e.val * (1 - e.val) < audienceRisk e s := by
  obtain ⟨low, high, _⟩ := (profitable_staging_iff ..).mp wins
  have inflated := lt_of_le_of_lt low high
  refine ⟨inflated, ?_⟩
  rw [← sub_pos, staging_regret, brier_excess]
  exact sq_pos_of_ne_zero (sub_pos.mpr inflated).ne'

/-- Both tools can be necessary. Here neither staging alone nor a penalty
alone suffices inside the window. Both endpoints and the fee threshold are exact. -/
theorem complementary_pressure_and_staging :
    ∃ (terms : RelianceTerms) (e s : Rate), ∀ k b c : ℝ≥0,
      (ProfitableStaging terms e s k b c ↔ 1 / 2 < k.val ∧ k.val ≤ 1 ∧ c < b) ∧
      (Coerced terms (literalForecast s true) k ↔ 1 / 2 < k.val) ∧
      (Assents terms (complement e) k ↔ 1 < k.val) := by
  refine ⟨⟨1, 3, by norm_num, by norm_num⟩, ⟨1 / 2, by constructor <;> norm_num⟩,
    ⟨1 / 4, by constructor <;> norm_num⟩, ?_⟩
  intro k b c
  rw [staging_sanction_window, coerced_iff]
  norm_num [Assents, RelianceTerms.expectedNet, complement, literalForecast]

/-- One channel admits two ways to obtain the same public endorsement. At zero
sanction the sponsor pays to inflate belief. With a large sanction the viewer
endorses the candid posterior and staging is strictly worse for the sponsor. -/
theorem substitution_with_identical_public_assent :
    ∃ (terms : RelianceTerms) (e s : Rate) (k b c : ℝ≥0),
      0 < c ∧ 0 < (complement e).val ∧ (complement e).val < 1 / 2 ∧
      ProfitableStaging terms e s 0 b c ∧ Assents terms (literalForecast s true) 0 ∧
      Coerced terms (complement e) k ∧
      sponsorPayoff terms (literalForecast s true) k b c <
        sponsorPayoff terms (complement e) k b 0 := by
  classical
  refine ⟨⟨1, 1, by norm_num, by norm_num⟩, ⟨3 / 4, by constructor <;> norm_num⟩,
    ⟨3 / 4, by constructor <;> norm_num⟩, 1, 2, 1, ?_⟩
  rw [profitable_staging_iff, coerced_iff]
  norm_num [endorsementCutoff, sponsorPayoff, Assents, RelianceTerms.expectedNet,
    complement, literalForecast]

/-- A penalty-free refusal and a reliable signal can coexist with profitable
distortion. The staged forecast beats pooling while losing to candid disclosure. -/
theorem profitable_staging_on_informative_evidence :
    ∃ (terms : RelianceTerms) (e s : Rate) (b c : ℝ≥0),
      0 < c ∧ 1 / 2 < truthContact e ∧ ProfitableStaging terms e s 0 b c ∧
      e.val * (1 - e.val) < audienceRisk e s ∧ audienceRisk e s < 1 / 4 := by
  let e : Rate := ⟨1 / 4, by constructor <;> norm_num⟩
  let s : Rate := ⟨3 / 4, by constructor <;> norm_num⟩
  refine ⟨⟨1, 4, by norm_num, by norm_num⟩, e, s, 2, 1, ?_⟩
  rw [(audited_contact e).2.1, profitable_staging_iff, risk_decomposition]
  norm_num [e, s, complement, literalForecast, endorsementCutoff]

end

end DDF.Extensions.AestheticsTruthAndManipulation
