import DDF.Foundations.ProbabilityAndBayesianInference
import DDF.Foundations.CausalGraphsAndProvenance
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Historical testimony and chains of witness

A binary channel specifies the chance of an affirmative report given either source reading.
Two channels can represent successive copies or conditionally independent descendants of
one source. All parameters are probabilities. Finite likelihood factors require positive
rival support. An observed source and an unobserved common source have different updates.
-/

namespace DDF.Extensions.HistoricalTestimonyAndChainOfWitness

open DDF.Foundations.ProbabilityAndBayesianInference
open DDF.Foundations.CausalGraphsAndProvenance
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

noncomputable section

/-- Finite likelihood ratio for the same observation under two hypotheses. -/
def factor (p q : unitInterval) (support : 0 < q.val) : ℝ :=
  BayesFactor p.val q.val p.property.1 support

/-- The two rows of a binary stochastic kernel, indexed by the input reading. -/
structure Channel where
  onYes : unitInterval
  onNo : unitInterval

def Channel.transmit (k : Channel) (p : unitInterval) : unitInterval :=
  Set.Icc.convexComb k.onNo k.onYes p

/-- Signed difference between the rows. A negative value reverses the source contrast. -/
def Channel.slope (k : Channel) : ℝ := k.onYes.val - k.onNo.val

def Channel.faithful : Channel := ⟨1, 0⟩
def Channel.inverting : Channel := ⟨0, 1⟩
def Channel.constant (p : unitInterval) : Channel := ⟨p, p⟩

/-- A two-witness law within one hypothesis. The second witness can depend on the first. -/
structure WitnessLaw where
  first : unitInterval
  next : Channel

def bitMass (p : unitInterval) (b : Bool) : ℝ := if b then p.val else 1 - p.val

def WitnessLaw.cell (w : WitnessLaw) (i j : Bool) : ℝ :=
  bitMass w.first i * bitMass (if i then w.next.onYes else w.next.onNo) j

def WitnessLaw.second (w : WitnessLaw) : unitInterval := w.next.transmit w.first
def WitnessLaw.both (w : WitnessLaw) : unitInterval := w.first * w.next.onYes

/-- Independence requires factorization of the entire conditional table. -/
def WitnessLaw.Independent (w : WitnessLaw) : Prop :=
  ∀ i j, w.cell i j = bitMass w.first i * bitMass w.second j

/-- The four atoms form a probability law with the advertised marginals. -/
theorem WitnessLaw.table (w : WitnessLaw) :
    (∀ i j, 0 ≤ w.cell i j) ∧ (∀ i, w.cell i false + w.cell i true = bitMass w.first i) ∧
    (∀ j, w.cell false j + w.cell true j = bitMass w.second j) ∧
    w.cell false false + w.cell false true + w.cell true false + w.cell true true = 1 := by
  have nonneg (p : unitInterval) (b : Bool) : 0 ≤ bitMass p b := by
    cases b
    · exact sub_nonneg.mpr p.property.2
    · exact p.property.1
  refine ⟨fun i j => mul_nonneg (nonneg _ i) (nonneg _ j), ?_, ?_, ?_⟩
  · intro i
    cases i <;> simp [cell, bitMass] <;> ring
  · intro j
    cases j <;> simp [cell, bitMass, second, Channel.transmit]
    ring
  · simp [cell, bitMass]
    ring

/-- Each cell's departure from independence is the same signed covariance up to sign. -/
theorem WitnessLaw.cell_residual (w : WitnessLaw) (i j : Bool) :
    w.cell i j - bitMass w.first i * bitMass w.second j =
      (if i = j then 1 else -1) * (w.first.val * (1 - w.first.val) * w.next.slope) := by
  cases i <;> cases j <;> simp [cell, bitMass, second, Channel.transmit, Channel.slope] <;> ring

/-- With an interior first marginal, independence is equivalent to equal reporting rows. -/
theorem WitnessLaw.independent_iff (w : WitnessLaw) :
    w.Independent ↔ w.first.val = 0 ∨ w.first.val = 1 ∨ w.next.slope = 0 := by
  have iffZero : w.Independent ↔ w.first.val * (1 - w.first.val) * w.next.slope = 0 := by
    constructor
    · intro h
      simpa [h true true] using (w.cell_residual true true).symm
    · intro h i j
      apply sub_eq_zero.mp
      simp only [w.cell_residual, h, mul_zero]
  rw [iffZero]
  simp only [mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ)), or_assoc]

/-- The second factor uses the conditional row observed after the first affirmative report. -/
theorem sequential_factor (h r : WitnessLaw) (hr : 0 < r.first.val)
    (hy : 0 < r.next.onYes.val) :
    factor h.both r.both (mul_pos hr hy) =
      factor h.first r.first hr * factor h.next.onYes r.next.onYes hy := by
  change (_ * _) / (_ * _) = _ / _ * (_ / _)
  rw [mul_div_mul_comm]

/-- Independence under both hypotheses licenses multiplying the two marginal factors. -/
theorem independent_factor (h r : WitnessLaw) (hi : h.Independent) (ri : r.Independent)
    (support : 0 < r.both.val) :
    factor h.both r.both support = h.first.val / r.first.val * (h.second.val / r.second.val) := by
  have joint (w : WitnessLaw) (ind : w.Independent) :
      w.both.val = w.first.val * w.second.val := ind true true
  rw [factor, BayesFactor, joint h hi, joint r ri, mul_div_mul_comm]

/-- Exact test even for dependent witnesses. Once the first event has positive mass under
both hypotheses, the naive product works precisely when the two conditional corrections cancel. -/
theorem marginal_product_exact_iff (h r : WitnessLaw) (support : 0 < r.both.val) :
    factor h.both r.both support = h.first.val / r.first.val * (h.second.val / r.second.val) ↔
      h.first.val = 0 ∨ h.next.onYes.val * r.second.val = r.next.onYes.val * h.second.val := by
  change 0 < r.first.val * r.next.onYes.val at support
  have rfirst := pos_of_mul_pos_left support r.next.onYes.property.1
  have rsecond : 0 < r.second.val :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr r.first.property.2) r.next.onNo.property.1)
      support
  change (_ * _) / (_ * _) = _ / _ * (_ / _) ↔ _
  rw [← mul_div_mul_comm, div_eq_div_iff support.ne' (mul_pos rfirst rsecond).ne']
  calc
    _ ↔ (h.first.val * (h.next.onYes.val * r.second.val - r.next.onYes.val * h.second.val)) *
        r.first.val = 0 := by constructor <;> intro he <;> linear_combination he
    _ ↔ _ := by simp [mul_eq_zero, sub_eq_zero, rfirst.ne']

local notation "quarter" => (⟨1 / 4, by norm_num⟩ : unitInterval)
local notation "threeQuarters" => (⟨3 / 4, by norm_num⟩ : unitInterval)

/-- The marginals are fixed at 3/4 versus 1/4 for each witness. Independent, copied and
mixed mechanisms give four different joint factors. A further dependent rival also gives
the marginal product, witnessing cancellation with a nonneutral factor. -/
theorem fixed_marginals_four_factors :
    ∃ hi hc ri rc rd : WitnessLaw,
      hi.first = hc.first ∧ hi.second = hc.second ∧ ri.first = rc.first ∧ ri.second = rc.second ∧
      hi.first.val = 3/4 ∧ hi.second.val = 3/4 ∧ ri.first.val = 1/4 ∧ ri.second.val = 1/4 ∧
      hi.Independent ∧ ¬ hc.Independent ∧ ri.Independent ∧ ¬ rc.Independent ∧
      rd.first = ri.first ∧ rd.second = ri.second ∧ ¬ rd.Independent ∧
      ∃ (si : 0 < ri.both.val) (sc : 0 < rc.both.val) (sd : 0 < rd.both.val),
        factor hi.both ri.both si = 9 ∧ factor hc.both rc.both sc = 3 ∧
        factor hi.both rc.both sc = 9/4 ∧ factor hc.both ri.both si = 12 ∧
        factor hc.both rd.both sd = 9 := by
  refine ⟨⟨threeQuarters, .constant threeQuarters⟩, ⟨threeQuarters, .faithful⟩,
    ⟨quarter, .constant quarter⟩, ⟨quarter, .faithful⟩,
    ⟨quarter, ⟨⟨1/3, by norm_num⟩, ⟨2/9, by norm_num⟩⟩⟩, ?_⟩
  norm_num [WitnessLaw.independent_iff, WitnessLaw.second, WitnessLaw.both, Channel.transmit,
    Channel.constant, Channel.faithful, Channel.slope, Subtype.ext_iff, factor, BayesFactor,
    Set.Icc.coe_mul]

/-! ## Descendants of one hidden source -/

/-- The event that two descendants both affirm, conditional on each source state.
The product in each row encodes independence of the descendant noises given that state. -/
def Channel.fork (k l : Channel) : Channel :=
  ⟨k.onYes * l.onYes, k.onNo * l.onNo⟩

/-- Mixing over an unobserved source induces covariance with an exact sign and magnitude. -/
theorem fork_covariance (k l : Channel) (p : unitInterval) :
    ((k.fork l).transmit p).val - (k.transmit p).val * (l.transmit p).val =
      p.val * (1 - p.val) * k.slope * l.slope := by
  simp only [Channel.fork, Channel.transmit, Channel.slope, Set.Icc.coe_convexComb, Set.Icc.coe_mul]
  ring

theorem fork_factorizes_iff (k l : Channel) (p : unitInterval) :
    ((k.fork l).transmit p).val = (k.transmit p).val * (l.transmit p).val ↔
      p.val = 0 ∨ p.val = 1 ∨ k.slope = 0 ∨ l.slope = 0 := by
  rw [← sub_eq_zero, fork_covariance]
  simp only [mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ)), or_assoc]

/-- Conditionally independent descendants can exhibit either sign of marginal association. -/
theorem fork_opposite_associations :
    ∃ (p : unitInterval) (k l : Channel), 0 < p.val ∧ p.val < 1 ∧
      ((k.fork k).transmit p).val - (k.transmit p).val ^ 2 = 3/64 ∧
      ((k.fork l).transmit p).val - (k.transmit p).val * (l.transmit p).val = -(3/64) := by
  refine ⟨quarter, ⟨threeQuarters, quarter⟩, ⟨quarter, threeQuarters⟩, ?_⟩
  norm_num [pow_two, fork_covariance, Channel.slope]

/-- Exact loss of affirmative-source weight after a hypothesis-invariant readout.
The readout can itself be a joint pattern from a whole descendant network. -/
theorem readout_factor_gap (k : Channel) (h r : unitInterval) (hr : 0 < r.val)
    (seen : 0 < (k.transmit r).val) :
    factor h r hr - factor (k.transmit h) (k.transmit r) seen =
      (h.val - r.val) * k.onNo.val / (r.val * (k.transmit r).val) := by
  unfold factor BayesFactor
  field_simp [hr.ne', seen.ne']
  simp only [Channel.transmit, Set.Icc.coe_convexComb]
  ring

/-- For an informative affirmative source, its factor bounds every common readout.
Equality holds exactly when the same observation is impossible from a negative source. -/
theorem readout_ceiling (k : Channel) (h r : unitInterval) (hr : 0 < r.val) (lead : r.val < h.val)
    (seen : 0 < (k.transmit r).val) :
    factor (k.transmit h) (k.transmit r) seen ≤ factor h r hr ∧
    (factor (k.transmit h) (k.transmit r) seen = factor h r hr ↔ k.onNo.val = 0) := by
  have gap := readout_factor_gap k h r hr seen
  have denom := mul_pos hr seen
  have diff := sub_pos.mpr lead
  constructor
  · exact sub_nonneg.mp (gap ▸ div_nonneg (mul_nonneg diff.le k.onNo.property.1) denom.le)
  · rw [eq_comm, ← sub_eq_zero, gap, div_eq_zero_iff, mul_eq_zero]
    simp [diff.ne', denom.ne']

/-- If the mechanism knows the hypothesis, even identical source rates can yield factor nine. -/
theorem hypothesis_sensitive_readout :
    ∃ (p : unitInterval) (k l : Channel) (hp : 0 < p.val) (hl : 0 < (l.transmit p).val),
      factor p p hp = 1 ∧ factor (k.transmit p) (l.transmit p) hl = 9 := by
  refine ⟨quarter, .constant ⟨9/10, by norm_num⟩, .constant ⟨1/10, by norm_num⟩,
    by norm_num, ?_, ?_⟩ <;> norm_num [Channel.constant, Channel.transmit, factor, BayesFactor]

/-- A second noisy reading of a hidden exemplar adds evidence. The correct joint factor
lies strictly between the single reading and two independent marginal updates. -/
theorem noisy_shared_source_factors :
    ∃ (h r : unitInterval) (k : Channel) (hr : 0 < r.val)
      (s₁ : 0 < (k.transmit r).val) (s₂ : 0 < ((k.fork k).transmit r).val),
      factor (k.transmit h) (k.transmit r) s₁ = 5/3 ∧
      factor ((k.fork k).transmit h) ((k.fork k).transmit r) s₂ = 7/3 ∧ factor h r hr = 3 := by
  refine ⟨threeQuarters, quarter, ⟨threeQuarters, quarter⟩, by norm_num, ?_, ?_, ?_⟩ <;>
    norm_num [Channel.transmit, Channel.fork, Set.Icc.coe_mul, factor, BayesFactor]

/-! ## Textual transmission -/

/-- Apply a list of copying channels from the earliest link to the latest. -/
def transmitChain (links : List Channel) (p : unitInterval) : unitInterval :=
  links.foldl (fun state k => k.transmit state) p

theorem Channel.transmit_sub (k : Channel) (p q : unitInterval) :
    (k.transmit p).val - (k.transmit q).val = k.slope * (p.val - q.val) := by
  simp only [transmit, slope, Set.Icc.coe_convexComb]
  ring

theorem Channel.abs_slope_le_one (k : Channel) : |k.slope| ≤ 1 := by
  apply abs_le.mpr
  unfold slope
  constructor <;> linarith [k.onYes.property.1, k.onYes.property.2, k.onNo.property.1,
    k.onNo.property.2]

/-- These are the only channels that preserve the full magnitude of a nonzero contrast. -/
theorem Channel.abs_slope_eq_one_iff (k : Channel) :
    |k.slope| = 1 ↔ k = .faithful ∨ k = .inverting := by
  rcases k with ⟨a, b⟩
  constructor
  · intro h
    change |a.val - b.val| = 1 at h
    rcases le_total b.val a.val with hab | hab
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h
      left
      have ha : a = 1 := Subtype.ext (show a.val = 1 by linarith [a.property.2, b.property.1])
      have hb : b = 0 := Subtype.ext (show b.val = 0 by linarith [a.property.2, b.property.1])
      rw [ha, hb]
      rfl
    · rw [abs_of_nonpos (sub_nonpos.mpr hab)] at h
      right
      have ha : a = 0 := Subtype.ext (show a.val = 0 by linarith [a.property.1, b.property.2])
      have hb : b = 1 := Subtype.ext (show b.val = 1 by linarith [a.property.1, b.property.2])
      rw [ha, hb]
      rfl
  · rintro (h | h) <;> rw [h] <;> norm_num [slope, faithful, inverting]

/-- Exact signed contrast after any finite, heterogeneous sequence of transmissions. -/
theorem chain_contrast (links : List Channel) (p q : unitInterval) :
    (transmitChain links p).val - (transmitChain links q).val =
      (links.map Channel.slope).prod * (p.val - q.val) := by
  induction links generalizing p q with
  | nil => simp [transmitChain]
  | cons k ks ih =>
    change (transmitChain ks (k.transmit p)).val - (transmitChain ks (k.transmit q)).val = _
    rw [ih, k.transmit_sub]
    simp only [List.map_cons, List.prod_cons]
    ring

/-- An entire chain erases a contrast exactly at a zero-slope link or an initial tie. -/
theorem chain_erases_iff (links : List Channel) (p q : unitInterval) :
    transmitChain links p = transmitChain links q ↔ p = q ∨ ∃ k ∈ links, k.slope = 0 := by
  rw [Subtype.ext_iff, ← sub_eq_zero, chain_contrast, mul_eq_zero, List.prod_eq_zero_iff,
    List.mem_map, sub_eq_zero, Subtype.ext_iff (a1 := p) (a2 := q), or_comm]

/-- Repetition of one channel has an exact geometric decay rate. -/
theorem repeated_contrast (k : Channel) (n : ℕ) (p q : unitInterval) :
    |(transmitChain (List.replicate n k) p).val - (transmitChain (List.replicate n k) q).val| =
      |k.slope| ^ n * |p.val - q.val| := by
  rw [chain_contrast, abs_mul]
  simp [abs_pow]

theorem contrast_tendsto_zero (k : Channel) (hk : |k.slope| < 1) (p q : unitInterval) :
    Tendsto (fun n => |(transmitChain (List.replicate n k) p).val -
      (transmitChain (List.replicate n k) q).val|) atTop (𝓝 0) := by
  simp only [repeated_contrast]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hk).mul_const |p.val - q.val|

/-- A repeated channel forgets exactly the contrasts classified by this disjunction. -/
theorem contrast_tendsto_zero_iff (k : Channel) (p q : unitInterval) :
    Tendsto (fun n => |(transmitChain (List.replicate n k) p).val -
      (transmitChain (List.replicate n k) q).val|) atTop (𝓝 0) ↔ p = q ∨ |k.slope| < 1 := by
  constructor
  · intro ht
    by_cases hs : |k.slope| < 1
    · exact Or.inr hs
    · have hu := le_antisymm k.abs_slope_le_one (le_of_not_gt hs)
      simp only [repeated_contrast, hu, one_pow, one_mul] at ht
      have hz : |p.val - q.val| = 0 := tendsto_nhds_unique tendsto_const_nhds ht
      exact Or.inl (Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp hz)))
  · rintro (rfl | hs)
    · simp
    · exact contrast_tendsto_zero k hs p q

/-- Strict attenuation, one-step erasure, and deterministic reversal on the same two inputs. -/
theorem transmission_regimes (n : ℕ) :
    ∃ k : Channel,
      |(transmitChain (List.replicate n k) 1).val - (transmitChain (List.replicate n k) 0).val| =
        (1/2 : ℝ)^n ∧
      ((Channel.constant quarter).transmit 1).val = ((Channel.constant quarter).transmit 0).val ∧
      (Channel.inverting.transmit 1).val - (Channel.inverting.transmit 0).val = -1 ∧
      (Channel.faithful.transmit 1).val - (Channel.faithful.transmit 0).val = 1 := by
  refine ⟨⟨threeQuarters, quarter⟩, ?_⟩
  norm_num [repeated_contrast, Channel.slope, Channel.transmit, Channel.constant,
    Channel.inverting, Channel.faithful]

/-! ## Selective disclosure of an embarrassing detail -/

/-- Under one hypothesis, an occasion for reporting arises with probability
`opportunity`. Given that occasion, the awkward detail is withheld with probability
`suppression`. These parameters may differ under authenticity and fabrication. -/
structure Disclosure where
  opportunity : unitInterval
  suppression : unitInterval

def Disclosure.printed (d : Disclosure) : unitInterval :=
  d.opportunity * unitInterval.symm d.suppression

/-- Total probability of finding the detail in print under complementary hypotheses. -/
def publicationMass (prior : unitInterval) (h r : Disclosure) : ℝ :=
  prior.val * h.printed.val + (1 - prior.val) * r.printed.val

/-- Probability of authenticity conditional on the detail actually appearing. -/
def publicationPosterior (prior : unitInterval) (h r : Disclosure)
    (observable : 0 < publicationMass prior h r) : unitInterval :=
  ⟨prior.val * h.printed.val / publicationMass prior h r,
    div_nonneg (mul_nonneg prior.property.1 h.printed.property.1) observable.le,
    (div_le_one observable).2 (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr prior.property.2) r.printed.property.1))⟩

theorem Disclosure.printed_pos_iff (d : Disclosure) :
    0 < d.printed.val ↔ 0 < d.opportunity.val ∧ d.suppression.val < 1 := by
  change 0 < d.opportunity.val * (1 - d.suppression.val) ↔ _
  simp [mul_pos_iff, not_lt.mpr d.opportunity.property.1, sub_pos]

/-- There is an observation to condition on exactly when some hypothesis has prior mass,
a reporting opportunity and a possibility of surviving suppression. -/
theorem publication_possible_iff (prior : unitInterval) (h r : Disclosure) :
    0 < publicationMass prior h r ↔
      (0 < prior.val ∧ 0 < h.opportunity.val ∧ h.suppression.val < 1) ∨
      (prior.val < 1 ∧ 0 < r.opportunity.val ∧ r.suppression.val < 1) := by
  have leftNonneg := mul_nonneg prior.property.1 h.printed.property.1
  have rightNonneg := mul_nonneg (sub_nonneg.mpr prior.property.2) r.printed.property.1
  have splitMass : 0 < publicationMass prior h r ↔ 0 < prior.val * h.printed.val ∨
      0 < (1 - prior.val) * r.printed.val := by
    unfold publicationMass
    constructor
    · intro mass
      by_contra! both
      linarith
    · rintro (pos | pos) <;> linarith
  rw [splitMass]
  simp only [mul_pos_iff, not_lt.mpr prior.property.1, not_lt.mpr (sub_nonneg.mpr prior.property.2),
    false_and, or_false, sub_pos, Disclosure.printed_pos_iff]

/-- Increment in the account's factor from finding the awkward detail in it. -/
theorem disclosure_factor_gap (h r : Disclosure) (seen : 0 < r.printed.val) :
    factor h.printed r.printed seen -
      factor h.opportunity r.opportunity ((r.printed_pos_iff.mp seen).1) =
      h.opportunity.val * (r.suppression.val - h.suppression.val) / r.printed.val := by
  obtain ⟨hr, hs⟩ := r.printed_pos_iff.mp seen
  change (_ * (1 - _)) / (_ * (1 - _)) - _ / _ = _ / (_ * (1 - _))
  field_simp [hr.ne', (sub_pos.mpr hs).ne']
  ring

/-- Even a strongly suppressed detail helps relative to a bare account precisely when
fabrications suppress it more often and an authentic account can arise. -/
theorem embarrassment_gain_iff (h r : Disclosure) (seen : 0 < r.printed.val) :
    factor h.opportunity r.opportunity ((r.printed_pos_iff.mp seen).1) <
      factor h.printed r.printed seen ↔
      0 < h.opportunity.val ∧ h.suppression.val < r.suppression.val := by
  rw [← sub_pos, disclosure_factor_gap h r seen, div_pos_iff_of_pos_right seen]
  simp [mul_pos_iff, not_lt.mpr h.opportunity.property.1, sub_pos]

/-- Strict posterior gain requires an interior prior and suppression losses that outweigh
the baseline deficit in opportunities. The equivalence includes both dogmatic priors. -/
theorem embarrassing_detail_favors_iff (prior : unitInterval) (h r : Disclosure)
    (observable : 0 < publicationMass prior h r) :
    prior.val < (publicationPosterior prior h r observable).val ↔
      0 < prior.val ∧ prior.val < 1 ∧
      r.opportunity.val - h.opportunity.val <
        r.opportunity.val * r.suppression.val - h.opportunity.val * h.suppression.val := by
  have interior (hp : 0 < prior.val) (hq : prior.val < 1) :
      prior.val < (publicationPosterior prior h r observable).val ↔
      r.opportunity.val - h.opportunity.val <
        r.opportunity.val * r.suppression.val - h.opportunity.val * h.suppression.val := by
    change prior.val < _ / (_ + _) ↔ _
    rw [viability_evidence_favors_iff prior h.printed r.printed hp hq observable]
    change _ * (1 - _) < _ * (1 - _) ↔ _
    constructor <;> intro inequality <;> linarith only [inequality]
  constructor
  · intro gain
    have hp : 0 < prior.val := by
      by_contra! hzero
      have hz := le_antisymm hzero prior.property.1
      simp [publicationPosterior, hz] at gain
    have hq := gain.trans_le (publicationPosterior prior h r observable).property.2
    exact ⟨hp, hq, (interior hp hq).mp gain⟩
  · rintro ⟨hp, hq, balance⟩
    exact (interior hp hq).mpr balance

/-- With equal opportunities, the same awkward detail can favor either hypothesis or neither.
A genuine relative gain can also leave the complete observation favoring fabrication. -/
theorem disclosure_countermodels :
    ∃ (a b rare : Disclosure) (sa : 0 < a.printed.val) (sb : 0 < b.printed.val),
      a.opportunity = b.opportunity ∧ a.suppression.val < b.suppression.val ∧
      factor a.printed b.printed sb = 3 ∧ factor b.printed a.printed sa = 1/3 ∧
      factor a.printed a.printed sa = 1 ∧ rare.suppression = a.suppression ∧
      factor rare.opportunity b.opportunity ((b.printed_pos_iff.mp sb).1) = 1/6 ∧
      factor rare.printed b.printed sb = 1/2 := by
  refine ⟨⟨threeQuarters, quarter⟩, ⟨threeQuarters, threeQuarters⟩,
    ⟨⟨1/8, by norm_num⟩, quarter⟩, ?_, ?_, ?_⟩ <;>
    norm_num [Disclosure.printed, Set.Icc.coe_mul, factor, BayesFactor]

/-! ## Certified archival copies of an observed source -/

section Archive

variable {Ω I Site : Type*} [DecidableEq Site]

/-- Each manuscript has its own delivery trace in each possible world. Intermediate
stores may differ across traces. A path certifies that the delivered reading was copied. -/
structure CopyArchive (G : RankedDAG Site) (root : Site) (initial : Ω → Site → Bool)
    (site : I → Site) where
  finalStore : Ω → I → Site → Bool
  delivery : ∀ ω i, DataLineage.Propagation G root (initial ω) (site i) (finalStore ω i)

variable {G : RankedDAG Site} {root : Site} {initial : Ω → Site → Bool} {site : I → Site}

/-- Realizing deliveries requires exactly the indicated paths whenever there is a world
in which to execute them. This also classifies empty world spaces and empty archives. -/
theorem copyArchive_exists_iff :
    Nonempty (CopyArchive G root initial site) ↔ (Nonempty Ω → ∀ i, G.Reach root (site i)) := by
  classical
  constructor
  · rintro ⟨a⟩ ⟨ω⟩ i
    exact (a.delivery ω i).reachable
  · intro paths
    have delivered (ω : Ω) (i : I) :=
      (DataLineage.propagation_iff_reachable G (initial ω) root (site i)).2 (paths ⟨ω⟩ i)
    exact ⟨⟨fun ω i => (delivered ω i).choose, fun ω i => (delivered ω i).choose_spec⟩⟩

def sourceEvent (root : Site) (initial : Ω → Site → Bool) : Set Ω := {ω | initial ω root = true}

/-- The archival observation that every listed manuscript affirms. -/
def CopyArchive.event (a : CopyArchive G root initial site) : Set Ω :=
  {ω | ∀ i, a.finalStore ω i (site i) = true}

/-- An empty archive is certain. Any nonempty archive recovers exactly the source event. -/
theorem CopyArchive.mem_event_iff (a : CopyArchive G root initial site) (ω : Ω) :
    ω ∈ a.event ↔ (Nonempty I → ω ∈ sourceEvent root initial) := by
  constructor
  · intro agrees ⟨i⟩
    exact (a.delivery ω i).value_at_last.symm.trans (agrees i)
  · intro reading i
    exact (a.delivery ω i).value_at_last.trans (reading ⟨i⟩)

theorem CopyArchive.event_eq_source [Nonempty I] (a : CopyArchive G root initial site) :
    a.event = sourceEvent root initial := by
  ext ω
  simpa using a.mem_event_iff ω

/-- For any finite underlying measure, the archive's conditional likelihood ratio after
the source has been observed contributes exactly one to every supported odds history. -/
theorem CopyArchive.posterior_after_source [Nonempty I] [MeasurableSpace Ω]
    (a : CopyArchive G root initial site) (μ : Measure Ω) [IsFiniteMeasure μ]
    (H R : Set Ω) (hS : MeasurableSet (sourceEvent root initial))
    (hsH : μ (H ∩ sourceEvent root initial) ≠ 0) (hsR : μ (R ∩ sourceEvent root initial) ≠ 0)
    (prior : PositiveOdds) (earlier : List ℝ) :
    μ[a.event | H ∩ sourceEvent root initial] = 1 ∧
    μ[a.event | R ∩ sourceEvent root initial] = 1 ∧
    PosteriorOdds prior.val (earlier ++ [(μ[a.event | H ∩ sourceEvent root initial]).toReal /
      (μ[a.event | R ∩ sourceEvent root initial]).toReal]) = PosteriorOdds prior.val earlier := by
  rw [a.event_eq_source]
  exact ⟨cond_evidence_given_inter μ hS hsH, cond_evidence_given_inter μ hS hsR,
    posteriorOdds_repeat μ prior.val earlier hS hsH hsR⟩

end Archive

/-- A source with distinct direct manuscript sites. -/
def manuscriptFork (I : Type*) : RankedDAG (Option I) where
  edges s t := s = none ∧ t.isSome = true
  rank s := s.isSome.toNat
  rank_lt := by
    rintro _ t ⟨rfl, ht⟩
    rw [ht]
    exact Nat.zero_lt_one

/-- Both distinct descendants can receive the same nonconstant reading. Graph ancestry alone
allows an undelivered manuscript to carry exactly the opposite reading in every world. -/
theorem two_manuscript_archive :
    ∃ (initial : Bool → Option Bool → Bool)
      (a : CopyArchive (manuscriptFork Bool) none initial (fun i : Bool => some i)),
      a.event = {true} ∧ sourceEvent (some false) initial = {false} ∧
      (manuscriptFork Bool).Pos none (some false) ∧ (manuscriptFork Bool).Pos none (some true) := by
  let initial (ω : Bool) (s : Option Bool) := if s.isNone then ω else !ω
  have edge (i : Bool) : (manuscriptFork Bool).edges none (some i) := ⟨rfl, rfl⟩
  obtain ⟨a⟩ := (copyArchive_exists_iff (initial := initial) (site := some)
    (G := manuscriptFork Bool) (root := none)).2 (fun _ i => .single (edge i))
  refine ⟨initial, a, ?_, ?_, .single (edge false), .single (edge true)⟩
  · rw [a.event_eq_source]
    rfl
  · ext ω
    cases ω <;> simp [initial, sourceEvent]

/-- Eight equally weighted worlds realize a nontrivial supported update. The odds from the
two certified copies are 3:1 from a 1:1 prior. Leaving the archive empty recovers all worlds. -/
theorem supported_archive_odds :
    let μ : Measure (Fin 8) := Measure.count
    ∃ (initial : Fin 8 → Option Bool → Bool)
      (a : CopyArchive (manuscriptFork Bool) none initial (fun i : Bool => some i))
      (empty : CopyArchive (manuscriptFork Bool) none initial (fun i : Empty => i.elim))
      (H R : Set (Fin 8)), R = Hᶜ ∧ μ H = 4 ∧ μ R = 4 ∧
      μ (H ∩ a.event) = 3 ∧ μ (R ∩ a.event) = 1 ∧ μ[H | a.event] = 3/4 ∧ empty.event = Set.univ := by
  let H : Finset (Fin 8) := {0, 1, 2, 3}
  let R : Finset (Fin 8) := {4, 5, 6, 7}
  let E : Finset (Fin 8) := {0, 1, 2, 4}
  let initial (ω : Fin 8) (s : Option Bool) := s.isNone && decide (ω ∈ E)
  obtain ⟨a⟩ := (copyArchive_exists_iff (initial := initial) (site := some)
    (G := manuscriptFork Bool) (root := none)).2 (fun _ _ => .single ⟨rfl, rfl⟩)
  let empty : CopyArchive (manuscriptFork Bool) none initial (fun i : Empty => i.elim) :=
    ⟨fun _ i => i.elim, fun _ i => i.elim⟩
  have eventEq : a.event = (E : Set (Fin 8)) := by
    rw [a.event_eq_source]
    ext ω
    simp [sourceEvent, initial]
  have count (s : Finset (Fin 8)) (n : ℕ) (card : s.card = n) :
      Measure.count (s : Set (Fin 8)) = n := by rw [Measure.count_apply_finset, card]
  have hH := count H 4 (by decide)
  have hR := count R 4 (by decide)
  have hE := count E 4 (by decide)
  have hHE : Measure.count ((H : Set (Fin 8)) ∩ E) = 3 := by
    rw [← Finset.coe_inter]
    exact count (H ∩ E) 3 (by decide)
  have hRE : Measure.count ((R : Set (Fin 8)) ∩ E) = 1 := by
    rw [← Finset.coe_inter]
    exact count (R ∩ E) 1 (by decide)
  refine ⟨initial, a, empty, H, R, ?_, hH, hR, eventEq ▸ hHE, eventEq ▸ hRE, ?_, ?_⟩
  · ext ω
    change (ω ∈ R) ↔ ¬ω ∈ H
    revert ω
    decide
  · rw [eventEq, cond_apply' H.measurableSet, Set.inter_comm, hHE, hE]
    rw [div_eq_mul_inv, mul_comm]
    rfl
  · ext ω
    simp [empty.mem_event_iff]

end

end DDF.Extensions.HistoricalTestimonyAndChainOfWitness
