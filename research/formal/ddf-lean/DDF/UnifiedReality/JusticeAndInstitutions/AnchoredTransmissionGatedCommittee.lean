import DDF.Foundations.FrechetCouplingAndCommonShock
import DDF.Foundations.DiscreteAffineDynamics
import DDF.Extensions.HistoricalTestimonyAndChainOfWitness
import DDF.FrontierDiscovery.TopologicalSegregationAndIteratedLearningBottleneck
import DDF.MindAndLanguage.DeceptionPropagandaAndSelfDeception
import DDF.Epistemics.PopperFalsificationAndDuhemQuine
import DDF.FrontierDiscovery.NormalizationOfDevianceAndDiscursiveDilemma
import DDF.Epistemics.TestimonyTrustAndSocialEpistemology
import DDF.FrontierDiscovery.FiniteVocabularyCompressionAndFramingReversal
import DDF.DeepReality.MontagueCompositionalLinguistics
import DDF.Reality.TypedBridgeConstitution
import Lean.Util.CollectAxioms

/-! Corroboration, transmission depth, and the distance a voting committee
allows a tradition to drift from its deposit. -/

namespace DDF.UnifiedReality.JusticeAndInstitutions.AnchoredTransmissionGatedCommittee

open DDF.Foundations.FrechetCouplingAndCommonShock
open DDF.Foundations.DiscreteAffineDynamics
open DDF.Extensions.HistoricalTestimonyAndChainOfWitness
open DDF.FrontierDiscovery.TopologicalSegregationAndIteratedLearningBottleneck
open DDF.MindAndLanguage.DeceptionPropagandaAndSelfDeception (gain)
open DDF.Epistemics.PopperFalsificationAndDuhemQuine
open DDF.FrontierDiscovery.NormalizationOfDevianceAndDiscursiveDilemma
open DDF.Epistemics.TestimonyTrustAndSocialEpistemology
open DDF.FrontierDiscovery.FiniteVocabularyCompressionAndFramingReversal
open DDF.DeepReality.MontagueCompositionalLinguistics
open DDF.Reality.TypedBridgeConstitution
open Filter
open scoped Topology

noncomputable section

theorem concordance_evidence_ceiling {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {c t f : K} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hf0 : 0 < f) {n : ℕ} (hn : 1 ≤ n) :
    correlatedFailureRisk c t n / correlatedFailureRisk c f n ≤ t / (c * f) := by
  have hp : t ^ n ≤ t := by
    simpa using pow_le_pow_of_le_one ht0 ht1 hn
  have num : correlatedFailureRisk c t n ≤ t := by
    unfold correlatedFailureRisk
    nlinarith only [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hc1)]
  calc
    _ ≤ t / correlatedFailureRisk c f n :=
      div_le_div_of_nonneg_right num (correlatedFailureRisk_pos hc0.le hc1 hf0 n).le
    _ ≤ _ := div_le_div_of_nonneg_left ht0 (mul_pos hc0 hf0)
      (correlatedFailureRisk_floor hc1 hf0 n).1

/-- Corroboration beyond one witness contributes at most the negative binary
logarithm of the shared-source weight. -/
theorem concordance_bonus_bits {c t f : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hf0 : 0 < f) {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (correlatedFailureRisk c t n / correlatedFailureRisk c f n) -
      Real.logb 2 (t / f) ≤ Real.logb 2 (1 / c) := by
  have bound := concordance_evidence_ceiling hc0 hc1 ht0.le ht1 hf0 hn
  have pos := div_pos (correlatedFailureRisk_pos hc0.le hc1 ht0 n)
    (correlatedFailureRisk_pos hc0.le hc1 hf0 n)
  have bits := Real.logb_le_logb_of_le (b := 2) (by norm_num) pos bound
  rw [show t / (c * f) = t / f * (1 / c) by ring,
    Real.logb_mul (div_pos ht0 hf0).ne' (one_div_pos.mpr hc0).ne'] at bits
  linarith

theorem concordant_archive_cannot_move_skeptic {c t f o : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hf0 : 0 < f) (ho : 0 ≤ o) (hskeptic : o * t < c * f)
    {n : ℕ} (hn : 1 ≤ n) :
    o * (correlatedFailureRisk c t n / correlatedFailureRisk c f n) < 1 := by
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (concordance_evidence_ceiling hc0 hc1 ht0 ht1 hf0 hn) ho)
  rwa [← mul_div_assoc, div_lt_one (mul_pos hc0 hf0)]

theorem transmit_iterate_val (k : Channel) (p : unitInterval) (t : ℕ) :
    ((k.transmit)^[t] p).val = affineIter k.slope k.onNo.val p.val t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Channel.transmit, Set.Icc.coe_convexComb,
      ih, affineIter_succ, Channel.slope]
    ring

theorem transmitted_contrast (k : Channel) (h r : unitInterval) (t : ℕ) :
    ((k.transmit)^[t] h).val - ((k.transmit)^[t] r).val = k.slope ^ t * (h.val - r.val) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', k.transmit_sub, ih, pow_succ]
    ring

theorem anchored_contrast {α β : ℝ} (hsum : α + β ≠ 0) (prior h r : ℝ) (t : ℕ) :
    anchoredChain α β prior h t - anchoredChain α β prior r t =
      (β / (α + β) + α / (α + β) * (1 - α - β) ^ t) * (h - r) := by
  simp only [anchoredChain_closed_form hsum, anchoredFixedPoint]
  field_simp
  ring

/-- An anchor preserves a fixed fraction of the original contrast at every depth. -/
theorem anchored_contrast_floor {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hsum : α + β ≤ 1) (prior h r : ℝ) (t : ℕ) :
    β / (α + β) * |h - r| ≤ |anchoredChain α β prior h t - anchoredChain α β prior r t| := by
  have pos := add_pos_of_nonneg_of_pos hα hβ
  have residual := mul_nonneg (div_nonneg hα pos.le)
    (pow_nonneg (show 0 ≤ 1 - α - β by linarith) t)
  rw [anchored_contrast pos.ne', abs_mul, abs_of_nonneg (add_nonneg (div_nonneg hβ.le pos.le) residual)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right residual) (abs_nonneg _)

theorem independent_lines_needed_grow_geometrically {ρ δ L : ℝ} (hρ : 0 < ρ)
    (hδ : 0 < δ) (hL : 1 < L) (t n : ℕ) (h : L ≤ (1 + ρ ^ t * δ) ^ n) :
    Real.log L / (δ * ρ ^ t) ≤ n := by
  have lower := Real.log_le_log (zero_lt_one.trans hL) h
  rw [Real.log_pow] at lower
  have upper := Real.log_le_sub_one_of_pos (show 0 < 1 + ρ ^ t * δ by positivity)
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [lower, mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]

/-- Reaching target factor `L` from `n` independent depth-`t` copies of channel `k`
requires line count bounded below by the reciprocal of the surviving transmitted contrast. -/
theorem channel_lines_needed_grow_geometrically (k : Channel) {h r : unitInterval} {L : ℝ}
    (hslope : 0 < k.slope) (hcontrast : r.val < h.val) (hL : 1 < L) (t n : ℕ)
    (hreach : L ≤ (1 + (((k.transmit)^[t] h).val - ((k.transmit)^[t] r).val)) ^ n) :
    Real.log L / ((h.val - r.val) * k.slope ^ t) ≤ n := by
  rw [transmitted_contrast k h r t] at hreach
  exact independent_lines_needed_grow_geometrically hslope (sub_pos.mpr hcontrast) hL t n hreach

theorem verification_immunizes_every_segregation_level_iff
    {d q_plus q_minus c p : ℝ} (hd : 0 < d) (hqm : 0 ≤ q_minus) (hqp : q_minus < q_plus)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ h : ℝ, -1 ≤ h → h ≤ 1 → ∃ K : ℕ, ∀ k ≥ K,
      dominantEigenvalue d h q_plus q_minus * correlatedFailureRisk c p k < 1) ↔
      d * q_plus * (c * p) < 1 := by
  have hprod := mul_pos hd (hqm.trans_lt hqp)
  constructor
  · intro hall
    obtain ⟨K, hK⟩ := hall 1 (by norm_num) le_rfl
    have h := hK K le_rfl
    rw [dominantEigenvalue_at_one hd hqp] at h
    exact (mul_le_mul_of_nonneg_left (correlatedFailureRisk_floor hc1 hp0 K).1 hprod.le).trans_lt h
  · intro hfloor h hlo hhi
    have bound : dominantEigenvalue d h q_plus q_minus ≤ d * q_plus := by
      rw [← dominantEigenvalue_at_one hd hqp]
      rcases hhi.eq_or_lt with rfl | hlt
      · rfl
      · exact (dominantEigenvalue_strictMono_in_h hd hqm hqp hlo hlt).le
    have limit := (correlatedFailureRisk_tendsto (c := c) hp0.le hp1).const_mul (d * q_plus)
    obtain ⟨K, hK⟩ := eventually_atTop.1 (limit.eventually_lt_const hfloor)
    exact ⟨K, fun k hk => (mul_le_mul_of_nonneg_right bound
      (correlatedFailureRisk_pos hc0 hc1 hp0 k).le).trans_lt (hK k hk)⟩

theorem independent_lines_needed_to_reverse_drift {m s w₁ : ℝ} (hw : 0 < w₁) (b : ℕ) :
    gain m s (b * w₁) < 0 ↔ (m - s) / w₁ < b := by
  rw [gain, div_lt_iff₀ hw]
  constructor <;> intro h <;> linarith

theorem failed_test_ballot {H A O : Prop} [Decidable H] [Decidable A]
    (test : FailedTest H A O) : (decide H && decide A) = false := by
  by_cases h : H
  · simp [h, (joint_refutation test).2.2 h]
  · simp [h]

theorem refutation_respecting_majority_consistent {n : ℕ} (profile : Fin n → Ballot)
    (hcons : ∀ i, ConsistentBallot (profile i)) (href : ∀ i, (profile i).2.2 = false) :
    ConsistentBallot (propMajority profile) ∧ ¬ (majP profile = true ∧ majQ profile = true) := by
  let P := Finset.univ.filter fun i => (profile i).1 = true
  let Q := Finset.univ.filter fun i => (profile i).2.1 = true
  have separate : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have both := (hcons i).symm.trans (href i)
    simp [((Finset.mem_filter.mp hi).2), ((Finset.mem_filter.mp hj).2)] at both
  have count : P.card + Q.card ≤ n := by
    rw [← Finset.card_union_of_disjoint separate]
    simpa using Finset.card_le_univ (P ∪ Q)
  have noBoth : ¬ (majP profile = true ∧ majQ profile = true) := by
    rintro ⟨hp, hq⟩
    change decide (n / 2 < P.card) = true at hp
    change decide (n / 2 < Q.card) = true at hq
    simp only [decide_eq_true_eq] at hp hq
    omega
  have noJoint : majPQ profile = false := by simp [majPQ, strictMajority, affirmCount, href]
  refine ⟨?_, noBoth⟩
  change majPQ profile = (majP profile && majQ profile)
  rw [noJoint]
  cases hp : majP profile <;> cases hq : majQ profile <;> simp_all

theorem pivotal_juror_controls_attribution :
    ∃ pre postH postA : Fin 3 → Ballot,
      (∀ i, ConsistentBallot (pre i)) ∧ majP pre = true ∧ majQ pre = true ∧
      (∀ i, (postH i).2.2 = false ∧ (postA i).2.2 = false) ∧
      (∀ i, i ≠ 0 → postH i = pre i ∧ postA i = pre i) ∧
      propMajority postH = (true, false, false) ∧ propMajority postA = (false, true, false) := by
  let pre : Fin 3 → Ballot := ![(true,true,true), (true,false,false), (false,true,false)]
  refine ⟨pre, fun i => if i = 0 then (true,false,false) else pre i,
    fun i => if i = 0 then (false,true,false) else pre i, ?_⟩
  dsimp only [ConsistentBallot, pre]
  decide

/-- Any committee whose jurors each respect a failed joint test produces a
consistent majority that cannot affirm both premises, yet on three jurors
changing a single juror's post-refutation attribution reverses which premise
retains majority support. -/
theorem failed_test_majority_leaves_attribution_open :
    (∀ {n : ℕ} (H A O : Fin n → Prop) [∀ i, Decidable (H i)] [∀ i, Decidable (A i)],
      (∀ i, FailedTest (H i) (A i) (O i)) →
      let profile : Fin n → Ballot :=
        fun i => (decide (H i), decide (A i), decide (H i) && decide (A i))
      ConsistentBallot (propMajority profile) ∧ ¬ (majP profile = true ∧ majQ profile = true)) ∧
    (∃ pre postH postA : Fin 3 → Ballot,
      (∀ i, ConsistentBallot (pre i)) ∧ majP pre = true ∧ majQ pre = true ∧
      (∀ i, (postH i).2.2 = false ∧ (postA i).2.2 = false) ∧
      (∀ i, i ≠ 0 → postH i = pre i ∧ postA i = pre i) ∧
      propMajority postH = (true, false, false) ∧ propMajority postA = (false, true, false)) := by
  refine ⟨?_, pivotal_juror_controls_attribution⟩
  intro n H A O _ _ tests
  exact refutation_respecting_majority_consistent _ (fun _ => rfl)
    (fun i => failed_test_ballot (tests i))

theorem conclusionRule_le_premiseRule {n : ℕ} (profile : Fin n → Ballot)
    (hcons : ∀ i, ConsistentBallot (profile i)) :
    conclusionRule profile = true → premiseRule profile = true := by
  have lift (proj : Ballot → Bool) (imp : ∀ i, (profile i).2.2 = true → proj (profile i) = true) :
      affirmCount profile (fun b => b.2.2) ≤ affirmCount profile proj :=
    Finset.card_le_card fun i hi => Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, imp i (Finset.mem_filter.mp hi).2⟩
  intro passed
  simp only [conclusionRule, majPQ, strictMajority, decide_eq_true_eq] at passed
  simp only [premiseRule, Bool.and_eq_true, majP, majQ, strictMajority, decide_eq_true_eq]
  constructor
  · apply passed.trans_le (lift _ ?_)
    intro i hi
    exact (Bool.and_eq_true_iff.mp ((hcons i).symm.trans hi)).1
  · apply passed.trans_le (lift _ ?_)
    intro i hi
    exact (Bool.and_eq_true_iff.mp ((hcons i).symm.trans hi)).2

theorem conjunction_condorcet_band {k : ℕ} (hk : 0 < k) {a b : ℝ}
    (ha : 1 / 2 < a) (ha1 : a < 1) (hb : 1 / 2 < b) (hb1 : b < 1) (hab : a * b < 1 / 2) :
    oddAccuracy k (a * b) < a * b ∧ a * b < oddAccuracy k a * oddAccuracy k b := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have ampA := condorcet_amplification hk ha ha1
  have ampB := condorcet_amplification hk hb hb1
  exact ⟨condorcet_reversal hk (mul_pos ha0 hb0) hab,
    (mul_lt_mul_of_pos_right ampA hb0).trans (mul_lt_mul_of_pos_left ampB (ha0.trans ampA))⟩

theorem commentary_chain_loss_ge_narrowest_stage
    {S V₁ V₂ : Type*} [Fintype S] [DecidableEq S] [Fintype V₁] [Fintype V₂]
    (g₁ : S → V₁) (g₂ : V₁ → V₂) (back : V₂ → S) :
    max (Fintype.card S - Fintype.card V₁) (Fintype.card S - Fintype.card V₂) ≤
      (Finset.univ.filter fun s => back (g₂ (g₁ s)) ≠ s).card :=
  max_le (min_distorted_state_count g₁ (back ∘ g₂)) (min_distorted_state_count (g₂ ∘ g₁) back)

open DDF.DeepReality.MontagueCompositionalLinguistics.ScopeExample in
theorem ScopeExample.no_faithful_disambiguating_translation {T : Type*} (truthT : T → Prop) :
    ¬ ∃ tr : List String → T, ∀ r : Reading, truthT (tr r.words) = r.term.eval model () := by
  rintro ⟨tr, faithfully⟩
  exact no_surface_truth_assignment ⟨truthT ∘ tr, faithfully⟩

/-- Each generation first drifts toward the prior. A favorable docket then
consults the deposit through the uptake gate. -/
def committeeChain (α prior deposit w κ e : ℝ) (fires : ℕ → Bool) : ℕ → ℝ
  | 0 => deposit
  | t + 1 =>
    let y := (1 - α) * committeeChain α prior deposit w κ e fires t + α * prior
    if fires t then gatedUptakeBelief y deposit w κ e else y

/-- In coordinates pointing from the prior toward the deposit, consulting the
deposit clips the residual distance at the tolerance. -/
private theorem gate_residual {deposit y w κ e σ r : ℝ} (hw : 0 ≤ w) (hκe : 0 < κ * e)
    (hσ : |σ| = 1) (hr : 0 ≤ r) (hy : deposit - y = σ * r) :
    deposit - gatedUptakeBelief y deposit w κ e = σ * min (w / (κ * e)) r := by
  have dist : |deposit - y| = r := by rw [hy, abs_mul, hσ, one_mul, abs_of_nonneg hr]
  unfold gatedUptakeBelief
  rw [dist]
  split_ifs with inside
  · rw [min_eq_right ((le_div_iff₀ hκe).mpr (by linarith only [inside])), hy]
  · have outside : w / (κ * e) < r := (div_lt_iff₀ hκe).mpr (by linarith only [inside])
    have rpos : 0 < r := (div_nonneg hw hκe.le).trans_lt outside
    rw [min_eq_left outside.le, show deposit - (y + (κ * e * r - w) / (κ * e * r) *
      (deposit - y)) = (deposit - y) - (κ * e * r - w) / (κ * e * r) * (deposit - y) by ring, hy]
    obtain ⟨hk, he⟩ := mul_ne_zero_iff.mp hκe.ne'
    field_simp [hk, he, rpos.ne']
    ring

/-- Scalar recurrence for the distance with any sequence of docket decisions. -/
private def docketDistance (α D τ : ℝ) (fires : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | t + 1 =>
    let r := (1 - α) * docketDistance α D τ fires t + α * D
    if fires t then min τ r else r

private theorem committee_distance {α prior deposit w κ e : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hw : 0 ≤ w) (hκe : 0 < κ * e) (fires : ℕ → Bool) (t : ℕ) :
    |deposit - committeeChain α prior deposit w κ e fires t| =
      docketDistance α |deposit - prior| (w / (κ * e)) fires t := by
  let D := |deposit - prior|
  let τ := w / (κ * e)
  let R := docketDistance α D τ fires
  let X := committeeChain α prior deposit w κ e fires
  obtain ⟨σ, unit, orient⟩ : ∃ σ : ℝ, |σ| = 1 ∧ deposit - prior = σ * D := by
    rcases le_total prior deposit with h | h
    · exact ⟨1, by simp, by simp [D, abs_of_nonneg (sub_nonneg.mpr h)]⟩
    · exact ⟨-1, by simp, by simp [D, abs_of_nonpos (sub_nonpos.mpr h)]⟩
  have inv (s : ℕ) : 0 ≤ R s ∧ deposit - X s = σ * R s := by
    induction s with
    | zero => simp [X, R, committeeChain, docketDistance]
    | succ s ih =>
      let y := (1 - α) * X s + α * prior
      let r := (1 - α) * R s + α * D
      have hr : 0 ≤ r := add_nonneg (mul_nonneg (sub_nonneg.mpr hα1.le) ih.1)
        (mul_nonneg hα0.le (abs_nonneg _))
      have hy : deposit - y = σ * r := by
        dsimp only [y, r]
        linear_combination (1 - α) * ih.2 + α * orient
      change (0 ≤ if fires s then min τ r else r) ∧
        deposit - (if fires s then gatedUptakeBelief y deposit w κ e else y) =
          σ * (if fires s then min τ r else r)
      cases fires s
      · exact ⟨hr, hy⟩
      · exact ⟨le_min (div_nonneg hw hκe.le) hr, gate_residual hw hκe unit hr hy⟩
  change |deposit - X t| = R t
  rw [(inv t).2, abs_mul, unit, one_mul, abs_of_nonneg (inv t).1]

theorem gated_distance_exact {α prior deposit w κ e : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hw : 0 ≤ w) (hκe : 0 < κ * e) (t : ℕ) :
    |deposit - committeeChain α prior deposit w κ e (fun _ => true) t| =
      min (w / (κ * e)) ((1 - (1 - α) ^ t) * |deposit - prior|) := by
  rw [committee_distance hα0 hα1 hw hκe]
  let τ := w / (κ * e)
  let D := |deposit - prior|
  let u (s : ℕ) := (1 - (1 - α) ^ s) * D
  change docketDistance α D τ _ t = min τ (u t)
  have hq : 0 ≤ 1 - α := sub_nonneg.mpr hα1.le
  have hu (s : ℕ) : u s ≤ D := by
    dsimp [u]
    nlinarith only [mul_nonneg (pow_nonneg hq s) (show 0 ≤ D from abs_nonneg _)]
  have step (s : ℕ) : u (s + 1) = (1 - α) * u s + α * D := by simp only [u, pow_succ]; ring
  induction t with
  | zero => simp [docketDistance, u, τ, min_eq_right (div_nonneg hw hκe.le)]
  | succ s ih =>
    simp only [docketDistance, ite_true, ih, step]
    rcases le_total (u s) τ with h | h
    · rw [min_eq_right h]
    · have hD := h.trans (hu s)
      have clip : τ ≤ (1 - α) * τ + α * D := by
        nlinarith only [mul_nonneg hα0.le (sub_nonneg.mpr hD)]
      rw [min_eq_left h, min_eq_left clip, min_eq_left
        (clip.trans (add_le_add (mul_le_mul_of_nonneg_left h hq) le_rfl))]

theorem silent_committee_is_unanchored (α prior deposit w κ e : ℝ) (t : ℕ) :
    committeeChain α prior deposit w κ e (fun _ => false) t = unanchoredChain α prior deposit t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [committeeChain, Bool.false_eq_true, ite_false, ih]; rfl

theorem deposit_inside_band_is_unanchored {α prior deposit w κ e : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hκe : 0 < κ * e) (hband : |deposit - prior| ≤ w / (κ * e))
    (fires : ℕ → Bool) (t : ℕ) :
    committeeChain α prior deposit w κ e fires t = unanchoredChain α prior deposit t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let y := unanchoredChain α prior deposit (t + 1)
    have dist : |deposit - y| ≤ |deposit - prior| := by
      have hq : 0 ≤ 1 - α := sub_nonneg.mpr hα1.le
      have hp : (1 - α) ^ (t + 1) ≤ 1 := pow_le_one₀ hq (by linarith)
      have diff : deposit - y = (1 - (1 - α) ^ (t + 1)) * (deposit - prior) := by
        rw [show y = prior + (1 - α) ^ (t + 1) * (deposit - prior) from
          unanchoredChain_closed_form ..]
        ring
      rw [diff, abs_mul, abs_of_nonneg (sub_nonneg.mpr hp)]
      exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (pow_nonneg hq _))
    have closed : κ * e * |deposit - y| ≤ w := by
      simpa only [mul_comm (κ * e)] using (le_div_iff₀ hκe).mp (dist.trans hband)
    simp only [committeeChain, ih]
    change (if fires t then gatedUptakeBelief y deposit w κ e else y) = y
    simp [gatedUptakeBelief, closed]

theorem premise_docket_never_farther {n : ℕ} {α prior deposit w κ e : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hw : 0 ≤ w) (hκe : 0 < κ * e) (profile : ℕ → Fin n → Ballot)
    (hcons : ∀ t i, ConsistentBallot (profile t i)) (t : ℕ) :
    |deposit - committeeChain α prior deposit w κ e (fun s => premiseRule (profile s)) t| ≤
      |deposit - committeeChain α prior deposit w κ e (fun s => conclusionRule (profile s)) t| := by
  rw [committee_distance hα0 hα1 hw hκe, committee_distance hα0 hα1 hw hκe]
  induction t with
  | zero => rfl
  | succ t ih =>
    have drift := add_le_add (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hα1.le))
      (le_refl (α * |deposit - prior|))
    have order := conclusionRule_le_premiseRule (profile t) (hcons t)
    simp only [docketDistance]
    by_cases hc : conclusionRule (profile t) = true
    · rw [ite_eq_left hc, ite_eq_left (order hc)]
      exact min_le_min_left _ drift
    · rw [ite_eq_right hc]
      by_cases hp : premiseRule (profile t) = true
      · rw [ite_eq_left hp]
        exact (min_le_right _ _).trans drift
      · rwa [ite_eq_right hp]

private theorem free_distance_tendsto {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (D : ℝ) :
    Tendsto (fun t : ℕ => (1 - (1 - α) ^ t) * D) atTop (𝓝 D) := by
  have power := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hα1.le)
    (show 1 - α < 1 by linarith)
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub power).mul_const D

/-- Outside the tolerance band the premise docket reaches the tolerance in
finite time and holds it, while the conclusion docket converges to the prior. -/
theorem dilemmaProfile_docket_separation {n : ℕ} (hn : 3 ≤ n) {α prior deposit w κ e : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hw : 0 ≤ w) (hκe : 0 < κ * e)
    (outside : w / (κ * e) < |deposit - prior|) :
    (∀ i, ConsistentBallot (dilemmaProfile n i)) ∧
    (majP (dilemmaProfile n) = true ∧ majQ (dilemmaProfile n) = true) ∧
    conclusionRule (dilemmaProfile n) = false ∧
    Tendsto (committeeChain α prior deposit w κ e (fun _ => conclusionRule (dilemmaProfile n)))
      atTop (𝓝 prior) ∧
    Tendsto (fun t => |deposit - committeeChain α prior deposit w κ e
      (fun _ => conclusionRule (dilemmaProfile n)) t|) atTop (𝓝 |deposit - prior|) ∧
    ∀ᶠ t in atTop, |deposit - committeeChain α prior deposit w κ e
      (fun _ => premiseRule (dilemmaProfile n)) t| = w / (κ * e) := by
  have silent : Tendsto (committeeChain α prior deposit w κ e
      (fun _ => conclusionRule (dilemmaProfile n))) atTop (𝓝 prior) := by
    simp_rw [conclusionRule, dilemmaProfile_majPQ hn,
      funext (silent_committee_is_unanchored α prior deposit w κ e)]
    exact unanchoredChain_tendsto_prior hα0 hα1.le prior deposit
  refine ⟨dilemmaProfile_consistent n, ⟨dilemmaProfile_majP hn, dilemmaProfile_majQ hn⟩,
    dilemmaProfile_majPQ hn, silent, (tendsto_const_nhds.sub silent).abs, ?_⟩
  have limit := free_distance_tendsto hα0 hα1 |deposit - prior|
  filter_upwards [limit.eventually_const_lt outside] with t ht
  simp only [premiseRule, dilemmaProfile_majP hn, dilemmaProfile_majQ hn, Bool.and_self,
    gated_distance_exact hα0 hα1 hw hκe, min_eq_left ht.le]

/-- The same gate determines the exact finite-time loss, the limiting loss
under regular consultation, and the order of the two dockets at every date. -/
theorem anchored_transmission_gated_committee_master {n : ℕ} {α prior deposit w κ e : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hw : 0 ≤ w) (hκe : 0 < κ * e)
    (profile : ℕ → Fin n → Ballot) (hcons : ∀ t i, ConsistentBallot (profile t i)) :
    let distance := fun (fires : ℕ → Bool) t => |deposit - committeeChain α prior deposit w κ e fires t|
    let τ := w / (κ * e)
    let D := |deposit - prior|
    (∀ t, distance (fun _ => true) t = min τ ((1 - (1 - α) ^ t) * D)) ∧
    Tendsto (distance (fun _ => true)) atTop (𝓝 (min τ D)) ∧
    ∀ t, distance (fun s => premiseRule (profile s)) t ≤
      distance (fun s => conclusionRule (profile s)) t := by
  dsimp only
  refine ⟨gated_distance_exact hα0 hα1 hw hκe, ?_,
    premise_docket_never_farther hα0 hα1 hw hκe profile hcons⟩
  simp_rw [gated_distance_exact hα0 hα1 hw hκe]
  exact tendsto_const_nhds.min (free_distance_tendsto hα0 hα1 _)

def anchoredTransmissionTransfers : List ConstraintTransfer :=
  [ { bridgeId := "XFER.TRANS.CONCORDANCE"
      sourceNode := .r2_causalRole
      targetNode := .r4_regulatoryTarget
      sourceLawName := (``correlatedFailureRisk_floor).toString
      targetConsequenceName := (``concordance_evidence_ceiling).toString
      kind := .forbids
      eliminates := ["A unanimity likelihood ratio above t / (c * f)"]
      pricesOrShapes := "Shared sourcing supplies a positive floor for false unanimity."
      leavesOpen := "The copy weight must be estimated separately."
      regime := "Common-shock mixture, positive copy weight and false-report rate, at least one line." }
  , { bridgeId := "XFER.TRANS.DEPTH"
      sourceNode := .r2_causalRole
      targetNode := .r5_developmentalEndpoint
      sourceLawName := (``transmitted_contrast).toString
      targetConsequenceName := (``channel_lines_needed_grow_geometrically).toString
      kind := .prices
      eliminates := ["Reaching the target factor below the line-count bound"]
      pricesOrShapes := "The required count grows as the reciprocal of the surviving contrast."
      leavesOpen := "Independent lineages can differ in their initial contrast."
      regime := "Independent equal-factor lines with positive contrast and attenuation strictly between zero and one." }
  , { bridgeId := "XFER.TRANS.VERIFICATION"
      sourceNode := .r2_causalRole
      targetNode := .r4_regulatoryTarget
      sourceLawName := (``correlatedFailureRisk_tendsto).toString
      targetConsequenceName := (``verification_immunizes_every_segregation_level_iff).toString
      kind := .forbids
      eliminates := ["Universal quenching at or above the full-segregation floor"]
      pricesOrShapes := "Full segregation determines the sharp threshold for sufficient verification."
      leavesOpen := "Edge-specific miss rates require a different model."
      regime := "Common miss rate across edge types and strictly stronger in-group transmission." }
  , { bridgeId := "XFER.TRANS.ATTRIBUTION"
      sourceNode := .r2_causalRole
      targetNode := .r4_regulatoryTarget
      sourceLawName := (``joint_refutation).toString
      targetConsequenceName := (``failed_test_majority_leaves_attribution_open).toString
      kind := .leavesOpen
      eliminates := ["Unique majority attribution of a failed joint prediction"]
      pricesOrShapes := "Changing one ballot can reverse which premise retains majority support."
      leavesOpen := "Either premise can fall after acceptance of the same joint refutation."
      regime := "Consistent refutation-respecting ballots under strict propositionwise majority, witnessed on three jurors." }
  , { bridgeId := "XFER.TRANS.VOCABULARY"
      sourceNode := .informationalQuantumSubstrate
      targetNode := .r5_developmentalEndpoint
      sourceLawName := (``min_distorted_state_count).toString
      targetConsequenceName := (``commentary_chain_loss_ge_narrowest_stage).toString
      kind := .prices
      eliminates := ["Recovering more distinct states than either vocabulary can encode"]
      pricesOrShapes := "Each intermediate vocabulary bounds the size of the exactly recoverable set."
      leavesOpen := "The bound alone does not identify the readings lost."
      regime := "Finite state and vocabulary types, deterministic encoding and decoding." }
  , { bridgeId := "XFER.TRANS.DOCKET"
      sourceNode := .r4_regulatoryTarget
      targetNode := .r5_developmentalEndpoint
      sourceLawName := (``gated_distance_exact).toString
      targetConsequenceName := (``dilemmaProfile_docket_separation).toString
      kind := .shapes
      eliminates := ["Identical long-run deposit distances under both dockets on the dilemma profile"]
      pricesOrShapes := "The conclusion docket drifts to the prior while the premise docket holds the tolerance."
      leavesOpen := "The tolerance and the prior gap are independent inputs."
      regime := "Constant dilemma profile, at least three voters, deposit outside the band." } ]

theorem anchoredTransmissionTransfers_verified :
    (anchoredTransmissionTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    anchoredTransmissionTransfers.length = 6 ∧
    ∀ k : TransferKind, (anchoredTransmissionTransfers.map ConstraintTransfer.kind).contains k := by
  refine ⟨by decide, rfl, ?_⟩
  intro k
  cases k <;> decide

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"

end

end DDF.UnifiedReality.JusticeAndInstitutions.AnchoredTransmissionGatedCommittee
