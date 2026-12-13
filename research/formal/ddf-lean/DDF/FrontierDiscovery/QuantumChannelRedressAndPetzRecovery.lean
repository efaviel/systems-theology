import DDF.Interop.MathlibKLDataProcessing
import Mathlib.Analysis.Convex.Deriv

/-!
# Bayesian reversal of a finite Markov channel

All divergences here use natural logarithms. The prior has full input support,
while the alternative and the channel can have zeros. The reverse channel uses
the prior as its row at an unreachable output.

The forward joint law and the joint law reconstructed from the observed output
have the same output marginal. Their relative entropy is exactly the loss in
data processing. Projection to the input gives a bound on recovery error.
-/

namespace DDF.FrontierDiscovery.QuantumChannelRedressAndPetzRecovery

open Finset DDF.Foundations.InformationAndCoding DDF.Interop.MathlibKLDataProcessing

noncomputable section

variable {X Y : Type*}

/-- A finite Markov channel has a nonnegative, normalized row at each input. -/
abbrev IsChannel [Fintype Y] (W : X → Y → ℝ) := ∀ x, IsProbabilityOn univ (W x)

/-- Relative entropy in nats, used below only for support-compatible laws. -/
def kl [Fintype X] (q p : X → ℝ) : ℝ := ∑ x, q x * Real.log (q x / p x)

/-- Total variation of two finite laws, with the probability normalization. -/
def tv [Fintype X] (q r : X → ℝ) : ℝ := (∑ x, |q x - r x|) / 2

private theorem kl_bits [Fintype X] (q p : X → ℝ) :
    kl q p = klDivergence univ q p * Real.log 2 := by
  unfold kl klDivergence
  exact (div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne').symm

private theorem kl_processing [Fintype X] [Fintype Y] {q p : X → ℝ} {W : X → Y → ℝ}
    (hq : IsProbabilityOn univ q) (hp : IsProbabilityOn univ p) (hW : IsChannel W)
    (hs : SupportIncluded univ q p) :
    kl (outputMass q W) (outputMass p W) ≤ kl q p := by
  rw [kl_bits, kl_bits q]
  exact mul_le_mul_of_nonneg_right (klDivergence_outputMass_le hq hp hW hs)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

section Recovery

variable [Fintype X] [Fintype Y] {q p : X → ℝ} {W : X → Y → ℝ}

/-- Bayesian transpose on reachable outputs, completed by the prior elsewhere. -/
def petz (p : X → ℝ) (W : X → Y → ℝ) (y : Y) (x : X) : ℝ :=
  if outputMass p W y = 0 then p x else p x * W x y / outputMass p W y

/-- The alternative output law passed through the prior's reverse channel. -/
def recover (p : X → ℝ) (W : X → Y → ℝ) (q : X → ℝ) : X → ℝ :=
  outputMass (outputMass q W) (petz p W)

/-- Data-processing deficit in nats. -/
def loss (p : X → ℝ) (W : X → Y → ℝ) (q : X → ℝ) : ℝ :=
  kl q p - kl (outputMass q W) (outputMass p W)

theorem petz_isChannel (hp : IsProbabilityOn univ p) (hW : IsChannel W) :
    IsChannel (petz p W) := by
  intro y
  change IsProbabilityOn univ (fun x ↦ petz p W y x)
  by_cases hy : outputMass p W y = 0
  · simpa [petz, hy] using hp
  · have hpos := lt_of_le_of_ne ((outputMass_isProbabilityOn hp hW).1 y (mem_univ _)) (Ne.symm hy)
    simp only [petz, ite_eq_right hy]
    exact posteriorMass_isProbabilityOn (channelJoint_isProbabilityOn hp hW) hpos

theorem petz_balance (hp : IsProbabilityOn univ p) (hW : IsChannel W) (x : X) (y : Y) :
    outputMass p W y * petz p W y x = p x * W x y := by
  by_cases hy : outputMass p W y = 0
  · have h := joint_le_secondMarginal
      (fun z ↦ (channelJoint_isProbabilityOn hp hW).1 z (mem_univ _)) x y
    change p x * W x y ≤ outputMass p W y at h
    rw [hy] at h
    rw [hy, zero_mul]
    exact le_antisymm (mul_nonneg (hp.1 _ (mem_univ _)) ((hW x).1 _ (mem_univ _))) h
  · simp [petz, hy, mul_div_cancel₀]

theorem recover_prior (hp : IsProbabilityOn univ p) (hW : IsChannel W) :
    recover p W p = p := by
  funext x
  change ∑ y, outputMass p W y * petz p W y x = p x
  simp_rw [petz_balance hp hW]
  rw [← Finset.mul_sum, (hW x).2, mul_one]

/-- The output marginal of the alternative coupled to the posterior under the prior. -/
def posteriorJoint (p : X → ℝ) (W : X → Y → ℝ) (q : X → ℝ) (z : X × Y) : ℝ :=
  outputMass q W z.2 * petz p W z.2 z.1

theorem posteriorJoint_law (hp : IsProbabilityOn univ p) (hW : IsChannel W)
    (hq : IsProbabilityOn univ q) : IsProbabilityOn univ (posteriorJoint p W q) := by
  have hj := channelJoint_isProbabilityOn (outputMass_isProbabilityOn hq hW) (petz_isChannel hp hW)
  refine ⟨fun z _ ↦ hj.1 (z.2, z.1) (mem_univ _), ?_⟩
  exact ((Equiv.prodComm X Y).sum_comp (channelJoint (outputMass q W) (petz p W))).trans hj.2

private theorem positive_edge (hp : IsProbabilityOn univ p) (hW : IsChannel W)
    {x : X} {y : Y} (h : 0 < p x * W x y) : 0 < outputMass p W y :=
  h.trans_le (joint_le_secondMarginal
    (fun z ↦ (channelJoint_isProbabilityOn hp hW).1 z (mem_univ _)) x y)

theorem posteriorJoint_support (hp : IsProbabilityOn univ p) (hfull : ∀ x, 0 < p x)
    (hW : IsChannel W) (hq : IsProbabilityOn univ q) :
    SupportIncluded univ (channelJoint q W) (posteriorJoint p W q) := by
  rintro ⟨x, y⟩ _ h
  change 0 < q x * W x y at h
  have hw := pos_of_mul_pos_right h (hq.1 x (mem_univ _))
  have he := mul_pos (hfull x) hw
  simp only [posteriorJoint, petz, ite_eq_right (positive_edge hp hW he).ne']
  exact mul_pos (positive_edge hq hW h) (div_pos he (positive_edge hp hW he))

/-- The chain rule written as a single divergence on the input-output table. -/
theorem loss_eq_joint_kl (hp : IsProbabilityOn univ p) (hfull : ∀ x, 0 < p x)
    (hW : IsChannel W) (hq : IsProbabilityOn univ q) :
    loss p W q = kl (channelJoint q W) (posteriorJoint p W q) := by
  have atom (x : X) (y : Y) :
      channelJoint q W (x, y) * Real.log (channelJoint q W (x, y) / posteriorJoint p W q (x, y)) =
      q x * W x y * Real.log (q x / p x) -
        q x * W x y * Real.log (outputMass q W y / outputMass p W y) := by
    by_cases h : q x * W x y = 0
    · simp [channelJoint, h]
    have he := lt_of_le_of_ne (mul_nonneg (hq.1 x (mem_univ _)) ((hW x).1 y (mem_univ _))) (Ne.symm h)
    have hw := pos_of_mul_pos_right he (hq.1 x (mem_univ _))
    have hx := pos_of_mul_pos_left he ((hW x).1 y (mem_univ _))
    have hy := positive_edge hp hW (mul_pos (hfull x) hw)
    have hz := positive_edge hq hW he
    have ratio : q x * W x y / (outputMass q W y * (p x * W x y / outputMass p W y)) =
        (q x / p x) / (outputMass q W y / outputMass p W y) := by
      field_simp
    simp only [channelJoint, posteriorJoint, petz, ite_eq_right hy.ne', ratio,
      Real.log_div (div_pos hx (hfull x)).ne' (div_pos hz hy).ne', mul_sub]
  unfold loss kl
  rw [Fintype.sum_prod_type]
  simp_rw [atom, sum_sub_distrib]
  congr 1
  · apply sum_congr rfl
    intro x _
    rw [← sum_mul, ← mul_sum, (hW x).2, mul_one]
  · rw [sum_comm]
    exact sum_congr rfl fun y _ ↦ (Finset.sum_mul ..)

private theorem project_input (j : X × Y → ℝ) [DecidableEq X] :
    outputMass j (deterministicRows Prod.fst) = firstMarginal j := by
  funext x
  simp [outputMass, secondMarginal, channelJoint, deterministicRows, Fintype.sum_prod_type,
    firstMarginal, mul_ite]
  rw [sum_comm]
  simp

/-- Discarding the output coordinate bounds the KL error of the recovered input. -/
theorem recovery_kl_le_loss (hp : IsProbabilityOn univ p) (hfull : ∀ x, 0 < p x)
    (hW : IsChannel W) (hq : IsProbabilityOn univ q) :
    kl q (recover p W q) ≤ loss p W q := by
  classical
  have h := kl_processing (channelJoint_isProbabilityOn hq hW) (posteriorJoint_law hp hW hq)
    (deterministicRows_isProbabilityOn Prod.fst) (posteriorJoint_support hp hfull hW hq)
  rw [project_input, project_input] at h
  have hfirst : firstMarginal (channelJoint q W) = q := by
    funext x
    change ∑ y, q x * W x y = q x
    rw [← mul_sum, (hW x).2, mul_one]
  rw [hfirst] at h
  rw [loss_eq_joint_kl hp hfull hW hq]
  exact h

private theorem joint_eq_of_loss_zero (hp : IsProbabilityOn univ p) (hfull : ∀ x, 0 < p x)
    (hW : IsChannel W) (hq : IsProbabilityOn univ q) (hz : loss p W q = 0) :
    channelJoint q W = posteriorJoint p W q := by
  rw [loss_eq_joint_kl hp hfull hW hq, kl_bits, mul_eq_zero] at hz
  have hpoint := (klDivergence_eq_zero_iff (channelJoint_isProbabilityOn hq hW)
    (posteriorJoint_law hp hW hq) (posteriorJoint_support hp hfull hW hq)).1
    (hz.resolve_right (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne')
  exact funext fun z ↦ hpoint z (mem_univ _)

/-- Loss vanishes precisely when the likelihood ratio is preserved on every positive edge. -/
theorem loss_zero_iff_edge_ratio (hp : IsProbabilityOn univ p) (hfull : ∀ x, 0 < p x)
    (hW : IsChannel W) (hq : IsProbabilityOn univ q) :
    loss p W q = 0 ↔ ∀ x y, 0 < W x y → q x / p x = outputMass q W y / outputMass p W y := by
  constructor
  · intro hz x y hw
    have he := congrFun (joint_eq_of_loss_zero hp hfull hW hq hz) (x, y)
    have hy := positive_edge hp hW (mul_pos (hfull x) hw)
    simp only [channelJoint, posteriorJoint, petz, ite_eq_right hy.ne'] at he
    apply (div_eq_div_iff (hfull x).ne' hy.ne').2
    field_simp at he
    exact he
  · intro hratio
    have hsum : (∑ x, ∑ y, q x * W x y * Real.log (q x / p x)) =
        ∑ x, ∑ y, q x * W x y * Real.log (outputMass q W y / outputMass p W y) := by
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      rcases eq_or_lt_of_le ((hW x).1 y (mem_univ _)) with hw | hw
      · simp [← hw]
      · rw [hratio x y hw]
    apply sub_eq_zero.mpr
    calc
      kl q p = ∑ x, ∑ y, q x * W x y * Real.log (q x / p x) := by
        apply sum_congr rfl
        intro x _
        rw [← sum_mul, ← mul_sum, (hW x).2, mul_one]
      _ = _ := hsum
      _ = kl (outputMass q W) (outputMass p W) := by
        rw [sum_comm]
        exact sum_congr rfl fun y _ ↦ (Finset.sum_mul ..).symm

/-- Equality in data processing holds exactly on the fixed laws of Bayesian reversal. -/
theorem petz_exact_recovery_iff (hp : IsProbabilityOn univ p) (hfull : ∀ x, 0 < p x)
    (hW : IsChannel W) (hq : IsProbabilityOn univ q) :
    kl q p = kl (outputMass q W) (outputMass p W) ↔ recover p W q = q := by
  have hs : SupportIncluded univ q p := fun x _ _ ↦ hfull x
  constructor
  · intro heq
    have hpoint := joint_eq_of_loss_zero hp hfull hW hq (sub_eq_zero.mpr heq)
    funext x
    change ∑ y, posteriorJoint p W q (x, y) = q x
    rw [← hpoint]
    simp [channelJoint, ← mul_sum, (hW x).2]
  · intro hfix
    have h := kl_processing (outputMass_isProbabilityOn hq hW) (outputMass_isProbabilityOn hp hW)
      (petz_isChannel hp hW) (outputMass_supportIncluded hq hp hW hs)
    change kl (recover p W q) (recover p W p) ≤ _ at h
    rw [hfix, recover_prior hp hW] at h
    exact le_antisymm h (kl_processing hq hp hW hs)

end Recovery

section Pinsker

/-! A scalar entropy bound and its optimal finite-alphabet Pinsker consequence. -/

/-- The curvature certificate factors as a square, with a double zero at unit density. -/
private theorem scalar_pinsker {u : ℝ} (hu : 0 < u) :
    3 * (u - 1) ^ 2 ≤ 2 * (u + 2) * (u * Real.log u - u + 1) := by
  let f (x : ℝ) := x * Real.log x - (5 / 2) * x + 7 - (27 / 2) / (x + 2)
  let g (x : ℝ) := Real.log x - 3 / 2 + (27 / 2) / (x + 2) ^ 2
  let k (x : ℝ) := x⁻¹ - 27 / (x + 2) ^ 3
  have df (x : ℝ) (hx : 0 < x) : HasDerivAt f (g x) x := by
    have hd := ((hasDerivAt_id x).add_const 2)
    convert ((((Real.hasDerivAt_mul_log hx.ne').sub ((hasDerivAt_id x).const_mul (5 / 2))).add_const 7).sub
      ((hasDerivAt_const x (27 / 2 : ℝ)).div hd (by dsimp; positivity))) using 1 <;>
      first | rfl | (dsimp [f, g, id]; ring)
  have dg (x : ℝ) (hx : 0 < x) : HasDerivAt g (k x) x := by
    have hd := ((hasDerivAt_id x).add_const 2).pow 2
    convert (((Real.hasDerivAt_log hx.ne').sub_const (3 / 2)).add
      ((hasDerivAt_const x (27 / 2 : ℝ)).div hd (by dsimp; positivity))) using 1 <;>
      first | rfl | (dsimp [g, k, id]; field_simp; ring)
  have hc : ConvexOn ℝ (Set.Ioi 0) f := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f' := g) (f'' := k) (convex_Ioi _)
    · exact fun x hx ↦ (df x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (df x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      exact (dg x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      have hx' : 0 < x := interior_subset hx
      have hden : 0 < (x + 2) ^ 3 := by positivity
      change 0 ≤ x⁻¹ - 27 / (x + 2) ^ 3
      rw [sub_nonneg, inv_eq_one_div, le_div_iff₀ hx', div_mul_eq_mul_div, div_le_iff₀ hden]
      nlinarith only [mul_nonneg (sq_nonneg (x - 1)) (show 0 ≤ x + 8 by linarith)]
  have hz : derivWithin f (Set.Ioi 1) 1 = 0 := by
    rw [(df 1 (by norm_num)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 1)]
    norm_num [g]
  have hm := hc.isMinOn_of_rightDeriv_eq_zero (x := 1) (by simp) hz
  have h := isMinOn_iff.mp hm u hu
  norm_num [f] at h
  have hu2 : 0 < u + 2 := by linarith
  have hs := (div_le_iff₀ hu2).1 (show (27 / 2) / (u + 2) ≤
    u * Real.log u - 5 / 2 * u + 7 by linarith)
  nlinarith only [hs]

/-- A free real parameter linearizes the absolute error before summation. -/
private theorem atom_pinsker {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 < a → 0 < b) (t : ℝ) :
    t * |a - b| - (a + 2 * b) * (t ^ 2 / 6) ≤ a * Real.log (a / b) - a + b := by
  rcases eq_or_lt_of_le hb with rfl | hb
  · have : a = 0 := le_antisymm (le_of_not_gt fun h ↦ (hs h).false) ha
    simp [this]
  have hquad : 3 * (a - b) ^ 2 ≤ 2 * (a + 2 * b) * (a * Real.log (a / b) - a + b) := by
    rcases eq_or_lt_of_le ha with rfl | ha
    · simp only [zero_sub, zero_mul, zero_add, sub_zero, neg_sq]
      nlinarith only [sq_nonneg b]
    · have h := mul_le_mul_of_nonneg_right (scalar_pinsker (div_pos ha hb)) (sq_nonneg b)
      convert h using 1 <;> field_simp
  apply le_of_mul_le_mul_left (a := a + 2 * b) _ (by positivity)
  nlinarith only [hquad, sq_abs (a - b), sq_nonneg ((a + 2 * b) * t - 3 * |a - b|)]

/-- Pinsker's inequality in nats, with zeros permitted on either side under support inclusion. -/
theorem finite_pinsker [Fintype X] {q r : X → ℝ} (hq : IsProbabilityOn univ q)
    (hr : IsProbabilityOn univ r) (hs : SupportIncluded univ q r) :
    2 * tv q r ^ 2 ≤ kl q r := by
  let t := ∑ x, |q x - r x|
  have h := sum_le_sum (s := univ) fun x hx ↦
    atom_pinsker (hq.1 x hx) (hr.1 x hx) (hs x hx) t
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hq.2, hr.2] at h
  change 2 * (t / 2) ^ 2 ≤ _
  change t * t - (1 + 2 * 1) * (t ^ 2 / 6) ≤ kl q r - 1 + 1 at h
  linarith

end Pinsker

section Fidelity

variable [Fintype X] [Fintype Y] {q p : X → ℝ} {W : X → Y → ℝ}

theorem recover_support (hp : IsProbabilityOn univ p) (hfull : ∀ x, 0 < p x)
    (hW : IsChannel W) (hq : IsProbabilityOn univ q) : SupportIncluded univ q (recover p W q) := by
  classical
  have h := outputMass_supportIncluded (channelJoint_isProbabilityOn hq hW)
    (posteriorJoint_law hp hW hq) (deterministicRows_isProbabilityOn Prod.fst)
    (posteriorJoint_support hp hfull hW hq)
  rw [project_input, project_input] at h
  intro x hx hqx
  apply h x hx
  simpa [firstMarginal, channelJoint, ← mul_sum, (hW x).2] using hqx

/-- The observed KL loss controls the error of this particular reverse channel. -/
theorem recovery_pinsker (hp : IsProbabilityOn univ p) (hfull : ∀ x, 0 < p x)
    (hW : IsChannel W) (hq : IsProbabilityOn univ q) :
    2 * tv q (recover p W q) ^ 2 ≤ loss p W q :=
  (finite_pinsker hq (outputMass_isProbabilityOn (outputMass_isProbabilityOn hq hW)
    (petz_isChannel hp hW)) (recover_support hp hfull hW hq)).trans
    (recovery_kl_le_loss hp hfull hW hq)

theorem recovery_tv_le_sqrt (hp : IsProbabilityOn univ p) (hfull : ∀ x, 0 < p x)
    (hW : IsChannel W) (hq : IsProbabilityOn univ q) :
    tv q (recover p W q) ≤ Real.sqrt (loss p W q / 2) :=
  Real.le_sqrt_of_sq_le (by linarith only [recovery_pinsker hp hfull hW hq])

/-- A positive deficit is equivalent to strictly positive reconstruction error. -/
theorem loss_pos_iff_tv_pos (hp : IsProbabilityOn univ p) (hfull : ∀ x, 0 < p x)
    (hW : IsChannel W) (hq : IsProbabilityOn univ q) :
    0 < loss p W q ↔ 0 < tv q (recover p W q) := by
  constructor
  · intro hl
    by_contra! h
    have hs : (∑ x, |q x - recover p W q x|) = 0 :=
      le_antisymm (by unfold tv at h; linarith) (sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hfix : recover p W q = q := by
      funext x
      exact (sub_eq_zero.mp (abs_eq_zero.mp
        ((sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg _).mp hs x (mem_univ _)))).symm
    exact (ne_of_gt hl) (sub_eq_zero.mpr ((petz_exact_recovery_iff hp hfull hW hq).2 hfix))
  · intro ht
    exact (mul_pos (by norm_num : (0 : ℝ) < 2) (sq_pos_of_pos ht)).trans_le
      (recovery_pinsker hp hfull hW hq)

omit [Fintype Y] in
/-- Under the prior posterior, the mean input likelihood ratio is the output ratio. -/
theorem posterior_mean_ratio (hfull : ∀ x, 0 < p x) {y : Y} (hy : outputMass p W y ≠ 0) :
    (∑ x, petz p W y x * (q x / p x)) = outputMass q W y / outputMass p W y := by
  change _ = (∑ x, q x * W x y) / _
  rw [sum_div]
  apply sum_congr rfl
  intro x _
  simp only [petz, ite_eq_right hy]
  field_simp [(hfull x).ne']

/-- The signed recovery error tested against the log likelihood bounds the loss from above. -/
theorem loss_le_log_test (hp : IsProbabilityOn univ p) (hfull : ∀ x, 0 < p x)
    (hW : IsChannel W) (hq : IsProbabilityOn univ q) (hqpos : ∀ x, 0 < q x) :
    loss p W q ≤ ∑ x, (q x - recover p W q x) * Real.log (q x / p x) := by
  let L (x : X) := Real.log (q x / p x)
  have hcol (y : Y) :
      outputMass q W y * (∑ x, petz p W y x * L x) ≤
      outputMass q W y * Real.log (outputMass q W y / outputMass p W y) := by
    have hnon := (outputMass_isProbabilityOn hq hW).1 y (mem_univ _)
    rcases eq_or_lt_of_le hnon with hz | hz
    · simp [← hz]
    · have hy := (outputMass_supportIncluded hq hp hW (fun x _ _ ↦ hfull x) y (mem_univ _) hz).ne'
      apply mul_le_mul_of_nonneg_left _ hz.le
      have hr := petz_isChannel hp hW y
      have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (p := fun x ↦ q x / p x) hr.1 hr.2
        (fun x (_ : x ∈ univ) ↦ (div_pos (hqpos x) (hfull x) : 0 < q x / p x))
      simpa only [L, smul_eq_mul, posterior_mean_ratio hfull hy] using hj
  have htest : (∑ x, recover p W q x * L x) ≤ kl (outputMass q W) (outputMass p W) := by
    calc
      _ = ∑ y, outputMass q W y * ∑ x, petz p W y x * L x := by
        change (∑ x, (∑ y, outputMass q W y * petz p W y x) * L x) = _
        simp_rw [sum_mul, mul_sum, mul_assoc]
        rw [sum_comm]
      _ ≤ _ := sum_le_sum fun y _ ↦ hcol y
  simp_rw [sub_mul, sum_sub_distrib]
  exact sub_le_sub_left htest _

/-- A known range of log likelihoods gives a converse linear bound on the KL loss. -/
theorem loss_le_oscillation_mul_tv (hp : IsProbabilityOn univ p) (hfull : ∀ x, 0 < p x)
    (hW : IsChannel W) (hq : IsProbabilityOn univ q) (hqpos : ∀ x, 0 < q x) {lo hi : ℝ}
    (hb : ∀ x, Real.log (q x / p x) ∈ Set.Icc lo hi) :
    loss p W q ≤ (hi - lo) * tv q (recover p W q) := by
  let r := recover p W q
  let m := (hi + lo) / 2
  have hr : IsProbabilityOn univ r :=
    outputMass_isProbabilityOn (outputMass_isProbabilityOn hq hW) (petz_isChannel hp hW)
  have hmass : ∑ x, (q x - r x) = 0 := by rw [sum_sub_distrib, hq.2, hr.2, sub_self]
  have hcenter : ∑ x, (q x - r x) * m = 0 := by rw [← sum_mul, hmass, zero_mul]
  calc
    _ ≤ ∑ x, (q x - r x) * Real.log (q x / p x) := loss_le_log_test hp hfull hW hq hqpos
    _ = ∑ x, (q x - r x) * (Real.log (q x / p x) - m) := by
      simp_rw [mul_sub, sum_sub_distrib, hcenter, sub_zero]
    _ ≤ ∑ x, |q x - r x| * ((hi - lo) / 2) := by
      apply sum_le_sum
      intro x _
      apply (le_abs_self _).trans
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      obtain ⟨hl, hu⟩ := hb x
      exact abs_le.mpr ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    _ = _ := by rw [← sum_mul]; unfold tv; dsimp [r]; ring

end Fidelity

section Witnesses

/-- Every constant channel recovers exactly the prior, even with unused output symbols. -/
theorem recover_erasure [Fintype X] [Fintype Y] {p q : X → ℝ} {s : Y → ℝ}
    (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q) (hs : IsProbabilityOn univ s) :
    recover p (fun _ ↦ s) q = p := by
  calc
    _ = recover p (fun _ ↦ s) p := by
      unfold recover
      rw [outputMass_const hq, outputMass_const hp]
    _ = p := recover_prior hp fun _ ↦ hs

theorem loss_erasure [Fintype X] [Fintype Y] {p q : X → ℝ} (s : Y → ℝ)
    (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q) :
    loss p (fun _ ↦ s) q = kl q p := by
  rw [loss, outputMass_const hp, outputMass_const hq]
  suffices kl s s = 0 by simp [this]
  apply sum_eq_zero
  intro y _
  by_cases h : s y = 0 <;> simp [h]

/-- Bit flip and complete erasure act on the same point source and fair reference. -/
theorem shuffle_and_erasure :
    (recover fairBit (deterministicRows Equiv.boolNot) trueBit = trueBit ∧
      loss fairBit (deterministicRows Equiv.boolNot) trueBit = 0) ∧
    (recover fairBit (fun _ ↦ trueBit) trueBit = fairBit ∧
      tv trueBit (recover fairBit (fun _ ↦ trueBit) trueBit) = 1 / 2 ∧
      loss fairBit (fun _ ↦ trueBit) trueBit = Real.log 2) := by
  have hf : recover fairBit (deterministicRows Equiv.boolNot) trueBit = trueBit := by
    funext x
    cases x <;> norm_num [recover, outputMass, secondMarginal, channelJoint, petz,
      deterministicRows, trueBit, fairBit, Fintype.sum_bool, Equiv.boolNot]
  have he := recover_erasure fairBit_isProbabilityOn trueBit_isProbabilityOn trueBit_isProbabilityOn
  refine ⟨⟨hf, sub_eq_zero.mpr ((petz_exact_recovery_iff fairBit_isProbabilityOn
    (fun _ ↦ by norm_num [fairBit]) (deterministicRows_isProbabilityOn _) trueBit_isProbabilityOn).2
    hf)⟩, he, ?_, ?_⟩
  · rw [he]
    norm_num [tv, trueBit, deterministicRows, fairBit, Fintype.sum_bool]
  · rw [loss_erasure _ fairBit_isProbabilityOn trueBit_isProbabilityOn]
    norm_num [kl, trueBit, deterministicRows, fairBit, Fintype.sum_bool]

/-- A binary probability law with mass `a` on `true`. -/
def coin (a : ℝ) (x : Bool) : ℝ := if x then a else 1 - a

theorem coin_law {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) : IsProbabilityOn univ (coin a) := by
  refine ⟨fun x _ ↦ ?_, ?_⟩
  · cases x <;> simp [coin, ha, ha']
  · simp [coin]

/-- Opposite biases make the exact erasure deficit a single log odds ratio. -/
theorem symmetric_erasure {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    let p := coin ((1 - t) / 2)
    let q := coin ((1 + t) / 2)
    tv q (recover p (fun _ ↦ trueBit) q) = t ∧
      loss p (fun _ ↦ trueBit) q = t * Real.log ((1 + t) / (1 - t)) := by
  dsimp only
  have hp := coin_law (a := (1 - t) / 2) (by linarith) (by linarith)
  have hq := coin_law (a := (1 + t) / 2) (by linarith) (by linarith)
  rw [recover_erasure hp hq trueBit_isProbabilityOn, loss_erasure _ hp hq]
  have ha : 1 - (1 - t) / 2 = (1 + t) / 2 := by ring
  have hb : 1 - (1 + t) / 2 = (1 - t) / 2 := by ring
  simp only [tv, kl, Fintype.sum_bool, coin, Bool.false_eq_true, ite_false, ite_true, ha, hb]
  constructor
  · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    ring
  · have hpos : 0 < 1 + t := by linarith
    have hneg : 0 < 1 - t := by linarith
    rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0),
        div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [Real.log_div hpos.ne' hneg.ne', Real.log_div hneg.ne' hpos.ne']
    ring

/-- No larger universal coefficient can multiply squared recovery TV in nats. -/
theorem recovery_pinsker_optimal {c : ℝ} (hc : 2 < c) :
    ∃ p q : Bool → ℝ, IsProbabilityOn univ p ∧ (∀ x, 0 < p x) ∧ IsProbabilityOn univ q ∧
      0 < tv q (recover p (fun _ ↦ trueBit) q) ∧
      loss p (fun _ ↦ trueBit) q < c * tv q (recover p (fun _ ↦ trueBit) q) ^ 2 := by
  let t := (c - 2) / (2 * c)
  have hc0 : 0 < c := by linarith
  have ht : 0 < t := div_pos (by linarith) (by positivity)
  have ht' : t < 1 := (div_lt_iff₀ (by positivity : 0 < 2 * c)).2 (by linarith)
  have htc : t * c = (c - 2) / 2 := by dsimp [t]; field_simp
  refine ⟨coin ((1 - t) / 2), coin ((1 + t) / 2), coin_law (by linarith) (by linarith),
    fun x ↦ ?_, coin_law (by linarith) (by linarith), ?_⟩
  · cases x <;> simp [coin] <;> linarith
  · obtain ⟨he, hl⟩ := symmetric_erasure ht ht'
    rw [he, hl]
    refine ⟨ht, ?_⟩
    have hden : 0 < 1 - t := by linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 + t) hden)
    have hr : (1 + t) / (1 - t) - 1 < c * t := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hden]
      nlinarith only [mul_pos ht (show 0 < c - 2 - t * c by linarith)]
    nlinarith only [mul_lt_mul_of_pos_left (hlog.trans_lt hr) ht]

/-- At every prescribed interior TV error, complete erasure can lose arbitrarily many nats. -/
theorem unbounded_loss_at_fixed_tv {d : ℝ} (hd : 0 < d) (hd' : d < 1) (M : ℝ) :
    ∃ p q : Fin 3 → ℝ, IsProbabilityOn univ p ∧ (∀ i, 0 < p i) ∧ IsProbabilityOn univ q ∧
      tv q (recover p (fun _ ↦ trueBit) q) = d ∧ M < loss p (fun _ ↦ trueBit) q := by
  let s := (|M| + 1) / d
  let a := min (d / Real.exp s) ((1 - d) / 2)
  have ha : 0 < a := lt_min (div_pos hd (Real.exp_pos _)) (by linarith)
  have hroom : a ≤ (1 - d) / 2 := min_le_right _ _
  have hrest : 0 < 1 - d - a := by linarith
  let p : Fin 3 → ℝ := ![a, d, 1 - d - a]
  let q : Fin 3 → ℝ := ![a + d, 0, 1 - d - a]
  have hfull (i) : 0 < p i := by fin_cases i <;> simp [p] <;> linarith
  have hp : IsProbabilityOn univ p := by
    refine ⟨fun i _ ↦ (hfull i).le, ?_⟩
    simp [p, Fin.sum_univ_three]
    ring
  have hq : IsProbabilityOn univ q := by
    constructor
    · intro i _
      fin_cases i <;> simp [q] <;> linarith
    · simp [q, Fin.sum_univ_three]
      ring
  refine ⟨p, q, hp, hfull, hq, ?_, ?_⟩
  · rw [recover_erasure hp hq trueBit_isProbabilityOn]
    simp [tv, p, q, Fin.sum_univ_three, abs_of_pos hd]
  · rw [loss_erasure _ hp hq]
    have hscale : a * Real.exp s ≤ d := (le_div_iff₀ (Real.exp_pos _)).1 (min_le_left _ _)
    have hlog : s ≤ Real.log ((a + d) / a) :=
      (Real.le_log_iff_exp_le (div_pos (add_pos ha hd) ha)).2
        ((le_div_iff₀ ha).2 (by linarith [mul_comm a (Real.exp s)]))
    have hpos : 0 < s := div_pos (by positivity) hd
    have hlarge : M < d * s := by
      have hdscale : d * s = |M| + 1 := by dsimp [s]; field_simp
      rw [hdscale]
      linarith [le_abs_self M]
    have hresult := mul_le_mul_of_nonneg_left hlog (add_pos ha hd).le
    simp [kl, p, q, Fin.sum_univ_three, hrest.ne']
    nlinarith only [hresult, hlarge, mul_pos ha hpos]

end Witnesses

end

end DDF.FrontierDiscovery.QuantumChannelRedressAndPetzRecovery
