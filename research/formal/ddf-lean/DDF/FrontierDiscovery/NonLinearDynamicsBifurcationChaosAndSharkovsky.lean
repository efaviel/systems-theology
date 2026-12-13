import Mathlib

/-!
# Interval coverings, exact periods, and the logistic family

An interval that covers another has a compact subinterval mapping exactly onto it.
Repeated pullback realizes a finite itinerary. A single visit to the left interval
then distinguishes the exact period of a point forced by a three-cycle.
-/

namespace DDF.FrontierDiscovery.NonLinearDynamicsBifurcationChaosAndSharkovsky

open Set Function

noncomputable section

/-- Covering a nonempty compact interval forces a fixed point in that interval. -/
theorem interval_covering_fixed_point {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (h : Icc a b ⊆ f '' Icc a b) :
    ∃ x ∈ Icc a b, f x = x := by
  obtain ⟨p, hp, hfp⟩ := h (left_mem_Icc.mpr hab)
  obtain ⟨q, hq, hfq⟩ := h (right_mem_Icc.mpr hab)
  let g (x : ℝ) := f x - x
  have hg : ContinuousOn g (Icc a b) := hf.sub continuousOn_id
  have hp' : g p ≤ 0 := sub_nonpos.mpr (hfp.trans_le hp.1)
  have hq' : 0 ≤ g q := sub_nonneg.mpr (hq.2.trans_eq hfq.symm)
  rcases le_total p q with hpq | hqp
  · have hs := Icc_subset_Icc hp.1 hq.2
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc hpq (hg.mono hs) ⟨hp', hq'⟩
    exact ⟨x, hs hx, sub_eq_zero.mp he⟩
  · have hs := Icc_subset_Icc hq.1 hp.2
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc' hqp (hg.mono hs) ⟨hp', hq'⟩
    exact ⟨x, hs hx, sub_eq_zero.mp he⟩

/-- Between a hit of the lower level and a later hit of the upper level,
take the first upper hit and the last lower hit preceding it. -/
private theorem trim_crossing {β : Type*} [LinearOrder β] [TopologicalSpace β]
    [OrderClosedTopology β] {f : ℝ → β} (hf : Continuous f) {p q : ℝ}
    (hpq : p ≤ q) (hlevels : f p ≤ f q) :
    ∃ s t : ℝ, s ≤ t ∧ Icc s t ⊆ Icc p q ∧ f '' Icc s t = Icc (f p) (f q) := by
  let upper := Icc p q ∩ {x | f x = f q}
  have hu : IsCompact upper := isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨t, ht⟩ := hu.exists_isLeast ⟨q, right_mem_Icc.mpr hpq, rfl⟩
  obtain ⟨⟨hpt, htq⟩, hft⟩ := ht.1
  let lower := Icc p t ∩ {x | f x = f p}
  have hl : IsCompact lower := isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨s, hs⟩ := hl.exists_isGreatest ⟨p, left_mem_Icc.mpr hpt, rfl⟩
  obtain ⟨⟨hps, hst⟩, hfs⟩ := hs.1
  change f t = f q at hft
  change f s = f p at hfs
  refine ⟨s, t, hst, Icc_subset_Icc hps htq, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    constructor
    · by_contra! h
      obtain ⟨y, hy, he⟩ := intermediate_value_Icc hx.2 hf.continuousOn
        (show f p ∈ Icc (f x) (f t) from ⟨h.le, hlevels.trans_eq hft.symm⟩)
      have hys := hs.2 (show y ∈ lower from ⟨⟨hps.trans (hx.1.trans hy.1), hy.2⟩, he⟩)
      have hxs : x = s := le_antisymm (hy.1.trans hys) hx.1
      exact h.ne (hxs ▸ hfs)
    · by_contra! h
      obtain ⟨y, hy, he⟩ := intermediate_value_Icc hx.1 hf.continuousOn
        (show f q ∈ Icc (f s) (f x) from ⟨hfs.trans_le hlevels, h.le⟩)
      have hty := ht.2 (show y ∈ upper from ⟨⟨hps.trans hy.1, hy.2.trans (hx.2.trans htq)⟩, he⟩)
      have hxt : x = t := le_antisymm hx.2 (hty.trans hy.2)
      exact h.ne (hxt ▸ hft.symm)
  · rw [← hfs, ← hft]
    exact intermediate_value_Icc hst hf.continuousOn

/-- Every covered compact interval is the exact image of a compact subinterval. -/
theorem interval_covering_pullback {f : ℝ → ℝ} (hf : Continuous f) {a b u v : ℝ}
    (huv : u ≤ v) (h : Icc u v ⊆ f '' Icc a b) :
    ∃ s t : ℝ, s ≤ t ∧ Icc s t ⊆ Icc a b ∧ f '' Icc s t = Icc u v := by
  obtain ⟨p, hp, hfp⟩ := h (left_mem_Icc.mpr huv)
  obtain ⟨q, hq, hfq⟩ := h (right_mem_Icc.mpr huv)
  rcases le_total p q with hpq | hqp
  · obtain ⟨s, t, hst, hsub, him⟩ := trim_crossing hf hpq (hfp.trans_le (huv.trans_eq hfq.symm))
    exact ⟨s, t, hst, hsub.trans (Icc_subset_Icc hp.1 hq.2), by simpa only [hfp, hfq] using him⟩
  · let g : ℝ → ℝᵒᵈ := fun x => OrderDual.toDual (f x)
    have hg : Continuous g := hf
    have hgqp : g q ≤ g p := hfp.trans_le (huv.trans_eq hfq.symm)
    obtain ⟨s, t, hst, hsub, him⟩ := trim_crossing hg hqp hgqp
    refine ⟨s, t, hst, hsub.trans (Icc_subset_Icc hq.1 hp.2), ?_⟩
    ext y
    have he := Set.ext_iff.mp him (OrderDual.toDual y)
    change (y ∈ f '' Icc s t ↔ y ≤ f q ∧ f p ≤ y) at he
    simpa only [hfp, hfq, mem_Icc, and_comm] using he

private theorem covering_walk {f : ℝ → ℝ} (hf : Continuous f) (k : ℕ)
    (l r : ℕ → ℝ) (hne : l k ≤ r k)
    (hstep : ∀ j < k, Icc (l (j + 1)) (r (j + 1)) ⊆ f '' Icc (l j) (r j)) :
    ∃ s t : ℝ, s ≤ t ∧ (∀ x ∈ Icc s t, ∀ j ≤ k, f^[j] x ∈ Icc (l j) (r j)) ∧
      f^[k] '' Icc s t = Icc (l k) (r k) := by
  induction k generalizing l r with
  | zero =>
    exact ⟨l 0, r 0, hne, fun x hx j hj => by simpa [Nat.le_zero.mp hj] using hx, by simp⟩
  | succ k ih =>
    obtain ⟨u, v, huv, hpath, him⟩ := ih (fun j => l (j + 1)) (fun j => r (j + 1)) hne
      (fun j hj => hstep (j + 1) (by omega))
    have hsub : Icc u v ⊆ Icc (l 1) (r 1) := fun x hx => hpath x hx 0 (Nat.zero_le _)
    obtain ⟨s, t, hst, hstart, honto⟩ := interval_covering_pullback hf huv
      (hsub.trans (hstep 0 (by omega)))
    refine ⟨s, t, hst, ?_, ?_⟩
    · intro x hx j hj
      cases j with
      | zero => exact hstart hx
      | succ j =>
        have hfx : f x ∈ Icc u v := honto ▸ mem_image_of_mem f hx
        exact hpath (f x) hfx j (by omega)
    · rw [iterate_succ, image_comp, honto]
      exact him

/-- A closed covering walk realizes its entire itinerary, including its return. -/
theorem interval_covering_cycle {f : ℝ → ℝ} (hf : Continuous f) (k : ℕ)
    (l r : ℕ → ℝ) (hne : l 0 ≤ r 0) (hl : l k = l 0) (hr : r k = r 0)
    (hstep : ∀ j < k, Icc (l (j + 1)) (r (j + 1)) ⊆ f '' Icc (l j) (r j)) :
    ∃ x ∈ Icc (l 0) (r 0), (∀ j ≤ k, f^[j] x ∈ Icc (l j) (r j)) ∧ f^[k] x = x := by
  obtain ⟨s, t, hst, hpath, him⟩ := covering_walk hf k l r (by simpa only [hl, hr] using hne) hstep
  rw [hl, hr] at him
  have hsub : Icc s t ⊆ Icc (l 0) (r 0) := fun y hy => hpath y hy 0 (Nat.zero_le _)
  obtain ⟨x, hx, hfix⟩ := interval_covering_fixed_point hst (hf.iterate k).continuousOn
    (hsub.trans him.symm.subset)
  exact ⟨x, hsub hx, hpath x hx, hfix⟩

/-- The rising three-cycle gives a transition from left to right and both
outgoing transitions from the right. -/
theorem period_three_interval_covers {f : ℝ → ℝ} (hf : Continuous f) {a b c : ℝ}
    (hab : a < b) (hbc : b < c) (ha : f a = b) (hb : f b = c) (hc : f c = a) :
    Icc b c ⊆ f '' Icc a b ∧ Icc a b ∪ Icc b c ⊆ f '' Icc b c := by
  have hL := intermediate_value_Icc hab.le hf.continuousOn
  have hR := intermediate_value_Icc' hbc.le hf.continuousOn
  rw [ha, hb] at hL
  rw [hc, hb] at hR
  exact ⟨hL, (union_subset (Icc_subset_Icc_right hbc.le) (Icc_subset_Icc_left hab.le)).trans hR⟩

/-- For a period of length at least two, visit the right interval first and the
left interval once, on the final step before returning. The final value is
strictly below the common endpoint. -/
theorem period_three_symbolic_loop {f : ℝ → ℝ} (hf : Continuous f) {a b c : ℝ}
    (hab : a < b) (hbc : b < c) (ha : f a = b) (hb : f b = c) (hc : f c = a)
    (t : ℕ) (ht : 0 < t) :
    ∃ x ∈ Icc b c, (∀ j < t, f^[j] x ∈ Icc b c) ∧ f^[t] x ∈ Ico a b ∧
      f^[t + 1] x = x ∧ minimalPeriod f x = t + 1 := by
  obtain ⟨hLR, hR⟩ := period_three_interval_covers hf hab hbc ha hb hc
  let l (j : ℕ) := if j = t then a else b
  let r (j : ℕ) := if j = t then b else c
  have h0 : 0 ≠ t := Nat.ne_of_lt ht
  have hloop := interval_covering_cycle hf (t + 1) l r (by simpa [l, r, h0] using hbc.le)
    (by simp [l, h0]) (by simp [r, h0])
  have hstep : ∀ j < t + 1, Icc (l (j + 1)) (r (j + 1)) ⊆ f '' Icc (l j) (r j) := by
    intro j _
    by_cases hj : j = t
    · subst j
      simpa [l, r] using hLR
    · by_cases hj' : j + 1 = t
      · simpa [l, r, hj, hj'] using (subset_union_left (s := Icc a b) (t := Icc b c)).trans hR
      · simpa [l, r, hj, hj'] using (subset_union_right (s := Icc a b) (t := Icc b c)).trans hR
  obtain ⟨x, hx, hpath, hper⟩ := hloop hstep
  have hright (j : ℕ) (hj : j < t) : f^[j] x ∈ Icc b c := by
    simpa [l, r, hj.ne] using hpath j (by omega)
  have hleft : f^[t] x ∈ Icc a b := by simpa [l, r] using hpath t (by omega)
  have hstrict : f^[t] x < b := by
    apply lt_of_le_of_ne hleft.2
    intro he
    have hxc : x = c := by rwa [iterate_succ_apply', he, hb, eq_comm] at hper
    have hfx : f x = a := hxc ▸ hc
    rcases eq_or_lt_of_le (show 1 ≤ t by omega) with ht1 | ht1
    · rw [← ht1, iterate_one, hfx] at he
      exact hab.ne he
    · have h1 : b ≤ f x := (hright 1 ht1).1
      exact hab.not_ge (hfx ▸ h1)
  have hperiod : IsPeriodicPt f (t + 1) x := hper
  have hmpos := hperiod.minimalPeriod_pos (by omega)
  have hmle := hperiod.minimalPeriod_le (by omega)
  have hexact : minimalPeriod f x = t + 1 := by
    by_contra hne
    let j := t - minimalPeriod f x
    have hj : j < t := by dsimp [j]; omega
    have hsum : j + minimalPeriod f x = t := by dsimp [j]; omega
    have hsame : f^[t] x = f^[j] x := hsum ▸ iterate_add_minimalPeriod_eq
    exact hstrict.not_ge (hsame ▸ (hright j hj).1)
  exact ⟨x, by simpa [l, r, h0] using hx, hright, ⟨hleft.1, hstrict⟩, hper, hexact⟩

private theorem rising_cycle_all_periods {f : ℝ → ℝ} (hf : Continuous f) {a b c : ℝ}
    (hab : a < b) (hbc : b < c) (ha : f a = b) (hb : f b = c) (hc : f c = a)
    (n : ℕ) (hn : 0 < n) : ∃ x ∈ Icc a c, minimalPeriod f x = n := by
  cases n with
  | zero => omega
  | succ t =>
    by_cases ht : t = 0
    · subst t
      have hR := (period_three_interval_covers hf hab hbc ha hb hc).2
      obtain ⟨x, hx, he⟩ := interval_covering_fixed_point hbc.le hf.continuousOn
        (subset_union_right.trans hR)
      exact ⟨x, ⟨hab.le.trans hx.1, hx.2⟩, minimalPeriod_eq_one_iff_isFixedPt.mpr he⟩
    · obtain ⟨x, hx, _, _, _, he⟩ := period_three_symbolic_loop hf hab hbc ha hb hc t (by omega)
      exact ⟨x, ⟨hab.le.trans hx.1, hx.2⟩, he⟩

/-- Either orientation of a three-cycle forces every positive minimal period
inside the convex hull of the three points. Reflection handles the falling cycle. -/
theorem period_three_implies_all_periods {f : ℝ → ℝ} (hf : Continuous f) {a b c : ℝ}
    (hab : a < b) (hbc : b < c)
    (hcycle : (f a = b ∧ f b = c ∧ f c = a) ∨ (f c = b ∧ f b = a ∧ f a = c))
    (n : ℕ) (hn : 0 < n) : ∃ x ∈ Icc a c, minimalPeriod f x = n := by
  rcases hcycle with ⟨ha, hb, hc⟩ | ⟨hc, hb, ha⟩
  · exact rising_cycle_all_periods hf hab hbc ha hb hc n hn
  · let g (y : ℝ) := -f (-y)
    have hg : Continuous g := (hf.comp continuous_neg).neg
    obtain ⟨y, hy, hp⟩ := rising_cycle_all_periods hg (neg_lt_neg hbc) (neg_lt_neg hab)
      (by simp [g, hc]) (by simp [g, hb]) (by simp [g, ha]) n hn
    have hconj : Semiconj (fun z : ℝ => -z) g f := fun z => by simp [g]
    refine ⟨-y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, Eq.trans ?_ hp⟩
    apply minimalPeriod_eq_minimalPeriod_iff.mpr
    intro m
    have he := (hconj.iterate_right m) y
    change -(g^[m] y) = f^[m] (-y) at he
    change f^[m] (-y) = -y ↔ g^[m] y = y
    rw [← he, neg_inj]

/-- A single point of minimal period three suffices, with no ordering data
required from the caller. -/
theorem all_periods_of_minimalPeriod_three {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ}
    (hthree : minimalPeriod f x = 3) (n : ℕ) (hn : 0 < n) :
    ∃ w : ℝ, minimalPeriod f w = n := by
  let y := f x
  let z := f y
  have hreturn := isPeriodicPt_minimalPeriod f x
  rw [hthree] at hreturn
  change f z = x at hreturn
  have hxy : x ≠ y := by
    intro he
    have hone := minimalPeriod_eq_one_iff_isFixedPt.mpr (show IsFixedPt f x from he.symm)
    omega
  have hyz : y ≠ z := fun he => hxy (hreturn.symm.trans ((congrArg f he).symm.trans he.symm))
  have hxz : x ≠ z := fun he => hxy (hreturn.symm.trans (congrArg f he).symm)
  have force {a b c : ℝ} (hab : a < b) (hbc : b < c)
      (hs : (f a = b ∧ f b = c ∧ f c = a) ∨ (f c = b ∧ f b = a ∧ f a = c)) :
      ∃ w : ℝ, minimalPeriod f w = n := by
    obtain ⟨w, _, hw⟩ := period_three_implies_all_periods hf hab hbc hs n hn
    exact ⟨w, hw⟩
  rcases lt_or_gt_of_ne hxy with hxy | hyx
  · rcases lt_or_gt_of_ne hyz with hyz | hzy
    · exact force hxy hyz (Or.inl ⟨rfl, rfl, hreturn⟩)
    · rcases lt_or_gt_of_ne hxz with hxz | hzx
      · exact force hxz hzy (Or.inr ⟨rfl, hreturn, rfl⟩)
      · exact force hzx hxy (Or.inl ⟨hreturn, rfl, rfl⟩)
  · rcases lt_or_gt_of_ne hxz with hxz | hzx
    · exact force hyx hxz (Or.inr ⟨hreturn, rfl, rfl⟩)
    · rcases lt_or_gt_of_ne hyz with hyz | hzy
      · exact force hyz hzx (Or.inl ⟨rfl, hreturn, rfl⟩)
      · exact force hzy hyx (Or.inr ⟨rfl, rfl, hreturn⟩)

/-- One update of the quadratic logistic family. -/
def logistic (r x : ℝ) : ℝ := r * x * (1 - x)

theorem continuous_logistic (r : ℝ) : Continuous (logistic r) :=
  (continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id)

theorem logistic_fixed_point {r : ℝ} (hr : r ≠ 0) :
    logistic r (1 - 1 / r) = 1 - 1 / r := by
  unfold logistic
  field_simp
  ring

theorem logistic_hasDerivAt (r x : ℝ) :
    HasDerivAt (logistic r) (r * (1 - 2 * x)) x := by
  apply ((hasDerivAt_const_mul (x := x) r).mul ((hasDerivAt_id' x).const_sub 1)).congr_deriv
  ring

theorem logistic_fixed_point_multiplier {r : ℝ} (hr : r ≠ 0) :
    deriv (logistic r) (1 - 1 / r) = 2 - r := by
  rw [(logistic_hasDerivAt _ _).deriv]
  field_simp
  ring

/-- Magnitude of the multiplier on the nonzero fixed-point branch, including
the neutral multiplier at the period-doubling parameter. -/
theorem logistic_fixed_point_stability {r : ℝ} (hr : 1 < r) :
    (|deriv (logistic r) (1 - 1 / r)| < 1 ↔ r < 3) ∧
    (|deriv (logistic r) (1 - 1 / r)| = 1 ↔ r = 3) ∧
    (1 < |deriv (logistic r) (1 - 1 / r)| ↔ 3 < r) := by
  rw [logistic_fixed_point_multiplier (by linarith)]
  by_cases h : 2 ≤ r
  · rw [abs_of_nonpos (by linarith)]
    exact ⟨by constructor <;> intro <;> linarith, by constructor <;> intro <;> linarith,
      by constructor <;> intro <;> linarith⟩
  · rw [abs_of_pos (by linarith)]
    exact ⟨by constructor <;> intro <;> linarith, by constructor <;> intro <;> linarith,
      by constructor <;> intro <;> linarith⟩

/-- The exact error after one step factors into the old error and a continuous
multiplier whose value at the fixed point is the derivative. -/
private theorem logistic_error {r : ℝ} (hr : r ≠ 0) (x : ℝ) :
    let p := 1 - 1 / r
    |logistic r x - p| = |2 - r - r * (x - p)| * |x - p| := by
  dsimp only
  rw [← abs_mul]
  congr 1
  unfold logistic
  field_simp
  ring

open Filter
open scoped Topology

private theorem error_multiplier_limit (r : ℝ) :
    let p := 1 - 1 / r
    Tendsto (fun x : ℝ => |2 - r - r * (x - p)|) (𝓝 p) (𝓝 |2 - r|) := by
  let p := 1 - 1 / r
  have h : Continuous (fun x : ℝ => |2 - r - r * (x - p)|) := by fun_prop
  change Tendsto _ (𝓝 p) (𝓝 |2 - r|)
  simpa only [sub_self, mul_zero, sub_zero] using h.continuousAt.tendsto (x := p)

/-- Below the threshold, nearby iterates converge to the nonzero fixed point
with a uniform geometric bound on their errors. -/
theorem logistic_fixed_point_attracting {r : ℝ} (hlo : 1 < r) (hhi : r < 3) :
    let p := 1 - 1 / r
    ∃ q ∈ Ioo (0 : ℝ) 1, ∃ δ > 0, ∀ x : ℝ, |x - p| < δ →
      (∀ n : ℕ, |(logistic r)^[n] x - p| ≤ q ^ n * |x - p|) ∧
      Tendsto (fun n : ℕ => (logistic r)^[n] x) atTop (𝓝 p) := by
  let p := 1 - 1 / r
  have hmult : |2 - r| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  obtain ⟨q, hq, hq1⟩ := exists_between hmult
  have hq0 := (abs_nonneg _).trans_lt hq
  obtain ⟨δ, hδ, hlocal⟩ := Metric.eventually_nhds_iff.mp ((error_multiplier_limit r).eventually_lt_const hq)
  refine ⟨q, ⟨hq0, hq1⟩, δ, hδ, ?_⟩
  intro x hx
  have bound (n : ℕ) : |(logistic r)^[n] x - p| ≤ q ^ n * |x - p| := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hnear : |(logistic r)^[n] x - p| < δ :=
        (ih.trans (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hq0.le hq1.le))).trans_lt hx
      have hcoeff := (hlocal (by simpa only [Real.dist_eq] using hnear)).le
      rw [iterate_succ_apply', logistic_error (by linarith : r ≠ 0)]
      exact (mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left ih hq0.le).trans_eq (by rw [pow_succ', mul_assoc]))
  refine ⟨bound, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  apply squeeze_zero (fun n => dist_nonneg) bound
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const |x - p|

/-- Above the threshold a uniform neighborhood repels every point distinct
from the fixed point. Some iterate exits the neighborhood. -/
theorem logistic_fixed_point_repelling {r : ℝ} (hr : 3 < r) :
    let p := 1 - 1 / r
    ∃ δ > 0, ∀ x : ℝ, x ≠ p → ∃ n : ℕ, δ ≤ |(logistic r)^[n] x - p| := by
  let p := 1 - 1 / r
  have hmult : 1 < |2 - r| := by rw [abs_of_neg (by linarith)]; linarith
  obtain ⟨q, hq1, hq⟩ := exists_between hmult
  obtain ⟨δ, hδ, hlocal⟩ := Metric.eventually_nhds_iff.mp ((error_multiplier_limit r).eventually_const_lt hq)
  refine ⟨δ, hδ, ?_⟩
  intro x hx
  by_contra! hstay
  have grow (n : ℕ) : q ^ n * |x - p| ≤ |(logistic r)^[n] x - p| := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hcoeff := (hlocal (by simpa only [Real.dist_eq] using hstay n)).le
      rw [iterate_succ_apply', logistic_error (by linarith : r ≠ 0), pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans
        (mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _))
  have he : 0 < |x - p| := abs_pos.mpr (sub_ne_zero.mpr hx)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (δ / |x - p|) hq1
  exact ((div_lt_iff₀ he).mp hn).not_ge ((grow n).trans (hstay n).le)

/-- Factoring the second-return equation removes the fixed-point factor and
isolates the quadratic whose two roots form the new orbit. -/
theorem logistic_second_return_factor (r x : ℝ) :
    logistic r (logistic r x) - x =
      (logistic r x - x) * (r ^ 2 * x ^ 2 - r * (r + 1) * x + r + 1) := by
  unfold logistic
  ring

private theorem exchange_two_cycle_roots {r d : ℝ} (hr : r ≠ 0)
    (hd : d ^ 2 = (r - 3) * (r + 1)) :
    logistic r ((r + 1 + d) / (2 * r)) = (r + 1 - d) / (2 * r) := by
  unfold logistic
  field_simp
  nlinarith only [hd]

/-- Above three the two radical expressions are distinct and exchanged, so
each has minimal period two. -/
theorem logistic_period_two_orbit {r : ℝ} (hr : 3 < r) :
    let d := Real.sqrt ((r - 3) * (r + 1))
    let u := (r + 1 - d) / (2 * r)
    let v := (r + 1 + d) / (2 * r)
    u < v ∧ logistic r u = v ∧ logistic r v = u ∧
      minimalPeriod (logistic r) u = 2 ∧ minimalPeriod (logistic r) v = 2 := by
  dsimp only
  let d := Real.sqrt ((r - 3) * (r + 1))
  have hdisc : 0 < (r - 3) * (r + 1) := mul_pos (by linarith) (by linarith)
  have hd : 0 < d := Real.sqrt_pos.2 hdisc
  have hsq : d ^ 2 = (r - 3) * (r + 1) := Real.sq_sqrt hdisc.le
  let u := (r + 1 - d) / (2 * r)
  let v := (r + 1 + d) / (2 * r)
  have huv : u < v := (div_lt_div_iff_of_pos_right (by linarith : 0 < 2 * r)).2 (by linarith)
  have hru : r ≠ 0 := by linarith
  have hv : logistic r v = u := exchange_two_cycle_roots hru hsq
  have hu : logistic r u = v := by
    simpa [u, v, sub_eq_add_neg] using exchange_two_cycle_roots (d := -d) hru (by simpa using hsq)
  refine ⟨huv, hu, hv, minimalPeriod_eq_prime ?_ ?_, minimalPeriod_eq_prime ?_ ?_⟩
  · change logistic r (logistic r u) = u
    rw [hu, hv]
  · exact (hu.trans_ne huv.ne')
  · change logistic r (logistic r v) = v
    rw [hv, hu]
  · exact (hv.trans_ne huv.ne)

/-- For positive parameters, three is the sharp threshold for a real two-cycle. -/
theorem logistic_period_two_iff {r : ℝ} (hr : 0 < r) :
    (∃ x : ℝ, minimalPeriod (logistic r) x = 2) ↔ 3 < r := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hp, hnf⟩ := minimalPeriod_eq_prime_iff.mp hx
    change logistic r (logistic r x) = x at hp
    change logistic r x ≠ x at hnf
    have hf := logistic_second_return_factor r x
    rw [hp, sub_self, eq_comm, mul_eq_zero] at hf
    have hquad := hf.resolve_left (sub_ne_zero.mpr hnf)
    have hdisc : (2 * r * x - r - 1) ^ 2 = (r - 3) * (r + 1) := by
      linear_combination 4 * hquad
    by_contra! hle
    have hn : (r - 3) * (r + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have hz : (2 * r * x - r - 1) ^ 2 = 0 :=
      le_antisymm (hdisc.trans_le hn) (sq_nonneg _)
    have hr3 : r = 3 := by
      have hprod := hdisc.symm.trans hz
      rcases mul_eq_zero.mp hprod with h | h <;> linarith
    subst r
    have hroot := sq_eq_zero_iff.mp hz
    have hxval : x = 2 / 3 := by linarith
    apply hnf
    rw [hxval]
    norm_num [logistic]
  · intro h
    exact ⟨_, (logistic_period_two_orbit h).2.2.2.1⟩

/-- Squaring the sine sends angle doubling to one step of the parameter-four map. -/
theorem logistic_four_sine_double (θ : ℝ) :
    logistic 4 (Real.sin θ ^ 2) = Real.sin (2 * θ) ^ 2 := by
  rw [logistic, Real.sin_two_mul, ← Real.cos_sq']
  ring

private theorem sin_sq_strict {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ Real.pi / 2) :
    Real.sin u ^ 2 < Real.sin v ^ 2 := by
  have hsin := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hv huv
  have hnonneg := Real.sin_nonneg_of_nonneg_of_le_pi hu (by linarith [Real.pi_pos])
  exact (sq_lt_sq₀ hnonneg (hnonneg.trans hsin.le)).mpr hsin

/-- The angles π/9, 2π/9 and 4π/9 give an ordered, exact three-cycle. -/
theorem logistic_four_period_three_witness :
    let a := Real.sin (Real.pi / 9) ^ 2
    let b := Real.sin (2 * Real.pi / 9) ^ 2
    let c := Real.sin (4 * Real.pi / 9) ^ 2
    a < b ∧ b < c ∧ logistic 4 a = b ∧ logistic 4 b = c ∧ logistic 4 c = a ∧
      minimalPeriod (logistic 4) a = 3 := by
  dsimp only
  have hab : Real.sin (Real.pi / 9) ^ 2 < Real.sin (2 * Real.pi / 9) ^ 2 := by
    apply sin_sq_strict <;> linarith [Real.pi_pos]
  have hbc : Real.sin (2 * Real.pi / 9) ^ 2 < Real.sin (4 * Real.pi / 9) ^ 2 := by
    apply sin_sq_strict <;> linarith [Real.pi_pos]
  have ha : logistic 4 (Real.sin (Real.pi / 9) ^ 2) = Real.sin (2 * Real.pi / 9) ^ 2 := by
    rw [logistic_four_sine_double, show 2 * (Real.pi / 9) = 2 * Real.pi / 9 by ring]
  have hb : logistic 4 (Real.sin (2 * Real.pi / 9) ^ 2) = Real.sin (4 * Real.pi / 9) ^ 2 := by
    rw [logistic_four_sine_double, show 2 * (2 * Real.pi / 9) = 4 * Real.pi / 9 by ring]
  have hc : logistic 4 (Real.sin (4 * Real.pi / 9) ^ 2) = Real.sin (Real.pi / 9) ^ 2 := by
    rw [logistic_four_sine_double, show 2 * (4 * Real.pi / 9) = Real.pi - Real.pi / 9 by ring,
      Real.sin_pi_sub]
  refine ⟨hab, hbc, ha, hb, hc, minimalPeriod_eq_prime ?_ (ha.trans_ne hab.ne')⟩
  change logistic 4 (logistic 4 (logistic 4 _)) = _
  rw [ha, hb, hc]

/-- The logistic map at four realizes every positive minimal period on the unit interval. -/
theorem logistic_four_all_periods (n : ℕ) (hn : 0 < n) :
    ∃ x ∈ Icc (0 : ℝ) 1, minimalPeriod (logistic 4) x = n := by
  obtain ⟨hab, hbc, ha, hb, hc, _⟩ := logistic_four_period_three_witness
  obtain ⟨x, hx, hp⟩ := period_three_implies_all_periods (continuous_logistic 4)
    hab hbc (Or.inl ⟨ha, hb, hc⟩) n hn
  exact ⟨x, ⟨(sq_nonneg _).trans hx.1, hx.2.trans (Real.sin_sq_le_one _)⟩, hp⟩

end

end DDF.FrontierDiscovery.NonLinearDynamicsBifurcationChaosAndSharkovsky
