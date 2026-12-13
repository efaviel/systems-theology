import DDF.Physics.InformationThermodynamicsAndLife
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Exact copying with prescribed site error rates

A word records errors by true bits. Its all-false atom measures exact copying.
The two extremal laws use one uniform point on the unit circle. Common origins
nest the error arcs, while consecutive origins maximize their union.
-/

namespace DDF.FrontierDiscovery.AdversarialErrorCouplingEigenThreshold

open MeasureTheory Set
open DDF.Foundations.InformationAndCoding
open DDF.Physics.InformationThermodynamicsAndLife (nextMasterShare stationary_share_iff)
open scoped BigOperators

noncomputable section

variable {L : ℕ}

/-- An unrestricted joint law of the site error indicators. -/
abbrev CopyLaw (L : ℕ) := Source (Fin L → Bool)

/-- Probability that all sites copy correctly. -/
def exactCopy (p : CopyLaw L) : ℝ := p.mass (fun _ => false)

/-- Probability of error at one specified site. -/
def siteError (p : CopyLaw L) (i : Fin L) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w : Fin L → Bool => w i = true), p.mass w

/-- The largest measured error rate, for a nonempty word. -/
def maxError [NeZero L] (e : Fin L → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty e

/-- Every joint law satisfies both the union bound and each one-site bound. -/
theorem frechet_boole_bounds [NeZero L] (p : CopyLaw L) :
    exactCopy p ∈ Icc (max 0 (1 - ∑ i, siteError p i)) (1 - maxError (siteError p)) := by
  classical
  let clean : Fin L → Bool := fun _ => false
  let fail := fun w => if w = clean then 0 else p.mass w
  let hit := fun (w : Fin L → Bool) (i : Fin L) => if w i = true then p.mass w else 0
  have hn (w) : 0 ≤ p.mass w := p.weights_nonneg w
  have hm (i) : siteError p i = ∑ w, hit w i := Finset.sum_filter _ _
  have total : (∑ w, fail w) + exactCopy p = 1 := by
    have atom : exactCopy p = ∑ w, if w = clean then p.mass w else 0 := by simp [exactCopy, clean]
    rw [atom, ← Finset.sum_add_distrib, ← p.isProbabilityOn.2]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : w = clean <;> simp [fail, hw]
  have cover (w) : fail w ≤ ∑ i, hit w i := by
    by_cases hw : w = clean
    · simp [hw, fail, hit, clean]
    · obtain ⟨i, hi⟩ : ∃ i, w i = true := by
        by_contra! h
        exact hw (funext fun i => by simpa [clean] using h i)
      have oneSite := Finset.single_le_sum (s := Finset.univ) (f := hit w)
        (fun j _ => ite_nonneg (hn w) le_rfl) (Finset.mem_univ i)
      simpa [fail, hw, hit, hi] using oneSite
  have unionBound : (∑ w, fail w) ≤ ∑ i, siteError p i := by
    simp_rw [hm]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun w _ => cover w
  have siteBound (i) : siteError p i ≤ ∑ w, fail w := by
    rw [hm]
    apply Finset.sum_le_sum
    intro w _
    by_cases hw : w = clean
    · simp [hw, hit, fail, clean]
    · cases hi : w i <;> simp [hit, fail, hw, hi, hn]
  refine ⟨max_le (hn clean) (by linarith), ?_⟩
  have hmax : maxError (siteError p) ≤ ∑ w, fail w :=
    Finset.sup'_le _ _ fun i _ => siteBound i
  linarith

private abbrev Circle := UnitAddCircle

private theorem circle_volume : volume.real (univ : Set Circle) = 1 := by
  simp [Measure.real]

/-- A half-open real interval projected modulo one. -/
private def arc (a b : ℝ) : Set Circle := ((↑) : ℝ → Circle) '' Ioc a b

private theorem arc_chart {a b : ℝ} (hb : b ≤ a + 1) :
    arc a b = {x | ((AddCircle.equivIoc 1 a x : Ioc a (a + 1)) : ℝ) ≤ b} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change ((AddCircle.equivIoc 1 a (y : Circle) : Ioc a (a + 1)) : ℝ) ≤ b
    rw [AddCircle.equivIoc_coe_eq ⟨hy.1, hy.2.trans hb⟩]
    exact hy.2
  · intro hx
    exact ⟨_, ⟨(AddCircle.equivIoc 1 a x).property.1, hx⟩, AddCircle.coe_equivIoc⟩

private theorem arc_full {a b : ℝ} (hb : a + 1 ≤ b) : arc a b = univ :=
  eq_univ_of_univ_subset <| (AddCircle.coe_image_Ioc_eq 1 a) ▸
    image_mono (Ioc_subset_Ioc_right hb)

private theorem measurableSet_arc (a b : ℝ) : MeasurableSet (arc a b) := by
  rcases le_total b (a + 1) with hb | hb
  · rw [arc_chart hb]
    exact measurableSet_le (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 a).measurable)
      measurable_const
  · rw [arc_full hb]
    exact MeasurableSet.univ

/-- Wrapping preserves length up to a full turn, then the arc covers the circle. -/
private theorem arc_volume {a b : ℝ} (hab : a ≤ b) :
    volume.real (arc a b) = min 1 (b - a) := by
  rcases le_total b (a + 1) with hb | hb
  · have hs : ((↑) : ℝ → Circle) ⁻¹' arc a b ∩ Ioc a (a + 1) = Ioc a b := by
      ext x
      constructor
      · rintro ⟨hx, hx'⟩
        rw [mem_preimage, arc_chart hb] at hx
        change ((AddCircle.equivIoc 1 a (x : Circle) : Ioc a (a + 1)) : ℝ) ≤ b at hx
        rw [AddCircle.equivIoc_coe_eq hx'] at hx
        exact ⟨hx'.1, hx⟩
      · intro hx
        exact ⟨⟨x, hx, rfl⟩, hx.1, hx.2.trans hb⟩
    change (volume (arc a b)).toReal = _
    rw [AddCircle.add_projection_respects_measure 1 a (measurableSet_arc a b)]
    rw [hs, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), min_eq_right (by linarith)]
  · rw [arc_full hb, circle_volume, min_eq_left (by linarith)]

/-- Read a circle sample as a Boolean word by testing membership in each event. -/
private def pattern (A : Fin L → Set Circle) (x : Circle) (i : Fin L) : Bool :=
  open Classical in decide (x ∈ A i)

private theorem pattern_measurable {A : Fin L → Set Circle} (hA : ∀ i, MeasurableSet (A i)) :
    Measurable (pattern A) := by
  apply Measurable.of_eval
  intro i
  apply measurable_to_bool
  simpa [pattern, Set.preimage] using hA i

/-- The mass of each Boolean word is the length of its cell on the circle. -/
private def circleLaw (A : Fin L → Set Circle) (hA : ∀ i, MeasurableSet (A i)) : CopyLaw L :=
  Source.ofMass (fun w => volume.real (pattern A ⁻¹' {w})) <| by
    refine ⟨fun _ _ => measureReal_nonneg, ?_⟩
    rw [sum_measureReal_preimage_singleton Finset.univ
      (fun w _ => pattern_measurable hA (measurableSet_singleton w))]
    simpa using circle_volume

private theorem circleLaw_mass {A : Fin L → Set Circle} (hA : ∀ i, MeasurableSet (A i)) :
    (circleLaw A hA).mass = fun w => volume.real (pattern A ⁻¹' {w}) :=
  Source.mass_ofMass _ _

private theorem circleLaw_siteError {A : Fin L → Set Circle} (hA : ∀ i, MeasurableSet (A i))
    (i : Fin L) : siteError (circleLaw A hA) i = volume.real (A i) := by
  classical
  simp only [siteError, circleLaw_mass]
  rw [sum_measureReal_preimage_singleton _
    (fun w _ => pattern_measurable hA (measurableSet_singleton w))]
  congr 1
  ext x
  simp [pattern]

private theorem circleLaw_exactCopy {A : Fin L → Set Circle} (hA : ∀ i, MeasurableSet (A i)) :
    exactCopy (circleLaw A hA) = 1 - volume.real (⋃ i, A i) := by
  have cell : pattern A ⁻¹' {fun _ => false} = (⋃ i, A i)ᶜ := by
    ext x
    simp [pattern, funext_iff]
  simp only [exactCopy, circleLaw_mass, cell, measureReal_compl (MeasurableSet.iUnion hA),
    circle_volume]

/-- Assign each site an error arc of its prescribed length with the given origin. -/
def arcCoupling (e origin : Fin L → ℝ) : CopyLaw L :=
  circleLaw (fun i => arc (origin i) (origin i + e i)) (fun _ => measurableSet_arc _ _)

theorem arcCoupling_marginals {e : Fin L → ℝ} (he : ∀ i, e i ∈ Icc 0 1) (origin : Fin L → ℝ) :
    siteError (arcCoupling e origin) = e := by
  funext i
  rw [arcCoupling, circleLaw_siteError, arc_volume (le_add_of_nonneg_right (he i).1)]
  simpa using min_eq_right (he i).2

/-- Starting every arc at zero makes the error union exactly the largest arc. -/
theorem nested_exactCopy [NeZero L] {e : Fin L → ℝ} (he : ∀ i, e i ∈ Icc 0 1) :
    exactCopy (arcCoupling e (fun _ => 0)) = 1 - maxError e := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty e
  change maxError e = e k at hk
  have union_eq : (⋃ i, arc 0 (e i)) = arc 0 (e k) := by
    apply Subset.antisymm
    · refine iUnion_subset fun i => image_mono (Ioc_subset_Ioc_right ?_)
      rw [← hk]
      exact Finset.le_sup' e (Finset.mem_univ i)
    · exact subset_iUnion (fun i => arc 0 (e i)) k
  rw [arcCoupling, circleLaw_exactCopy]
  simp only [zero_add, union_eq, arc_volume (he k).1, sub_zero, min_eq_right (he k).2, hk]

/-- The next error arc starts at the sum of the preceding site error rates. -/
def consecutiveOrigin (e : Fin L → ℝ) (i : Fin L) : ℝ := Fin.partialSum e i.castSucc

private theorem union_consecutive_intervals {f : Fin (L + 1) → ℝ} (hf : Monotone f) :
    (⋃ i : Fin L, Ioc (f i.castSucc) (f i.succ)) = Ioc (f 0) (f (Fin.last L)) := by
  apply Subset.antisymm
  · exact iUnion_subset fun i => Ioc_subset_Ioc (hf (Fin.zero_le _)) (hf (Fin.le_last _))
  · intro x hx
    by_contra h
    have past (j : Fin (L + 1)) : f j < x := by
      induction j using Fin.induction with
      | zero => exact hx.1
      | succ i ih =>
        exact lt_of_not_ge fun hi => h (mem_iUnion.mpr ⟨i, ih, hi⟩)
    exact (past (Fin.last L)).not_ge hx.2

/-- Consecutive arcs are disjoint before wrapping. Once their lengths total one,
they cover the circle. Both regimes follow from projecting the same interval. -/
theorem consecutive_exactCopy {e : Fin L → ℝ} (hn : ∀ i, 0 ≤ e i) :
    exactCopy (arcCoupling e (consecutiveOrigin e)) = max 0 (1 - ∑ i, e i) := by
  have mono : Monotone (Fin.partialSum e) := Fin.monotone_iff_le_succ.mpr fun i => by
    rw [Fin.partialSum_succ]
    exact le_add_of_nonneg_right (hn i)
  have last_cut : Fin.partialSum e (Fin.last L) = ∑ i, e i := by
    change ((List.ofFn e).take L).sum = _
    rw [List.take_of_length_le (by simp), List.sum_ofFn]
  have union_eq : (⋃ i, arc (consecutiveOrigin e i) (consecutiveOrigin e i + e i)) =
      arc 0 (∑ i, e i) := by
    simp only [arc, consecutiveOrigin, ← Fin.partialSum_succ, ← image_iUnion,
      union_consecutive_intervals mono, Fin.partialSum_zero, last_cut]
  rw [arcCoupling, circleLaw_exactCopy, union_eq, arc_volume (Finset.sum_nonneg fun i _ => hn i),
    sub_zero]
  by_cases h : (∑ i, e i) ≤ 1
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
  · rw [min_eq_left (le_of_not_ge h), max_eq_left (sub_nonpos.mpr (le_of_not_ge h)), sub_self]

/-- Mixing two joint laws with the same marginals preserves every marginal
and mixes their exact-copy probabilities with the same two weights. -/
theorem convex_attainable (e : Fin L → ℝ) :
    Convex ℝ (exactCopy '' {p : CopyLaw L | siteError p = e}) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
  let mix : CopyLaw L := Convexity.convexCombPair a b ha hb hab p q
  have mass (w) : mix.mass w = a * p.mass w + b * q.mass w := by
    simp [mix, Source.mass, Convexity.StdSimplex.weights_convexCombPair]
  refine ⟨mix, ?_, mass _⟩
  change siteError mix = e
  funext i
  have hp' := congrFun (show siteError p = e from hp) i
  have hq' := congrFun (show siteError q = e from hq) i
  simp only [siteError, mass, Finset.sum_add_distrib, ← Finset.mul_sum]
  change a * siteError p i + b * siteError q i = e i
  rw [hp', hq', ← add_mul, hab, one_mul]

/-- The exact attainable set for unrestricted joint Boolean error laws. -/
theorem retention_range_over_copy_couplings [NeZero L] {e : Fin L → ℝ}
    (he : ∀ i, e i ∈ Icc 0 1) :
    exactCopy '' {p : CopyLaw L | siteError p = e} =
      Icc (max 0 (1 - ∑ i, e i)) (1 - maxError e) := by
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    simpa only [show siteError p = e from hp] using frechet_boole_bounds p
  · intro Q hQ
    rw [← segment_eq_Icc (hQ.1.trans hQ.2)] at hQ
    exact (convex_attainable e).segment_subset
      ⟨_, arcCoupling_marginals he _, consecutive_exactCopy (fun i => (he i).1)⟩
      ⟨_, arcCoupling_marginals he _, nested_exactCopy he⟩ hQ

/-- A positive stationary master fraction for the no-return selection update. -/
def PositiveStationary (σ : ℝ) (p : CopyLaw L) : Prop :=
  ∃ x ∈ Ioc (0 : ℝ) 1, nextMasterShare σ (exactCopy p) x = x

theorem positiveStationary_iff {σ : ℝ} (hσ : 1 < σ) (p : CopyLaw L) :
    PositiveStationary σ p ↔ 1 < σ * exactCopy p := by
  have hd := sub_pos.mpr hσ
  constructor
  · rintro ⟨x, hx, hfix⟩
    have hxQ := (eq_div_iff hd.ne').mp ((stationary_share_iff hσ hx.1).mp hfix)
    linarith [mul_pos hx.1 hd]
  · intro hQ
    have hx := div_pos (sub_pos.mpr hQ) hd
    refine ⟨_, ⟨hx, (div_le_one hd).mpr ?_⟩, (stationary_share_iff hσ hx).mpr rfl⟩
    have hle : exactCopy p ≤ 1 := p.isProbabilityOn.le_one (Finset.mem_univ _)
    linarith [mul_le_of_le_one_right (zero_lt_one.trans hσ).le hle]

/-- Robust retention is determined by the consecutive-arc coupling. -/
theorem positive_stationary_for_every_coupling_iff [NeZero L] {e : Fin L → ℝ}
    (he : ∀ i, e i ∈ Icc 0 1) {σ : ℝ} (hσ : 1 < σ) :
    (∀ p : CopyLaw L, siteError p = e → PositiveStationary σ p) ↔
      1 < σ * max 0 (1 - ∑ i, e i) := by
  constructor
  · intro h
    have hlow := (positiveStationary_iff hσ _).mp
      (h _ (arcCoupling_marginals he (consecutiveOrigin e)))
    rwa [consecutive_exactCopy (fun i => (he i).1)] at hlow
  · intro h p hp
    have hb := frechet_boole_bounds p
    rw [hp] at hb
    exact (positiveStationary_iff hσ p).mpr
      (h.trans_le (mul_le_mul_of_nonneg_left hb.1 (zero_lt_one.trans hσ).le))

/-- Possible retention is determined by the nested-arc coupling. -/
theorem positive_stationary_for_some_coupling_iff [NeZero L] {e : Fin L → ℝ}
    (he : ∀ i, e i ∈ Icc 0 1) {σ : ℝ} (hσ : 1 < σ) :
    (∃ p : CopyLaw L, siteError p = e ∧ PositiveStationary σ p) ↔
      1 < σ * (1 - maxError e) := by
  constructor
  · rintro ⟨p, hp, h⟩
    have hb := frechet_boole_bounds p
    rw [hp] at hb
    exact ((positiveStationary_iff hσ p).mp h).trans_le
      (mul_le_mul_of_nonneg_left hb.2 (zero_lt_one.trans hσ).le)
  · intro h
    refine ⟨_, arcCoupling_marginals he (fun _ => 0), (positiveStationary_iff hσ _).mpr ?_⟩
    rwa [nested_exactCopy he]

end

end DDF.FrontierDiscovery.AdversarialErrorCouplingEigenThreshold
