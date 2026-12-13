import DDF.Physics.ThermodynamicsEntropyAndArrowOfTime
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Work fluctuations on finite path spaces

The dimensionless entropy production on a forward path is `β * (W ω - ΔF)`.
Jarzynski normalization constrains the forward law. Strict Jensen identifies
the equality case of the mean work bound even when some paths have zero mass.
A path reversal with local detailed balance yields Crooks' relation for work
histograms. A pair of Gibbs ensembles with reciprocal transitions supplies
such a reversal from microscopic data.
-/

namespace DDF.DeepReality.NonEquilibriumFluctuationTheorems

open Finset
open DDF.Foundations.InformationAndCoding (IsProbabilityOn)

noncomputable section

variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]

/-- Expectation of a real observable under finite path weights. -/
def mean (p X : Ω → ℝ) : ℝ := ∑ ω, p ω * X ω

/-- Probability of an event, including events of probability zero. -/
def eventMass (p : Ω → ℝ) (A : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω, if A ω then p ω else 0

/-- The probability mass of an exact work value. -/
def workMass (p W : Ω → ℝ) (w : ℝ) : ℝ := eventMass p (fun ω ↦ W ω = w)

/-- Exponential reweighting of forward paths, expressed in forward coordinates. -/
def tiltedMass (p W : Ω → ℝ) (β ΔF : ℝ) (ω : Ω) : ℝ :=
  p ω * Real.exp (-(β * (W ω - ΔF)))

/-- The integral fluctuation relation for the dissipated work. -/
def Jarzynski (p W : Ω → ℝ) (β ΔF : ℝ) : Prop :=
  mean p (fun ω ↦ Real.exp (-(β * (W ω - ΔF)))) = 1

section Forward

variable {p W : Ω → ℝ} {β ΔF : ℝ}

/-- The centered normalization and the usual exponential work identity are equivalent. -/
theorem jarzynski_iff_exp_work :
    Jarzynski p W β ΔF ↔ mean p (fun ω ↦ Real.exp (-(β * W ω))) = Real.exp (-(β * ΔF)) := by
  have hshift : mean p (fun ω ↦ Real.exp (-(β * (W ω - ΔF)))) =
      mean p (fun ω ↦ Real.exp (-(β * W ω))) * Real.exp (β * ΔF) := by
    have hpoint (ω : Ω) : Real.exp (-(β * (W ω - ΔF))) =
        Real.exp (-(β * W ω)) * Real.exp (β * ΔF) := by
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)
    simp only [mean, hpoint, sum_mul, mul_assoc]
  rw [Jarzynski, hshift, ← eq_div_iff (Real.exp_pos _).ne', one_div, Real.exp_neg]

theorem mean_eq_of_constant_on_support (hp : IsProbabilityOn univ p)
    {X : Ω → ℝ} {c : ℝ} (hX : ∀ ω, 0 < p ω → X ω = c) : mean p X = c := by
  calc
    mean p X = ∑ ω, p ω * c := by
      apply sum_congr rfl
      intro ω _
      rcases (hp.1 ω (mem_univ ω)).eq_or_lt with hz | hpos
      · simp [← hz]
      · rw [hX ω hpos]
    _ = c := by rw [← sum_mul, hp.2, one_mul]

private theorem mean_neg_dissipation (hp : IsProbabilityOn univ p) :
    mean p (fun ω ↦ -(β * (W ω - ΔF))) = -(β * (mean p W - ΔF)) := by
  calc
    _ = ∑ ω, (-β * (p ω * W ω) + (β * ΔF) * p ω) := by
      apply sum_congr rfl
      intro ω _
      ring
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp.2, mean]; ring

/-- Jensen's exponential moment bound for arbitrary finite path observables. -/
theorem exp_mean_le_mean_exp (hp : IsProbabilityOn univ p) (X : Ω → ℝ) :
    Real.exp (mean p X) ≤ mean p (fun ω ↦ Real.exp (X ω)) := by
  simpa only [mean, smul_eq_mul] using
    (strictConvexOn_exp.convexOn.map_sum_le (p := X) hp.1 hp.2 (fun _ _ ↦ Set.mem_univ _))

/-- Strict convexity pins every populated path to the mean at equality. -/
theorem exp_mean_eq_mean_exp_iff (hp : IsProbabilityOn univ p) (X : Ω → ℝ) :
    Real.exp (mean p X) = mean p (fun ω ↦ Real.exp (X ω)) ↔
      ∀ ω, 0 < p ω → X ω = mean p X := by
  simpa only [mean, smul_eq_mul, mem_univ, forall_const,
    (hp.1 _ (mem_univ _)).lt_iff_ne', ne_eq] using
    (strictConvexOn_exp.map_sum_eq_iff' (p := X) hp.1 hp.2 (fun _ _ ↦ Set.mem_univ _))

/-- Nonnegative mean dissipated work follows from Jarzynski and Jensen. -/
theorem second_law (hp : IsProbabilityOn univ p) (hβ : 0 < β)
    (hJ : Jarzynski p W β ΔF) : ΔF ≤ mean p W := by
  have h := exp_mean_le_mean_exp hp (fun ω ↦ -(β * (W ω - ΔF)))
  rw [mean_neg_dissipation hp, hJ, Real.exp_le_one_iff] at h
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hβ).mp (neg_nonpos.mp h))

/-- Reversibility in work statistics is equivalent to equality in the second law. -/
theorem second_law_eq_iff (hp : IsProbabilityOn univ p) (hβ : 0 < β)
    (hJ : Jarzynski p W β ΔF) :
    mean p W = ΔF ↔ ∀ ω, 0 < p ω → W ω = ΔF := by
  refine ⟨fun heq ↦ ?_, mean_eq_of_constant_on_support hp⟩
  have hmean : mean p (fun ω ↦ -(β * (W ω - ΔF))) = 0 := by
    rw [mean_neg_dissipation hp, heq, sub_self, mul_zero, neg_zero]
  have he := (exp_mean_eq_mean_exp_iff hp (fun ω ↦ -(β * (W ω - ΔF)))).mp
    (by rw [hmean, Real.exp_zero, hJ])
  intro ω hω
  have hz := he ω hω
  rw [hmean, neg_eq_zero, mul_eq_zero] at hz
  exact sub_eq_zero.mp (hz.resolve_left hβ.ne')

/-- A single populated path with nonzero dissipation forces strict mean loss. -/
theorem second_law_strict_iff (hp : IsProbabilityOn univ p) (hβ : 0 < β)
    (hJ : Jarzynski p W β ΔF) :
    ΔF < mean p W ↔ ∃ ω, 0 < p ω ∧ W ω ≠ ΔF := by
  rw [(second_law hp hβ hJ).lt_iff_ne']
  exact (second_law_eq_iff hp hβ hJ).not.trans (by push Not; rfl)

/-- The forward identity is exactly normalization of the exponentially tilted law. -/
theorem jarzynski_iff_tilted_probability (hp : IsProbabilityOn univ p) :
    Jarzynski p W β ΔF ↔ IsProbabilityOn univ (tiltedMass p W β ΔF) :=
  ⟨fun hJ ↦ ⟨fun ω hω ↦ mul_nonneg (hp.1 ω hω) (Real.exp_pos _).le, hJ⟩, fun h ↦ h.2⟩

/-- A deficit of at least `a` has forward probability at most `exp (-(β * a))`.
For a positive deficit this gives an exponentially decreasing bound. -/
theorem work_deficit_tail (hp : IsProbabilityOn univ p) (hβ : 0 < β)
    (hJ : Jarzynski p W β ΔF) (a : ℝ) :
    eventMass p (fun ω ↦ W ω ≤ ΔF - a) ≤ Real.exp (-(β * a)) := by
  classical
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  calc
    _ = ∑ ω, (if W ω ≤ ΔF - a then p ω else 0) * Real.exp (β * a) := by
      rw [eventMass, sum_mul]
    _ ≤ mean p (fun ω ↦ Real.exp (-(β * (W ω - ΔF)))) := by
      apply sum_le_sum
      intro ω _
      have hω := hp.1 ω (mem_univ ω)
      split_ifs with h
      · apply mul_le_mul_of_nonneg_left _ hω
        apply Real.exp_le_exp.mpr
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (by linarith) hβ.le
      · simpa using mul_nonneg hω (Real.exp_pos (-(β * (W ω - ΔF)))).le
    _ = 1 := hJ

end Forward

section Reversal

variable {p W : Ω → ℝ} {q V : Γ → ℝ} {β ΔF : ℝ} {rev : Ω ≃ Γ}

/-- Local detailed balance without division, including kinetically forbidden paths.
The work observable changes sign under the specified microscopic reversal. -/
structure PathBalance (rev : Ω ≃ Γ) (p W : Ω → ℝ) (q V : Γ → ℝ) (β ΔF : ℝ) : Prop where
  reverse_work : ∀ ω, V (rev ω) = -W ω
  balance : ∀ ω, p ω = q (rev ω) * Real.exp (β * (W ω - ΔF))

omit [Fintype Ω] [Fintype Γ] in
/-- Detailed balance determines the reverse path mass uniquely in forward coordinates. -/
theorem PathBalance.reverse_mass (h : PathBalance rev p W q V β ΔF) (ω : Ω) :
    q (rev ω) = tiltedMass p W β ΔF ω := by
  rw [tiltedMass, h.balance ω, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Jarzynski follows by summing detailed balance against a normalized reverse law. -/
theorem PathBalance.jarzynski (h : PathBalance rev p W q V β ΔF)
    (hq : IsProbabilityOn univ q) : Jarzynski p W β ΔF := by
  change ∑ ω, tiltedMass p W β ΔF ω = 1
  simpa only [← h.reverse_mass] using (rev.sum_comp q).trans hq.2

omit [Fintype Ω] in
/-- Exponential tilting constructs a partner law on the same path labels. -/
theorem tilted_pathBalance (p W : Ω → ℝ) (β ΔF : ℝ) :
    PathBalance (Equiv.refl Ω) p W (tiltedMass p W β ΔF) (fun ω ↦ -W ω) β ΔF := by
  refine ⟨fun _ ↦ rfl, fun ω ↦ ?_⟩
  change p ω = (p ω * Real.exp (-(β * (W ω - ΔF)))) * Real.exp (β * (W ω - ΔF))
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Once reverse paths use forward labels and negated work, Jarzynski is
equivalent to existence of a unique normalized partner satisfying local balance. -/
theorem jarzynski_iff_unique_reverse (hp : IsProbabilityOn univ p) :
    Jarzynski p W β ΔF ↔ ∃! q : Ω → ℝ, IsProbabilityOn univ q ∧
      PathBalance (Equiv.refl Ω) p W q (fun ω ↦ -W ω) β ΔF := by
  constructor
  · intro hJ
    refine ⟨tiltedMass p W β ΔF, ⟨(jarzynski_iff_tilted_probability hp).mp hJ,
      tilted_pathBalance p W β ΔF⟩, ?_⟩
    intro q hq
    funext ω
    exact hq.2.reverse_mass ω
  · rintro ⟨q, ⟨hq, h⟩, _⟩
    exact h.jarzynski hq

/-- Summing path balance over a work fiber gives a division-free histogram identity. -/
theorem PathBalance.crooks_mass (h : PathBalance rev p W q V β ΔF) (w : ℝ) :
    workMass p W w = workMass q V (-w) * Real.exp (β * (w - ΔF)) := by
  classical
  unfold workMass eventMass
  rw [← rev.sum_comp (fun γ ↦ if V γ = -w then q γ else 0), sum_mul]
  apply sum_congr rfl
  intro ω _
  simp only [h.reverse_work, neg_inj]
  by_cases hw : W ω = w
  · simp only [ite_eq_left hw]
    simpa only [hw] using h.balance ω
  · simp [hw]

/-- Matched work bins have identical support, including absent work values. -/
theorem PathBalance.workMass_eq_zero_iff (h : PathBalance rev p W q V β ΔF) (w : ℝ) :
    workMass p W w = 0 ↔ workMass q V (-w) = 0 := by
  rw [h.crooks_mass, mul_eq_zero]
  simp [Real.exp_ne_zero]

/-- Crooks' ratio is defined on each populated reverse work bin. -/
theorem PathBalance.crooks_ratio (h : PathBalance rev p W q V β ΔF) {w : ℝ}
    (hw : 0 < workMass q V (-w)) :
    workMass p W w / workMass q V (-w) = Real.exp (β * (w - ΔF)) := by
  apply (div_eq_iff hw.ne').mpr
  rw [h.crooks_mass, mul_comm]

/-- At a specified deficit the suppression relative to the conjugate reverse bin is exact. -/
theorem PathBalance.deficit_mass (h : PathBalance rev p W q V β ΔF) (a : ℝ) :
    workMass p W (ΔF - a) = workMass q V (a - ΔF) * Real.exp (-(β * a)) := by
  convert h.crooks_mass (ΔF - a) using 1
  ring_nf

end Reversal

section Gibbs

open DDF.Foundations.InformationAndCoding (channelJoint channelJoint_isProbabilityOn)

/-- Canonical partition function for energy levels with counting measure. -/
def partition (E : Ω → ℝ) (β : ℝ) : ℝ := ∑ i, Real.exp (-(β * E i))

theorem partition_pos [Nonempty Ω] (E : Ω → ℝ) (β : ℝ) : 0 < partition E β :=
  sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty

/-- Helmholtz free energy at inverse temperature `β`. -/
def freeEnergy (E : Ω → ℝ) (β : ℝ) : ℝ := -Real.log (partition E β) / β

/-- Canonical equilibrium mass for a single microstate. -/
def gibbsMass (E : Ω → ℝ) (β : ℝ) (i : Ω) : ℝ := Real.exp (-(β * E i)) / partition E β

theorem gibbsMass_probability [Nonempty Ω] (E : Ω → ℝ) (β : ℝ) :
    IsProbabilityOn univ (gibbsMass E β) := by
  have hZ := partition_pos E β
  refine ⟨fun i _ ↦ (div_pos (Real.exp_pos _) hZ).le, ?_⟩
  simp only [gibbsMass, ← sum_div]
  exact div_self hZ.ne'

theorem gibbsMass_eq_exp [Nonempty Ω] (E : Ω → ℝ) {β : ℝ} (hβ : 0 < β) (i : Ω) :
    gibbsMass E β i = Real.exp (β * (freeEnergy E β - E i)) := by
  have he : β * (freeEnergy E β - E i) = -(β * E i) - Real.log (partition E β) := by
    unfold freeEnergy
    field_simp [hβ.ne']
    ring
  rw [he, Real.exp_sub, Real.exp_log (partition_pos E β)]
  rfl

/-- A pair records an equilibrium starting state and its endpoint after driving. -/
def gibbsPaths (E : Ω → ℝ) (β : ℝ) (K : Ω → Γ → ℝ) : Ω × Γ → ℝ :=
  channelJoint (gibbsMass E β) K

/-- Work in an isolated driven transition is the measured change in energy. -/
def energyWork (E₀ : Ω → ℝ) (E₁ : Γ → ℝ) (z : Ω × Γ) : ℝ := E₁ z.2 - E₀ z.1

theorem gibbsPaths_probability [Nonempty Ω] (E : Ω → ℝ) (β : ℝ) {K : Ω → Γ → ℝ}
    (hK : ∀ i, IsProbabilityOn univ (K i)) : IsProbabilityOn univ (gibbsPaths E β K) :=
  channelJoint_isProbabilityOn (gibbsMass_probability E β) hK

variable [Nonempty Ω] [Nonempty Γ]

/-- Forward and reverse conditional transition weights agree on paired endpoints.
The Gibbs factors then give detailed balance without cancellation of the transition
weight, so zero transition weights are allowed. -/
theorem gibbs_pathBalance (E₀ : Ω → ℝ) (E₁ : Γ → ℝ) {β : ℝ} (hβ : 0 < β)
    (K : Ω → Γ → ℝ) :
    PathBalance (Equiv.prodComm Ω Γ) (gibbsPaths E₀ β K) (energyWork E₀ E₁)
      (gibbsPaths E₁ β (fun j i ↦ K i j)) (energyWork E₁ E₀)
      β (freeEnergy E₁ β - freeEnergy E₀ β) := by
  constructor
  · rintro ⟨i, j⟩
    exact (neg_sub (E₁ j) (E₀ i)).symm
  · rintro ⟨i, j⟩
    let s := β * ((E₁ j - E₀ i) - (freeEnergy E₁ β - freeEnergy E₀ β))
    have hfactor : gibbsMass E₀ β i = gibbsMass E₁ β j * Real.exp s := by
      rw [gibbsMass_eq_exp E₀ hβ, gibbsMass_eq_exp E₁ hβ, ← Real.exp_add]
      congr 1
      dsimp [s]
      ring
    change gibbsMass E₀ β i * K i j = (gibbsMass E₁ β j * K i j) * Real.exp s
    rw [hfactor]
    ring

/-- With normalized rows in each direction these are physical path laws.
Reverse normalization gives Jarzynski, and local balance gives the work ratio. -/
theorem gibbs_fluctuation_laws (E₀ : Ω → ℝ) (E₁ : Γ → ℝ) {β : ℝ} (hβ : 0 < β)
    (K : Ω → Γ → ℝ) (hF : ∀ i, IsProbabilityOn univ (K i))
    (hR : ∀ j, IsProbabilityOn univ (fun i ↦ K i j)) :
    let p := gibbsPaths E₀ β K
    let q := gibbsPaths E₁ β (fun j i ↦ K i j)
    let W := energyWork E₀ E₁
    let V := energyWork E₁ E₀
    let ΔF := freeEnergy E₁ β - freeEnergy E₀ β
    IsProbabilityOn univ p ∧ IsProbabilityOn univ q ∧ Jarzynski p W β ΔF ∧
      ∀ w, 0 < workMass q V (-w) →
        workMass p W w / workMass q V (-w) = Real.exp (β * (w - ΔF)) := by
  have h := gibbs_pathBalance E₀ E₁ hβ K
  have hq := gibbsPaths_probability E₁ β hR
  exact ⟨gibbsPaths_probability E₀ β hF, hq, h.jarzynski hq, fun _ hw ↦ h.crooks_ratio hw⟩

end Gibbs

namespace Examples

/-! A two-path protocol has work values `±log 2`. At unit inverse temperature
and zero free-energy change, its forward masses are one third and two thirds.
The reverse tilt interchanges them. -/

def twoPathMass : Bool → ℝ
  | false => 1 / 3
  | true => 2 / 3

def twoPathWork : Bool → ℝ
  | false => -Real.log 2
  | true => Real.log 2

theorem twoPath_probability : IsProbabilityOn univ twoPathMass := by
  constructor
  · intro b _
    cases b <;> norm_num [twoPathMass]
  · norm_num [Fintype.sum_bool, twoPathMass]

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem twoPath_jarzynski : Jarzynski twoPathMass twoPathWork 1 0 := by
  norm_num [Jarzynski, mean, Fintype.sum_bool, twoPathMass, twoPathWork,
    Real.exp_neg, Real.exp_log (show (0 : ℝ) < 2 by norm_num)]

/-- A negative-work observation coexists with strictly positive mean work. -/
theorem twoPath_strict_loss_and_deficit :
    0 < mean twoPathMass twoPathWork ∧ 0 < twoPathMass false ∧ twoPathWork false < 0 := by
  refine ⟨(second_law_strict_iff twoPath_probability zero_lt_one twoPath_jarzynski).mpr
    ⟨true, by norm_num [twoPathMass], log_two_pos.ne'⟩, by norm_num [twoPathMass], ?_⟩
  exact neg_lt_zero.mpr log_two_pos

theorem twoPath_reverse_weights (b : Bool) :
    tiltedMass twoPathMass twoPathWork 1 0 b = twoPathMass (!b) := by
  cases b <;> norm_num [tiltedMass, twoPathMass, twoPathWork, Real.exp_neg,
    Real.exp_log (show (0 : ℝ) < 2 by norm_num)]

/-- The deficit bin is half as probable as its conjugate reverse bin. -/
theorem twoPath_deficit_ratio :
    workMass twoPathMass twoPathWork (-Real.log 2) /
      workMass (tiltedMass twoPathMass twoPathWork 1 0) (fun b ↦ -twoPathWork b) (Real.log 2)
      = 1 / 2 := by
  have hne : -(Real.log 2) ≠ Real.log 2 := by linarith [log_two_pos]
  norm_num [workMass, eventMass, Fintype.sum_bool, twoPath_reverse_weights,
    twoPathMass, twoPathWork, hne, Ne.symm hne]

/-- Keeping the forward masses in a proposed reverse experiment violates Crooks.
The candidate is normalized, reverses the sign of work, and has a populated
denominator at this bin, while the forward experiment still satisfies Jarzynski. -/
theorem independent_reverse_counterexample :
    let w := twoPathWork false
    let V := fun b ↦ -twoPathWork b
    Jarzynski twoPathMass twoPathWork 1 0 ∧ IsProbabilityOn univ twoPathMass ∧
      0 < workMass twoPathMass V (-w) ∧
      workMass twoPathMass twoPathWork w / workMass twoPathMass V (-w) ≠
        Real.exp (1 * (w - 0)) := by
  have hne : -(Real.log 2) ≠ Real.log 2 := by linarith [log_two_pos]
  refine ⟨twoPath_jarzynski, twoPath_probability, ?_, ?_⟩ <;>
    norm_num [workMass, eventMass, Fintype.sum_bool, twoPathMass, twoPathWork,
      hne, Ne.symm hne, Real.exp_neg, Real.exp_log (show (0 : ℝ) < 2 by norm_num)]

/-- Equality leaves the work on a null path unconstrained. -/
theorem null_path_counterexample :
    ∃ p W : Bool → ℝ, IsProbabilityOn univ p ∧ Jarzynski p W 1 0 ∧
      mean p W = 0 ∧ p true = 0 ∧ W true ≠ 0 := by
  let p : Bool → ℝ := fun b ↦ if b then 0 else 1
  let W : Bool → ℝ := fun b ↦ if b then 1 else 0
  refine ⟨p, W, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro b _
    cases b <;> norm_num [p]
  all_goals norm_num [Jarzynski, mean, Fintype.sum_bool, p, W]

end Examples

end

end DDF.DeepReality.NonEquilibriumFluctuationTheorems
