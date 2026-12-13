import Mathlib

/-!
# Finite optimal transport

Couplings are nonnegative matrices with prescribed marginals. On the finite line,
overlaps of cumulative mass intervals and signed prefix discrepancies give explicit
primal and dual optimizers.
-/

namespace DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality

open Finset
open scoped BigOperators

noncomputable section

variable {X : Type*} [Fintype X]

@[ext] structure Probability (X : Type*) [Fintype X] where
  mass : X → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

structure IsCoupling (μ ν : Probability X) (γ : X → X → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ γ x y
  row : ∀ x, ∑ y, γ x y = μ.mass x
  col : ∀ y, ∑ x, γ x y = ν.mass y

theorem product_coupling (μ ν : Probability X) :
    IsCoupling μ ν (fun x y ↦ μ.mass x * ν.mass y) := by
  refine ⟨fun x y ↦ mul_nonneg (μ.nonneg x) (ν.nonneg y), ?_, ?_⟩
  · intro x
    rw [← mul_sum, ν.total, mul_one]
  · intro y
    rw [← sum_mul, μ.total, one_mul]

def dualValue (μ ν : Probability X) (f : X → ℝ) : ℝ :=
  ∑ x, f x * (μ.mass x - ν.mass x)

theorem dualValue_eq_sum {μ ν : Probability X} {γ : X → X → ℝ}
    (h : IsCoupling μ ν γ) (f : X → ℝ) :
    dualValue μ ν f = ∑ x, ∑ y, (f x - f y) * γ x y := by
  unfold dualValue
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  congr 1
  · apply sum_congr rfl
    intro x _
    rw [← mul_sum, h.row]
  · rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [← mul_sum, h.col]

/-- The joint mass of a chain with two given adjacent couplings. -/
def chainMass (ν : Probability X) (a b : X → X → ℝ) (x y z : X) : ℝ :=
  a x y * b y z / ν.mass y

def glue (ν : Probability X) (a b : X → X → ℝ) (x z : X) : ℝ :=
  ∑ y, chainMass ν a b x y z

section Gluing

variable {μ ν ρ : Probability X} {a b : X → X → ℝ}

theorem chainMass_sum_right (ha : IsCoupling μ ν a) (hb : IsCoupling ν ρ b) (x y : X) :
    ∑ z, chainMass ν a b x y z = a x y := by
  simp only [chainMass, ← sum_div, ← mul_sum, hb.row]
  by_cases hy : ν.mass y = 0
  · have hxy : a x y ≤ ∑ i, a i y := single_le_sum (fun i _ ↦ ha.nonneg i y) (mem_univ x)
    rw [ha.col, hy] at hxy
    simp [hy, hxy.antisymm (ha.nonneg x y)]
  · exact mul_div_cancel_right₀ _ hy

theorem chainMass_sum_left (ha : IsCoupling μ ν a) (hb : IsCoupling ν ρ b) (y z : X) :
    ∑ x, chainMass ν a b x y z = b y z := by
  simp only [chainMass, ← sum_div, ← sum_mul, ha.col]
  by_cases hy : ν.mass y = 0
  · have hyz : b y z ≤ ∑ j, b y j := single_le_sum (fun j _ ↦ hb.nonneg y j) (mem_univ z)
    rw [hb.row, hy] at hyz
    simp [hy, hyz.antisymm (hb.nonneg y z)]
  · rw [mul_comm, mul_div_cancel_right₀ _ hy]

theorem glue_isCoupling (ha : IsCoupling μ ν a) (hb : IsCoupling ν ρ b) :
    IsCoupling μ ρ (glue ν a b) := by
  refine ⟨fun x z ↦ sum_nonneg fun y _ ↦
    div_nonneg (mul_nonneg (ha.nonneg x y) (hb.nonneg y z)) (ν.nonneg y), ?_, ?_⟩
  · intro x
    simp only [glue, sum_comm (s := univ) (t := univ) (f := fun z y ↦ chainMass ν a b x y z)]
    simp only [chainMass_sum_right ha hb, ha.row]
  · intro z
    unfold glue
    rw [sum_comm]
    simp only [chainMass_sum_left ha hb, hb.col]

end Gluing

section Metric

variable [MetricSpace X]

def cost (γ : X → X → ℝ) : ℝ := ∑ x, ∑ y, dist x y * γ x y

def IsOneLipschitz (f : X → ℝ) : Prop := ∀ x y, |f x - f y| ≤ dist x y

theorem kantorovich_rubinstein_weak_duality {μ ν : Probability X} {γ : X → X → ℝ}
    {f : X → ℝ} (hγ : IsCoupling μ ν γ) (hf : IsOneLipschitz f) :
    dualValue μ ν f ≤ cost γ := by
  rw [dualValue_eq_sum hγ]
  exact sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hf x y)) (hγ.nonneg x y)

theorem cost_nonneg {μ ν : Probability X} {γ : X → X → ℝ} (h : IsCoupling μ ν γ) :
    0 ≤ cost γ :=
  sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ mul_nonneg dist_nonneg (h.nonneg x y)

theorem cost_glue_le {μ ν ρ : Probability X} {a b : X → X → ℝ}
    (ha : IsCoupling μ ν a) (hb : IsCoupling ν ρ b) :
    cost (glue ν a b) ≤ cost a + cost b := by
  let t := chainMass ν a b
  have ht (x y z : X) : 0 ≤ t x y z :=
    div_nonneg (mul_nonneg (ha.nonneg x y) (hb.nonneg y z)) (ν.nonneg y)
  calc
    cost (glue ν a b) = ∑ x, ∑ z, ∑ y, dist x z * t x y z := by simp [cost, glue, mul_sum, t]
    _ ≤ ∑ x, ∑ z, ∑ y, (dist x y + dist y z) * t x y z :=
      sum_le_sum fun x _ ↦ sum_le_sum fun z _ ↦ sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_right (dist_triangle x y z) (ht x y z)
    _ = cost a + cost b := by
      simp only [add_mul, sum_add_distrib, cost]
      congr 1
      · apply sum_congr rfl
        intro x _
        rw [sum_comm]
        simp only [← mul_sum, t, chainMass_sum_right ha hb]
      · rw [sum_comm]
        conv_rhs => rw [sum_comm]
        apply sum_congr rfl
        intro z _
        rw [sum_comm]
        simp only [← mul_sum, t, chainMass_sum_left ha hb]

/-- The primal value is the infimum over all feasible matrices. -/
def wasserstein1 (μ ν : Probability X) : ℝ :=
  sInf (cost '' {γ | IsCoupling μ ν γ})

theorem wasserstein1_le_cost {μ ν : Probability X} {γ : X → X → ℝ} (h : IsCoupling μ ν γ) :
    wasserstein1 μ ν ≤ cost γ :=
  csInf_le ⟨0, by rintro _ ⟨_, h', rfl⟩; exact cost_nonneg h'⟩ ⟨γ, h, rfl⟩

theorem wasserstein1_nonneg (μ ν : Probability X) : 0 ≤ wasserstein1 μ ν :=
  le_csInf ⟨_, _, product_coupling μ ν, rfl⟩ (by rintro _ ⟨_, h, rfl⟩; exact cost_nonneg h)

omit [MetricSpace X] in
/-- The transport polytope is a closed subset of the unit matrix box. -/
theorem isCompact_couplings (μ ν : Probability X) :
    IsCompact {γ | IsCoupling μ ν γ} := by
  let S : Set (X → X → ℝ) := {γ | (∀ x y, 0 ≤ γ x y) ∧
    (∀ x, ∑ y, γ x y = μ.mass x) ∧ (∀ y, ∑ x, γ x y = ν.mass y)}
  have hS : IsClosed S := by
    simp only [S, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ ?_).inter
      ((isClosed_iInter fun x ↦ ?_).inter (isClosed_iInter fun y ↦ ?_))
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_eq (by fun_prop) continuous_const
  have heq : {γ | IsCoupling μ ν γ} = S := by
    ext γ
    exact ⟨fun h ↦ ⟨h.nonneg, h.row, h.col⟩, fun ⟨h, r, c⟩ ↦ ⟨h, r, c⟩⟩
  apply (isCompact_Icc (a := (0 : X → X → ℝ)) (b := 1)).of_isClosed_subset (heq ▸ hS)
  intro γ h
  refine ⟨h.nonneg, fun x y ↦ ?_⟩
  have hxy : γ x y ≤ ∑ j, γ x j := single_le_sum (fun j _ ↦ h.nonneg x j) (mem_univ y)
  have hx : μ.mass x ≤ ∑ i, μ.mass i := single_le_sum (fun i _ ↦ μ.nonneg i) (mem_univ x)
  rw [h.row] at hxy
  rw [μ.total] at hx
  exact hxy.trans hx

theorem wasserstein1_attained (μ ν : Probability X) :
    ∃ γ, IsCoupling μ ν γ ∧ cost γ = wasserstein1 μ ν := by
  have hc : Continuous (cost (X := X)) := by unfold cost; fun_prop
  obtain ⟨γ, h, hmin⟩ := (isCompact_couplings μ ν).exists_isMinOn
    ⟨_, product_coupling μ ν⟩ hc.continuousOn
  refine ⟨γ, h, le_antisymm ?_ (wasserstein1_le_cost h)⟩
  unfold wasserstein1
  refine le_csInf (s := cost '' {δ | IsCoupling μ ν δ}) ⟨_, γ, h, rfl⟩ ?_
  rintro _ ⟨δ, hδ, rfl⟩
  exact hmin hδ

theorem wasserstein1_triangle (μ ν ρ : Probability X) :
    wasserstein1 μ ρ ≤ wasserstein1 μ ν + wasserstein1 ν ρ := by
  obtain ⟨a, ha, ea⟩ := wasserstein1_attained μ ν
  obtain ⟨b, hb, eb⟩ := wasserstein1_attained ν ρ
  rw [← ea, ← eb]
  exact (wasserstein1_le_cost (glue_isCoupling ha hb)).trans (cost_glue_le ha hb)

theorem wasserstein1_symm (μ ν : Probability X) : wasserstein1 μ ν = wasserstein1 ν μ := by
  suffices h : ∀ p q : Probability X, wasserstein1 q p ≤ wasserstein1 p q from
    (h ν μ).antisymm (h μ ν)
  intro p q
  obtain ⟨γ, h, e⟩ := wasserstein1_attained p q
  have ht : IsCoupling q p (fun x y ↦ γ y x) := ⟨fun x y ↦ h.nonneg y x, h.col, h.row⟩
  rw [← e]
  apply (wasserstein1_le_cost ht).trans_eq
  unfold cost
  rw [sum_comm]
  simp only [dist_comm]

theorem wasserstein1_self (μ : Probability X) : wasserstein1 μ μ = 0 := by
  classical
  let γ (x y : X) := if x = y then μ.mass x else 0
  have h : IsCoupling μ μ γ := by
    refine ⟨fun x y ↦ ?_, ?_, ?_⟩
    · dsimp [γ]; split <;> simp [μ.nonneg]
    · intro x; simp [γ]
    · intro y; simp [γ]
  exact (wasserstein1_le_cost h).trans_eq (by simp [cost, γ, mul_ite]) |>.antisymm
    (wasserstein1_nonneg μ μ)

theorem wasserstein1_eq_zero_iff (μ ν : Probability X) :
    wasserstein1 μ ν = 0 ↔ μ = ν := by
  classical
  refine ⟨fun he ↦ ?_, fun h ↦ h ▸ wasserstein1_self ν⟩
  obtain ⟨γ, h, e⟩ := wasserstein1_attained μ ν
  have off (x y : X) (hxy : x ≠ y) : γ x y = 0 := by
    have hn (i j : X) : 0 ≤ dist i j * γ i j := mul_nonneg dist_nonneg (h.nonneg i j)
    have h1 : dist x y * γ x y ≤ ∑ j, dist x j * γ x j :=
      single_le_sum (fun j _ ↦ hn x j) (mem_univ y)
    have h2 : (∑ j, dist x j * γ x j) ≤ cost γ :=
      single_le_sum (fun i _ ↦ sum_nonneg fun j _ ↦ hn i j) (mem_univ x)
    exact (mul_eq_zero.mp (((h1.trans h2).trans (e.trans he).le).antisymm (hn x y))).resolve_left
      (dist_ne_zero.mpr hxy)
  apply Probability.ext
  funext x
  rw [← h.row x, ← h.col x]
  rw [sum_eq_single x, sum_eq_single x] <;> simp_all [ne_comm]

end Metric

section Line

variable {n : ℕ}

/-- The Euclidean metric on the coordinates of the finite line. -/
@[instance_reducible] def lineMetric (n : ℕ) : MetricSpace (Fin n) :=
  MetricSpace.induced (fun i : Fin n ↦ (i.val : ℝ))
    (fun _ _ h ↦ Fin.ext (Nat.cast_injective h)) inferInstance

attribute [local instance] lineMetric

theorem line_dist (i j : Fin n) : dist i j = |(i.val : ℝ) - j.val| := rfl

/-- Mass strictly before the boundary at position k. -/
def prefixMass (μ : Probability (Fin n)) (k : ℕ) : ℝ :=
  ∑ i, if i.val < k then μ.mass i else 0

/-- The inclusive cumulative distribution function. -/
def cdf (μ : Probability (Fin n)) (k : ℕ) : ℝ := prefixMass μ (k + 1)

@[simp] theorem prefixMass_zero (μ : Probability (Fin n)) : prefixMass μ 0 = 0 := by
  simp [prefixMass]

@[simp] theorem prefixMass_end (μ : Probability (Fin n)) : prefixMass μ n = 1 := by
  simpa [prefixMass, Fin.is_lt] using μ.total

theorem prefixMass_mono (μ : Probability (Fin n)) : Monotone (prefixMass μ) := by
  intro a b hab
  apply sum_le_sum
  intro i _
  split_ifs <;> first | rfl | exact μ.nonneg _ | omega

theorem prefixMass_succ (μ : Probability (Fin n)) (i : Fin n) :
    prefixMass μ (i.val + 1) = prefixMass μ i.val + μ.mass i := by
  calc
    _ = ∑ j, ((if j.val < i.val then μ.mass j else 0) +
              (if j = i then μ.mass j else 0)) := by
      apply sum_congr rfl
      intro j _
      by_cases h : j = i
      · subst j; simp
      · have hn : j.val ≠ i.val := fun e ↦ h (Fin.ext e)
        by_cases hl : j.val < i.val <;> simp [h, hl, show (j.val < i.val + 1) ↔ j.val < i.val by omega]
    _ = _ := by simp [sum_add_distrib, prefixMass]

private theorem prefix_nonneg (μ : Probability (Fin n)) (k : ℕ) : 0 ≤ prefixMass μ k :=
  (prefixMass_zero μ) ▸ prefixMass_mono μ (Nat.zero_le k)

private theorem prefix_le_one (μ : Probability (Fin n)) {k : ℕ} (h : k ≤ n) :
    prefixMass μ k ≤ 1 := (prefixMass_end μ) ▸ prefixMass_mono μ h

/-- Length of the part of the interval (a,b] below t, for 0 ≤ a ≤ b. -/
private def slice (a b t : ℝ) : ℝ := min b t - min a t

private theorem slice_mono {a b : ℝ} (hab : a ≤ b) : Monotone (slice a b) := by
  intro s t hst
  unfold slice
  simp only [min_def]
  split_ifs <;> linarith

/-- Successive differences of the joint CDF min(F,G), equivalently lengths of
intersections of the two atoms' cumulative mass intervals. -/
def monotoneCoupling (μ ν : Probability (Fin n)) (i j : Fin n) : ℝ :=
  slice (prefixMass μ i.val) (prefixMass μ (i.val + 1)) (prefixMass ν (j.val + 1)) -
  slice (prefixMass μ i.val) (prefixMass μ (i.val + 1)) (prefixMass ν j.val)

theorem monotoneCoupling_transpose (μ ν : Probability (Fin n)) (i j : Fin n) :
    monotoneCoupling μ ν i j = monotoneCoupling ν μ j i := by
  unfold monotoneCoupling slice
  simp only [min_comm (prefixMass ν _) (prefixMass μ _)]
  ring

private theorem monotoneCoupling_row (μ ν : Probability (Fin n)) (i : Fin n) :
    ∑ j, monotoneCoupling μ ν i j = μ.mass i := by
  let h (k : ℕ) := slice (prefixMass μ i.val) (prefixMass μ (i.val + 1)) (prefixMass ν k)
  change ∑ j : Fin n, (h (j.val + 1) - h j.val) = μ.mass i
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ h (j + 1) - h j), sum_range_sub]
  simp only [h, slice, prefixMass_end, prefixMass_zero,
    min_eq_left (prefix_le_one μ i.isLt.le), min_eq_left (prefix_le_one μ i.isLt),
    min_eq_right (prefix_nonneg μ _), sub_self, sub_zero]
  rw [prefixMass_succ, add_sub_cancel_left]

theorem monotoneCoupling_isCoupling (μ ν : Probability (Fin n)) :
    IsCoupling μ ν (monotoneCoupling μ ν) := by
  refine ⟨fun i j ↦ sub_nonneg.mpr (slice_mono (prefixMass_mono μ (Nat.le_succ i.val))
    (prefixMass_mono ν (Nat.le_succ j.val))), monotoneCoupling_row μ ν, ?_⟩
  intro j
  simpa only [monotoneCoupling_transpose μ ν] using monotoneCoupling_row ν μ j

private theorem support_overlap {μ ν : Probability (Fin n)} {i j : Fin n}
    (h : 0 < monotoneCoupling μ ν i j) :
    prefixMass μ i.val < prefixMass ν (j.val + 1) ∧
    prefixMass ν j.val < prefixMass μ (i.val + 1) := by
  have hi := prefixMass_mono μ (Nat.le_succ i.val)
  have hj := prefixMass_mono ν (Nat.le_succ j.val)
  unfold monotoneCoupling slice at h
  simp only [min_def] at h
  split_ifs at h <;> constructor <;> linarith

/-- Positive entries of the explicit plan never cross. -/
theorem monotoneCoupling_monotone {μ ν : Probability (Fin n)} {i i' j j' : Fin n}
    (h : 0 < monotoneCoupling μ ν i j) (h' : 0 < monotoneCoupling μ ν i' j')
    (hi : i < i') : j ≤ j' := by
  by_contra! hj
  have a := (support_overlap h).2
  have b := (support_overlap h').1
  have c := prefixMass_mono μ (show i.val + 1 ≤ i'.val from hi)
  have d := prefixMass_mono ν (show j'.val + 1 ≤ j.val from hj)
  linarith

/-- Indicator of the initial segment ending at k. -/
private def leftCut (k : ℕ) (i : Fin n) : ℝ := if i.val ≤ k then 1 else 0

private theorem sum_leftCut (i : Fin n) :
    ∑ k ∈ range (n - 1), leftCut k i = ((n - 1 : ℕ) : ℝ) - i.val := by
  have cut (k : ℕ) : leftCut k i = 1 - (if k < i.val then 1 else 0 : ℝ) := by
    unfold leftCut
    split_ifs <;> simp_all
    omega
  have filt : (range (n - 1)).filter (· < i.val) = range i.val := by
    ext k
    simp only [mem_filter, mem_range]
    have hi := i.isLt
    omega
  simp [cut, sum_sub_distrib, sum_boole, filt]

private theorem cut_distance (i j : Fin n) :
    ∑ k ∈ range (n - 1), |leftCut k i - leftCut k j| = dist i j := by
  have ordered (a b : Fin n) (hab : a.val ≤ b.val) :
      ∑ k ∈ range (n - 1), |leftCut k a - leftCut k b| = dist a b := by
    have hn (k : ℕ) : leftCut k b ≤ leftCut k a := by
      unfold leftCut
      split_ifs <;> norm_num
      omega
    simp_rw [abs_of_nonneg (sub_nonneg.mpr (hn _))]
    rw [sum_sub_distrib, sum_leftCut, sum_leftCut, line_dist,
      abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hab))]
    ring
  rcases le_total i.val j.val with h | h
  · exact ordered i j h
  · simpa only [abs_sub_comm (leftCut _ j), dist_comm j i] using ordered j i h

/-- The sign of the mass excess on the left of the cut. -/
private def cutSign (μ ν : Probability (Fin n)) (k : ℕ) : ℝ :=
  if cdf ν k ≤ cdf μ k then 1 else -1

/-- Each cut contributes its signed left indicator to the optimal potential. -/
def cdfPotential (μ ν : Probability (Fin n)) (i : Fin n) : ℝ :=
  ∑ k ∈ range (n - 1), cutSign μ ν k * leftCut k i

private theorem potential_sub (μ ν : Probability (Fin n)) (i j : Fin n) :
    cdfPotential μ ν i - cdfPotential μ ν j =
      ∑ k ∈ range (n - 1), cutSign μ ν k * (leftCut k i - leftCut k j) := by
  simp [cdfPotential, mul_sub, sum_sub_distrib]

theorem cdfPotential_lipschitz (μ ν : Probability (Fin n)) :
    IsOneLipschitz (cdfPotential μ ν) := by
  intro i j
  rw [potential_sub, ← cut_distance]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k _
  rw [abs_mul]
  simp [cutSign, apply_ite abs]

private theorem cutSign_tight {μ ν : Probability (Fin n)} {i j : Fin n}
    (h : 0 < monotoneCoupling μ ν i j) (k : ℕ) :
    cutSign μ ν k * (leftCut k i - leftCut k j) = |leftCut k i - leftCut k j| := by
  obtain ⟨ha, hb⟩ := support_overlap h
  by_cases hi : i.val ≤ k <;> by_cases hj : j.val ≤ k
  · simp [leftCut, hi, hj]
  · have h₁ := prefixMass_mono μ (Nat.succ_le_succ hi)
    have h₂ := prefixMass_mono ν (show k + 1 ≤ j.val by omega)
    have hs : cdf ν k ≤ cdf μ k := (h₂.trans hb.le).trans h₁
    simp [leftCut, cutSign, hi, hj, hs]
  · have h₁ := prefixMass_mono ν (Nat.succ_le_succ hj)
    have h₂ := prefixMass_mono μ (show k + 1 ≤ i.val by omega)
    have hs : ¬ cdf ν k ≤ cdf μ k := not_le.mpr ((h₂.trans_lt ha).trans_le h₁)
    simp [leftCut, cutSign, hi, hj, hs]
  · simp [leftCut, hi, hj]

/-- Complementary slackness holds on every occupied matrix entry. -/
theorem cdfPotential_tight {μ ν : Probability (Fin n)} {i j : Fin n}
    (h : 0 < monotoneCoupling μ ν i j) :
    cdfPotential μ ν i - cdfPotential μ ν j = dist i j := by
  rw [potential_sub, ← cut_distance]
  exact sum_congr rfl fun k _ ↦ cutSign_tight h k

theorem cdfPotential_value (μ ν : Probability (Fin n)) :
    dualValue μ ν (cdfPotential μ ν) = ∑ k ∈ range (n - 1), |cdf μ k - cdf ν k| := by
  unfold dualValue cdfPotential
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp only [mul_assoc, ← mul_sum]
  have hl (p : Probability (Fin n)) : ∑ i, leftCut k i * p.mass i = cdf p k := by
    simp [leftCut, cdf, prefixMass, ite_mul]
  simp only [mul_sub, sum_sub_distrib, hl]
  unfold cutSign
  split_ifs with h
  · simp [abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
    ring

theorem monotoneCoupling_cost (μ ν : Probability (Fin n)) :
    cost (monotoneCoupling μ ν) = dualValue μ ν (cdfPotential μ ν) := by
  have h := monotoneCoupling_isCoupling μ ν
  rw [dualValue_eq_sum h]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rcases (h.nonneg i j).eq_or_lt with hz | hp
  · simp [← hz]
  · rw [cdfPotential_tight hp]

/-- Primal and dual attainment for the displayed, explicitly constructed witnesses. -/
theorem wasserstein1_1d_attainment (μ ν : Probability (Fin n)) :
    cost (monotoneCoupling μ ν) = wasserstein1 μ ν ∧
    dualValue μ ν (cdfPotential μ ν) = wasserstein1 μ ν := by
  obtain ⟨γ, h, e⟩ := wasserstein1_attained μ ν
  have lo := (kantorovich_rubinstein_weak_duality h (cdfPotential_lipschitz μ ν)).trans_eq e
  have hi := wasserstein1_le_cost (monotoneCoupling_isCoupling μ ν)
  rw [monotoneCoupling_cost] at hi ⊢
  exact ⟨lo.antisymm hi, lo.antisymm hi⟩

/-- On the unit-spaced finite line the transport distance is the sum of the
absolute discrepancies of the inclusive cumulative distributions at its interior cuts. -/
theorem wasserstein1_1d_cdf_exact (μ ν : Probability (Fin n)) :
    wasserstein1 μ ν = ∑ k ∈ range (n - 1), |cdf μ k - cdf ν k| :=
  (wasserstein1_1d_attainment μ ν).2.symm.trans (cdfPotential_value μ ν)

end Line

section StrongDuality

variable [MetricSpace X]

/-- A stochastic kernel with source law μ determines a terminal marginal and a cost.
Both coordinates are linear in the kernel. -/
private def marginalCost [DecidableEq X] (μ : Probability X) :
    (X → X → ℝ) →ₗ[ℝ] ((X → ℝ) × ℝ) :=
  ∑ x, ∑ y, ((LinearMap.proj y : (X → ℝ) →ₗ[ℝ] ℝ).comp
    (LinearMap.proj x : (X → X → ℝ) →ₗ[ℝ] (X → ℝ))).smulRight
    (μ.mass x • ((Pi.single y (1 : ℝ), dist x y) : (X → ℝ) × ℝ))

private theorem marginalCost_apply [DecidableEq X] (μ : Probability X) (q : X → X → ℝ) :
    marginalCost μ q =
      (fun y ↦ ∑ x, μ.mass x * q x y, cost (fun x y ↦ μ.mass x * q x y)) := by
  apply Prod.ext
  · funext j
    simp [marginalCost, LinearMap.sum_apply, Prod.fst_sum, Finset.sum_apply, Pi.single_apply,
      mul_ite, mul_comm]
  · simp [marginalCost, cost, LinearMap.sum_apply, Prod.snd_sum, mul_comm, mul_left_comm]

omit [MetricSpace X] in
/-- The coordinates of a separating functional are terminal prices and a cost multiplier. -/
private theorem price_decomposition [DecidableEq X] (L : ((X → ℝ) × ℝ) →L[ℝ] ℝ)
    (v : X → ℝ) (t : ℝ) :
    L (v, t) = (∑ y, v y * L (Pi.single y 1, 0)) + t * L (0, 1) := by
  have e : (v, t) = (∑ y, v y • ((Pi.single y 1, 0) : (X → ℝ) × ℝ)) + t • (0, 1) := by
    apply Prod.ext
    · funext j
      simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply, mul_ite]
    · simp [Prod.snd_sum]
  conv_lhs => rw [e]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]

omit [MetricSpace X] in
private theorem probability_nonempty (μ : Probability X) : Nonempty X := by
  by_contra! h
  simpa using μ.total

/-- The lower envelope of the distance cones lies below the given terminal prices.
A minimizing destination is selected for each source. -/
private theorem price_envelope [Nonempty X] (b : X → ℝ) :
    ∃ (f : X → ℝ) (T : X → X), IsOneLipschitz f ∧
      (∀ x, f x ≤ b x) ∧ ∀ x, f x = dist x (T x) + b (T x) := by
  classical
  have hm (x : X) : ∃ y, ∀ z, dist x y + b y ≤ dist x z + b z := by
    obtain ⟨y, _, hy⟩ := exists_min_image univ (fun z ↦ dist x z + b z) univ_nonempty
    exact ⟨y, fun z ↦ hy z (mem_univ z)⟩
  choose T hT using hm
  let f (x : X) := dist x (T x) + b (T x)
  have hdiff (x y : X) : f x - f y ≤ dist x y := by
    dsimp [f]
    linarith [hT x (T y), dist_triangle x y (T y)]
  refine ⟨f, T, fun x y ↦ abs_le.mpr ⟨?_, hdiff x y⟩,
    fun x ↦ by simpa [f] using hT x x, fun _ ↦ rfl⟩
  linarith [hdiff y x, dist_comm y x]

/-- Strict separation of a suboptimal target from the compact image of stochastic
kernels yields an improving Kantorovich potential. -/
private theorem exists_potential_gt (μ ν : Probability X) {t : ℝ} (ht : t < wasserstein1 μ ν) :
    ∃ f, IsOneLipschitz f ∧ t < dualValue μ ν f := by
  classical
  have := probability_nonempty μ
  let S : Set (X → ℝ) := {v | (∀ x, 0 ≤ v x) ∧ ∑ x, v x = 1}
  let Q : Set (X → X → ℝ) := Set.univ.pi (fun _ ↦ S)
  let M := marginalCost μ
  have compactS : IsCompact S := by
    apply (isCompact_Icc (a := (0 : X → ℝ)) (b := 1)).of_isClosed_subset
    · simp only [S, Set.ofPred_and, Set.ofPred_forall]
      exact (isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)).inter
        (isClosed_eq (by fun_prop) continuous_const)
    · intro v hv
      exact ⟨hv.1, fun x ↦ (single_le_sum (fun i _ ↦ hv.1 i) (mem_univ x)).trans_eq hv.2⟩
  have convexS : Convex ℝ S := by
    intro v hv w hw a b ha hb hab
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hv.1 i)) (mul_nonneg hb (hw.1 i)), ?_⟩
    simpa [Pi.add_apply, Pi.smul_apply, sum_add_distrib, ← mul_sum, hv.2, hw.2] using hab
  have compactQ : IsCompact Q := isCompact_univ_pi fun _ ↦ compactS
  have convexQ : Convex ℝ Q := convex_pi fun _ _ ↦ convexS
  have excluded : (ν.mass, t) ∉ M '' Q := by
    rintro ⟨q, hq, e⟩
    change marginalCost μ q = _ at e
    rw [marginalCost_apply] at e
    have hc : IsCoupling μ ν (fun x y ↦ μ.mass x * q x y) := by
      refine ⟨fun x y ↦ mul_nonneg (μ.nonneg x) ((hq x trivial).1 y), ?_,
        fun y ↦ congrFun (congrArg Prod.fst e) y⟩
      intro x
      rw [← mul_sum, (hq x trivial).2, mul_one]
    exact ht.not_ge ((wasserstein1_le_cost hc).trans_eq (congrArg Prod.snd e))
  obtain ⟨L, u, hlow, hhigh⟩ := geometric_hahn_banach_point_closed
    (convexQ.linear_image M) (compactQ.image M.continuous_of_finiteDimensional).isClosed excluded
  let a (y : X) := L (Pi.single y 1, 0)
  let c := L (0, 1)
  let p := fun x y ↦ μ.mass x * ν.mass y
  have hprod : M (fun _ ↦ ν.mass) = (ν.mass, cost p) := by
    rw [marginalCost_apply]
    congr 1
    funext y
    rw [← sum_mul, μ.total, one_mul]
  have hcomp := hlow.trans (hhigh _ ⟨_, (show (fun _ : X ↦ ν.mass) ∈ Q from
    fun _ _ ↦ ⟨ν.nonneg, ν.total⟩), hprod⟩)
  rw [price_decomposition L ν.mass t, price_decomposition L ν.mass (cost p)] at hcomp
  have ht' : t < cost p := ht.trans_le (wasserstein1_le_cost (product_coupling μ ν))
  have hc : 0 < c := by
    change _ + t * c < _ + cost p * c at hcomp
    by_contra! hn
    linarith [mul_le_mul_of_nonpos_right ht'.le hn]
  obtain ⟨f, T, hf, hfb, hT⟩ := price_envelope (fun y ↦ a y / c)
  let q (x : X) : X → ℝ := Pi.single (T x) 1
  have hq : q ∈ Q := by
    intro x _
    refine ⟨fun y ↦ ?_, ?_⟩
    · simp only [q, Pi.single_apply]
      split <;> norm_num
    · simp [q, Pi.single_apply]
  have hdet := hlow.trans (hhigh _ ⟨q, hq, rfl⟩)
  have heval : L (M q) = ∑ x, μ.mass x * L (Pi.single (T x) 1, dist x (T x)) := by
    simp [M, marginalCost, q, LinearMap.sum_apply, Pi.single_apply, ite_smul]
    exact sum_congr rfl fun x _ ↦ L.map_smul (μ.mass x) (Pi.single (T x) 1, dist x (T x))
  rw [price_decomposition, heval] at hdet
  have he (x : X) : L (Pi.single (T x) 1, dist x (T x)) = f x * c := by
    have e : ((Pi.single (T x) 1, dist x (T x)) : (X → ℝ) × ℝ) =
        (Pi.single (T x) 1, 0) + dist x (T x) • (0, 1) := by simp
    rw [e, map_add, map_smul, hT, add_mul, div_mul_cancel₀ _ hc.ne']
    change a (T x) + dist x (T x) * c = _
    ring
  simp only [he, ← mul_assoc, ← sum_mul] at hdet
  change (∑ y, ν.mass y * a y) + t * c < _ at hdet
  have hcol : (∑ y, ν.mass y * f y) * c ≤ ∑ y, ν.mass y * a y := by
    rw [sum_mul]
    refine sum_le_sum fun y _ ↦ ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hc).mp (hfb y)) (ν.nonneg y)
  refine ⟨f, hf, (lt_of_mul_lt_mul_right ?_ hc.le)⟩
  unfold dualValue
  simp only [mul_sub, sum_sub_distrib, sub_mul]
  simpa only [mul_comm (f _) (μ.mass _), mul_comm (f _) (ν.mass _)] using
    (show t * c < (∑ x, μ.mass x * f x) * c - (∑ x, ν.mass x * f x) * c by linarith)

/-- The anchored Lipschitz ball is compact, so the dual maximum is attained. -/
theorem kantorovich_rubinstein_strong_duality (μ ν : Probability X) :
    ∃ f, IsOneLipschitz f ∧ dualValue μ ν f = wasserstein1 μ ν := by
  classical
  let o := (probability_nonempty μ).some
  let K : Set (X → ℝ) := {f | IsOneLipschitz f ∧ f o = 0}
  have hk : IsClosed K := by
    simp only [K, IsOneLipschitz, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ ?_).inter
      (isClosed_eq (continuous_apply o) continuous_const)
    exact isClosed_le (by fun_prop) continuous_const
  have compactK : IsCompact K := by
    apply (isCompact_Icc (a := fun x ↦ -dist x o) (b := fun x ↦ dist x o)).of_isClosed_subset hk
    intro f hf
    have bound (x : X) : |f x| ≤ dist x o := by simpa [hf.2] using hf.1 x o
    exact ⟨fun x ↦ (abs_le.mp (bound x)).1, fun x ↦ (abs_le.mp (bound x)).2⟩
  have zeroK : (fun _ ↦ (0 : ℝ)) ∈ K := ⟨fun x y ↦ by simp, rfl⟩
  have cont : Continuous (dualValue μ ν) := by unfold dualValue; fun_prop
  obtain ⟨f, hf, hm⟩ := compactK.exists_isMaxOn ⟨_, zeroK⟩ cont.continuousOn
  obtain ⟨γ, hγ, he⟩ := wasserstein1_attained μ ν
  refine ⟨f, hf.1, ((kantorovich_rubinstein_weak_duality hγ hf.1).trans_eq he).antisymm ?_⟩
  by_contra! hlt
  obtain ⟨g, hg, hgt⟩ := exists_potential_gt μ ν hlt
  let g₀ (x : X) := g x - g o
  have hg₀ : g₀ ∈ K := ⟨fun x y ↦ by simpa [g₀] using hg x y, sub_self _⟩
  have same : dualValue μ ν g₀ = dualValue μ ν g := by
    simp [dualValue, g₀, sub_mul, sum_sub_distrib, ← mul_sum, μ.total, ν.total]
  exact hgt.not_ge (same ▸ hm hg₀)

/-- The dual objective has maximum equal to the primal transport distance. -/
theorem wasserstein1_isGreatest_dual (μ ν : Probability X) :
    IsGreatest (dualValue μ ν '' {f | IsOneLipschitz f}) (wasserstein1 μ ν) := by
  obtain ⟨f, hf, he⟩ := kantorovich_rubinstein_strong_duality μ ν
  obtain ⟨γ, hγ, hc⟩ := wasserstein1_attained μ ν
  refine ⟨⟨f, hf, he⟩, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  exact (kantorovich_rubinstein_weak_duality hγ hg).trans_eq hc

theorem wasserstein1_eq_dual_sup (μ ν : Probability X) :
    wasserstein1 μ ν = sSup (dualValue μ ν '' {f | IsOneLipschitz f}) :=
  (wasserstein1_isGreatest_dual μ ν).csSup_eq.symm

end StrongDuality

end

end DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality

/- Check the transitive foundational dependencies of every local theorem. -/
open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in (← getEnv).constants.map₂ do
    if info.isTheorem then
      for dep in ← collectAxioms name do
        unless allowed.contains dep do
          throwError "{name} depends on {dep}"
