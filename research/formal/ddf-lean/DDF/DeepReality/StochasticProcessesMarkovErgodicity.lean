module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mixing and absorption in finite Markov chains

Laws act on the left of transition matrices. Pairwise row overlap controls how
much the probability of any event can vary with the starting state. Applying
this observation to the event attaining total variation gives the Dobrushin
bound. The stationary law is obtained as a limit of iterates.
-/

@[expose] public section

namespace DDF.DeepReality.StochasticProcessesMarkovErgodicity

open Finset Filter
open scoped BigOperators Topology

noncomputable section

variable {n : ℕ}

abbrev Weight (n : ℕ) := Fin n → ℝ

/-- A law on the finite state space has nonnegative coordinates and unit mass. -/
def IsLaw (μ : Weight n) : Prop := (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1

structure Kernel (n : ℕ) where
  entry : Fin n → Fin n → ℝ
  nonneg : ∀ i j, 0 ≤ entry i j
  row_sum : ∀ i, ∑ j, entry i j = 1

variable (P : Kernel n) {μ ν π : Weight n} {ε : ℝ}

theorem row_isLaw (i : Fin n) : IsLaw (P.entry i) :=
  ⟨P.nonneg i, P.row_sum i⟩

/-- One transition, in row-vector convention. -/
def step (μ : Weight n) : Weight n := fun j => ∑ i, μ i * P.entry i j

theorem step_isLaw (hμ : IsLaw μ) : IsLaw (step P μ) := by
  constructor
  · exact fun j => sum_nonneg fun i _ => mul_nonneg (hμ.1 i) (P.nonneg i j)
  · change ∑ j, ∑ i, μ i * P.entry i j = 1
    rw [sum_comm]
    simpa only [← mul_sum, P.row_sum, mul_one] using hμ.2

/-- Half the ℓ¹ distance. The formula also applies to unnormalized weights. -/
def TV (μ ν : Weight n) : ℝ := (1 / 2) * ∑ i, |μ i - ν i|

theorem tv_nonneg (μ ν : Weight n) : 0 ≤ TV μ ν :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _)

theorem coordinate_le_twice_tv (μ ν : Weight n) (i : Fin n) :
    |μ i - ν i| ≤ 2 * TV μ ν := by
  have h := single_le_sum (f := fun j => |μ j - ν j|) (fun j _ => abs_nonneg _) (mem_univ i)
  unfold TV
  linarith

theorem tv_eq_zero_iff (μ ν : Weight n) : TV μ ν = 0 ↔ μ = ν := by
  constructor
  · intro h
    funext i
    have hi := coordinate_le_twice_tv μ ν i
    rw [h, mul_zero, abs_nonpos_iff] at hi
    exact sub_eq_zero.mp hi
  · rintro rfl
    simp [TV]

private theorem step_diff (μ ν : Weight n) (j : Fin n) :
    step P μ j - step P ν j = ∑ i, (μ i - ν i) * P.entry i j := by
  simp only [step, sub_mul, sum_sub_distrib]

/-- Non-expansion requires neither a mixing hypothesis nor normalized inputs. -/
theorem markov_nonexpansion (μ ν : Weight n) : TV (step P μ) (step P ν) ≤ TV μ ν := by
  unfold TV
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    ∑ j, |step P μ j - step P ν j|
      ≤ ∑ j, ∑ i, |(μ i - ν i) * P.entry i j| := by
        apply sum_le_sum
        intro j _
        rw [step_diff]
        exact abs_sum_le_sum_abs _ _
    _ = ∑ i, |μ i - ν i| := by
      rw [sum_comm]
      simp only [abs_mul, abs_of_nonneg (P.nonneg _ _), ← mul_sum, P.row_sum, mul_one]

/-- Mass shared by two weight vectors, counted once per coordinate. -/
def overlap (μ ν : Weight n) : ℝ := ∑ i, min (μ i) (ν i)

theorem tv_eq_one_sub_overlap (hμ : IsLaw μ) (hν : IsLaw ν) :
    TV μ ν = 1 - overlap μ ν := by
  have habs (x y : ℝ) : |x - y| = x + y - 2 * min x y := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp only [TV, habs, sum_sub_distrib, sum_add_distrib, ← mul_sum, hμ.2, hν.2, overlap]
  ring

private theorem tv_eq_excess (hμ : IsLaw μ) (hν : IsLaw ν) :
    TV μ ν = ∑ i, (μ i - min (μ i) (ν i)) := by
  rw [tv_eq_one_sub_overlap hμ hν, sum_sub_distrib, hμ.2, overlap]

/-- A test taking values in `[0,L]` distinguishes laws by at most `L * TV`. -/
theorem test_gap_le (hμ : IsLaw μ) (hν : IsLaw ν) (f : Weight n) {L : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hfL : ∀ i, f i ≤ L) :
    ∑ i, (μ i - ν i) * f i ≤ L * TV μ ν := by
  rw [tv_eq_excess hμ hν, mul_sum]
  apply sum_le_sum
  intro i _
  have h₁ := mul_le_mul_of_nonneg_right
    (sub_le_sub_left (min_le_right (μ i) (ν i)) (μ i)) (hf i)
  have h₂ := mul_le_mul_of_nonneg_left (hfL i) (sub_nonneg.mpr (min_le_left (μ i) (ν i)))
  simpa only [mul_comm L] using h₁.trans h₂

/-- The event on which the first law has strictly greater mass attains the bound. -/
private theorem exists_attaining_test (hμ : IsLaw μ) (hν : IsLaw ν) :
    ∃ f : Weight n, (∀ i, 0 ≤ f i) ∧ (∀ i, f i ≤ 1) ∧
      TV μ ν = ∑ i, (μ i - ν i) * f i := by
  refine ⟨fun i => if ν i < μ i then 1 else 0, fun i => ?_, fun i => ?_, ?_⟩
  · by_cases h : ν i < μ i <;> simp [h]
  · by_cases h : ν i < μ i <;> simp [h]
  · rw [tv_eq_excess hμ hν]
    apply sum_congr rfl
    intro i _
    by_cases h : ν i < μ i
    · simp [h, min_eq_right h.le]
    · simp [h, min_eq_left (le_of_not_gt h)]

/-- Each pair of rows shares at least the indicated mass. -/
def PairwiseOverlap (ε : ℝ) : Prop := ∀ i k, ε ≤ overlap (P.entry i) (P.entry k)

/-- A single reference law supplies the same lower bound in every row. -/
def Minorizes (ε : ℝ) (π : Weight n) : Prop := ∀ i j, ε * π j ≤ P.entry i j

theorem pairwiseOverlap_of_minorizes (hπ : IsLaw π) (h : Minorizes P ε π) :
    PairwiseOverlap P ε := by
  intro i k
  calc
    ε = ∑ j, ε * π j := by rw [← mul_sum, hπ.2, mul_one]
    _ ≤ overlap (P.entry i) (P.entry k) := sum_le_sum fun j _ => le_min (h i j) (h k j)

private theorem law_nonempty (hμ : IsLaw μ) : (univ : Finset (Fin n)).Nonempty := by
  apply Finset.nonempty_iff_ne_empty.mpr
  intro he
  have hm := hμ.2
  simp [he] at hm

theorem overlap_parameter_le_one (hμ : IsLaw μ) (h : PairwiseOverlap P ε) : ε ≤ 1 := by
  obtain ⟨i, _⟩ := law_nonempty hμ
  simpa only [overlap, min_self, P.row_sum] using h i i

/-- The pairwise Dobrushin bound. Centering a test at its least row expectation
uses only equality of the input masses. Each row expectation differs from
that minimum by at most the largest TV distance between two rows. -/
theorem dobrushin_contraction (h : PairwiseOverlap P ε) (hμ : IsLaw μ) (hν : IsLaw ν) :
    TV (step P μ) (step P ν) ≤ (1 - ε) * TV μ ν := by
  obtain ⟨f, hf, hf₁, hatt⟩ := exists_attaining_test (step_isLaw P hμ) (step_isLaw P hν)
  let w : Weight n := fun i => ∑ j, P.entry i j * f j
  obtain ⟨k, _, hk⟩ := univ.exists_min_image w (law_nonempty hμ)
  have hosc (i : Fin n) : w i - w k ≤ 1 - ε := by
    have ht := test_gap_le (row_isLaw P i) (row_isLaw P k) f hf hf₁
    rw [one_mul, tv_eq_one_sub_overlap (row_isLaw P i) (row_isLaw P k)] at ht
    simp only [sub_mul, sum_sub_distrib] at ht
    exact ht.trans (sub_le_sub_left (h i k) 1)
  calc
    TV (step P μ) (step P ν) = ∑ j, (step P μ j - step P ν j) * f j := hatt
    _ = ∑ i, (μ i - ν i) * w i := by
      simp only [step_diff, sum_mul, w, mul_sum, mul_assoc]
      exact sum_comm
    _ = ∑ i, (μ i - ν i) * (w i - w k) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hμ.2, hν.2, sub_self, zero_mul, sub_zero]
    _ ≤ (1 - ε) * TV μ ν :=
      test_gap_le hμ hν _ (fun i => sub_nonneg.mpr (hk i (mem_univ i))) hosc

theorem minorization_contraction (hπ : IsLaw π) (h : Minorizes P ε π)
    (hμ : IsLaw μ) (hν : IsLaw ν) :
    TV (step P μ) (step P ν) ≤ (1 - ε) * TV μ ν :=
  dobrushin_contraction P (pairwiseOverlap_of_minorizes P hπ h) hμ hν

/-- Law at time `t`, starting from `μ` at time zero. -/
def evolve (μ : Weight n) : ℕ → Weight n
  | 0 => μ
  | t + 1 => step P (evolve μ t)

theorem evolve_isLaw (hμ : IsLaw μ) (t : ℕ) : IsLaw (evolve P μ t) := by
  induction t with
  | zero => exact hμ
  | succ t ih => exact step_isLaw P ih

theorem evolve_step (μ : Weight n) (t : ℕ) :
    evolve P (step P μ) t = evolve P μ (t + 1) := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (step P) ih

theorem geometric_tv_bound (h : PairwiseOverlap P ε) (hμ : IsLaw μ) (hν : IsLaw ν) (t : ℕ) :
    TV (evolve P μ t) (evolve P ν t) ≤ (1 - ε) ^ t * TV μ ν := by
  have hr := sub_nonneg.mpr (overlap_parameter_le_one P hμ h)
  induction t with
  | zero => simp [evolve]
  | succ t ih =>
    calc
      TV (evolve P μ (t + 1)) (evolve P ν (t + 1))
        ≤ (1 - ε) * TV (evolve P μ t) (evolve P ν t) :=
          dobrushin_contraction P h (evolve_isLaw P hμ t) (evolve_isLaw P hν t)
      _ ≤ (1 - ε) * ((1 - ε) ^ t * TV μ ν) := mul_le_mul_of_nonneg_left ih hr
      _ = _ := by rw [pow_succ', mul_assoc]

theorem geometric_bound_tendsto_zero (h : PairwiseOverlap P ε) (hε : 0 < ε)
    (hμ : IsLaw μ) (ν : Weight n) :
    Tendsto (fun t : ℕ => (1 - ε) ^ t * TV μ ν) atTop (𝓝 0) := by
  have hr := tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr (overlap_parameter_le_one P hμ h)) (sub_lt_self 1 hε)
  simpa only [zero_mul] using hr.mul_const (TV μ ν)

theorem trajectories_merge (h : PairwiseOverlap P ε) (hε : 0 < ε)
    (hμ : IsLaw μ) (hν : IsLaw ν) :
    Tendsto (fun t => TV (evolve P μ t) (evolve P ν t)) atTop (𝓝 0) :=
  squeeze_zero (fun _ => tv_nonneg _ _) (geometric_tv_bound P h hμ hν)
    (geometric_bound_tendsto_zero P h hε hμ ν)

/-- A stationary law includes both normalization and invariance. -/
def Stationary (π : Weight n) : Prop := IsLaw π ∧ step P π = π

theorem evolve_stationary (hπ : Stationary P π) (t : ℕ) : evolve P π t = π := by
  induction t with
  | zero => rfl
  | succ t ih => exact (congrArg (step P) ih).trans hπ.2

theorem stationary_unique (h : PairwiseOverlap P ε) (hε : 0 < ε)
    (hμ : Stationary P μ) (hν : Stationary P ν) : μ = ν := by
  have hb := dobrushin_contraction P h hμ.1 hν.1
  rw [hμ.2, hν.2] at hb
  apply (tv_eq_zero_iff μ ν).mp
  by_contra! hn
  have ht := lt_of_le_of_ne (tv_nonneg μ ν) (Ne.symm hn)
  nlinarith [mul_pos hε ht]

/-- Successive laws become geometrically close. This makes each coordinate
Cauchy, and finite sums preserve its limit through the Markov update. -/
theorem exists_stationary_of_overlap (h : PairwiseOverlap P ε) (hε : 0 < ε) (hμ : IsLaw μ) :
    ∃ π, Stationary P π := by
  have hc (i : Fin n) : CauchySeq (fun t => evolve P μ t i) := by
    apply cauchySeq_of_le_geometric (1 - ε) (2 * TV μ (step P μ)) (sub_lt_self 1 hε)
    intro t
    have hb := geometric_tv_bound P h hμ (step_isLaw P hμ) t
    rw [evolve_step] at hb
    rw [Real.dist_eq]
    have hi := coordinate_le_twice_tv (evolve P μ t) (evolve P μ (t + 1)) i
    linarith
  choose π hπ using fun i => cauchySeq_tendsto_of_complete (hc i)
  refine ⟨π, ⟨?_, ?_⟩, ?_⟩
  · exact fun i => ge_of_tendsto' (hπ i) fun t => (evolve_isLaw P hμ t).1 i
  · have hm : Tendsto (fun t => ∑ i, evolve P μ t i) atTop (𝓝 (∑ i, π i)) :=
      tendsto_finsetSum _ fun i _ => hπ i
    simp only [(evolve_isLaw P hμ _).2, tendsto_const_nhds_iff] at hm
    exact hm.symm
  · funext j
    have hs : Tendsto (fun t => step P (evolve P μ t) j) atTop (𝓝 (step P π j)) :=
      tendsto_finsetSum _ fun i _ => (hπ i).mul_const (P.entry i j)
    exact tendsto_nhds_unique hs ((tendsto_add_atTop_iff_nat 1).mpr (hπ j))

/-- The point mass is also a seed law on any nonempty finite state space. -/
def pointMass (i : Fin n) : Weight n := fun j => if j = i then 1 else 0

theorem pointMass_isLaw (i : Fin n) : IsLaw (pointMass i) := by
  constructor
  · intro j
    unfold pointMass
    split <;> norm_num
  · simp [pointMass]

theorem existsUnique_stationary [Nonempty (Fin n)] (h : PairwiseOverlap P ε) (hε : 0 < ε) :
    ∃! π, Stationary P π := by
  obtain ⟨i⟩ := ‹Nonempty (Fin n)›
  obtain ⟨π, hπ⟩ := exists_stationary_of_overlap P h hε (pointMass_isLaw i)
  exact ⟨π, hπ, fun ν hν => stationary_unique P h hε hν hπ⟩

theorem existsUnique_stationary_of_minorizes (hπ : IsLaw π) (h : Minorizes P ε π) (hε : 0 < ε) :
    ∃! ν, Stationary P ν := by
  obtain ⟨i, _⟩ := law_nonempty hπ
  let : Nonempty (Fin n) := ⟨i⟩
  exact existsUnique_stationary P (pairwiseOverlap_of_minorizes P hπ h) hε

theorem convergence_to_stationary (h : PairwiseOverlap P ε) (hε : 0 < ε)
    (hμ : IsLaw μ) (hπ : Stationary P π) :
    (∀ t, TV (evolve P μ t) π ≤ (1 - ε) ^ t * TV μ π) ∧
      Tendsto (fun t => TV (evolve P μ t) π) atTop (𝓝 0) := by
  simpa only [evolve_stationary P hπ] using
    And.intro (geometric_tv_bound P h hμ hπ.1) (trajectories_merge P h hε hμ hπ.1)

section Refresh

/-- Retain the current state with probability `1 - ε`, otherwise sample from `π`. -/
def refresh (π : Weight n) (hπ : IsLaw π) (ε : ℝ) (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) : Kernel n where
  entry i j := (1 - ε) * pointMass i j + ε * π j
  nonneg i j := add_nonneg
    (mul_nonneg (sub_nonneg.mpr h₁) ((pointMass_isLaw i).1 j))
    (mul_nonneg h₀ (hπ.1 j))
  row_sum i := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, (pointMass_isLaw i).2, hπ.2]
    ring

variable (hπ : IsLaw π) (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1)

theorem refresh_minorizes : Minorizes (refresh π hπ ε h₀ h₁) ε π := by
  intro i j
  exact le_add_of_nonneg_left
    (mul_nonneg (sub_nonneg.mpr h₁) ((pointMass_isLaw i).1 j))

theorem step_refresh (hμ : IsLaw μ) (j : Fin n) :
    step (refresh π hπ ε h₀ h₁) μ j = (1 - ε) * μ j + ε * π j := by
  simp only [step, refresh, pointMass, mul_add, sum_add_distrib, ← mul_assoc,
    mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true, ← sum_mul, hμ.2, one_mul]
  ring

theorem refresh_stationary : Stationary (refresh π hπ ε h₀ h₁) π := by
  refine ⟨hπ, funext fun j => ?_⟩
  rw [step_refresh hπ h₀ h₁ hπ]
  ring

/-- Every pair attains the geometric estimate for the refresh kernel. -/
theorem refresh_exact_rate (hμ : IsLaw μ) (hν : IsLaw ν) (t : ℕ) :
    TV (evolve (refresh π hπ ε h₀ h₁) μ t) (evolve (refresh π hπ ε h₀ h₁) ν t) =
      (1 - ε) ^ t * TV μ ν := by
  let R := refresh π hπ ε h₀ h₁
  have hone {a b : Weight n} (ha : IsLaw a) (hb : IsLaw b) :
      TV (step R a) (step R b) = (1 - ε) * TV a b := by
    have hd (j : Fin n) : step R a j - step R b j = (1 - ε) * (a j - b j) := by
      rw [step_refresh hπ h₀ h₁ ha, step_refresh hπ h₀ h₁ hb]
      ring
    simp only [TV, hd, abs_mul, abs_of_nonneg (sub_nonneg.mpr h₁), ← mul_sum]
    ring
  change TV (evolve R μ t) (evolve R ν t) = _
  induction t with
  | zero => simp [evolve]
  | succ t ih =>
    rw [evolve, evolve, hone (evolve_isLaw R hμ t) (evolve_isLaw R hν t), ih, pow_succ']
    ring

end Refresh

/-- Move uniformly to one of the two other states. -/
def triangleWalk : Kernel 3 where
  entry i j := if i = j then 0 else 1 / 2
  nonneg i j := by split <;> norm_num
  row_sum i := by fin_cases i <;> norm_num [Fin.sum_univ_three]

theorem triangle_overlap : PairwiseOverlap triangleWalk (1 / 2) := by
  intro i k
  fin_cases i <;> fin_cases k <;> norm_num [overlap, triangleWalk, Fin.sum_univ_three]

/-- Pairwise overlap can mix a chain even when every column contains a zero. -/
theorem triangle_no_positive_minorization (hε : 0 < ε) {ρ : Weight 3} (hρ : IsLaw ρ) :
    ¬ Minorizes triangleWalk ε ρ := by
  intro h
  have hz (j : Fin 3) : ρ j = 0 := by
    have hj := h j j
    simp only [triangleWalk] at hj
    exact le_antisymm (nonpos_of_mul_nonpos_right hj hε) (hρ.1 j)
  have hm := hρ.2
  simp [hz] at hm

section Absorption

/-- The row at an absorbing state is concentrated on the same state. -/
def Absorbing (i : Fin n) : Prop := P.entry i = pointMass i

theorem step_pointMass (i : Fin n) : step P (pointMass i) = P.entry i := by
  funext j
  simp [step, pointMass, ite_mul]

theorem stationary_pointMass_iff (i : Fin n) : Stationary P (pointMass i) ↔ Absorbing P i := by
  simp [Stationary, pointMass_isLaw, step_pointMass, Absorbing]

theorem pointMass_ne {i k : Fin n} (hik : i ≠ k) : pointMass i ≠ pointMass k := by
  intro h
  simpa [pointMass, hik] using congrFun h i

theorem distinct_absorbers_preclude_mixing {i k : Fin n} (hik : i ≠ k)
    (hi : Absorbing P i) (hk : Absorbing P k) (hε : 0 < ε) : ¬ PairwiseOverlap P ε := by
  intro h
  exact pointMass_ne hik (stationary_unique P h hε
    ((stationary_pointMass_iff P i).mpr hi) ((stationary_pointMass_iff P k).mpr hk))

/-- States 0 and 1 drain to 0. States 2 and 3 drain to 3. -/
def basinSink (i : Fin 4) : Fin 4 := if i < 2 then 0 else 3

def basinKernel : Kernel 4 where
  entry i := pointMass (basinSink i)
  nonneg i j := (pointMass_isLaw (basinSink i)).1 j
  row_sum i := (pointMass_isLaw (basinSink i)).2

/-- Each absorbing state receives the entire initial mass of its own basin. -/
theorem basin_step (μ : Weight 4) : step basinKernel μ =
    ![μ 0 + μ 1, 0, 0, μ 2 + μ 3] := by
  funext j
  fin_cases j <;> norm_num [step, basinKernel, basinSink, pointMass, Fin.sum_univ_four]

theorem basin_after_first (μ : Weight 4) (t : ℕ) :
    evolve basinKernel μ (t + 1) = ![μ 0 + μ 1, 0, 0, μ 2 + μ 3] := by
  induction t with
  | zero => exact basin_step μ
  | succ t ih =>
    rw [evolve, ih, basin_step]
    simp

theorem basin_absorbers : Absorbing basinKernel 0 ∧ Absorbing basinKernel 3 := by
  constructor <;> rfl

/-- An observer of the next law cannot recover the starting state within a basin. -/
theorem basin_same_image :
    pointMass (0 : Fin 4) ≠ pointMass 1 ∧
      step basinKernel (pointMass 0) = step basinKernel (pointMass 1) := by
  refine ⟨pointMass_ne (by decide), ?_⟩
  rw [step_pointMass, step_pointMass]
  rfl

theorem basin_stationary_laws :
    Stationary basinKernel (pointMass 0) ∧ Stationary basinKernel (pointMass 3) ∧
      (pointMass (0 : Fin 4)) ≠ pointMass 3 :=
  ⟨(stationary_pointMass_iff _ _).mpr basin_absorbers.1,
   (stationary_pointMass_iff _ _).mpr basin_absorbers.2, pointMass_ne (by decide)⟩

theorem basin_overlap_boundary :
    PairwiseOverlap basinKernel 0 ∧ ∀ ε > 0, ¬ PairwiseOverlap basinKernel ε := by
  constructor
  · exact fun i k => sum_nonneg fun j _ =>
      le_min (basinKernel.nonneg i j) (basinKernel.nonneg k j)
  · exact fun _ hε => distinct_absorbers_preclude_mixing _ (by decide : (0 : Fin 4) ≠ 3)
      basin_absorbers.1 basin_absorbers.2 hε

end Absorption

end

end DDF.DeepReality.StochasticProcessesMarkovErgodicity
