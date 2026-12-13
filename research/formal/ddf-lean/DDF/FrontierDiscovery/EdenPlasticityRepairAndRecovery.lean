import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Eden, plasticity, repair and recovery

The geometric schedule is a model assumption motivated by loss of plasticity
(Dohare et al. 2024) and primacy bias (Nikishin et al. 2022). A bearer label
makes the distinction in Athanasius, De incarnatione 14.1, explicit. Partial
parameter resets in the experiments do not decide personal identity.

Missing outcomes model selective labels (Kilbertus et al. 2020). No assumption
of random observation is used. The survival calculation distinguishes eventual
recovery from a uniform rate, a separate premise in the Romans 5 discussion.
-/

namespace DDF.FrontierDiscovery.EdenPlasticityRepairAndRecovery
open Filter Finset Set
open scoped Topology
noncomputable section

structure Agent where
  bearerId : ℕ
  x : ℝ

def SameBearer (newAgent oldAgent : Agent) : Prop :=
  newAgent.bearerId = oldAgent.bearerId

def plasticity (p₀ r : ℝ) (t : ℕ) := p₀ * r ^ t

def selfUpdate (s : Agent) (p₀ r : ℝ) (u : ℕ → ℝ) (n : ℕ) : Agent :=
  { s with x := s.x + ∑ k ∈ range n, plasticity p₀ r k * u k }

/-- The finite path length itself has a geometric bound, even with reversals. -/
theorem plasticity_path_length_bound {p₀ r M : ℝ} (hp : 0 < p₀) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hM : 0 < M) (u : ℕ → ℝ) (hu : ∀ k, |u k| ≤ M) (n : ℕ) :
    (∑ k ∈ range n, |plasticity p₀ r k * u k|) ≤ p₀ * M / (1 - r) * (1 - r ^ n) := by
  have hd := sub_pos.mpr hr.2
  have hr0 := hr.1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, abs_mul, abs_of_pos (show 0 < plasticity p₀ r n by
      unfold plasticity
      positivity)]
    refine (add_le_add ih (mul_le_mul_of_nonneg_left (hu n)
      (show 0 ≤ plasticity p₀ r n by unfold plasticity; positivity))).trans_eq ?_
    unfold plasticity
    rw [pow_succ]
    field_simp
    ring

/-- Strict at every finite time. The infinite series can attain the bound. -/
theorem bounded_self_update_progress (s : Agent) {p₀ r M : ℝ}
    (hp : 0 < p₀) (hr : r ∈ Ioo (0 : ℝ) 1) (hM : 0 < M)
    (u : ℕ → ℝ) (hu : ∀ k, |u k| ≤ M) (n : ℕ) :
    |(selfUpdate s p₀ r u n).x - s.x| < p₀ * M / (1 - r) := by
  simp only [selfUpdate, add_sub_cancel_left]
  refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs ..).trans
    (plasticity_path_length_bound hp hr hM u hu n)) ?_
  exact mul_lt_of_lt_one_right (div_pos (mul_pos hp hM) (sub_pos.mpr hr.2))
    (sub_lt_self _ (pow_pos hr.1 _))

theorem plasticity_decay_trap (s : Agent) {p₀ r M target : ℝ}
    (hp : 0 < p₀) (hr : r ∈ Ioo (0 : ℝ) 1) (hM : 0 < M)
    (hfar : p₀ * M / (1 - r) < |target - s.x|) :
    ∀ u : ℕ → ℝ, (∀ k, |u k| ≤ M) → ∀ n, (selfUpdate s p₀ r u n).x ≠ target := by
  intro u hu n h
  have hlt := bounded_self_update_progress s hp hr hM u hu n
  rw [h] at hlt
  exact (lt_asymm hlt hfar)

/-- Factory replacement is modeled by allocation of a fresh successor ID.
This convention is specific to replacement, not a claim about all weight edits. -/
def resetAgent (s : Agent) (target : ℝ) : Agent := ⟨s.bearerId + 1, target⟩

theorem factory_reset_changes_bearer (s : Agent) (target : ℝ) :
    (resetAgent s target).x = target ∧ ¬ SameBearer (resetAgent s target) s :=
  ⟨rfl, Nat.succ_ne_self _⟩

/-- An external anchor continually renews the gain on the remaining error. -/
def renew (s : Agent) (target gain : ℝ) : ℕ → Agent
  | 0 => s
  | n + 1 =>
    let a := renew s target gain n
    { a with x := a.x + gain * (target - a.x) }

theorem renewal_exact (s : Agent) (target gain : ℝ) (n : ℕ) :
    SameBearer (renew s target gain n) s ∧
    (renew s target gain n).x = target + (1 - gain) ^ n * (s.x - target) := by
  induction n with
  | zero => exact ⟨rfl, by simp [renew]⟩
  | succ n ih =>
    refine ⟨ih.1, ?_⟩
    simp only [renew, ih.2, pow_succ]
    ring

theorem same_bearer_renewal_converges (s : Agent) (target : ℝ) {gain : ℝ}
    (hg : gain ∈ Ioc (0 : ℝ) 1) :
    (∀ n, SameBearer (renew s target gain n) s) ∧
    Tendsto (fun n => (renew s target gain n).x) atTop (𝓝 target) := by
  refine ⟨fun n => (renewal_exact s target gain n).1, ?_⟩
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hg.2)
    (sub_lt_self 1 hg.1)
  simp only [(renewal_exact s target gain _).2]
  simpa using (h.mul_const (s.x - target)).const_add target

section Repair
variable {V W U : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup U] [Module ℝ U]

/-- Applies in particular to all finite real matrices, with no rank hypothesis. -/
theorem preserving_repair_exists_iff_mem_image_kernel
    (A : V →ₗ[ℝ] W) (B : V →ₗ[ℝ] U) (w : V) (b : U) :
    (∃ Δ, A (w + Δ) = A w ∧ B (w + Δ) = b) ↔
      b - B w ∈ Submodule.map B (LinearMap.ker A) := by
  simp only [Submodule.mem_map, LinearMap.mem_ker, map_add, add_eq_left]
  exact exists_congr fun Δ => and_congr_right fun _ => by rw [eq_sub_iff_add_eq', eq_comm]

/-- Once a repair exists, all repairs form exactly its translate of the common kernel. -/
theorem preserving_repair_solution_affine_space
    (A : V →ₗ[ℝ] W) (B : V →ₗ[ℝ] U) (w Δ Δ₀ : V) (b : U)
    (ha : A (w + Δ₀) = A w) (hb : B (w + Δ₀) = b) :
    (A (w + Δ) = A w ∧ B (w + Δ) = b) ↔
      Δ - Δ₀ ∈ LinearMap.ker A ⊓ LinearMap.ker B := by
  rw [← ha, ← hb]
  simp only [Submodule.mem_inf, LinearMap.mem_ker, map_sub, map_add, sub_eq_zero,
    add_right_inj]

/-- A two-coordinate system can freely change the second coordinate. A demand
to change the protected first coordinate from zero to one is incompatible. -/
theorem full_preservation_impossible_of_incompatible_target :
    let A := LinearMap.fst ℝ ℝ ℝ
    let B := LinearMap.snd ℝ ℝ ℝ
    let w : ℝ × ℝ := 0
    (∃ Δ, A (w + Δ) = A w ∧ B (w + Δ) = 1) ∧
      ¬ ∃ Δ, A (w + Δ) = A w ∧ (LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (w + Δ) = (1, 1) := by
  dsimp
  exact ⟨⟨(0, 1), by simp⟩, by simp⟩
end Repair

structure Observation where
  a : ℝ
  b : ℝ
  m : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hm : 0 ≤ m
  normalized : a + b + m = 1

theorem selective_observation_sharp_identified_interval (o : Observation) (θ : ℝ) :
    (∃ h ∈ Icc (0 : ℝ) 1, o.a + o.m * h = θ) ↔ θ ∈ Icc o.a (o.a + o.m) := by
  constructor
  · rintro ⟨h, ⟨hl, hu⟩, rfl⟩
    exact ⟨le_add_of_nonneg_right (mul_nonneg o.hm hl),
      add_le_add_right (mul_le_of_le_one_right o.hm hu) _⟩
  · rintro ⟨hl, hu⟩
    rcases o.hm.eq_or_lt with hz | hp
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith⟩
    refine ⟨(θ - o.a) / o.m, ⟨div_nonneg (by linarith) hp.le,
      (div_le_one hp).mpr (by linarith)⟩, ?_⟩
    rw [mul_div_cancel₀ _ hp.ne']
    ring

def midpointEstimate (o : Observation) := o.a + o.m / 2

/-- The midpoint attains the bound at the left endpoint. For every competing
estimate one of the two compatible endpoints witnesses at least that error. -/
theorem minimax_absolute_error_eq_half_missing_mass (o : Observation) :
    (∀ θ ∈ Icc o.a (o.a + o.m), |midpointEstimate o - θ| ≤ o.m / 2) ∧
    |midpointEstimate o - o.a| = o.m / 2 ∧
    ∀ e : ℝ, ∃ θ ∈ Icc o.a (o.a + o.m), o.m / 2 ≤ |e - θ| := by
  unfold midpointEstimate
  refine ⟨?_, ?_, ?_⟩
  · rintro θ ⟨hl, hu⟩
    rw [abs_le]
    constructor <;> linarith
  · rw [add_sub_cancel_left, abs_of_nonneg (div_nonneg o.hm (by norm_num))]
  · intro e
    have h := le_add_of_nonneg_right (a := o.a) o.hm
    rcases le_total (o.a + o.m / 2) e with he | he
    · exact ⟨o.a, ⟨le_rfl, h⟩, by linarith [le_abs_self (e - o.a)]⟩
    · exact ⟨o.a + o.m, ⟨h, le_rfl⟩, by linarith [neg_le_abs (e - (o.a + o.m))]⟩

def survival (q : ℕ → ℝ) (N : ℕ) := ∏ k ∈ range N, q k

def telescoping (k : ℕ) : ℝ := (k + 1 : ℝ) / (k + 2)

theorem telescoping_survival_eq_reciprocal (N : ℕ) :
    survival telescoping N = 1 / (N + 1 : ℝ) := by
  unfold survival
  induction N with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, telescoping, Nat.cast_succ]
    field_simp
    ring

theorem almost_sure_recovery_without_uniform_hazard :
    (∀ k, telescoping k ∈ Icc (0 : ℝ) 1) ∧
    Tendsto (survival telescoping) atTop (𝓝 0) ∧
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ k, δ ≤ 1 - telescoping k := by
  have h : Tendsto (survival telescoping) atTop (𝓝 0) := by
    rw [funext telescoping_survival_eq_reciprocal]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨?_, h, ?_⟩
  · intro k
    unfold telescoping
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  · rintro ⟨δ, hδ, hbound⟩
    obtain ⟨k, hk⟩ := (h.eventually (gt_mem_nhds hδ)).exists
    have he : 1 - telescoping k = survival telescoping (k + 1) := by
      rw [telescoping_survival_eq_reciprocal, telescoping, Nat.cast_succ]
      field_simp
      ring
    have hle : survival telescoping (k + 1) ≤ survival telescoping k := by
      rw [telescoping_survival_eq_reciprocal, telescoping_survival_eq_reciprocal, Nat.cast_succ]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    exact (not_lt_of_ge ((hbound k).trans (he.le.trans hle))) hk

theorem uniform_hazard_implies_geometric_tail (q : ℕ → ℝ) (hq : ∀ k, q k ∈ Icc (0 : ℝ) 1)
    {δ : ℝ} (hd : δ ∈ Ioc (0 : ℝ) 1) (h : ∀ k, δ ≤ 1 - q k) (N : ℕ) :
    survival q N ≤ (1 - δ) ^ N := by
  unfold survival
  induction N with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, pow_succ]
    exact mul_le_mul ih (by linarith [h n]) (hq n).1 (pow_nonneg (sub_nonneg.mpr hd.2) _)

/-- A surviving feature must hold across completions. When both a reading and
its denial extend the fragment, the reading is compatible but uncertain. -/
theorem incomplete_witness_certain_vs_compatible {α : Type*} (C : Set α) (P : α → Prop)
    (hC : C.Nonempty) :
    ((∀ c ∈ C, P c) → ∃ c ∈ C, P c) ∧
    ((∃ c ∈ C, P c) ∧ ¬ (∀ c ∈ C, P c) ↔
      (∃ c ∈ C, P c) ∧ ∃ c ∈ C, ¬ P c) := by
  obtain ⟨c, hc⟩ := hC
  refine ⟨fun h => ⟨c, hc, h c hc⟩, ?_⟩
  push Not
  rfl

end
end DDF.FrontierDiscovery.EdenPlasticityRepairAndRecovery
