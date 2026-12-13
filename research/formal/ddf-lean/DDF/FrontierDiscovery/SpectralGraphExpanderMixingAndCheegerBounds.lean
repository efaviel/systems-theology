import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral expansion and edge discrepancy

We use the combinatorial Laplacian and edge expansion per vertex. Edge counts
are oriented from the first set to the second, even when the sets overlap.
-/

namespace DDF.FrontierDiscovery.SpectralGraphExpanderMixingAndCheegerBounds

open Finset Matrix
open scoped BigOperators Matrix

noncomputable section

variable {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Number of ordered adjacent pairs with endpoints in the indicated sets. -/
def edgeCount (S T : Finset (Fin n)) : ℕ :=
  ∑ i ∈ S, (G.neighborFinset i ∩ T).card

def indicator (S : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ S then 1 else 0

/-- Subtract the uniform density at every vertex. -/
def centered (S : Finset (Fin n)) : Fin n → ℝ :=
  indicator S - Function.const _ ((S.card : ℝ) / n)

theorem indicator_decomposition (S : Finset (Fin n)) :
    indicator S = Function.const _ ((S.card : ℝ) / n) + centered S := by
  unfold centered
  abel

theorem indicator_dot (S : Finset (Fin n)) (y : Fin n → ℝ) :
    indicator S ⬝ᵥ y = ∑ i ∈ S, y i := by
  simp [dotProduct, indicator, ite_mul]

theorem indicator_sum (S : Finset (Fin n)) : ∑ i, indicator S i = (S.card : ℝ) := by
  simp [indicator]

theorem centered_sum (hn : 0 < n) (S : Finset (Fin n)) : ∑ i, centered S i = 0 := by
  simp [centered, sum_sub_distrib, indicator_sum]
  field_simp [(Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0)]
  ring

theorem centered_norm_sq (hn : 0 < n) (S : Finset (Fin n)) :
    centered S ⬝ᵥ centered S = S.card * (1 - (S.card : ℝ) / n) := by
  conv_lhs => lhs; unfold centered
  rw [sub_dotProduct, indicator_dot]
  have hc (a : ℝ) : Function.const _ a ⬝ᵥ centered S = 0 := by
    simp [dotProduct, Function.const, ← mul_sum, centered_sum hn]
  rw [hc, sub_zero]
  simp [centered, indicator]
  ring

theorem indicator_adjacency (S T : Finset (Fin n)) :
    indicator S ⬝ᵥ (G.adjMatrix ℝ *ᵥ indicator T) = edgeCount G S T := by
  rw [indicator_dot]
  simp [edgeCount, indicator]

theorem regular_laplacian (hd : G.IsRegularOfDegree d) :
    G.lapMatrix ℝ = (d : Matrix (Fin n) (Fin n) ℝ) - G.adjMatrix ℝ := by
  rw [SimpleGraph.lapMatrix, hd.degMatrix_eq ℝ]

theorem quadratic_form_identity (x : Fin n → ℝ) :
    x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i, ∑ j, G.adjMatrix ℝ i j * (x i - x j) ^ 2 := by
  rw [← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ]
  simp only [SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul]
  ring

theorem quadratic_form_nonneg (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
  simpa only [star_trivial] using (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg x

private theorem laplacian_const (a : ℝ) :
    G.lapMatrix ℝ *ᵥ Function.const _ a = 0 := by
  ext i
  simp [G.lapMatrix_mulVec_apply', Function.const]

theorem centered_cut_energy (S : Finset (Fin n)) :
    centered S ⬝ᵥ (G.lapMatrix ℝ *ᵥ centered S) = edgeCount G S Sᶜ := by
  unfold centered
  rw [mulVec_sub, laplacian_const, sub_zero, sub_dotProduct,
    (G.isSymm_lapMatrix ℝ).dotProduct_mulVec_comm (x := Function.const _ _),
    laplacian_const, dotProduct_zero, sub_zero, indicator_dot]
  simp only [edgeCount, Nat.cast_sum]
  apply sum_congr rfl
  intro i hi
  rw [G.lapMatrix_mulVec_apply']
  calc
    _ = ∑ j ∈ G.neighborFinset i, if j ∈ Sᶜ then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro j _
      by_cases hj : j ∈ S <;> simp [indicator, hi, hj]
    _ = _ := by rw [sum_boole, filter_mem_eq_inter]

def rayleigh (x : Fin n → ℝ) : ℝ := (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) / (x ⬝ᵥ x)

/-- The variational second Laplacian eigenvalue, counting multiplicity at zero. -/
def spectralGap : ℝ :=
  sInf {r : ℝ | ∃ x : Fin n → ℝ, (∑ i, x i) = 0 ∧ x ≠ 0 ∧ rayleigh G x = r}

private theorem rayleigh_nonneg (x : Fin n → ℝ) : 0 ≤ rayleigh G x :=
  div_nonneg (quadratic_form_nonneg G x) (sum_nonneg fun i _ => mul_self_nonneg (x i))

theorem spectralGap_le_rayleigh {x : Fin n → ℝ} (hx : ∑ i, x i = 0) (hx' : x ≠ 0) :
    spectralGap G ≤ rayleigh G x := by
  unfold spectralGap
  refine csInf_le ?_ ⟨x, hx, hx', rfl⟩
  exact ⟨0, by rintro _ ⟨y, _, _, rfl⟩; exact rayleigh_nonneg G y⟩

/-- Edge expansion with the smaller side in the denominator. -/
def cutRatio (S : Finset (Fin n)) : ℝ := (edgeCount G S Sᶜ : ℝ) / S.card

theorem cut_rayleigh_exact {S : Finset (Fin n)} (hs : 0 < S.card) (hlt : S.card < n) :
    rayleigh G (centered S) = (n / ((n : ℝ) - S.card)) * cutRatio G S := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (hs.trans hlt).ne'
  have ha : (S.card : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hb : (n : ℝ) - S.card ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hlt.ne')
  rw [rayleigh, centered_cut_energy, centered_norm_sq (hs.trans hlt), cutRatio]
  rw [show (1 : ℝ) - S.card / n = (n - S.card) / n by field_simp]
  field_simp

theorem centered_ne_zero {S : Finset (Fin n)} (hs : 0 < S.card) (hlt : S.card < n) :
    centered S ≠ 0 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast hs.trans hlt
  have hfrac : (S.card : ℝ) / n < 1 := (div_lt_one hn).mpr (by exact_mod_cast hlt)
  have hpos : 0 < centered S ⬝ᵥ centered S := by
    rw [centered_norm_sq (hs.trans hlt)]
    exact mul_pos (by exact_mod_cast hs) (sub_pos.mpr hfrac)
  intro h
  simp [h] at hpos

/-- The infimum is attained by a genuine Laplacian eigenvector perpendicular to constants. -/
theorem spectralGap_has_eigenvector (hn : 2 ≤ n) :
    ∃ x : Fin n → ℝ, (∑ i, x i) = 0 ∧ x ≠ 0 ∧
      G.lapMatrix ℝ *ᵥ x = spectralGap G • x := by
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    { carrier := {x | ∑ i, x i = 0}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change ∑ i, (x i + y i) = 0
        rw [sum_add_distrib, hx, hy, add_zero]
      smul_mem' := by
        intro a x hx
        change ∑ i, a * x i = 0
        rw [← mul_sum, hx, mul_zero] }
  let D := (G.lapMatrix ℝ).toEuclideanLin
  have invariant : ∀ x ∈ H, D x ∈ H := by
    intro x _
    change ∑ i, (G.lapMatrix ℝ *ᵥ WithLp.ofLp x) i = 0
    rw [← one_dotProduct, (G.isSymm_lapMatrix ℝ).dotProduct_mulVec_comm,
      G.lapMatrix_mulVec_one_eq_zero ℝ, dotProduct_zero]
  have inject (x : H) (hx : WithLp.ofLp x.val = 0) : x = 0 :=
    Subtype.ext (WithLp.ofLp_injective 2 hx)
  let v : Fin n := ⟨0, by omega⟩
  let y : H := ⟨WithLp.toLp 2 (centered {v}), centered_sum (by omega) _⟩
  have hy : y ≠ 0 := by
    intro he
    have hc := congrArg (fun z : H => WithLp.ofLp z.val) he
    exact centered_ne_zero (S := {v}) (by simp) (by simp; omega) hc
  let : Nontrivial H := ⟨⟨y, 0, hy⟩⟩
  let q (z : {x : H // x ≠ 0}) := rayleigh G (WithLp.ofLp z.val.val)
  have hq (z : {x : H // x ≠ 0}) :
      RCLike.re (inner ℝ ((D.restrict invariant) z.val) z.val) / ‖z.val‖ ^ 2 = q z := by
    rw [← real_inner_self_eq_norm_sq]
    rfl
  have hrange : Set.range q =
      {r : ℝ | ∃ x : Fin n → ℝ, (∑ i, x i) = 0 ∧ x ≠ 0 ∧ rayleigh G x = r} := by
    ext r
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, z.val.property, fun hz => z.property (inject _ hz), rfl⟩
    · rintro ⟨x, hx, hne, rfl⟩
      exact ⟨⟨⟨WithLp.toLp 2 x, hx⟩, fun he => hne (congrArg (fun z : H => WithLp.ofLp z.val) he)⟩, rfl⟩
  have hinf : iInf q = spectralGap G := congrArg sInf hrange
  have hsym : D.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_lapMatrix ℝ)
  have heig := (hsym.restrict_invariant invariant).hasEigenvalue_iInf_of_finiteDimensional
  simp_rw [hq] at heig
  rw [hinf] at heig
  obtain ⟨z, he, hz⟩ := heig.exists_hasEigenvector
  exact ⟨_, z.property, fun heq => hz (inject _ heq),
    congrArg (fun w : H => WithLp.ofLp w.val) (Module.End.mem_eigenspace_iff.mp he)⟩

/-- Removing one constant mode leaves exactly the spectrum relevant to the gap,
including any extra zero modes when the graph is disconnected. -/
theorem spectralGap_isLeast_eigenvalue (hn : 2 ≤ n) :
    IsLeast {μ : ℝ | ∃ x : Fin n → ℝ, (∑ i, x i) = 0 ∧ x ≠ 0 ∧ G.lapMatrix ℝ *ᵥ x = μ • x}
      (spectralGap G) := by
  refine ⟨spectralGap_has_eigenvector G hn, ?_⟩
  rintro μ ⟨x, hx, hne, he⟩
  have hq : rayleigh G x = μ := by
    rw [rayleigh, he, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀]
    exact fun hz => hne (dotProduct_self_eq_zero.mp hz)
  exact (spectralGap_le_rayleigh G hx hne).trans_eq hq

theorem cut_rayleigh_le {S : Finset (Fin n)} (hs : 0 < S.card) (hsmall : 2 * S.card ≤ n) :
    rayleigh G (centered S) ≤ 2 * cutRatio G S := by
  have hlt : S.card < n := by omega
  have hden : (0 : ℝ) < n - (S.card : ℝ) := sub_pos.mpr (by exact_mod_cast hlt)
  rw [cut_rayleigh_exact G hs hlt]
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  apply (div_le_iff₀ hden).mpr
  have h : 2 * (S.card : ℝ) ≤ n := by exact_mod_cast hsmall
  linarith

def smallCuts (n : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter fun S => 0 < S.card ∧ 2 * S.card ≤ n

private theorem smallCuts_nonempty (hn : 2 ≤ n) : (smallCuts n).Nonempty := by
  let v : Fin n := ⟨0, by omega⟩
  exact ⟨{v}, by simp [smallCuts, hn]⟩

/-- Minimum edge expansion over all nonempty sets of at most half the vertices. -/
def cheegerConstant (hn : 2 ≤ n) : ℝ :=
  ((smallCuts n).image (cutRatio G)).min' ((smallCuts_nonempty hn).image _)

theorem exists_minimizing_cut (hn : 2 ≤ n) :
    ∃ S ∈ smallCuts n, cutRatio G S = cheegerConstant G hn :=
  mem_image.mp (min'_mem _ _)

theorem cheegerConstant_le_cut (hn : 2 ≤ n) {S : Finset (Fin n)} (hS : S ∈ smallCuts n) :
    cheegerConstant G hn ≤ cutRatio G S :=
  min'_le _ _ (mem_image_of_mem _ hS)

theorem minimizing_cut_rayleigh (hn : 2 ≤ n) :
    ∃ S ∈ smallCuts n, cutRatio G S = cheegerConstant G hn ∧
      rayleigh G (centered S) ≤ 2 * cheegerConstant G hn := by
  obtain ⟨S, hS, hmin⟩ := exists_minimizing_cut G hn
  obtain ⟨hs, hsmall⟩ := (mem_filter.mp hS).2
  exact ⟨S, hS, hmin, hmin ▸ cut_rayleigh_le G hs hsmall⟩

theorem cheeger_easy_bound (hn : 2 ≤ n) : spectralGap G / 2 ≤ cheegerConstant G hn := by
  obtain ⟨S, hS, _, hcut⟩ := minimizing_cut_rayleigh G hn
  obtain ⟨hs, hsmall⟩ := (mem_filter.mp hS).2
  have hgap := spectralGap_le_rayleigh G (centered_sum (by omega) S)
    (centered_ne_zero hs (by omega))
  linarith

/-- Regularity makes the two discarded constant components contribute exactly
the uniform edge prediction. -/
theorem centered_discrepancy (hn : 0 < n) (hd : G.IsRegularOfDegree d) (S T : Finset (Fin n)) :
    centered S ⬝ᵥ (G.adjMatrix ℝ *ᵥ centered T) =
      edgeCount G S T - (d / (n : ℝ)) * S.card * T.card := by
  have act (a : ℝ) : G.adjMatrix ℝ *ᵥ Function.const _ a = Function.const _ (d * a) := by
    ext i
    exact SimpleGraph.adjMatrix_mulVec_const_apply_of_regular hd
  have hz (a : ℝ) : Function.const _ a ⬝ᵥ (G.adjMatrix ℝ *ᵥ centered T) = 0 := by
    rw [(G.isSymm_adjMatrix).dotProduct_mulVec_comm, act]
    simp [dotProduct, Function.const, ← sum_mul, centered_sum hn]
  conv_lhs => lhs; unfold centered
  rw [sub_dotProduct, hz, sub_zero, centered, mulVec_sub, dotProduct_sub,
    indicator_adjacency, act, indicator_dot]
  simp [Function.const]
  ring

/-- Euclidean norm in coordinates. -/
def l2 (x : Fin n → ℝ) : ℝ := Real.sqrt (x ⬝ᵥ x)

/-- Bilinear form of the nontrivial adjacency spectral radius bound. -/
def NontrivialRadiusBound (ρ : ℝ) : Prop :=
  ∀ u v : Fin n → ℝ, (∑ i, u i) = 0 → (∑ i, v i) = 0 →
    |u ⬝ᵥ (G.adjMatrix ℝ *ᵥ v)| ≤ ρ * l2 u * l2 v

theorem abs_dot_le_l2 (u v : Fin n → ℝ) : |u ⬝ᵥ v| ≤ l2 u * l2 v := by
  calc
    |u ⬝ᵥ v| ≤ ∑ i, |u i * v i| := abs_sum_le_sum_abs _ _
    _ ≤ l2 u * l2 v := by
      have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => |u i|) (fun i => |v i|)
      simp only [sq_abs, ← abs_mul] at h
      simpa only [pow_two, l2, dotProduct] using h

/-- Cauchy-Schwarz converts an operator norm estimate into the bilinear mixing hypothesis. -/
theorem radiusBound_of_operator_bound {ρ : ℝ}
    (h : ∀ v : Fin n → ℝ, (∑ i, v i) = 0 → l2 (G.adjMatrix ℝ *ᵥ v) ≤ ρ * l2 v) :
    NontrivialRadiusBound G ρ := by
  intro u v _ hv
  calc
    _ ≤ l2 u * l2 (G.adjMatrix ℝ *ᵥ v) := abs_dot_le_l2 _ _
    _ ≤ l2 u * (ρ * l2 v) := mul_le_mul_of_nonneg_left (h v hv) (Real.sqrt_nonneg _)
    _ = _ := by ring

theorem expander_mixing_centered (hn : 0 < n) (hd : G.IsRegularOfDegree d)
    {ρ : ℝ} (hρ : NontrivialRadiusBound G ρ) (S T : Finset (Fin n)) :
    |(edgeCount G S T : ℝ) - (d / (n : ℝ)) * S.card * T.card| ≤
      ρ * Real.sqrt (S.card * (1 - (S.card : ℝ) / n)) *
        Real.sqrt (T.card * (1 - (T.card : ℝ) / n)) := by
  simpa only [centered_discrepancy G hn hd, l2, centered_norm_sq hn] using
    hρ (centered S) (centered T) (centered_sum hn S) (centered_sum hn T)

theorem expander_mixing_lemma (hn : 0 < n) (hd : G.IsRegularOfDegree d)
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : NontrivialRadiusBound G ρ) (S T : Finset (Fin n)) :
    |(edgeCount G S T : ℝ) - (d / (n : ℝ)) * S.card * T.card| ≤
      ρ * Real.sqrt ((S.card : ℝ) * T.card) := by
  have shrink (U : Finset (Fin n)) :
      Real.sqrt (U.card * (1 - (U.card : ℝ) / n)) ≤ Real.sqrt U.card := by
    apply Real.sqrt_le_sqrt
    have h : 0 ≤ (U.card : ℝ) / n := by positivity
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) U.card) h]
  apply (expander_mixing_centered G hn hd hρ S T).trans
  rw [Real.sqrt_mul (Nat.cast_nonneg S.card) (T.card : ℝ), ← mul_assoc ρ (Real.sqrt S.card)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (shrink S) hρ₀) (shrink T)
    (Real.sqrt_nonneg _) (mul_nonneg hρ₀ (Real.sqrt_nonneg _))

section CompleteGraph

private theorem allOnes_mulVec {x : Fin n → ℝ} (hx : ∑ i, x i = 0) :
    (Matrix.of 1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x = 0 := by
  ext i
  simpa [mulVec, dotProduct] using hx

/-- On the entire mean-zero space, complete-graph adjacency is negative identity. -/
theorem complete_adjacency_action {x : Fin n → ℝ} (hx : ∑ i, x i = 0) :
    (⊤ : SimpleGraph (Fin n)).adjMatrix ℝ *ᵥ x = -x := by
  change (SimpleGraph.completeGraph (Fin n)).adjMatrix ℝ *ᵥ x = _
  rw [SimpleGraph.adjMatrix_completeGraph_eq_of_one_sub_one, sub_mulVec, allOnes_mulVec hx,
    one_mulVec, zero_sub]

theorem complete_radius_one : NontrivialRadiusBound (⊤ : SimpleGraph (Fin n)) 1 := by
  intro u v _ hv
  rw [complete_adjacency_action hv, dotProduct_neg, abs_neg, one_mul]
  exact abs_dot_le_l2 u v

theorem complete_spectralGap (hn : 2 ≤ n) : spectralGap (⊤ : SimpleGraph (Fin n)) = n := by
  obtain ⟨x, hx, hne, he⟩ := spectralGap_has_eigenvector (⊤ : SimpleGraph (Fin n)) hn
  rw [SimpleGraph.lapMatrix_top, sub_mulVec, natCast_mulVec, allOnes_mulVec hx, sub_zero,
    Fintype.card_fin] at he
  exact smul_left_injective ℝ hne he.symm

/-- Identical sets attain equality in the centered mixing bound on every complete graph. -/
theorem complete_diagonal_discrepancy (hn : 0 < n) (S : Finset (Fin n)) :
    |(edgeCount (⊤ : SimpleGraph (Fin n)) S S : ℝ) -
      ((n - 1 : ℕ) / (n : ℝ)) * S.card * S.card| = S.card * (1 - (S.card : ℝ) / n) := by
  have hd : (⊤ : SimpleGraph (Fin n)).IsRegularOfDegree (n - 1) := by
    simpa using (SimpleGraph.IsRegularOfDegree.top (V := Fin n))
  rw [← centered_discrepancy _ hn hd, complete_adjacency_action (centered_sum hn S),
    dotProduct_neg, abs_neg]
  have h : 0 ≤ centered S ⬝ᵥ centered S := sum_nonneg fun i _ => mul_self_nonneg _
  rw [abs_of_nonneg h, centered_norm_sq hn]

/-- The leading constant of coarse mixing is sharp over the family of complete graphs:
singleton discrepancies approach one, with the radius and both cardinalities equal to one. -/
theorem coarse_mixing_sharp {c : ℝ} (hc : c < 1) :
    ∃ (m : ℕ) (v : Fin m), 2 ≤ m ∧
      c < |(edgeCount (⊤ : SimpleGraph (Fin m)) {v} {v} : ℝ) - (m - 1 : ℕ) / (m : ℝ)| := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - c))
  let m := k + 2
  let v : Fin m := ⟨0, by dsimp [m]; omega⟩
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hmgt : 1 / (1 - c) < (m : ℝ) := hk.trans (by dsimp [m]; push_cast; linarith)
  have hmul := (div_lt_iff₀ (sub_pos.mpr hc)).mp hmgt
  have hsmall : 1 / (m : ℝ) < 1 - c := (div_lt_iff₀ hmpos).mpr (by linarith)
  refine ⟨m, v, hm, ?_⟩
  have he := complete_diagonal_discrepancy (n := m) (by omega) {v}
  simp only [card_singleton, Nat.cast_one, mul_one, one_mul] at he
  rw [he]
  linarith

/-- On the complete graph with four vertices the half cut realizes both Cheeger
equality and centered mixing equality. Its four crossing edges and its two
internal orientations are counted directly. -/
theorem complete_four_tight :
    let K : SimpleGraph (Fin 4) := ⊤
    let S : Finset (Fin 4) := {0, 1}
    K.IsRegularOfDegree 3 ∧ NontrivialRadiusBound K 1 ∧
      spectralGap K = 4 ∧ cheegerConstant K (by decide) = 2 ∧
      S.card = 2 ∧ edgeCount K S Sᶜ = 4 ∧ edgeCount K S S = 2 ∧
      |(edgeCount K S S : ℝ) - (3 / 4 : ℝ) * S.card * S.card| = 1 := by
  dsimp only
  let K : SimpleGraph (Fin 4) := ⊤
  let S : Finset (Fin 4) := {0, 1}
  have hs : S.card = 2 := by decide
  have hb : edgeCount K S Sᶜ = 4 := by decide
  have he : edgeCount K S S = 2 := by decide
  have hd : K.IsRegularOfDegree 3 := SimpleGraph.IsRegularOfDegree.top
  have hg : spectralGap K = 4 := by exact_mod_cast complete_spectralGap (n := 4) (by decide)
  have hmem : S ∈ smallCuts 4 := mem_filter.mpr ⟨mem_univ _, by rw [hs]; decide⟩
  have hlo := cheeger_easy_bound K (by decide)
  have hhi := cheegerConstant_le_cut K (by decide) hmem
  rw [hg] at hlo
  rw [cutRatio, hb, hs] at hhi
  refine ⟨hd, complete_radius_one, hg, by linarith, hs, hb, he, ?_⟩
  change |(edgeCount K S S : ℝ) - 3 / 4 * S.card * S.card| = 1
  norm_num [he, hs]

end CompleteGraph

set_option maxHeartbeats 400000 in
/-- In the four-cycle, the cut along the two color classes crosses all four
edges. An adjacent pair crosses only two, so a bound by twice the minimum
expansion cannot apply to the Rayleigh quotient of every half cut. -/
theorem four_cycle_nonminimizing_cut :
    let C := (⊤ : SimpleGraph Bool).comap (fun i : Fin 4 => decide (i.val < 2))
    let S : Finset (Fin 4) := {0, 1}
    C.IsRegularOfDegree 2 ∧ S ∈ smallCuts 4 ∧ rayleigh C (centered S) = 4 ∧
      2 * cheegerConstant C (by decide) < rayleigh C (centered S) := by
  dsimp only
  let C := (⊤ : SimpleGraph Bool).comap (fun i : Fin 4 => decide (i.val < 2))
  let S : Finset (Fin 4) := {0, 1}
  let T : Finset (Fin 4) := {0, 2}
  have hs : S.card = 2 := by decide
  have ht : T.card = 2 := by decide
  have hbs : edgeCount C S Sᶜ = 4 := by decide
  have hbt : edgeCount C T Tᶜ = 2 := by decide
  have hS : S ∈ smallCuts 4 := mem_filter.mpr ⟨mem_univ _, by rw [hs]; decide⟩
  have hT : T ∈ smallCuts 4 := mem_filter.mpr ⟨mem_univ _, by rw [ht]; decide⟩
  have hR := cut_rayleigh_exact C (S := S) (by rw [hs]; decide) (by rw [hs]; decide)
  norm_num [cutRatio, hbs, hs] at hR
  have hmin := cheegerConstant_le_cut C (by decide) hT
  norm_num [cutRatio, hbt, ht] at hmin
  refine ⟨?_, hS, hR, ?_⟩
  · change ∀ i : Fin 4, C.degree i = 2
    decide
  · change 2 * cheegerConstant C _ < rayleigh C (centered S)
    rw [hR]
    calc
      _ ≤ (2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hmin (by norm_num)
      _ < 4 := by norm_num

end

/- Audit transitive dependencies, including private helpers and generated theorems. -/
run_cmd do
  let locals := (← Lean.getEnv).constants.map₂
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  unless locals.contains ``complete_four_tight do throwError "Missing complete graph witness"
  let mut count : Nat := 0
  for (name, info) in locals.toList do
    if info.isTheorem then
      for dep in ← Lean.collectAxioms name do
        unless allowed.contains dep do throwError "{name} depends on {dep}"
      count := count + 1
  Lean.logInfo m!"Checked the transitive foundations of {count} local theorems."

end DDF.FrontierDiscovery.SpectralGraphExpanderMixingAndCheegerBounds
