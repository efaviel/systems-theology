import DDF.FrontierDiscovery.NonCooperativeNashExistenceSpernerBrouwer
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Sequences

/-!
# Fixed points on intervals and triangles, and stability under perturbations

Sperner parity supplies a fully labeled elementary triangle at every positive
mesh denominator. In barycentric coordinates its vertices are at most one mesh
step apart. A convergent subsequence therefore tests all three coordinate
inequalities at the same limit.
-/

namespace DDF.FrontierDiscovery.TopologicalFixedPointBrouwerAndBanachContraction

open Convexity Filter
open scoped Topology NNReal
open DDF.FrontierDiscovery.NonCooperativeNashExistenceSpernerBrouwer

/-- Every continuous self-map of a nonempty closed real interval has a fixed point. -/
theorem brouwer_interval {a b : ℝ} (hab : a ≤ b)
    (f : Set.Icc a b → Set.Icc a b) (hf : Continuous f) : ∃ x, f x = x := by
  let left : Set.Icc a b := ⟨a, le_rfl, hab⟩
  let right : Set.Icc a b := ⟨b, hab, le_rfl⟩
  let : PreconnectedSpace (Set.Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨x, hx⟩ := intermediate_value_univ₂ (continuous_subtype_val.comp hf)
    continuous_subtype_val (a := right) (b := left) (f right).2.2 (f left).2.1
  exact ⟨x, Subtype.ext hx⟩

/-- The closed real triangle in barycentric coordinates. -/
abbrev Triangle := StdSimplex ℝ (Fin 3)

private def coordinates (p : Triangle) : Fin 3 → ℝ := p.weights

private theorem eq_of_weights_le {p q : Triangle} (hle : ∀ i, p.weights i ≤ q.weights i) :
    p = q := by
  apply StdSimplex.ext
  ext i
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp
    (p.total_of_fintype.trans q.total_of_fintype.symm) i (Finset.mem_univ i)

private def latticeCoord {N : ℕ} (v : GridVertex N) : Fin 3 → ℕ := ![v.x, v.y, v.z]

private noncomputable def realize {n : ℕ} (v : GridVertex (n + 1)) : Triangle where
  weights := Finsupp.equivFunOnFinite.symm (fun i => (latticeCoord v i : ℝ) / (n + 1 : ℝ))
  nonneg i := by simp; positivity
  total := by
    have h : (v.x : ℝ) + v.y + v.z = n + 1 := by exact_mod_cast v.total
    simp [Finsupp.sum_fintype, Fin.sum_univ_three, latticeCoord, ← add_div, h,
      show (n : ℝ) + 1 ≠ 0 by positivity]

private theorem realize_weight {n : ℕ} (v : GridVertex (n + 1)) (i : Fin 3) :
    (realize v).weights i = latticeCoord v i / (n + 1 : ℝ) := by simp [realize]

private def corner {N : ℕ} (t : GridTriangle N) : Fin 3 → GridVertex N :=
  ![t.vertices.1, t.vertices.2.1, t.vertices.2.2]

/-- In either orientation, each lattice coordinate changes by at most one step. -/
private theorem corner_step {N : ℕ} (t : GridTriangle N) (k j : Fin 3) :
    latticeCoord t.vertices.1 j ≤ latticeCoord (corner t k) j + 1 ∧
    latticeCoord (corner t k) j ≤ latticeCoord t.vertices.1 j + 1 := by
  rcases t with ⟨r, i | i⟩ <;> fin_cases k <;> fin_cases j <;>
    simp [corner, latticeCoord, GridTriangle.vertices, gridPoint] <;> omega

private theorem corner_dist {n : ℕ} (t : GridTriangle (n + 1)) (k : Fin 3) :
    dist (coordinates (realize t.vertices.1)) (coordinates (realize (corner t k))) ≤
      1 / (n + 1 : ℝ) := by
  have hd : 0 < (n : ℝ) + 1 := by positivity
  apply (dist_pi_le_iff (by positivity)).mpr
  intro j
  obtain ⟨hab, hba⟩ := corner_step t k j
  have ha : (latticeCoord t.vertices.1 j : ℝ) ≤ latticeCoord (corner t k) j + 1 := by
    exact_mod_cast hab
  have hb : (latticeCoord (corner t k) j : ℝ) ≤ latticeCoord t.vertices.1 j + 1 := by
    exact_mod_cast hba
  simp only [coordinates, Real.dist_eq, realize_weight, ← sub_div, abs_div, abs_of_pos hd,
    div_le_div_iff_of_pos_right hd, abs_le]
  constructor <;> linarith

private theorem all_colors : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
    ∀ i : Fin 3, i = a ∨ i = b ∨ i = c := by decide

/-- Without a fixed point, each mesh has a vertex of strict decrease for each
coordinate, all within one mesh step of a common vertex. -/
private theorem rainbow_mesh (f : Triangle → Triangle) (hfree : ∀ p, f p ≠ p) (n : ℕ) :
    ∃ base : Triangle, ∀ i : Fin 3, ∃ p : Triangle,
      dist (coordinates base) (coordinates p) ≤ 1 / (n + 1 : ℝ) ∧
      (f p).weights i < p.weights i := by
  classical
  have decrease (v : GridVertex (n + 1)) :
      ∃ i, (f (realize v)).weights i < (realize v).weights i := by
    by_contra! h
    exact hfree _ (eq_of_weights_le h).symm
  choose color hcolor using decrease
  have face (v : GridVertex (n + 1)) (i : Fin 3) (hz : latticeCoord v i = 0) : color v ≠ i := by
    intro he
    have h := hcolor v
    rw [he, realize_weight, hz] at h
    exact (not_lt_of_ge ((f (realize v)).weights_nonneg i)) (by simpa using h)
  have boundary : IsSperner color := fun v =>
    ⟨face v 0, face v 1, face v 2⟩
  have oddCount := Nat.odd_iff.mp (sperner_2d_odd_rainbow_triangles color boundary)
  obtain ⟨t, ht⟩ := Finset.card_pos.mp
    (show 0 < (trichromaticTriangles color).card by change 0 < rainbowTriangleCount color; omega)
  obtain ⟨hab, hbc, hac⟩ : color t.vertices.1 ≠ color t.vertices.2.1 ∧
      color t.vertices.2.1 ≠ color t.vertices.2.2 ∧ color t.vertices.1 ≠ color t.vertices.2.2 := by
    simpa [trichromaticTriangles, rainbow] using ht
  refine ⟨realize t.vertices.1, fun i => ?_⟩
  have covered : ∃ k : Fin 3, i = color (corner t k) := by
    rcases all_colors _ _ _ hab hbc hac i with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  obtain ⟨k, rfl⟩ := covered
  exact ⟨realize (corner t k), corner_dist t k, hcolor _⟩

/-- Brouwer's fixed point theorem on the closed two-dimensional standard simplex. -/
theorem brouwer_simplex (f : Triangle → Triangle) (hf : Continuous f) : ∃ p, f p = p := by
  classical
  by_contra! hfree
  choose base hbase using rainbow_mesh f hfree
  choose point hdist hlt using hbase
  have emb : Topology.IsEmbedding coordinates := StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 3)
  let : FirstCountableTopology Triangle := emb.firstCountableTopology
  obtain ⟨p, φ, hφ, hp⟩ := CompactSpace.tendsto_subseq base
  have hmesh : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hpoint (i : Fin 3) : Tendsto (fun n => point (φ n) i) atTop (𝓝 p) := by
    apply emb.tendsto_nhds_iff.mpr
    apply (emb.tendsto_nhds_iff.mp hp).congr_dist
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => hdist (φ n) i) hmesh
  apply hfree p
  apply eq_of_weights_le
  intro i
  have coord := StdSimplex.continuous_weights_apply ℝ (M := Fin 3) i
  exact le_of_tendsto_of_tendsto' ((coord.comp hf).continuousAt.tendsto.comp (hpoint i))
    (coord.continuousAt.tendsto.comp (hpoint i)) (fun n => (hlt (φ n) i).le)

/-- The two contractions may have different constants. Only the constant of
the first enters the bound by the uniform discrepancy of the maps. -/
theorem banach_fixedPoint_perturbation {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {L K : ℝ≥0} {f g : E → E} (hf : ContractingWith L f) (hg : ContractingWith K g)
    (hb : BddAbove (Set.range (fun x => ‖f x - g x‖))) :
    ‖hf.fixedPoint f - hg.fixedPoint g‖ ≤ (⨆ x, ‖f x - g x‖) / (1 - (L : ℝ)) := by
  rw [← dist_eq_norm]
  apply hf.dist_fixedPoint_fixedPoint_of_dist_le' g hf.fixedPoint_isFixedPt hg.fixedPoint_isFixedPt
  intro x
  rw [dist_eq_norm]
  exact le_ciSup hb x

end DDF.FrontierDiscovery.TopologicalFixedPointBrouwerAndBanachContraction
