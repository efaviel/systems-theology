import DDF.Foundations.ModalAndOntology
import DDF.Foundations.WeightedGraphLaplaciansAndFlows
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Interior Bosonic Thermal-Entropy Mixing, Discrete Dirichlet-to-Neumann Inversion, and Finite-Memory / Presentation Obstructions

This standalone mathematical module formalizes three coupled structural results:

1. **Part I: Interior-Transmissivity Bosonic Entropy Photon-Number Inequality (`0 < η < 1`)**:
   We define the single-mode bosonic thermal entropy function
   `bosonicG t = (t + 1) * Real.log (t + 1) - t * Real.log t` for `t ≥ 0`
   (continuously attaining `bosonicG 0 = 0`), establish its exact first derivative
   `bosonicG'(t) = Real.log (t + 1) - Real.log t = Real.log ((t + 1) / t) > 0` and
   exact second derivative `bosonicG''(t) = 1 / (t + 1) - 1 / t = -1 / (t * (t + 1)) < 0`
   for all `t > 0`, deduce `StrictMonoOn` and `StrictConcaveOn` on both `(0, ∞)` and `[0, ∞)`,
   prove strict convex-mixing superadditivity of `bosonicG` for every interior
   transmissivity `0 < η < 1` (strict whenever `t_A ≠ t_B`, exact equality iff `t_A = t_B`),
   and show that for positive thermal photon scales `t_A, t_B, t_C > 0`, the entropy-level
   EPNI inequality `bosonicG (η * t_A + (1 - η) * t_B) ≤ bosonicG t_C` is equivalent via
   strict monotonicity to the thermal-scale mixing bound `η * t_A + (1 - η) * t_B ≤ t_C`
   and implies `η * bosonicG t_A + (1 - η) * bosonicG t_B ≤ bosonicG t_C` (strictly
   whenever `t_A ≠ t_B`).

2. **Part II: Discrete Dirichlet-to-Neumann (Schur-Complement) Interior Non-Uniqueness vs. Restricted Uniqueness**:
   For any finite undirected conductivity network partitioned into boundary nodes `B`
   and interior nodes `I` with weighted graph Laplacian `L = [[L_BB, L_BI], [L_IB, L_II]]`,
   we formalize the exact Schur-complement Dirichlet-to-Neumann (DtN) boundary operator
   `Λ_γ := L_BB - L_BI * L_II⁻¹ * L_IB`, prove unconditional symmetry as well as
   harmonic-extension uniqueness and Kirchhoff zero-row-sum conservation for nonsingular `L_II`,
   and establish three concrete boundary-inversion results:
   - Explicit positive-conductance interior non-uniqueness under identical exact `2 × 2` DtN map
     on both a 3-node series network (`(2, 6)` vs. `(3, 3)`, both giving `Λ = (3/2) • [[1, -1], [-1, 1]]`
     with strictly distinct interior harmonic potentials `3/4 ≠ 1/2`) and a 4-node 2-boundary +
     2-interior series chain (`(2, 2, 2)` vs. `(1, 6, 3)`, both giving `Λ = (2/3) • [[1, -1], [-1, 1]]`
     with strictly distinct interior potentials `(1/3, 2/3)` vs. `(2/3, 7/9)`);
   - Exact 3-terminal Star-Triangle (Y-Delta) DtN identity equating a 4-node network with an
     interior hub (`I = Fin 1`) and a 3-node boundary-only triangle (`I = Fin 0`);
   - Converse uniqueness on the symmetric regular series subclass `c₁ = c₂`, where `Λ` uniquely
     recovers `c = 2 * Λ 0 0`.

3. **Part III: Noiseless One-Pass Finite-Memory Bottleneck and Presentation-Dependent Invariant Separation**:
   - Any deterministic one-pass streaming machine with at most `bits` bits of working memory
     (`Fintype.card Q ≤ 2 ^ bits`) must collide on two distinct prefixes from any class `H`
     with `2 ^ bits < Fintype.card H`, forcing identical states and outputs across every
     continuation suffix and making any suffix-separated target (witnessed concretely by
     exact repeated-block detection on length `bits + 1`) uncomputable; conversely, a
     `2 ^ bits`-state shift register faithfully memorizes all `bits`-bit binary prefixes
     without collision.
   - On `ZMod 6`, both `{1}` (cardinality 1) and `{2, 3}` (cardinality 2) are irredundant
     (inclusion-minimal) generating sets of the exact same finite additive group, proving
     that irredundant presentation generator count cannot be treated as an intrinsic
     isomorphism invariant (in contrast to the set of attainable generating cardinalities,
     which is preserved under every additive group isomorphism).
-/

namespace DDF.FrontierDiscovery.InteriorBosonicEPNIAndDirichletToNeumannInversion

open Filter Finset Set
open scoped Topology Matrix BigOperators

/-! ## Part I: Genuine Interior-Transmissivity Bosonic Entropy Photon-Number Inequality -/

section BosonicEPNI

noncomputable section

/-- Single-mode bosonic thermal entropy function on mean thermal photon number `t : ℝ`:
`g(t) = (t + 1) * log (t + 1) - t * log t`. Since `Real.log 0 = 0` in Mathlib,
`bosonicG 0 = 0` holds natively and continuously. -/
def bosonicG (t : ℝ) : ℝ :=
  (t + 1) * Real.log (t + 1) - t * Real.log t

@[simp]
theorem bosonicG_zero : bosonicG 0 = 0 := by
  simp [bosonicG]

/-- `bosonicG` is continuous everywhere on `ℝ`. -/
theorem continuous_bosonicG : Continuous bosonicG := by
  unfold bosonicG
  exact (Real.continuous_mul_log.comp (continuous_id.add continuous_const)).sub
    Real.continuous_mul_log

/-- `bosonicG` is continuous on the closed nonnegative half-line `[0, ∞)`. -/
theorem continuousOn_bosonicG_Ici : ContinuousOn bosonicG (Set.Ici 0) :=
  continuous_bosonicG.continuousOn

/-- `bosonicG` is continuous on the open positive half-line `(0, ∞)`. -/
theorem continuousOn_bosonicG_Ioi : ContinuousOn bosonicG (Set.Ioi 0) :=
  continuous_bosonicG.continuousOn

/-- Exact first derivative of `bosonicG` at every `t > 0`:
`bosonicG'(t) = Real.log (t + 1) - Real.log t`. -/
theorem hasDerivAt_bosonicG {t : ℝ} (ht : 0 < t) :
    HasDerivAt bosonicG (Real.log (t + 1) - Real.log t) t := by
  have ht1 : t + 1 ≠ 0 := by linarith
  have hshift : HasDerivAt (fun y : ℝ => y + 1) 1 t :=
    (hasDerivAt_id' t).add_const (1 : ℝ)
  have h1 : HasDerivAt (fun y : ℝ => (y + 1) * Real.log (y + 1)) (Real.log (t + 1) + 1) t := by
    have hcomp := (Real.hasDerivAt_mul_log ht1).comp t hshift
    rw [mul_one] at hcomp
    exact hcomp
  have h2 : HasDerivAt (fun y : ℝ => y * Real.log y) (Real.log t + 1) t :=
    Real.hasDerivAt_mul_log ht.ne'
  have hsub : HasDerivAt (fun y : ℝ => (y + 1) * Real.log (y + 1) - y * Real.log y)
      ((Real.log (t + 1) + 1) - (Real.log t + 1)) t :=
    h1.sub h2
  have hval : (Real.log (t + 1) + 1) - (Real.log t + 1) = Real.log (t + 1) - Real.log t := by ring
  rw [hval] at hsub
  exact hsub

/-- Closed-form `deriv bosonicG t` for `t > 0`. -/
theorem deriv_bosonicG {t : ℝ} (ht : 0 < t) :
    deriv bosonicG t = Real.log (t + 1) - Real.log t :=
  (hasDerivAt_bosonicG ht).deriv

/-- Ratio form `deriv bosonicG t = Real.log ((t + 1) / t)` for `t > 0`. -/
theorem deriv_bosonicG_eq_log_div {t : ℝ} (ht : 0 < t) :
    deriv bosonicG t = Real.log ((t + 1) / t) := by
  have ht1 : t + 1 ≠ 0 := by linarith
  rw [deriv_bosonicG ht, Real.log_div ht1 ht.ne']

/-- Strictly positive first derivative of `bosonicG` on `(0, ∞)`. -/
theorem deriv_bosonicG_pos {t : ℝ} (ht : 0 < t) :
    0 < deriv bosonicG t := by
  rw [deriv_bosonicG_eq_log_div ht]
  exact Real.log_pos ((one_lt_div ht).mpr (by linarith))

/-- Exact second derivative of `bosonicG` at every `t > 0`:
`(deriv bosonicG)'(t) = 1 / (t + 1) - 1 / t`. -/
theorem hasDerivAt_bosonicG_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv bosonicG) (1 / (t + 1) - 1 / t) t := by
  have h1 : HasDerivAt (fun y : ℝ => Real.log (y + 1)) (1 / (t + 1)) t :=
    ((hasDerivAt_id' t).add_const (1 : ℝ)).log (by linarith)
  have h2 : HasDerivAt (fun y : ℝ => Real.log y) (1 / t) t := by
    rw [one_div]
    exact Real.hasDerivAt_log ht.ne'
  have hdiff : HasDerivAt (fun y : ℝ => Real.log (y + 1) - Real.log y) (1 / (t + 1) - 1 / t) t :=
    h1.sub h2
  have hev : deriv bosonicG =ᶠ[𝓝 t] fun y : ℝ => Real.log (y + 1) - Real.log y :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun y hy => deriv_bosonicG hy
  exact hdiff.congr_of_eventuallyEq hev

/-- Closed-form second derivative `deriv^[2] bosonicG t = -1 / (t * (t + 1))` for `t > 0`. -/
theorem deriv2_bosonicG {t : ℝ} (ht : 0 < t) :
    deriv^[2] bosonicG t = -1 / (t * (t + 1)) := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply]
  rw [(hasDerivAt_bosonicG_deriv ht).deriv]
  field_simp <;> ring

/-- Strictly negative second derivative of `bosonicG` on `(0, ∞)`. -/
theorem deriv2_bosonicG_neg {t : ℝ} (ht : 0 < t) :
    deriv^[2] bosonicG t < 0 := by
  rw [deriv2_bosonicG ht]
  have hden : 0 < t * (t + 1) := mul_pos ht (by linarith)
  exact div_neg_of_neg_of_pos (by norm_num) hden

/-- `bosonicG` is strictly increasing on `[0, ∞)`. -/
theorem bosonicG_strictMonoOn_Ici : StrictMonoOn bosonicG (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) continuousOn_bosonicG_Ici ?_
  intro t ht
  simp only [Set.nonempty_Iio, interior_Ici', Set.mem_Ioi] at ht
  exact deriv_bosonicG_pos ht

/-- `bosonicG` is strictly increasing on `(0, ∞)`. -/
theorem bosonicG_strictMonoOn : StrictMonoOn bosonicG (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) continuousOn_bosonicG_Ioi ?_
  intro t ht
  rw [interior_Ioi, Set.mem_Ioi] at ht
  exact deriv_bosonicG_pos ht

/-- Positivity of `bosonicG` for every strictly positive mean photon number `t > 0`. -/
theorem bosonicG_pos {t : ℝ} (ht : 0 < t) : 0 < bosonicG t := by
  have h := bosonicG_strictMonoOn_Ici (le_rfl : (0 : ℝ) ≤ 0) ht.le ht
  rwa [bosonicG_zero] at h

/-- Nonnegativity of `bosonicG` for every `t ≥ 0`. -/
theorem bosonicG_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ bosonicG t := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp
  · exact (bosonicG_pos hpos).le

/-- `bosonicG` is strictly concave on `[0, ∞)`. -/
theorem bosonicG_strictConcaveOn_Ici : StrictConcaveOn ℝ (Set.Ici 0) bosonicG := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ici 0) continuousOn_bosonicG_Ici ?_
  intro t ht
  simp only [Set.nonempty_Iio, interior_Ici', Set.mem_Ioi] at ht
  exact deriv2_bosonicG_neg ht

/-- `bosonicG` is strictly concave on `(0, ∞)`. -/
theorem bosonicG_strictConcaveOn : StrictConcaveOn ℝ (Set.Ioi 0) bosonicG := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ioi 0) continuousOn_bosonicG_Ioi ?_
  intro t ht
  rw [interior_Ioi, Set.mem_Ioi] at ht
  exact deriv2_bosonicG_neg ht

/-- Genuine interior-transmissivity bosonic thermal-entropy mixing bound:
for every interior beam-splitter transmissivity `0 < η < 1` and every pair of
positive thermal photon numbers `t_A > 0, t_B > 0`, the mixed thermal entropy
`bosonicG (η * t_A + (1 - η) * t_B)` dominates the convex mixture
`η * bosonicG t_A + (1 - η) * bosonicG t_B`, with strict inequality whenever
`t_A ≠ t_B` and exact equality whenever `t_A = t_B`. -/
theorem interior_bosonic_thermal_entropy_superadditivity
    {η t_A t_B : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hA : 0 < t_A) (hB : 0 < t_B) :
    η * bosonicG t_A + (1 - η) * bosonicG t_B ≤ bosonicG (η * t_A + (1 - η) * t_B) ∧
    (t_A ≠ t_B →
      η * bosonicG t_A + (1 - η) * bosonicG t_B < bosonicG (η * t_A + (1 - η) * t_B)) ∧
    (t_A = t_B →
      η * bosonicG t_A + (1 - η) * bosonicG t_B = bosonicG (η * t_A + (1 - η) * t_B)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := bosonicG_strictConcaveOn.concaveOn.2 hA hB hη0.le (sub_nonneg.mpr hη1.le) (by ring)
    simpa only [smul_eq_mul] using h
  · intro hne
    have h := bosonicG_strictConcaveOn.2 hA hB hne hη0 (sub_pos.mpr hη1) (by ring)
    simpa only [smul_eq_mul] using h
  · intro heq
    subst heq
    have h1 : η * t_A + (1 - η) * t_A = t_A := by ring
    have h2 : η * bosonicG t_A + (1 - η) * bosonicG t_A = bosonicG t_A := by ring
    rw [h1, h2]

/-- Equality characterization for interior bosonic thermal-entropy mixing:
for `0 < η < 1` and `t_A, t_B > 0`, equality holds if and only if `t_A = t_B`. -/
theorem interior_bosonic_thermal_entropy_eq_iff
    {η t_A t_B : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hA : 0 < t_A) (hB : 0 < t_B) :
    η * bosonicG t_A + (1 - η) * bosonicG t_B = bosonicG (η * t_A + (1 - η) * t_B) ↔
      t_A = t_B := by
  have hsup := interior_bosonic_thermal_entropy_superadditivity hη0 hη1 hA hB
  constructor
  · intro heq
    by_contra hne
    exact ne_of_lt (hsup.2.1 hne) heq
  · exact hsup.2.2

/-- Exact equivalence between the entropy-level EPNI inequality and the inverted
thermal-scale mixing inequality at every interior transmissivity `0 < η < 1`. -/
theorem interior_bosonic_epni_thermal_scale_iff
    {η t_A t_B t_C : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hA : 0 < t_A) (hB : 0 < t_B) (hC : 0 < t_C) :
    bosonicG (η * t_A + (1 - η) * t_B) ≤ bosonicG t_C ↔
      η * t_A + (1 - η) * t_B ≤ t_C := by
  have hmix : 0 < η * t_A + (1 - η) * t_B :=
    add_pos (mul_pos hη0 hA) (mul_pos (sub_pos.mpr hη1) hB)
  exact bosonicG_strictMonoOn.le_iff_le hmix hC

/-- Genuine interior-transmissivity bosonic EPNI thermal-scale inversion theorem:
for every interior transmissivity `0 < η < 1` and positive thermal photon scales
`t_A, t_B, t_C > 0` with entropies `S_A = bosonicG t_A`, `S_B = bosonicG t_B`,
`S_C = bosonicG t_C`, the entropy lower bound `bosonicG (η * t_A + (1 - η) * t_B) ≤ S_C`
inverts uniquely to the convex thermal-scale mixing bound `η * t_A + (1 - η) * t_B ≤ t_C`
and implies `η * S_A + (1 - η) * S_B ≤ S_C` (strictly whenever `t_A ≠ t_B`). -/
theorem interior_bosonic_epni_thermal_scale
    {η t_A t_B t_C S_A S_B S_C : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1)
    (hA : 0 < t_A) (hB : 0 < t_B) (hC : 0 < t_C)
    (hSA : S_A = bosonicG t_A) (hSB : S_B = bosonicG t_B) (hSC : S_C = bosonicG t_C)
    (hEPNI : bosonicG (η * t_A + (1 - η) * t_B) ≤ S_C) :
    η * t_A + (1 - η) * t_B ≤ t_C ∧
    η * S_A + (1 - η) * S_B ≤ S_C ∧
    (t_A ≠ t_B → η * S_A + (1 - η) * S_B < S_C) := by
  have hle : bosonicG (η * t_A + (1 - η) * t_B) ≤ bosonicG t_C := by
    rwa [← hSC]
  have ht : η * t_A + (1 - η) * t_B ≤ t_C :=
    (interior_bosonic_epni_thermal_scale_iff hη0 hη1 hA hB hC).mp hle
  have hsup := interior_bosonic_thermal_entropy_superadditivity hη0 hη1 hA hB
  refine ⟨ht, ?_, ?_⟩
  · rw [hSA, hSB]
    exact hsup.1.trans hEPNI
  · intro hne
    rw [hSA, hSB]
    exact lt_of_lt_of_le (hsup.2.1 hne) hEPNI

end

end BosonicEPNI

/-! ## Part II: Discrete Dirichlet-to-Neumann (Schur-Complement) Interior Non-Uniqueness vs. Uniqueness Boundary -/

section DiscreteDirichletToNeumann

noncomputable section

/-- A finite undirected resistor/conductivity network partitioned into boundary
nodes `B` and interior nodes `I`, equipped with symmetric nonnegative edge
conductances `cond`. -/
structure ConductivityNetwork (B I : Type*) where
  cond : (B ⊕ I) → (B ⊕ I) → ℝ
  symm : ∀ u v, cond u v = cond v u
  nonneg : ∀ u v, 0 ≤ cond u v

/-- Weighted graph Laplacian `L` of a finite conductivity network on `B ⊕ I`. -/
def laplacian {B I : Type*} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    (N : ConductivityNetwork B I) : Matrix (B ⊕ I) (B ⊕ I) ℝ :=
  Matrix.of fun u v => (if u = v then ∑ w : B ⊕ I, N.cond u w else 0) - N.cond u v

/-- Boundary-boundary block `L_BB` of the graph Laplacian. -/
def laplacianBB {B I : Type*} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    (N : ConductivityNetwork B I) : Matrix B B ℝ :=
  (laplacian N).toBlocks₁₁

/-- Boundary-interior coupling block `L_BI` of the graph Laplacian. -/
def laplacianBI {B I : Type*} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    (N : ConductivityNetwork B I) : Matrix B I ℝ :=
  (laplacian N).toBlocks₁₂

/-- Interior-boundary coupling block `L_IB` of the graph Laplacian. -/
def laplacianIB {B I : Type*} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    (N : ConductivityNetwork B I) : Matrix I B ℝ :=
  (laplacian N).toBlocks₂₁

/-- Interior-interior block `L_II` of the graph Laplacian. -/
def laplacianII {B I : Type*} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    (N : ConductivityNetwork B I) : Matrix I I ℝ :=
  (laplacian N).toBlocks₂₂

/-- Exact Schur-complement Dirichlet-to-Neumann (DtN) boundary operator
`Λ_γ := L_BB - L_BI * L_II⁻¹ * L_IB`. -/
def dtnMap {B I : Type*} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    (N : ConductivityNetwork B I) : Matrix B B ℝ :=
  laplacianBB N - laplacianBI N * (laplacianII N)⁻¹ * laplacianIB N

/-- Interior harmonic extension mapping boundary potential `u_B` to the interior
potential `u_I = -(L_II⁻¹ *ᵥ (L_IB *ᵥ u_B))`. -/
def harmonicInterior {B I : Type*} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    (N : ConductivityNetwork B I) (u_B : B → ℝ) : I → ℝ :=
  -((laplacianII N)⁻¹ *ᵥ (laplacianIB N *ᵥ u_B))

section HubBridge

variable {B I : Type*} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]

private def ConductivityNetwork.toWeightedGraph (N : ConductivityNetwork B I) :
    DDF.Foundations.WeightedGraphLaplaciansAndFlows.WeightedGraph (B ⊕ I) :=
  DDF.Foundations.WeightedGraphLaplaciansAndFlows.WeightedGraph.ofSymmetricNonneg
    N.cond N.nonneg N.symm

private theorem laplacian_eq_toWeightedGraph (N : ConductivityNetwork B I) :
    laplacian N = N.toWeightedGraph.laplacian :=
  (DDF.Foundations.WeightedGraphLaplaciansAndFlows.WeightedGraph.ofSymmetricNonneg_laplacian_eq
    N.cond N.nonneg N.symm).symm

private theorem laplacianBB_eq (N : ConductivityNetwork B I) :
    laplacianBB N = DDF.Foundations.WeightedGraphLaplaciansAndFlows.laplacianBB N.toWeightedGraph :=
  congrArg Matrix.toBlocks₁₁ (laplacian_eq_toWeightedGraph N)

private theorem laplacianBI_eq (N : ConductivityNetwork B I) :
    laplacianBI N = DDF.Foundations.WeightedGraphLaplaciansAndFlows.laplacianBI N.toWeightedGraph :=
  congrArg Matrix.toBlocks₁₂ (laplacian_eq_toWeightedGraph N)

private theorem laplacianIB_eq (N : ConductivityNetwork B I) :
    laplacianIB N = DDF.Foundations.WeightedGraphLaplaciansAndFlows.laplacianIB N.toWeightedGraph :=
  congrArg Matrix.toBlocks₂₁ (laplacian_eq_toWeightedGraph N)

private theorem laplacianII_eq (N : ConductivityNetwork B I) :
    laplacianII N = DDF.Foundations.WeightedGraphLaplaciansAndFlows.laplacianII N.toWeightedGraph :=
  congrArg Matrix.toBlocks₂₂ (laplacian_eq_toWeightedGraph N)

private theorem dtnMap_eq (N : ConductivityNetwork B I) :
    dtnMap N = DDF.Foundations.WeightedGraphLaplaciansAndFlows.dtnMap N.toWeightedGraph := by
  unfold dtnMap DDF.Foundations.WeightedGraphLaplaciansAndFlows.dtnMap
  rw [laplacianBB_eq, laplacianBI_eq, laplacianIB_eq, laplacianII_eq]

private theorem harmonicInterior_eq (N : ConductivityNetwork B I) (u_B : B → ℝ) :
    harmonicInterior N u_B =
      DDF.Foundations.WeightedGraphLaplaciansAndFlows.harmonicInterior N.toWeightedGraph u_B := by
  unfold harmonicInterior DDF.Foundations.WeightedGraphLaplaciansAndFlows.harmonicInterior
  rw [laplacianII_eq, laplacianIB_eq]

end HubBridge

/-- The graph Laplacian of any undirected conductivity network is symmetric. -/
theorem laplacian_isSymm {B I : Type*} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    (N : ConductivityNetwork B I) :
    (laplacian N).IsSymm := by
  rw [laplacian_eq_toWeightedGraph]
  exact N.toWeightedGraph.laplacian_isSymm

/-- Kirchhoff zero-row-sum property: every constant potential lies in the kernel
of the graph Laplacian. -/
theorem laplacian_mulVec_ones {B I : Type*} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    (N : ConductivityNetwork B I) :
    laplacian N *ᵥ (fun _ => (1 : ℝ)) = 0 := by
  rw [laplacian_eq_toWeightedGraph]
  exact N.toWeightedGraph.laplacian_mulVec_ones

theorem laplacianBB_isSymm {B I : Type*} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    (N : ConductivityNetwork B I) :
    (laplacianBB N).IsSymm := by
  rw [laplacianBB_eq]
  exact DDF.Foundations.WeightedGraphLaplaciansAndFlows.laplacianBB_isSymm N.toWeightedGraph

theorem laplacianBI_transpose {B I : Type*} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    (N : ConductivityNetwork B I) :
    (laplacianBI N)ᵀ = laplacianIB N := by
  rw [laplacianBI_eq, laplacianIB_eq]
  exact DDF.Foundations.WeightedGraphLaplaciansAndFlows.laplacianBI_transpose N.toWeightedGraph

theorem laplacianIB_transpose {B I : Type*} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    (N : ConductivityNetwork B I) :
    (laplacianIB N)ᵀ = laplacianBI N := by
  rw [laplacianIB_eq, laplacianBI_eq]
  exact DDF.Foundations.WeightedGraphLaplaciansAndFlows.laplacianIB_transpose N.toWeightedGraph

theorem laplacianII_isSymm {B I : Type*} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    (N : ConductivityNetwork B I) :
    (laplacianII N).IsSymm := by
  rw [laplacianII_eq]
  exact DDF.Foundations.WeightedGraphLaplaciansAndFlows.laplacianII_isSymm N.toWeightedGraph

/-- Symmetry (reciprocity) of the Schur-complement Dirichlet-to-Neumann boundary map. -/
theorem dtnMap_isSymm {B I : Type*} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    (N : ConductivityNetwork B I) :
    (dtnMap N).IsSymm := by
  rw [dtnMap_eq]
  exact DDF.Foundations.WeightedGraphLaplaciansAndFlows.dtnMap_isSymm N.toWeightedGraph

/-- Unique solvability of the interior discrete Laplace equation when `L_II` is nonsingular:
`L_IB *ᵥ u_B + L_II *ᵥ u_I = 0` holds if and only if `u_I = harmonicInterior N u_B`. -/
theorem harmonicInterior_iff
    {B I : Type*} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    (N : ConductivityNetwork B I) (hII : IsUnit (laplacianII N).det)
    (u_B : B → ℝ) (u_I : I → ℝ) :
    laplacianIB N *ᵥ u_B + laplacianII N *ᵥ u_I = 0 ↔ u_I = harmonicInterior N u_B := by
  rw [laplacianIB_eq, laplacianII_eq, harmonicInterior_eq]
  rw [laplacianII_eq] at hII
  exact DDF.Foundations.WeightedGraphLaplaciansAndFlows.harmonicInterior_iff
    N.toWeightedGraph hII u_B u_I

/-- Exact Schur-complement flux identity: evaluating the boundary current flux at
the harmonic interior extension `u_I = harmonicInterior N u_B` yields `dtnMap N *ᵥ u_B`. -/
theorem dtnMap_mulVec_eq_boundary_flux
    {B I : Type*} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    (N : ConductivityNetwork B I) (u_B : B → ℝ) :
    laplacianBB N *ᵥ u_B + laplacianBI N *ᵥ harmonicInterior N u_B = dtnMap N *ᵥ u_B := by
  rw [laplacianBB_eq, laplacianBI_eq, harmonicInterior_eq, dtnMap_eq]
  exact DDF.Foundations.WeightedGraphLaplaciansAndFlows.dtnMap_mulVec_eq_boundary_flux
    N.toWeightedGraph u_B

/-- Full block harmonic-extension equation: applying the global graph Laplacian
to `(u_B, harmonicInterior N u_B)` produces zero interior current and exact
boundary current flux `dtnMap N *ᵥ u_B`. -/
theorem laplacian_harmonic_extension
    {B I : Type*} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    (N : ConductivityNetwork B I) (hII : IsUnit (laplacianII N).det) (u_B : B → ℝ) :
    laplacian N *ᵥ Sum.elim u_B (harmonicInterior N u_B) =
      Sum.elim (dtnMap N *ᵥ u_B) 0 := by
  rw [laplacian_eq_toWeightedGraph, harmonicInterior_eq, dtnMap_eq]
  rw [laplacianII_eq] at hII
  exact DDF.Foundations.WeightedGraphLaplaciansAndFlows.laplacian_harmonic_extension
    N.toWeightedGraph hII u_B

/-- Dirichlet energy conservation across Schur elimination: the boundary quadratic form
of `dtnMap N` equals the full graph Dirichlet energy of the harmonic interior extension. -/
theorem dtnMap_dirichlet_eq_harmonic_dirichlet
    {B I : Type*} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    (N : ConductivityNetwork B I) (hII : IsUnit (laplacianII N).det) (u_B : B → ℝ) :
    u_B ⬝ᵥ (dtnMap N *ᵥ u_B) =
      Sum.elim u_B (harmonicInterior N u_B) ⬝ᵥ
        (laplacian N *ᵥ Sum.elim u_B (harmonicInterior N u_B)) := by
  rw [dtnMap_eq, harmonicInterior_eq, laplacian_eq_toWeightedGraph]
  rw [laplacianII_eq] at hII
  exact DDF.Foundations.WeightedGraphLaplaciansAndFlows.dtnMap_dirichlet_eq_harmonic_dirichlet
    N.toWeightedGraph hII u_B

/-- Positive semidefiniteness of the Schur-complement DtN boundary operator whenever
`L_II` is nonsingular. -/
theorem dtnMap_posSemidef
    {B I : Type*} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    (N : ConductivityNetwork B I) (hII : IsUnit (laplacianII N).det) :
    (dtnMap N).PosSemidef := by
  rw [dtnMap_eq]
  rw [laplacianII_eq] at hII
  exact DDF.Foundations.WeightedGraphLaplaciansAndFlows.dtnMap_posSemidef
    N.toWeightedGraph hII

/-- Boundary Kirchhoff conservation: every constant boundary potential is in the
kernel of `dtnMap N` whenever `L_II` is nonsingular. -/
theorem dtnMap_mulVec_ones
    {B I : Type*} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    (N : ConductivityNetwork B I) (hII : IsUnit (laplacianII N).det) :
    dtnMap N *ᵥ (fun _ => (1 : ℝ)) = 0 := by
  rw [dtnMap_eq]
  rw [laplacianII_eq] at hII
  exact DDF.Foundations.WeightedGraphLaplaciansAndFlows.dtnMap_mulVec_ones
    N.toWeightedGraph hII

/-- For any boundary-only network (`I = Fin 0`), the Schur correction vanishes
identically and `dtnMap N = laplacianBB N`. -/
theorem dtnMap_empty_interior {B : Type*} [Fintype B] [DecidableEq B]
    (N : ConductivityNetwork B (Fin 0)) :
    dtnMap N = laplacianBB N := by
  rw [dtnMap_eq, laplacianBB_eq]
  exact DDF.Foundations.WeightedGraphLaplaciansAndFlows.dtnMap_empty_interior
    N.toWeightedGraph

/-! ### Subsection 2A: Series Two-Boundary One-Interior Network and Non-Uniqueness vs. Symmetric Uniqueness -/

/-- Conductance function of the 3-node series network connecting boundary nodes
`b₀, b₁ : Fin 2` through a single interior node `i₀ : Fin 1` with edge
conductances `c₁` (on `(b₀, i₀)`) and `c₂` (on `(b₁, i₀)`). -/
def seriesCond (c₁ c₂ : ℝ) (u v : Fin 2 ⊕ Fin 1) : ℝ :=
  match u, v with
  | Sum.inl i, Sum.inr _ => if i.val = 0 then c₁ else c₂
  | Sum.inr _, Sum.inl j => if j.val = 0 then c₁ else c₂
  | _, _ => 0

/-- Bundled 3-node series conductivity network (`B = Fin 2`, `I = Fin 1`). -/
def seriesNetwork (c₁ c₂ : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    ConductivityNetwork (Fin 2) (Fin 1) where
  cond := seriesCond c₁ c₂
  symm u v := by rcases u with _ | _ <;> rcases v with _ | _ <;> rfl
  nonneg u v := by
    rcases u with _ | _ <;> rcases v with _ | _ <;> simp only [seriesCond]
    · exact le_rfl
    · split_ifs <;> assumption
    · split_ifs <;> assumption
    · exact le_rfl

theorem seriesNetwork_laplacianBB {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    laplacianBB (seriesNetwork c₁ c₂ hc₁ hc₂) = !![c₁, 0; 0, c₂] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [laplacianBB, laplacian, Matrix.toBlocks₁₁, seriesNetwork, seriesCond]

theorem seriesNetwork_laplacianBI {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    laplacianBI (seriesNetwork c₁ c₂ hc₁ hc₂) = !![-c₁; -c₂] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [laplacianBI, laplacian, Matrix.toBlocks₁₂, seriesNetwork, seriesCond]

theorem seriesNetwork_laplacianIB {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    laplacianIB (seriesNetwork c₁ c₂ hc₁ hc₂) = !![-c₁, -c₂] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [laplacianIB, laplacian, Matrix.toBlocks₂₁, seriesNetwork, seriesCond]

theorem seriesNetwork_laplacianII {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    laplacianII (seriesNetwork c₁ c₂ hc₁ hc₂) = !![c₁ + c₂] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [laplacianII, laplacian, Matrix.toBlocks₂₂, seriesNetwork, seriesCond]

theorem seriesNetwork_laplacianII_mul_inv {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    laplacianII (seriesNetwork c₁ c₂ hc₁.le hc₂.le) * !![(c₁ + c₂)⁻¹] = 1 := by
  have hsum : c₁ + c₂ ≠ 0 := by linarith
  rw [seriesNetwork_laplacianII]
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply]
  exact mul_inv_cancel₀ hsum

theorem seriesNetwork_laplacianII_isUnit {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    IsUnit (laplacianII (seriesNetwork c₁ c₂ hc₁.le hc₂.le)).det :=
  Matrix.isUnit_det_of_right_inverse (seriesNetwork_laplacianII_mul_inv hc₁ hc₂)

theorem seriesNetwork_laplacianII_inv {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (laplacianII (seriesNetwork c₁ c₂ hc₁.le hc₂.le))⁻¹ = !![(c₁ + c₂)⁻¹] :=
  Matrix.inv_eq_right_inv (seriesNetwork_laplacianII_mul_inv hc₁ hc₂)

/-- Exact closed-form Schur-complement Dirichlet-to-Neumann matrix for the
series network: `Λ = (c₁ * c₂ / (c₁ + c₂)) • !![1, -1; -1, 1]`. -/
theorem seriesNetwork_dtnMap {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    dtnMap (seriesNetwork c₁ c₂ hc₁.le hc₂.le) =
      (c₁ * c₂ / (c₁ + c₂)) • !![(1 : ℝ), -1; -1, 1] := by
  unfold dtnMap
  rw [seriesNetwork_laplacianBB, seriesNetwork_laplacianBI, seriesNetwork_laplacianIB,
    seriesNetwork_laplacianII_inv hc₁ hc₂]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply] <;>
    field_simp <;> ring

/-- Exact closed-form harmonic interior potential of the series network:
`u_I 0 = (c₁ * u_B 0 + c₂ * u_B 1) / (c₁ + c₂)`. -/
theorem seriesNetwork_harmonicInterior {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (u_B : Fin 2 → ℝ) :
    harmonicInterior (seriesNetwork c₁ c₂ hc₁.le hc₂.le) u_B 0 =
      (c₁ * u_B 0 + c₂ * u_B 1) / (c₁ + c₂) := by
  unfold harmonicInterior
  rw [seriesNetwork_laplacianII_inv hc₁ hc₂, seriesNetwork_laplacianIB]
  simp [Matrix.mulVec, dotProduct]
  rw [div_eq_mul_inv]
  ring

/-- Explicit interior non-uniqueness under identical exact Dirichlet-to-Neumann boundary map:
the strictly positive conductance networks `(c₁, c₂) = (2, 6)` and `(c₁, c₂) = (3, 3)`
produce the exact same `2 × 2` DtN matrix `(3 / 2) • !![1, -1; -1, 1]` while having
strictly distinct interior conductivities `(2, 6) ≠ (3, 3)` and strictly distinct
interior harmonic potentials (`3 / 4 ≠ 1 / 2`) for the boundary drive `u_B = ![0, 1]`. -/
theorem distinct_positive_interior_conductivities_same_dtn_map :
    let N₁ := seriesNetwork 2 6 (by norm_num) (by norm_num)
    let N₂ := seriesNetwork 3 3 (by norm_num) (by norm_num)
    let uB : Fin 2 → ℝ := ![0, 1]
    ((2 : ℝ), (6 : ℝ)) ≠ (3, 3) ∧
    N₁.cond (Sum.inl 0) (Sum.inr 0) ≠ N₂.cond (Sum.inl 0) (Sum.inr 0) ∧
    dtnMap N₁ = dtnMap N₂ ∧
    dtnMap N₁ = (3 / 2 : ℝ) • !![(1 : ℝ), -1; -1, 1] ∧
    harmonicInterior N₁ uB 0 = 3 / 4 ∧
    harmonicInterior N₂ uB 0 = 1 / 2 ∧
    harmonicInterior N₁ uB 0 ≠ harmonicInterior N₂ uB 0 := by
  dsimp only
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h6 : (0 : ℝ) < 6 := by norm_num
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hΛ₁ : dtnMap (seriesNetwork 2 6 h2.le h6.le) =
      (3 / 2 : ℝ) • !![(1 : ℝ), -1; -1, 1] := by
    rw [seriesNetwork_dtnMap h2 h6]
    congr 1
    norm_num
  have hΛ₂ : dtnMap (seriesNetwork 3 3 h3.le h3.le) =
      (3 / 2 : ℝ) • !![(1 : ℝ), -1; -1, 1] := by
    rw [seriesNetwork_dtnMap h3 h3]
    congr 1
    norm_num
  have h0 : (![(0 : ℝ), 1] : Fin 2 → ℝ) 0 = 0 := rfl
  have h1 : (![(0 : ℝ), 1] : Fin 2 → ℝ) 1 = 1 := rfl
  have hu₁ : harmonicInterior (seriesNetwork 2 6 h2.le h6.le) ![0, 1] 0 = 3 / 4 := by
    rw [seriesNetwork_harmonicInterior h2 h6, h0, h1]
    norm_num
  have hu₂ : harmonicInterior (seriesNetwork 3 3 h3.le h3.le) ![0, 1] 0 = 1 / 2 := by
    rw [seriesNetwork_harmonicInterior h3 h3, h0, h1]
    norm_num
  refine ⟨by intro h; have hfst := congrArg Prod.fst h; norm_num at hfst,
    by simp [seriesNetwork, seriesCond] <;> norm_num,
    hΛ₁.trans hΛ₂.symm, hΛ₁, hu₁, hu₂, ?_⟩
  rw [hu₁, hu₂]
  norm_num

/-- Boundary-indistinguishability blindness (via `ModalAndOntology.no_functional_of_fiber_separation`):
no downstream functional of the exact `2 × 2` Dirichlet-to-Neumann matrix can recover either
interior edge conductance or interior harmonic potential across `ConductivityNetwork (Fin 2) (Fin 1)`. -/
theorem no_dtn_readout_of_interior_conductivity_or_potential :
    (¬ ∃ f : Matrix (Fin 2) (Fin 2) ℝ → ℝ,
      ∀ N : ConductivityNetwork (Fin 2) (Fin 1),
        f (dtnMap N) = N.cond (Sum.inl 0) (Sum.inr 0)) ∧
    (¬ ∃ f : Matrix (Fin 2) (Fin 2) ℝ → ℝ,
      ∀ N : ConductivityNetwork (Fin 2) (Fin 1),
        f (dtnMap N) = harmonicInterior N ![0, 1] 0) := by
  obtain ⟨_, hcond, hdtn, _, _, _, hpot⟩ :=
    distinct_positive_interior_conductivities_same_dtn_map
  exact ⟨DDF.Foundations.ModalAndOntology.no_functional_of_fiber_separation
      (obs := fun N : ConductivityNetwork (Fin 2) (Fin 1) => dtnMap N)
      (target := fun N : ConductivityNetwork (Fin 2) (Fin 1) => N.cond (Sum.inl 0) (Sum.inr 0))
      hdtn hcond,
    DDF.Foundations.ModalAndOntology.no_functional_of_fiber_separation
      (obs := fun N : ConductivityNetwork (Fin 2) (Fin 1) => dtnMap N)
      (target := fun N : ConductivityNetwork (Fin 2) (Fin 1) => harmonicInterior N ![0, 1] 0)
      hdtn hpot⟩

/-- Converse uniqueness on a restricted regular subclass: on the symmetric positive
series family `c₁ = c₂ = c > 0`, the Dirichlet-to-Neumann boundary matrix uniquely
identifies the interior conductivity via the exact inversion formula `c = 2 * Λ 0 0`. -/
theorem symmetric_series_conductivity_uniquely_identified_from_dtn
    {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') :
    c = 2 * dtnMap (seriesNetwork c c hc.le hc.le) 0 0 ∧
    (dtnMap (seriesNetwork c c hc.le hc.le) = dtnMap (seriesNetwork c' c' hc'.le hc'.le) →
      c = c') := by
  have hdiag : ∀ {x : ℝ} (hx : 0 < x),
      dtnMap (seriesNetwork x x hx.le hx.le) 0 0 = x / 2 := by
    intro x hx
    rw [seriesNetwork_dtnMap hx hx]
    simp only [Matrix.smul_apply, smul_eq_mul]
    have h1 : (!![(1 : ℝ), -1; -1, 1]) 0 0 = 1 := rfl
    rw [h1, mul_one]
    field_simp <;> ring
  refine ⟨?_, ?_⟩
  · rw [hdiag hc]
    ring
  · intro heq
    have h00 : dtnMap (seriesNetwork c c hc.le hc.le) 0 0 =
        dtnMap (seriesNetwork c' c' hc'.le hc'.le) 0 0 := by
      rw [heq]
    rw [hdiag hc, hdiag hc'] at h00
    linarith

/-! ### Subsection 2B: Concrete Four-Node (2 Boundary + 2 Interior) Series Chain Non-Uniqueness -/

/-- Conductance function of the 4-node series chain `b₀ -(c₁)- i₀ -(c₂)- i₁ -(c₃)- b₁`
with 2 boundary nodes (`B = Fin 2`) and 2 interior nodes (`I = Fin 2`). -/
def fourNodeChainCond (c₁ c₂ c₃ : ℝ) (u v : Fin 2 ⊕ Fin 2) : ℝ :=
  match u, v with
  | Sum.inl i, Sum.inr j =>
      if i.val = 0 ∧ j.val = 0 then c₁ else if i.val = 1 ∧ j.val = 1 then c₃ else 0
  | Sum.inr j, Sum.inl i =>
      if i.val = 0 ∧ j.val = 0 then c₁ else if i.val = 1 ∧ j.val = 1 then c₃ else 0
  | Sum.inr j₁, Sum.inr j₂ =>
      if j₁.val ≠ j₂.val then c₂ else 0
  | Sum.inl _, Sum.inl _ => 0

/-- Bundled 4-node series chain conductivity network (`B = Fin 2`, `I = Fin 2`). -/
def fourNodeChainNetwork (c₁ c₂ c₃ : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) :
    ConductivityNetwork (Fin 2) (Fin 2) where
  cond := fourNodeChainCond c₁ c₂ c₃
  symm u v := by
    rcases u with _ | _ <;> rcases v with _ | _
    · rfl
    · rfl
    · rfl
    · simp only [fourNodeChainCond, ne_comm]
  nonneg u v := by
    rcases u with _ | _ <;> rcases v with _ | _ <;> simp only [fourNodeChainCond]
    · exact le_rfl
    · split_ifs <;> first | assumption | exact le_rfl
    · split_ifs <;> first | assumption | exact le_rfl
    · split_ifs <;> first | assumption | exact le_rfl

theorem fourNodeChain_laplacianBB {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) :
    laplacianBB (fourNodeChainNetwork c₁ c₂ c₃ hc₁ hc₂ hc₃) = !![c₁, 0; 0, c₃] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [laplacianBB, laplacian, Matrix.toBlocks₁₁, fourNodeChainNetwork, fourNodeChainCond]

theorem fourNodeChain_laplacianBI {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) :
    laplacianBI (fourNodeChainNetwork c₁ c₂ c₃ hc₁ hc₂ hc₃) = !![-c₁, 0; 0, -c₃] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [laplacianBI, laplacian, Matrix.toBlocks₁₂, fourNodeChainNetwork, fourNodeChainCond]

theorem fourNodeChain_laplacianIB {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) :
    laplacianIB (fourNodeChainNetwork c₁ c₂ c₃ hc₁ hc₂ hc₃) = !![-c₁, 0; 0, -c₃] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [laplacianIB, laplacian, Matrix.toBlocks₂₁, fourNodeChainNetwork, fourNodeChainCond]

theorem fourNodeChain_laplacianII {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) :
    laplacianII (fourNodeChainNetwork c₁ c₂ c₃ hc₁ hc₂ hc₃) =
      !![c₁ + c₂, -c₂; -c₂, c₂ + c₃] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [laplacianII, laplacian, Matrix.toBlocks₂₂, fourNodeChainNetwork, fourNodeChainCond] <;>
    ring

theorem fourNodeChain_laplacianII_mul_inv {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    laplacianII (fourNodeChainNetwork c₁ c₂ c₃ hc₁.le hc₂.le hc₃.le) *
      ((c₁ * c₂ + c₂ * c₃ + c₁ * c₃)⁻¹ • !![c₂ + c₃, c₂; c₂, c₁ + c₂]) = 1 := by
  rw [fourNodeChain_laplacianII]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply] <;>
    field_simp <;> ring

theorem fourNodeChain_laplacianII_isUnit {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    IsUnit (laplacianII (fourNodeChainNetwork c₁ c₂ c₃ hc₁.le hc₂.le hc₃.le)).det :=
  Matrix.isUnit_det_of_right_inverse (fourNodeChain_laplacianII_mul_inv hc₁ hc₂ hc₃)

theorem fourNodeChain_laplacianII_inv {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (laplacianII (fourNodeChainNetwork c₁ c₂ c₃ hc₁.le hc₂.le hc₃.le))⁻¹ =
      (c₁ * c₂ + c₂ * c₃ + c₁ * c₃)⁻¹ • !![c₂ + c₃, c₂; c₂, c₁ + c₂] :=
  Matrix.inv_eq_right_inv (fourNodeChain_laplacianII_mul_inv hc₁ hc₂ hc₃)

/-- Exact closed-form Schur-complement DtN matrix for the 4-node series chain:
`Λ = (c₁ * c₂ * c₃ / (c₁ * c₂ + c₂ * c₃ + c₁ * c₃)) • !![1, -1; -1, 1]`. -/
theorem fourNodeChain_dtnMap {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    dtnMap (fourNodeChainNetwork c₁ c₂ c₃ hc₁.le hc₂.le hc₃.le) =
      (c₁ * c₂ * c₃ / (c₁ * c₂ + c₂ * c₃ + c₁ * c₃)) • !![(1 : ℝ), -1; -1, 1] := by
  unfold dtnMap
  rw [fourNodeChain_laplacianBB, fourNodeChain_laplacianBI, fourNodeChain_laplacianIB,
    fourNodeChain_laplacianII_inv hc₁ hc₂ hc₃]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply] <;>
    field_simp <;> ring

theorem fourNodeChain_harmonicInterior_zero {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (u_B : Fin 2 → ℝ) :
    harmonicInterior (fourNodeChainNetwork c₁ c₂ c₃ hc₁.le hc₂.le hc₃.le) u_B 0 =
      ((c₂ + c₃) * c₁ * u_B 0 + c₂ * c₃ * u_B 1) / (c₁ * c₂ + c₂ * c₃ + c₁ * c₃) := by
  unfold harmonicInterior
  rw [fourNodeChain_laplacianII_inv hc₁ hc₂ hc₃, fourNodeChain_laplacianIB]
  simp [Matrix.mulVec, dotProduct]
  rw [div_eq_mul_inv]
  ring

theorem fourNodeChain_harmonicInterior_one {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (u_B : Fin 2 → ℝ) :
    harmonicInterior (fourNodeChainNetwork c₁ c₂ c₃ hc₁.le hc₂.le hc₃.le) u_B 1 =
      (c₂ * c₁ * u_B 0 + (c₁ + c₂) * c₃ * u_B 1) / (c₁ * c₂ + c₂ * c₃ + c₁ * c₃) := by
  unfold harmonicInterior
  rw [fourNodeChain_laplacianII_inv hc₁ hc₂ hc₃, fourNodeChain_laplacianIB]
  simp [Matrix.mulVec, dotProduct]
  rw [div_eq_mul_inv]
  ring

/-- Explicit 4-node (2 boundary + 2 interior) non-uniqueness witness:
conductance triples `(2, 2, 2)` and `(1, 6, 3)` produce the exact same `2 × 2` DtN
boundary matrix `(2 / 3) • !![1, -1; -1, 1]` while exhibiting distinct interior
conductances and distinct interior harmonic potential vectors `(1/3, 2/3)` vs. `(2/3, 7/9)`
at boundary drive `u_B = ![0, 1]`. -/
theorem four_node_distinct_interior_conductivities_same_dtn_map :
    let N₁ := fourNodeChainNetwork 2 2 2 (by norm_num) (by norm_num) (by norm_num)
    let N₂ := fourNodeChainNetwork 1 6 3 (by norm_num) (by norm_num) (by norm_num)
    let uB : Fin 2 → ℝ := ![0, 1]
    N₁.cond (Sum.inr 0) (Sum.inr 1) ≠ N₂.cond (Sum.inr 0) (Sum.inr 1) ∧
    dtnMap N₁ = dtnMap N₂ ∧
    dtnMap N₁ = (2 / 3 : ℝ) • !![(1 : ℝ), -1; -1, 1] ∧
    harmonicInterior N₁ uB 0 = 1 / 3 ∧
    harmonicInterior N₁ uB 1 = 2 / 3 ∧
    harmonicInterior N₂ uB 0 = 2 / 3 ∧
    harmonicInterior N₂ uB 1 = 7 / 9 ∧
    harmonicInterior N₁ uB ≠ harmonicInterior N₂ uB := by
  dsimp only
  have h1p : (0 : ℝ) < 1 := by norm_num
  have h2p : (0 : ℝ) < 2 := by norm_num
  have h3p : (0 : ℝ) < 3 := by norm_num
  have h6p : (0 : ℝ) < 6 := by norm_num
  have hΛ₁ : dtnMap (fourNodeChainNetwork 2 2 2 h2p.le h2p.le h2p.le) =
      (2 / 3 : ℝ) • !![(1 : ℝ), -1; -1, 1] := by
    rw [fourNodeChain_dtnMap h2p h2p h2p]
    congr 1
    norm_num
  have hΛ₂ : dtnMap (fourNodeChainNetwork 1 6 3 h1p.le h6p.le h3p.le) =
      (2 / 3 : ℝ) • !![(1 : ℝ), -1; -1, 1] := by
    rw [fourNodeChain_dtnMap h1p h6p h3p]
    congr 1
    norm_num
  have h0 : (![(0 : ℝ), 1] : Fin 2 → ℝ) 0 = 0 := rfl
  have h1 : (![(0 : ℝ), 1] : Fin 2 → ℝ) 1 = 1 := rfl
  have h10 : harmonicInterior (fourNodeChainNetwork 2 2 2 h2p.le h2p.le h2p.le)
      ![0, 1] 0 = 1 / 3 := by
    rw [fourNodeChain_harmonicInterior_zero h2p h2p h2p, h0, h1]
    norm_num
  have h11 : harmonicInterior (fourNodeChainNetwork 2 2 2 h2p.le h2p.le h2p.le)
      ![0, 1] 1 = 2 / 3 := by
    rw [fourNodeChain_harmonicInterior_one h2p h2p h2p, h0, h1]
    norm_num
  have h20 : harmonicInterior (fourNodeChainNetwork 1 6 3 h1p.le h6p.le h3p.le)
      ![0, 1] 0 = 2 / 3 := by
    rw [fourNodeChain_harmonicInterior_zero h1p h6p h3p, h0, h1]
    norm_num
  have h21 : harmonicInterior (fourNodeChainNetwork 1 6 3 h1p.le h6p.le h3p.le)
      ![0, 1] 1 = 7 / 9 := by
    rw [fourNodeChain_harmonicInterior_one h1p h6p h3p, h0, h1]
    norm_num
  refine ⟨by simp [fourNodeChainNetwork, fourNodeChainCond] <;> norm_num, hΛ₁.trans hΛ₂.symm, hΛ₁,
    h10, h11, h20, h21, ?_⟩
  intro heq
  have h0eq := congrFun heq 0
  rw [h10, h20] at h0eq
  norm_num at h0eq

/-! ### Subsection 2C: Three-Terminal Star-Triangle (Y-Delta) Exact DtN Identity -/

/-- Conductance function of the 4-node Star (Y) network connecting 3 boundary
terminals (`B = Fin 3`) to a single interior hub (`I = Fin 1`) with arm
conductances `g : Fin 3 → ℝ`. -/
def starCond (g : Fin 3 → ℝ) (u v : Fin 3 ⊕ Fin 1) : ℝ :=
  match u, v with
  | Sum.inl i, Sum.inr _ => g i
  | Sum.inr _, Sum.inl j => g j
  | _, _ => 0

/-- Bundled 4-node Star (Y) conductivity network (`B = Fin 3`, `I = Fin 1`). -/
def starNetwork (g : Fin 3 → ℝ) (hg : ∀ i, 0 ≤ g i) :
    ConductivityNetwork (Fin 3) (Fin 1) where
  cond := starCond g
  symm u v := by rcases u with _ | _ <;> rcases v with _ | _ <;> rfl
  nonneg u v := by
    rcases u with i | _ <;> rcases v with j | _
    · exact le_rfl
    · exact hg i
    · exact hg j
    · exact le_rfl

/-- Conductance function of a 3-node Delta (triangle) boundary-only network
(`B = Fin 3`, `I = Fin 0`, zero interior vertices) with symmetric off-diagonal
conductances `w i j`. -/
def deltaCond (w : Fin 3 → Fin 3 → ℝ) (u v : Fin 3 ⊕ Fin 0) : ℝ :=
  match u, v with
  | Sum.inl i, Sum.inl j => if i = j then 0 else w i j
  | Sum.inr k, _ => Fin.elim0 k
  | _, Sum.inr k => Fin.elim0 k

/-- Bundled 3-node Delta (triangle) boundary-only conductivity network (`B = Fin 3`, `I = Fin 0`). -/
def deltaNetwork (w : Fin 3 → Fin 3 → ℝ)
    (hsym : ∀ i j, w i j = w j i) (hnonneg : ∀ i j, 0 ≤ w i j) :
    ConductivityNetwork (Fin 3) (Fin 0) where
  cond := deltaCond w
  symm u v := by
    rcases u with i | k
    · rcases v with j | l
      · simp only [deltaCond]
        by_cases hij : i = j
        · subst hij
          rfl
        · have hji : j ≠ i := Ne.symm hij
          simp only [ite_eq_right hij, ite_eq_right hji, hsym i j]
      · exact Fin.elim0 l
    · exact Fin.elim0 k
  nonneg u v := by
    rcases u with i | k
    · rcases v with j | l
      · simp only [deltaCond]
        split_ifs
        · exact le_rfl
        · exact hnonneg i j
      · exact Fin.elim0 l
    · exact Fin.elim0 k

theorem starNetwork_laplacianBB_apply {g : Fin 3 → ℝ} (hg : ∀ i, 0 ≤ g i) (i j : Fin 3) :
    laplacianBB (starNetwork g hg) i j = if i = j then g i else 0 := by
  simp only [laplacianBB, laplacian, Matrix.toBlocks₁₁, Matrix.of_apply, starNetwork, starCond,
    Sum.inl.injEq, Fintype.sum_sum_type, Fin.sum_univ_one, Finset.sum_const_zero, zero_add,
    sub_zero]

theorem starNetwork_laplacianBI_apply {g : Fin 3 → ℝ} (hg : ∀ i, 0 ≤ g i) (i : Fin 3) (k : Fin 1) :
    laplacianBI (starNetwork g hg) i k = -g i := by
  simp [laplacianBI, laplacian, Matrix.toBlocks₁₂, starNetwork, starCond]

theorem starNetwork_laplacianIB_apply {g : Fin 3 → ℝ} (hg : ∀ i, 0 ≤ g i) (k : Fin 1) (j : Fin 3) :
    laplacianIB (starNetwork g hg) k j = -g j := by
  simp [laplacianIB, laplacian, Matrix.toBlocks₂₁, starNetwork, starCond]

theorem starNetwork_laplacianII {g : Fin 3 → ℝ} (hg : ∀ i, 0 ≤ g i) :
    laplacianII (starNetwork g hg) = !![g 0 + g 1 + g 2] := by
  ext i j
  fin_cases i; fin_cases j
  simp [laplacianII, laplacian, Matrix.toBlocks₂₂, starNetwork, starCond, Fin.sum_univ_three]

theorem starNetwork_laplacianII_mul_inv {g : Fin 3 → ℝ} (hg : ∀ i, 0 < g i) :
    laplacianII (starNetwork g fun i => (hg i).le) * !![(g 0 + g 1 + g 2)⁻¹] = 1 := by
  have hS : g 0 + g 1 + g 2 ≠ 0 := by linarith [hg 0, hg 1, hg 2]
  rw [starNetwork_laplacianII]
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply]
  exact mul_inv_cancel₀ hS

theorem starNetwork_laplacianII_isUnit {g : Fin 3 → ℝ} (hg : ∀ i, 0 < g i) :
    IsUnit (laplacianII (starNetwork g fun i => (hg i).le)).det :=
  Matrix.isUnit_det_of_right_inverse (starNetwork_laplacianII_mul_inv hg)

theorem starNetwork_laplacianII_inv {g : Fin 3 → ℝ} (hg : ∀ i, 0 < g i) :
    (laplacianII (starNetwork g fun i => (hg i).le))⁻¹ = !![(g 0 + g 1 + g 2)⁻¹] :=
  Matrix.inv_eq_right_inv (starNetwork_laplacianII_mul_inv hg)

/-- Entrywise Schur-complement Dirichlet-to-Neumann formula for the 4-node Star network. -/
theorem starNetwork_dtnMap_apply {g : Fin 3 → ℝ} (hg : ∀ i, 0 < g i) (i j : Fin 3) :
    dtnMap (starNetwork g fun k => (hg k).le) i j =
      (if i = j then g i else 0) - g i * g j / (g 0 + g 1 + g 2) := by
  unfold dtnMap
  rw [Matrix.sub_apply, starNetwork_laplacianBB_apply, starNetwork_laplacianII_inv hg]
  simp only [Matrix.mul_apply, Fin.sum_univ_one, starNetwork_laplacianBI_apply,
    starNetwork_laplacianIB_apply]
  have hinv : (!![(g 0 + g 1 + g 2)⁻¹]) 0 0 = (g 0 + g 1 + g 2)⁻¹ := rfl
  rw [hinv, div_eq_mul_inv]
  ring

/-- Triangle (Delta) edge conductance `w i j = g i * g j / (g 0 + g 1 + g 2)`
associated with a strictly positive 3-terminal Star (Y) conductance profile `g`. -/
def starToDeltaWeight (g : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  g i * g j / (g 0 + g 1 + g 2)

/-- The 3-node boundary-only Delta (triangle) network (`I = Fin 0`) equivalent
to the 4-node Star (Y) network (`I = Fin 1`) with arm conductances `g`. -/
def starToDeltaNetwork (g : Fin 3 → ℝ) (hg : ∀ i, 0 < g i) :
    ConductivityNetwork (Fin 3) (Fin 0) :=
  deltaNetwork (starToDeltaWeight g)
    (fun i j => by dsimp only [starToDeltaWeight]; ring)
    (fun i j =>
      have hS : 0 < g 0 + g 1 + g 2 := by linarith [hg 0, hg 1, hg 2]
      div_nonneg (mul_nonneg (hg i).le (hg j).le) hS.le)

/-- Entrywise Dirichlet-to-Neumann formula for the 3-node boundary-only Delta triangle. -/
theorem starToDeltaNetwork_dtnMap_apply {g : Fin 3 → ℝ} (hg : ∀ i, 0 < g i) (i j : Fin 3) :
    dtnMap (starToDeltaNetwork g hg) i j =
      (if i = j then g i else 0) - g i * g j / (g 0 + g 1 + g 2) := by
  have hS : 0 < g 0 + g 1 + g 2 := by linarith [hg 0, hg 1, hg 2]
  rw [dtnMap_empty_interior]
  simp only [laplacianBB, laplacian, Matrix.toBlocks₁₁, Matrix.of_apply,
    starToDeltaNetwork, deltaNetwork, deltaCond, starToDeltaWeight,
    Sum.inl.injEq, Fintype.sum_sum_type, Fin.sum_univ_zero, add_zero]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, sub_zero]
    have hterm : ∀ k : Fin 3,
        (if i = k then (0 : ℝ) else g i * g k / (g 0 + g 1 + g 2)) =
          g i * g k / (g 0 + g 1 + g 2) -
            (if i = k then g i * g k / (g 0 + g 1 + g 2) else 0) := by
      intro k
      by_cases hik : i = k <;> simp [hik]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp only [ite_eq_left (Finset.mem_univ i)]
    rw [← Finset.sum_div, ← Finset.mul_sum, Fin.sum_univ_three,
      mul_div_cancel_right₀ _ hS.ne']
  · simp only [ite_eq_right hij]

/-- Three-terminal Star-Triangle (Y-Delta) exact Dirichlet-to-Neumann identity:
for every triple of strictly positive star conductances `g : Fin 3 → ℝ`, the
4-node Star network with one interior hub (`I = Fin 1`) and the 3-node Delta
triangle with zero interior nodes (`I = Fin 0`) and triangle edge conductances
`w i j = g i * g j / (g 0 + g 1 + g 2)` induce the exact same `3 × 3`
Dirichlet-to-Neumann boundary operator, proving that exact boundary readings
alone cannot even detect the presence of an interior vertex without a structural
class restriction. -/
theorem star_triangle_y_delta_exact_dtn_identity (g : Fin 3 → ℝ) (hg : ∀ i, 0 < g i) :
    dtnMap (starNetwork g fun i => (hg i).le) = dtnMap (starToDeltaNetwork g hg) ∧
    Fintype.card (Fin 1) ≠ Fintype.card (Fin 0) := by
  refine ⟨?_, by simp⟩
  ext i j
  rw [starNetwork_dtnMap_apply hg, starToDeltaNetwork_dtnMap_apply hg]

end

end DiscreteDirichletToNeumann

/-! ## Part III: Noiseless One-Pass Finite-Memory Bottleneck and Presentation-Dependent Invariant Separation -/

section StreamingAndPresentations

/-! ### Subsection 3A: Deterministic One-Pass Finite-Memory Bottleneck -/

/-- Deterministic one-pass streaming machine over input alphabet `α`, working-memory
state space `Q`, and output alphabet `Y`. -/
structure OnePassStreamMachine (α Q Y : Type*) where
  init : Q
  step : Q → α → Q
  readout : Q → Y

namespace OnePassStreamMachine

/-- Memory state reached after reading the stream `w` in a single left-to-right pass. -/
def runState {α Q Y : Type*} (M : OnePassStreamMachine α Q Y) (w : List α) : Q :=
  w.foldl M.step M.init

/-- Output produced after reading the stream `w` in one pass. -/
def eval {α Q Y : Type*} (M : OnePassStreamMachine α Q Y) (w : List α) : Y :=
  M.readout (M.runState w)

/-- One-pass compositional Markov property across stream concatenation. -/
theorem runState_append {α Q Y : Type*} (M : OnePassStreamMachine α Q Y) (u v : List α) :
    M.runState (u ++ v) = v.foldl M.step (M.runState u) := by
  simp only [runState, List.foldl_append]

/-- Equal post-prefix states force identical states and identical outputs on every
continuation suffix `t`. -/
theorem eq_on_all_continuations_of_state_eq {α Q Y : Type*}
    (M : OnePassStreamMachine α Q Y) {u v : List α}
    (hstate : M.runState u = M.runState v) (t : List α) :
    M.runState (u ++ t) = M.runState (v ++ t) ∧ M.eval (u ++ t) = M.eval (v ++ t) := by
  have hs : M.runState (u ++ t) = M.runState (v ++ t) := by
    rw [runState_append, runState_append, hstate]
  exact ⟨hs, congrArg M.readout hs⟩

end OnePassStreamMachine

/-- Noiseless one-pass finite-memory collision lower bound:
any deterministic one-pass streaming machine maintaining at most `bits` bits of
working memory (`Fintype.card Q ≤ 2 ^ bits`) over a finite prefix/hypothesis
class `H` with `2 ^ bits < Fintype.card H` must merge two distinct histories
`h₁ ≠ h₂` into the exact same memory state, forcing identical states and
identical outputs on every continuation suffix `t`. -/
theorem finite_memory_one_pass_forces_state_collision
    {α Q Y H : Type*} [Fintype Q] [Fintype H]
    (M : OnePassStreamMachine α Q Y) (bits : ℕ)
    (hmem : Fintype.card Q ≤ 2 ^ bits)
    (hclass : 2 ^ bits < Fintype.card H)
    (hist : H → List α) :
    ∃ h₁ h₂ : H, h₁ ≠ h₂ ∧
      M.runState (hist h₁) = M.runState (hist h₂) ∧
      ∀ t : List α,
        M.runState (hist h₁ ++ t) = M.runState (hist h₂ ++ t) ∧
        M.eval (hist h₁ ++ t) = M.eval (hist h₂ ++ t) := by
  have hlt : Fintype.card Q < Fintype.card H := lt_of_le_of_lt hmem hclass
  obtain ⟨h₁, h₂, hne, hcol⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun h : H => M.runState (hist h)) hlt
  exact ⟨h₁, h₂, hne, hcol, fun t => M.eq_on_all_continuations_of_state_eq hcol t⟩

/-- Impossibility corollary for suffix-separated targets: whenever every pair of
distinct histories in `H` (`2 ^ bits < Fintype.card H`) is separated by some
continuation suffix under `target`, every `bits`-bit one-pass streaming machine
errs on at least one concrete stream `hist h ++ t`. -/
theorem finite_memory_one_pass_fails_on_separated_target
    {α Q Y H : Type*} [Fintype Q] [Fintype H]
    (M : OnePassStreamMachine α Q Y) (bits : ℕ)
    (hmem : Fintype.card Q ≤ 2 ^ bits)
    (hclass : 2 ^ bits < Fintype.card H)
    (hist : H → List α) (target : List α → Y)
    (hsep : ∀ h₁ h₂ : H, h₁ ≠ h₂ → ∃ t : List α, target (hist h₁ ++ t) ≠ target (hist h₂ ++ t)) :
    ∃ (h : H) (t : List α), M.eval (hist h ++ t) ≠ target (hist h ++ t) := by
  obtain ⟨h₁, h₂, hne, _, hcont⟩ :=
    finite_memory_one_pass_forces_state_collision M bits hmem hclass hist
  obtain ⟨t, ht⟩ := hsep h₁ h₂ hne
  by_contra hall
  push_neg at hall
  exact DDF.Foundations.ModalAndOntology.no_functional_of_fiber_separation
    (obs := fun h : H => M.runState (hist h ++ t))
    (target := fun h : H => target (hist h ++ t))
    (hcont t).1 ht ⟨M.readout, fun h => hall h t⟩

/-- Exact repeated-block predicate on binary streams: tests whether the stream
has length `2 * k` and its second `k`-bit block equals its first `k`-bit block. -/
def repeatedBlockTarget (k : ℕ) (w : List Bool) : Bool :=
  decide (w.length = 2 * k ∧ w.take k = w.drop k)

/-- Concrete streaming bottleneck witness: for every memory budget `bits : ℕ`,
no deterministic one-pass streaming machine with `Fintype.card Q ≤ 2 ^ bits`
can compute `repeatedBlockTarget (bits + 1)` on all binary streams. -/
theorem exact_repeated_block_requires_more_than_M_bits
    {Q : Type*} [Fintype Q]
    (M : OnePassStreamMachine Bool Q Bool) (bits : ℕ)
    (hmem : Fintype.card Q ≤ 2 ^ bits) :
    ∃ w : List Bool, M.eval w ≠ repeatedBlockTarget (bits + 1) w := by
  have hcard : 2 ^ bits < Fintype.card (Fin (bits + 1) → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hpos : 0 < 2 ^ bits := Nat.pow_pos (by norm_num : 0 < 2)
    rw [pow_succ]
    omega
  have hsep : ∀ h₁ h₂ : Fin (bits + 1) → Bool, h₁ ≠ h₂ →
      ∃ t : List Bool,
        repeatedBlockTarget (bits + 1) (List.ofFn h₁ ++ t) ≠
        repeatedBlockTarget (bits + 1) (List.ofFn h₂ ++ t) := by
    intro h₁ h₂ hne
    refine ⟨List.ofFn h₁, ?_⟩
    have htake_eq : ∀ f g : Fin (bits + 1) → Bool,
        (List.ofFn f ++ List.ofFn g).take (bits + 1) = List.ofFn f :=
      fun _ _ => List.take_left' List.length_ofFn
    have hdrop_eq : ∀ f g : Fin (bits + 1) → Bool,
        (List.ofFn f ++ List.ofFn g).drop (bits + 1) = List.ofFn g :=
      fun _ _ => List.drop_left' List.length_ofFn
    have htrue : repeatedBlockTarget (bits + 1) (List.ofFn h₁ ++ List.ofFn h₁) = true := by
      unfold repeatedBlockTarget
      apply decide_eq_true
      refine ⟨by rw [List.length_append, List.length_ofFn]; omega, ?_⟩
      rw [htake_eq, hdrop_eq]
    have hfalse : repeatedBlockTarget (bits + 1) (List.ofFn h₂ ++ List.ofFn h₁) = false := by
      unfold repeatedBlockTarget
      rw [decide_eq_false_iff_not]
      intro hconj
      have hlisteq : List.ofFn h₂ = List.ofFn h₁ :=
        (htake_eq h₂ h₁).symm.trans (hconj.2.trans (hdrop_eq h₂ h₁))
      exact hne (List.ofFn_injective hlisteq).symm
    rw [htrue, hfalse]
    decide
  obtain ⟨h, t, herr⟩ :=
    finite_memory_one_pass_fails_on_separated_target M bits hmem hcard
      List.ofFn (repeatedBlockTarget (bits + 1)) hsep
  exact ⟨List.ofFn h ++ t, herr⟩

/-- Non-dependent Boolean list lookup returning `false` past the end of the list. -/
private def listGetBool : List Bool → ℕ → Bool
  | [], _ => false
  | a :: _, 0 => a
  | _ :: ws, k + 1 => listGetBool ws k

private theorem listGetBool_ofFn :
    ∀ {n : ℕ} (f : Fin n → Bool) (i : Fin n),
      listGetBool (List.ofFn f) i.val = f i
  | 0, _, i => Fin.elim0 i
  | n + 1, f, i => by
    rw [List.ofFn_succ]
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact listGetBool_ofFn (fun k => f k.succ) j

/-- Single-bit left shift step for a `bits`-bit working-memory shift register. -/
def shiftStep {bits : ℕ} (q : Fin bits → Bool) (b : Bool) : Fin bits → Bool :=
  fun i => if h : i.val + 1 < bits then q ⟨i.val + 1, h⟩ else b

/-- Exact `bits`-bit one-pass shift-register machine (`Fintype.card Q = 2 ^ bits`). -/
def shiftRegister (bits : ℕ) : OnePassStreamMachine Bool (Fin bits → Bool) (Fin bits → Bool) where
  init := fun _ => false
  step := shiftStep
  readout := id

private theorem shiftStep_foldl_apply {bits : ℕ} (w : List Bool) (q₀ : Fin bits → Bool)
    (i : Fin bits) :
    (w.foldl shiftStep q₀) i =
      if h : i.val + w.length < bits then
        q₀ ⟨i.val + w.length, h⟩
      else
        listGetBool w (i.val + w.length - bits) := by
  induction w generalizing q₀ with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, Nat.add_zero, dite_eq_left i.isLt]
  | cons a ws ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (shiftStep q₀ a)]
    by_cases h1 : i.val + (ws.length + 1) < bits
    · have h2 : i.val + ws.length < bits := by omega
      have h3 : i.val + ws.length + 1 < bits := by omega
      rw [dite_eq_left h2, dite_eq_left h1]
      dsimp only [shiftStep]
      rw [dite_eq_left h3]
      exact congrArg q₀ (Fin.ext (Nat.add_assoc i.val ws.length 1))
    · by_cases h2 : i.val + ws.length < bits
      · have hnot : ¬ (i.val + ws.length + 1 < bits) := by omega
        have hzero : i.val + (ws.length + 1) - bits = 0 := by omega
        rw [dite_eq_left h2, dite_eq_right h1]
        dsimp only [shiftStep]
        rw [dite_eq_right hnot, hzero]
        rfl
      · have hsucc : i.val + (ws.length + 1) - bits = (i.val + ws.length - bits) + 1 := by
          omega
        rw [dite_eq_right h2, dite_eq_right h1, hsucc]
        rfl

/-- Sharpness boundary converse: with `2 ^ bits` states (`bits` bits of memory),
`shiftRegister bits` recovers every `bits`-bit binary prefix losslessly and
injectively in one pass with zero state collisions. -/
theorem shiftRegister_lossless_on_bits_prefixes (bits : ℕ) :
    Fintype.card (Fin bits → Bool) = 2 ^ bits ∧
    (∀ h : Fin bits → Bool, (shiftRegister bits).runState (List.ofFn h) = h) ∧
    Function.Injective (fun h : Fin bits → Bool => (shiftRegister bits).runState (List.ofFn h)) := by
  have hrun : ∀ h : Fin bits → Bool, (shiftRegister bits).runState (List.ofFn h) = h := by
    intro h
    funext i
    dsimp only [OnePassStreamMachine.runState, shiftRegister]
    rw [shiftStep_foldl_apply, List.length_ofFn]
    have hnot : ¬ (i.val + bits < bits) := by omega
    have hsub : i.val + bits - bits = i.val := by omega
    rw [dite_eq_right hnot, hsub]
    exact listGetBool_ofFn h i
  refine ⟨by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin], hrun, ?_⟩
  intro h₁ h₂ heq
  dsimp only at heq
  rw [hrun h₁, hrun h₂] at heq
  exact heq

/-! ### Subsection 3B: Presentation-Dependent Invariant Separation on `ZMod 6` -/

/-- A finite subset `S` generates an additive group `G` when its additive
subgroup closure equals `⊤`. -/
def IsGeneratingSet {G : Type*} [AddGroup G] (S : Finset G) : Prop :=
  AddSubgroup.closure (S : Set G) = ⊤

/-- A finite generating set `S` is irredundant (inclusion-minimal) when `S`
generates `G` and no proper subset `T ⊂ S` generates `G`. -/
def IsIrredundantGeneratingSet {G : Type*} [AddGroup G] (S : Finset G) : Prop :=
  IsGeneratingSet S ∧ ∀ T : Finset G, T ⊂ S → ¬ IsGeneratingSet T

/-- A finite irredundant generating presentation of an additive group `G`. -/
structure IrredundantPresentation (G : Type*) [AddGroup G] where
  gens : Finset G
  irredundant : IsIrredundantGeneratingSet gens

/-- Generator count of an irredundant finite presentation. -/
def IrredundantPresentation.genCount {G : Type*} [AddGroup G]
    (P : IrredundantPresentation G) : ℕ :=
  P.gens.card

/-- The single-generator presentation `{1}` of `ZMod 6`. -/
def genSetOne : Finset (ZMod 6) := {1}

/-- The two-generator irredundant presentation `{2, 3}` of `ZMod 6`. -/
def genSetTwoThree : Finset (ZMod 6) := {2, 3}

theorem genSetOne_generates : IsGeneratingSet genSetOne := by
  unfold IsGeneratingSet genSetOne
  rw [Finset.coe_singleton, AddSubgroup.eq_top_iff']
  intro x
  rw [AddSubgroup.mem_closure_singleton]
  refine ⟨(x.val : ℤ), ?_⟩
  rw [zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem genSetOne_irredundant : IsIrredundantGeneratingSet genSetOne := by
  refine ⟨genSetOne_generates, ?_⟩
  intro T hT hgen
  have hlt : T.card < genSetOne.card := Finset.card_lt_card hT
  have hcard1 : genSetOne.card = 1 := Finset.card_singleton (1 : ZMod 6)
  have hT0 : T.card = 0 := by omega
  have hTempty : T = ∅ := Finset.card_eq_zero.mp hT0
  rw [hTempty] at hgen
  unfold IsGeneratingSet at hgen
  rw [Finset.coe_empty, AddSubgroup.closure_empty] at hgen
  have h1bot : (1 : ZMod 6) ∈ (⊥ : AddSubgroup (ZMod 6)) := by
    rw [hgen]
    exact AddSubgroup.mem_top (1 : ZMod 6)
  rw [AddSubgroup.mem_bot] at h1bot
  exact (by decide : (1 : ZMod 6) ≠ 0) h1bot

theorem genSetTwoThree_generates : IsGeneratingSet genSetTwoThree := by
  unfold IsGeneratingSet genSetTwoThree
  have h2 : (2 : ZMod 6) ∈ AddSubgroup.closure (({2, 3} : Finset (ZMod 6)) : Set (ZMod 6)) :=
    AddSubgroup.subset_closure (by simp)
  have h3 : (3 : ZMod 6) ∈ AddSubgroup.closure (({2, 3} : Finset (ZMod 6)) : Set (ZMod 6)) :=
    AddSubgroup.subset_closure (by simp)
  have h1 : (1 : ZMod 6) ∈ AddSubgroup.closure (({2, 3} : Finset (ZMod 6)) : Set (ZMod 6)) := by
    have hsub : (3 : ZMod 6) - 2 = 1 := by decide
    rw [← hsub]
    exact sub_mem h3 h2
  have hle : AddSubgroup.closure (genSetOne : Set (ZMod 6)) ≤
      AddSubgroup.closure (({2, 3} : Finset (ZMod 6)) : Set (ZMod 6)) := by
    rw [AddSubgroup.closure_le]
    intro x hx
    simp only [genSetOne, Finset.coe_singleton, Set.mem_singleton_iff] at hx
    rw [hx]
    exact h1
  have h1top : AddSubgroup.closure (genSetOne : Set (ZMod 6)) = ⊤ := genSetOne_generates
  rw [h1top] at hle
  exact eq_top_iff.mpr hle

private theorem not_generates_singleton_two : ¬ IsGeneratingSet ({2} : Finset (ZMod 6)) := by
  intro hgen
  unfold IsGeneratingSet at hgen
  rw [Finset.coe_singleton] at hgen
  have h1 : (1 : ZMod 6) ∈ AddSubgroup.closure ({(2 : ZMod 6)} : Set (ZMod 6)) := by
    rw [hgen]
    exact AddSubgroup.mem_top (1 : ZMod 6)
  rw [AddSubgroup.mem_closure_singleton] at h1
  obtain ⟨n, hn⟩ := h1
  rw [zsmul_eq_mul] at hn
  have hmul : (3 : ZMod 6) * ((n : ZMod 6) * 2) = (3 : ZMod 6) * 1 :=
    congrArg ((3 : ZMod 6) * ·) hn
  have hlhs : (3 : ZMod 6) * ((n : ZMod 6) * 2) = 0 := by
    calc
      (3 : ZMod 6) * ((n : ZMod 6) * 2) = (n : ZMod 6) * ((3 : ZMod 6) * 2) := by ring
      _ = (n : ZMod 6) * 0 := by
        have h32 : (3 : ZMod 6) * 2 = 0 := by decide
        rw [h32]
      _ = 0 := mul_zero _
  rw [hlhs, mul_one] at hmul
  exact (by decide : (0 : ZMod 6) ≠ 3) hmul

private theorem not_generates_singleton_three : ¬ IsGeneratingSet ({3} : Finset (ZMod 6)) := by
  intro hgen
  unfold IsGeneratingSet at hgen
  rw [Finset.coe_singleton] at hgen
  have h1 : (1 : ZMod 6) ∈ AddSubgroup.closure ({(3 : ZMod 6)} : Set (ZMod 6)) := by
    rw [hgen]
    exact AddSubgroup.mem_top (1 : ZMod 6)
  rw [AddSubgroup.mem_closure_singleton] at h1
  obtain ⟨n, hn⟩ := h1
  rw [zsmul_eq_mul] at hn
  have hmul : (2 : ZMod 6) * ((n : ZMod 6) * 3) = (2 : ZMod 6) * 1 :=
    congrArg ((2 : ZMod 6) * ·) hn
  have hlhs : (2 : ZMod 6) * ((n : ZMod 6) * 3) = 0 := by
    calc
      (2 : ZMod 6) * ((n : ZMod 6) * 3) = (n : ZMod 6) * ((2 : ZMod 6) * 3) := by ring
      _ = (n : ZMod 6) * 0 := by
        have h23 : (2 : ZMod 6) * 3 = 0 := by decide
        rw [h23]
      _ = 0 := mul_zero _
  rw [hlhs, mul_one] at hmul
  exact (by decide : (0 : ZMod 6) ≠ 2) hmul

theorem genSetTwoThree_irredundant : IsIrredundantGeneratingSet genSetTwoThree := by
  refine ⟨genSetTwoThree_generates, ?_⟩
  intro T hT hgen
  unfold IsGeneratingSet at hgen
  have hsubT : T ⊆ genSetTwoThree := (Finset.ssubset_iff_subset_ne.mp hT).1
  have hneT : T ≠ genSetTwoThree := (Finset.ssubset_iff_subset_ne.mp hT).2
  by_cases h2 : (2 : ZMod 6) ∈ T
  · by_cases h3 : (3 : ZMod 6) ∈ T
    · apply hneT
      apply Finset.Subset.antisymm hsubT
      intro x hx
      simp only [genSetTwoThree, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h2
      · exact h3
    · have hsub : (T : Set (ZMod 6)) ⊆ (({2} : Finset (ZMod 6)) : Set (ZMod 6)) := by
        intro x hx
        have hxT : x ∈ T := Finset.mem_coe.mp hx
        have hxm : x ∈ genSetTwoThree := hsubT hxT
        simp only [genSetTwoThree, Finset.mem_insert, Finset.mem_singleton] at hxm
        rcases hxm with rfl | rfl
        · simp
        · exact (h3 hxT).elim
      have hle := AddSubgroup.closure_mono hsub
      rw [hgen] at hle
      exact not_generates_singleton_two (eq_top_iff.mpr hle)
  · have hsub : (T : Set (ZMod 6)) ⊆ (({3} : Finset (ZMod 6)) : Set (ZMod 6)) := by
      intro x hx
      have hxT : x ∈ T := Finset.mem_coe.mp hx
      have hxm : x ∈ genSetTwoThree := hsubT hxT
      simp only [genSetTwoThree, Finset.mem_insert, Finset.mem_singleton] at hxm
      rcases hxm with rfl | rfl
      · exact (h2 hxT).elim
      · simp
    have hle := AddSubgroup.closure_mono hsub
    rw [hgen] at hle
    exact not_generates_singleton_three (eq_top_iff.mpr hle)

/-- Presentation-dependent invariant separation: on the finite cyclic group `ZMod 6`,
two irredundant (inclusion-minimal) generating presentations `{1}` and `{2, 3}` of
the exact same algebraic object have strictly distinct generator counts `1 ≠ 2`.
Consequently, no isomorphism-invariant functional on finite additive groups can
agree with the generator count of every irredundant presentation. -/
theorem isomorphic_presentations_separate_generator_count :
    ∃ (P₁ P₂ : IrredundantPresentation (ZMod 6)),
      Nonempty (ZMod 6 ≃+ ZMod 6) ∧
      P₁.genCount = 1 ∧
      P₂.genCount = 2 ∧
      P₁.genCount ≠ P₂.genCount := by
  let P₁ : IrredundantPresentation (ZMod 6) := ⟨genSetOne, genSetOne_irredundant⟩
  let P₂ : IrredundantPresentation (ZMod 6) := ⟨genSetTwoThree, genSetTwoThree_irredundant⟩
  have hc₁ : P₁.genCount = 1 := Finset.card_singleton (1 : ZMod 6)
  have hc₂ : P₂.genCount = 2 := Finset.card_pair (by decide : (2 : ZMod 6) ≠ 3)
  refine ⟨P₁, P₂, ⟨AddEquiv.refl (ZMod 6)⟩, hc₁, hc₂, ?_⟩
  omega

/-- No group-level functional `inv : ∀ (G : Type) [AddCommGroup G], ℕ` can equal
the generator count of every irredundant finite presentation across all abelian
groups (already obstructed on the finite cyclic group `ZMod 6`). -/
theorem no_isomorphism_invariant_equals_presentation_genCount :
    ¬ ∃ (inv : ∀ (G : Type) [AddCommGroup G], ℕ),
      ∀ (G : Type) [AddCommGroup G] (P : IrredundantPresentation G),
        inv G = P.genCount := by
  rintro ⟨inv, hinv⟩
  obtain ⟨P₁, P₂, _, _, _, hne⟩ := isomorphic_presentations_separate_generator_count
  exact DDF.Foundations.ModalAndOntology.no_functional_of_fiber_separation
    (obs := fun _ : IrredundantPresentation (ZMod 6) => ())
    (target := IrredundantPresentation.genCount) (x := P₁) (y := P₂) rfl hne
    ⟨fun _ => inv (ZMod 6), fun P => hinv (ZMod 6) P⟩

private theorem generating_cardinality_of_addEquiv
    {G H : Type*} [AddGroup G] [AddGroup H] (e : G ≃+ H) {k : ℕ}
    (h : ∃ S : Finset G, IsGeneratingSet S ∧ S.card = k) :
    ∃ T : Finset H, IsGeneratingSet T ∧ T.card = k := by
  obtain ⟨S, hgen, hcard⟩ := h
  refine ⟨S.map e.toEquiv.toEmbedding, ?_, by rw [Finset.card_map, hcard]⟩
  unfold IsGeneratingSet at hgen ⊢
  have himg : (⇑e.toEquiv.toEmbedding) '' (S : Set G) = (⇑e.toAddMonoidHom) '' (S : Set G) := by
    ext y
    simp
  rw [Finset.coe_map, himg, ← AddMonoidHom.map_closure, hgen,
    AddSubgroup.map_top_of_surjective _ e.surjective]

/-- Boundary contrast (intrinsic invariant): whereas the generator count of an
arbitrary irredundant presentation varies across presentations, the existence of
a generating set of cardinality `k` (hence the minimum generating-set cardinality)
is strictly preserved under every additive group isomorphism `e : G ≃+ H`. -/
theorem isomorphism_preserves_generating_cardinality
    {G H : Type*} [AddGroup G] [AddGroup H] (e : G ≃+ H) (k : ℕ) :
    (∃ S : Finset G, IsGeneratingSet S ∧ S.card = k) ↔
    (∃ T : Finset H, IsGeneratingSet T ∧ T.card = k) :=
  ⟨generating_cardinality_of_addEquiv e, generating_cardinality_of_addEquiv e.symm⟩

end StreamingAndPresentations

end DDF.FrontierDiscovery.InteriorBosonicEPNIAndDirichletToNeumannInversion
