import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Ring

namespace DDF.Foundations.FiniteIncidenceComplex

open scoped BigOperators Matrix
noncomputable section

/-- A directed incidence diagram with rational one-dimensional stalks and scalar restrictions. -/
structure CellularSheaf (V E : Type*) where
  src : E → V
  dst : E → V
  wSrc : E → ℚ
  wDst : E → ℚ

namespace CellularSheaf

variable {V E : Type*} (F : CellularSheaf V E)

def coboundary : (V → ℚ) →ₗ[ℚ] (E → ℚ) where
  toFun x e := F.wDst e * x (F.dst e) - F.wSrc e * x (F.src e)
  map_add' x y := by
    funext e
    simp only [Pi.add_apply]
    ring
  map_smul' c x := by
    funext e
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

abbrev H0 : Submodule ℚ (V → ℚ) := LinearMap.ker F.coboundary

abbrev H1 : Type _ := (E → ℚ) ⧸ LinearMap.range F.coboundary

def cohomClass (c : E → ℚ) : F.H1 := Submodule.Quotient.mk c

theorem cohomClass_eq_zero_iff (c : E → ℚ) :
    F.cohomClass c = 0 ↔ ∃ x : V → ℚ, F.coboundary x = c := by
  change Submodule.Quotient.mk c = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

section FiniteSheaf

variable [Fintype V] [DecidableEq V] [Fintype E]

def coboundaryAdj : (E → ℚ) →ₗ[ℚ] (V → ℚ) where
  toFun y v :=
    (∑ e : E, if F.dst e = v then F.wDst e * y e else 0) -
      ∑ e : E, if F.src e = v then F.wSrc e * y e else 0
  map_add' y z := by
    funext v
    simp only [Pi.add_apply, mul_add, ite_add_zero, Finset.sum_add_distrib]
    ring
  map_smul' c y := by
    funext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have h1 : ∀ e : E, (if F.dst e = v then F.wDst e * (c * y e) else 0) =
        c * (if F.dst e = v then F.wDst e * y e else 0) := fun e => by
      split_ifs <;> ring
    have h2 : ∀ e : E, (if F.src e = v then F.wSrc e * (c * y e) else 0) =
        c * (if F.src e = v then F.wSrc e * y e else 0) := fun e => by
      split_ifs <;> ring
    simp_rw [h1, h2, ← Finset.mul_sum]
    ring

def laplacian : (V → ℚ) →ₗ[ℚ] (V → ℚ) := F.coboundaryAdj.comp F.coboundary

theorem coboundary_adjoint_inner (x : V → ℚ) (y : E → ℚ) :
    ∑ v : V, x v * F.coboundaryAdj y v = ∑ e : E, F.coboundary x e * y e := by
  have hdst :
      ∑ v : V, x v * (∑ e : E, if F.dst e = v then F.wDst e * y e else 0) =
        ∑ e : E, F.wDst e * x (F.dst e) * y e := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hterm : ∀ v : V, x v * (if F.dst e = v then F.wDst e * y e else 0) =
        if F.dst e = v then F.wDst e * x (F.dst e) * y e else 0 := fun v => by
      split_ifs with h
      · subst h; ring
      · ring
    simp [hterm]
  have hsrc :
      ∑ v : V, x v * (∑ e : E, if F.src e = v then F.wSrc e * y e else 0) =
        ∑ e : E, F.wSrc e * x (F.src e) * y e := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hterm : ∀ v : V, x v * (if F.src e = v then F.wSrc e * y e else 0) =
        if F.src e = v then F.wSrc e * x (F.src e) * y e else 0 := fun v => by
      split_ifs with h
      · subst h; ring
      · ring
    simp [hterm]
  calc
    ∑ v : V, x v * F.coboundaryAdj y v
        = (∑ v : V, x v * (∑ e : E, if F.dst e = v then F.wDst e * y e else 0)) -
            ∑ v : V, x v * (∑ e : E, if F.src e = v then F.wSrc e * y e else 0) := by
          simp only [coboundaryAdj, LinearMap.coe_mk, AddHom.coe_mk, mul_sub,
            Finset.sum_sub_distrib]
    _ = (∑ e : E, F.wDst e * x (F.dst e) * y e) - ∑ e : E, F.wSrc e * x (F.src e) * y e := by
          rw [hdst, hsrc]
    _ = ∑ e : E, F.coboundary x e * y e := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          change F.wDst e * x (F.dst e) * y e - F.wSrc e * x (F.src e) * y e =
            (F.wDst e * x (F.dst e) - F.wSrc e * x (F.src e)) * y e
          ring

theorem laplacian_quadratic_form (x : V → ℚ) :
    ∑ v : V, x v * F.laplacian x v = ∑ e : E, (F.coboundary x e) ^ 2 := by
  change ∑ v : V, x v * F.coboundaryAdj (F.coboundary x) v = _
  rw [F.coboundary_adjoint_inner]
  refine Finset.sum_congr rfl fun e _ => by ring

theorem sheaf_rank_nullity_and_harmonic_ker :
    Module.finrank ℚ F.H0 + Module.finrank ℚ (LinearMap.range F.coboundary) = Fintype.card V ∧
    (Module.finrank ℚ F.H0 : ℤ) - (Module.finrank ℚ F.H1 : ℤ) =
      (Fintype.card V : ℤ) - (Fintype.card E : ℤ) ∧
    LinearMap.ker F.laplacian = F.H0 ∧
    (Module.finrank ℚ F.H1 = 0 ↔ Function.Surjective F.coboundary) ∧
    (Subsingleton F.H1 ↔ Function.Surjective F.coboundary) := by
  have hRN : Module.finrank ℚ F.H0 + Module.finrank ℚ (LinearMap.range F.coboundary) =
      Fintype.card V := by
    have h := LinearMap.finrank_range_add_finrank_ker F.coboundary
    rw [Module.finrank_pi] at h
    dsimp only [H0]
    omega
  have hQuot : Module.finrank ℚ F.H1 + Module.finrank ℚ (LinearMap.range F.coboundary) =
      Fintype.card E := by
    have h := Submodule.finrank_quotient_add_finrank (LinearMap.range F.coboundary)
    rwa [Module.finrank_pi] at h
  have hEuler : (Module.finrank ℚ F.H0 : ℤ) - (Module.finrank ℚ F.H1 : ℤ) =
      (Fintype.card V : ℤ) - (Fintype.card E : ℤ) := by
    omega
  have hHodge : LinearMap.ker F.laplacian = F.H0 := by
    ext x
    simp only [LinearMap.mem_ker]
    constructor
    · intro hLx
      have hsum : ∑ e : E, (F.coboundary x e) ^ 2 = 0 := by
        rw [← F.laplacian_quadratic_form x, hLx]
        simp
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun e (_ : e ∈ Finset.univ) =>
        sq_nonneg (F.coboundary x e))).mp hsum
      funext e
      exact sq_eq_zero_iff.mp (hall e (Finset.mem_univ e))
    · intro hdx
      change F.coboundaryAdj (F.coboundary x) = 0
      rw [hdx, map_zero]
  have hSurjIffTop : Function.Surjective F.coboundary ↔ LinearMap.range F.coboundary = ⊤ :=
    LinearMap.range_eq_top.symm
  have hFinrankZero : Module.finrank ℚ F.H1 = 0 ↔ Function.Surjective F.coboundary := by
    rw [hSurjIffTop]
    constructor
    · intro h0
      have hEq : Module.finrank ℚ (LinearMap.range F.coboundary) = Module.finrank ℚ (E → ℚ) := by
        rw [Module.finrank_pi]
        omega
      exact Submodule.eq_top_of_finrank_eq hEq
    · intro hTop
      have hEq : Module.finrank ℚ (LinearMap.range F.coboundary) = Fintype.card E := by
        rw [hTop, finrank_top, Module.finrank_pi]
      omega
  have hSubsing : Subsingleton F.H1 ↔ Function.Surjective F.coboundary := by
    rw [hSurjIffTop, Submodule.Quotient.subsingleton_iff]
  exact ⟨hRN, hEuler, hHodge, hFinrankZero, hSubsing⟩

private theorem harmonic_complement :
    IsCompl (LinearMap.range F.coboundary) (LinearMap.ker F.coboundaryAdj) := by
  let B : LinearMap.BilinForm ℚ (E → ℚ) := dotProductBilin ℚ ℚ
  have orth : LinearMap.ker F.coboundaryAdj = B.orthogonal (LinearMap.range F.coboundary) := by
    ext y
    constructor
    · intro hy z hz
      obtain ⟨x, rfl⟩ := hz
      change ∑ e, F.coboundary x e * y e = 0
      rw [← F.coboundary_adjoint_inner, LinearMap.mem_ker.mp hy]
      simp
    · intro hy
      apply dotProduct_self_eq_zero.mp
      change ∑ v, F.coboundaryAdj y v * F.coboundaryAdj y v = 0
      rw [F.coboundary_adjoint_inner]
      exact hy _ ⟨_, rfl⟩
  rw [orth]
  apply (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := B) ?_).mpr
  · exact Submodule.disjoint_def.mpr (fun x hx ho => dotProduct_self_eq_zero.mp (ho x hx))
  · intro x y h
    exact (dotProduct_comm y x).trans h

/-- Each cohomology class has a unique harmonic representative. The forward map takes its class. -/
def h1Harmonic : LinearMap.ker F.coboundaryAdj ≃ₗ[ℚ] F.H1 :=
  (Submodule.quotientEquivOfIsCompl _ _ F.harmonic_complement).symm

theorem incidence_hodge :
    IsCompl (LinearMap.range F.coboundary) (LinearMap.ker F.coboundaryAdj) ∧
    (∀ x y, y ∈ LinearMap.ker F.coboundaryAdj → ∑ e, F.coboundary x e * y e = 0) ∧
    (Module.finrank ℚ F.H1 = 0 → LinearMap.ker F.coboundaryAdj = ⊥) := by
  refine ⟨F.harmonic_complement, fun x y hy => ?_, fun h => ?_⟩
  · rw [← F.coboundary_adjoint_inner, LinearMap.mem_ker.mp hy]
    simp
  · exact Submodule.finrank_eq_zero.mp (F.h1Harmonic.finrank_eq.trans h)

end FiniteSheaf

end CellularSheaf

/-- The n-edge path uses identity restrictions at both ends of every edge. -/
def pathTreeSheaf (n : ℕ) : CellularSheaf (Fin (n+1)) (Fin n) where
  src := Fin.castSucc
  dst := Fin.succ
  wSrc _ := 1
  wDst _ := 1

theorem pathTreeSheaf_surjective (n : ℕ) : Function.Surjective (pathTreeSheaf n).coboundary := by
  intro y
  let x (i : Fin (n+1)) := ∑ j : Fin n, if j.val < i.val then y j else 0
  refine ⟨x, funext fun e => ?_⟩
  change 1*x e.succ - 1*x e.castSucc = y e
  simp only [x, one_mul, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single e]
  · simp
  · intro j _ ne
    have diff : j.val ≠ e.val := fun h => ne (Fin.ext h)
    rcases lt_or_gt_of_ne diff with h | h
    · simp [h, Nat.lt_succ_of_lt h]
    · simp [Nat.not_lt.mpr h.le, Nat.not_lt.mpr (Nat.succ_le_of_lt h)]
  · simp

/-- One loop with monodromy t has coboundary multiplication by 1 - t. -/
def twistedCycleLoopSheaf (t : ℚ) : CellularSheaf Unit Unit where
  src := id
  dst := id
  wSrc _ := t
  wDst _ := 1

theorem twistedCycleLoopSheaf_surjective_iff (t : ℚ) :
    Function.Surjective (twistedCycleLoopSheaf t).coboundary ↔ t ≠ 1 := by
  constructor
  · rintro onto rfl
    obtain ⟨x, h⟩ := onto (fun _ => 1)
    have := congrFun h ()
    simp [CellularSheaf.coboundary, twistedCycleLoopSheaf] at this
  · intro ht y
    refine ⟨fun e => y e / (1-t), funext fun e => ?_⟩
    change 1*(y e/(1-t)) - t*(y e/(1-t)) = y e
    field_simp [sub_ne_zero.mpr ht.symm]

end

end DDF.Foundations.FiniteIncidenceComplex
