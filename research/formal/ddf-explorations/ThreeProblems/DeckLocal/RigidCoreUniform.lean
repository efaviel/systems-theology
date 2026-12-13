import DeckLocal.RigidCoreOrbit
import Mathlib.Analysis.SpecialFunctions.Log.Sum

/-! If quotient automorphisms preserve the multiplicities, one extra card
vertex suffices even when the quotient has arbitrarily many automorphisms. -/

namespace DeckLocal.RigidCore

open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

private theorem equality_of_means {I G : Type*} [Fintype I] [Fintype G]
    (perm : G → I ≃ I) (idg : G) (unit : ∀ i, perm idg i = i) (w v : I → ℕ)
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (base : (∏ i, w i) = ∏ i, v i)
    (mean : ∀ i, (∑ g : G, v (perm g i)) = Fintype.card G * w i) : ∀ i, v i = w i := by
  classical
  let x := fun g i => (v (perm g i) : ℝ) / (w i : ℝ)
  have pos (g i) : 0 < x g i := div_pos (by exact_mod_cast hv _) (by exact_mod_cast hw _)
  have prod (g : G) : (∏ i, x g i) = 1 := by
    dsimp [x]
    rw [prod_div_distrib,Equiv.prod_comp (perm g) (fun i => (v i : ℝ))]
    have h : (∏ i, (v i : ℝ)) = ∏ i, (w i : ℝ) := by exact_mod_cast base.symm
    rw [h,div_self]
    exact (prod_pos fun i _ => by exact_mod_cast hw i).ne'
  have logs (g : G) : (∑ i, Real.log (x g i)) = 0 := by
    rw [← Real.log_prod (fun i _ => (pos g i).ne'),prod,Real.log_one]
  have sums (i : I) : (∑ g, x g i) = (Fintype.card G : ℝ) := by
    dsimp [x]
    rw [← sum_div]
    have h : (∑ g : G, (v (perm g i) : ℝ)) = (Fintype.card G : ℝ) * w i := by
      exact_mod_cast mean i
    rw [h,mul_div_cancel_right₀ _ (by exact_mod_cast (hw i).ne')]
  let gap := fun g i => x g i - 1 - Real.log (x g i)
  have nonneg (g i) : 0 ≤ gap g i := sub_nonneg.mpr (Real.log_le_sub_one_of_pos (pos g i))
  have row (g : G) : (∑ i, gap g i) = ∑ i, (x g i - 1) := by
    dsimp [gap]
    rw [sum_sub_distrib,logs,sub_zero]
  have total : (∑ g, ∑ i, gap g i) = 0 := by
    simp_rw [row]
    rw [sum_comm]
    simp only [sum_sub_distrib,sums,sum_const,card_univ,nsmul_eq_mul,mul_one,sub_self,mul_zero]
  have atId := (sum_eq_zero_iff_of_nonneg fun g _ => sum_nonneg fun i _ => nonneg g i).mp
    total idg (mem_univ idg)
  intro i
  have zero := (sum_eq_zero_iff_of_nonneg fun j _ => nonneg idg j).mp atId i (mem_univ i)
  have one : x idg i = 1 := by
    by_contra h
    exact (ne_of_gt (sub_pos.mpr (Real.log_lt_sub_one_of_pos (pos idg i) h))) zero
  have e : (v i : ℝ) = w i := by
    have ww : (w i : ℝ) ≠ 0 := by exact_mod_cast (hw i).ne'
    apply (div_eq_one_iff_eq ww).mp
    simpa [x,unit] using one
  exact_mod_cast e

theorem orbit_constant_reconstruct {n k : ℕ} {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s] (deck : SameDeck r s k) (hkn : k ≤ n)
    (small : Fintype.card (Classes r) < k)
    (invariant : ∀ (a : quotientRel r ≃r quotientRel r) (i : Classes r),
      fiberSize (classOf r) (a i) = fiberSize (classOf r) i) :
    Nonempty (r ≃r s) := by
  classical
  obtain ⟨e⟩ := quotient_of_small deck hkn small
  let cs := e.toEquiv.symm ∘ classOf s
  have src := fun x y => (quotient_pull r x y).symm
  have dst (x y : Fin n) : s x y ↔ quotientRel r (cs x) (cs y) :=
    (quotient_pull s x y).symm.trans e.symm.map_rel_iff.symm
  let w := fiberSize (classOf r)
  let v := fiberSize cs
  have on : Function.Surjective cs := e.toEquiv.symm.surjective.comp (class_onto s)
  have positive (f : Fin n → Classes r) (onto : Function.Surjective f) (i : Classes r) :
      0 < fiberSize f i := by
    obtain ⟨x,hx⟩ := onto i
    exact Nat.card_pos_iff.mpr ⟨⟨x,hx⟩,inferInstance⟩
  have product := base_product_eq deck hkn (quotient_twinFree r) (classOf r) cs src dst small.le
  have first (i : Classes r) :
      (∑ a : quotientRel r ≃r quotientRel r, v (a i)) = Fintype.card (quotientRel r ≃r quotientRel r) * w i := by
    have h := orbit_moment deck hkn (quotient_twinFree r) (classOf r) cs (class_onto r) src dst
      (fun _ : Fin 1 => i) (by rw [Fintype.card_fin]; omega)
    simpa [v,w,invariant] using h.symm
  have all := equality_of_means (fun a : quotientRel r ≃r quotientRel r => a.toEquiv)
    (RelIso.refl _) (fun _ => rfl) w v (positive _ (class_onto r)) (positive _ on) product first
  exact isomorphic_of_fibers (classOf r) cs src dst (fun i => (all i).symm)

#print axioms orbit_constant_reconstruct

end DeckLocal.RigidCore
