import DeckLocal.SeventeenDisconnectedIndependence
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Algebra.Polynomial.Derivative

/-! The antichain polynomial of a nine-event order cannot take the
value one and have zero derivative at negative one half. -/

namespace DeckLocal.Seventeen

open Finset Polynomial
open scoped FinsetFamily
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness

noncomputable def antiPoly {A : Type} [Fintype A] [DecidableEq A] (r : A → A → Prop) [DecidableRel r] : ℚ[X] :=
  ∑ j∈range (Fintype.card A+1),C (antichainHistogram r j:ℚ)*X^j

theorem antiPoly_eval {A : Type} [Fintype A] [DecidableEq A] (r : A → A → Prop) [DecidableRel r] (z : ℚ) :
    (antiPoly r).eval z=independence r univ z := by
  classical
  rw [independence,sum_powerset,card_univ]
  simp only [antiPoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  apply sum_congr rfl
  intro j _
  have eq : (∑ s∈univ.powersetCard j,if AntiSet r s then z^s.card else 0)=
      ∑ s∈univ.powersetCard j,if AntiSet r s then z^j else 0 := by
    apply sum_congr rfl
    intro s hs
    rw [(mem_powersetCard.mp hs).2]
  rw [eq,←sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem shadow_five (r : Fin 9 → Fin 9 → Prop) [DecidableRel r] :
    antichainHistogram r 5≤antichainHistogram r 4 := by
  classical
  let T := (univ.powersetCard 5).filter (AntiSet r)
  let U := (univ.powersetCard 4).filter (AntiSet r)
  have dim : (T : Set (Finset (Fin 9))).Sized 5 := fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2
  have bound := local_lubell_yamamoto_meshalkin_inequality_mul dim
  have sub : ∂ T⊆U := by
    intro s hs
    obtain ⟨v,hv,sv,nv⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hs
    have dimv := dim hv
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by omega⟩,anti_hereditary (mem_filter.mp hv).2 sv⟩
  rw [Fintype.card_fin] at bound
  have h := card_le_card sub
  change T.card≤U.card
  omega

theorem antiPoly_nine_root (P : CausalSet (Fin 9)) [DecidableRel P.before] :
    ¬((antiPoly P.before).eval (-(1/2))=1 ∧ (derivative (antiPoly P.before)).eval (-(1/2))=0) := by
  classical
  rintro ⟨zero,tangent⟩
  by_cases wide : ∃ s : Finset (Fin 9),s.card=6 ∧ AntiSet P.before s
  · obtain ⟨s,size,anti⟩ := wide
    exact (six_antichain_eval size anti).ne ((antiPoly_eval P.before _).symm.trans zero)
  let a := antichainHistogram P.before
  have small (j : ℕ) (hj : 6≤j) : a j=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨h,anti⟩ := mem_filter.mp hs
    have dim := (mem_powersetCard.mp h).2
    obtain ⟨T,sub,card⟩ := exists_subset_card_eq (show 6 ≤ s.card by omega)
    exact wide ⟨T,card,anti_hereditary anti sub⟩
  have emptyAnti : AntiSet P.before (∅ : Finset (Fin 9)) := by intro x hx; simp at hx
  have base : a 0=1 := by
    change (filter (AntiSet P.before) ((univ : Finset (Fin 9)).powersetCard 0)).card=1
    rw [powersetCard_zero,filter_eq_self.mpr (by intro s hs; rw [mem_singleton.mp hs]; exact emptyAnti),card_singleton]
  have one : a 1=9 := by
    have eq : ((univ : Finset (Fin 9)).powersetCard 1).filter (AntiSet P.before)=univ.powersetCard 1 := by
      apply filter_eq_self.mpr
      intro s hs
      obtain ⟨x,rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hs).2
      simpa [AntiSet,DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.IsAntichain] using P.irrefl x
    simp [a,antichainHistogram,eq]
  have pair : a 2<36 := by
    let Z := (univ : Finset (Fin 9)).powersetCard 2
    have size : Z.card=36 := by simp [Z,card_powersetCard]; decide
    have sub : Z.filter (AntiSet P.before)⊆Z := filter_subset ..
    change (Z.filter (AntiSet P.before)).card<36
    by_contra! large
    have all := eq_of_subset_of_card_le sub (size ▸ large)
    have empty : AntiSet P.before univ := by
      intro x _ y _
      by_cases same : x=y
      · exact same ▸ P.irrefl _
      · have m : {x,y}∈Z := mem_powersetCard.mpr ⟨subset_univ _,card_pair same⟩
        have f : {x,y}∈Z.filter (AntiSet P.before) := all.symm ▸ m
        exact (mem_filter.mp f).2 x (by simp) y (by simp)
    obtain ⟨s,sub,sz⟩ := exists_subset_card_eq (show 6≤(univ : Finset (Fin 9)).card by simp)
    exact wide ⟨s,sz,anti_hereditary empty sub⟩
  have form : antiPoly P.before=1+9*X+C (a 2:ℚ)*X^2+C (a 3:ℚ)*X^3+C (a 4:ℚ)*X^4+C (a 5:ℚ)*X^5 := by
    unfold antiPoly
    rw [Fintype.card_fin]
    change (∑ j∈range 10,C (a j:ℚ)*X^j)=_
    simp [sum_range_succ,base,one,small 6 (by decide),small 7 (by decide),small 8 (by decide),small 9 (by decide)]
  rw [form] at zero tangent
  norm_num at zero tangent
  have bound : (a 5:ℚ)≤a 4 := by exact_mod_cast shadow_five P.before
  have pair' : (a 2:ℚ)<36 := by exact_mod_cast pair
  linarith

#print axioms antiPoly_nine_root

theorem no_switched_polynomial (P : CausalSet (Fin 9)) [DecidableRel P.before] (q : ℚ[X]) :
    (antiPoly P.before-1)*(1+4*X+4*X^2+X^3) ≠ (q-1)*(1+2*X)^2 := by
  intro equal
  let z : ℚ := -(1/2)
  have value := congrArg (Polynomial.eval z) equal
  have slope := congrArg (fun f : ℚ[X] => (derivative f).eval z) equal
  norm_num [z,derivative_mul,derivative_sub,derivative_add,derivative_pow] at value slope
  apply antiPoly_nine_root P
  constructor <;> linarith

#print axioms no_switched_polynomial

end DeckLocal.Seventeen
