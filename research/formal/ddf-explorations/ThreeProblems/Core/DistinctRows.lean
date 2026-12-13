import Core.MarkedFactors
import Core.ThreeRows
import Core.CommonColumns

/-! Excluding the degree values outside a selected set of rows allows
unordered subsets of rows to be named economically in a star observation. -/

namespace ThreeProblems.Core.DistinctRows

open Finset DeckLocal.Separation MarkedFactors SmallSource
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators Classical
noncomputable section

variable {n k : ℕ} {I : Type} [Fintype I] [DecidableEq I]
abbrev Outside (T : Finset I) := {j : I // j∉T}
def scale (C : I → ℤ) (T : Finset I) : ℤ :=
  (Fintype.card (Equiv.Perm ↥T) : ℤ)*∏ i : ↥T, ∏ j : Outside T, (C i.1-C j.1)

theorem nonzero (C : I → ℤ) (T : Finset I) (sep : ∀ i∈T,∀ j∉T,C i≠C j) :
    scale C T≠0 := by
  classical
  apply mul_ne_zero
  · exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Equiv.Perm ↥T)≠0)
  · apply prod_ne_zero_iff.mpr
    intro i _
    exact prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (sep i.1 i.2 j.1 j.2)

/-- Every surviving ordering of the selected rows contributes the same
nonzero weight when the column contains them all. -/
theorem evaluate (r : Fin n → Fin n → Prop) [DecidableRel r] (L : I ≃ ↥(active r))
    (C : I → ℤ) (code : ∀ i,degreeCode r (L i).1=C i)
    (T : Finset I) (y : Fin n) :
    stars r (Prod.fst : ↥T × Outside T → ↥T) (fun p => C p.2.1) y =
      if T⊆allColumn r L y then scale C T else 0 := by
  classical
  let run (σ : Equiv.Perm ↥T) (i : ↥T) : Fin n := (L (σ i).1).1
  have run_inj : Function.Injective run := by
    intro σ τ eq
    ext i
    exact L.injective (Subtype.ext (congrFun eq i))
  let emb : (Equiv.Perm ↥T) ↪ (↥T → Fin n) := ⟨run,run_inj⟩
  let orbit := univ.map emb
  let term (a : ↥T → Fin n) : ℤ := if Function.Injective a ∧ ∀ i,r (a i) y then
      ∏ z : ↥T × Outside T,(degreeCode r (a z.1)-C z.2.1) else 0
  have outside (a : ↥T → Fin n) (notin : a∉orbit) : term a=0 := by
    by_cases valid : Function.Injective a ∧ ∀ i,r (a i) y
    · let v (i : ↥T) : ↥(active r) := ⟨a i,(active_iff _ _).2 ⟨y,valid.2 i⟩⟩
      let idx (i : ↥T) := L.symm (v i)
      have addr (i : ↥T) : (L (idx i)).1=a i := by simp [idx,v]
      have notAll : ¬∀ i,idx i∈T := by
        intro all
        let f (i : ↥T) : ↥T := ⟨idx i,all i⟩
        have ij : Function.Injective f := by
          intro i j he
          apply valid.1
          rw [←addr i,←addr j,show idx i=idx j from congrArg Subtype.val he]
        let perm := Equiv.ofBijective f (Finite.injective_iff_bijective.mp ij)
        exact notin (Finset.mem_map.mpr ⟨perm,mem_univ _,funext addr⟩)
      obtain ⟨i,hi⟩ := not_forall.mp notAll
      unfold term
      rw [ite_eq_left valid]
      apply Finset.prod_eq_zero (Finset.mem_univ (i,(⟨idx i,hi⟩ : Outside T)))
      exact sub_eq_zero.mpr ((congrArg (degreeCode r) (addr i)).symm.trans (code (idx i)))
    · unfold term
      rw [ite_eq_right valid]
  have value (σ : Equiv.Perm ↥T) : term (run σ) =
      if T⊆allColumn r L y then ∏ i : ↥T, ∏ j : Outside T,(C i.1-C j.1) else 0 := by
    have inj : Function.Injective (run σ) := fun i j h =>
      σ.injective (Subtype.ext (L.injective (Subtype.ext h)))
    have sees : (∀ i,r (run σ i) y) ↔ T⊆allColumn r L y := by
      constructor
      · intro v t ht
        have h := v (σ.symm ⟨t,ht⟩)
        simpa [run] using h
      · intro v i
        exact (mem_allColumn _ _ _ _).mp (v (σ i).2)
    simp only [term,inj,true_and,sees,run,code]
    congr 1
    rw [Fintype.prod_prod_type]
    exact Equiv.prod_comp σ (fun i : ↥T => ∏ j : Outside T,(C i.1-C j.1))
  calc
    _ = ∑ a,term a := by
      unfold stars term
      apply Finset.sum_congr ?_
      · intro a _
        by_cases valid : Function.Injective a ∧ ∀ i,r (a i) y
        · rw [ite_eq_left valid]
        · rw [ite_eq_right valid]
      · exact congrArg (@Fintype.elems (↥T → Fin n)) (Subsingleton.elim _ _)
    _ = ∑ a∈orbit,term a := (sum_subset (subset_univ _) (fun a _ ha => outside a ha)).symm
    _ = ∑ σ : Equiv.Perm ↥T,term (run σ) := by simp [orbit,emb]
    _ = _ := by
      rw [sum_congr rfl (fun σ _ => value σ)]
      by_cases h : T⊆allColumn r L y <;> simp [scale,h]

/-- Aligned row colors, separated across T and its complement, identify
the common-neighbor count of exactly that labeled subset. -/
theorem common_eq {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (kn : k≤n) (A : I ≃ ↥(active r)) (B : I ≃ ↥(active s))
    (C : I → ℤ) (ra : ∀ i,degreeCode r (A i).1=C i) (sb : ∀ i,degreeCode s (B i).1=C i)
    (T : Finset I) (sep : ∀ i∈T,∀ j∉T,C i≠C j)
    (budget : 1+T.card+T.card*(Fintype.card I-T.card)≤k) :
    SparseColumns.common (allColumn r A) T = SparseColumns.common (allColumn s B) T := by
  classical
  have off : Fintype.card (Outside T)=Fintype.card I-T.card := by
    simp [Outside,Fintype.card_subtype_compl]
  have h := star_transfer deck kn (Prod.fst : ↥T × Outside T → ↥T) (fun p => C p.2.1)
    (by simpa only [Fintype.card_prod,Fintype.card_coe,off] using budget)
  simp only [evaluate _ A C ra T, evaluate _ B C sb T] at h
  have raw (q : Fin n → Fin n → Prop) [DecidableRel q] (P : I ≃ ↥(active q)) :
      (∑ y, if T⊆allColumn q P y then scale C T else 0) =
        scale C T * SparseColumns.common (allColumn q P) T := by
    unfold SparseColumns.common SparseColumns.count
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro y _
    by_cases yes : T⊆allColumn q P y <;> simp [yes]
  exact mul_left_cancel₀ (nonzero C T sep) ((raw r A).symm.trans (h.trans (raw s B)))

#print axioms evaluate
#print axioms common_eq

end
end ThreeProblems.Core.DistinctRows
