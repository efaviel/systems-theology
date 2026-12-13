import DeckLocal.RigidCoreMatchingExact
import DeckLocal.RigidCoreBiComplement
import DeckLocal.RigidCoreDiagonalRect

namespace DeckLocal.RigidCore

open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {J : Type*} [Fintype J] [Nontrivial J]

private theorem crown_data {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (c : Fin n → J ⊕ J) (onto : Function.Surjective c) (pr : ∀ x y, r x y ↔ pairedRelation true (c x) (c y)) :
    (∀ {x y z}, r x y → ¬ r y z) ∧ ∃ S : Finset ℕ, 0 ∉ S ∧ S.card ≤ Fintype.card J ∧
      (∀ x, outCount r x = 0 ∨ outCount r x ∈ S) ∧
      ∀ p q : ℕ, rectangleMoment (fun (x : {z // 0 < outCount r z}) (y : {z // ¬ 0 < outCount r z}) =>
        nonedgeValue r x.val y.val) (p+1) (q+1) =
        ∑ j, (fiberSize c (.inl j) : ℤ)^(p+1) * (fiberSize c (.inr j) : ℤ)^(q+1) := by
  classical
  have low (x : Fin n) : 0 < outCount r x ↔ ∃ j, c x = Sum.inl j := by
    rw [outCount_pos_iff]
    cases h : c x with
    | inl i =>
      obtain ⟨j,ne⟩ := exists_ne i
      obtain ⟨y,hy⟩ := onto (.inr j)
      exact iff_of_true ⟨y,(pr x y).mpr (by rw [h,hy]; exact ne.symm)⟩ ⟨i,rfl⟩
    | inr i =>
      apply iff_of_false
      · rintro ⟨y,hy⟩
        have hh := (pr x y).mp hy
        rw [h] at hh
        cases c y <;> cases hh
      · simp
  refine ⟨?_,?_⟩
  · intro x y z h₁ h₂
    have h := (pr x y).mp h₁
    have h' := (pr y z).mp h₂
    have no (i j k : J ⊕ J) : pairedRelation true i j → ¬ pairedRelation true j k := by
      cases i <;> cases j <;> cases k <;> simp [pairedRelation]
    exact no _ _ _ h h'
  choose u hu using onto
  let deg := fun j : J => outCount r (u (.inl j))
  let S := (univ.image deg).erase 0
  refine ⟨S,notMem_erase _ _,(card_le_card (erase_subset ..)).trans (card_image_le.trans card_univ.le),?_,?_⟩
  · intro x
    by_cases h : outCount r x = 0
    · exact Or.inl h
    obtain ⟨j,hj⟩ := (low x).mp (Nat.pos_of_ne_zero h)
    have eq : outCount r x = deg j := by
      apply sum_congr rfl
      intro z _
      have hc : c x = c (u (.inl j)) := hj.trans (hu _).symm
      have he : pairedRelation true (c x) (c z) ↔ pairedRelation true (c (u (.inl j))) (c z) := by rw [hc]
      have e : r x z ↔ r (u (.inl j)) z := (pr _ _).trans (he.trans (pr _ _).symm)
      rw [decide_eq_decide.mpr e]
    exact Or.inr (mem_erase.mpr ⟨h,mem_image.mpr ⟨j,mem_univ _,eq.symm⟩⟩)
  · intro p q
    let L := {z // 0 < outCount r z}
    let U := {z // ¬ 0 < outCount r z}
    let tag := fun x : Fin n => Sum.elim id id (c x)
    have left (x : L) : c x.val = .inl (tag x.val) := by
      obtain ⟨j,h⟩ := (low _).mp x.property
      simp [tag,h]
    have right (y : U) : c y.val = .inr (tag y.val) := by
      cases h : c y.val with
      | inl j => exact False.elim (y.property ((low _).mpr ⟨j,h⟩))
      | inr j => simp [tag,h]
    have cl (j : J) : Fintype.card {x : L // tag x.val = j} = fiberSize c (.inl j) := by
      let E : {x : L // tag x.val = j} ≃ {x // c x = .inl j} :=
        { toFun := fun x => ⟨x.val.val,(left _).trans (congrArg Sum.inl x.property)⟩
          invFun := fun x => ⟨⟨x.val,(low _).mpr ⟨j,x.property⟩⟩,by simp [tag,x.property]⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact (Fintype.card_congr E).trans Nat.card_eq_fintype_card.symm
    have cu (j : J) : Fintype.card {x : U // tag x.val = j} = fiberSize c (.inr j) := by
      let E : {x : U // tag x.val = j} ≃ {x // c x = .inr j} :=
        { toFun := fun x => ⟨x.val.val,(right _).trans (congrArg Sum.inr x.property)⟩
          invFun := fun x => ⟨⟨x.val,by rw [low,x.property]; simp⟩,by simp [tag,x.property]⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact (Fintype.card_congr E).trans Nat.card_eq_fintype_card.symm
    have kernel (x : L) (y : U) : nonedgeValue r x.val y.val = if tag x.val = tag y.val then 1 else 0 := by
      have h := pr x.val y.val
      rw [left x,right y] at h
      change r x.val y.val ↔ tag x.val ≠ tag y.val at h
      by_cases eq : tag x.val = tag y.val
      · rw [ite_eq_left eq,nonedge_of_false r (fun e => h.mp e eq)]
      · rw [ite_eq_right eq]
        exact nonedge_of_true r (h.mpr eq)
    change rectangleMoment (fun (x : L) (y : U) => _) _ _ = _
    simp only [kernel]
    rw [diagonal_rectangle]
    simp only [cl,cu]

theorem crown_reconstruct {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hkn : k ≤ n) (cr : Fin n → J ⊕ J) (onto : Function.Surjective cr)
    (pr : ∀ x y, r x y ↔ pairedRelation true (cr x) (cr y))
    (budget : 2 * Fintype.card J < k) : Nonempty (r ≃r s) := by
  classical
  let H := @pairedRelation J true
  let m := quotient_model (paired_free true) cr onto pr
  obtain ⟨f⟩ := quotient_of_small deck hkn (by rw [Fintype.card_congr m.toEquiv,Fintype.card_sum]; omega)
  let cs := m.toEquiv ∘ f.toEquiv.symm ∘ classOf s
  have ps (x y : Fin n) : s x y ↔ H (cs x) (cs y) :=
    ((quotient_pull s x y).symm.trans f.symm.map_rel_iff.symm).trans m.map_rel_iff.symm
  have sur : Function.Surjective cs := m.toEquiv.surjective.comp (f.toEquiv.symm.surjective.comp (class_onto s))
  let weights := fun (c : Fin n → J ⊕ J) j t => fiberSize c (crownRole t j)
  have pos (c : Fin n → J ⊕ J) (on : Function.Surjective c) (j : J) (t : Bool) : 0 < weights c j t := by
    obtain ⟨x,hx⟩ := on (crownRole t j)
    exact Nat.card_pos_iff.mpr ⟨⟨x,hx⟩,inferInstance⟩
  obtain ⟨hr,A,za,ca,sa,va⟩ := crown_data r cr onto pr
  obtain ⟨hs,B,zb,cb,sb,vb⟩ := crown_data s cs sur ps
  have rect (p q : ℕ) (bound : p+q+1 ≤ 2*Fintype.card J) :
      (∑ j, weights cr j false^(p+1)*weights cr j true^(q+1)) =
        ∑ j, weights cs j false^(p+1)*weights cs j true^(q+1) := by
    have deg := card_union_le A B
    have h := bipartite_deck_nonedges deck hkn hr hs (A∪B) (by simp [za,zb])
      (fun i => (sa i).imp_right (mem_union_left _)) (fun i => (sb i).imp_right (mem_union_right _))
      (by omega) (p+1) (q+1) (by omega)
    rw [va,vb] at h
    dsimp only [weights,crownRole]
    exact_mod_cast h
  obtain ⟨e,he⟩ := align_rectangles _ _ (pos _ onto) (pos _ sur) rect
  obtain ⟨g,hg⟩ := paired_full true e
  let adjusted := g.toEquiv.symm ∘ cs
  have ps' (x y : Fin n) : s x y ↔ H (adjusted x) (adjusted y) := (ps x y).trans g.symm.map_rel_iff.symm
  apply isomorphic_of_fibers cr adjusted pr ps'
  intro i
  have eq : Nat.card {x // adjusted x = i} = fiberSize cs (g i) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => g.toEquiv.symm_apply_eq)
  have sizes (t : Bool) (j : J) : fiberSize cr (crownRole t j) = fiberSize cs (g (crownRole t j)) := by
    rw [hg]
    exact congrFun (he j) t
  rcases i with j|j
  · exact (sizes false j).trans eq.symm
  · exact (sizes true j).trans eq.symm

#print axioms crown_reconstruct

end DeckLocal.RigidCore

