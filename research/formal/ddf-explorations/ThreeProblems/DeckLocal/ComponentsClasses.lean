import DeckLocal.ComponentsCancel
import DeckLocal.DeletionMatrices

/-! The cardinalities of labeled induced embeddings recover the original directed deck. -/

namespace DeckLocal.Components

open Finset
open scoped Classical
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {I A B : Type}

private noncomputable def copies [Fintype I] [Fintype A] (p : I → I → Prop) (r : A → A → Prop) :
    Finset (Finset A) := by
  classical
  exact (univ.powersetCard (Fintype.card I)).filter fun S =>
    Deletion.shape p = Deletion.shape (Deletion.restrict r S)

private noncomputable def vertices [Fintype I] {p : I → I → Prop} {r : A → A → Prop}
    (f : p ↪r r) : Finset A := univ.map f.toEmbedding

private theorem vertices_mem [Fintype I] {p : I → I → Prop} {r : A → A → Prop}
    (f : p ↪r r) {x : A} : x∈vertices f ↔ ∃ i, f i=x := by
  simp [vertices]

private noncomputable def ontoVertices [Fintype I] {p : I → I → Prop} {r : A → A → Prop}
    (f : p ↪r r) : p ≃r Deletion.restrict r (vertices f) := by
  let F (x : I) : ↥(vertices f) := ⟨f x,(vertices_mem f).mpr ⟨x,rfl⟩⟩
  refine ⟨Equiv.ofBijective F ⟨fun _ _ e => f.injective (congrArg Subtype.val e),?_⟩,f.map_rel_iff⟩
  rintro ⟨x,hx⟩
  obtain ⟨i,e⟩ := (vertices_mem f).mp hx
  exact ⟨i,Subtype.ext e⟩

private theorem vertices_copy [Fintype I] [Fintype A] {p : I → I → Prop} {r : A → A → Prop}
    (f : p ↪r r) : vertices f ∈ copies p r := by
  classical
  exact mem_filter.mpr ⟨mem_powersetCard_univ.mpr (by simp [vertices]),
    Deletion.shape_eq_iff.mpr ⟨ontoVertices f⟩⟩

private noncomputable def liftCopy [Fintype I] [Fintype A] (p : I → I → Prop) (r : A → A → Prop)
    (w : (S : copies p r) × (p ≃r Deletion.restrict r S.val)) : p ↪r r where
  toFun i := (w.2 i).val
  inj' _ _ e := w.2.injective (Subtype.ext e)
  map_rel_iff' := w.2.map_rel_iff

private theorem vertices_lift [Fintype I] [Fintype A] (p : I → I → Prop) (r : A → A → Prop)
    (w : (S : copies p r) × (p ≃r Deletion.restrict r S.val)) :
    vertices (liftCopy p r w) = w.1.val := by
  ext x
  rw [vertices_mem]
  constructor
  · rintro ⟨i,rfl⟩
    exact (w.2 i).property
  · intro hx
    obtain ⟨i,h⟩ := w.2.surjective ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val h⟩

private theorem lift_bijective [Fintype I] [Fintype A] (p : I → I → Prop) (r : A → A → Prop) :
    Function.Bijective (liftCopy p r) := by
  constructor
  · rintro ⟨U,e⟩ ⟨V,f⟩ he
    have sets : U=V := Subtype.ext ((vertices_lift p r ⟨U,e⟩).symm.trans
      ((congrArg vertices he).trans (vertices_lift p r ⟨V,f⟩)))
    subst V
    have same : e=f := RelIso.ext fun i => Subtype.ext (DFunLike.congr_fun he i)
    exact congrArg (Sigma.mk U) same
  · intro f
    exact ⟨⟨⟨vertices f,vertices_copy f⟩,ontoVertices f⟩,rfl⟩

private noncomputable def copyIso [Fintype I] [Fintype A] {p : I → I → Prop} {r : A → A → Prop}
    (S : copies p r) : p ≃r Deletion.restrict r S.val := by
  classical exact Classical.choice (Deletion.shape_eq_iff.mp (mem_filter.mp S.property).2)

private noncomputable def copyProduct [Fintype I] [Fintype A] (p : I → I → Prop) (r : A → A → Prop) :
    ((S : copies p r) × (p ≃r Deletion.restrict r S.val)) ≃ ↥(copies p r) × (p ≃r p) where
  toFun w := (w.1,w.2.trans (copyIso w.1).symm)
  invFun w := ⟨w.1,w.2.trans (copyIso w.1)⟩
  left_inv := by
    rintro ⟨S,f⟩
    apply congrArg (Sigma.mk S)
    exact RelIso.ext fun i => (copyIso S).apply_symm_apply (f i)
  right_inv := by
    rintro ⟨S,f⟩
    apply congrArg (Prod.mk S)
    exact RelIso.ext fun i => (copyIso S).symm_apply_apply (f i)

/-- Each unlabelled copy contributes precisely one copy of the automorphism group. -/
theorem embeddings_eq_multiplicity [Fintype I] [Fintype A] (p : I → I → Prop) (r : A → A → Prop) :
    Nat.card (p ↪r r) = (Deletion.induced r univ (Fintype.card I)).count (Deletion.shape p) *
      Nat.card (p ≃r p) := by
  classical
  rw [Nat.card_congr (Equiv.ofBijective _ (lift_bijective p r)).symm,Nat.card_congr (copyProduct p r),
    Nat.card_prod,Nat.card_eq_fintype_card,Fintype.card_coe]
  change ((univ.powersetCard (Fintype.card I)).filter
    (fun S => Deletion.shape p = Deletion.shape (Deletion.restrict r S))).card * _ = _
  rw [Deletion.induced,Multiset.count_map]
  rfl

private theorem aut_pos [Finite I] (p : I → I → Prop) : 0 < Nat.card (p ≃r p) := by
  let : Finite (p ≃r p) := Finite.of_injective (fun f : p ≃r p => (f : I → I))
    (fun f g h => RelIso.ext (congrFun h))
  exact Nat.card_pos_iff.mpr ⟨⟨RelIso.refl p⟩,inferInstance⟩

/-- Equal embedding multiplicities through k recover every deck through k as
an actual multiset of isomorphism classes, even for different vertex types. -/
theorem induced_of_exact_counts [Fintype A] [Fintype B] {r : A → A → Prop} {s : B → B → Prop}
    {j : ℕ} (h : ∀ (I : Type) [Fintype I] (p : I → I → Prop), Fintype.card I=j →
      Nat.card (p ↪r r) = Nat.card (p ↪r s)) :
    Deletion.induced r univ j = Deletion.induced s univ j := by
  classical
  apply Multiset.ext.mpr
  intro q
  have compare (I : Type) [Fintype I] (p : I → I → Prop) (card : Fintype.card I=j)
      (shape : Deletion.shape p=q) :
      (Deletion.induced r univ j).count q = (Deletion.induced s univ j).count q := by
    have ct := h I p card
    rw [embeddings_eq_multiplicity,embeddings_eq_multiplicity,card,shape] at ct
    exact Nat.eq_of_mul_eq_mul_right (aut_pos p) ct
  by_cases hr : q∈Deletion.induced r univ j
  · obtain ⟨U,hu,eq⟩ := Multiset.mem_map.mp hr
    exact compare U (Deletion.restrict r U) ((Fintype.card_coe _).trans (mem_powersetCard.mp hu).2) eq
  by_cases hs : q∈Deletion.induced s univ j
  · obtain ⟨U,hu,eq⟩ := Multiset.mem_map.mp hs
    exact compare U (Deletion.restrict s U) ((Fintype.card_coe _).trans (mem_powersetCard.mp hu).2) eq
  rw [Multiset.count_eq_zero.mpr hr,Multiset.count_eq_zero.mpr hs]

theorem induced_of_counts [Fintype A] [Fintype B] {r : A → A → Prop} {s : B → B → Prop}
    {k j : ℕ} (h : CountsThrough k r s) (hj : j ≤ k) :
    Deletion.induced r univ j = Deletion.induced s univ j :=
  induced_of_exact_counts (fun I _ p eq => h I p (eq.le.trans hj))

theorem raw_deck_of_counts {n k j : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (h : CountsThrough k r s) (hj : j ≤ k) : SameDeck r s j :=
  Deletion.sameDeck_of_induced (induced_of_counts h hj)

#print axioms raw_deck_of_counts

end DeckLocal.Components
