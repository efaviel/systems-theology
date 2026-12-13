import DeckLocal.DeletionHistograms
import DeckLocal.DeletionClamp

/-! Recovering and cancelling every homogeneous-pattern count, at arbitrary sizes. -/

namespace DeckLocal.Deletion

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open scoped Classical

variable {A B C I : Type}

theorem homogeneous_congr {D : Type} {a : A → A → Prop} {b : B → B → Prop}
    {c : C → C → Prop} {d : D → D → Prop} (e : a ≃r c) (f : b ≃r d)
    (h : HomogeneousCounts a b) : HomogeneousCounts c d := by
  intro J inst p hp
  exact (Nat.card_congr ((RelIso.refl p).relEmbeddingCongr e)).symm.trans
    ((h J p hp).trans (Nat.card_congr ((RelIso.refl p).relEmbeddingCongr f)))

private theorem dense_pattern [Fintype I] (p : I → I → Prop) {R : CausalSet A} (f : p ↪r R.before)
    (full : Dense p) : Nonempty (p ≃r (fun x y : Fin (Fintype.card I) => x<y)) := by
  let P : CausalSet I := ⟨p,fun i h => R.irrefl _ (f.map_rel_iff.mpr h),
    fun h h' => f.map_rel_iff.mp (R.trans (f.map_rel_iff.mpr h) (f.map_rel_iff.mpr h')),
    fun _ _ => Set.toFinite _⟩
  obtain ⟨_,upper,_,⟨e⟩⟩ := exists_upperTriangular_iso (m:=Fintype.card I) rfl P
  refine ⟨⟨e.toEquiv,?_⟩⟩
  intro x y
  constructor
  · intro lt
    rcases full x y (fun eq => lt.ne (congrArg e eq)) with xy|yx
    · exact xy
    · exact (lt.asymm (upper _ _ (e.map_rel_iff.mpr yx))).elim
  · exact fun xy => upper _ _ (e.map_rel_iff.mpr xy)

theorem homogeneous_of_histograms [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (P : CausalSet A) (Q : CausalSet B) [DecidableRel P.before] [DecidableRel Q.before]
    (chains : ∀ j,chainHistogram P.before j=chainHistogram Q.before j)
    (apart : ∀ j,antichainHistogram P.before j=antichainHistogram Q.before j) :
    HomogeneousCounts P.before Q.before := by
  classical
  intro J inst p hp
  let m := Fintype.card J
  have changePattern {q : Fin m → Fin m → Prop} (e : p ≃r q)
      (eq : Nat.card (q ↪r P.before)=Nat.card (q ↪r Q.before)) : Nat.card (p ↪r P.before)=Nat.card (p ↪r Q.before) :=
    (Nat.card_congr (e.relEmbeddingCongr (RelIso.refl _))).trans
      (eq.trans (Nat.card_congr (e.relEmbeddingCongr (RelIso.refl _))).symm)
  rcases hp with dense|flat
  · let ordered := Nonempty (p ≃r (fun i j : Fin m => i<j))
    by_cases h : ordered
    · exact changePattern h.some ((chainHistogram_embeddings P m).symm.trans ((chains m).trans (chainHistogram_embeddings Q m)))
    · have zero (T : CausalSet A) : Nat.card (p ↪r T.before)=0 := Nat.card_eq_zero.mpr
        (.inl ⟨fun f => h (dense_pattern p f dense)⟩)
      have other : Nat.card (p ↪r Q.before)=0 := Nat.card_eq_zero.mpr
        (.inl ⟨fun f => h (dense_pattern p f dense)⟩)
      exact (zero P).trans other.symm
  · let q := fun _ _ : Fin m => False
    let e : p ≃r q := ⟨Fintype.equivFin J,fun {i j} => iff_of_false id (flat i j)⟩
    apply changePattern e
    rw [Components.embeddings_eq_multiplicity,Components.embeddings_eq_multiplicity,Fintype.card_fin]
    exact congrArg (· * Nat.card (q ≃r q))
      ((antichainHistogram_shapes P.before m).symm.trans ((apart m).trans (antichainHistogram_shapes Q.before m)))

private theorem empty_contribution (lr rl : Prop) (p : I → I → Prop) (a : A → A → Prop)
    (b : B → B → Prop) :
    Components.coefficient lr rl p a ∅ * Nat.card (Components.restrict p (∅ : Set I)ᶜ ↪r b)=Nat.card (p ↪r b) := by
  have one : Components.coefficient lr rl p a ∅=1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨RelEmbedding.ofIsEmpty _ _,fun _ hx => hx.elim⟩,?_⟩
    intro u
    apply Subtype.ext
    ext x
    exact isEmptyElim x
  let e : Components.restrict p (∅ : Set I)ᶜ ≃r p :=
    ⟨Equiv.subtypeUnivEquiv (fun i => Set.notMem_empty i),Iff.rfl⟩
  rw [one,one_mul]
  exact Nat.card_congr (e.relEmbeddingCongr (RelIso.refl b))

theorem homogeneous_join_iff [Finite A] [Finite B] [Finite C] {b : B → B → Prop} {c : C → C → Prop}
    (a : A → A → Prop) (lr rl : Prop) :
    HomogeneousCounts (Components.join lr rl a b) (Components.join lr rl a c) ↔ HomogeneousCounts b c := by
  classical
  refine ⟨?_,fun h => homogeneous_join h a lr rl⟩
  intro whole
  have go (n : ℕ) : ∀ (J : Type) [Fintype J] (p : J → J → Prop), Fintype.card J=n →
      Homogeneous p → Nat.card (p ↪r b)=Nat.card (p ↪r c) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro J inst p size hp
      let w {T : Type} (t : T → T → Prop) (S : Set J) :=
        Components.coefficient lr rl p a S * Nat.card (Components.restrict p Sᶜ ↪r t)
      have sum := whole J p hp
      rw [Components.card_join,Components.card_join] at sum
      change (∑ S,w b S)=(∑ S,w c S) at sum
      have rem : ∑ S ∈ univ.erase (∅ : Set J),w b S=∑ S ∈ univ.erase (∅ : Set J),w c S := by
        apply sum_congr rfl
        intro S hS
        obtain ⟨i,hi⟩ := Set.nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1
        have lt : Fintype.card ↥(Sᶜ : Set J) < Fintype.card J := by
          apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
          intro sur
          obtain ⟨u,eq⟩ := sur i
          exact u.property (eq.symm ▸ hi)
        exact congrArg (Components.coefficient lr rl p a S * ·)
          (ih _ (lt.trans_eq size) _ (Components.restrict p Sᶜ) rfl (homogeneous_restrict hp Sᶜ))
      rw [←sum_erase_add _ (w b) (mem_univ (∅ : Set J)),←sum_erase_add _ (w c) (mem_univ (∅ : Set J)),rem] at sum
      simpa only [w,empty_contribution] using Nat.add_left_cancel sum
  intro J inst p hp
  exact go _ J p rfl hp

theorem homogeneous_capped_iff {m : ℕ} {r s : Fin m → Fin m → Prop} :
    HomogeneousCounts (addBoundsRel r) (addBoundsRel s) ↔ HomogeneousCounts r s := by
  refine ⟨?_,homogeneous_capped⟩
  intro h
  have z := homogeneous_congr (tipsIso r).symm (tipsIso s).symm h
  exact (homogeneous_join_iff _ False True).mp ((homogeneous_join_iff _ True False).mp z)

#print axioms homogeneous_of_histograms
#print axioms homogeneous_join_iff
#print axioms homogeneous_capped_iff

end DeckLocal.Deletion
