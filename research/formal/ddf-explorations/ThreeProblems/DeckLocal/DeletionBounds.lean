import DeckLocal.DeletionMatrices
import DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

/-! Ordinary directed reconstruction gives a lower bound for every causal
collision minimum. Both exterior points can be added and removed from a
deck sequence, and an interior isomorphism or reversal extends to the bounds. -/

namespace DeckLocal.Deletion

open Finset
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

theorem induced_map {α β : Type} (r : α → α → Prop) (s : β → β → Prop)
    (e : α ↪ β) (he : ∀ a b, s (e a) (e b) ↔ r a b) (S : Finset α) (j : ℕ) :
    induced s (S.map e) j = induced r S j := by
  rw [induced,induced,powersetCard_map,map_val,Multiset.map_map]
  apply Multiset.map_congr rfl
  intro T _
  symm
  apply shape_eq_iff.mpr
  exact ⟨⟨T.equivMap e,fun {x y} => he x.val y.val⟩⟩

theorem induced_iso {α β : Type} [Fintype α] [Fintype β] {r : α → α → Prop}
    {s : β → β → Prop} (e : r ≃r s) (j : ℕ) : induced r univ j = induced s univ j := by
  simpa only [map_univ_equiv] using
    (induced_map r s e.toEquiv.toEmbedding (fun _ _ => e.map_rel_iff) univ j).symm

def middle (m : ℕ) : Fin m ↪ Fin (m+2) :=
  ⟨fun i => ⟨i.val+1,by omega⟩,fun a b eq =>
    Fin.ext (by have h := congrArg Fin.val eq; dsimp at h; omega)⟩

abbrev interiorSet (m : ℕ) := univ.map (middle m)
private abbrev topPoint (m : ℕ) : Fin (m+2) := Fin.last (m+1)

private theorem middle_before {m : ℕ} (R : Fin m → Fin m → Prop) (i j : Fin m) :
    addBoundsRel R (middle m i) (middle m j) ↔ R i j := by
  constructor
  · rintro (⟨z,_⟩|⟨_,z⟩|⟨_,_,h⟩)
    · change i.val+1=0 at z
      omega
    · change j.val+1=m+1 at z
      omega
    · exact h
  · intro h
    have hi : 1 ≤ i.val+1 ∧ i.val+1 ≤ m := by omega
    have hj : 1 ≤ j.val+1 ∧ j.val+1 ≤ m := by omega
    exact Or.inr (Or.inr ⟨hi,hj,h⟩)

private theorem mem_middle {m : ℕ} {x : Fin (m+2)} :
    x ∈ interiorSet m ↔ 0 < x.val ∧ x.val < m+1 := by
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    change 0 < i.val+1 ∧ i.val+1 < m+1
    omega
  · rintro ⟨a,b⟩
    exact mem_map.mpr ⟨⟨x.val-1,by omega⟩,mem_univ _,Fin.ext (by change x.val-1+1=x.val; omega)⟩

private theorem bottom_away (m : ℕ) : (0 : Fin (m+2)) ∉ interiorSet m := by
  intro h
  exact (Nat.lt_irrefl 0) (mem_middle.mp h).1

private theorem top_away (m : ℕ) : topPoint m ∉ insert 0 (interiorSet m) := by
  intro h
  rcases mem_insert.mp h with e|e
  · have z : m+1=0 := congrArg Fin.val e
    omega
  · exact (Nat.lt_irrefl (m+1)) (mem_middle.mp e).2

private theorem whole (m : ℕ) : insert (topPoint m) (insert 0 (interiorSet m)) = univ := by
  ext x
  simp only [mem_insert,mem_middle,mem_univ,iff_true]
  by_cases h : x.val = m+1
  · exact Or.inl (Fin.ext h)
  by_cases z : x.val = 0
  · exact Or.inr (Or.inl (Fin.ext z))
  exact Or.inr (Or.inr (by omega))

private theorem min_extreme {m : ℕ} (R : Fin m → Fin m → Prop) :
    Extreme false (addBoundsRel R) 0 (interiorSet m) := by
  refine ⟨by simp [addBoundsRel],?_⟩
  intro x hx
  have pos := (mem_middle.mp hx).1
  simp [addBoundsRel,pos]

private theorem max_extreme {m : ℕ} (R : Fin m → Fin m → Prop) :
    Extreme true (addBoundsRel R) (topPoint m) (insert 0 (interiorSet m)) := by
  refine ⟨by simp [topPoint,addBoundsRel],?_⟩
  intro x hx
  have hlt : x.val < m+1 := by
    rcases mem_insert.mp hx with rfl | hx
    · simp
    · exact (mem_middle.mp hx).2
  simp [topPoint,addBoundsRel,hlt,Nat.ne_of_lt hlt]

/-- An ordinary directed deck sequence and the corresponding sequence after
adjoining both bounding events determine each other, for any card cutoff. -/
theorem sameDeck_addBounds_iff {m : ℕ} (R S : Fin m → Fin m → Prop)
    [DecidableRel R] [DecidableRel S] (k : ℕ) :
    (∀ j ≤ k, SameDeck (addBoundsRel R) (addBoundsRel S) j) ↔
    (∀ j ≤ k, SameDeck R S j) := by
  have h := (cancel_extreme (top_away m) (top_away m) (max_extreme R) (max_extreme S) k).trans
    (cancel_extreme (bottom_away m) (bottom_away m) (min_extreme R) (min_extreme S) k)
  simp only [whole,interiorSet,induced_map _ _ _ (middle_before R),
    induced_map _ _ _ (middle_before S)] at h
  simpa only [sameDeck_iff_induced] using h

noncomputable def middleIso {m : ℕ} (R : Fin m → Fin m → Prop) :
    R ≃r restrict (addBoundsRel R) (interiorSet m) := by
  let f (i : Fin m) : interiorSet m := ⟨middle m i,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩
  refine ⟨Equiv.ofBijective f ⟨fun a b h => (middle m).injective (congrArg Subtype.val h),?_⟩,
    fun {i j} => middle_before R i j⟩
  rintro ⟨x,hx⟩
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  exact ⟨i,rfl⟩

theorem middle_iff_neighbors {m : ℕ} (R : Fin m → Fin m → Prop) (x : Fin (m+2)) :
    x ∈ interiorSet m ↔ (∃ a, addBoundsRel R a x) ∧ (∃ b, addBoundsRel R x b) := by
  rw [mem_middle]
  constructor
  · rintro ⟨lo,hi⟩
    exact ⟨⟨0,Or.inl ⟨rfl,lo⟩⟩,⟨topPoint m,Or.inr (Or.inl ⟨hi,rfl⟩)⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    constructor
    · rcases ha with h|h|⟨_,h,_⟩ <;> omega
    · rcases hb with h|h|⟨h,_,_⟩ <;> omega

theorem cancel_bound_iso {m : ℕ} {R S : Fin m → Fin m → Prop}
    (e : addBoundsRel R ≃r addBoundsRel S) : Nonempty (R ≃r S) := by
  have preserves (x : Fin (m+2)) : x ∈ interiorSet m ↔ e x ∈ interiorSet m := by
    rw [middle_iff_neighbors R,middle_iff_neighbors S]
    constructor
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      exact ⟨⟨e a,e.map_rel_iff.mpr ha⟩,⟨e b,e.map_rel_iff.mpr hb⟩⟩
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      obtain ⟨i,rfl⟩ := e.surjective a
      obtain ⟨j,rfl⟩ := e.surjective b
      exact ⟨⟨i,e.map_rel_iff.mp ha⟩,⟨j,e.map_rel_iff.mp hb⟩⟩
  let f : restrict (addBoundsRel R) (interiorSet m) ≃r
      restrict (addBoundsRel S) (interiorSet m) :=
    ⟨e.toEquiv.subtypeEquiv preserves,fun {_ _} => e.map_rel_iff⟩
  exact ⟨((middleIso R).trans f).trans (middleIso S).symm⟩

theorem isoOrDual_addBounds_iff {m : ℕ} {R S : Fin m → Fin m → Prop} :
    IsoOrDual (addBoundsRel R) (addBoundsRel S) ↔ IsoOrDual R S := by
  refine ⟨?_,addBoundsRel_isoOrDual⟩
  intro h
  rcases h with h|h
  · obtain ⟨e⟩ := h
    exact Or.inl (cancel_bound_iso e)
  · obtain ⟨e⟩ := h
    exact Or.inr (cancel_bound_iso (e.trans (addBoundsRel_flip S).symm))

/-- Sizes of ordinary finite strict posets with equal directed k-decks
which are inequivalent even after reversing one order. -/
def OrdinarySizes (k : ℕ) : Set ℕ :=
  {m | k ≤ m ∧ ∃ (P Q : CausalSet (Fin m)) (_ : DecidableRel P.before)
    (_ : DecidableRel Q.before), SameDeck P.before Q.before k ∧ ¬IsoOrDual P.before Q.before}

theorem remove_bounds {n m k : ℕ} (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (size : n = m+2)
    (decks : ∀ j ≤ k, SameDeck A.before B.before j) :
    ∃ (P Q : CausalSet (Fin m)) (_ : DecidableRel P.before) (_ : DecidableRel Q.before),
      Nonempty (A.before ≃r addBoundsRel P.before) ∧
      Nonempty (B.before ≃r addBoundsRel Q.before) ∧
      ∀ j ≤ k, SameDeck P.before Q.before j := by
  classical
  obtain ⟨R,incR,trR,⟨a⟩⟩ := BoundedCausalSet.exists_iso_addBounds
    (m:=m) ((Fintype.card_fin _).trans size) A
  obtain ⟨S,incS,trS,⟨b⟩⟩ := BoundedCausalSet.exists_iso_addBounds
    (m:=m) ((Fintype.card_fin _).trans size) B
  let P : CausalSet (Fin m) := ⟨R,fun i h => (lt_irrefl i) (incR i i h),
    fun u v => trR _ _ _ u v,fun _ _ => Set.toFinite _⟩
  let Q : CausalSet (Fin m) := ⟨S,fun i h => (lt_irrefl i) (incS i i h),
    fun u v => trS _ _ _ u v,fun _ _ => Set.toFinite _⟩
  refine ⟨P,Q,Classical.decRel _,Classical.decRel _,⟨a⟩,⟨b⟩,?_⟩
  apply (sameDeck_addBounds_iff R S k).mp
  intro j hj
  exact sameDeck_of_induced (((induced_iso a j).symm.trans
    (induced_of_sameDeck (decks j hj))).trans (induced_iso b j))

theorem ordinary_of_causal {k m : ℕ} (h : m+2 ∈ CollisionSizes k) : m ∈ OrdinarySizes k := by
  have lower := collisionSizes_ge_k_add_three k (m+2) h
  obtain ⟨A,B,da,db,_,decks,neq⟩ := h
  obtain ⟨P,Q,dp,dq,⟨a⟩,⟨b⟩,deck⟩ :=
    remove_bounds (k:=k) A B rfl (fun j hj => decks ⟨j,by omega⟩)
  refine ⟨by omega,P,Q,dp,dq,deck k (le_refl _),?_⟩
  intro e
  exact neq (IsoOrDual.trans (IsoOrDual.trans (Or.inl ⟨a⟩)
    (addBoundsRel_isoOrDual e)) (Or.inl ⟨b.symm⟩))

theorem ordinary_lower_bound (k : ℕ) :
    sInf (OrdinarySizes k) + 2 ≤ sInf (CollisionSizes k) := by
  have ne : (CollisionSizes k).Nonempty := by
    by_cases hk : 3 ≤ k
    · exact ⟨_,connected_five_invariant_causal_deck_linear_bounds.2.2.2.1 k hk⟩
    · obtain ⟨A,B,da,db,f,d,e,_⟩ :=
        (connected_five_invariant_causal_deck_linear_bounds.2.1 k (by omega)).1
      exact ⟨8,A,B,da,db,f,d,e⟩
  let n := sInf (CollisionSizes k)
  have mem : n ∈ CollisionSizes k := Nat.sInf_mem ne
  have lo := collisionSizes_ge_k_add_three k n mem
  have eq : (n-2)+2 = n := by omega
  have small := ordinary_of_causal (m:=n-2) (k:=k) (by rwa [eq])
  have bound := Nat.sInf_le small
  change sInf (OrdinarySizes k) + 2 ≤ n
  omega

#print axioms sameDeck_addBounds_iff
#print axioms isoOrDual_addBounds_iff
#print axioms remove_bounds
#print axioms ordinary_of_causal
#print axioms ordinary_lower_bound

end DeckLocal.Deletion
