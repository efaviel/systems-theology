import DeckLocal.DeletionEndpoint
import DeckLocal.DeletionSingle

/-! One asymmetric extension turns even dual ordinary reconstruction mates
into a connected causal collision. -/

namespace DeckLocal.Deletion

open Finset Relation
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open DDF.Explorations.ThreeProblems.DeckAll.Ordinary
open scoped Classical

private def Greatest {A : Type} (r : A → A → Prop) (x : A) : Prop := ∀ y, y≠x → r y x

private theorem greatest_iff {n : ℕ} (P : CausalSet (Fin n)) [DecidableRel P.before] (x : Fin n) :
    Greatest P.before x ↔ inDeg P.before x=n-1 := by
  classical
  let V := univ.filter (fun y => P.before y x)
  let U := (univ : Finset (Fin n)).erase x
  have sub : V ⊆ U := by
    intro y hy
    exact mem_erase.mpr ⟨fun eq => P.irrefl x (eq ▸ (mem_filter.mp hy).2),mem_univ _⟩
  have card : U.card=n-1 := by simp [U]
  change _ ↔ V.card=n-1
  constructor
  · intro top
    have ex := Subset.antisymm sub (fun y hy => mem_filter.mpr ⟨mem_univ _,top y (mem_erase.mp hy).1⟩)
    rw [ex,card]
  · intro size y ne
    have ex := eq_of_subset_of_card_le sub (card.trans size.symm).le
    have hy : y∈V := ex ▸ (mem_erase.mpr ⟨ne,mem_univ _⟩ : y∈U)
    exact (mem_filter.mp hy).2

private theorem greatest_cut {A : Type} (P : CausalSet A) {x : A} (h : Greatest P.before x) :
    Components.matchesCut False True P.before {x} := by
  intro z hz y hy
  have zx : z=x := hz
  subst z
  have edge := h y hy
  exact ⟨iff_false_intro (P.asymm edge),iff_true_intro edge⟩

private noncomputable def singletonIso {A B : Type} (P : CausalSet A) (Q : CausalSet B) (x : A) (y : B) :
    Components.restrict P.before {x} ≃r Components.restrict Q.before {y} where
  toEquiv := {
    toFun := fun _ => ⟨y,rfl⟩
    invFun := fun _ => ⟨x,rfl⟩
    left_inv := fun a => Subtype.ext a.property.symm
    right_inv := fun b => Subtype.ext b.property.symm }
  map_rel_iff' := by
    intro a b
    have ab : a=b := Subtype.ext (a.property.trans b.property.symm)
    subst b
    exact iff_of_false (Q.irrefl y) (P.irrefl a.val)

/-- Nonisomorphic ordinary deletion mates have no greatest point. -/
theorem deletion_mate_no_greatest {k : ℕ} (hk : 3 ≤ k) (P Q : CausalSet (Fin (k+1)))
    [DecidableRel P.before] [DecidableRel Q.before] (mate : SameDeletionDeck P Q)
    (ne : ¬Nonempty (P.before ≃r Q.before)) (y : Fin (k+1)) : ¬Greatest Q.before y := by
  intro greatest
  have profile := degreeProfile_of_deletion P Q mate (by simp only [Fintype.card_fin]; omega)
  obtain ⟨f,labels⟩ := Separation.degree_alignment P.before Q.before profile
  obtain ⟨x,rfl⟩ := f.surjective y
  have sourceTop := (greatest_iff P x).mpr ((labels x).2.symm.trans ((greatest_iff Q _).mp greatest))
  apply ne
  apply Components.iso_with_shared_factor ((deletionDeck_iff P Q).mpr mate) (by omega)
    (greatest_cut P sourceTop) (greatest_cut Q greatest) (singletonIso P Q x (f x))
  simp [Set.ncard_compl]

private theorem cancel_lower {m : ℕ} {r s : Fin m → Fin m → Prop}
    (e : lowerRaw r ≃r lowerRaw s) : Nonempty (r ≃r s) := by
  have old (i : Fin m) : (e (.inr i)).isRight := by
    cases he : e (.inr i) with
    | inr => rfl
    | inl u =>
      have edge := e.map_rel_iff.mpr (show lowerRaw r (.inl ()) (.inr i) from trivial)
      rw [he] at edge
      cases base : e (.inl ()) <;> rw [base] at edge <;> exact False.elim edge
  let f (i : Fin m) := (e (.inr i)).getRight (old i)
  have at_right (i : Fin m) : e (.inr i)=.inr (f i) := Sum.eq_right_iff_getRight_eq.mpr ⟨_,rfl⟩
  have fi : Function.Injective f := by
    intro i j eq
    exact Sum.inr.inj (e.injective ((at_right i).trans ((congrArg Sum.inr eq).trans (at_right j).symm)))
  refine ⟨⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi),?_⟩⟩
  intro i j
  have z := e.map_rel_iff (a:=Sum.inr i) (b:=Sum.inr j)
  rw [at_right,at_right] at z
  exact z

private theorem no_lower_reversal {k : ℕ} {r s : Fin (k+1) → Fin (k+1) → Prop}
    (noGreat : ∀ x,¬Greatest s x) (e : lowerRaw r ≃r flipRel (lowerRaw s)) : False := by
  let low : Unit ⊕ Fin (k+1) := .inl ()
  have target (z) (hz : z≠e low) : lowerRaw s z (e low) := by
    obtain ⟨w,rfl⟩ := e.surjective z
    apply e.map_rel_iff.mpr
    rcases w with u|i
    · exact (hz rfl).elim
    · trivial
  cases hi : e low with
  | inl u =>
    have ne : Sum.inr (0 : Fin (k+1))≠e low := by rw [hi]; simp
    have impossible := target _ ne
    rw [hi] at impossible
    exact impossible
  | inr i =>
    apply noGreat i
    intro j ne
    have neq : Sum.inr j≠e low := by rw [hi]; simpa
    have edge := target _ neq
    rwa [hi] at edge

private theorem has_lower_connection {m : ℕ} (P : CausalSet (Fin m)) :
    Components.Connected (lower P).before := by
  apply Components.connected_iso (lowerIso P).symm
  let low : Unit ⊕ Fin m := .inl ()
  have star (z) : EqvGen (lowerRaw P.before) low z := by
    rcases z with a|i
    · exact .refl _
    · exact .rel _ _ trivial
  exact ⟨⟨low⟩,fun z w => .trans _ _ _ (.symm _ _ (star z)) (star w)⟩

/-- A nonisomorphic vertex pair suffices here even if the two orders are
mutual time reversals. One fresh interior minimum removes that ambiguity. -/
theorem connected_next_of_deletion_mates {k : ℕ} (hk : 3 ≤ k) (P Q : CausalSet (Fin (k+1)))
    (mate : SameDeletionDeck P Q) (ne : ¬Nonempty (P.before ≃r Q.before)) :
    k+4∈ConnectedCollisionSizes k := by
  classical
  have raw := (deletionDeck_iff P Q).mpr mate
  have prof := degreeProfile_of_deletion P Q mate (by simp only [Fintype.card_fin]; omega)
  have ints := intervalAbundance_of_deletion P Q mate (by simp only [Fintype.card_fin]; omega)
  obtain ⟨five,ds⟩ := capped_full_data hk (lower P) (lower Q) (lower_decks raw (by omega))
    (lower_homogeneous (homogeneousCounts_of_vertex_deck (by omega) P Q raw))
    (lower_degree prof) (lower_intervals prof ints)
  have connected (R : CausalSet (Fin (k+1))) : InteriorConnected (capped (lower R)) :=
    Components.interiorConnected_of_inner _ (Components.connected_iso
      (Components.innerIso _ (RelIso.refl (capped (lower R)).before)).symm (has_lower_connection R))
  refine ⟨capped (lower P),capped (lower Q),inferInstance,inferInstance,five,fun j => ds j (by omega),
    ?_,connected P,connected Q⟩
  intro di
  rcases isoOrDual_addBounds_iff.mp di with hi|hi
  · obtain ⟨e⟩ := hi
    exact ne (cancel_lower ((lowerIso P).symm.trans (e.trans (lowerIso Q))))
  · obtain ⟨e⟩ := hi
    exact no_lower_reversal (deletion_mate_no_greatest hk P Q mate ne)
      ((lowerIso P).symm.trans (e.trans (relIsoFlip (lowerIso Q))))

/-- A uniform gap of five for the connected minimum would settle ordinary
vertex reconstruction of all finite strict orders, including the dual case. -/
theorem ordinary_reconstruction_of_gap_five {k : ℕ} (hk : 3 ≤ k)
    (gap : k+5 ≤ sInf (ConnectedCollisionSizes k)) (P Q : CausalSet (Fin (k+1)))
    (mate : SameDeletionDeck P Q) : Nonempty (P.before ≃r Q.before) := by
  by_contra ne
  have upper := Nat.sInf_le (connected_next_of_deletion_mates hk P Q mate ne)
  omega

#print axioms connected_next_of_deletion_mates
#print axioms ordinary_reconstruction_of_gap_five

end DeckLocal.Deletion
