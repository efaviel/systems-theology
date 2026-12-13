import DeckLocal.DeletionKelly
import DeckAll.Ordinary

/-! The ordinary vertex-deletion deck matches omitted vertices and the
surviving posets. At the causal lower endpoint the interiors give exactly
this ordinary reconstruction obstruction. -/

namespace DeckLocal.Deletion

open Finset
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open DDF.Explorations.ThreeProblems.DeckAll.Ordinary

private theorem on_subtype {α : Type} {β : Type*} (S : Finset α) (f : α → β) :
    (univ : Finset S).val.map (fun x => f x.val) = S.val.map f := by
  rw [univ_eq_attach,attach_val]
  exact Multiset.attach_map_val' _ _

theorem induced_of_matching {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    {S : Finset α} {T : Finset β} {j : ℕ} (E : S.powersetCard j ≃ T.powersetCard j)
    (hE : ∀ a, Nonempty (restrict r a.val ≃r restrict s (E a).val)) :
    induced r S j = induced s T j := by
  let p (a : Finset α) := shape (restrict r a)
  let q (b : Finset β) := shape (restrict s b)
  calc
    _ = (univ : Finset (S.powersetCard j)).val.map (fun a => p a.val) :=
      (on_subtype _ p).symm
    _ = ((univ : Finset (S.powersetCard j)).map E.toEmbedding).val.map (fun b => q b.val) := by
      rw [map_val,Multiset.map_map]
      exact Multiset.map_congr rfl fun a _ => shape_eq_iff.mpr (hE a)
    _ = _ := by rw [map_univ_equiv]; exact on_subtype _ q

private abbrev cards (n : ℕ) := (univ : Finset (Fin (n+1))).powersetCard n

private def eraseCard {n : ℕ} (z : Fin (n+1)) : cards n :=
  ⟨univ.erase z,mem_powersetCard_univ.mpr (by simp)⟩

private noncomputable def eraseIndex (n : ℕ) : Fin (n+1) ≃ cards n :=
  Equiv.ofBijective eraseCard ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro x y e
    exact (erase_inj (univ : Finset (Fin (n+1))) (mem_univ x)).mp (congrArg Subtype.val e),
    by simp [cards,Nat.choose_succ_self_right]⟩)

theorem deletionDeck_iff {n : ℕ} (P Q : CausalSet (Fin (n+1)))
    [DecidableRel P.before] [DecidableRel Q.before] :
    SameDeck P.before Q.before n ↔ SameDeletionDeck P Q := by
  classical
  let D := eraseIndex n
  have erase (z : Fin (n+1)) : (D z).val = univ.erase z := rfl
  constructor
  · intro h
    obtain ⟨E,hE⟩ := matching (induced_of_sameDeck h)
    let d := D.trans (E.trans D.symm)
    refine ⟨d,fun z => ?_⟩
    have image : (E (D z)).val = univ.erase (d z) := by
      rw [← erase]
      simp [d]
    have old := hE (D z)
    rw [erase,image] at old
    obtain ⟨b⟩ := old
    let e := b.toEquiv.extendSubtype
    have removed := b.toEquiv.extendSubtype_not_mem z (notMem_erase z univ)
    have ez : e z = d z := by simpa [e] using removed
    refine ⟨e,ez,?_⟩
    intro x y hx hy
    have hx' : x ∈ (univ : Finset (Fin (n+1))).erase z := by simpa using hx
    have hy' : y ∈ (univ : Finset (Fin (n+1))).erase z := by simpa using hy
    rw [show e x = (b ⟨x,hx'⟩).val from b.toEquiv.extendSubtype_apply_of_mem _ hx',
      show e y = (b ⟨y,hy'⟩).val from b.toEquiv.extendSubtype_apply_of_mem _ hy']
    exact (b.map_rel_iff (a:=⟨x,hx'⟩) (b:=⟨y,hy'⟩)).symm
  · rintro ⟨d,loc⟩
    let E := D.symm.trans (d.trans D)
    apply sameDeck_of_induced
    apply induced_of_matching E
    intro U
    obtain ⟨z,rfl⟩ := D.surjective U
    have image : (E (D z)).val = univ.erase (d z) := by simp [E,erase]
    rw [erase,image]
    obtain ⟨e,he,hr⟩ := loc z
    have good (x : Fin (n+1)) : x ∈ (univ : Finset _).erase z ↔
        e x ∈ (univ : Finset _).erase (d z) := by simp [← he]
    refine ⟨⟨e.subtypeEquiv good,?_⟩⟩
    intro x y
    exact (hr x.val y.val (mem_erase.mp x.property).1 (mem_erase.mp y.property).1).symm

/-- A causal collision with exactly k+3 events yields nondual ordinary
vertex-deletion mates on k+1 points. -/
theorem endpoint_requires_deletion_mates {k : ℕ} (h : k+3 ∈ CollisionSizes k) :
    ∃ P Q : CausalSet (Fin (k+1)), SameDeletionDeck P Q ∧ ¬IsoOrDual P.before Q.before := by
  obtain ⟨_,P,Q,dp,dq,deck,ne⟩ := ordinary_of_causal (m:=k+1) h
  exact ⟨P,Q,(deletionDeck_iff P Q).mp deck,ne⟩

theorem improved_lower_of_reconstruction {k : ℕ}
    (rec : ∀ P Q : CausalSet (Fin (k+1)), SameDeletionDeck P Q → IsoOrDual P.before Q.before) :
    k+4 ≤ sInf (CollisionSizes k) ∧ k+4 ≤ sInf (ConnectedCollisionSizes k) := by
  have ne : (CollisionSizes k).Nonempty := by
    by_cases hk : 3 ≤ k
    · exact ⟨_,connected_five_invariant_causal_deck_linear_bounds.2.2.2.1 k hk⟩
    · obtain ⟨A,B,da,db,f,d,e,_⟩ :=
        (connected_five_invariant_causal_deck_linear_bounds.2.1 k (by omega)).1
      exact ⟨8,A,B,da,db,f,d,e⟩
  have mem := Nat.sInf_mem ne
  have lower := collisionSizes_ge_k_add_three k _ mem
  have excluded : k+3 ∉ CollisionSizes k := by
    intro h
    obtain ⟨P,Q,d,n⟩ := endpoint_requires_deletion_mates h
    exact n (rec P Q d)
  have first : k+4 ≤ sInf (CollisionSizes k) := by
    by_contra! ht
    exact excluded ((show sInf (CollisionSizes k) = k+3 by omega) ▸ mem)
  exact ⟨first,first.trans (connected_five_invariant_causal_deck_linear_bounds.1 k).2.1⟩

#print axioms deletionDeck_iff
#print axioms endpoint_requires_deletion_mates
#print axioms improved_lower_of_reconstruction

end DeckLocal.Deletion
