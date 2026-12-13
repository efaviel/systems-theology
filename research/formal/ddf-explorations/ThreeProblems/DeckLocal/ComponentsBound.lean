import DeckLocal.ComponentsDeck
import DeckLocal.DeletionBounds

/-! Intrinsic connected-component reconstruction inside arbitrary bounded causal sets. -/

namespace DeckLocal.Components

open Relation
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical

variable {A : Type}

abbrev inner (P : BoundedCausalSet A) :=
  restrict P.before {x | IsInterior P x}

private theorem between_iff (P : BoundedCausalSet A) (x : A) :
    IsInterior P x ↔ (∃ a, P.before a x) ∧ ∃ b, P.before x b := by
  constructor
  · intro h
    exact ⟨⟨P.bot,P.bot_before x h.1⟩,⟨P.top,P.before_top x h.2⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    constructor
    · rintro rfl
      by_cases eq : a=P.bot
      · exact P.irrefl P.bot (eq ▸ ha)
      · exact P.asymm ha (P.bot_before a eq)
    · rintro rfl
      by_cases eq : b=P.top
      · exact P.irrefl P.top (eq ▸ hb)
      · exact P.asymm hb (P.before_top b eq)

noncomputable def innerIso {m : ℕ} (P : BoundedCausalSet A) {r : Fin m → Fin m → Prop}
    (e : P.before ≃r addBoundsRel r) : inner P ≃r r := by
  have mem (x : A) : IsInterior P x ↔ e x∈Deletion.interiorSet m := by
    rw [between_iff,Deletion.middle_iff_neighbors r]
    constructor
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      exact ⟨⟨e a,e.map_rel_iff.mpr ha⟩,⟨e b,e.map_rel_iff.mpr hb⟩⟩
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      obtain ⟨i,rfl⟩ := e.surjective a
      obtain ⟨j,rfl⟩ := e.surjective b
      exact ⟨⟨i,e.map_rel_iff.mp ha⟩,⟨j,e.map_rel_iff.mp hb⟩⟩
  let f : inner P ≃r Deletion.restrict (addBoundsRel r) (Deletion.interiorSet m) :=
    ⟨e.toEquiv.subtypeEquiv mem,fun {_ _} => e.map_rel_iff⟩
  exact f.trans (Deletion.middleIso r).symm

theorem interiorConnected_of_inner (P : BoundedCausalSet A) (c : Connected (inner P)) :
    InteriorConnected P := by
  obtain ⟨v⟩ := c.1
  refine ⟨⟨v.val,v.property⟩,?_⟩
  have walk {a b : {x | IsInterior P x}} (h : EqvGen (inner P) a b) :
      ReflTransGen (interiorAdj P) a.val b.val ∧ ReflTransGen (interiorAdj P) b.val a.val := by
    induction h with
    | rel x y edge => exact ⟨.single ⟨x.property,y.property,.inl edge⟩,
        .single ⟨y.property,x.property,.inr edge⟩⟩
    | refl => exact ⟨.refl,.refl⟩
    | symm _ _ _ ih => exact ⟨ih.2,ih.1⟩
    | trans _ _ _ _ _ hp hq => exact ⟨hp.1.trans hq.1,hq.2.trans hp.2⟩
  intro x y hx hy
  exact (walk (c.2 ⟨x,hx⟩ ⟨y,hy⟩)).1

/-- The hypothesis concerns the actual interior of A. Its arbitrary competitor B
need not come with a decomposition or with degree information. -/
theorem reconstruct_bounded {n m k : ℕ} (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (size : n=m+2) (cap : k ≤ m) (half : m<2*k)
    (deck : SameDeck A.before B.before k)
    (bound : ∀ S, IsComponent (inner A) S → S.ncard ≤ k) : Nonempty (A.before ≃r B.before) := by
  classical
  obtain ⟨P,Q,dP,dQ,⟨a⟩,⟨b⟩,ds⟩ := Deletion.remove_bounds A B size
    (fun _ hj => DeckLocal.sameDeck_down deck (by omega) hj)
  let f := innerIso A a
  let g := innerIso B b
  have h := counts_congr f.symm g.symm (counts_of_raw_deck (ds k (le_refl _)) cap)
  have ca := (Nat.card_congr f.toEquiv).trans (Nat.card_fin m)
  have cb := (Nat.card_congr g.toEquiv).trans (Nat.card_fin m)
  obtain ⟨e⟩ := reconstruct_half h (ca.trans cb.symm) (ca.trans_lt half) bound
  exact ⟨a.trans ((addBoundsRel_congr (f.symm.trans (e.trans g))).trans b.symm)⟩

theorem nine_bounded {n : ℕ} (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (size : n=16 ∨ n=17)
    (deck : SameDeck A.before B.before 9)
    (bound : ∀ S, IsComponent (inner A) S → S.ncard ≤ 9) : Nonempty (A.before ≃r B.before) :=
  reconstruct_bounded (m:=n-2) A B (by omega) (by omega) (by omega) deck bound

/-- Every candidate below the twice-card threshold has a component larger
than the card budget on each side. The statement uses the actual interior. -/
theorem large_components_necessary {n m k : ℕ} (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (size : n=m+2) (cap : k ≤ m) (half : m<2*k)
    (deck : SameDeck A.before B.before k) (ne : ¬Nonempty (A.before ≃r B.before)) :
    (∃ S, IsComponent (inner A) S ∧ k<S.ncard) ∧ (∃ T, IsComponent (inner B) T ∧ k<T.ncard) := by
  classical
  constructor
  · by_contra! no
    exact ne (reconstruct_bounded A B size cap half deck no)
  · by_contra! no
    have reverse := Deletion.sameDeck_of_induced (Deletion.induced_of_sameDeck deck).symm
    obtain ⟨e⟩ := reconstruct_bounded B A size cap half reverse no
    exact ne ⟨e.symm⟩

private theorem univ_connected {r : A → A → Prop} (h : Connected (restrict r Set.univ)) : Connected r :=
  connected_iso (show restrict r Set.univ ≃r r from ⟨Equiv.Set.univ A,Iff.rfl⟩) h

/-- A disconnected finite relation of order k+1 is reconstructed from its
ordinary vertex deck. This holds for arbitrary directed binary relations. -/
theorem vertex_mate_connected {k : ℕ} {r s : Fin (k+1) → Fin (k+1) → Prop}
    [DecidableRel r] [DecidableRel s] (hk : 2 ≤ k) (deck : SameDeck r s k)
    (different : ¬Nonempty (r ≃r s)) : Connected r ∧ Connected s := by
  classical
  have counts := counts_of_raw_deck deck (by omega)
  have one (a b : Fin (k+1) → Fin (k+1) → Prop) (h : CountsThrough k a b)
      (ne : ¬Nonempty (a ≃r b)) : Connected a := by
    by_contra disconnected
    apply ne (reconstruct_half h rfl (by simp only [Nat.card_fin]; omega) ?_)
    intro S comp
    have proper : S ≠ Set.univ := by
      rintro rfl
      exact disconnected (univ_connected comp.1)
    have lt := Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr proper)
    simp only [Set.ncard_univ,Nat.card_fin] at lt
    omega
  exact ⟨one r s counts different,one s r (fun I _ p hp => (counts I p hp).symm)
    (fun ⟨e⟩ => different ⟨e.symm⟩)⟩

/-- At the universal lower endpoint the connected and unrestricted
collision conditions agree at the level of the actual witnesses. -/
theorem endpoint_connected {k : ℕ} (hk : 2 ≤ k) (h : k+3∈CollisionSizes k) :
    k+3∈ConnectedCollisionSizes k := by
  obtain ⟨A,B,da,db,f,d,ne⟩ := h
  obtain ⟨P,Q,dP,dQ,⟨a⟩,⟨b⟩,ds⟩ := Deletion.remove_bounds (m:=k+1) (k:=k) A B (by omega)
    (fun j hj => d ⟨j,by omega⟩)
  have nq : ¬Nonempty (P.before ≃r Q.before) :=
    fun ⟨e⟩ => ne (.inl ⟨a.trans ((addBoundsRel_congr e).trans b.symm)⟩)
  obtain ⟨cp,cq⟩ := vertex_mate_connected hk (ds k (le_refl _)) nq
  exact ⟨A,B,da,db,f,d,ne,interiorConnected_of_inner A (connected_iso (innerIso A a).symm cp),
    interiorConnected_of_inner B (connected_iso (innerIso B b).symm cq)⟩

#print axioms nine_bounded
#print axioms vertex_mate_connected
#print axioms endpoint_connected

end DeckLocal.Components
