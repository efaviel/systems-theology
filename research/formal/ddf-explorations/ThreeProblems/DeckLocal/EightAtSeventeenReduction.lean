import DeckLocal.EightAtSeventeenModel
import DeckLocal.EightAtSeventeenUniverse
import DeckLocal.ComponentsBound

namespace DeckLocal.EightAtSeventeen

open Relation Evidence DeckLocal.RigidCore DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical

private theorem free_image {A B : Type*} {r : A → A → Prop} {s : B → B → Prop} (e : r ≃r s)
    (free : TwinFree r) : TwinFree s := by
  intro x y obs
  apply e.symm.injective
  apply free
  funext z
  have atPoint (v : B) : profile r (e.symm v) z = profile s v (e z) := by
    simpa only [e.apply_symm_apply] using (profile_of_copy e (fun _ _ => e.map_rel_iff) (e.symm v) z).symm
  exact (atPoint x).trans ((congrFun obs _).trans (atPoint y).symm)

private theorem connected_image {A B : Type} {r : A → A → Prop} {s : B → B → Prop} (c : A → B)
    (sur : Function.Surjective c) (pull : ∀ x y, r x y → s (c x) (c y)) (conn : Connected r) :
    Connected s := by
  refine ⟨conn.1.map c,?_⟩
  have walk {x y} (h : EqvGen r x y) : EqvGen s (c x) (c y) := by
    induction h with
    | rel i j h => exact .rel _ _ (pull i j h)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ lh rh => exact .trans _ _ _ lh rh
  intro i j
  obtain ⟨x,rfl⟩ := sur i
  obtain ⟨y,rfl⟩ := sur j
  exact walk (conn.2 x y)

def ConnectedEight : Prop :=
  ∀ {r s : Fin 15 → Fin 15 → Prop} [DecidableRel r] [DecidableRel s],
  SameDeck r s 9 → (∀ x, ¬r x x) → (∀ x y z, r x y → r y z → r x z) →
  Connected r → Fintype.card (Classes r) = 8 → Nonempty (r ≃r s)

theorem reduce_catalogue
    (discharge : ∀ i : Fin 16999, TwinFree (Rel (FiveRows.get8 i.val)) →
      Connected (Rel (FiveRows.get8 i.val)) → Reconstructs i.val) : ConnectedEight := by
  classical
  intro r s _ _ deck irr trans conn eight
  let e : Classes r ≃ V := Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using eight)
  let H := fun i j : V => quotientRel r (e.symm i) (e.symm j)
  let ren : quotientRel r ≃r H :=
    ⟨e,@fun x y => by simp only [H,e.symm_apply_apply]⟩
  obtain ⟨i,⟨q⟩⟩ := FiveCover.cover8 H (fun x => irr (representative r (e.symm x)))
    (fun x y z => trans (representative r (e.symm x)) (representative r (e.symm y)) (representative r (e.symm z)))
  let f := ren.trans q
  let cr := f.toEquiv ∘ classOf r
  have onto : Function.Surjective cr := f.surjective.comp (class_onto r)
  have pull (x y : Fin 15) : r x y ↔ Rel (FiveRows.get8 i.val) (cr x) (cr y) :=
    (quotient_pull r x y).symm.trans f.map_rel_iff.symm
  have free := free_image f (quotient_twinFree r)
  have connected := connected_image cr onto (fun x y => (pull x y).mp) conn
  exact discharge i free connected deck free cr onto pull

private theorem interior_walk {n : ℕ} (P : BoundedCausalSet (Fin n)) (conn : InteriorConnected P) :
    Connected (inner P) := by
  obtain ⟨⟨u,hu⟩,conn⟩ := conn
  refine ⟨⟨u,hu⟩,?_⟩
  have lift {x y : Fin n} (hx : IsInterior P x) (p : ReflTransGen (interiorAdj P) x y) :
      ∃ hy : IsInterior P y, EqvGen (inner P) ⟨x,hx⟩ ⟨y,hy⟩ := by
    induction p with
    | refl => exact ⟨hx,.refl _⟩
    | tail p h ih =>
      obtain ⟨hy,path⟩ := ih
      refine ⟨h.2.1,.trans _ _ _ path ?_⟩
      rcases h.2.2 with lr|rl
      · exact .rel _ _ lr
      · exact .symm _ _ (.rel _ _ rl)
  intro x y
  exact (lift x.property (conn x.val y.val x.property y.property)).choose_spec

theorem reduce_bounds (result : ConnectedEight) (A B : BoundedCausalSet (Fin 17))
    [DecidableRel A.before] [DecidableRel B.before] (deck : SameDeck A.before B.before 9)
    (connected : InteriorConnected A) (eight : Fintype.card (Classes (inner A)) = 8) :
    Nonempty (A.before ≃r B.before) := by
  classical
  obtain ⟨P,Q,dP,dQ,⟨a⟩,⟨b⟩,ds⟩ := Deletion.remove_bounds (m := 15) A B rfl
    (fun _ hj => DeckLocal.sameDeck_down deck (by decide) hj)
  let f := innerIso A a
  let cr := classOf (inner A) ∘ f.toEquiv.symm
  have sur : Function.Surjective cr := (class_onto (inner A)).comp f.symm.surjective
  have pr (x y : Fin 15) : P.before x y ↔ quotientRel (inner A) (cr x) (cr y) :=
    f.symm.map_rel_iff.symm.trans (quotient_pull (inner A) _ _).symm
  have card := Fintype.card_congr (quotient_model (quotient_twinFree _) cr sur pr).toEquiv
  obtain ⟨e⟩ := result (ds 9 le_rfl) P.irrefl (fun _ _ _ => P.trans)
    (connected_iso f (interior_walk A connected)) (card.trans eight)
  exact ⟨a.trans ((addBoundsRel_congr e).trans b.symm)⟩

#print axioms reduce_catalogue
#print axioms reduce_bounds

end DeckLocal.EightAtSeventeen
