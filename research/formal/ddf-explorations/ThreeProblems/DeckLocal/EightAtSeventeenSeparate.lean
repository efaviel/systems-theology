import DeckLocal.EightAtSeventeenSeparateTwo
import DeckLocal.EightAtSeventeenSeparateMatching
import DeckLocal.EightAtSeventeenSeparateGeometry
import DeckLocal.EightAtSeventeenSeparateSizes
import DeckLocal.EightAtSeventeen

/-! Reconstruction of an arbitrary eight-class fifteen-point source, including
its disconnected quotients, and the corresponding bounded seventeen-event order. -/

namespace DeckLocal.EightAtSeventeen.Separate

open Finset DeckLocal.RigidCore DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

theorem disconnected_eight {n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) (budget : 9 ≤ n) (irr : ∀ x, ¬r x x)
    (tr : ∀{x y z}, r x y → r y z → r x z) (apart : ¬ Connected r)
    (eight : Fintype.card (Classes r)=8) : Nonempty (r ≃r s) := by
  classical
  let I := Classes r
  let H := quotientRel r
  let c := classOf r
  have onto := class_onto r
  have pull (x y) : r x y ↔ H (c x) (c y) := (quotient_pull r x y).symm
  have free : TwinFree H := quotient_twinFree r
  have hi (x : I) : ¬H x x := irr (representative r x)
  have ht {x y z : I} (a : H x y) (b : H y z) : H x z := tr a b
  by_cases near : ∀x : I, ∃ y, H x y ∨ H y x
  · have enough : 2 ≤ Fintype.card (ComponentId H) := by
      by_contra! small
      have non := Fintype.card_pos_iff.mp (show 0<Fintype.card I by change 0<Fintype.card (Classes r); omega)
      exact apart (connected_blowup c onto pull (quotient_connected non (by omega)) near)
    by_cases two : Fintype.card (ComponentId H)=2
    · obtain ⟨L,cut,lc,rc⟩ := two_quotient_blocks two
      exact two_quotient_components deck budget irr tr free c onto pull eight cut lc rc
    · have sum := (total_size (H:=H)).trans eight
      rcases sizes_of_eight blockSize sum (size_two_of_incident hi near) (by omega) with some|matching
      · obtain ⟨q,small,unique⟩ := some
        exact unique_small_recovers deck budget irr tr free c onto pull eight.le hi ht q small unique
      · exact matching_blocks deck budget c onto pull hi ht matching.1 matching.2
  · push Not at near
    obtain ⟨x,zero⟩ := near
    exact isolated_recovers deck budget irr tr free c onto pull eight.le x zero

theorem fifteen_eight {r s : Fin 15 → Fin 15 → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) (irr : ∀ x, ¬ r x x) (tr : ∀ {x y z}, r x y → r y z → r x z)
    (eight : Fintype.card (Classes r)=8) : Nonempty (r ≃r s) := by
  classical
  by_cases connected : Connected r
  · exact connected_eight deck irr (fun _ _ _ => tr) connected eight
  · exact disconnected_eight deck (by decide) irr tr connected eight

theorem fifteen_at_most_eight {r s : Fin 15 → Fin 15 → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) (irr : ∀ x, ¬ r x x) (tr : ∀ {x y z}, r x y → r y z → r x z)
    (small : Fintype.card (Classes r) ≤ 8) : Nonempty (r ≃r s) := by
  by_cases eq : Fintype.card (Classes r)=8
  · exact fifteen_eight deck irr tr eq
  · exact seven_class_nine deck (by decide) irr tr (by omega)

theorem bounded_seventeen_at_most_eight (A B : BoundedCausalSet (Fin 17))
    [DecidableRel A.before] [DecidableRel B.before] (deck : SameDeck A.before B.before 9)
    (small : Fintype.card (Classes (inner A)) ≤ 8) : Nonempty (A.before ≃r B.before) := by
  classical
  obtain ⟨P,Q,dP,dQ,⟨a⟩,⟨b⟩,ds⟩ := Deletion.remove_bounds (m := 15) A B rfl
    (fun _ hj => DeckLocal.sameDeck_down deck (by decide) hj)
  let f := innerIso A a
  let cr := classOf (inner A) ∘ f.toEquiv.symm
  have sur : Function.Surjective cr := (class_onto (inner A)).comp f.symm.surjective
  have pr (x y : Fin 15) : P.before x y ↔ quotientRel (inner A) (cr x) (cr y) :=
    f.symm.map_rel_iff.symm.trans (quotient_pull (inner A) _ _).symm
  have card := Fintype.card_congr (quotient_model (quotient_twinFree _) cr sur pr).toEquiv
  obtain ⟨e⟩ := fifteen_at_most_eight (ds 9 le_rfl) P.irrefl (@fun _ _ _ => P.trans) (card.le.trans small)
  exact ⟨a.trans ((addBoundsRel_congr e).trans b.symm)⟩

theorem nine_classes_of_nonisomorphism (A B : BoundedCausalSet (Fin 17))
    [DecidableRel A.before] [DecidableRel B.before] (deck : SameDeck A.before B.before 9)
    (different : ¬ Nonempty (A.before ≃r B.before)) :
    9 ≤ Fintype.card (Classes (inner A)) ∧ 9 ≤ Fintype.card (Classes (inner B)) := by
  constructor
  · by_contra! small
    exact different (bounded_seventeen_at_most_eight A B deck (by omega))
  · by_contra! small
    obtain ⟨e⟩ := bounded_seventeen_at_most_eight B A (DeckLocal.sameDeck_symm deck) (by omega)
    exact different ⟨e.symm⟩

#print axioms nine_classes_of_nonisomorphism
#print axioms disconnected_eight
#print axioms fifteen_eight
#print axioms fifteen_at_most_eight
#print axioms bounded_seventeen_at_most_eight

end DeckLocal.EightAtSeventeen.Separate
