import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckParity.ExactDeck
import DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

/-! Connectivity of the bipartite complement follows from the first two tail rows. -/

namespace DeckPaths.Fold

open DeckParity
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

variable {n t L : ℕ} {ε : Bit}

private theorem port_unique (x : Left (Fin t) ε) {i j : Fin t} (hi : Port x i) (hj : Port x j) :
    i = j := by
  cases x with
  | inl x =>
    have h : ({i} : Finset (Fin t)) = {j} := congrArg Prod.fst (hi.symm.trans hj)
    simpa using h
  | inr x => exact hi.elim

private theorem otherLabel (ht : 3 ≤ t) (i j : Fin t) : ∃ u, u ≠ i ∧ u ≠ j := by
  by_cases h₀ : i.val = 0 ∨ j.val = 0
  · by_cases h₁ : i.val = 1 ∨ j.val = 1
    · exact ⟨⟨2,by omega⟩,fun h => by have := congrArg Fin.val h; dsimp at this; omega,
        fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    · exact ⟨⟨1,by omega⟩,fun h => by have := congrArg Fin.val h; dsimp at this; omega,
        fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
  · exact ⟨⟨0,by omega⟩,fun h => by have := congrArg Fin.val h; dsimp at this; omega,
      fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩

theorem lower_to_row (defaultLabel : Fin t) (z : Fin L) (hz : z.val = 0)
    (x : Interior t L ε) (hx : Lower x) :
    ∃ a : Fin t, ∀ i, i ≠ a → Before (.inr x) (slot ε (z,i)) := by
  rcases x with (x | x) | p
  · by_cases hp : ∃ a, Port x a
    · obtain ⟨a,ha⟩ := hp
      refine ⟨a,fun i hi => ⟨trivial,by change ¬ z.val % 2 = 1; simp [hz],?_⟩⟩
      exact fun h => hi (port_unique x h.2 ha)
    · refine ⟨defaultLabel,fun i _ => ⟨trivial,by change ¬ z.val % 2 = 1; simp [hz],?_⟩⟩
      exact fun h => hp ⟨i,h.2⟩
  · exact hx.elim
  · refine ⟨p.val.2,fun i hi => ⟨hx,by change ¬ z.val % 2 = 1; simp [hz],?_⟩⟩
    exact fun h => hi h.2.symm

theorem row_to_upper (defaultLabel : Fin t) (o : Fin L) (ho : o.val = 1)
    (x : Interior t L ε) (hx : ¬Lower x) :
    ∃ a : Fin t, ∀ i, i ≠ a → Before (slot ε (o,i)) (.inr x) := by
  rcases x with (x | x) | p
  · exact (hx trivial).elim
  · exact ⟨defaultLabel,fun _ _ => ⟨by change o.val % 2 = 1; simp [ho],hx,not_false⟩⟩
  · refine ⟨p.val.2,fun i hi => ⟨by change o.val % 2 = 1; simp [ho],hx,?_⟩⟩
    exact fun h => hi h.2

theorem lower_iff_successor (ht : 3 ≤ t) (hL : 2 ≤ L) (x : Interior t L ε) :
    Lower x ↔ ∃ y : Interior t L ε, Before (.inr x) (.inr y) := by
  refine ⟨fun hx => ?_,fun ⟨_,h⟩ => h.1⟩
  let z : Fin L := ⟨0,by omega⟩
  obtain ⟨i,hi⟩ := lower_to_row (⟨0,by omega⟩ : Fin t) z rfl x hx
  obtain ⟨u,hu,_⟩ := otherLabel ht i i
  exact ⟨.inr (tailSlot (z,u)),hi u hu⟩

theorem upper_iff_predecessor (ht : 3 ≤ t) (hL : 2 ≤ L) (x : Interior t L ε) :
    (¬Lower x) ↔ ∃ y : Interior t L ε, Before (.inr y) (.inr x) := by
  refine ⟨fun hx => ?_,fun ⟨_,h⟩ => h.2.1⟩
  let o : Fin L := ⟨1,by omega⟩
  obtain ⟨i,hi⟩ := row_to_upper (⟨0,by omega⟩ : Fin t) o rfl x hx
  obtain ⟨u,hu,_⟩ := otherLabel ht i i
  exact ⟨.inr (tailSlot (o,u)),hi u hu⟩

theorem numbered_connected (e : Carrier t L ε ≃ Fin n) (ht : 3 ≤ t) (hL : 2 ≤ L) :
    InteriorConnected (bounded e) := by
  let a : Fin t := ⟨0,by omega⟩
  let z : Fin L := ⟨0,by omega⟩
  let o : Fin L := ⟨1,by omega⟩
  let tpoint (g : Fin L) (u : Fin t) : Interior t L ε := .inr (tailSlot (g,u))
  let root := tpoint o a
  have hroot : Lower root := rfl
  have inside (x : Interior t L ε) : IsInterior (bounded e) (e (.inr x)) := by
    change e (.inr x) ≠ e (.inl false) ∧ e (.inr x) ≠ e (.inl true)
    constructor <;> intro h <;> cases e.injective h
  have adj {x y : Interior t L ε} (h : Before (.inr x) (.inr y) ∨ Before (.inr y) (.inr x)) :
      interiorAdj (bounded e) (e (.inr x)) (e (.inr y)) := by
    refine ⟨inside x,inside y,?_⟩
    change Before (e.symm (e _)) (e.symm (e _)) ∨ Before (e.symm (e _)) (e.symm (e _))
    simpa only [Equiv.symm_apply_apply] using h
  let reach := Relation.ReflTransGen (interiorAdj (bounded e))
  have low (x : Interior t L ε) (hx : Lower x) : reach (e (.inr root)) (e (.inr x)) := by
    obtain ⟨i,hi⟩ := lower_to_row a z rfl root hroot
    obtain ⟨j,hj⟩ := lower_to_row a z rfl x hx
    obtain ⟨u,hui,huj⟩ := otherLabel ht i j
    exact (Relation.ReflTransGen.single (adj (y := tpoint z u) (Or.inl (hi u hui)))).tail
      (adj (Or.inr (hj u huj)))
  have anyPoint (x : Interior t L ε) : reach (e (.inr root)) (e (.inr x)) := by
    by_cases hx : Lower x
    · exact low x hx
    · obtain ⟨i,hi⟩ := row_to_upper a o rfl x hx
      obtain ⟨u,hu,_⟩ := otherLabel ht i i
      exact (low (tpoint o u) rfl).tail (adj (Or.inl (hi u hu)))
  have back {x y : Fin n} (p : reach x y) : reach y x := by
    induction p with
    | refl => exact .refl
    | tail _ h ih =>
      exact (Relation.ReflTransGen.single (r := interiorAdj (bounded e))
        ⟨h.2.1,h.1,h.2.2.symm⟩).trans ih
  have reachInterior (x : Fin n) (hx : IsInterior (bounded e) x) : reach (e (.inr root)) x := by
    obtain ⟨u,rfl⟩ := e.surjective x
    rcases u with b | u
    · cases b
      · exact (hx.1 rfl).elim
      · exact (hx.2 rfl).elim
    · exact anyPoint u
  exact ⟨⟨_,inside root⟩,fun x y hx hy => (back (reachInterior x hx)).trans (reachInterior y hy)⟩

theorem exact_connected (ht : 3 ≤ t) (hL : 2 ≤ L) :
    InteriorConnected (positiveOrder (by omega : 2 ≤ t) L) ∧
    InteriorConnected (negativeOrder (by omega : 2 ≤ t) L) :=
  ⟨numbered_connected _ ht hL,numbered_connected _ ht hL⟩

end DeckPaths.Fold
