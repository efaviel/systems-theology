import DeckFork.SeventeenAnchorFiveCycle
import DeckFork.SeventeenAnchorFiveUniform
import DeckLocal.DeletionBounds

/-! Self-duality for every fourteen-point strict order preserved by the
permutation (0 1 2 3 4)(5 6 7 8 9). The four remaining points are fixed.
Only the single ordinary directed nine-deck is used. -/

namespace DeckFork.SeventeenAnchor.FiveCycle
open DeckLocal.Deletion DeckLocal.RigidCore
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

private theorem partial_reverses {q : Fin 14→Fin 14→Prop} [DecidableRel q]
    (irr : ∀x,¬q x x) (tr : ∀{x y z},q x y → q y z → q x z)
    (cyc : ∀x y,q (ModFive.rotate x) (ModFive.rotate y) ↔ q x y)
    (part : PartialBlock (labelled q)) (deck : SameDeck q (fun x y => q y x) 9) :
    Nonempty (q ≃r (fun x y => q y x)) := by
  let R := labelled q
  let F (x y : Fin 4) := R (point x) (point y)
  let : DecidableRel F := fun x y => Classical.propDecidable (F x y)
  have rI (v : Label) : ¬R v v := irr _
  have rT : ∀{x y z},R x y → R y z → R x z := fun h k => tr h k
  obtain ⟨d,S,form⟩ := coordinate rI rT (labelled_turn cyc) part.1 part.2
  have model : q=rel F d S := by
    funext a b
    obtain ⟨x,rfl⟩ := number.surjective a
    obtain ⟨y,rfl⟩ := number.surjective b
    simp only [rel,Equiv.symm_apply_apply]
    exact congrFun (congrFun form x) y
  have equal := induced_of_sameDeck deck
  rw [model] at equal
  have deck' := sameDeck_of_induced equal
  rw [model]
  exact no_chiral F (fun _ => irr _) (fun h k => tr h k) d S deck'

/-- This entire order-five symmetry class is excluded from any chiral
fourteen-point ordinary nine-deck certificate. Reversal invariance forces
an order anti-isomorphism, including in the degenerate constant cases. -/
theorem rotation_reverses {q : Fin 14→Fin 14→Prop} [DecidableRel q]
    (irr : ∀x,¬q x x) (tr : ∀{x y z},q x y → q y z → q x z)
    (cyc : ∀x y,q (ModFive.rotate x) (ModFive.rotate y) ↔ q x y)
    (deck : SameDeck q (fun x y => q y x) 9) : Nonempty (q ≃r (fun x y => q y x)) := by
  by_cases direct : PartialBlock (labelled q)
  · exact partial_reverses irr tr cyc direct deck
  by_cases reverse : PartialBlock (fun x y => labelled q y x)
  · let r (x y : Fin 14) := q y x
    let : DecidableRel r := fun x y => inferInstanceAs (Decidable (q y x))
    have tr' : ∀ {x y z},r x y → r y z → r x z := fun a b => tr b a
    obtain ⟨e⟩ := partial_reverses (q:=r) irr tr' (fun x y => cyc y x) reverse (DeckLocal.sameDeck_symm deck)
    exact ⟨e.symm⟩
  exact six_class_nine deck (by decide) irr tr (uniform_class_bound irr tr cyc direct reverse)

/-- The same assertion in any labeling of the fourteen points. -/
theorem conjugate_reverses {q : Fin 14→Fin 14→Prop} [DecidableRel q]
    (irr : ∀x,¬q x x) (tr : ∀{x y z},q x y → q y z → q x z)
    (label : Equiv.Perm (Fin 14))
    (cyc : ∀x y,q (label (ModFive.rotate x)) (label (ModFive.rotate y)) ↔ q (label x) (label y))
    (deck : SameDeck q (fun x y => q y x) 9) : Nonempty (q ≃r (fun x y => q y x)) := by
  let r (x y : Fin 14) := q (label x) (label y)
  let : DecidableRel r := fun x y => Classical.propDecidable (r x y)
  let e : r ≃r q := ⟨label,Iff.rfl⟩
  let f : (fun x y => r y x) ≃r (fun x y => q y x) := ⟨label,Iff.rfl⟩
  have raw : SameDeck r (fun x y => r y x) 9 :=
    sameDeck_of_induced ((induced_iso e 9).trans ((induced_of_sameDeck deck).trans (induced_iso f 9).symm))
  obtain ⟨g⟩ := rotation_reverses (q:=r) (fun x => irr (label x)) (fun a b => tr a b) cyc raw
  exact ⟨e.symm.trans (g.trans f)⟩

#print axioms rotation_reverses
#print axioms conjugate_reverses
end DeckFork.SeventeenAnchor.FiveCycle

