import DeckFork.SeventeenAnchorBasis
import DeckFork.SeventeenAnchorPentagon

/-! An explicit integral vertex basis for the pentagonal order names all
fifteen vertices around a five-point directed root. -/

namespace DeckFork.SeventeenAnchor.Pentagon
open Finset DeckLocal.Overlaps
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

abbrev Slots := (Fin 5 ⊕ Unit) ⊕ Unit
private def point : Slots := .inl (.inr ())
private def witness : Slots := .inr ()

private def observedTag (E A : Slots → Slots → Bool) (v : Slots) : List (Bool × Bool × Bool) :=
  List.ofFn fun i : Fin 5 =>
    let a := Sum.inl (Sum.inl i)
    (E a v,A a v,A v a)

private def wanted (i : Fin 15) : List (Bool × Bool × Bool) := List.ofFn (signature R anchor i)

private def bit (b : Bool) : ℤ := if b then 1 else 0

/-- On the five-point cell the rows of the directed incidence matrix have
coordinates 1, the number of successors in that cell, the indicator of the
specified minimal predecessor, the number of successors in the two-point cell,
and the indicator of the specified maximal successor. Its determinant is one.
The coefficients below are the columns of its integer inverse. -/
def flags (i : Fin 15) : Probe Slots := fun E A =>
  if observedTag E A point != wanted i then 0 else
  let w := observedTag E A witness
  let one := bit (E point witness)
  let internal := bit ((w == wanted 2) && A point witness)
  let pred := bit ((w == wanted 4) && A witness point)
  let other := bit ((w == wanted 7) && A point witness)
  let succ := bit ((w == wanted 10) && A point witness)
  match i.val with
  | 2 => -one+pred+other
  | 3 => internal-other-succ
  | 8 => 2*one-internal-2*pred+succ
  | 9 => -internal+other+2*succ
  | 14 => internal+pred-other-2*succ
  | 7 => other
  | 13 => one-other
  | _ => one

private theorem computed : ∀ i x : Fin 15,
    (∑ y : Fin 15,evalProbe R (flags i) (Sum.elim (Sum.elim anchor (fun _ : Unit => x)) (fun _ : Unit => y)))=
    if x=i then 1 else 0 := by decide +kernel

theorem indicators (i x : Fin 15) : value R (flags i) anchor x=if x=i then 1 else 0 := by
  unfold value
  rw [rooted_one_witness]
  exact computed i x

/-- The full directed nine-deck reconstructs this connected, twin-free
fifteen-point order against every directed relation on the same carrier. -/
theorem reconstruct {s : Fin 15 → Fin 15 → Prop} [DecidableRel s] (deck : SameDeck R s 9) :
    Nonempty (R ≃r s) :=
  orbit_basis_iso deck (by decide) H anchor anchor_copy anchor_orbit flags indicators (by simp)

#print axioms indicators
#print axioms reconstruct
end DeckFork.SeventeenAnchor.Pentagon

