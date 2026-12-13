import DeckFork.SeventeenAnchorPrimeRestriction
import DeckFork.SeventeenAnchorWeightedLift

/-! Prime divisors of the symmetry group of the weighted twin quotient. -/

namespace DeckFork.SeventeenAnchor.PrimeSymmetry
open Equiv DeckLocal.RigidCore
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical
noncomputable section

/-- A prime dividing the order of the weight-preserving twin quotient
automorphism group of a fourteen-point chiral nine-deck seed is 2 or 3. -/
theorem weighted_group {q : V→V→Prop} [DecidableRel q] (irr : ∀x,¬q x x)
    (tr : ∀{x y z},q x y → q y z → q x z) (deck : SameDeck q (fun x y => q y x) 9)
    (chiral : ¬Nonempty (q ≃r (fun x y => q y x))) {p : ℕ} (prime : p.Prime)
    (dvd : p ∣ Nat.card (weighted (quotientRel q) (fiberSize (classOf q)))) : p=2 ∨ p=3 := by
  classical
  let W := weighted (quotientRel q) (fiberSize (classOf q))
  let : Fintype W := Fintype.ofFinite W
  let : Fact p.Prime := ⟨prime⟩
  change p ∣ Nat.card W at dvd
  rw [Nat.card_eq_fintype_card] at dvd
  obtain ⟨g,ord⟩ := exists_prime_orderOf_dvd_card (G:=W) p dvd
  have go : orderOf g.val=p := (orderOf_injective W.subtype Subtype.coe_injective g).trans ord
  by_contra! no
  have big : 5≤p := by
    by_contra! low
    have options := small_prime prime (by omega : p≤7)
    omega
  obtain ⟨s,pres,so,classes⟩ := lift_prime prime g go
  have stable := prime_fixes_classes irr tr deck chiral pres prime big so
  have unit : g.val=1 := by
    apply Equiv.ext
    intro i
    obtain ⟨x,rfl⟩ := class_onto q i
    exact (classes x).symm.trans (stable x)
  rw [unit,orderOf_one] at go
  omega

#print axioms weighted_group
end
end DeckFork.SeventeenAnchor.PrimeSymmetry

