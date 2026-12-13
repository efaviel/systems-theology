import Core.TwoByTwoAnchor
import DeckLocal.SeventeenDisconnected

/-! Intrinsic and bounded forms of the two-minimum, two-maximum
nine-deck reconstruction theorem. -/

namespace ThreeProblems.Core.TwoByTwoAnchor

open DeckLocal DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical
noncomputable section

def bottoms {V : Type*} (r : V → V → Prop) : Set V := {x | ∀ y,¬r y x}
def tops {V : Type*} (r : V → V → Prop) : Set V := {x | ∀ y,¬r x y}

/-- A property of the source order alone. -/
structure Boundary {V : Type*} (r : V → V → Prop) : Prop where
  short : NoFour r
  lower : (bottoms r).ncard=2
  upper : (tops r).ncard=2
  interior : ∃ x,(∀ a∈bottoms r,r a x) ∧ ∀ b∈tops r,r x b

private theorem bottom_at {V W : Type*} {r : V → V → Prop} {s : W → W → Prop}
    (e : r ≃r s) (x : V) : x∈bottoms r ↔ e x∈bottoms s := by
  constructor
  · intro minimal y h
    obtain ⟨z,rfl⟩ := e.surjective y
    exact minimal z (e.map_rel_iff.mp h)
  · intro minimal y h
    exact minimal (e y) (e.map_rel_iff.mpr h)

private theorem top_at {V W : Type*} {r : V → V → Prop} {s : W → W → Prop}
    (e : r ≃r s) (x : V) : x∈tops r ↔ e x∈tops s := by
  constructor
  · intro maximal y h
    obtain ⟨z,rfl⟩ := e.surjective y
    exact maximal z (e.map_rel_iff.mp h)
  · intro maximal y h
    exact maximal (e y) (e.map_rel_iff.mpr h)

theorem Boundary.map {V W : Type*} {r : V → V → Prop} {s : W → W → Prop}
    (h : Boundary r) (e : r ≃r s) : Boundary s := by
  refine ⟨?_,(Nat.card_congr (e.toEquiv.subtypeEquiv (bottom_at e))).symm.trans h.lower,
    (Nat.card_congr (e.toEquiv.subtypeEquiv (top_at e))).symm.trans h.upper,?_⟩
  · intro w x y z wx xy yz
    obtain ⟨a,rfl⟩ := e.surjective w
    obtain ⟨b,rfl⟩ := e.surjective x
    obtain ⟨c,rfl⟩ := e.surjective y
    obtain ⟨d,rfl⟩ := e.surjective z
    exact h.short a b c d (e.map_rel_iff.mp wx) (e.map_rel_iff.mp xy) (e.map_rel_iff.mp yz)
  · obtain ⟨x,hx,hy⟩ := h.interior
    refine ⟨e x,?_,?_⟩
    · intro w hw
      obtain ⟨v,rfl⟩ := e.surjective w
      exact e.map_rel_iff.mpr (hx v ((bottom_at e v).mpr hw))
    · intro w hw
      obtain ⟨v,rfl⟩ := e.surjective w
      exact e.map_rel_iff.mpr (hy v ((top_at e v).mpr hw))

theorem intrinsic {n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) (room : 9 ≤ n) (source : Boundary r) : Nonempty (r ≃r s) := by
  classical
  obtain ⟨a,b,ab,low⟩ := Set.ncard_eq_two.mp source.lower
  obtain ⟨c,d,cd,high⟩ := Set.ncard_eq_two.mp source.upper
  let l (i : Bool) := if i then b else a
  let h (i : Bool) := if i then d else c
  have L (x : Fin n) : (∀ z,¬r z x) ↔ x=l false ∨ x=l true := by
    change x∈bottoms r ↔ x=a ∨ x=b
    rw [low]
    simp
  have H (x : Fin n) : (∀ z,¬r x z) ↔ x=h false ∨ x=h true := by
    change x∈tops r ↔ x=c ∨ x=d
    rw [high]
    simp
  obtain ⟨v,hv,hw⟩ := source.interior
  refine reconstruct deck room source.short l h ab cd L H ⟨v,?_,?_⟩
  · intro i
    exact hv _ ((L _).mpr (by cases i <;> simp))
  · intro i
    exact hw _ ((H _).mpr (by cases i <;> simp))

theorem bounded {n m : ℕ} (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (size : n=m+2) (room : 9 ≤ m) (deck : SameDeck A.before B.before 9) (source : Boundary (inner A)) :
    Nonempty (A.before ≃r B.before) := by
  classical
  obtain ⟨P,Q,dp,dq,⟨a⟩,⟨b⟩,raw⟩ := Deletion.remove_bounds (k:=9) A B size
    (fun j hj => sameDeck_down deck (by omega) hj)
  obtain ⟨e⟩ := intrinsic (raw _ le_rfl) room (source.map (innerIso A a))
  exact ⟨a.trans ((addBoundsRel_congr e).trans b.symm)⟩

#print axioms intrinsic
#print axioms bounded
end
end ThreeProblems.Core.TwoByTwoAnchor
