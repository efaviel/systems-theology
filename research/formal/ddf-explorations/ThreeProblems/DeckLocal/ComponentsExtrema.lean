import DeckLocal.ComponentsDeck
import DeckLocal.Separation

/-! Recognizing an extreme antichain with complete comparisons to its complement. -/

namespace DeckLocal.Components

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B]

/-- The two orientations let a single statement treat either end of an order. -/
def toward (bottom : Bool) (r : A → A → Prop) (x y : A) : Prop :=
  if bottom then r x y else r y x

def incoming (bottom : Bool) (r : A → A → Prop) [DecidableRel r] (x : A) : ℕ :=
  if bottom then inDeg r x else outDeg r x

def outgoing (bottom : Bool) (r : A → A → Prop) [DecidableRel r] (x : A) : ℕ :=
  if bottom then outDeg r x else inDeg r x

def extrema (bottom : Bool) (r : A → A → Prop) [DecidableRel r] : Set A :=
  {x | incoming bottom r x=0}

private theorem no_incoming (bottom : Bool) (r : A → A → Prop) [DecidableRel r] {x : A}
    (hx : x∈extrema bottom r) (y : A) : ¬toward bottom r y x := by
  cases bottom with
  | false =>
    change (univ.filter fun z => r x z).card=0 at hx
    exact fun h => (Finset.notMem_empty y) ((Finset.card_eq_zero.mp hx) ▸
      (mem_filter.mpr ⟨mem_univ _,h⟩ : y∈univ.filter fun z => r x z))
  | true =>
    change (univ.filter fun z => r z x).card=0 at hx
    exact fun h => (Finset.notMem_empty y) ((Finset.card_eq_zero.mp hx) ▸
      (mem_filter.mpr ⟨mem_univ _,h⟩ : y∈univ.filter fun z => r z x))

private theorem extremal_cut (bottom : Bool) (r : A → A → Prop) [DecidableRel r]
    (full : ∀ x∈extrema bottom r, outgoing bottom r x=(extrema bottom r)ᶜ.ncard) :
    matchesCut (bottom=true) (bottom=false) r (extrema bottom r) := by
  classical
  intro x hx y hy
  let U := (extrema bottom r)ᶜ.toFinset
  let V := univ.filter fun z => toward bottom r x z
  have sub : V ⊆ U := by
    intro z hz
    apply Set.mem_toFinset.mpr
    exact fun he => no_incoming bottom r he x (mem_filter.mp hz).2
  have cv : V.card=outgoing bottom r x := by cases bottom <;> simp [V,outgoing,toward,inDeg,outDeg]
  have cu : U.card=(extrema bottom r)ᶜ.ncard := (Set.ncard_eq_toFinset_card' _).symm
  have eq := eq_of_subset_of_card_le sub (cu.trans ((full x hx).symm.trans cv.symm)).le
  have edge : toward bottom r x y := (mem_filter.mp (show y∈V from eq ▸ (Set.mem_toFinset.mpr hy : y∈U))).2
  have neg := no_incoming bottom r hx y
  cases bottom with
  | false => exact ⟨iff_of_false neg (by decide),⟨fun _ => rfl,fun _ => edge⟩⟩
  | true => exact ⟨⟨fun _ => rfl,fun _ => edge⟩,iff_of_false neg (by decide)⟩

/-- If every minimal vertex precedes every nonminimal vertex, the whole
minimal antichain is a recognizable ordinal factor. The same statement
holds for maximal vertices. Only the source needs complete comparisons. -/
theorem reconstruct_extreme_antichain {n k : ℕ} {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s] (bottom : Bool) (degree : degreeProfile r=degreeProfile s)
    (deck : SameDeck r s k) (cap : k ≤ n)
    (full : ∀ x∈extrema bottom r, outgoing bottom r x=(extrema bottom r)ᶜ.ncard)
    (budget : (extrema bottom r)ᶜ.ncard ≤ k) : Nonempty (r ≃r s) := by
  classical
  obtain ⟨e,labels⟩ := Separation.degree_alignment r s degree
  have inn (x) : incoming bottom s (e x)=incoming bottom r x := by
    cases bottom with
    | false => exact (labels x).1
    | true => exact (labels x).2
  have out (x) : outgoing bottom s (e x)=outgoing bottom r x := by
    cases bottom with
    | false => exact (labels x).2
    | true => exact (labels x).1
  have mem (x) : x∈extrema bottom r ↔ e x∈extrema bottom s := by
    change incoming bottom r x=0 ↔ incoming bottom s (e x)=0
    rw [inn]
  let f := e.subtypeEquiv mem
  have eq : (extrema bottom r).ncard=(extrema bottom s).ncard := Nat.card_congr f
  have other : (extrema bottom r)ᶜ.ncard=(extrema bottom s)ᶜ.ncard := by
    rw [Set.ncard_compl,Set.ncard_compl,eq]
  have complete (y) (hy : y∈extrema bottom s) :
      outgoing bottom s y=(extrema bottom s)ᶜ.ncard := by
    obtain ⟨x,rfl⟩ := e.surjective y
    exact (out x).trans ((full x ((mem x).mpr hy)).trans other)
  have restricted : restrict r (extrema bottom r) ≃r restrict s (extrema bottom s) := by
    refine ⟨f,?_⟩
    intro x y
    cases bottom with
    | false =>
      exact iff_of_false (no_incoming false s (f x).property (f y).val) (no_incoming false r x.property y.val)
    | true =>
      exact iff_of_false (no_incoming true s (f y).property (f x).val) (no_incoming true r y.property x.val)
  exact iso_with_shared_factor deck cap (extremal_cut bottom r full)
    (extremal_cut bottom s complete) restricted budget

#print axioms reconstruct_extreme_antichain

end DeckLocal.Components
