import DeckPaths.Rotor

/-!
# Directed cards of the 17-event rotor

Eleven small vertex permutations suffice. A plan applies to any card missing
every vertex of its specified set. Choosing the first applicable plan is
stable even when a later permutation interchanges two earlier tests.
-/

namespace DeckPaths

open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

abbrev Plan := Fin 11

def omitted (i : Plan) : Finset V :=
  match i.val with
  | 0 => {2}
  | 1 => {3}
  | 2 => {5}
  | 3 => {4,6}
  | 4 => {4,7}
  | 5 => {6,7}
  | 6 => {8,9}
  | 7 => {8,10}
  | 8 => {9,10}
  | 9 => {11,12,13}
  | _ => {14,15,16}

/-- The first three tests truncate the paths at their unequal ends. The next
six tests cut the paths at the two common depths. The final tests remove
one of the two triples encoding the cyclic orientation. -/
def move (i : Plan) : Equiv.Perm V :=
  let s := fun x y : V => Equiv.swap x y
  let a := (s 11 12).trans (s 14 15)
  let b := (s 11 13).trans (s 14 16)
  let c := (s 12 13).trans (s 15 16)
  let aa := a.trans (s 8 9)
  let bb := b.trans (s 8 10)
  let cc := c.trans (s 9 10)
  match i.val with
  | 0 => aa.trans (s 4 6)
  | 1 => bb.trans (s 4 7)
  | 2 => (cc.trans (s 6 7)).trans (s 2 3)
  | 3 => aa
  | 4 => bb
  | 5 => cc
  | 6 => a
  | 7 => b
  | 8 => c
  | 9 => (s 14 15).trans (s 15 16)
  | _ => Equiv.refl _

private theorem relCheck : ∀ i x y, x ∉ omitted i → y ∉ omitted i →
    (r true (move i x) (move i y) ↔ r false x y) := by decide +kernel

private theorem guardCheck : ∀ i, (∀ x, x ∉ omitted i → move i x ∉ omitted i) ∧
    ∀ j, j < i → ∃ h, h < i ∧ ∀ x ∈ omitted h, move i x ∈ omitted j := by decide +kernel

def fits (S : Finset V) (i : Plan) : Prop := ∀ x ∈ S, x ∉ omitted i

def available (S : Finset V) : Prop := ∃ i, fits S i

private def pair (x y z : V) (i : Fin 3) : Finset V :=
  if i = 0 then {x,y} else if i = 1 then {x,z} else {y,z}

private theorem two {x y z : V} {S : Finset V}
    (u : x ∈ S ∨ y ∈ S) (v : x ∈ S ∨ z ∈ S) (w : y ∈ S ∨ z ∈ S) :
    ∃ i, pair x y z i ⊆ S := by
  by_cases hx : x ∈ S
  · rcases w with hy | hz
    · exact ⟨0, by simp [pair, Finset.insert_subset_iff, Finset.singleton_subset_iff, hx, hy]⟩
    · exact ⟨1, by simp [pair, Finset.insert_subset_iff, Finset.singleton_subset_iff, hx, hz]⟩
  · exact ⟨2, by simp [pair, Finset.insert_subset_iff, Finset.singleton_subset_iff, u.resolve_left hx, v.resolve_left hx]⟩

private def one (x y z : V) (i : Fin 3) : V :=
  if i = 0 then x else if i = 1 then y else z

private theorem single {x y z : V} {S : Finset V} (h : x ∈ S ∨ y ∈ S ∨ z ∈ S) :
    ∃ i, one x y z i ∈ S := by
  rcases h with h | h | h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩

/-- A card meeting every test must contain nine distinct vertices. -/
theorem small (S : Finset V) (hs : S.card ≤ 8) : available S := by
  by_contra h
  have hit (i : Plan) : ∃ x ∈ omitted i, x ∈ S := by
    by_contra h'
    exact h ⟨i, fun x hx ho => h' ⟨x,ho,hx⟩⟩
  have t2 : (2 : V) ∈ S := by simpa only [show omitted 0 = {2} by rfl,
    Finset.mem_singleton, exists_eq_left] using hit 0
  have t3 : (3 : V) ∈ S := by simpa only [show omitted 1 = {3} by rfl,
    Finset.mem_singleton, exists_eq_left] using hit 1
  have t5 : (5 : V) ∈ S := by simpa only [show omitted 2 = {5} by rfl,
    Finset.mem_singleton, exists_eq_left] using hit 2
  have hit2 (i : Plan) (x y : V) (hi : omitted i = {x,y}) : x ∈ S ∨ y ∈ S := by
    simpa [hi] using hit i
  have hit3 (i : Plan) (x y z : V) (hi : omitted i = {x,y,z}) :
      x ∈ S ∨ y ∈ S ∨ z ∈ S := by simpa [hi] using hit i
  obtain ⟨i,hi⟩ := two (hit2 3 4 6 rfl) (hit2 4 4 7 rfl) (hit2 5 6 7 rfl)
  obtain ⟨j,hj⟩ := two (hit2 6 8 9 rfl) (hit2 7 8 10 rfl) (hit2 8 9 10 rfl)
  obtain ⟨k,hk⟩ := single (hit3 9 11 12 13 rfl)
  obtain ⟨l,hl⟩ := single (hit3 10 14 15 16 rfl)
  have count : ∀ a b c d, ((pair 4 6 7 a ∪ pair 8 9 10 b) ∪
      {2,3,5,one 11 12 13 c,one 14 15 16 d}).card = 9 := by decide +kernel
  have tooMany : 9 ≤ S.card := by
    rw [← count i j k l]
    exact Finset.card_le_card (Finset.union_subset (Finset.union_subset hi hj)
      (by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, t2,t3,t5,hk,hl]))
  omega

noncomputable def selected (S : Finset V) : Plan := by
  classical
  exact if h : available S then
    (Finset.univ.filter (fits S)).min' (by
      obtain ⟨i,hi⟩ := h
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
    else 0

theorem first (S : Finset V) (h : available S) :
    fits S (selected S) ∧ ∀ i, fits S i → selected S ≤ i := by
  classical
  unfold selected
  rw [dite_eq_left h]
  exact ⟨(Finset.mem_filter.mp (Finset.min'_mem _ _)).2,
    fun i hi => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)⟩

noncomputable def transport (S : Finset V) := move (selected S)

theorem stable (S : Finset V) (hs : available S) :
    selected (S.image (transport S)) = selected S := by
  have f := first S hs
  have good : fits (S.image (transport S)) (selected S) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact (guardCheck _).1 _ (f.1 x hx)
  have g := first _ ⟨_,good⟩
  refine le_antisymm (g.2 _ good) (le_of_not_gt ?_)
  intro h
  obtain ⟨i,hi,p⟩ := (guardCheck (selected S)).2 _ h
  exact (not_le_of_gt hi) (f.2 i fun x hx ho =>
    g.1 _ (Finset.mem_image_of_mem _ hx) (p x ho))

theorem decks (j : ℕ) (hj : j ≤ 8) : SameDeck (r false) (r true) j := by
  apply DeckAlgebra.sameDeck_of_stable_perms _ _ transport
  · intro S hS
    exact congrArg move (stable S (small S (hS ▸ hj)))
  · intro S hS x hx y hy
    have g := (first S (small S (hS ▸ hj))).1
    exact relCheck _ _ _ (g x hx) (g y hy)

end DeckPaths


