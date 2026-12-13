import DeckPaths.NineOrder

/-!
# The extra cut for an odd deck size

The common paths start (8,4), (9,6), (10,7). Their remaining vertices
are (), (2,17), (3,5,18). Tests 0,1,2 omit one of 2,3,18.
Test 3 applies when both vertices at the intervening depth are absent.
All other cuts are at a shared depth or in the central triples.
-/

namespace DeckPaths.Nine

open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

abbrev Plan := Fin 12

def omitted (i : Plan) : Finset V :=
  match i.val with
  | 0 => {2}
  | 1 => {3}
  | 2 => {18}
  | 3 => {5,17}
  | 4 => {4,6}
  | 5 => {4,7}
  | 6 => {6,7}
  | 7 => {8,9}
  | 8 => {8,10}
  | 9 => {9,10}
  | 10 => {11,12,13}
  | _ => {14,15,16}

def move (side : Bool) (i : Plan) : Equiv.Perm V :=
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
  | 2 => ((cc.trans (s 6 7)).trans (s 2 3)).trans (s 5 17)
  | 3 => (cc.trans (s 6 7)).trans (s 2 3)
  | 4 => aa
  | 5 => bb
  | 6 => cc
  | 7 => a
  | 8 => b
  | 9 => c
  | 10 => if side then (s 15 16).trans (s 14 15) else (s 14 15).trans (s 15 16)
  | _ => Equiv.refl _

def cuts : Schedule r 11 where
  omitSet := omitted
  move := move
  keep := by decide +kernel
  compare := by decide +kernel

private theorem hit {S : Finset V} (h : ¬ cuts.available S) (i : Plan) :
    ∃ x ∈ omitted i, x ∈ S := by
  by_contra h'
  exact h ⟨i, fun x hx ho => h' ⟨x,ho,hx⟩⟩

private theorem required {S : Finset V} (h : ¬ cuts.available S) :
    2 ∈ S ∧ 3 ∈ S ∧ 18 ∈ S ∧ (5 ∈ S ∨ 17 ∈ S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [show omitted 0 = {2} by rfl] using hit h 0
  · simpa [show omitted 1 = {3} by rfl] using hit h 1
  · simpa [show omitted 2 = {18} by rfl] using hit h 2
  · simpa [show omitted 3 = {5,17} by rfl] using hit h 3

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

/-- Every card hitting all twelve omission tests contains ten distinct events. -/
theorem small (S : Finset V) (hs : S.card ≤ 9) : cuts.available S := by
  by_contra h
  obtain ⟨t2,t3,t18,he⟩ := required h
  have extra : ∃ b : Bool, (if b then (5 : V) else 17) ∈ S := by
    rcases he with h5 | h17
    · exact ⟨true,h5⟩
    · exact ⟨false,h17⟩
  obtain ⟨b,hb⟩ := extra
  have hit2 (i : Plan) (x y : V) (hi : omitted i = {x,y}) : x ∈ S ∨ y ∈ S := by
    simpa [hi] using hit h i
  have hit3 (i : Plan) (x y z : V) (hi : omitted i = {x,y,z}) :
      x ∈ S ∨ y ∈ S ∨ z ∈ S := by simpa [hi] using hit h i
  obtain ⟨i,hi⟩ := two (hit2 4 4 6 rfl) (hit2 5 4 7 rfl) (hit2 6 6 7 rfl)
  obtain ⟨j,hj⟩ := two (hit2 7 8 9 rfl) (hit2 8 8 10 rfl) (hit2 9 9 10 rfl)
  obtain ⟨k,hk⟩ := single (hit3 10 11 12 13 rfl)
  obtain ⟨l,hl⟩ := single (hit3 11 14 15 16 rfl)
  have count : ∀ a c d e (f : Bool), ((pair 4 6 7 a ∪ pair 8 9 10 c) ∪
      {2,3,18,if f then 5 else 17,one 11 12 13 d,one 14 15 16 e}).card = 10 := by
    decide +kernel
  have tooMany : 10 ≤ S.card := by
    rw [← count i j k l b]
    exact Finset.card_le_card (Finset.union_subset (Finset.union_subset hi hj)
      (by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, t2,t3,t18,hb,hk,hl]))
  omega

theorem decks (j : ℕ) (hj : j ≤ 9) : SameDeck (r false) (r true) j :=
  cuts.decks j (fun S he => small S (he ▸ hj))

private theorem chainCover (b : Bool) (w : List V) (h : w.IsChain (r b)) :
    cuts.available w.toFinset := by
  let _ : IsTrans V (r b) := ⟨fun _ _ _ => (rotor b).trans⟩
  have hp := List.isChain_iff_pairwise.mp h
  have h23 : ∀ s, ¬ r s 2 3 ∧ ¬ r s 3 2 := by decide +kernel
  have all : ∀ ⦃x⦄, x ∈ w → ∀ ⦃y⦄, y ∈ w → ¬ (x = (2 : V) ∧ y = (3 : V)) := by
    apply List.Pairwise.forall_of_forall_of_flip
    · rintro _ _ ⟨rfl, h'⟩
      exact (by decide : (2 : V) ≠ 3) h'
    · exact hp.imp (by rintro x y hxy ⟨rfl, rfl⟩; exact (h23 b).1 hxy)
    · exact hp.imp (by rintro x y hxy ⟨rfl, rfl⟩; exact (h23 b).2 hxy)
  by_contra hh
  obtain ⟨h2,h3,_⟩ := required hh
  exact all (List.mem_toFinset.mp h2) (List.mem_toFinset.mp h3) ⟨rfl,rfl⟩

private theorem antiCover (b : Bool) (S : Finset V) (h : Anti (r b) S) :
    cuts.available S := by
  have edges : ∀ s, r s 2 5 ∧ r s 3 17 := by decide +kernel
  by_contra hh
  obtain ⟨h2,h3,_,he⟩ := required hh
  rcases he with h5 | h17
  · exact h 2 h2 5 h5 (edges b).1
  · exact h 3 h3 17 h17 (edges b).2

theorem five : SameFiveInvariants (rotor false) (rotor true) :=
  ⟨cuts.chains chainCover, intervals, cuts.antichains antiCover, degrees,
    sameDeck_three_preserves_subposet3Count _ _ (decks 3 (by decide))⟩

theorem connected_nineteen : 19 ∈ ConnectedCollisionSizes 9 :=
  ⟨rotor false, rotor true, inferInstance, inferInstance, five,
   fun i => decks i (Nat.le_of_lt_succ i.isLt), separated, connected false, connected true⟩

theorem unrestricted_nineteen : 19 ∈ CollisionSizes 9 :=
  ⟨rotor false, rotor true, inferInstance, inferInstance, five,
   fun i => decks i (Nat.le_of_lt_succ i.isLt), separated⟩

theorem strict_nine :
    sInf (CollisionSizes 9) < 2 * 9 + 2 ∧ sInf (ConnectedCollisionSizes 9) < 2 * 9 + 2 :=
  ⟨lt_of_le_of_lt (Nat.sInf_le unrestricted_nineteen) (by decide),
   lt_of_le_of_lt (Nat.sInf_le connected_nineteen) (by decide)⟩

end DeckPaths.Nine
