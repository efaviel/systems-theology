import Core.DeckPower
import Core.FiveSeparation
import DeckFour.FiveClassified
import DeckLocal.DeletionKelly
import DeckLocal.DeletionClamp

/-!
# Reconstruction from a single directed five-deck

The root and four sampled neighbors in the new first column fit on five
vertices. The other three scores are already projections of the five-deck.
Adding two bounds transfers reconstruction to arbitrary finite strict orders.
-/

namespace ThreeProblems.FiveOrder

open DeckLocal.Deletion
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

def RowsChecked : Prop :=
  Span (fun i => test8 i = true) 0 16999 ∧ Span (fun i => test9 i = true) 0 183231

/-- Four numerical observations reconstruct a bounded order on 10 or 11
points up to directed isomorphism, without permitting reversal. -/
theorem four_scores (rows : RowsChecked) {n : ℕ} (size : n = 10 ∨ n = 11)
    (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (hd : degreeScore 4 A.before = degreeScore 4 B.before)
    (he : DeckGraphs.edgeMoment A.before = DeckGraphs.edgeMoment B.before)
    (hp : DeckGraphs.pairMoment A.before = DeckGraphs.pairMoment B.before)
    (hw : DeckPaths.FiveProjection.fiveScore A.before = DeckPaths.FiveProjection.fiveScore B.before) :
    Nonempty (A.before ≃r B.before) := by
  rcases size with rfl | rfl
  · exact classify_four (power := 4) (m := 8) (by decide) rows.1
      (FiveCover.bounded8 A) (FiveCover.bounded8 B) hd he hp hw
  · exact classify_four (power := 4) (m := 9) (by decide) rows.2
      (FiveCover.bounded9 A) (FiveCover.bounded9 B) hd he hp hw

/-- Distinguish even a reversal in the two largest bounded catalogues. -/
theorem directed_five (rows : RowsChecked) {n : ℕ} (size : n = 10 ∨ n = 11)
    (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (h : SameDeck A.before B.before 5) : Nonempty (A.before ≃r B.before) := by
  have lo : 5 ≤ n := by omega
  have down (j : ℕ) (hj : j ≤ 5) := DeckLocal.sameDeck_down h lo hj
  have hd : degreeScore 4 A.before = degreeScore 4 B.before := by
    simpa only [degreeScore, one_mul] using degree_power h lo 4 1 1 16 (by decide)
  exact four_scores rows size A B hd (DeckGraphs.edgeMoment_of_sameDeck down)
    (DeckGraphs.pairMoment_of_sameDeck down)
    (DeckPaths.FiveProjection.fiveScore_eq_of_sameDeck h)

/-- The bounded calculation also reconstructs arbitrary eight- and nine-point
strict orders up to directed isomorphism. -/
theorem directed_interior (rows : RowsChecked) {m : ℕ} (size : m = 8 ∨ m = 9)
    (P Q : CausalSet (Fin m)) [DecidableRel P.before] [DecidableRel Q.before]
    (h : SameDeck P.before Q.before 5) : Nonempty (P.before ≃r Q.before) := by
  have lifted := (single_deck_addBounds_iff P.before Q.before (k := 5) (by omega)).mpr h
  obtain ⟨e⟩ := directed_five rows (by omega) (capped P) (capped Q) lifted
  exact cancel_bound_iso e

/-- Directed reconstruction on arbitrary finite strict orders. -/
def Reconstructs (k m : ℕ) : Prop :=
  ∀ (P Q : CausalSet (Fin m)) [DecidableRel P.before] [DecidableRel Q.before],
    SameDeck P.before Q.before k → Nonempty (P.before ≃r Q.before)

/-- Add a bottom and a top, use reconstruction two points higher, then
cancel both extra bounds. There must be room for at least one k-card. -/
theorem descend_two {m k : ℕ} (lo : k ≤ m) (upper : Reconstructs k (m+2)) :
    Reconstructs k m := by
  intro P Q dp dq h
  have lifted := (single_deck_addBounds_iff P.before Q.before lo).mpr h
  obtain ⟨e⟩ := upper (capped P).toCausalSet (capped Q).toCausalSet lifted
  exact cancel_bound_iso e

theorem ordinary_five (rows : RowsChecked) {m : ℕ} (lo : 5 ≤ m) (hi : m ≤ 9) :
    Reconstructs 5 m := by
  have eight : Reconstructs 5 8 := directed_interior rows (Or.inl rfl)
  have nine : Reconstructs 5 9 := directed_interior rows (Or.inr rfl)
  have six : Reconstructs 5 6 := descend_two (by decide) eight
  have seven : Reconstructs 5 7 := descend_two (by decide) nine
  have five : Reconstructs 5 5 := descend_two (by decide) seven
  interval_cases m <;> assumption

theorem single_five (rows : RowsChecked) {n : ℕ} (lo : 5 ≤ n) (hi : n ≤ 11)
    (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (h : SameDeck A.before B.before 5) : Nonempty (A.before ≃r B.before) := by
  by_cases small : n ≤ 9
  · exact ordinary_five rows lo small A.toCausalSet B.toCausalSet h
  exact directed_five rows (by omega) A B h

def reducedSizes : Set ℕ :=
  {n | 5 ≤ n ∧ ∃ (A B : BoundedCausalSet (Fin n)) (_ : DecidableRel A.before)
    (_ : DecidableRel B.before), SameDeck A.before B.before 5 ∧ ¬IsoOrDual A.before B.before}

/-- At the first collision both interiors are connected. One extra card
position separates the two orders by a gap of sixteen in a reversal-invariant bin. -/
theorem sharp_witness :
    let A := pathPoset 5 false
    let B := pathPoset 5 true
    SameFiveInvariants A B ∧
      (∀ j : ℕ, j ≤ 5 → SameDeck A.before B.before j) ∧
      InteriorConnected A ∧ InteriorConnected B ∧
      ¬IsoOrDual A.before B.before ∧ ¬SameDeck A.before B.before 6 ∧
      ((evenCompCardCount B.before 6 : ℤ) - (evenCompCardCount A.before 6 : ℤ)).natAbs = 16 := by
  obtain ⟨_,gap,apart,ne⟩ := pathPoset_exact_k_plus_1_separation 5 (by decide)
  exact ⟨pathPoset_same_five_invariants 5 (by decide),bounded_path_decks 5,
    pathPoset_interior_connected 5 (by decide) false,
    pathPoset_interior_connected 5 (by decide) true,ne,apart,gap⟩

theorem twelve : 12 ∈ CollisionSizes 5 :=
  ⟨pathPoset 5 false,pathPoset 5 true,inferInstance,inferInstance,sharp_witness.1,
    fun j => sharp_witness.2.1 j (Nat.le_of_lt_succ j.isLt),sharp_witness.2.2.2.2.1⟩

theorem reduced_threshold (rows : RowsChecked) : IsLeast reducedSizes 12 := by
  constructor
  · obtain ⟨A,B,da,db,_,hd,ne⟩ := twelve
    exact ⟨by decide,A,B,da,db,hd ⟨5,by decide⟩,ne⟩
  · rintro n ⟨lo,A,B,da,db,h,ne⟩
    by_contra! small
    exact ne (Or.inl (single_five rows lo (by omega) A B h))

theorem ordinary_threshold (rows : RowsChecked) : IsLeast (OrdinarySizes 5) 10 := by
  constructor
  · exact ordinary_of_causal (m := 10) twelve
  · rintro m ⟨lo,P,Q,dp,dq,h,ne⟩
    by_contra! small
    exact ne (Or.inl (ordinary_five rows lo (by omega) P Q h))

#print axioms four_scores
#print axioms directed_interior
#print axioms descend_two
#print axioms ordinary_five
#print axioms sharp_witness
#print axioms reduced_threshold
#print axioms ordinary_threshold

end ThreeProblems.FiveOrder
