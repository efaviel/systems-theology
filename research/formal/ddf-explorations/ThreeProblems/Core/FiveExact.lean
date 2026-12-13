import Core.FiveConsequences
import Core.FiveChecked8
import Core.FiveChecked9

/-! Exact reconstruction thresholds at deck size five. -/

namespace ThreeProblems.FiveOrder

open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

theorem all_rows : RowsChecked := ⟨checked8,checked9⟩

/-- The single directed five-deck determines every bounded order with
five through eleven events, including its orientation. -/
theorem bare_five {n : ℕ} (lo : 5 ≤ n) (hi : n ≤ 11)
    (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (h : SameDeck A.before B.before 5) : Nonempty (A.before ≃r B.before) :=
  single_five all_rows lo hi A B h

/-- The ordinary directed five-deck has the same first bounded collision
size as the full invariant package. Its witness is inequivalent even up to reversal. -/
theorem reduced_exact_five : IsLeast reducedSizes 12 :=
  reduced_threshold all_rows

/-- For arbitrary strict orders the first collision is two events smaller. -/
theorem bare_ordinary_five {m : ℕ} (lo : 5 ≤ m) (hi : m ≤ 9) : Reconstructs 5 m :=
  ordinary_five all_rows lo hi

theorem ordinary_exact_five : IsLeast (DeckLocal.Deletion.OrdinarySizes 5) 10 :=
  ordinary_threshold all_rows

/-- Larger decks determine the five-deck whenever at least one such card exists. -/
theorem bounded_higher {n k : ℕ} (budget : 5 ≤ k) (lo : k ≤ n) (hi : n ≤ 11)
    (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (h : SameDeck A.before B.before k) : Nonempty (A.before ≃r B.before) :=
  bare_five (budget.trans lo) hi A B (DeckLocal.sameDeck_down h lo budget)

theorem bare_six {n : ℕ} (lo : 6 ≤ n) (hi : n ≤ 11)
    (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (h : SameDeck A.before B.before 6) : IsoOrDual A.before B.before :=
  Or.inl (bounded_higher (by decide) lo hi A B h)

theorem five_deck_floor {n : ℕ} (hc : n ∈ CollisionSizes 5) : 12 ≤ n := by
  have lo := collisionSizes_ge_k_add_three 5 n hc
  obtain ⟨A,B,da,db,_,hd,ne⟩ := hc
  exact reduced_exact_five.2 (show n ∈ reducedSizes from
    ⟨by omega,A,B,da,db,hd ⟨5,by decide⟩,ne⟩)

theorem connected_twelve : 12 ∈ ConnectedCollisionSizes 5 :=
  ⟨pathPoset 5 false,pathPoset 5 true,inferInstance,inferInstance,sharp_witness.1,
    fun j => sharp_witness.2.1 j (Nat.le_of_lt_succ j.isLt),sharp_witness.2.2.2.2.1,
    sharp_witness.2.2.1,sharp_witness.2.2.2.1⟩

theorem exact_five :
    sInf (CollisionSizes 5) = 12 ∧ sInf (ConnectedCollisionSizes 5) = 12 := by
  refine ⟨le_antisymm (Nat.sInf_le twelve) (five_deck_floor (Nat.sInf_mem ⟨_,twelve⟩)),
    le_antisymm (Nat.sInf_le connected_twelve) ?_⟩
  have hw := Nat.sInf_mem (show (ConnectedCollisionSizes 5).Nonempty from ⟨_,connected_twelve⟩)
  obtain ⟨A,B,da,db,hf,hd,ne,_,_⟩ := hw
  exact five_deck_floor ⟨A,B,da,db,hf,hd,ne⟩

#print axioms all_rows
#print axioms bare_five
#print axioms reduced_exact_five
#print axioms bare_ordinary_five
#print axioms ordinary_exact_five
#print axioms bounded_higher
#print axioms bare_six
#print axioms exact_five

end ThreeProblems.FiveOrder
