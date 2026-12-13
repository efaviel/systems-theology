import DeckLocal.OverlapsDeck
import DeckLocal.OverlapsBranches

/-! Directed deck recognition of the orders with two overlapping longest chains. -/

namespace DeckLocal.Overlaps.Branches

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

/-- The ordinary directed deck recovers the entire asymmetric two-branch
order, with both leaf counts arbitrary. At l=6 the anchors have seven
vertices, their overlap has six, and the theorem uses nine-point cards. -/
theorem reconstruct {l u v k : ℕ} (long : 2 ≤ l) (budget : l+3 ≤ k)
    (size : k ≤ l+2+u+v) {s : Vertex l u v → Vertex l u v → Prop} [DecidableRel s]
    (deck : SameDeck (branchRel l u v) s k) : Nonempty (branchRel l u v ≃r s) := by
  have room : Fintype.card (Fin (l+1)) + 2 ≤ k := by simpa [Nat.add_assoc] using budget
  obtain ⟨e,_,_⟩ := overlapping_pair_iso deck size (pattern l) room
    (branchRule l long) (coherent l u v long) _ _ (distinct l u v) (exactly_two l u v long)
  exact ⟨e⟩

/-- The seven-point anchors share six vertices. There is no upper
bound on the number of vertices, and either leaf set may be empty. -/
theorem nine_reconstructs {u v : ℕ} (size : 9 ≤ 8+u+v)
    {s : Vertex 6 u v → Vertex 6 u v → Prop} [DecidableRel s]
    (deck : SameDeck (branchRel 6 u v) s 9) : Nonempty (branchRel 6 u v ≃r s) :=
  reconstruct (by decide) (by decide) size deck

end DeckLocal.Overlaps.Branches

#print axioms DeckLocal.Overlaps.Branches.reconstruct
#print axioms DeckLocal.Overlaps.Branches.nine_reconstructs
