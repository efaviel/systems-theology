import DeckLocal.FiberBounds
import DeckLocal.ComponentsClasses

/-! Recovering the ordinary matrix deck from labelled induced-embedding counts. -/
namespace DeckLocal.Fiber

open scoped Classical
open DeckLocal.Deletion
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

/-- On two carriers, equality of labelled counts of patterns of exactly j
vertices suffices for equality of the j-card multiset of isomorphism types. -/
theorem induced_of_count {α β : Type} [Fintype α] [Fintype β]
    (a : Rel α) (b : Rel β) (j : ℕ)
    (h : ∀ (θ : Type) [Fintype θ], Fintype.card θ = j → ∀ p : Rel θ, count p a = count p b) :
    induced a Finset.univ j = induced b Finset.univ j := by
  apply Components.induced_of_exact_counts
  intro θ _ p hj
  exact Int.ofNat_inj.mp (h θ hj p)

theorem sameDeck_of_through {α β : Type} [Fintype α] [Fintype β]
    {n k : ℕ} (ea : α ≃ Fin n) (eb : β ≃ Fin n) (a : Rel α) (b : Rel β)
    (h : Through a b k) : SameDeck (reindex ea a) (reindex eb b) k := by
  apply sameDeck_of_induced
  apply induced_of_count
  intro θ _ he t
  rw [count_iso_target t (reindexIso ea a),count_iso_target t (reindexIso eb b)]
  exact h θ he.le t

#print axioms sameDeck_of_through

end DeckLocal.Fiber

