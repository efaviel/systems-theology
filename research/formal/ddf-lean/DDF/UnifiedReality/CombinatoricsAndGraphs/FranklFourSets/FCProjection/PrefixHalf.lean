import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.ProfileExclusions
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.LocalCharge
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.ModelRealization

/-!
# The half-prefix bound after removing the finite source configurations
-/

namespace FCProjection

open Finset
open FCDesign.SatelliteOrder
open FCAsym (deg)

theorem degree_sum_of_avoids {α : Type*} [Fintype α] [DecidableEq α] (w : α → α → ℕ)
    (symm : ∀ a b, w a b=w b a) (diag : ∀ a, w a a=0)
    (unit : ∀ a b, w a b≤2) (cap : ∀ a, weightDegree w a≤3)
    (avoid : AvoidsProfiles w) : (∑ x, weightDegree w x) ≤ 2*Fintype.card α :=
  degree_sum_of_obstructions w symm diag unit cap
    ⟨no_fork w symm diag cap avoid, no_touch w symm diag cap avoid,
      no_twoStep w symm diag cap avoid, no_long w symm diag cap avoid,
      no_triangle w avoid, no_square w symm diag cap avoid⟩

theorem half_of_no_sources {α : Type} [Fintype α] [DecidableEq α]
    {A : Finset (Finset α)} {S : Finset α}
    (triples : ∀ T ∈ A, T.card = 3) (sub : ∀ T ∈ A, T ⊆ S)
    (degree : ∀ x, deg A x ≤ 2)
    (absent : ∀ M ∈ sourceModels, ¬M.Occurs A) : 2*A.card ≤ S.card := by
  have avoid := avoids_of_no_sources triples degree absent
  have bound := degree_sum_of_avoids (TripleGraph.val (F := A)) TripleGraph.val_comm
    TripleGraph.val_self (TripleGraph.val_le_two triples)
    (TripleGraph.degree_le_three triples degree) avoid
  apply TripleGraph.half_of_sum_le triples sub
  simpa only [weightDegree, Fintype.card_coe] using bound

/-- Removing the distinguished triples of the selected common-satellite
copies leaves no modeled source, and restores the degree-two condition.
The retained triples are then counted inside their full source prefix. -/
theorem quarter_of_no_sources {n : ℕ} {κ : Type*} [DecidableEq κ]
    (G E : Blocks n) (F : ℕ → Blocks n) (S : ℕ → Finset (Fin n)) (v : ℕ → Fin n)
    (P : Finset κ) (shape : κ → Blocks n) (root : κ → Finset (Fin n)) (limit : κ → ℕ)
    (chosen : ∀ K ∈ P, root K ∈ shape K)
    (cap : ∀ K ∈ P, ((range n).filter fun p => shape K ⊆ F p).card ≤ limit K)
    (size : ∀ p < n, (S p).card ≤ p)
    (triples : ∀ p < n, ∀ T ∈ F p, T.card = 3)
    (source : ∀ p < n, ∀ T ∈ F p, T ⊆ S p)
    (degree : ∀ p < n, ∀ A ⊆ F p, (∀ K ∈ P, ¬shape K ⊆ A) → ∀ x, deg A x ≤ 2)
    (copies : ∀ p < n, ∀ A ⊆ F p, ∀ M ∈ sourceModels, M.Occurs A → ∃ K ∈ P, shape K ⊆ A)
    (cover : G ⊆ E ∪ (range n).biUnion fun p => (F p).image (insert (v p))) :
    4*G.card+n ≤ n^2+4*E.card+4*(∑ K ∈ P, limit K) := by
  apply quarter_of_clean_fibers G E F v P shape root limit chosen cap _ cover
  intro p hp A hA avoid
  apply (half_of_no_sources (fun T hT => triples p hp T (hA hT))
    (fun T hT => source p hp T (hA hT)) (degree p hp A hA avoid) ?_).trans (size p hp)
  intro M hM hocc
  obtain ⟨K,hK,inA⟩ := copies p hp A hA M hM hocc
  exact avoid K hK inA


end FCProjection
