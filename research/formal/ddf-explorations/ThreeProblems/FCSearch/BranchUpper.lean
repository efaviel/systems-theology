import FCSearch.Twenty
import FCExact.Consequences

/-! Reduction of the ten-point threshold to the four possible minimum degrees. -/

namespace ThreeProblems.FCSearch

open ThreeProblems.FCDual ThreeProblems.FCExact.Catalogue
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

/-- Coverage of the nine-point deletion is required only at the minimum-degree
point chosen from an arbitrary twenty-block subfamily. -/
def DegreeBranch (d : Nat) : Prop :=
  ∀ (H : Blocks 10) (x : Fin 10), FourUniform H → H.card = 20 → vertexDegree H x = d →
    FourUniform (deleteVertexFamily x H) → (deleteVertexFamily x H).card = 20 - d →
    HasDeficientExtension (deleteVertexFamily x H) → ¬ HasDeficientExtension H

def LeastDegreeBranch (d : Nat) : Prop :=
  ∀ (H : Blocks 10) (x : Fin 10), FourUniform H → H.card = 20 → vertexDegree H x = d →
    (∀ z, d ≤ vertexDegree H z) → FourUniform (deleteVertexFamily x H) →
    (deleteVertexFamily x H).card = 20 - d → HasDeficientExtension (deleteVertexFamily x H) →
    ¬ HasDeficientExtension H

theorem threshold_from_least_branches (cap : fcFour 9 ≤ 16)
    (five : LeastDegreeBranch 5) (six : LeastDegreeBranch 6) (seven : LeastDegreeBranch 7)
    (regular : ∀ H : Blocks 10, FourUniform H → H.card = 20 → HasDeficientExtension H →
      (∀ z, vertexDegree H z = 8) → False) : fcFour 10 = 20 := by
  obtain ⟨_, _, _, _, _, _, _, lower, _⟩ := frankl_fc4_10_ge_20_and_recurrence_lifts
  have limit := (fc_four_forcing_threshold 9 16).mp cap
  refine le_antisymm ?_ lower
  rw [fc_four_forcing_threshold]
  intro G hu card deficient
  obtain ⟨H,sub,h20⟩ := Finset.exists_subset_card_eq card
  have u : FourUniform H := fun g hg => hu g (sub hg)
  have bad := deficient_subset sub deficient
  obtain ⟨x,least,avg⟩ := (fourUniform_degree_sum_and_min_degree H u).2 (by decide)
  obtain ⟨delcard,unif,obs⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 x H
  have D := (deficient_extension_iff_strict_separator _).mpr
    (obs ((deficient_extension_iff_strict_separator H).mp bad))
  have U := unif u
  have hi : vertexDegree H x ≤ 8 := by omega
  have lo : 5 ≤ vertexDegree H x := by
    by_contra! small
    exact limit _ U (by omega) D
  by_cases r : vertexDegree H x = 8
  · exact regular H u h20 bad (regular_of_min_eight H u h20 (fun z => by have := least z; omega))
  by_cases f : vertexDegree H x = 5
  · exact five H x u h20 f (fun z => f ▸ least z) U (by omega) D bad
  by_cases s : vertexDegree H x = 6
  · exact six H x u h20 s (fun z => s ▸ least z) U (by omega) D bad
  exact seven H x u h20 (by omega) (fun z => by have := least z; omega) U (by omega) D bad

theorem threshold_from_degree_branches (cap : fcFour 9 ≤ 16)
    (five : DegreeBranch 5) (six : DegreeBranch 6) (seven : DegreeBranch 7)
    (regular : ∀ H : Blocks 10, FourUniform H → H.card = 20 → HasDeficientExtension H →
      (∀ z, vertexDegree H z = 8) → False) : fcFour 10 = 20 :=
  threshold_from_least_branches cap (fun H x u m v _ => five H x u m v)
    (fun H x u m v _ => six H x u m v) (fun H x u m v _ => seven H x u m v) regular

#print axioms threshold_from_degree_branches
end ThreeProblems.FCSearch
