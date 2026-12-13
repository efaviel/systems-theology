import FCStructure.Coverage
import FCStructure.Patterns

/-!
# Unconditional bounds from local four-set configurations

The six-point upper bound uses the exhaustive edge-mask check and 24 verified
weight certificates. The lower witnesses are the four blocks through one point
on five vertices and the six-point seed from Wave 14. The deletion inequality
then propagates integer bounds to ten points.
-/

namespace ThreeProblems.FCStructure

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def cutTest {n : ℕ} (H : Family (Fin n)) (i : Fin n) : Family (Fin n) :=
  Finset.univ.filter fun s => i ∉ s ∨ ∃ g ∈ H, i ∈ g ∧ g ⊆ s

theorem cut_stable {n : ℕ} (H : Family (Fin n)) (i : Fin n) : StableTest H (cutTest H i) := by
  have mem (s : Finset (Fin n)) :
      s ∈ cutTest H i ↔ i ∉ s ∨ ∃ g ∈ H, i ∈ g ∧ g ⊆ s := by simp [cutTest]
  have join : ∀ a ∈ cutTest H i, ∀ b ∈ cutTest H i, a ∪ b ∈ cutTest H i := by
    intro a ha b hb
    rw [mem] at ha hb ⊢
    rcases ha with ha | ⟨g,hg,hi,hga⟩
    · rcases hb with hb | ⟨g,hg,hi,hgb⟩
      · exact Or.inl (by simp [ha,hb])
      · exact Or.inr ⟨g,hg,hi,hgb.trans Finset.subset_union_right⟩
    · exact Or.inr ⟨g,hg,hi,hga.trans Finset.subset_union_left⟩
  refine ⟨join, ?_⟩
  intro a ha g hg
  apply join a ha
  rw [mem]
  by_cases hi : i ∈ g
  · exact Or.inr ⟨g,hg,hi,Finset.Subset.refl g⟩
  · exact Or.inl hi

theorem lower_by_cut {n b : ℕ} (H : Family (Fin n)) (m : Fin n → ℕ)
    (unif : FourUniform H) (size : H.card = b)
    (neg : ∀ x, ∑ i, (m i : ℤ) * frequencyRow (cutTest H i) x < 0) : b+1 ≤ fcFour n := by
  by_contra! small
  have h := (fc_four_forcing_threshold n b).mp (by omega) H unif size.ge
  exact h ((deficient_extension_iff_strict_separator _).mpr ⟨n,_,m,cut_stable H,neg⟩)

theorem fcFour_five : fcFour 5 = 5 := by
  apply le_antisymm
  · rw [fc_four_forcing_threshold]
    intro H hu hc hdef
    have sub : H ⊆ (Finset.univ : Finset (Fin 5)).powersetCard 4 := by
      intro g hg
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hu g hg⟩
    have eq := Finset.eq_of_subset_of_card_le sub (by
      rw [Finset.card_powersetCard]
      simpa using hc)
    rw [eq] at hdef
    exact completeFive ((deficient_extension_iff_strict_separator _).mp hdef)
  · exact lower_by_cut (b := 4) (([15,23,27,29].map (decode 5)).toFinset)
      ![3,2,2,2,2] (by unfold FourUniform; decide +kernel) (by decide +kernel) (by decide +kernel)

theorem fcFour_six : fcFour 6 = 7 := by
  apply le_antisymm
  · rw [fc_four_forcing_threshold]
    intro G hu hc hdef
    obtain ⟨H,hsub,hs⟩ := Finset.exists_subset_card_eq hc
    have hsep := subfamily_and_vertex_deletion_preserve_nonFC.1 hsub
      ((deficient_extension_iff_strict_separator _).mp hdef)
    obtain ⟨e,x,hx,he⟩ := representative_exists H (fun g hg => hu g (hsub hg)) hs
    have hbad := relabel_separator e hsep
    rw [he] at hbad
    exact every_pattern x hx hbad
  · exact lower_by_cut (b := 6) (([15,23,27,39,43,53].map (decode 6)).toFinset)
      ![752,545,395,267,256,256] (by unfold FourUniform; decide +kernel)
        (by decide +kernel) (by decide +kernel)

theorem six_point_deletion_bounds :
    fcFour 7 ≤ 15 ∧ fcFour 8 ≤ 29 ∧ fcFour 9 ≤ 51 ∧ fcFour 10 ≤ 84 := by
  have h7 : fcFour 7 ≤ 15 := deletion_bound fcFour_six.le (by decide) (by decide)
  have h8 : fcFour 8 ≤ 29 := deletion_bound h7 (by decide) (by decide)
  have h9 : fcFour 9 ≤ 51 := deletion_bound h8 (by decide) (by decide)
  have h10 : fcFour 10 ≤ 84 := deletion_bound h9 (by decide) (by decide)
  exact ⟨h7, h8, h9, h10⟩

theorem fcFour_ten_upper : fcFour 10 ≤ 84 := six_point_deletion_bounds.2.2.2

#print axioms fcFour_five
#print axioms fcFour_six
#print axioms fcFour_ten_upper

end ThreeProblems.FCStructure
