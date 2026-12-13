import FCSearch.PairAssembly
import FCSearch.PairChecked
import FCSearch.RootChain
import FCPositive.PairCover

/-! The two low-degree deletion roots and the regular branch determine the
ten-point threshold from the smaller catalogue bounds and positive sources. -/

namespace ThreeProblems.FCSearch

open ThreeProblems.FCDual ThreeProblems.FCExact.Catalogue
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

theorem threshold_from_paired_deletions
    (c13 : Covers 9 13 Seven.bases)
    (p7 : Priority.SevenPositive) (p8 : Priority.EightPositive FCBulk.smallEightIDs)
    (regular : ∀ H : Blocks 10, FourUniform H → H.card = 20 → HasDeficientExtension H →
      (∀ i, vertexDegree H i = 8) → False) : fcFour 10 = 20 := by
  have c14 := RootChain.step14 (by simpa only [RootChain.thirteen_roots] using c13)
  have c15 := RootChain.step15 c14
  have roots : PairAssembly.Classified := by
    intro d cases H u m bad
    rcases cases with rfl | rfl
    · obtain ⟨a,ha,e⟩ := c14 H u m bad
      exact ⟨a,Or.inl ⟨rfl,RootChain.fourteen_roots ▸ ha⟩,e⟩
    · obtain ⟨a,ha,e⟩ := c13 H u m bad
      exact ⟨a,Or.inr ⟨rfl,ha⟩,e⟩
  have low := PairAssembly.low_branch FCPositive.pairSides_cover roots
    PairedRows.side_order PairedRows.anchor_sizes (PairedRows.all_done p7 p8)
  apply threshold_from_least_branches (RootChain.cap c15)
    _ (low 6 (Or.inl rfl)) (low 7 (Or.inr rfl)) regular
  intro H x u _ degree _ U card D
  apply five_from_priority p7 (fun i hi => p8 i (List.mem_append_left _ hi)) H x u degree
  obtain ⟨a,ha,e⟩ := c15 _ U card D
  exact ⟨a,RootChain.fifteen_in_five a ha,e⟩

#print axioms threshold_from_paired_deletions
end ThreeProblems.FCSearch
