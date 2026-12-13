import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.LinkAudit
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAsym.HoleScore

/-! An explicit logarithmic threshold for matchings in every vertex link. -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.LinkAudit

open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem uniform_link_forces {n r : ℕ} {G : Family (Fin n)} (hn : 0 < n)
    (P : Fin n → Family (Fin n)) (row : ∀ x, LinkPacking G x (P x))
    (size : ∀ x, (P x).card = r) (threshold : 4*n*7^r ≤ 8^r) : ¬ PoonenNonFC G := by
  intro h
  apply h
  refine ⟨fun _ => 1,fun _ => by norm_num,⟨⟨0,hn⟩,by norm_num⟩,?_⟩
  intro B st
  have count := quarter_holes st r P row size (by simpa using threshold)
  have freq := FCAsym.uniform_test_score st (fun w => mem_upper w B) count
  change 0 ≤ ∑ x, (1 : ℝ)*(frequencyRow B x : ℝ)
  simp only [one_mul]
  exact_mod_cast freq

theorem exists_matching_small {n r : ℕ} {G : Family (Fin n)} (hn : 0 < n)
    (nonfc : PoonenNonFC G) (size : 4*n*7^r ≤ 8^r) :
    ∃ x, ∀ P : Family (Fin n), LinkPacking G x P → P.card < r := by
  by_contra! large
  choose P packed plentiful using large
  choose R sub exactSize using fun x => exists_subset_card_eq (plentiful x)
  have valid (x) : LinkPacking G x (R x) := by
    refine ⟨fun t ht => (packed x).1 t (sub x ht),?_⟩
    exact fun t ht q hq ne => (packed x).2 t (sub x ht) q (sub x hq) ne
  exact uniform_link_forces hn R valid exactSize size nonfc

end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.LinkAudit
