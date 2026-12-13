import FCNineCover.Seed

/-!
# Two possible deletion anchors in the minimum-degree-five slice

Thirteen four-sets have total degree 52. If every vertex has degree at least
five, at least two of the nine vertices have degree exactly five. Deleting
either gives an eight-block family, and their remaining seven-point cores
coincide after relabeling the two complements.
-/

namespace ThreeProblems.FCNineCover

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCExact.Catalogue

theorem two_minima (H : Family (Fin 9)) (hu : FourUniform H) (size : H.card = 13)
    (hd : ∀ i, 5 ≤ vertexDegree H i) :
    ∀ x : Fin 9, ∃ y : Fin 9, y ≠ x ∧ vertexDegree H y = 5 := by
  let low := Finset.univ.filter fun x => vertexDegree H x = 5
  have hv : (∑ _ : Fin 9, 6 : ℕ) ≤
      ∑ x : Fin 9, (vertexDegree H x + if vertexDegree H x = 5 then 1 else 0) := by
    apply Finset.sum_le_sum
    intro x _
    have hx5 := hd x
    by_cases hx : vertexDegree H x = 5 <;> simp [hx]; omega
  rw [Finset.sum_add_distrib, (fourUniform_degree_sum_and_min_degree H hu).1, size,
    ← Finset.card_filter] at hv
  have enough : 2 ≤ low.card := by
    dsimp only [low]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hv
    omega
  intro x
  have hrem : 0 < (low.erase x).card := by
    by_cases hm : x ∈ low
    · rw [Finset.card_erase_of_mem hm]
      omega
    · rw [Finset.erase_eq_of_notMem hm]
      omega
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hrem
  obtain ⟨ne,hm⟩ := Finset.mem_erase.mp hy
  exact ⟨y,ne,(Finset.mem_filter.mp hm).2⟩

theorem two_eight_deletions (rows : List (List ℕ)) (base : Covers 8 8 rows)
    (H : Family (Fin 9)) (hu : FourUniform H) (size : H.card = 13)
    (bad : HasDeficientExtension H) (hd : ∀ i, 5 ≤ vertexDegree H i)
    (x : Fin 9) (hx : vertexDegree H x = 5) :
    ∃ y : Fin 9, y ≠ x ∧ vertexDegree H y = 5 ∧
      Covered (deleteVertexFamily x H) rows ∧ Covered (deleteVertexFamily y H) rows := by
  obtain ⟨y,ne,hy⟩ := two_minima H hu size hd x
  have deleted (v : Fin 9) (he : vertexDegree H v = 5) : Covered (deleteVertexFamily v H) rows := by
    obtain ⟨card,ud,sd⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 v H
    exact base _ (ud hu) (by rw [card,size,he]) ((deficient_extension_iff_strict_separator _).2
      (sd ((deficient_extension_iff_strict_separator _).1 bad)))
  exact ⟨y,ne,hy,deleted x hx,deleted y hy⟩

end ThreeProblems.FCNineCover
