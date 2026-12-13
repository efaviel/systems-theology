import FCStructure.Incidence
import FCStructure.Bounds
import FCStructure.SixLocal

/-!
# Excluding equality in the deletion bound on seven points

If fourteen blocks survived, all seven deletions would have six blocks. By the
six-point classification each vertex would then have a partner meeting every
block together with it. The resulting undirected graph has degree one or two.
A vertex with two partners fixes all six blocks avoiding it and leaves too few
partners for the other points. Seven vertices cannot all have degree one.
-/

namespace ThreeProblems.FCStructure

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

theorem six_avoiding (H : Hyper) (hu : FourUniform H) (hc : H.card = 14)
    (sep : HasStrictSeparator H) :
    ∀ v, (avoid H v).card = 6 ∧ (partners H v).Nonempty := by
  have low (v : V) : 8 ≤ vertexDegree H v := by
    obtain ⟨he, hd, hs⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 v H
    by_contra! h
    exact (fc_four_forcing_threshold 6 7).mp fcFour_six.le _ (hd hu) (by omega)
      ((deficient_extension_iff_strict_separator _).mpr (hs sep))
  have eq (v : V) : vertexDegree H v = 8 := by
    by_contra h
    have lt : (∑ _ : V, 8 : ℕ) < ∑ x : V, vertexDegree H x :=
      Finset.sum_lt_sum (fun x _ => low x)
        ⟨v, Finset.mem_univ _, lt_of_le_of_ne (low v) (Ne.symm h)⟩
    rw [(fourUniform_degree_sum_and_min_degree H hu).1, hc] at lt
    norm_num [V] at lt
  intro v
  obtain ⟨he, hd, hs⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 v H
  have size : (deleteVertexFamily v H).card = 6 := by rw [he, hc, eq]
  obtain ⟨j,hj⟩ := six_common_point (hd hu) size (hs sep)
  constructor
  · have split : vertexDegree H v + (avoid H v).card = H.card :=
      Finset.card_filter_add_card_filter_not (s := H) (fun g => v ∈ g)
    rw [eq, hc] at split
    omega
  · refine ⟨v.succAbove j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succAbove_ne v j, ?_⟩⟩
    intro g hg
    by_cases hvg : v ∈ g
    · exact Or.inl hvg
    · have hm := hj (pullbackSet v g)
        (Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨hg,hvg⟩,rfl⟩)
      exact Or.inr (Finset.mem_filter.mp hm).2

theorem no_fourteen {H : Hyper} (hu : FourUniform H) (hc : H.card = 14)
    (sep : HasStrictSeparator H) : False := by
  have h := six_avoiding H hu hc sep
  exact impossible_partners hu h

theorem seven_point_bound : fcFour 7 ≤ 14 := by
  rw [fc_four_forcing_threshold]
  intro G hu hc hdef
  obtain ⟨H,hsub,hs⟩ := Finset.exists_subset_card_eq hc
  exact no_fourteen (fun g hg => hu g (hsub hg)) hs
    (subfamily_and_vertex_deletion_preserve_nonFC.1 hsub
      ((deficient_extension_iff_strict_separator _).mp hdef))

theorem improved_bounds : fcFour 8 ≤ 27 ∧ fcFour 9 ≤ 47 ∧ fcFour 10 ≤ 77 := by
  have h8 : fcFour 8 ≤ 27 := deletion_bound seven_point_bound (by decide) (by decide)
  have h9 : fcFour 9 ≤ 47 := deletion_bound h8 (by decide) (by decide)
  have h10 : fcFour 10 ≤ 77 := deletion_bound h9 (by decide) (by decide)
  exact ⟨h8,h9,h10⟩

theorem ten_point_bound : fcFour 10 ≤ 77 := improved_bounds.2.2

#print axioms seven_point_bound
#print axioms ten_point_bound

end ThreeProblems.FCStructure

