import FCExact.Catalogue

/-! Transfer between adjacent ground-set sizes and the published threshold. -/

namespace ThreeProblems.FCExact.Catalogue

open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem small_mask_map {n a : Nat} (h : a < 2^n) :
    (maskSet n a).map Fin.castSuccEmb = maskSet (n+1) a := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have bit := Nat.testBit_lt_two_pow h
    simp [bit, Finset.mem_map, Fin.castSucc_ne_last]
  · simp

theorem lift_positive {n : Nat} {row : List Nat} (bounds : ∀ a ∈ row, a < 2^n)
    (red : ¬ HasDeficientExtension (unpack n row)) :
    ¬ HasDeficientExtension (unpack (n+1) row) := by
  intro bad
  apply red
  apply pullback_deficient Fin.castSuccEmb _ bad
  intro s hs
  obtain ⟨a,ha,rfl⟩ := mem_maskFamily.mp hs
  exact mem_maskFamily.mpr ⟨a,ha,(small_mask_map (bounds a ha)).symm⟩

theorem empty_covers_upper {n k : Nat} (base : Covers n k []) : fcFour n ≤ k := by
  rw [fc_four_forcing_threshold]
  intro G hG hk bad
  obtain ⟨H,hHG,hH⟩ := Finset.exists_subset_card_eq hk
  obtain ⟨_,h,_⟩ := base H (fun s hs => hG s (hHG hs)) hH (deficient_subset hHG bad)
  exact List.not_mem_nil h

#print axioms empty_covers_upper

end ThreeProblems.FCExact.Catalogue
