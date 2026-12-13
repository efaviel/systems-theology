import FCRegular.MaskChart

/-! Packed row checks for successive projected triangle graphs. -/

namespace ThreeProblems.FCRegular.Fingerprint

open ThreeProblems.FCSearch ThreeProblems.FCExact.Catalogue ThreeProblems.FCRegular.Triangle

def projectedLayers (enc : ℕ → ℕ) (g : ℕ → ℕ → ℕ) : TriangleChart :=
  { projected enc (g 0) with arc := fun k a b => (g k a).testBit b = true }

theorem mask_admitted_at {enc : ℕ → ℕ} {g : ℕ → ℕ → ℕ} {r : Row}
    (roots : maskCheck enc r = true)
    (edges : ∀ l ≤ r.level,rowCheck l (g l) r = true) :
    (projectedLayers enc g).Admitted (unpack 9 r.blocks) r.level := by
  simp only [maskCheck,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at roots
  have hpoint (i : Fin 9) : i ∈ points := by fin_cases i <;> decide
  have frame (i j : Fin 9) (hij : i ≠ j) :
      (projectedLayers enc g).rooted (unpack 9 r.blocks) i j = cell r i j := by
    change enc (key (trim ((unpack 9 r.blocks).image _) i.castSucc) j.castSucc) = _
    rw [old_rows _ roots.1.2,key_masks _ roots.1.1 roots.1.2]
    exact (roots.2 i (hpoint i) j (hpoint j)).resolve_left hij
  constructor
  · intro l hl i j hij
    rw [frame _ _ hij,frame _ _ hij.symm]
    exact (rowCheck_spec (edges l hl)).1 hl i j hij
  · obtain ⟨hne,hzero⟩ := (rowCheck_spec (edges r.level (le_refl _))).2 rfl
    refine ⟨r.u,r.v,hne,?_⟩
    rw [frame _ _ hne,frame _ _ hne.symm]
    intro t h1 h2
    change (g r.level (cell r r.u r.v)).testBit t = true at h1
    change (g r.level (cell r r.v r.u)).testBit t = true at h2
    have he := congrArg (fun w : ℕ => w.testBit t) hzero
    simp [Nat.testBit_and,h1,h2] at he

#print axioms mask_admitted_at

end ThreeProblems.FCRegular.Fingerprint
