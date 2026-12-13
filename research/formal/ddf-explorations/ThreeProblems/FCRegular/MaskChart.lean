import FCRegular.FingerprintMasks

/-! Bridge from an ordinary block row and its packed rooted colors to a certified removal. -/

namespace ThreeProblems.FCRegular.Fingerprint

open ThreeProblems.FCSearch ThreeProblems.FCExact.Catalogue ThreeProblems.FCRegular.Triangle

def maskCheck (enc : ℕ → ℕ) (r : Row) : Bool :=
  decide r.blocks.Nodup && r.blocks.all (fun a => decide (a < 512)) &&
    points.all fun i => points.all fun j => decide (i = j) ||
      decide (enc (rawKey r.blocks i j) = cell r i j)

def projected (enc : ℕ → ℕ) (g : ℕ → ℕ) : TriangleChart where
  key := fun H v => enc (key H v)
  invariant := fun e H v => congrArg enc (invariant e H v)
  arc := fun _ a b => (g a).testBit b = true

theorem mask_admitted {enc g : ℕ → ℕ} {r : Row} (roots : maskCheck enc r = true)
    (edges : rowCheck 0 g r = true) (rank : r.level = 0) :
    (projected enc g).Admitted (unpack 9 r.blocks) 0 := by
  simp only [maskCheck,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at roots
  have hpoint (i : Fin 9) : i ∈ points := by fin_cases i <;> decide
  have frame (i j : Fin 9) (hij : i ≠ j) :
      (projected enc g).rooted (unpack 9 r.blocks) i j = cell r i j := by
    change enc (key (trim ((unpack 9 r.blocks).image _) i.castSucc) j.castSucc) = _
    rw [old_rows _ roots.1.2,key_masks _ roots.1.1 roots.1.2]
    exact (roots.2 i (hpoint i) j (hpoint j)).resolve_left hij
  obtain ⟨active,doomed⟩ := rowCheck_spec edges
  obtain ⟨ne,sep⟩ := doomed rank.symm
  constructor
  · intro l hl i j hij
    rw [frame _ _ hij,frame _ _ hij.symm]
    exact active (Nat.zero_le _) i j hij
  · refine ⟨r.u,r.v,ne,?_⟩
    rw [frame _ _ ne,frame _ _ ne.symm]
    intro t h1 h2
    change (g (cell r r.u r.v)).testBit t = true at h1
    change (g (cell r r.v r.u)).testBit t = true at h2
    have he := congrArg (fun w : ℕ => w.testBit t) sep
    simp [Nat.testBit_and,h1,h2] at he

#print axioms mask_admitted

end ThreeProblems.FCRegular.Fingerprint
