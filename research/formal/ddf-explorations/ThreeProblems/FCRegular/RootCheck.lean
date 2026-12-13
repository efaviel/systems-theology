import FCRegular.TriMasks

/-! Entrywise replay of rooted colors from distinct nine-point block masks. -/

namespace ThreeProblems.FCRegular.Triangle

def rootCheck (enc : ℕ → ℕ) (r : Row) : Bool :=
  decide r.blocks.Nodup && r.blocks.all (fun a => decide (a < 512)) &&
    points.all fun i => points.all fun j => decide (i = j) ||
      decide (enc (rawSignature r.blocks i j) = cell r i j)

theorem rootCheck_spec {enc : ℕ → ℕ} {r : Row} (h : rootCheck enc r = true) :
    (∀ a ∈ r.blocks, a < 512) ∧ ∀ i j : Fin 9, i ≠ j →
      enc (name (trim (ThreeProblems.FCExact.Catalogue.unpack 10 r.blocks) i.castSucc) j.castSucc - 2)
        = cell r i j := by
  simp only [rootCheck,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  refine ⟨h.1.2,?_⟩
  intro i j hij
  have hi : i ∈ points := by fin_cases i <;> decide
  have hj : j ∈ points := by fin_cases j <;> decide
  rw [name_raw _ _ _ h.1.1 h.1.2]
  exact (h.2 i hi j hj).resolve_left hij

end ThreeProblems.FCRegular.Triangle
