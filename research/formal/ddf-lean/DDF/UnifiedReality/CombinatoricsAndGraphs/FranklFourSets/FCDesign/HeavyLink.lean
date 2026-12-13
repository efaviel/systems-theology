import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAsym.Quadratic

/-! A family of distinct pairs has only two possible global shapes if every
three edges are either mutually disjoint or have a common point. -/

namespace FCDesign.HeavyLink

open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {α : Type} [DecidableEq α]

theorem pair_inter {a b : Finset α} (ha : a.card = 2) (hb : b.card = 2) (ne : a ≠ b) :
    (a ∩ b).card ≤ 1 := by
  by_contra! bad
  have left : a ∩ b = a := eq_of_subset_of_card_le inter_subset_left (by omega)
  have right : a ∩ b = b := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact ne (left.symm.trans right)

theorem matching_or_star (P : Family α) (pairs : ∀ e ∈ P, e.card = 2)
    (localShape : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → b ≠ c → a ≠ c →
      (Disjoint a b ∧ Disjoint b c ∧ Disjoint a c) ∨ ∃ r ∈ a, r ∈ b ∧ r ∈ c) :
    (∀ a ∈ P, ∀ b ∈ P, a ≠ b → Disjoint a b) ∨ ∃ r, ∀ a ∈ P, r ∈ a := by
  classical
  by_cases h : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → Disjoint a b
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨a,ha,b,hb,ne,meet⟩ := h
    have hit : ∃ r ∈ a, r ∈ b := by
      by_contra! none
      exact meet (disjoint_left.mpr none)
    obtain ⟨r,ra,rb⟩ := hit
    refine ⟨r,?_⟩
    intro c hc
    by_cases ac : a = c
    · exact ac ▸ ra
    by_cases bc : b = c
    · exact bc ▸ rb
    rcases localShape a ha b hb c hc ne bc ac with dis | ⟨u,ua,ub,uc⟩
    · exact (meet dis.1).elim
    · have eq := card_le_one.mp (pair_inter (pairs _ ha) (pairs _ hb) ne)
        r (mem_inter.mpr ⟨ra,rb⟩) u (mem_inter.mpr ⟨ua,ub⟩)
      exact eq ▸ uc

end FCDesign.HeavyLink
