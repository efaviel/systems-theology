import FCAsym.Sharper

/-!
# A density increment for vertex deletions

Optimizing the excess above a quadratic density gives one induced core on
which all deletion inequalities hold at once. This isolates the extra
structural information required for a four-point deletion argument.
-/

namespace FCAsym
open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def inside {α : Type} [DecidableEq α] (G : Family α) (V : Finset α) : ℕ :=
  (G.filter (· ⊆ V)).card

/-- A positive global excess survives on a core where every induced deletion
costs the full difference of the two quadratic baselines. -/
theorem density_core {n : ℕ} (G : Family (Fin n)) (a ε : ℝ)
    (large : (a + ε) * (n:ℝ)^2 ≤ G.card) :
    ∃ V : Finset (Fin n), ε*(n:ℝ)^2 ≤ (inside G V:ℝ) - a*(V.card:ℝ)^2 ∧
      ∀ W ⊆ V, a*((V.card:ℝ)^2 - (W.card:ℝ)^2) ≤ (inside G V:ℝ) - inside G W := by
  classical
  let excess (V : Finset (Fin n)) := (inside G V:ℝ) - a * (V.card:ℝ)^2
  obtain ⟨V,_,maximal⟩ := exists_max_image univ excess univ_nonempty
  have baseline := maximal (univ : Finset (Fin n)) (mem_univ _)
  have all : inside G univ = G.card := by simp [inside]
  change (inside G univ:ℝ) - a * ((univ : Finset (Fin n)).card:ℝ)^2 ≤
    (inside G V:ℝ) - a * (V.card:ℝ)^2 at baseline
  rw [all,card_univ,Fintype.card_fin] at baseline
  refine ⟨V,?_,?_⟩
  · nlinarith only [large,baseline]
  · intro W _
    have h := maximal W (mem_univ _)
    change (inside G W:ℝ) - a * (W.card:ℝ)^2 ≤
      (inside G V:ℝ) - a * (V.card:ℝ)^2 at h
    linarith only [h]

/-- Exact loss at any four-point deletion inside the selected core. -/
theorem four_deletion_core {n : ℕ} (G : Family (Fin n)) (ε : ℝ)
    (large : (1/4 + ε) * (n:ℝ)^2 ≤ G.card) :
    ∃ V : Finset (Fin n), ε/2*(n:ℝ)^2 ≤
        (inside G V:ℝ) - (1/4+ε/2)*(V.card:ℝ)^2 ∧
      ∀ S ⊆ V, S.card = 4 →
        (2+4*ε)*(V.card:ℝ) - (4+8*ε) ≤ (inside G V:ℝ) - inside G (V \ S) := by
  obtain ⟨V,excess,all⟩ := density_core G (1/4+ε/2) (ε/2) (by linarith only [large])
  refine ⟨V,excess,?_⟩
  intro S hS h4
  have h := all (V \ S) sdiff_subset
  have size : ((V \ S).card : ℝ) = (V.card:ℝ)-4 := by
    rw [card_sdiff_of_subset hS,Nat.cast_sub (card_le_card hS),h4]
    norm_num
  rw [size] at h
  linarith only [h]

#print axioms four_deletion_core

end FCAsym
