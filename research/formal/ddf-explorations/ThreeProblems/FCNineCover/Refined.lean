import FCNineCover.Intersections

/-! # A second intersection count for a repeated thirteen-block signature -/

namespace ThreeProblems.FCNineCover

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual

def deepCode (weight : ℕ → ℕ) (A : List ℕ) : ℕ :=
  (A.map fun b => ((A.map fun a => weight (a &&& b) *
    (A.map fun c => weight (a &&& c)).sum).sum)^2).sum

def deepValue {n : ℕ} (F : Family (Fin n)) : ℕ :=
  ∑ b ∈ F, (∑ a ∈ F, 32^(a∩b).card * (∑ c ∈ F, 32^(a∩c).card))^2

theorem deep_rename {n : ℕ} (e : Equiv.Perm (Fin n)) (F : Family (Fin n)) :
    deepValue (rename e F) = deepValue F := by
  simp [deepValue, rename, ← Finset.map_inter]

def deepInvariant (n : ℕ) (weight : ℕ → ℕ)
    (hw : ∀ a b : ℕ, a < 2^n → b < 2^n → weight (a &&& b) = 32^(maskSet n (a &&& b)).card) :
    Invariant n where
  value := deepCode weight
  agrees := by
    have exactValue {A : List ℕ} (ha : Good n A) : deepCode weight A = deepValue (unpack n A) := by
      unfold deepCode deepValue
      rw [← sum_masks A ha]
      apply congrArg List.sum
      apply List.map_congr_left
      intro b hb
      rw [← sum_masks A ha]
      congr 2
      apply List.map_congr_left
      intro a hx
      rw [hw a b (ha.2 a hx) (ha.2 b hb), mask_inter, ← sum_masks A ha]
      congr 2
      apply List.map_congr_left
      intro c hc
      rw [hw a c (ha.2 a hx) (ha.2 c hc), mask_inter]
    intro A B ha hb e
    obtain ⟨p,h⟩ := e
    rw [exactValue ha, exactValue hb, ← h, deep_rename]

def refineAt {n : ℕ} (first second : Invariant n) (key : ℕ) : Invariant n where
  value A := if first.value A = key then second.value A else first.value A
  agrees := by
    intro A B ha hb e
    rw [first.agrees ha hb e, second.agrees ha hb e]

end ThreeProblems.FCNineCover
