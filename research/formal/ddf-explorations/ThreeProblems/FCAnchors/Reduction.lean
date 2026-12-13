import FCExact.Catalogue

/-! A table of point permutations reduces a list of anchors to smaller FC patterns. -/

namespace ThreeProblems.FCAnchors

open ThreeProblems.FCExact.Catalogue
open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def imageTest (patterns : Array (List ℕ)) (a : List ℕ) (code : ℕ) : Bool :=
  patterns[code >>> 36]?.any fun f =>
    valid 9 (code%2^36) && matchesRow 9 (code%2^36) a f false

theorem image_forces {patterns : Array (List ℕ)} {a : List ℕ} {code : ℕ}
    (h : imageTest patterns a code = true)
    (positive : ∀ f ∈ patterns, ¬HasDeficientExtension (maskFamily 9 f)) :
    ¬HasDeficientExtension (maskFamily 9 a) := by
  unfold imageTest at h
  cases hf : patterns[code >>> 36]? with
  | none => simp [hf] at h
  | some f =>
    rw [hf] at h
    obtain ⟨hv, hm⟩ := Bool.and_eq_true_iff.mp h
    intro bad
    exact positive f (Array.mem_of_getElem? hf)
      (deficient_subset (matches_subset hv hm) (deficient_rename (permutation hv) bad))

def checkRows (patterns : Array (List ℕ)) (residual : List (List ℕ)) :
    List (List ℕ) → List ℕ → Bool
  | [], [] => true
  | a::as, w::ws =>
    (residual.contains a || imageTest patterns a w) && checkRows patterns residual as ws
  | _, _ => false

theorem reduce_checked {patterns : Array (List ℕ)} {residual targets : List (List ℕ)}
    {w : List ℕ} (computed : checkRows patterns residual targets w = true)
    (positive : ∀ f ∈ patterns, ¬ HasDeficientExtension (maskFamily 9 f)) :
    ∀ a ∈ targets, a ∉ residual → ¬ HasDeficientExtension (maskFamily 9 a) := by
  induction targets generalizing w with
  | nil => simp
  | cons a rest ih =>
    cases w with
    | nil => simp [checkRows] at computed
    | cons c cs =>
      obtain ⟨ht, hrest⟩ := Bool.and_eq_true_iff.mp computed
      intro row hr hn
      rcases List.mem_cons.mp hr with rfl | hr
      · apply image_forces (code := c) _ positive
        simpa [hn] using ht
      · exact ih hrest row hr hn

end ThreeProblems.FCAnchors

