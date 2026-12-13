import Core.RootedExampleFourteen
import Core.RootedExampleProbe
import Core.RootedSpectral
import Core.SelectorSpan

/-! A fourteen-point order reconstructed from its ordinary directed nine-deck.
The finite calculation checks a single 14 by 14 point-feature certificate. -/

namespace ThreeProblems.Core.RootedExample.Fourteen

open ThreeProblems.Core
open DeckFork
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

/-- A single degree-class collision in this example can be resolved by one
additional rooted tree. The competitor can be any directed relation. -/
theorem reconstruct (s : Fin 14 → Fin 14 → Prop) [DecidableRel s] (deck : SameDeck before s 9) :
    ∃ e : Fin 14 ≃ Fin 14, ∀ x y, before x y ↔ s (e x) (e y) := by
  let W (i : Fin 14) : RootProbe (feature i).free := (feature i).probe
  let H (i : Fin 3) : RootProbe (marker i).free := (marker i).probe
  apply RootedSpectral.nine (by decide) deck W H (fun i => (feature_size i).2) marker_size
  · have values : RootedSpectral.valQ before W =
        fun i x => ((feature i).value before x : ℚ) := by
      funext i x
      exact congrArg (fun z : ℤ => (z : ℚ)) ((feature i).atRoot_probe before x)
    rw [values]
    apply SelectorSpan.of_scaled_rows (fun i x => (feature i).value before x)
    intro x
    refine ⟨coefficient x,scale x,ne_of_gt (positive_scale x),fun y => ?_⟩
    by_cases h : x=y <;> simp [selectors, h, eq_comm]
  · intro x y hx
    apply separate x y
    intro a
    simpa only [H, Tree.atRoot_probe] using hx a

#print axioms reconstruct

end ThreeProblems.Core.RootedExample.Fourteen
