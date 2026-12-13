import Core.DyadicFeatures
import Core.RootedSpectral

/-! Source-side integer certificates for resolving three-point marker classes
in the ordinary directed nine-deck. -/

namespace ThreeProblems.Core.RootedDyadic

open DeckFork RootedSpectral
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {n : ℕ} {I J : Type*} [Fintype I]
variable {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]

/-- Masks at powers of two can determine individual points in a three-point
marker class. An integral mask works without a class-size bound. -/
theorem nine (hn : 9 ≤ n) (deck : SameDeck r s 9)
    {d : I → ℕ} {m : J → ℕ} (W : ∀ i, RootProbe (d i)) (H : ∀ a, RootProbe (m a))
    (small : ∀ i, d i ≤ 3) (cheap : ∀ a, m a ≤ 2)
    (cert : ∀ x, ∃ (c : I → ℤ) (t : ℕ),
      (t=0 ∨ (RootedDiagonal.markerFiber (valQ r H) x).card ≤ 3) ∧
      ∀ y, ∑ i, c i * atRoot r (W i) y = if y=x then (2:ℤ)^t else 0) :
    ∃ e : Fin n ≃ Fin n, ∀ x y, r x y ↔ s (e x) (e y) := by
  let A (i : I) (x : Fin n) := atRoot r (W i) x
  let B (i : I) (x : Fin n) := atRoot s (W i) x
  have spans := SelectorSpan.of_scaled_rows A (fun x => by
    obtain ⟨c,t,_,h⟩ := cert x
    exact ⟨c,(2:ℤ)^t,by positivity,h⟩)
  have obs := observations deck hn W H (fun i j => by have := small i; have := small j; omega)
    (fun a i j => by have := cheap a; have := small i; have := small j; omega)
  obtain ⟨e,points⟩ := DyadicFeatures.recover A B (valQ r H) (valQ s H)
    obs.totals obs.gram obs.marked cert
  exact ⟨e, RootedEdges.recover r s _ _ e spans points obs.edges⟩

#print axioms nine

end ThreeProblems.Core.RootedDyadic
