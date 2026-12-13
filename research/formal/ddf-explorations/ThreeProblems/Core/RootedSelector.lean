import Core.RootedBasis
import DeckFork.Observations

/-! Reconstruction when low-order rooted observations integrally generate the
singleton indicators. The condition is imposed on one order only. -/

namespace ThreeProblems.Core.RootedSelector

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.Core.RootedBasis
open DeckFork

variable {I : Type*} [Fintype I]
variable {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]

/-- A rooted test with d free vertices observes at most d+1 positions. -/
noncomputable def values (r : Fin n → Fin n → Prop) [DecidableRel r]
    {d : I → ℕ} (W : ∀ i, RootProbe (d i)) (i : I) (x : Fin n) : ℤ :=
  atRoot r (W i) x

/-- An integral span of low-order pattern counts identifying every vertex
suffices for exact order reconstruction against an arbitrary deck mate. -/
theorem recover_of_integer_features (deck : SameDeck r s k) (hkn : k ≤ n)
    (b : ℕ) {d : I → ℕ} (W : ∀ i, RootProbe (d i)) (budget : 2 + 2*b ≤ k)
    (small : ∀ i, d i ≤ b)
    (selectors : ∀ x, ∃ c : I → ℤ, mix (values r W) c = point x) :
    ∃ e : Fin n ≃ Fin n, ∀ x y, r x y ↔ s (e x) (e y) := by
  apply RootedBasis.recover r s (values r W) (values s W) _ _ _ selectors
  · intro i
    exact rootTotal_eq deck hkn (W i) (by have := small i; omega)
  · intro i j
    exact sameRootPair_eq deck hkn (W i) (W j) (by have := small i; have := small j; omega)
  · intro i j
    exact edgePair_eq deck hkn (W i) (W j) (by have := small i; have := small j; omega)

#print axioms recover_of_integer_features

end ThreeProblems.Core.RootedSelector
