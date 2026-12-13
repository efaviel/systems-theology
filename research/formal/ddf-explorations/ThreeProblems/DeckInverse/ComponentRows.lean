import Mathlib.Tactic

/-! Algebraic steps in the extension-row proof for path components
of comparability graphs. -/
namespace DeckInverse.ComponentRows

/-- In a transitive relation, the direction from a body point to
an attached external point is forced by an adjacent leg. -/
theorem forced_direction {α : Type*} (r : α → α → Prop)
    (trans : ∀ {a b c}, r a b → r b c → r a c) {a b x : α}
    (bodyLeg : r a b) (bodyOutside : r a x ∨ r x a) (outsideLeg : ¬r x b) :
    r a x := bodyOutside.resolve_right (fun xa => outsideLeg (trans xa bodyLeg))

/-- Two systems of whole-component rows agree if the raw marked counts
agree and the contribution of proper subcopies depends only on rows
of larger components. The row index can encode an entire marked order. -/
theorem extension_rows_unique {ι κ : Type*} (size : ι → ℕ) (L : ℕ)
    (bound : ∀ i, size i ≤ L) (P Q : ι → κ → ℤ)
    (correction : (ι → κ → ℤ) → ι → κ → ℤ)
    (depends : ∀ V W i, (∀ t, size i < size t → V t = W t) →
      correction V i = correction W i)
    (raw : ∀ i j, P i j + correction P i j = Q i j + correction Q i j) :
    P = Q := by
  funext i
  generalize hn : L - size i = n
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    have known : correction P i = correction Q i := by
      apply depends
      intro t ht
      have below : L - size t < n := by have := bound t; omega
      exact ih _ below t rfl
    funext j
    have same := raw i j
    rw [known] at same
    omega

/-- Two different proposed outer types of multiplicity above
the exterior moment budget cannot both leave a module of size at most k. -/
theorem outer_size_budget (u d h : ℕ) (hu : 0 < u) (hd : 1 ≤ d) (large : d ≤ h) :
    d + u < (2*u+1)*h := by
  have mult : u ≤ u*d := by simpa using Nat.mul_le_mul_left u hd
  have monotone := Nat.mul_le_mul_left (2*u+1) large
  nlinarith

end DeckInverse.ComponentRows

#print axioms DeckInverse.ComponentRows.forced_direction
#print axioms DeckInverse.ComponentRows.extension_rows_unique
#print axioms DeckInverse.ComponentRows.outer_size_budget

