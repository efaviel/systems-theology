import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckGraphs.Tables
import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckPaths.Rank

/-! # Partial isomorphisms covering all directed cards through seven, eight and nine -/

namespace DeckGraphs

open DeckPaths
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048
set_option Elab.async false
attribute [local instance 3000] Finset.decidableDforallFinset

section

variable {n : ℕ} [NeZero n] {r s : Fin n → Fin n → Prop}
  {L U : Finset (Fin n)} {a : ℕ} {φ : Finset (Fin n) → Equiv.Perm (Fin n)}
  {ψ : Finset (Fin n) → Finset (Fin n)}

private def Shape (q : Fin n → Fin n → Prop) (A B : Finset (Fin n)) : Prop :=
  ∀ x y, q x y ↔ (x = 0 ∧ y ≠ 0) ∨ (x ≠ 1 ∧ y = 1) ∨ (x ∈ A ∧ y ∈ B ∧ q x y)

private theorem comparison (hr : Shape r L U) (hs : Shape s L U)
    (e : Equiv.Perm (Fin n)) (f0 : e 0 = 0) (f1 : e 1 = 1)
    (pres : ∀ z, (e z ∈ L ↔ z ∈ L) ∧ (e z ∈ U ↔ z ∈ U))
    (x y : Fin n) (hit : x ∈ L → y ∈ U → (s (e x) (e y) ↔ r x y)) :
    s (e x) (e y) ↔ r x y := by
  have zero (z : Fin n) : e z = 0 ↔ z = 0 := by
    exact (show e z = 0 ↔ e z = e 0 by rw [f0]).trans e.injective.eq_iff
  have one (z : Fin n) : e z = 1 ↔ z = 1 := by
    exact (show e z = 1 ↔ e z = e 1 by rw [f1]).trans e.injective.eq_iff
  rw [hs, hr, ne_eq, ne_eq, zero, zero, one, one, (pres x).1, (pres y).2]
  exact or_congr Iff.rfl (or_congr Iff.rfl
    (and_congr_right fun hx => and_congr_right fun hy => hit hx hy))

private theorem lowerStrip (hr : Shape r L U) (hs : Shape s L U)
    (h : ∀ S ∈ subsets L a, φ S 0 = 0 ∧ φ S 1 = 1 ∧
       ∀ x, (φ S x ∈ L ↔ x ∈ L) ∧ (φ S x ∈ U ↔ x ∈ U))
    (inv : ∀ S ∈ subsets L a, ψ (S.image (φ S)) = S)
    (loc : ∀ S ∈ subsets L a, ∀ x ∈ S, ∀ y ∈ U, s (φ S x) (φ S y) ↔ r x y) :
    Strip r s L L a φ ψ := by
  refine ⟨fun S hS x => ⟨(h S hS).2.2 x |>.1, (h S hS).2.2 x |>.1⟩, inv, ?_⟩
  intro S hS x y hx _
  obtain ⟨h0,h1,hp⟩ := h S hS
  exact comparison hr hs (φ S) h0 h1 hp x y (fun u v => loc S hS x (hx u) y v)

private theorem upperStrip (hr : Shape r L U) (hs : Shape s L U)
    (h : ∀ S ∈ subsets U a, φ S 0 = 0 ∧ φ S 1 = 1 ∧
       ∀ x, (φ S x ∈ L ↔ x ∈ L) ∧ (φ S x ∈ U ↔ x ∈ U))
    (inv : ∀ S ∈ subsets U a, ψ (S.image (φ S)) = S)
    (loc : ∀ S ∈ subsets U a, ∀ x ∈ L, ∀ y ∈ S, s (φ S x) (φ S y) ↔ r x y) :
    Strip r s L U a φ ψ := by
  refine ⟨fun S hS => (h S hS).2.2, inv, ?_⟩
  intro S hS x y _ hy
  obtain ⟨h0,h1,hp⟩ := h S hS
  exact comparison hr hs (φ S) h0 h1 hp x y (fun u v => loc S hS x u y (hy v))

end

private theorem shape7 : ∀ b, Shape (r7 b) L7 U7 := by unfold Shape; decide +kernel
private theorem shape8 : ∀ b, Shape (r8 b) L8 U8 := by unfold Shape; decide +kernel

private theorem stripL7 : Strip (r7 false) (r7 true) L7 L7 3 φL7 ψL7 :=
  lowerStrip (shape7 false) (shape7 true) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem stripU7 : Strip (r7 false) (r7 true) L7 U7 3 φU7 ψU7 :=
  upperStrip (shape7 false) (shape7 true) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem stripL8 : Strip (r8 false) (r8 true) L8 L8 3 φL8 ψL8 :=
  lowerStrip (shape8 false) (shape8 true) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem stripU8 : Strip (r8 false) (r8 true) L8 U8 4 φU8 ψU8 :=
  upperStrip (shape8 false) (shape8 true) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem decks7 (j : ℕ) (hj : j ≤ 7) : SameDeck (r7 false) (r7 true) j :=
  rankDeck stripL7 stripU7 (by decide +kernel) hj

theorem decks8 (j : ℕ) (hj : j ≤ 8) : SameDeck (r8 false) (r8 true) j :=
  rankDeck stripL8 stripU8 (by decide +kernel) hj

private theorem shape9 : ∀ b, Shape (r9 b) L9 U9 := by unfold Shape; decide +kernel

private theorem stripL9 : Strip (r9 false) (r9 true) L9 L9 4 φL9 ψL9 :=
  lowerStrip (shape9 false) (shape9 true) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem stripU9 : Strip (r9 false) (r9 true) L9 U9 4 φU9 ψU9 :=
  upperStrip (shape9 false) (shape9 true) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem decks9 (j : ℕ) (hj : j ≤ 9) : SameDeck (r9 false) (r9 true) j :=
  rankDeck stripL9 stripU9 (by decide +kernel) hj

end DeckGraphs
