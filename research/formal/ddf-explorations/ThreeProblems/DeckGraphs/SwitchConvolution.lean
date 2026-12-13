import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic

/-!
# The first possible difference for a two-port switch

The local marked card distributions are finite integer vectors. The
gluing operation is bilinear, and forgetting the ports makes a simultaneous
exchange on both sides invisible. The lemmas apply to both the sparse
matching and its complement inside an ordinal sum.
-/

namespace DeckGraphs.PortSwitch

open scoped BigOperators

variable {M N : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]

/-- A kernel applied to independently chosen local cards, graded by their sizes. -/
def coefficient (K : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (A : ℕ → M) (B : ℕ → N) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (k + 1), K (A i) (B (k - i))

/-- Simultaneous port exchange leaves the joined, unmarked card unchanged. -/
def Compatible (K : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (s : M → M) (t : N → N) : Prop :=
  ∀ x y, K (s x) (t y) = K x y

theorem antisymmetric_product (K : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (s : M → M) (t : N → N)
    (ht : Function.Involutive t) (h : Compatible K s t) (x : M) (y : N) :
    K (x - s x) (y - t y) = 2 * (K x y - K x (t y)) := by
  have hxy : K (s x) y = K x (t y) := by simpa only [ht y] using h x (t y)
  simp only [map_sub, LinearMap.sub_apply, hxy, h x y]
  ring

theorem signed_coefficient (K : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (s : M → M) (t : N → N)
    (ht : Function.Involutive t) (h : Compatible K s t)
    (A : ℕ → M) (B : ℕ → N) (k : ℕ) :
    coefficient K (fun i => A i - s (A i)) (fun j => B j - t (B j)) k =
      2 * (coefficient K A B k - coefficient K A (fun j => t (B j)) k) := by
  unfold coefficient
  simp only [antisymmetric_product K s t ht h]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]

theorem agreement_below (K : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (s : M → M) (t : N → N)
    (h : Compatible K s t) (A : ℕ → M) (B : ℕ → N) (a b k : ℕ)
    (hA : ∀ i < a, s (A i) = A i) (hB : ∀ j < b, t (B j) = B j)
    (hk : k < a + b) :
    coefficient K A B k = coefficient K A (fun j => t (B j)) k := by
  apply Finset.sum_congr rfl
  intro i hi
  have hir := Finset.mem_range.mp hi
  dsimp only
  by_cases hi' : i < a
  · simpa only [hA i hi'] using (h (A i) (B (k-i))).symm
  · rw [hB _ (by omega)]

theorem first_coefficient (K : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (s : M → M) (t : N → N)
    (ht : Function.Involutive t) (h : Compatible K s t)
    (A : ℕ → M) (B : ℕ → N) (a b : ℕ)
    (hA : ∀ i < a, s (A i) = A i) (hB : ∀ j < b, t (B j) = B j) :
    2 * (coefficient K A B (a+b) - coefficient K A (fun j => t (B j)) (a+b)) =
      K (A a - s (A a)) (B b - t (B b)) := by
  rw [← signed_coefficient K s t ht h A B]
  unfold coefficient
  rw [Finset.sum_eq_single a]
  · simp
  · intro i hi hne
    have hir := Finset.mem_range.mp hi
    by_cases hi' : i < a
    · simp [hA i hi']
    · simp [hB _ (by omega : a+b-i < b)]
  · simp

end DeckGraphs.PortSwitch
