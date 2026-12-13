import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Charging cubic vertices to leaves

A leaf determines its neighbor. If the charge arrives through a vertex of
degree two, the leaf fixes one unit there and leaves room for only one
other unit. Distinct cubic vertices therefore require distinct leaves.
-/

namespace FCProjection

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

def weightDegree (w : α → α → ℕ) (a : α) : ℕ := ∑ b, w a b

def ChargePath (w : α → α → ℕ) (x y : α) : Prop :=
  w x y = 1 ∨ ∃ b, w x b = 1 ∧ w b y = 1 ∧ x ≠ y ∧ weightDegree w b = 2

private theorem leaf_neighbor (w : α → α → ℕ) {y x z : α}
    (hy : weightDegree w y = 1) (hx : w y x = 1) (hz : w y z = 1) : x = z := by
  by_contra h
  have smaller : (∑ b ∈ ({x,z} : Finset α), w y b) ≤ weightDegree w y :=
    sum_le_sum_of_subset (subset_univ _)
  simp [h, hx, hz, hy] at smaller

private theorem middle_neighbor (w : α → α → ℕ) {b x z y : α}
    (hb : weightDegree w b = 2) (hx : w b x = 1) (hz : w b z = 1) (hy : w b y = 1)
    (hxy : x ≠ y) (hzy : z ≠ y) : x = z := by
  by_contra h
  have smaller : (∑ t ∈ ({x,z,y} : Finset α), w b t) ≤ weightDegree w b :=
    sum_le_sum_of_subset (subset_univ _)
  simp [h, hxy, hzy, hx, hz, hy, hb] at smaller

/-- At most one cubic vertex can charge a given leaf along an admissible path. -/
theorem chargePath_unique (w : α → α → ℕ) (symm : ∀ a b, w a b = w b a) {x z y : α}
    (hx : weightDegree w x = 3) (hz : weightDegree w z = 3) (hy : weightDegree w y = 1)
    (px : ChargePath w x y) (pz : ChargePath w z y) : x = z := by
  have flip {i j : α} (h : w i j = 1) : w j i = 1 := (symm j i).trans h
  rcases px with hx' | ⟨b, hxb, hby, hxy, hb⟩ <;>
    rcases pz with hz' | ⟨c, hzc, hcy, hzy, hc⟩
  · exact leaf_neighbor w hy (flip hx') (flip hz')
  · have he := leaf_neighbor w hy (flip hx') (flip hcy)
    rw [he] at hx
    omega
  · have he := leaf_neighbor w hy (flip hz') (flip hby)
    rw [he] at hz
    omega
  · have he := leaf_neighbor w hy (flip hby) (flip hcy)
    subst c
    exact middle_neighbor w hb (flip hxb) (flip hzc) hby hxy hzy

/-- Distinct degree-three vertices admit distinct degree-one recipients. -/
theorem cubic_count_le_leaf_count (w : α → α → ℕ) (symm : ∀ a b, w a b = w b a)
    (charge : ∀ a, weightDegree w a = 3 →
      ∃ y, weightDegree w y = 1 ∧ ChargePath w a y) :
    (univ.filter (fun a => weightDegree w a = 3)).card ≤
      (univ.filter (fun a => weightDegree w a = 1)).card := by
  classical
  let C : Finset α := univ.filter (fun a => weightDegree w a = 3)
  let L : Finset α := univ.filter (fun a => weightDegree w a = 1)
  have cubic (x : C) : weightDegree w x.val = 3 := (mem_filter.mp x.property).2
  have leaf (y : L) : weightDegree w y.val = 1 := (mem_filter.mp y.property).2
  have chooseLeaf (x : C) : ∃ y : L, ChargePath w x.val y.val := by
    obtain ⟨y, hy, hp⟩ := charge x.val (cubic x)
    exact ⟨⟨y, mem_filter.mpr ⟨mem_univ _,hy⟩⟩, hp⟩
  choose f hf using chooseLeaf
  have inj : Function.Injective f := by
    intro x z he
    apply Subtype.ext
    apply chargePath_unique w symm (cubic x) (cubic z) (leaf (f x)) (hf x)
    rw [he]
    exact hf z
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

/-- A weighted undirected graph with all degrees at most three and a charge
from every cubic vertex to a leaf has average degree at most two. -/
theorem chargeDegreeBound (w : α → α → ℕ) (symm : ∀ a b, w a b = w b a)
    (_zero : ∀ a, w a a = 0) (cap : ∀ a, weightDegree w a ≤ 3)
    (charge : ∀ a, weightDegree w a = 3 →
      ∃ y, weightDegree w y = 1 ∧ ChargePath w a y) :
    ∑ a, weightDegree w a ≤ 2 * Fintype.card α := by
  have count := cubic_count_le_leaf_count w symm charge
  have each (a : α) : weightDegree w a + (if weightDegree w a = 1 then 1 else 0) ≤
      2 + (if weightDegree w a = 3 then 1 else 0) := by
    have bound := cap a
    split_ifs <;> omega
  have hs := sum_le_sum (s := univ) (fun a _ => each a)
  simp only [sum_add_distrib, sum_boole, Nat.cast_id, sum_const, card_univ, nsmul_eq_mul] at hs
  omega

end FCProjection
