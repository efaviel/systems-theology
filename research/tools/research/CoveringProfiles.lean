import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Powerset

/-!
# Row bounds for pairwise binary comparison suites

A row selects one Boolean value at each decision. For each two distinct
decisions the suite must exhibit all four ordered outcomes. The bound below
allows arbitrary suites, since complementing selected columns makes the first
row uniformly false. The construction includes such a Raw row from the start.
-/

namespace CoveringProfiles

open Finset

variable {m n r k : ℕ}

def Covers (a : Fin r → Fin n → Bool) : Prop :=
  ∀ i j, i ≠ j → ∀ x y : Bool, ∃ t, a t i = x ∧ a t j = y

def support (a : Fin (m+1) → Fin n → Bool) (i : Fin n) : Finset (Fin m) :=
  univ.filter fun t => a t.succ i = true

/-- Every ordered pair of distinct columns has a positive witness outside
the other support. The all-false row cannot serve as that witness. -/
theorem separates {a : Fin (m+1) → Fin n → Bool} (h : Covers a)
    (raw : ∀ i, a 0 i = false) {i j} (ne : i ≠ j) : ¬support a i ⊆ support a j := by
  obtain ⟨t,hi,hj⟩ := h i j ne true false
  cases t using Fin.cases with
  | zero => simp [raw] at hi
  | succ t =>
    exact Finset.not_subset.mpr ⟨t, by simp [support, hi], by simp [support, hj]⟩

/-- Sperner's bound for suites with the first row fixed to Raw. -/
theorem raw_bound {a : Fin (m+1) → Fin n → Bool} (h : Covers a)
    (raw : ∀ i, a 0 i = false) : n ≤ m.choose (m / 2) := by
  have inj : Function.Injective (support a) := by
    intro i j eq
    by_contra ne
    exact separates h raw ne (le_of_eq eq)
  have anti : IsAntichain (· ⊆ ·) (↑(univ.image (support a)) : Set (Finset (Fin m))) := by
    intro s hs t ht ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    exact separates h raw (fun e => ne (congrArg (support a) e))
  simpa [card_image_of_injective _ inj] using anti.sperner

def normalize (a : Fin (m+1) → Fin n → Bool) (t : Fin (m+1)) (i : Fin n) : Bool :=
  a t i != a 0 i

private theorem toggle (x b : Bool) : ((x != b) != b) = x := by
  cases x <;> cases b <;> rfl

theorem normalize_covers {a : Fin (m+1) → Fin n → Bool} (h : Covers a) :
    Covers (normalize a) := by
  intro i j ne x y
  obtain ⟨t,hi,hj⟩ := h i j ne (x != a 0 i) (y != a 0 j)
  exact ⟨t, by rw [normalize, hi, toggle], by rw [normalize, hj, toggle]⟩

/-- No distinguished row is required for the bound. -/
theorem capacity {a : Fin (m+1) → Fin n → Bool} (h : Covers a) :
    n ≤ m.choose (m / 2) :=
  raw_bound (normalize_covers h) (by intro i; simp [normalize])

theorem twelve_row_bound {a : Fin 12 → Fin n → Bool} (h : Covers a) : n ≤ 462 :=
  (capacity (m := 11) h).trans (by decide)

theorem six_row_bound {a : Fin 6 → Fin n → Bool} (h : Covers a) : n ≤ 10 :=
  (capacity (m := 5) h).trans (by decide)

/-- Use one Raw row followed by the incidence matrix of the selected sets. -/
def matrix (s : Fin n → Finset (Fin m)) (t : Fin (m+1)) (i : Fin n) : Bool :=
  Fin.cases false (fun j => decide (j ∈ s i)) t

/-- Distinct equal-sized supports of size strictly above half realize all four outcomes. -/
theorem majority_covers {s : Fin n → Finset (Fin m)} (inj : Function.Injective s)
    (size : ∀ i, (s i).card = k) (large : m < 2*k) : Covers (matrix s) := by
  have diff {i j} (ne : i ≠ j) : ∃ t, t ∈ s i ∧ t ∉ s j :=
    Finset.not_subset.mp (fun sub => ne (inj (eq_of_subset_of_card_le sub (by simp [size]))))
  intro i j ne x y
  cases x <;> cases y
  · exact ⟨0,rfl,rfl⟩
  · obtain ⟨t,hj,hi⟩ := diff ne.symm
    exact ⟨t.succ, by simp [matrix,hi], by simp [matrix,hj]⟩
  · obtain ⟨t,hi,hj⟩ := diff ne
    exact ⟨t.succ, by simp [matrix,hi], by simp [matrix,hj]⟩
  · have hu := (s i ∪ s j).card_le_univ
    rw [Fintype.card_fin] at hu
    have eq := card_union_add_card_inter (s i) (s j)
    rw [size,size] at eq
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (s i ∩ s j).card by omega)
    obtain ⟨hi,hj⟩ := mem_inter.mp ht
    exact ⟨t.succ, by simp [matrix,hi], by simp [matrix,hj]⟩

theorem majority_suite (large : m < 2*k) (room : n ≤ m.choose k) :
    ∃ a : Fin (m+1) → Fin n → Bool, Covers a ∧ ∀ i, a 0 i = false := by
  let layer := univ.powersetCard k (α := Fin m)
  have enough : Fintype.card (Fin n) ≤ Fintype.card layer := by
    simpa [layer, card_powersetCard] using room
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le enough
  let s : Fin n → Finset (Fin m) := fun i => e i
  have inj : Function.Injective s := fun _ _ eq => e.injective (Subtype.ext eq)
  have size (i : Fin n) : (s i).card = k := (mem_powersetCard.mp (e i).property).2
  exact ⟨matrix s, majority_covers inj size large, fun _ => rfl⟩

def Sizes (n : ℕ) : Set ℕ :=
  {r | ∃ a : Fin r → Fin n → Bool, Covers a}

def RawSizes (n : ℕ) : Set ℕ :=
  {r | ∃ a : Fin r → Fin n → Bool, Covers a ∧ ∃ t, ∀ i, a t i = false}

/-- The adjacent capacity tests certify optimality even if the smaller suite
may use an arbitrary first row. -/
theorem optimal (two : 2 ≤ n) (lower : (m-1).choose ((m-1) / 2) < n)
    (large : m < 2*k) (room : n ≤ m.choose k) :
    IsLeast (Sizes n) (m+1) ∧ IsLeast (RawSizes n) (m+1) := by
  obtain ⟨a,h,raw⟩ := majority_suite large room
  have floor : ∀ r ∈ Sizes n, m+1 ≤ r := by
    rintro (_|r) ⟨b,hb⟩
    · obtain ⟨t,_⟩ := hb ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp) false false
      exact Fin.elim0 t
    · by_contra! small
      have inc := Nat.choose_le_choose (r / 2) (show r ≤ m-1 by omega)
      exact lower.not_ge ((capacity hb).trans (inc.trans (Nat.choose_le_middle _ _)))
  exact ⟨⟨⟨a,h⟩,fun r hr => floor r hr⟩,
    ⟨⟨a,h,0,raw⟩,fun r ⟨b,hb,_⟩ => floor r ⟨b,hb⟩⟩⟩

theorem minimum_743 : IsLeast (Sizes 743) 13 ∧ IsLeast (RawSizes 743) 13 :=
  optimal (m := 12) (k := 7) (by decide) (by decide) (by decide) (by decide)

theorem minimum_11 : IsLeast (Sizes 11) 7 ∧ IsLeast (RawSizes 11) 7 :=
  optimal (m := 6) (k := 4) (by decide) (by decide) (by decide) (by decide)

#print axioms capacity
#print axioms majority_suite
#print axioms minimum_743
#print axioms minimum_11

end CoveringProfiles
