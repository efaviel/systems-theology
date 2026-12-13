import Mathlib

/-! Integer combinations of rooted observations which isolate individual vertices
can be transported by first, second and directed edge moments. -/

namespace ThreeProblems.Core.RootedBasis

open scoped BigOperators

variable {I V : Type*} [Fintype I] [Fintype V]

/-- A linear combination of integer-valued observations at a vertex. -/
def mix (A : I → V → ℤ) (c : I → ℤ) (v : V) : ℤ := ∑ i, c i * A i v

def total (f : V → ℤ) : ℤ := ∑ v, f v

def dot (f g : V → ℤ) : ℤ := ∑ v, f v * g v

/-- The two tests have ordered roots, joined by an edge of the relation. -/
def edge (r : V → V → Prop) [DecidableRel r] (f g : V → ℤ) : ℤ :=
  ∑ v, ∑ w, if r v w then f v * g w else 0

noncomputable def point (u : V) (v : V) : ℤ := by
  classical
  exact if v = u then 1 else 0

theorem total_mix (A : I → V → ℤ) (c : I → ℤ) :
    total (mix A c) = ∑ i, c i * total (A i) := by
  classical
  simp only [total, mix, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem dot_mix (A : I → V → ℤ) (c d : I → ℤ) :
    dot (mix A c) (mix A d) = ∑ i, ∑ j, (c i * d j) * dot (A i) (A j) := by
  classical
  simp only [dot, mix, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro v _
  ring

private theorem reorder (F : I → V → V → ℤ) :
    (∑ i, ∑ v, ∑ w, F i v w) = ∑ v, ∑ w, ∑ i, F i v w := by
  calc
    _ = ∑ v, ∑ i, ∑ w, F i v w := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

private theorem edge_mix_left (r : V → V → Prop) [DecidableRel r]
    (A : I → V → ℤ) (c : I → ℤ) (g : V → ℤ) :
    edge r (mix A c) g = ∑ i, c i * edge r (A i) g := by
  classical
  let F (i : I) (v w : V) := c i * (if r v w then A i v * g w else 0)
  calc
    _ = ∑ v, ∑ w, ∑ i, F i v w := by
      unfold edge mix
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : r v w <;> simp [F, h, Finset.sum_mul, mul_assoc]
    _ = ∑ i, ∑ v, ∑ w, F i v w := (reorder F).symm
    _ = _ := by simp only [edge, F, Finset.mul_sum]

private theorem edge_mix_right (r : V → V → Prop) [DecidableRel r]
    (A : I → V → ℤ) (f : V → ℤ) (d : I → ℤ) :
    edge r f (mix A d) = ∑ i, d i * edge r f (A i) := by
  classical
  let F (i : I) (v w : V) := d i * (if r v w then f v * A i w else 0)
  calc
    _ = ∑ v, ∑ w, ∑ i, F i v w := by
      unfold edge mix
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : r v w <;> simp [F, h, Finset.mul_sum, mul_left_comm]
    _ = ∑ i, ∑ v, ∑ w, F i v w := (reorder F).symm
    _ = _ := by simp only [edge, F, Finset.mul_sum]

theorem edge_mix (r : V → V → Prop) [DecidableRel r] (A : I → V → ℤ) (c d : I → ℤ) :
    edge r (mix A c) (mix A d) = ∑ i, ∑ j, (c i * d j) * edge r (A i) (A j) := by
  rw [edge_mix_left]
  simp only [edge_mix_right, Finset.mul_sum, mul_assoc]

@[simp] theorem total_point (u : V) : total (point u) = 1 := by
  classical
  simp [total, point]

@[simp] theorem dot_point (u v : V) :
    dot (point u) (point v) = (by classical exact if u = v then 1 else 0) := by
  classical
  by_cases h : u = v <;> simp [dot, point, h, eq_comm]

@[simp] theorem edge_point (r : V → V → Prop) [DecidableRel r] (u v : V) :
    edge r (point u) (point v) = if r u v then 1 else 0 := by
  classical
  have h (a b : V) : (if r a b then point u a * point v b else 0) =
      if a = u then (if b = v then (if r u v then 1 else 0) else 0) else 0 := by
    by_cases ha : a = u <;> by_cases hb : b = v <;> simp [point, ha, hb]
  simp [edge, h]

/-- Positivity of z(z-1) on the integers turns two observed moments into a singleton. -/
theorem point_of_unit_moments (f : V → ℤ) (hf : total f = 1) (hff : dot f f = 1) :
    ∃ v : V, f = point v := by
  classical
  have hp (v : V) : 0 ≤ f v * f v - f v := by
    by_cases h : 0 < f v
    · have h' : 0 ≤ f v - 1 := by omega
      nlinarith [mul_nonneg h.le h']
    · have h' : f v - 1 ≤ 0 := by omega
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt h) h']
  have hs : ∑ v, (f v * f v - f v) = 0 := by
    rw [Finset.sum_sub_distrib]
    change dot f f - total f = 0
    rw [hf, hff, sub_self]
  have hz (v : V) : f v = 0 ∨ f v = 1 := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hp v)).mp hs v (Finset.mem_univ _)
    have hmul : f v * (f v - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hmul with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  obtain ⟨v, hv⟩ : ∃ v, f v = 1 := by
    by_contra! hn
    have h0 (v : V) : f v = 0 := (hz v).resolve_right (hn v)
    simp [total, h0] at hf
  have hrest : ∑ w ∈ Finset.univ.erase v, f w = 0 := by
    have h := Finset.sum_erase_add (s := (Finset.univ : Finset V)) f (Finset.mem_univ v)
    change ∑ v, f v = 1 at hf
    omega
  refine ⟨v, funext fun w => ?_⟩
  by_cases he : w = v
  · simpa [he, point] using hv
  · have hw : w ∈ (Finset.univ : Finset V).erase v := by simp [he]
    have hpos (i : V) (_hi : i ∈ (Finset.univ : Finset V).erase v) : 0 ≤ f i := by
      rcases hz i with hi | hi <;> omega
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hpos).mp hrest w hw
    simpa [point, he] using h0

/-- Full integer observability in the first order and equal low moments imply
an isomorphism to an arbitrary order on the same number of vertices. -/
theorem recover {n : ℕ} (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]
    (A B : I → Fin n → ℤ)
    (ht : ∀ i, total (A i) = total (B i))
    (hd : ∀ i j, dot (A i) (A j) = dot (B i) (B j))
    (he : ∀ i j, edge r (A i) (A j) = edge s (B i) (B j))
    (span : ∀ x, ∃ c : I → ℤ, mix A c = point x) :
    ∃ e : Fin n ≃ Fin n, ∀ x y, r x y ↔ s (e x) (e y) := by
  classical
  choose c hc using span
  have T (x) : total (mix B (c x)) = 1 := by
    calc
      _ = total (mix A (c x)) := by simp only [total_mix, ht]
      _ = 1 := by rw [hc, total_point]
  have D (x y) : dot (mix B (c x)) (mix B (c y)) = if x=y then 1 else 0 := by
    calc
      _ = dot (mix A (c x)) (mix A (c y)) := by simp only [dot_mix, hd]
      _ = _ := by
        rw [hc x, hc y, dot_point]
        by_cases hxy : x = y <;> simp [hxy]
  have E (x y) : edge r (point x) (point y) = edge s (mix B (c x)) (mix B (c y)) := by
    rw [← hc x, ← hc y]
    simp only [edge_mix, he]
  choose p hp using fun x => point_of_unit_moments (mix B (c x)) (T x) (by simpa using D x x)
  have hinj : Function.Injective p := by
    intro x y h
    by_contra hxy
    have z := D x y
    rw [hp x, hp y, h, dot_point] at z
    simp [hxy] at z
  let e : Fin n ≃ Fin n := Equiv.ofBijective p ⟨hinj, Finite.surjective_of_injective hinj⟩
  refine ⟨e, fun x y => ?_⟩
  change r x y ↔ s (p x) (p y)
  have z := E x y
  rw [hp x, hp y, edge_point, edge_point] at z
  by_cases hx : r x y <;> by_cases hy : s (p x) (p y) <;> simp_all

#print axioms recover

end ThreeProblems.Core.RootedBasis
