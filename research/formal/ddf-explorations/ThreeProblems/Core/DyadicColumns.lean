import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Three integer squares adding to a power of four descend together
modulo four. This bounds the support of dyadic orthogonal columns. -/

namespace ThreeProblems.Core.DyadicColumns

open scoped BigOperators

private theorem descend (a b c d : ℤ) (h : a^2+b^2+c^2=(2*d)^2) :
    a%2=0 ∧ b%2=0 ∧ c%2=0 := by
  have ha := Int.sq_emod_four a
  have hb := Int.sq_emod_four b
  have hc := Int.sq_emod_four c
  have hd : (2*d)^2 = 4*(d^2) := by ring
  rw [hd] at h
  omega

/-- Every coordinate of an integer point on the three-square sphere of
radius a power of two is divisible by the radius. -/
theorem divides (k : ℕ) (a b c : ℤ) (h : a^2+b^2+c^2=((2:ℤ)^k)^2) :
    (2:ℤ)^k ∣ a ∧ (2:ℤ)^k ∣ b ∧ (2:ℤ)^k ∣ c := by
  induction k generalizing a b c with
  | zero => simp
  | succ k ih =>
    have hn : a^2+b^2+c^2=(2*(2:ℤ)^k)^2 := by simpa [pow_succ, mul_comm] using h
    obtain ⟨ea,eb,ec⟩ := descend a b c _ hn
    obtain ⟨u,hu⟩ := (Int.dvd_iff_emod_eq_zero).2 ea
    obtain ⟨v,hv⟩ := (Int.dvd_iff_emod_eq_zero).2 eb
    obtain ⟨w,hw⟩ := (Int.dvd_iff_emod_eq_zero).2 ec
    rw [hu,hv,hw] at hn
    have sub : u^2+v^2+w^2=((2:ℤ)^k)^2 := by nlinarith only [hn]
    obtain ⟨du,dv,dw⟩ := ih _ _ _ sub
    rw [pow_succ',hu,hv,hw]
    exact ⟨mul_dvd_mul_left _ du,mul_dvd_mul_left _ dv,mul_dvd_mul_left _ dw⟩

/-- For a rational unit vector with at most three occupied positions, a
common power-of-two denominator already forces integral coordinates. -/
theorem integral_coordinates {V : Type*} [Fintype V] (v : V → ℚ) (k : ℕ)
    (dy : ∀ x, ∃ z : ℤ, (2:ℚ)^k * v x = z) (norm : ∑ x, v x ^ 2 = 1)
    (S : Finset V) (size : S.card ≤ 3) (outside : ∀ x, x ∉ S → v x = 0) :
    ∀ x, ∃ z : ℤ, v x = z := by
  classical
  choose z hz using dy
  have nz : (2:ℚ)^k ≠ 0 := by positivity
  have iz x (hx : x ∉ S) : z x = 0 := by
    have h := hz x
    rw [outside x hx,mul_zero] at h
    exact_mod_cast h.symm
  have inorm : ∑ x ∈ S, (z x)^2 = ((2:ℤ)^k)^2 := by
    have zz : ∑ x, ((z x : ℤ) : ℚ)^2 = ((2:ℚ)^k)^2 := calc
      _ = ∑ x, ((2:ℚ)^k)^2 * (v x)^2 := by
        apply Finset.sum_congr rfl
        intro x _
        rw [← hz x, mul_pow]
      _ = _ := by rw [← Finset.mul_sum,norm,mul_one]
    have zz' : ∑ x, (z x)^2 = ((2:ℤ)^k)^2 := by exact_mod_cast zz
    have cut : ∑ x ∈ S, (z x)^2 = ∑ x, (z x)^2 := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      simp [iz x hx]
    exact cut.trans zz'
  have allDiv : ∀ x ∈ S, (2:ℤ)^k ∣ z x := by
    intro x hx
    have lower := Finset.card_pos.mpr ⟨x,hx⟩
    interval_cases hcard : S.card
    · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp hcard
      have sq : (z a)^2+0^2+0^2=((2:ℤ)^k)^2 := by simpa using inorm
      rw [Finset.mem_singleton.mp hx]
      exact (divides k (z a) 0 0 sq).1
    · obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp hcard
      have sq : (z a)^2+(z b)^2+0^2=((2:ℤ)^k)^2 := by simpa [ab] using inorm
      have h := divides k (z a) (z b) 0 sq
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact h.1
      · exact h.2.1
    · obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp hcard
      have sq : (z a)^2+(z b)^2+(z c)^2=((2:ℤ)^k)^2 := by simpa [ab,ac,bc,add_assoc] using inorm
      have h := divides k (z a) (z b) (z c) sq
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact h.1
      · exact h.2.1
      · exact h.2.2
  intro x
  by_cases hx : x ∈ S
  · obtain ⟨a,ha⟩ := allDiv x hx
    refine ⟨a, mul_left_cancel₀ nz ?_⟩
    rw [hz x,ha]
    norm_cast
  · exact ⟨0,by simp [outside x hx]⟩

#print axioms divides
#print axioms integral_coordinates

end ThreeProblems.Core.DyadicColumns
