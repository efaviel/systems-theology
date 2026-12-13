import Mathlib.Tactic

/-! # Aligning two unordered branch profiles -/

namespace DeckFork

variable {ι R : Type*} [CommRing R] [IsDomain R] [CharZero R]

private theorem scalar_pair {a b c d : R}
    (first : a+b=c+d) (second : a*a+b*b=c*c+d*d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have prod : a*b=c*d := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : R) ≠ 0)
    calc
      2*(a*b) = (a+b)^2-(a*a+b*b) := by ring
      _ = (c+d)^2-(c*c+d*d) := by rw [first,second]
      _ = 2*(c*d) := by ring
  have roots : (a-c)*(a-d)=0 := by
    calc
      (a-c)*(a-d) = a*(a-(c+d))+c*d := by ring
      _ = a*(a-(a+b))+a*b := by rw [←first,←prod]
      _ = 0 := by ring
  obtain h | h := mul_eq_zero.mp roots
  · have e := sub_eq_zero.mp h
    exact Or.inl ⟨e,add_left_cancel (e ▸ first)⟩
  · have e := sub_eq_zero.mp h
    exact Or.inr ⟨e,add_left_cancel (e ▸ first.trans (add_comm c d))⟩

omit [CharZero R] in
private theorem propagate (a b c d : ι → R) (p : ι) (different : a p ≠ b p)
    (pa : a p=c p) (pb : b p=d p) (first : ∀ i, a i+b i=c i+d i)
    (cross : ∀ i, a p*a i+b p*b i=c p*c i+d p*d i) : a=c ∧ b=d := by
  have eqA (i : ι) : a i=c i := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr different)
    calc
      (a p-b p)*a i = (a p*a i+b p*b i)-b p*(a i+b i) := by ring
      _ = (c p*c i+d p*d i)-b p*(c i+d i) := by rw [cross,first]
      _ = (a p-b p)*c i := by rw [←pa,←pb]; ring
  exact ⟨funext eqA,funext fun i => add_left_cancel ((eqA i) ▸ first i)⟩

/-- The mixed moments against one distinguishing test suffice for all coordinates. -/
theorem align_of_pivot (a b c d : ι → R) (p : ι) (different : a p ≠ b p)
    (first : ∀ i, a i+b i=c i+d i)
    (cross : ∀ i, a p*a i+b p*b i=c p*c i+d p*d i) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  obtain pair | pair := scalar_pair (first p) (cross p)
  · exact Or.inl (propagate a b c d p different pair.1 pair.2 first cross)
  · exact Or.inr (propagate a b d c p different pair.1 pair.2
      (fun i => (first i).trans (add_comm ..)) (fun i => (cross i).trans (add_comm ..)))

/-- First and same-branch second moments identify the pair up to a single
swap, even for an infinite family of coordinates or two identical profiles. -/
theorem align_of_moments (a b c d : ι → R)
    (first : ∀ i, a i+b i=c i+d i)
    (second : ∀ i j, a i*a j+b i*b j=c i*c j+d i*d j) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  classical
  by_cases h : ∃ i, a i ≠ b i
  · obtain ⟨p,hp⟩ := h
    exact align_of_pivot a b c d p hp first (second p)
  · have same (i : ι) : a i=b i := by by_contra ne; exact h ⟨i,ne⟩
    have eqs (i : ι) : a i=c i ∧ b i=d i := by
      obtain pair | pair := scalar_pair (first i) (second i i)
      · exact pair
      · exact ⟨(same i).trans pair.2,(same i).symm.trans pair.1⟩
    exact Or.inl ⟨funext fun i => (eqs i).1,funext fun i => (eqs i).2⟩

private theorem uncast {a b : ι → ℕ} (h : (fun i => (a i : ℤ)) = (fun i => (b i : ℤ))) :
    a=b := by
  funext i
  exact Int.ofNat_inj.mp (congrFun h i)

theorem alignNat_of_pivot (a b c d : ι → ℕ) (p : ι) (different : a p ≠ b p)
    (first : ∀ i, a i+b i=c i+d i)
    (cross : ∀ i, a p*a i+b p*b i=c p*c i+d p*d i) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  obtain h | h := align_of_pivot (fun i => (a i : ℤ)) (fun i => (b i : ℤ))
    (fun i => (c i : ℤ)) (fun i => (d i : ℤ)) p (by exact_mod_cast different)
    (fun i => by exact_mod_cast first i) (fun i => by exact_mod_cast cross i)
  · exact Or.inl ⟨uncast h.1,uncast h.2⟩
  · exact Or.inr ⟨uncast h.1,uncast h.2⟩

theorem alignNat_of_moments (a b c d : ι → ℕ)
    (first : ∀ i, a i+b i=c i+d i)
    (second : ∀ i j, a i*a j+b i*b j=c i*c j+d i*d j) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  obtain h | h := align_of_moments (fun i => (a i : ℤ)) (fun i => (b i : ℤ))
    (fun i => (c i : ℤ)) (fun i => (d i : ℤ))
    (fun i => by exact_mod_cast first i) (fun i j => by exact_mod_cast second i j)
  · exact Or.inl ⟨uncast h.1,uncast h.2⟩
  · exact Or.inr ⟨uncast h.1,uncast h.2⟩

#print axioms alignNat_of_moments

end DeckFork

