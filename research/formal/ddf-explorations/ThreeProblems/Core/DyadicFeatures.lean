import Core.DyadicColumns
import Core.RootedDiagonal
import Core.RootedBasis
import Core.SelectorSpan

/-! Local lattice information can resolve three-point ambiguities in
rational orthogonal recovery. The powers of two may vary by source point. -/

namespace ThreeProblems.Core.DyadicFeatures

open RootedDiagonal
open scoped BigOperators

variable {n : ℕ} {I J : Type*} [Fintype I]
abbrev rational (A : I → Fin n → ℤ) (i : I) (x : Fin n) : ℚ := A i x

/-- A source certificate for one point gives the same denominator bound on
the transported row, using only that target observations take integers. -/
private theorem scaled_row (A B : I → Fin n → ℤ) (F : Fin n → Fin n → ℚ)
    (columns : ∀ p q, ∑ y, F y p * F y q = if p=q then 1 else 0)
    (mixed : ∀ i y, ∑ q, F y q * rational B i q = rational A i y)
    (x : Fin n) (c : I → ℤ) (t : ℕ)
    (eqn : ∀ y, ∑ i, c i * A i y = if y=x then (2:ℤ)^t else 0) :
    ∀ q, ∃ z : ℤ, (2:ℚ)^t * F x q = z := by
  classical
  have back (i : I) (q : Fin n) : ∑ y, F y q * rational A i y = rational B i q := calc
    _ = ∑ y, ∑ j, (F y q * F y j) * rational B i j := by
      simp only [← mixed,Finset.mul_sum,mul_assoc]
    _ = ∑ j, (∑ y, F y q * F y j) * rational B i j := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by simp [columns,ite_mul]
  have qc (y : Fin n) : ∑ i, (c i : ℚ) * rational A i y =
      if y=x then (2:ℚ)^t else 0 := by
    by_cases h : y=x <;>
      simpa [rational,h] using congrArg (fun z : ℤ => (z:ℚ)) (eqn y)
  intro q
  refine ⟨∑ i, c i * B i q, ?_⟩
  calc
    _ = ∑ y, F y q * (if y=x then (2:ℚ)^t else 0) := by simp [mul_ite, mul_comm]
    _ = ∑ y, ∑ i, (c i:ℚ) * (F y q * rational A i y) := by
      simp only [← qc,Finset.mul_sum,mul_assoc,mul_comm]
    _ = ∑ i, (c i:ℚ) * rational B i q := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,back]
    _ = _ := by simp [rational]

/-- A power-of-two singleton lattice and marker fibers of size at most three
force the transported features to match pointwise. An unscaled singleton
certificate allows a fiber of any size. -/
theorem recover (A B : I → Fin n → ℤ) (h h' : J → Fin n → ℚ)
    (totals : ∀ i, ∑ x, rational A i x = ∑ q, rational B i q)
    (gram : ∀ i j, ∑ x, rational A i x * rational A j x = ∑ q, rational B i q * rational B j q)
    (weighted : ∀ a i j, ∑ x, h a x * rational A i x * rational A j x =
      ∑ q, h' a q * rational B i q * rational B j q)
    (cert : ∀ x, ∃ (c : I → ℤ) (t : ℕ), (t=0 ∨ (markerFiber h x).card ≤ 3) ∧
      ∀ y, ∑ i, c i * A i y = if y=x then (2:ℤ)^t else 0) :
    ∃ e : Fin n ≃ Fin n, ∀ i x, rational A i x = rational B i (e x) := by
  classical
  have spans := SelectorSpan.of_scaled_rows A (fun x => by
    obtain ⟨c,t,_,eqn⟩ := cert x
    exact ⟨c,(2:ℤ)^t,by positivity,eqn⟩)
  obtain ⟨F,ortho,weight,mixed,rowsums⟩ :=
    change_basis (rational A) (rational B) h h' spans gram weighted
  obtain ⟨columns,support⟩ := spectral_support F h h' ortho weight
  have integral (x : Fin n) : ∀ q, ∃ z : ℤ, F x q = z := by
    obtain ⟨c,t,condition,src⟩ := cert x
    have dy := scaled_row A B F columns mixed x c t src
    rcases condition with rfl|size
    · simpa using dy
    · let P := markerClass h' (fun a => h a x)
      have size' : P.card ≤ 3 := by
        have eqf : markerClass h (fun a => h a x) = markerFiber h x := by
          ext y
          simp [eq_comm]
        rw [← eqf,marker_multiplicity F h h' ortho weight] at size
        exact size
      refine DyadicColumns.integral_coordinates (F x) t dy
        (by simpa [pow_two] using ortho x x) P size' ?_
      intro q outside
      by_contra nz
      exact outside ((mem_markerClass _ _ _).2 (support x q nz))
  have single (x : Fin n) : ∃ p : Fin n, ∀ q, F x q = if q=p then 1 else 0 := by
    choose z hz using integral x
    have one : RootedBasis.total z = 1 := by
      have ht := rowsums totals x
      simp only [hz] at ht
      exact_mod_cast ht
    have square : RootedBasis.dot z z = 1 := by
      have ht := ortho x x
      simp only [hz,ite_true] at ht
      exact_mod_cast ht
    obtain ⟨p,hp⟩ := RootedBasis.point_of_unit_moments z one square
    refine ⟨p,fun q => ?_⟩
    rw [hz,hp]
    by_cases eq : q=p <;> simp [RootedBasis.point,eq]
  choose p points using single
  have injective : Function.Injective p := by
    intro x y eqp
    by_contra ne
    have e := ortho x y
    simp [points,eqp,ne] at e
  let e : Fin n ≃ Fin n := Equiv.ofBijective p (Finite.injective_iff_bijective.mp injective)
  exact ⟨e,fun i x => by simpa [points,ite_mul,e] using (mixed i x).symm⟩

#print axioms recover

end ThreeProblems.Core.DyadicFeatures
