import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic

/-! Recovery of points from ordinary and marker-weighted Gram matrices of rational evaluations. -/

namespace ThreeProblems.Core.RootedDiagonal

open scoped BigOperators
open Matrix

variable {n : ℕ} {α : Type*}

/-- The transported evaluations are also orthogonal in the other direction.
A nonzero component can connect only points with the same marker tuple. -/
theorem spectral_support (F : Fin n → Fin n → ℚ) (h h' : α → Fin n → ℚ)
    (gram : ∀ x y, ∑ q, F x q * F y q = if x = y then 1 else 0)
    (weighted : ∀ a x y, ∑ q, h' a q * F x q * F y q = if x = y then h a x else 0) :
    (∀ q r, ∑ x, F x q * F x r = if q = r then 1 else 0) ∧
    ∀ x q, F x q ≠ 0 → ∀ a, h' a q = h a x := by
  classical
  let M : Matrix (Fin n) (Fin n) ℚ := F
  have ortho : M * M.transpose = 1 := by
    ext x y
    rw [Matrix.one_apply]
    exact gram x y
  have complete : M.transpose * M = 1 := mul_eq_one_comm.mp ortho
  have diag (a : α) : (M * Matrix.diagonal (h' a)) * M.transpose = Matrix.diagonal (h a) := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    simpa [M, mul_left_comm, mul_comm, mul_assoc] using weighted a x y
  have at_support (x q : Fin n) (nonzero : F x q ≠ 0) (a : α) : h' a q = h a x := by
    have intertwine : Matrix.diagonal (h a) * M = M * Matrix.diagonal (h' a) := by
      rw [← diag a, Matrix.mul_assoc, complete, Matrix.mul_one]
    have component := congrArg (fun N : Matrix (Fin n) (Fin n) ℚ => N x q) intertwine
    change (Matrix.diagonal (h a) * M) x q = (M * Matrix.diagonal (h' a)) x q at component
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at component
    exact mul_right_cancel₀ nonzero ((mul_comm (h' a q) (F x q)).trans component.symm)
  refine ⟨?_, at_support⟩
  intro q r
  have entry := congrArg (fun N : Matrix (Fin n) (Fin n) ℚ => N q r) complete
  change (∑ x, F x q * F x r) = (1 : Matrix (Fin n) (Fin n) ℚ) q r at entry
  simpa only [Matrix.one_apply] using entry

private theorem signed_of_unique (F : Fin n → Fin n → ℚ) (h h' : α → Fin n → ℚ)
    (gram : ∀ x y, ∑ q, F x q * F y q = if x = y then 1 else 0)
    (at_support : ∀ x q, F x q ≠ 0 → ∀ a, h' a q = h a x)
    (unique : ∀ x y q, F x q ≠ 0 → F y q ≠ 0 → x = y) :
    ∃ (e : Fin n ≃ Fin n) (s : Fin n → ℚ),
      (∀ x, s x = 1 ∨ s x = -1) ∧
      (∀ x q, F x q = if e x = q then s x else 0) ∧
      ∀ a x, h' a (e x) = h a x := by
  classical
  have occupied (x : Fin n) : ∃ q, F x q ≠ 0 := by
    by_contra! zero
    simpa [zero] using gram x x
  choose f hf using occupied
  have inj : Function.Injective f := by
    intro x y he
    exact unique x y (f y) (he ▸ hf x) (hf y)
  let e : Fin n ≃ Fin n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have row (x q : Fin n) : F x q = if e x = q then F x (e x) else 0 := by
    by_cases eq : e x = q
    · simp [eq]
    · rw [ite_eq_right eq]
      by_contra nonzero
      obtain ⟨y, rfl⟩ := e.surjective q
      exact eq (congrArg e (unique x y (e y) nonzero (hf y)))
  refine ⟨e, fun x => F x (e x), ?_, row, fun a x => at_support x (e x) (hf x) a⟩
  intro x
  have norm : (F x (e x)) * (F x (e x)) = 1 := by
    calc
      _ = ∑ q, F x q * F x q := by
        symm
        apply Finset.sum_eq_single (e x)
        · intro q _ ne
          rw [row x q, ite_eq_right (Ne.symm ne), zero_mul]
        · intro absent
          exact (absent (Finset.mem_univ _)).elim
      _ = 1 := by simpa using gram x x
  exact mul_self_eq_one_iff.mp norm

/-- Orthogonal evaluations that diagonalize separating marker functions form a signed
permutation matrix. The point permutation also identifies every marker value. -/
theorem recover_signed (F : Fin n → Fin n → ℚ) (h h' : α → Fin n → ℚ)
    (gram : ∀ x y, ∑ q, F x q * F y q = if x = y then 1 else 0)
    (weighted : ∀ a x y, ∑ q, h' a q * F x q * F y q = if x = y then h a x else 0)
    (separates : ∀ x y, (∀ a, h a x = h a y) → x = y) :
    ∃ (e : Fin n ≃ Fin n) (s : Fin n → ℚ),
      (∀ x, s x = 1 ∨ s x = -1) ∧
      (∀ x q, F x q = if e x = q then s x else 0) ∧
      ∀ a x, h' a (e x) = h a x := by
  have support := (spectral_support F h h' gram weighted).2
  exact signed_of_unique F h h' gram support fun x y q hx hy =>
    separates x y fun a => (support x q hx a).symm.trans (support y q hy a)

private theorem normalized (F : Fin n → Fin n → ℚ) (h h' : α → Fin n → ℚ)
    (one : ∀ x, ∑ q, F x q = 1) (e : Fin n ≃ Fin n) (s : Fin n → ℚ)
    (rows : ∀ x q, F x q = if e x = q then s x else 0)
    (marks : ∀ a x, h' a (e x) = h a x) :
    ∃ e : Fin n ≃ Fin n, (∀ x q, F x q = if e x = q then 1 else 0) ∧
      ∀ a x, h' a (e x) = h a x := by
  classical
  have sign (x : Fin n) : s x = 1 := by simpa [rows] using one x
  exact ⟨e, fun x q => (rows x q).trans (by rw [sign]), marks⟩

/-- Row sums fix the signs of the permutation recovered from the Gram matrices. -/
theorem recover (F : Fin n → Fin n → ℚ) (h h' : α → Fin n → ℚ)
    (one : ∀ x, ∑ q, F x q = 1)
    (gram : ∀ x y, ∑ q, F x q * F y q = if x = y then 1 else 0)
    (weighted : ∀ a x y, ∑ q, h' a q * F x q * F y q = if x = y then h a x else 0)
    (separates : ∀ x y, (∀ a, h a x = h a y) → x = y) :
    ∃ e : Fin n ≃ Fin n, (∀ x q, F x q = if e x = q then 1 else 0) ∧
      ∀ a x, h' a (e x) = h a x := by
  classical
  obtain ⟨e, s, _, rows, markers⟩ := recover_signed F h h' gram weighted separates
  exact normalized F h h' one e s rows markers

/-- The points realizing a prescribed complete tuple of marker values. -/
noncomputable def markerClass (h : α → Fin n → ℚ) (t : α → ℚ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x => (fun a => h a x) = t

@[simp] theorem mem_markerClass (h : α → Fin n → ℚ) (t : α → ℚ) (x : Fin n) :
    x ∈ markerClass h t ↔ ∀ a, h a x = t a := by
  classical
  simp [markerClass, funext_iff]

/-- The multiplicity of every joint marker tuple is fixed even when its
fiber is large. Both cardinalities are the sum of the squares in the
corresponding rectangular block of the transported evaluation matrix. -/
theorem marker_multiplicity (F : Fin n → Fin n → ℚ) (h h' : α → Fin n → ℚ)
    (gram : ∀ x y, ∑ q, F x q * F y q = if x = y then 1 else 0)
    (weighted : ∀ a x y, ∑ q, h' a q * F x q * F y q = if x = y then h a x else 0)
    (t : α → ℚ) : (markerClass h t).card = (markerClass h' t).card := by
  classical
  obtain ⟨columns, support⟩ := spectral_support F h h' gram weighted
  let P := markerClass h t
  let Q := markerClass h' t
  have related (x q : Fin n) (nz : F x q ≠ 0) : x ∈ P ↔ q ∈ Q := by
    simp only [P, Q, mem_markerClass]
    exact ⟨fun hp a => (support x q nz a).trans (hp a),
      fun hq a => (support x q nz a).symm.trans (hq a)⟩
  have row (x : Fin n) (hx : x ∈ P) : ∑ q ∈ Q, F x q * F x q = 1 := calc
    ∑ q ∈ Q, F x q * F x q = ∑ q, F x q * F x q := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro q _ hq
      have zero : F x q = 0 := by_contra fun nz => hq ((related x q nz).mp hx)
      rw [zero, zero_mul]
    _ = 1 := by simpa using gram x x
  have col (q : Fin n) (hq : q ∈ Q) : ∑ x ∈ P, F x q * F x q = 1 := calc
    ∑ x ∈ P, F x q * F x q = ∑ x, F x q * F x q := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      have zero : F x q = 0 := by_contra fun nz => hx ((related x q nz).mpr hq)
      rw [zero, zero_mul]
    _ = 1 := by simpa using columns q q
  have equal : (P.card : ℚ) = Q.card := calc
    (P.card : ℚ) = ∑ x ∈ P, ∑ q ∈ Q, F x q * F x q := by rw [Finset.sum_congr rfl row]; simp
    _ = ∑ q ∈ Q, ∑ x ∈ P, F x q * F x q := Finset.sum_comm
    _ = (Q.card : ℚ) := by rw [Finset.sum_congr rfl col]; simp
  exact_mod_cast equal

/-- A bijection aligns every joint marker tuple without a condition on its multiplicity. -/
theorem recover_markers (F : Fin n → Fin n → ℚ) (h h' : α → Fin n → ℚ)
    (gram : ∀ x y, ∑ q, F x q * F y q = if x = y then 1 else 0)
    (weighted : ∀ a x y, ∑ q, h' a q * F x q * F y q = if x = y then h a x else 0) :
    ∃ e : Fin n ≃ Fin n, ∀ a x, h' a (e x) = h a x := by
  classical
  let p : Fin n → (α → ℚ) := fun x a => h a x
  let q : Fin n → (α → ℚ) := fun x a => h' a x
  have fibers (t : α → ℚ) : Nonempty ({x // p x = t} ≃ {y // q y = t}) := by
    apply Fintype.card_eq.mp
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact marker_multiplicity F h h' gram weighted t
  let equivs := fun t => Classical.choice (fibers t)
  exact ⟨Equiv.ofFiberEquiv equivs, fun a x => congrFun (Equiv.ofFiberEquiv_map equivs x) a⟩

/-- All source points with the same complete tuple of marker values as `x`. -/
noncomputable def markerFiber (h : α → Fin n → ℚ) (x : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun y => ∀ a, h a x = h a y

@[simp] theorem mem_markerFiber (h : α → Fin n → ℚ) (x y : Fin n) :
    y ∈ markerFiber h x ↔ ∀ a, h a x = h a y := by
  classical
  simp [markerFiber]

/-- Normalization also fixes the signs, and all mixing, on two-point marker
fibers. A target column supported at two source points has coefficients
whose sum and sum of squares are one, so one coefficient vanishes. -/
theorem recover_two (F : Fin n → Fin n → ℚ) (h h' : α → Fin n → ℚ)
    (one : ∀ x, ∑ q, F x q = 1)
    (gram : ∀ x y, ∑ q, F x q * F y q = if x = y then 1 else 0)
    (weighted : ∀ a x y, ∑ q, h' a q * F x q * F y q = if x = y then h a x else 0)
    (small : ∀ x, (markerFiber h x).card ≤ 2) :
    ∃ e : Fin n ≃ Fin n, (∀ x q, F x q = if e x = q then 1 else 0) ∧
      ∀ a x, h' a (e x) = h a x := by
  classical
  obtain ⟨columns, support⟩ := spectral_support F h h' gram weighted
  have column_sum (q : Fin n) : ∑ x, F x q = 1 := calc
    ∑ x, F x q = ∑ x, F x q * (∑ r, F x r) := by simp [one]
    _ = ∑ r, ∑ x, F x q * F x r := by simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    _ = 1 := by simp [columns]
  have unique (x y q : Fin n) (hx : F x q ≠ 0) (hy : F y q ≠ 0) : x = y := by
    by_contra ne
    have belongs (z : Fin n) (hz : F z q ≠ 0) : z ∈ markerFiber h x :=
      (mem_markerFiber h x z).2 fun a => (support x q hx a).symm.trans (support z q hz a)
    have pair : ({x, y} : Finset (Fin n)) = markerFiber h x := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset (belongs x hx) (Finset.singleton_subset_iff.mpr (belongs y hy))
      · simpa [Finset.card_pair ne] using small x
    have outside (z : Fin n) (hz : z ∉ ({x, y} : Finset (Fin n))) : F z q = 0 := by
      by_contra nonzero
      exact hz (pair ▸ belongs z nonzero)
    have sum_pair (v : Fin n → ℚ) (zero : ∀ z, z ∉ ({x, y} : Finset (Fin n)) → v z = 0) :
        ∑ z, v z = v x + v y := calc
      ∑ z, v z = ∑ z ∈ ({x, y} : Finset (Fin n)), v z :=
        (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => zero z hz).symm
      _ = v x + v y := by simp [ne]
    have add : F x q + F y q = 1 := (sum_pair (fun z => F z q) outside).symm.trans (column_sum q)
    have sq : F x q * F x q + F y q * F y q = 1 := by
      refine (sum_pair (fun z => F z q * F z q) (fun z hz => by rw [outside z hz, zero_mul])).symm.trans ?_
      simpa using columns q q
    have prod : F x q * F y q = 0 := by
      nlinarith [congrArg (fun z : ℚ => z * z) add]
    exact mul_ne_zero hx hy prod
  obtain ⟨e, s, _, rows, marks⟩ := signed_of_unique F h h' gram support unique
  exact normalized F h h' one e s rows marks

variable {ι : Type*} [Fintype ι]

/-- A rational change of basis sends the spanning source evaluations to point
indicators. Applying the same coefficients to the target preserves all Gram
identities, the mixed evaluations, and any equality of row sums. -/
theorem change_basis (f g : ι → Fin n → ℚ) (h h' : α → Fin n → ℚ)
    (spans : Submodule.span ℚ (Set.range f) = ⊤)
    (gram : ∀ i j, ∑ x, f i x * f j x = ∑ q, g i q * g j q)
    (weighted : ∀ a i j, ∑ x, h a x * f i x * f j x =
      ∑ q, h' a q * g i q * g j q) :
    ∃ F : Fin n → Fin n → ℚ,
      (∀ x y, ∑ q, F x q * F y q = if x = y then 1 else 0) ∧
      (∀ a x y, ∑ q, h' a q * F x q * F y q = if x = y then h a x else 0) ∧
      (∀ i x, ∑ q, F x q * g i q = f i x) ∧
      ((∀ i, ∑ x, f i x = ∑ q, g i q) → ∀ x, ∑ q, F x q = 1) := by
  classical
  let A : Matrix ι (Fin n) ℚ := f
  let B : Matrix ι (Fin n) ℚ := g
  have coeff (x : Fin n) : ∃ c : ι → ℚ, ∑ i, c i • f i = (1 : Matrix (Fin n) (Fin n) ℚ) x := by
    apply (Submodule.mem_span_range_iff_exists_fun ℚ).mp
    rw [spans]
    trivial
  choose c hc using coeff
  let C : Matrix (Fin n) ι ℚ := c
  have basis : C * A = 1 := by
    ext x y
    change (∑ i, c x i * f i y) = (1 : Matrix (Fin n) (Fin n) ℚ) x y
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      using congrFun (hc x) y
  have ordinary : A * A.transpose = B * B.transpose := by
    ext i j
    exact gram i j
  have marked (a : α) : (A * Matrix.diagonal (h a)) * A.transpose =
      (B * Matrix.diagonal (h' a)) * B.transpose := by
    ext i j
    change (∑ x, (A * Matrix.diagonal (h a)) i x * A j x) =
      ∑ q, (B * Matrix.diagonal (h' a)) i q * B j q
    simp only [Matrix.mul_diagonal]
    simpa only [A, B, mul_comm (h a _) _, mul_comm (h' a _) _] using weighted a i j
  let F : Matrix (Fin n) (Fin n) ℚ := C * B
  have transported : F * F.transpose = 1 := calc
    _ = (C * (B * B.transpose)) * C.transpose := by simp only [F, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (C * (A * A.transpose)) * C.transpose := by rw [ordinary]
    _ = (C * A) * (C * A).transpose := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [basis]; simp
  have transported_mark (a : α) : (F * Matrix.diagonal (h' a)) * F.transpose =
      Matrix.diagonal (h a) := calc
    _ = (C * ((B * Matrix.diagonal (h' a)) * B.transpose)) * C.transpose := by
      simp only [F, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (C * ((A * Matrix.diagonal (h a)) * A.transpose)) * C.transpose := by rw [marked]
    _ = ((C * A) * Matrix.diagonal (h a)) * (C * A).transpose := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Matrix.diagonal (h a) := by rw [basis]; simp
  have mixed : F * B.transpose = A.transpose := calc
    _ = C * (B * B.transpose) := Matrix.mul_assoc _ _ _
    _ = C * (A * A.transpose) := by rw [ordinary]
    _ = A.transpose := by rw [← Matrix.mul_assoc, basis, Matrix.one_mul]
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro x y
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      congrArg (fun N : Matrix (Fin n) (Fin n) ℚ => N x y) transported
  · intro a x y
    have hx := congrArg (fun N : Matrix (Fin n) (Fin n) ℚ => N x y) (transported_mark a)
    change ((F * Matrix.diagonal (h' a)) * F.transpose) x y = Matrix.diagonal (h a) x y at hx
    rw [Matrix.mul_apply] at hx
    simpa only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.diagonal_apply,
      mul_comm (h' a _) _] using hx
  · intro i x
    exact congrArg (fun N : Matrix (Fin n) ι ℚ => N x i) mixed
  · intro totals x
    calc
      ∑ q, F x q = ∑ i, C x i * (∑ q, g i q) := by
        change (∑ q, ∑ i, C x i * g i q) = _
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ = ∑ i, C x i * (∑ p, f i p) := by simp_rw [← totals]
      _ = ∑ p, (C * A) x p := by
        change _ = ∑ p, ∑ i, C x i * f i p
        conv_rhs => rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ = 1 := by simp [basis, Matrix.one_apply]

/-- Spanning rational evaluations and separating markers recover the aligned
feature values up to an independent sign at each point. -/
theorem recover_features_signed (f g : ι → Fin n → ℚ) (h h' : α → Fin n → ℚ)
    (spans : Submodule.span ℚ (Set.range f) = ⊤)
    (gram : ∀ i j, ∑ x, f i x * f j x = ∑ q, g i q * g j q)
    (weighted : ∀ a i j, ∑ x, h a x * f i x * f j x =
      ∑ q, h' a q * g i q * g j q)
    (separates : ∀ x y, (∀ a, h a x = h a y) → x = y) :
    ∃ (e : Fin n ≃ Fin n) (s : Fin n → ℚ),
      (∀ x, s x = 1 ∨ s x = -1) ∧ (∀ i x, f i x = s x * g i (e x)) ∧
      ∀ a x, h' a (e x) = h a x := by
  classical
  obtain ⟨F, orthogonal, diagonal, mixed, _⟩ := change_basis f g h h' spans gram weighted
  obtain ⟨e, s, signs, rows, marks⟩ := recover_signed F h h' orthogonal diagonal separates
  refine ⟨e, s, signs, ?_, marks⟩
  intro i x
  simpa [rows, ite_mul] using (mixed i x).symm

/-- Equality of the sums of all features fixes the signs and aligns every
source evaluation and marker with its target value. -/
theorem recover_features (f g : ι → Fin n → ℚ) (h h' : α → Fin n → ℚ)
    (spans : Submodule.span ℚ (Set.range f) = ⊤)
    (totals : ∀ i, ∑ x, f i x = ∑ q, g i q)
    (gram : ∀ i j, ∑ x, f i x * f j x = ∑ q, g i q * g j q)
    (weighted : ∀ a i j, ∑ x, h a x * f i x * f j x =
      ∑ q, h' a q * g i q * g j q)
    (separates : ∀ x y, (∀ a, h a x = h a y) → x = y) :
    ∃ e : Fin n ≃ Fin n, (∀ i x, f i x = g i (e x)) ∧ ∀ a x, h' a (e x) = h a x := by
  classical
  obtain ⟨F, orthogonal, diagonal, mixed, sums⟩ := change_basis f g h h' spans gram weighted
  obtain ⟨e, rows, marks⟩ := recover F h h' (sums totals) orthogonal diagonal separates
  refine ⟨e, ?_, marks⟩
  intro i x
  simpa [rows, ite_mul] using (mixed i x).symm

/-- A common constant feature also fixes the signs. -/
theorem recover_features_of_constant (f g : ι → Fin n → ℚ) (h h' : α → Fin n → ℚ)
    (spans : Submodule.span ℚ (Set.range f) = ⊤)
    (unit : ∃ i, (∀ x, f i x = 1) ∧ ∀ q, g i q = 1)
    (gram : ∀ i j, ∑ x, f i x * f j x = ∑ q, g i q * g j q)
    (weighted : ∀ a i j, ∑ x, h a x * f i x * f j x =
      ∑ q, h' a q * g i q * g j q)
    (separates : ∀ x y, (∀ a, h a x = h a y) → x = y) :
    ∃ e : Fin n ≃ Fin n, (∀ i x, f i x = g i (e x)) ∧ ∀ a x, h' a (e x) = h a x := by
  obtain ⟨e, s, _, values, marks⟩ := recover_features_signed f g h h' spans gram weighted separates
  obtain ⟨i, fi, gi⟩ := unit
  have sign (x : Fin n) : s x = 1 := by simpa [fi, gi] using (values i x).symm
  exact ⟨e, fun j x => by simpa [sign] using values j x, marks⟩

/-- Two-point marker fibers suffice for recovery from spanning rational
features and their first and weighted second moments. -/
theorem recover_features_two (f g : ι → Fin n → ℚ) (h h' : α → Fin n → ℚ)
    (spans : Submodule.span ℚ (Set.range f) = ⊤)
    (totals : ∀ i, ∑ x, f i x = ∑ q, g i q)
    (gram : ∀ i j, ∑ x, f i x * f j x = ∑ q, g i q * g j q)
    (weighted : ∀ a i j, ∑ x, h a x * f i x * f j x =
      ∑ q, h' a q * g i q * g j q)
    (small : ∀ x, (markerFiber h x).card ≤ 2) :
    ∃ e : Fin n ≃ Fin n, (∀ i x, f i x = g i (e x)) ∧ ∀ a x, h' a (e x) = h a x := by
  classical
  obtain ⟨F, orthogonal, diagonal, mixed, sums⟩ := change_basis f g h h' spans gram weighted
  obtain ⟨e, rows, marks⟩ := recover_two F h h' (sums totals) orthogonal diagonal small
  refine ⟨e, ?_, marks⟩
  intro i x
  simpa [rows, ite_mul] using (mixed i x).symm

/-- The marker tuples have identical multiplicities and can be matched even
without row sums or a bound on the ambiguity of the markers. -/
theorem recover_feature_markers (f g : ι → Fin n → ℚ) (h h' : α → Fin n → ℚ)
    (spans : Submodule.span ℚ (Set.range f) = ⊤)
    (gram : ∀ i j, ∑ x, f i x * f j x = ∑ q, g i q * g j q)
    (weighted : ∀ a i j, ∑ x, h a x * f i x * f j x =
      ∑ q, h' a q * g i q * g j q) :
    ∃ e : Fin n ≃ Fin n, ∀ a x, h' a (e x) = h a x := by
  obtain ⟨F, orthogonal, diagonal, _, _⟩ := change_basis f g h h' spans gram weighted
  exact recover_markers F h h' orthogonal diagonal

/-- A feature that is constantly one supplies equality of all row sums from
the ordinary Gram matrix. -/
theorem recover_features_two_of_constant (f g : ι → Fin n → ℚ) (h h' : α → Fin n → ℚ)
    (spans : Submodule.span ℚ (Set.range f) = ⊤)
    (unit : ∃ i, (∀ x, f i x = 1) ∧ ∀ q, g i q = 1)
    (gram : ∀ i j, ∑ x, f i x * f j x = ∑ q, g i q * g j q)
    (weighted : ∀ a i j, ∑ x, h a x * f i x * f j x =
      ∑ q, h' a q * g i q * g j q)
    (small : ∀ x, (markerFiber h x).card ≤ 2) :
    ∃ e : Fin n ≃ Fin n, (∀ i x, f i x = g i (e x)) ∧ ∀ a x, h' a (e x) = h a x := by
  obtain ⟨i, fi, gi⟩ := unit
  exact recover_features_two f g h h' spans (fun j => by simpa [fi, gi] using gram j i)
    gram weighted small

/-- Three indistinguishable points admit a rational orthogonal change of
basis that preserves the constant function and is not a permutation. Thus
the two-point bound is sharp for ordinary and constant-marker Gram data. -/
theorem three_point_obstruction :
    ∃ F : Fin 3 → Fin 3 → ℚ,
      (∀ x, ∑ q, F x q = 1) ∧
      (∀ x y, ∑ q, F x q * F y q = if x = y then 1 else 0) ∧
      ¬ ∃ e : Fin 3 ≃ Fin 3, ∀ x q, F x q = if e x = q then 1 else 0 := by
  classical
  let d (x q : Fin 3) : ℚ := if x = q then 1 else 0
  let v : ℚ := 2 / 3
  let F (x q : Fin 3) := v - d x q
  have unit (x : Fin 3) : ∑ q, d x q = 1 := by simp [d]
  have orthogonal (x y : Fin 3) : ∑ q, d x q * d y q = d x y := by
    simp [d]
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x
    simp only [F, Finset.sum_sub_distrib, unit, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num [v]
  · intro x y
    calc
      ∑ q, F x q * F y q = ∑ q, (v * v - v * d x q - v * d y q + d x q * d y q) := by
        apply Finset.sum_congr rfl
        intro q _
        dsimp only [F]
        ring
      _ = d x y := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          unit, orthogonal, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        norm_num [v]
  · rintro ⟨e, rows⟩
    have z := rows 0 (e 0)
    rw [ite_eq_left rfl] at z
    change (2 / 3 : ℚ) - (if (0 : Fin 3) = e 0 then 1 else 0) = 1 at z
    split at z <;> norm_num at z

#print axioms three_point_obstruction
#print axioms marker_multiplicity
#print axioms recover_markers
#print axioms recover_feature_markers
#print axioms recover_features_two_of_constant
#print axioms recover_two
#print axioms recover_features_two
#print axioms recover_features_signed
#print axioms recover_features
#print axioms recover_features_of_constant
#print axioms recover_signed
#print axioms recover

end ThreeProblems.Core.RootedDiagonal

