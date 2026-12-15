module
public import DDF.UnifiedReality.QuantumAndRelativity.PanelInterval
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Quantitative reconstruction from lower order panels

Coverage of the kernels of a complete measurement bounds arbitrary
competitors. A missing answer sharpens the estimate to linear dependence.
-/

@[expose] public section
set_option autoImplicit false
namespace DDF.UnifiedReality.QuantumAndRelativity.PanelRows
open Finset Module
open scoped InnerProductSpace
noncomputable section
open scoped Classical
variable {E I V W : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [DecidableEq I] [Fintype V] [Fintype W]
namespace Table
variable (M : Table I V E) (N : Table I W E)

/-- A complete measurement. -/
def Complete : Prop := ∀ x, M.mass ∅ ∅ x = ‖x‖ ^ 2

/-- The quadratic form version of a uniform operator-norm error per answer. -/
def Close (j : ℕ) (δ : ℝ) : Prop :=
  ∀ T : Finset I, T.card = j → ∀ A ⊆ T, ∀ x, |M.gap N T A x| ≤ δ * ‖x‖^2

omit [FiniteDimensional ℂ E] in
theorem upper (h : M.Complete) (T A : Finset I) (x : E) : M.mass T A x ≤ ‖x‖ ^ 2 := by
  rw [← h x]
  simp only [mass,bucket,inter_empty,filter_true]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Complex.normSq_nonneg _)

omit [DecidableEq I] [Fintype V] [Fintype W] in
theorem trace_proj {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℂ E)
    (K : Submodule ℂ E) : ∑ i, ‖K.starProjection (b i)‖^2 = (finrank ℂ K : ℝ) := by
  let e := stdOrthonormalBasis ℂ K
  have aux (i : ι) :
      ‖K.starProjection (b i)‖^2 = ∑ j, ‖⟪(e j : E), b i⟫_ℂ‖^2 := by
    simpa only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      Submodule.starProjection_apply,Submodule.norm_coe] using
      (e.sum_sq_norm_inner_right (K.orthogonalProjectionOnto (b i))).symm
  simp_rw [aux]
  rw [sum_comm]
  simp_rw [b.sum_sq_norm_inner_left]
  simp only [Submodule.norm_coe,e.norm_eq_one]
  simp

def blind (T A : Finset I) := LinearMap.ker (M.block T A)

private theorem Bessel (h : M.Complete) (T A : Finset I) (x : E) :
    ‖(M.blind T A).starProjection x‖ ^ 2 + M.mass T A x ≤ ‖x‖ ^ 2 := by
  let K := M.blind T A
  let y := K.starProjection x
  have hy : y ∈ K := by unfold y; rw [Submodule.starProjection_apply]; exact Subtype.property _
  have z : M.block T A y = 0 := hy
  have l := M.upper h T A (x-y)
  rw [← block_sq,map_sub,z,sub_zero,block_sq] at l
  have orth := Submodule.starProjection_inner_eq_zero x y hy
  have e := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ orth
  rw [sub_add_cancel,← sq,← sq,← sq] at e
  change ‖y‖^2 + _ ≤ _
  change ‖x‖^2 = ‖x-y‖^2 + ‖y‖^2 at e
  linarith

def misses (T : Finset I) (x : E) := ∑ A ∈ T.powerset, ‖(M.blind T A).starProjection x‖^2

private theorem misses_upper (h : M.Complete) (T : Finset I) (x : E) (hx : ‖x‖ = 1) :
    M.misses T x ≤ (2:ℝ)^T.card - 1 := by
  have le := sum_le_sum (s := T.powerset) (fun A _ => M.Bessel h T A x)
  rw [sum_add_distrib,total,h,hx,one_pow] at le
  simp only [sum_const,nsmul_eq_mul,mul_one,card_powerset,Nat.cast_pow,Nat.cast_ofNat] at le
  exact le_sub_iff_add_le.mpr le

private theorem misses_sum {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℂ E) (T : Finset I) :
    (2:ℝ)^T.card * finrank ℂ E - Fintype.card V ≤ ∑ i, M.misses T (b i) := by
  unfold misses
  rw [sum_comm]
  simp_rw [trace_proj]
  have le : ∀ A ∈ T.powerset, (finrank ℂ E : ℝ) - (M.bucket T A).card ≤
      (finrank ℂ (M.blind T A) : ℝ) := by
    intro A _
    have l := (M.block T A).finrank_range_add_finrank_ker
    have m := (LinearMap.range (M.block T A)).finrank_le
    rw [finrank_euclideanSpace,Fintype.card_coe] at m
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (show finrank ℂ E ≤ finrank ℂ (M.blind T A) + (M.bucket T A).card by
      unfold blind; omega)
  have u := sum_le_sum le
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,
    ← Nat.cast_sum,M.sum_bucket] at u
  exact u

/-- Every direction meets enough missing subspaces. Complete the unit
vector to a basis and spend the trace budget on its other directions. -/
theorem coverage (h : M.Complete) (T : Finset I) {x : E} (hx : ‖x‖ = 1) :
    (finrank ℂ E : ℝ) + (2:ℝ)^T.card - 1 - Fintype.card V ≤ M.misses T x := by
  have orth : Orthonormal ℂ (Subtype.val : (↑({x} : Set E)) → E) := by
    constructor
    · intro i
      simpa only [Set.mem_singleton_iff.mp i.property] using hx
    · intro i j ne
      exact (ne (Subsingleton.elim _ _)).elim
  obtain ⟨U,b,sub,hb⟩ := orth.exists_orthonormalBasis_extension
  let i : U := ⟨x,sub (Set.mem_singleton x)⟩
  have ex : b i = x := by exact congrFun hb i
  have dim : Fintype.card U = finrank ℂ E := (finrank_eq_card_basis b.toBasis).symm
  have le : ∑ j ∈ univ.erase i, M.misses T (b j) ≤
      (finrank ℂ E - 1 : ℝ) * ((2:ℝ)^T.card - 1) := by
    have e := sum_le_sum (s := univ.erase i) (fun j _ => M.misses_upper h T (b j) (b.norm_eq_one j))
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,dim,
      Nat.cast_sub (by rw [← dim]; exact Fintype.card_pos_iff.mpr ⟨i⟩),Nat.cast_one] at e
    exact e
  have eq := M.misses_sum b T
  rw [← add_sum_erase _ _ (mem_univ i),ex] at eq
  linarith

/-- A scalar bound propagates from one face to every answer. -/
private theorem travel {S : Finset I} (f : Finset I → ℝ) (ε : ℝ) (nn : 0 ≤ ε)
    (edge : ∀ i ∈ S, ∀ A ⊆ S, i ∉ A → |f (insert i A) + f A| ≤ ε)
    {T A : Finset I} (sub : T ⊆ S) (a : A ⊆ T) (C : ℝ)
    (face : ∀ B ⊆ S, B ∩ T = A → |f B| ≤ C) :
    ∀ B ⊆ S, |f B| ≤ C + T.card * ε := by
  induction T using Finset.induction_on generalizing A C with
  | empty =>
    have eq : A = ∅ := subset_empty.mp a
    intro B hb
    simpa using face B hb (by simp [eq])
  | @insert i T hi ih =>
    obtain ⟨his,ht⟩ := insert_subset_iff.mp sub
    have x := ih ht (A := A.erase i) (by
      intro j hj
      exact (mem_insert.mp (a (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1) (C+ε)
    have e : ∀ B ⊆ S, B ∩ T = A.erase i → |f B| ≤ C+ε := by
      intro B hb he
      let D := B.erase i
      have hd : D ⊆ S := (erase_subset ..).trans hb
      have miss : i ∉ D := notMem_erase _ _
      have ed : D ∩ T = A.erase i := by
        rw [show D = B.erase i by rfl,erase_inter,he,erase_idem]
      have eq : insert i D ∩ insert i T = insert i (A.erase i) := by
        rw [← ed]; ext; simp; tauto
      have eq' : D ∩ insert i T = A.erase i := by rw [inter_insert_of_notMem miss,ed]
      have ep := abs_le.mp (edge i his D hd miss)
      have p : |f (insert i D)| ≤ C ∨ |f D| ≤ C := by
        by_cases yes : i ∈ A
        · exact Or.inl (face _ (insert_subset_iff.mpr ⟨his,hd⟩) (eq.trans (insert_erase yes)))
        · exact Or.inr (face _ hd (eq'.trans (erase_eq_of_notMem yes)))
      have both : |f D| ≤ C+ε ∧ |f (insert i D)| ≤ C+ε := by
        simp only [abs_le] at p ⊢
        rcases p with p|p <;> constructor <;> constructor <;> linarith
      by_cases h : i ∈ B
      · simpa [D,insert_erase h] using both.2
      · simpa [D,erase_eq_of_notMem h] using both.1
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      show C + ((T.card : ℝ) + 1) * ε = C+ε + T.card*ε by ring]
    exact x e

omit [FiniteDimensional ℂ E] in
private theorem scalar_edge {S : Finset I} {j : ℕ} {δ : ℝ} (err : M.Close N j δ)
    (hs : S.card = j+1) {x : E} (hx : ‖x‖ = 1) :
    ∀ i ∈ S, ∀ A ⊆ S, i ∉ A → |M.gap N S (insert i A) x + M.gap N S A x| ≤ δ := by
  intro i hi A ha hn
  have l := err (S.erase i) (by rw [card_erase_of_mem hi,hs]; omega) A
    (fun a h => mem_erase.mpr ⟨by rintro rfl; contradiction,ha h⟩) x
  rw [hx,one_pow,mul_one,gap,← M.split_cell hi hn,← N.split_cell hi hn] at l
  convert l using 2
  unfold gap
  ring

/-- Continuous effect represented by a block of scalar amplitudes. -/
def act (S A : Finset I) (x : E) : E :=
  (M.block S A).adjoint (M.block S A x)

theorem act_self (S A : Finset I) (x : E) :
    ⟪M.act S A x,x⟫_ℂ = (M.mass S A x : ℂ) := by
  rw [act,LinearMap.adjoint_inner_left,inner_self_eq_norm_sq_to_K,← block_sq]
  simp

theorem act_bound (S A : Finset I) (x y : E) :
    |(⟪M.act S A x,y⟫_ℂ).re| ≤ ‖M.block S A x‖ * ‖M.block S A y‖ := by
  rw [act,LinearMap.adjoint_inner_left]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm ..)

private theorem polar (S A : Finset I) (x y : E) :
    4 * (⟪M.act S A x, y⟫_ℂ).re = M.mass S A (x+y) - M.mass S A (x-y) := by
  rw [act,LinearMap.adjoint_inner_left,← block_sq,← block_sq,map_add,map_sub]
  simp only [@norm_add_sq ℂ,@norm_sub_sq ℂ]
  simp
  ring

private theorem transfer (h : M.Complete) (T : Finset I) (w : E) {C : ℝ} (nn : 0 ≤ C)
    (b : ∀ A ⊆ T, ∀ y ∈ M.blind T A, ‖y‖ = 1 → |(⟪w,y⟫_ℂ).re| ≤ C) :
    ((finrank ℂ E : ℝ) + (2:ℝ)^T.card - 1 - Fintype.card V) * ‖w‖^2 ≤
      (2:ℝ)^T.card * C^2 := by
  by_cases hw : w = 0
  · rw [hw,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    positivity
  have b' (A : Finset I) (a : A ∈ T.powerset) :
      ‖(M.blind T A).starProjection w‖ ≤ C := by
    let K := M.blind T A
    let q := K.starProjection w
    have hq : q ∈ K := by unfold q; rw [Submodule.starProjection_apply]; exact Subtype.property _
    change ‖q‖ ≤ C
    by_cases z : q = 0
    · simpa [z] using nn
    let y := (‖q‖ : ℂ)⁻¹ • q
    have hy : y ∈ K := K.smul_mem _ hq
    have l := b A (mem_powerset.mp a) y hy (norm_smul_inv_norm (𝕜 := ℂ) z)
    have eq := Submodule.starProjection_inner_eq_zero w y hy
    rw [inner_sub_left,sub_eq_zero] at eq
    have hqn := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z)
    have ip : ⟪q,y⟫_ℂ = (‖q‖ : ℂ) := by
      rw [show y = (‖q‖ : ℂ)⁻¹ • q from rfl,inner_smul_right,inner_self_eq_norm_sq_to_K]
      simp only [Complex.coe_algebraMap]
      field_simp
    change ⟪w,y⟫_ℂ = ⟪q,y⟫_ℂ at eq
    rw [eq,ip,Complex.ofReal_re,abs_norm] at l
    exact l
  have l := mul_le_mul_of_nonneg_right (M.coverage h T (norm_smul_inv_norm (𝕜 := ℂ) hw))
    (sq_nonneg ‖w‖)
  apply l.trans
  unfold misses
  rw [sum_mul]
  have u := sum_le_sum (s := T.powerset) (fun A a => pow_le_pow_left₀ (norm_nonneg _) (b' A a) 2)
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat] at u
  refine le_trans (le_of_eq (sum_congr rfl ?_)) u
  intro A _
  have f := norm_smul_inv_norm (𝕜 := ℂ) hw
  rw [norm_smul] at f
  rw [map_smul,norm_smul,← mul_pow,mul_right_comm,f,one_mul]

omit [FiniteDimensional ℂ E] in
private theorem refine_le {S T A B : Finset I} (sub : T ⊆ S) (eq : B ∩ T = A) (x : E) :
    M.mass S B x ≤ M.mass T A x := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Complex.normSq_nonneg _)
  intro v hv
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [← eq,← (mem_filter.mp hv).2,inter_assoc,inter_eq_right.mpr sub]

omit [FiniteDimensional ℂ E] in
private theorem child {j : ℕ} {δ : ℝ} (err : M.Close N j δ) {S T A B : Finset I}
    (sub : T ⊆ S) (ht : T.card = j) (a : A ⊆ T) (eq : B ∩ T = A)
    {y : E} (hy : y ∈ M.blind T A) (ny : ‖y‖ = 1) :
    M.mass S B y = 0 ∧ N.mass S B y ≤ δ := by
  have z : M.block T A y = 0 := hy
  have l := M.refine_le sub eq y
  have f := err T ht A a y
  rw [gap,← M.block_sq,z,norm_zero,ny,one_pow,mul_one] at f
  rw [← M.block_sq T,z,norm_zero] at l
  constructor
  · rw [← M.block_sq] at l ⊢
    exact le_antisymm (by simpa using l) (sq_nonneg _)
  · exact (N.refine_le sub eq y).trans (by linarith [(abs_le.mp f).1])

private theorem rel {j : ℕ} {δ : ℝ} (err : M.Close N j δ) {S : Finset I}
    (hs : S.card = j+1) {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    let f := fun A => (⟪M.act S A x - N.act S A x,y⟫_ℂ).re
    ∀ i ∈ S, ∀ A ⊆ S, i ∉ A → |f (insert i A) + f A| ≤ δ := by
  intro f i hi A ha hn
  have aux (z : E) := err (S.erase i) (by rw [card_erase_of_mem hi,hs]; omega) A
    (fun a h => mem_erase.mpr ⟨by rintro rfl; contradiction,ha h⟩) z
  have p := abs_le.mp (aux (x+y))
  have q := abs_le.mp (aux (x-y))
  simp only [gap,← M.split_cell hi hn,← N.split_cell hi hn] at p q
  have e := congrArg (fun u : ℝ => δ * u) (parallelogram_law_with_norm ℂ x y)
  rw [hx,hy] at e
  simp only [f,inner_sub_left,Complex.sub_re,abs_le]
  constructor <;> linarith [M.polar S A x y, N.polar S A x y,
    M.polar S (insert i A) x y, N.polar S (insert i A) x y]

omit [FiniteDimensional ℂ E] in
private theorem uniform {j : ℕ} {C : ℝ}
    (each : ∀ S : Finset I, S.card = j → ∀ B ⊆ S, ∀ x, ‖x‖ = 1 → |M.gap N S B x| ≤ C) :
    M.Close N j C := by
  intro S hs B hb x
  by_cases z : x = 0
  · simp [z,gap,mass]
  have g := norm_smul_inv_norm (𝕜 := ℂ) z
  have l := mul_le_mul_of_nonneg_right (each S hs B hb _ g) (sq_nonneg ‖x‖)
  apply le_trans _ l
  rw [← abs_of_nonneg (sq_nonneg ‖x‖),← abs_mul,gap,gap,sub_mul,← block_sq,← block_sq,
    ← block_sq,← block_sq,map_smul,map_smul,norm_smul,norm_smul,← mul_pow,← mul_pow]
  rw [norm_smul] at g
  rw [mul_right_comm _ _ ‖x‖,g,one_mul,mul_right_comm _ _ ‖x‖,g,one_mul]

omit [FiniteDimensional ℂ E] in
theorem mass_nn (S B : Finset I) (x : E) : 0 ≤ M.mass S B x := by
  rw [← block_sq]; positivity

omit [FiniteDimensional ℂ E] in
private theorem extend_one {j : ℕ} {C : ℝ} (h : M.Complete) (g : N.Complete)
    (step : ∀ S : Finset I, S.card = j+1 → ∀ T ⊆ S, T.card = j →
      ∀ B ⊆ S, ∀ x, ‖x‖ = 1 → |M.gap N S B x| ≤ C) :
    M.Close N (j+1) (min 1 C) := by
  apply M.uniform
  intro S hs B hb x hx
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  refine le_min ?_ (step S hs (S.erase i) (erase_subset ..) (by rw [card_erase_of_mem hi]; omega)
    B hb x hx)
  have l := M.upper h S B x
  have r := N.upper g S B x
  rw [hx,one_pow] at l r
  rw [gap,abs_le]
  constructor <;> linarith [M.mass_nn S B x,N.mass_nn S B x]

/-- Stability from all order-j answers to all order-(j+1) answers.
The competitor can have as many rows as desired. -/
theorem stability {j : ℕ} {δ : ℝ} (h : M.Complete) (g : N.Complete)
    (nn : 0 ≤ δ) (err : M.Close N j δ)
    (s : 0 < (finrank ℂ E : ℝ) + (2:ℝ)^j - 1 - Fintype.card V) :
    M.Close N (j+1) (min 1 (Real.sqrt ((2:ℝ)^j /
      (finrank ℂ E + (2:ℝ)^j - 1 - Fintype.card V)) * (Real.sqrt δ + j * δ))) := by
  apply M.extend_one N h g
  intro S hs T sub ht B hb x hx
  let w := M.act S B x - N.act S B x
  have b : ∀ A ⊆ T, ∀ y ∈ M.blind T A, ‖y‖ = 1 →
      |(⟪w,y⟫_ℂ).re| ≤ Real.sqrt δ + j * δ := by
    intro A a y hy ny
    rw [← ht]
    refine travel (fun A => (⟪M.act S A x - N.act S A x,y⟫_ℂ).re) δ nn (M.rel N err hs hx ny) sub a (Real.sqrt δ) ?_ B hb
    intro D _ hd
    obtain ⟨z,m⟩ := M.child N err sub ht a hd hy ny
    have z' : M.block S D y = 0 := by
      rw [← M.block_sq] at z
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp z)
    rw [inner_sub_left,act,LinearMap.adjoint_inner_left,z',inner_zero_right,zero_sub,
      Complex.neg_re,abs_neg]
    apply (N.act_bound S D x y).trans
    have l := N.upper g S D x
    rw [← N.block_sq,hx,one_pow] at l
    rw [← N.block_sq] at m
    exact (mul_le_mul (show ‖N.block S D x‖ ≤ 1 by nlinarith)
      (Real.le_sqrt_of_sq_le m) (norm_nonneg _) zero_le_one).trans (one_mul _).le
  have l := M.transfer h T w (by positivity) b
  rw [ht] at l
  have p := norm_inner_le_norm (𝕜 := ℂ) w x
  unfold w at p
  rw [inner_sub_left,act_self,act_self,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,hx,mul_one] at p
  apply le_trans p
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),div_mul_eq_mul_div]
  exact (le_div_iff₀ s).mpr (by rw [mul_comm]; exact l)

omit [FiniteDimensional ℂ E] in
private theorem hole (S : Finset I) (few : Fintype.card V < 2^S.card) :
    ∃ B ⊆ S, M.bucket S B = ∅ := by
  by_contra! full
  have l := sum_le_sum (s := S.powerset) (f := fun _ => 1)
    (g := fun A => (M.bucket S A).card)
    (fun A h => card_pos.mpr (full A (mem_powerset.mp h)))
  simp only [sum_const,smul_eq_mul,mul_one,card_powerset,M.sum_bucket] at l
  omega

/-- A missing answer improves the square-root modulus to a linear one. -/
theorem linear_stability {j : ℕ} {δ : ℝ} (h : M.Complete) (g : N.Complete)
    (nn : 0 ≤ δ) (err : M.Close N j δ)
    (s : 0 < (finrank ℂ E : ℝ) + (2:ℝ)^j - 1 - Fintype.card V)
    (few : Fintype.card V < 2^(j+1)) :
    M.Close N (j+1) (min 1 (((2:ℝ)^j /
      (finrank ℂ E + (2:ℝ)^j - 1 - Fintype.card V) + 1) * (j+1) * δ)) := by
  apply M.extend_one N h g
  intro S hs T sub ht B hb x hx
  obtain ⟨H,hH,hole⟩ := M.hole S (by rwa [hs])
  have z (y : E) : |M.gap N S H y| = N.mass S H y := by
    have e : M.mass S H y = 0 := by rw [mass,hole,sum_empty]
    rw [gap,e,zero_sub,abs_neg,abs_of_nonneg (N.mass_nn ..)]
  let a := ‖N.block S H x‖
  let d := ((j:ℝ)+1)*δ
  let v := (finrank ℂ E : ℝ) + (2:ℝ)^j - 1 - Fintype.card V
  have an : 0 ≤ a := norm_nonneg _
  have dn : 0 ≤ d := by unfold d; positivity
  have b : ∀ A ⊆ T, ∀ y ∈ M.blind T A, ‖y‖ = 1 →
      |(⟪N.act S H x,y⟫_ℂ).re| ≤ a * Real.sqrt d := by
    intro A ha y hy ny
    have m : N.mass S H y ≤ d := by
      rw [← z,show d = δ + T.card * δ by unfold d; rw [ht]; ring]
      refine travel (fun A => M.gap N S A y) δ nn (M.scalar_edge N err hs ny) sub ha δ ?_ H hH
      intro D _ hd
      obtain ⟨e,l⟩ := M.child N err sub ht ha hd hy ny
      rwa [gap,e,zero_sub,abs_neg,abs_of_nonneg (N.mass_nn ..)]
    rw [← N.block_sq] at m
    exact (N.act_bound _ _ x y).trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le m) an)
  have l := M.transfer h T (N.act S H x) (by positivity) b
  rw [ht,mul_pow,Real.sq_sqrt dn] at l
  have p := norm_inner_le_norm (𝕜 := ℂ) (N.act S H x) x
  rw [act_self,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (N.mass_nn ..),← block_sq,
    hx,mul_one] at p
  have upper : |M.gap N S H x| ≤ (2:ℝ)^j / v * d := by
    rw [z,← N.block_sq,div_mul_eq_mul_div]
    change a^2 ≤ _
    by_cases zero : a = 0
    · rw [zero,zero_pow (by decide : 2 ≠ 0)]
      exact div_nonneg (by positivity) s.le
    apply (le_div_iff₀ s).mpr
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero zero)
    have u := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) p 2) s.le).trans l
    change v * (a^2)^2 ≤ (2:ℝ)^j * (a^2 * d) at u
    linarith
  have eq : ((2:ℝ)^j / v + 1) * ((j:ℝ)+1) * δ =
      (2:ℝ)^j / v * d + S.card * δ := by
    unfold d; rw [hs,Nat.cast_add,Nat.cast_one]; ring
  rw [eq]
  refine travel (fun A => M.gap N S A x) δ nn (M.scalar_edge N err hs hx) (Subset.refl S) hH _ ?_ B hb
  intro D hd e
  rw [inter_eq_left.mpr hd] at e
  rwa [e]

end Table
end
end DDF.UnifiedReality.QuantumAndRelativity.PanelRows
end
