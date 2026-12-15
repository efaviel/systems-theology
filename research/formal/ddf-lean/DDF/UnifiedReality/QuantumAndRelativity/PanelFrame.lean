module
public import DDF.UnifiedReality.QuantumAndRelativity.PanelStability

/-!
# A degenerating, informationally complete frame in every dimension

Pair tests separate the coordinates of the frame. One imaginary test also
isolates the row carrying the residual, so no genericity assumption is needed.
-/

@[expose] public section
set_option autoImplicit false
namespace DDF.UnifiedReality.QuantumAndRelativity.PanelRows
open Finset Module
open scoped InnerProductSpace
noncomputable section
open scoped Classical
namespace Limit
variable {r k : ℕ}
abbrev Vec (r : ℕ) := Fin (r+1) → ℂ
abbrev Pair (r : ℕ) := Fin (r+1) × Fin (r+1)

def coord (i : Fin (r+1)) : Vec r →ₗ[ℂ] ℂ where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coord_apply (i : Fin (r+1)) (x : Vec r) : coord i x = x i := rfl

def seed (a : Pair r) : Vec r →ₗ[ℂ] ℂ :=
  if a.1 ≤ a.2 then (1/2 : ℂ) • (coord a.1 + coord a.2)
  else ((1+Complex.I)/2) • coord a.1 + ((1-Complex.I)/2) • coord a.2

def residual (j : Fin r) : Vec r →ₗ[ℂ] ℂ := coord j.succ - coord (0 : Fin (r+1))

def loss (x : Vec r) := ∑ j : Fin r, Complex.normSq (residual j x)

def q (a : Pair r) (x : Vec r) := Complex.normSq (seed a x)

def pt (i : Fin (r+1)) (z : ℂ) : Vec r := fun a => if a = i then z else 0

theorem diag (i : Fin (r+1)) (x : Vec r) : seed (i,i) x = x i := by
  simp [seed]; ring

theorem constant (a : Pair r) : seed a (fun _ => 1) = 1 := by
  unfold seed
  split <;> simp <;> ring

theorem imag (i j : Fin (r+1)) (lt : i < j) (a : Pair r) :
    q a (pt i 1 + pt j Complex.I) - q a (pt i 1) - q a (pt j Complex.I) =
      if a = (j,i) then -1 else 0 := by
  rcases a with ⟨u,v⟩
  by_cases h : (u = i ∨ v = i) ∧ (u = j ∨ v = j)
  · have cases : (u = i ∧ v = j) ∨ (u = j ∧ v = i) := by grind
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      norm_num [q,seed,pt,lt.ne,lt.ne',lt.le,not_le.mpr lt,Complex.normSq_apply,
        Complex.div_re,Complex.div_im]
  · have ne : (u,v) ≠ (j,i) := by grind
    rw [ite_eq_right ne]
    push Not at h
    have z : seed (u,v) (pt i 1) = 0 ∨ seed (u,v) (pt j Complex.I) = 0 := by
      by_cases m : u = i ∨ v = i
      · obtain ⟨x,y⟩ := h m
        right; unfold seed; split <;> simp [pt,x,y]
      · push Not at m
        left; unfold seed; split <;> simp [pt,m.1,m.2]
    unfold q
    rcases z with z|z <;> simp [map_add,z]

theorem real (i j : Fin (r+1)) (lt : i < j) (a : Pair r) :
    q a (pt i 1 + pt j 1) - q a (pt i 1) - q a (pt j 1) =
      if a = (i,j) then 1/2 else 0 := by
  rcases a with ⟨u,v⟩
  by_cases h : (u = i ∨ v = i) ∧ (u = j ∨ v = j)
  · have cases : (u = i ∧ v = j) ∨ (u = j ∧ v = i) := by grind
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      norm_num [q,seed,pt,lt.ne,lt.ne',lt.le,not_le.mpr lt,Complex.normSq_apply,
        Complex.div_re,Complex.div_im]
  · have ne : (u,v) ≠ (i,j) := by grind
    rw [ite_eq_right ne]
    push Not at h
    have z : seed (u,v) (pt i 1) = 0 ∨ seed (u,v) (pt j 1) = 0 := by
      by_cases m : u = i ∨ v = i
      · obtain ⟨x,y⟩ := h m
        right; unfold seed; split <;> simp [pt,x,y]
      · push Not at m
        left; unfold seed; split <;> simp [pt,m.1,m.2]
    unfold q
    rcases z with z|z <;> simp [map_add,z]

theorem imag_loss (i j : Fin (r+1)) :
    loss (pt i 1 + pt j Complex.I) - loss (pt i 1) - loss (pt j Complex.I) = 0 := by
  unfold loss
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_eq_zero
  intro a _
  simp only [residual,LinearMap.sub_apply,coord_apply,Pi.add_apply,pt]
  split_ifs <;> norm_num [Complex.normSq_apply]

/-- The residual can be placed at a lower triangular index without destroying
independence. The imaginary tests recover that coefficient first. -/
theorem independent (c : Pair r → ℝ) (t : ℝ) (dest : Pair r) (hd : dest.2 < dest.1)
    (e : ∀ x, ∑ a, c a * q a x + c dest * t * loss x = 0) :
    ∀ a, c a = 0 := by
  have lower (i j : Fin (r+1)) (lt : i < j) : c (j,i) = 0 := by
    have l : ∑ a, c a * (q a (pt i 1 + pt j Complex.I) - q a (pt i 1) -
        q a (pt j Complex.I)) = 0 := by
      simp only [mul_sub,sum_sub_distrib]
      linarith [e (pt i 1 + pt j Complex.I),e (pt i 1),e (pt j Complex.I),
        congrArg (fun x => c dest * t * x) (imag_loss i j)]
    simpa [imag i j lt,mul_ite] using l
  have z : c dest = 0 := lower _ _ hd
  have eq (x) : ∑ a, c a * q a x = 0 := by simpa [z] using e x
  have upper (i j : Fin (r+1)) (lt : i < j) : c (i,j) = 0 := by
    have l : ∑ a, c a * (q a (pt i 1 + pt j 1) - q a (pt i 1) - q a (pt j 1)) = 0 := by
      simp only [mul_sub,sum_sub_distrib,eq,sub_zero]
    simpa [real i j lt,mul_ite] using l
  rintro ⟨i,j⟩
  rcases lt_trichotomy i j with lt|rfl|lt
  · exact upper _ _ lt
  · have v := eq (pt i 1)
    rw [sum_eq_single (i,i)] at v
    · simpa [q,diag,pt] using v
    · rintro ⟨a,b⟩ _ ne
      rcases lt_trichotomy a b with lt|rfl|lt
      · rw [upper _ _ lt,zero_mul]
      · have s : a ≠ i := by rintro rfl; contradiction
        simp [q,diag,pt,s]
      · rw [lower _ _ lt,zero_mul]
    · simp
  · exact lower _ _ lt

abbrev Index (r k : ℕ) := Pair r ⊕ Fin (2^k - (r+1)^2)
abbrev Rows (r k : ℕ) := Index r k ⊕ Fin r
abbrev Space (r k : ℕ) := EuclideanSpace ℂ (Rows r k)

def pick (a : Index r k) : Pair r := Sum.elim id (fun _ => (0,0)) a
def raw (ε : ℝ) : Rows r k → Vec r →ₗ[ℂ] ℂ :=
  Sum.elim (fun a => (ε : ℂ) • seed (pick a)) residual

def frame (k : ℕ) (ε : ℝ) : Vec r →ₗ[ℂ] Space r k where
  toFun x := WithLp.toLp 2 (fun v => raw ε v x)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

abbrev E (r k : ℕ) (ε : ℝ) : Submodule ℂ (Space r k) := LinearMap.range (frame (r:=r) k ε)

theorem dim (r k : ℕ) {ε : ℝ} (he : 0 < ε) :
    finrank ℂ (E r k ε) = r+1 := by
  have inj : Function.Injective (frame (r := r) k ε) := by
    intro x y e
    ext i : 1
    have m := congrArg (fun z : Space r k => z.ofLp (.inl (.inl (i,i)))) e
    change (ε : ℂ) * seed (i,i) x = (ε : ℂ) * seed (i,i) y at m
    rw [diag,diag] at m
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr he.ne') m
  rw [E,LinearMap.finrank_range_of_inj inj]
  simp [Vec]

theorem idx (size : (r+1)^2 ≤ 2^k) : Fintype.card (Index r k) = 2^k := by
  simp only [Index,Pair,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,← sq]
  omega

def amp {ε : ℝ} (v : Rows r k) : E r k ε →ₗ[ℂ] ℂ where
  toFun x := (x.val).ofLp v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def input {ε : ℝ} (k : ℕ) (x : Vec r) : E r k ε := (frame k ε).rangeRestrict x

theorem tight {ε : ℝ} (y : E r k ε) :
    ∑ v, Complex.normSq (amp v y) = ‖y‖^2 := by
  rw [← Submodule.norm_coe,EuclideanSpace.norm_sq_eq]
  exact sum_congr rfl fun i _ => (Complex.sq_norm _).symm

theorem row {ε : ℝ} (v : Rows r k) (x : Vec r) :
    ‖raw ε v x‖ ≤ ‖input (ε:=ε) k x‖ := by
  have u := single_le_sum (s := univ)
    (f := fun i => Complex.normSq (amp i (input (ε:=ε) k x)))
    (fun a _ => Complex.normSq_nonneg _) (mem_univ v)
  rw [tight,← Complex.sq_norm] at u
  exact le_of_sq_le_sq u (norm_nonneg _)

private theorem width (k : ℕ) (ε : ℝ) (x : Vec r) (a : Pair r) :
    ‖seed a x - x 0‖ ≤ 2 * ‖input (ε:=ε) k x‖ := by
  let y : Vec r := x - x 0 • (fun _ => (1 : ℂ) : Vec r)
  have b (i : Fin (r+1)) : ‖y i‖ ≤ ‖input (ε:=ε) k x‖ := by
    cases i using Fin.cases with
    | zero => simp [y]
    | succ a =>
      have l := row (ε:=ε) (k:=k) (.inr a) x
      simpa [y,raw,residual] using l
  have eq : seed a y = seed a x - x 0 := by simp [y,constant]
  have aux (c : ℂ) (i : Fin (r+1)) (p : Complex.normSq c ≤ 1) :
      ‖c * y i‖ ≤ ‖input (ε:=ε) k x‖ := by
    rw [← Complex.sq_norm] at p
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by nlinarith : ‖c‖ ≤ 1)).trans (b i)
  rw [← eq,two_mul]
  unfold seed
  split
  · simp only [LinearMap.smul_apply,smul_eq_mul,LinearMap.add_apply,coord_apply,mul_add]
    apply (norm_add_le ..).trans
    apply add_le_add (aux _ _ ?_) (aux _ _ ?_) <;>
      norm_num [Complex.normSq_apply,Complex.div_re,Complex.div_im]
  · simp only [LinearMap.smul_apply,smul_eq_mul,LinearMap.add_apply,coord_apply]
    apply (norm_add_le ..).trans
    apply add_le_add (aux _ _ ?_) (aux _ _ ?_) <;>
      norm_num [Complex.normSq_apply,Complex.div_re,Complex.div_im]

/-- Uniform control on all inputs, including directions whose original
coordinates become unbounded as the frame degenerates. -/
theorem near {ε : ℝ} (he : 0 < ε) (x : Vec r) (a : Index r k) :
    |Complex.normSq (raw ε (.inl a) x) - Complex.normSq ((ε : ℂ) * x 0)| ≤
      4 * ε * ‖input (ε:=ε) k x‖^2 := by
  let z := raw ε (Sum.inl a) x
  let w := (ε : ℂ) * x 0
  let t := ‖input (ε:=ε) k x‖
  have l : ‖z‖ ≤ t := row _ _
  have m : ‖w‖ ≤ t := by
    have v := row (ε:=ε) (k:=k) (.inl (.inl (0,0))) x
    change ‖(ε : ℂ) * seed (0,0) x‖ ≤ t at v
    rwa [diag] at v
  have b : ‖z-w‖ ≤ ε * (2*t) := by
    change ‖(ε : ℂ) * seed (pick a) x - (ε : ℂ) * x 0‖ ≤ _
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he]
    exact mul_le_mul_of_nonneg_left (width k ε x (pick a)) he.le
  rw [← Complex.sq_norm,← Complex.sq_norm,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg
    (norm_nonneg _) (norm_nonneg _))]
  have u := (abs_norm_sub_norm_le z w).trans b
  have v := mul_le_mul (add_le_add l m) u (abs_nonneg _) (by unfold t; positivity)
  linarith

end Limit
end
end DDF.UnifiedReality.QuantumAndRelativity.PanelRows
end
