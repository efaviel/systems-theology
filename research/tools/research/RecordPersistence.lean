import DDF.UnifiedReality.QuantumAndRelativity.SignedRecordCells
import DDF.UnifiedReality.QuantumAndRelativity.PhaseContrast

/-!
# Weak probes before a shared quantum instrument

Each interaction appends a fresh binary register. The final readers see the
original output alphabet and ignore the added registers. All three protocols
use exactly the same instrument, including these interactions.
-/

namespace RecordPersistence

open DDF.Physics.QuantumCore
open DDF.Physics.QuantumDecoherenceAndMeasurement (qubitState)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection (Z)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordNoise
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion
open DDF.UnifiedReality.QuantumAndRelativity.SignedRecordCells
open DDF.UnifiedReality.QuantumAndRelativity.PhaseContrast
open Matrix Finset
open scoped Matrix

noncomputable section

structure Probe where
  u : ℝ
  v : ℝ
  norm : u^2 + v^2 = 1

namespace Probe

variable (B : Probe) {S R W : Type} [Fintype S] [DecidableEq S] [Fintype R] [Fintype W]
  (P : ProjectiveMeasurement S Bool) (M : Device S R W) (ρ : Density S)

def visibility := 2 * B.u * B.v

theorem visibility_sq : B.visibility^2 = 4 * B.v^2 * (1-B.v^2) := by
  unfold visibility
  rw [show 1 - B.v^2 = B.u^2 by linarith [B.norm]]
  ring

def amp (b : Bool) : Operator S := B.u • P.proj b + B.v • P.proj (!b)

theorem block (b a : Bool) :
    B.amp P b * P.proj a = (if b = a then B.u else B.v) • P.proj a := by
  cases b <;> cases a <;>
    simp [amp, Matrix.add_mul, P.idempotent,
      P.orthogonal false true (by decide), P.orthogonal true false (by decide)]

theorem effect (b : Bool) :
    (B.amp P b)ᴴ * B.amp P b = B.u^2 • P.proj b + B.v^2 • P.proj (!b) := by
  have h : (B.amp P b)ᴴ = B.amp P b := by
    simp only [amp, conjTranspose_add, conjTranspose_smul, star_trivial, fun a => (P.hermitian a).eq]
  rw [h]
  conv_lhs => rhs; unfold amp
  simp [Matrix.mul_add, B.block, smul_smul, pow_two]

def meter : Device S S Bool where
  K := B.amp P
  complete := by
    have h := P.complete
    rw [Fintype.sum_bool] at h
    rw [Fintype.sum_bool, B.effect, B.effect, Bool.not_true, Bool.not_false]
    calc
      _ = (B.u^2 + B.v^2) • (P.proj true + P.proj false) := by
        rw [add_smul, smul_add, smul_add]
        abel
      _ = 1 := by rw [B.norm, h, one_smul]

def attach : Device S R (Bool × W) := (B.meter P).follow fun _ => M

theorem calibrated_mass (b : Bool) (w : W) (a : Bool) :
    reference (B.attach P M) ρ P (b,w) a =
    (if b = a then B.u else B.v)^2 * reference M ρ P w a := by
  simp only [reference, Device.prob, Device.effect, Device.follow, Device.measure,
    attach, meter, Matrix.mul_assoc, B.block, Matrix.mul_smul, conjTranspose_smul,
    star_trivial, Matrix.smul_mul, smul_smul, Density.expect_smul, pow_two, mul_assoc]

theorem probe_error :
    (B.attach P M).errorRate ρ P Prod.fst = B.v^2 := by
  change (∑ z : Bool × W, reference (B.attach P M) ρ P z (!z.1)) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [calibrated_mass, Bool.not_true, Bool.not_false, Bool.true_eq_false,
    Bool.false_eq_true, ↓reduceIte, ← mul_sum, ← mul_add, ← sum_add_distrib]
  rw [show (∑ w, (reference M ρ P w false + reference M ρ P w true)) = 1 from
    weight_total M ρ P, mul_one]

theorem same_error (f : W → Bool) :
    (B.attach P M).errorRate ρ P (fun z => f z.2) = M.errorRate ρ P f := by
  change (∑ z : Bool × W, reference (B.attach P M) ρ P z (!(f z.2))) =
    ∑ w, reference M ρ P w (!(f w))
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  rw [B.calibrated_mass, B.calibrated_mass, ← add_mul]
  cases f w <;> simp [B.norm, add_comm (B.v^2) (B.u^2)]

def blend (t x y : ℝ) := ((x+y)+t*(x-y))/2

omit [DecidableEq S] in
private theorem quadrature (X Y : Matrix R S ℂ) :
    let A := B.u • X + B.v • Y
    let C := B.u • Y + B.v • X
    ρ.expect (Cᴴ * C) + ρ.expect (Aᴴ * A) =
      blend B.visibility (ρ.expect ((X+Y)ᴴ * (X+Y))) (ρ.expect ((X-Y)ᴴ * (X-Y))) := by
  simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_smul, star_trivial,
    Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Density.expect_smul, Density.expect_add, Density.expect_sub, blend, visibility]
  linear_combination (ρ.expect (Xᴴ * X) + ρ.expect (Yᴴ * Y)) * B.norm

theorem mix_mass (w : W) :
    (B.attach P M).prob ρ (true,w) + (B.attach P M).prob ρ (false,w) =
      blend B.visibility (M.prob ρ w) ((phased M P).prob ρ w) := by
  have h := B.quadrature ρ (M.K w * P.proj false) (M.K w * P.proj true)
  rw [show M.K w * P.proj false + M.K w * P.proj true = M.K w from
    split_amplitude M P w false] at h
  simpa only [attach, Device.prob, Device.effect, Device.follow, meter, amp, Bool.not_false,
    Bool.not_true, phased, signGate, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul] using h

theorem mix_pair (f g : W → Bool) :
    (B.attach P M).disagreement ρ (fun z => f z.2) (fun z => g z.2) =
    blend B.visibility (M.disagreement ρ f g) ((phased M P).disagreement ρ f g) := by
  unfold Device.disagreement blend
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_sub_distrib, Finset.mul_sum, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : f w = g w
  · simp [h]
  · simpa [blend, h] using B.mix_mass P M ρ w

theorem swap_gate :
    phased (B.attach P M) P = B.attach P (phased M P) := by
  have commute (b : Bool) : B.amp P b * signGate P = signGate P * B.amp P b := by
    cases b <;> simp [amp, signGate, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_sub, P.orthogonal false true (by decide), P.orthogonal true false (by decide)] <;> abel
  unfold phased attach Device.follow
  congr 1
  funext z
  change M.K z.2 * B.amp P z.1 * signGate P = M.K z.2 * signGate P * B.amp P z.1
  rw [Matrix.mul_assoc, commute, Matrix.mul_assoc]

theorem twice : phased (phased M P) P = M := by
  have unit := sign_unitary P
  have herm : (signGate P)ᴴ = signGate P := by
    rw [signGate, conjTranspose_sub, (P.hermitian _).eq, (P.hermitian _).eq]
  rw [IsUnitary, herm] at unit
  simp only [phased, Matrix.mul_assoc, unit, Matrix.mul_one]

theorem phase_pair (f g : W → Bool) :
    (phased (B.attach P M) P).disagreement ρ (fun z => f z.2) (fun z => g z.2) =
    blend B.visibility ((phased M P).disagreement ρ f g) (M.disagreement ρ f g) := by
  rw [B.swap_gate, B.mix_pair, twice]

theorem opposite (b : Bool) :
    B.amp P (!b) * B.amp P b = (B.u * B.v) • (1 : Operator S) := by
  conv_lhs => rhs; unfold amp
  have h : P.proj b + P.proj (!b) = 1 := by
    have q := P.complete
    rw [Fintype.sum_bool] at q
    cases b <;> simp [q, add_comm (P.proj false) (P.proj true)]
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, B.block, B.block]
  simp only [Bool.not_eq_self, ↓reduceIte, smul_smul, mul_comm B.v B.u, ← smul_add, h]

/-- Even retaining the entire later device leaves the mismatch of the first
two registers fixed. The initial density and final detector are arbitrary. -/
theorem register_split :
    (B.attach P (B.attach P M)).disagreement ρ Prod.fst (fun z => z.2.1) =
      2 * B.v^2 * (1-B.v^2) := by
  have mismatch (b : Bool) (w : W) :
      (B.attach P (B.attach P M)).prob ρ (b,!b,w) = (B.u*B.v)^2 * M.prob ρ w := by
    simp only [attach, Device.prob, Device.effect, Device.follow, meter, Matrix.mul_assoc,
      B.opposite, Matrix.mul_smul, Matrix.mul_one, conjTranspose_smul, star_trivial,
      Matrix.smul_mul, smul_smul, Density.expect_smul, pow_two, mul_assoc]
  have rows (b : Bool) : (∑ w, (B.attach P (B.attach P M)).prob ρ (b,!b,w)) =
      (B.u*B.v)^2 := by simp only [mismatch, ← mul_sum, Device.total, mul_one]
  unfold Device.disagreement
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false,
    ↓reduceIte, sum_const_zero, zero_add, add_zero]
  have z := rows true
  have o := rows false
  rw [Bool.not_true] at z
  rw [Bool.not_false] at o
  rw [z,o, show 1-B.v^2 = B.u^2 by linarith [B.norm]]
  ring

end Probe

open Probe (blend)

/-- Bundle the changing output alphabet, preserving the same system and readers. -/
structure Panel (I S R : Type) [Fintype S] [DecidableEq S] [Fintype R] where
  W : Type
  [finite : Fintype W]
  M : Device S R W
  f : I → W → Bool

attribute [instance] Panel.finite

namespace Panel

variable {I S R : Type} [Fintype S] [DecidableEq S] [Fintype R]
  (X : Panel I S R) (B : Probe) (P : ProjectiveMeasurement S Bool) (ρ : Density S)

def a (i : I) := X.M.errorRate ρ P (X.f i)
def d (i k : I) := X.M.disagreement ρ (X.f i) (X.f k)
def r (i k : I) := (phased X.M P).disagreement ρ (X.f i) (X.f k)

def prepend : Panel I S R where
  W := Bool × X.W
  M := B.attach P X.M
  f i z := X.f i z.2

def train : ℕ → Panel I S R
  | 0 => X
  | n+1 => (train n).prepend B P

theorem rates (n : ℕ) (i k : I) :
    (X.train B P n).a P ρ i = X.a P ρ i ∧
    (X.train B P n).d ρ i k = blend (B.visibility^n) (X.d ρ i k) (X.r P ρ i k) ∧
    (X.train B P n).r P ρ i k = blend (B.visibility^n) (X.r P ρ i k) (X.d ρ i k) := by
  induction n with
  | zero => simp only [train, pow_zero, blend, true_and]; constructor <;> ring
  | succ n ih =>
    let Y := X.train B P n
    rw [train, show (Y.prepend B P).a P ρ i = Y.a P ρ i from B.same_error P Y.M ρ (Y.f i),
      show (Y.prepend B P).d ρ i k = blend B.visibility (Y.d ρ i k) (Y.r P ρ i k) from
        B.mix_pair P Y.M ρ (Y.f i) (Y.f k),
      show (Y.prepend B P).r P ρ i k = blend B.visibility (Y.r P ρ i k) (Y.d ρ i k) from
        B.phase_pair P Y.M ρ (Y.f i) (Y.f k)]
    unfold Y
    rw [ih.1, ih.2.1, ih.2.2, pow_succ]
    exact ⟨rfl, by unfold blend; ring, by unfold blend; ring⟩

theorem contrast (n : ℕ) (i k : I) :
    (X.train B P n).d ρ i k - (X.train B P n).r P ρ i k =
      B.visibility^n * (X.d ρ i k - X.r P ρ i k) := by
  rw [(X.rates B P ρ n i k).2.1, (X.rates B P ρ n i k).2.2]
  unfold blend
  ring

theorem survival_bound (n : ℕ) (i k : I) :
    ((X.train B P n).d ρ i k - (X.train B P n).r P ρ i k)^2 ≤
      (4*B.v^2*(1-B.v^2))^n * capacity (X.a P ρ i) (X.a P ρ k) := by
  have reg : Region (X.a P ρ i) (X.a P ρ k) (X.d ρ i k) (X.r P ρ i k) :=
    necessary X.M ρ P (X.f i) (X.f k)
  rw [X.contrast, mul_pow, ← B.visibility_sq, pow_right_comm]
  exact mul_le_mul_of_nonneg_left
    (sub_nonneg.mp ((sq_nonneg _).trans (stability reg))) (pow_nonneg (sq_nonneg _) _)

end Panel

variable {I : Type}

/-- The preparation, measurement and all reader maps must be shared. -/
def After (B : Probe) (n : ℕ) (a : I → ℝ) (d r : I → I → ℝ) :=
  ∃ (S R : Type) (_ : Fintype S) (_ : DecidableEq S) (_ : Fintype R)
    (X : Panel I S R) (P : ProjectiveMeasurement S Bool) (ρ : Density S),
    (∀ i, (X.train B P n).a P ρ i = a i) ∧
    (∀ i k, (X.train B P n).d ρ i k = d i k) ∧
    (∀ i k, (X.train B P n).r P ρ i k = r i k)

/-- Retains both latent arm tables, including when the probes erase all contrast. -/
theorem history_iff (B : Probe) (n : ℕ) (a : I → ℝ) (d r : I → I → ℝ) :
    After B n a d r ↔
      ∃ (x y : I → I → ℝ) (J : Type) (_ : Fintype J) (C : Cells I J),
        Fits C a x y ∧
        (∀ i k, blend (B.visibility^n) (x i k) (y i k) = d i k) ∧
        (∀ i k, blend (B.visibility^n) (y i k) (x i k) = r i k) := by
  constructor
  · rintro ⟨S,R,fs,ds,fr,X,P,ρ,ha,hd,hr⟩
    obtain ⟨C,hC⟩ := extract_cells X.M ρ P X.f
    have same : X.a P ρ = a :=
      funext fun i => (X.rates B P ρ n i i).1.symm.trans (ha i)
    refine ⟨X.d ρ, X.r P ρ, X.W, X.finite, C, ?_, ?_, ?_⟩
    · rw [← same]
      exact hC
    · exact fun i k => (X.rates B P ρ n i k).2.1.symm.trans (hd i k)
    · exact fun i k => (X.rates B P ρ n i k).2.2.symm.trans (hr i k)
  · rintro ⟨x,y,J,fj,C,fit,hd,hr⟩
    obtain ⟨W,fw,M,f,ha,hx,hy⟩ := (signed_iff a x y).mpr ⟨J,fj,C,fit⟩
    let X : Panel I Bool Unit := ⟨W,M,f⟩
    let ρ := qubitState false
    have ex : X.d ρ = x := funext fun i => funext (hx i)
    have ey : X.r Z ρ = y := funext fun i => funext (hy i)
    refine ⟨Bool,Unit,inferInstance,inferInstance,inferInstance,X,Z,ρ,
      fun i => (X.rates B Z ρ n i i).1.trans (ha i), ?_, ?_⟩
    · intro i k
      rw [(X.rates B Z ρ n i k).2.1, ex, ey, hd]
    · intro i k
      rw [(X.rates B Z ρ n i k).2.2, ex, ey, hr]

theorem undo {t : ℝ} (ht : t ≠ 0) (x y : ℝ) :
    blend t⁻¹ (blend t x y) (blend t y x) = x := by
  unfold blend
  field_simp
  ring

/-- Undo the measured contrast loss before testing joint realizability. -/
theorem inverse_iff (B : Probe) (n : ℕ) (h : B.visibility^n ≠ 0)
    (a : I → ℝ) (d r : I → I → ℝ) :
    After B n a d r ↔
      ∃ (J : Type) (_ : Fintype J) (C : Cells I J),
        Fits C a (fun i k => blend (B.visibility^n)⁻¹ (d i k) (r i k))
          (fun i k => blend (B.visibility^n)⁻¹ (r i k) (d i k)) := by
  rw [history_iff]
  constructor
  · rintro ⟨x,y,J,fj,C,fit,hd,hr⟩
    refine ⟨J,fj,C,?_⟩
    simp only [← hd, ← hr, undo h]
    exact fit
  · rintro ⟨J,fj,C,fit⟩
    refine ⟨_,_,J,fj,C,fit,?_,?_⟩
    · intro i k
      simpa only [inv_inv] using undo (inv_ne_zero h) (d i k) (r i k)
    · intro i k
      simpa only [inv_inv] using undo (inv_ne_zero h) (r i k) (d i k)

/-- Pair 13, zero-based, of the four-reader example. Two or more 90%-accurate
probes are impossible even after moving each rate independently by 1/64. -/
theorem two_probes_excluded {B : Probe} (e : B.v^2 = 1/10)
    {n : ℕ} {a : Fin 4 → ℝ} {d r : Fin 4 → Fin 4 → ℝ}
    (model : After B (n+2) a d r)
    (ha : |a 3 - 6/32| ≤ 1/64)
    (hd : |d 1 3 - 21/32| ≤ 1/64)
    (hr : |r 1 3 - 10/32| ≤ 1/64) : False := by
  obtain ⟨S,R,fs,ds,fr,X,P,ρ,ca,cd,cr⟩ := model
  have lim := X.survival_bound B P ρ (n+2) 1 3
  rw [cd, cr, ← (X.rates B P ρ (n+2) 1 1).1, ← (X.rates B P ρ (n+2) 3 3).1,
    ca, ca, e, pow_add] at lim
  rw [abs_le] at ha hd hr
  have a3 : a 3 * (1 - a 3) ≤ 1/6 := by nlinarith [sq_nonneg (a 3 - 13/64)]
  have pos : 0 ≤ a 3 * (1 - a 3) := mul_nonneg (by linarith) (by linarith)
  have cap : capacity (a 1) (a 3) ≤ 2/3 := by
    unfold capacity
    nlinarith [mul_nonneg (sq_nonneg (a 1 - 1/2)) pos]
  have low : 5/16 ≤ d 1 3 - r 1 3 := by linarith
  have pow : (4*(1/10:ℝ)*(1-1/10))^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have high := mul_le_mul_of_nonneg_left cap
    (show 0 ≤ (4*(1/10:ℝ)*(1-1/10))^n * (4*(1/10:ℝ)*(1-1/10))^2 by positivity)
  nlinarith only [lim.trans high, pow, low, sq_nonneg (d 1 3 - r 1 3 - 5/16)]

end
end RecordPersistence
