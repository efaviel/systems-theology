module
public import DDF.UnifiedReality.QuantumAndRelativity.PanelThreeCover

/-!
# The three exceptional masks for the four-level SIC

Use the positive root of t⁴ = 4t² + 1. Coefficients are exact in
ℤ[t,i]. A correlation matrix on coordinates 0,1,2 is extended by
repeating coordinate 1 at 3. All three complex increments have the
same denominator 10000. Tests use exact minors and Walsh cancellations.
-/

@[expose] public section
set_option autoImplicit false
namespace DDF.UnifiedReality.QuantumAndRelativity.PanelRows.Special
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

structure R where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

instance : Add R := ⟨fun x y => ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩⟩
instance : Neg R := ⟨fun x => ⟨-x.a,-x.b,-x.c,-x.d⟩⟩
instance : Sub R := ⟨fun x y => x + -y⟩
instance : Mul R := ⟨fun x y =>
  let p := x.b*y.d+x.c*y.c+x.d*y.b
  let q := x.c*y.d+x.d*y.c
  let v := x.d*y.d
  ⟨x.a*y.a+p+4*v, x.a*y.b+x.b*y.a+q,
   x.a*y.c+x.b*y.b+x.c*y.a+4*p+17*v, x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a+4*q⟩⟩

def num (n : ℤ) : R := ⟨n,0,0,0⟩
def ev (t : ℝ) (x : R) : ℝ := x.a+x.b*t+x.c*t^2+x.d*t^3

theorem mul_eval {t : ℝ} (ht : t^4 = 4*t^2+1) (x y : R) :
    ev t (x*y) = ev t x * ev t y := by
  change ev t ⟨_,_,_,_⟩ = _
  simp only [ev,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  linear_combination -((x.b:ℝ)*y.d+(x.c:ℝ)*y.c+(x.d:ℝ)*y.b) * ht -
    (((x.c:ℝ)*y.d+(x.d:ℝ)*y.c)*t) * ht - ((x.d:ℝ)*y.d)*(t^2+4) * ht

def den : ℤ := 1000000000000
def lo : ℤ := 2058171027271

def term (x : ℤ) (k : ℕ) : ℤ :=
  x*(if 0 ≤ x then lo else lo+1)^k * den^(3-k)

def bottom (x : R) := x.a*den^3+term x.b 1+term x.c 2+term x.d 3

/-- Integer lower bound evaluated using the bracket on the positive radical. -/
theorem term_sound {x : ℤ} {r : ℝ} (d : 0 < (den : ℝ))
    (left : (lo:ℝ) ≤ r*den) (right : r*den ≤ (lo:ℝ)+1)
    (k : ℕ) (hk : k ≤ 3) : (term x k:ℝ) ≤ x*r^k*(den:ℝ)^3 := by
  have l : (0:ℝ) ≤ lo := by norm_num [lo]
  have q : (den:ℝ)^3 = (den:ℝ)^k * (den:ℝ)^(3-k) := by
    rw [← pow_add,Nat.add_sub_of_le hk]
  rw [term,Int.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_pow,q,← mul_assoc,
    mul_assoc (x:ℝ) (r^k),← mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  split
  · next s => exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l left k) (by exact_mod_cast s)
  · rename_i s
    rw [Int.cast_add,Int.cast_one]
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (l.trans left) right k)
      (by exact_mod_cast (le_of_not_ge s))

theorem bracket {r : ℝ} (h : r^4 = 4*r^2+1) (p : 2 < r) :
    (lo:ℝ) ≤ r*den ∧ r*den ≤ (lo:ℝ)+1 := by
  have a : r^2 > 4 := by nlinarith
  have u : r^2-2 ≥ 22360679774997/10000000000000 := by
    nlinarith [sq_nonneg (r^2-2-22360679774997/10000000000000)]
  have v : r^2-2 ≤ 22360679774999/10000000000000 := by
    nlinarith
  norm_num [lo,den]
  constructor <;> nlinarith

theorem bottom_sound {r : ℝ} (h : r^4 = 4*r^2+1) (p : 2 < r) (x : R) :
    (bottom x:ℝ) ≤ ev r x * (den:ℝ)^3 := by
  obtain ⟨l,u⟩ := bracket h p
  have d : (0:ℝ) < den := by norm_num [den]
  simp only [bottom,ev,Int.cast_add,Int.cast_mul,Int.cast_pow,add_mul]
  have h1 := term_sound (x:=x.b) d l u 1 (by decide)
  rw [pow_one] at h1
  exact add_le_add (add_le_add (add_le_add le_rfl h1)
    (term_sound d l u 2 (by decide))) (term_sound d l u 3 (by decide))

structure C where
  re : R
  im : R
  deriving DecidableEq

def cn (x y : ℤ) : C := ⟨num x,num y⟩
def t : C := ⟨⟨0,1,0,0⟩,num 0⟩
def j : C := cn 0 1
def cz := cn 0 0
def bar (z : C) : C := ⟨z.re,-z.im⟩
instance : Add C := ⟨fun x y => ⟨x.re+y.re,x.im+y.im⟩⟩
instance : Neg C := ⟨fun x => ⟨-x.re,-x.im⟩⟩
instance : Sub C := ⟨fun x y => x + -y⟩
instance : Mul C := ⟨fun x y => ⟨x.re*y.re-x.im*y.im,x.re*y.im+x.im*y.re⟩⟩
def sq (x : C) := x.re*x.re+x.im*x.im

structure Row where
  a : C
  b : C
  c : C

def minors (z : Row) : Bool :=
  let n := num 10000
  let a := cn 10000 0 + z.a
  let b := cn 10000 0 + z.b
  let c := cn 10000 0 + z.c
  let det := n*n*n+num 2*(a*bar b*bar c).re-n*(sq a+sq b+sq c)
  (z.a == cz && z.b == cz && z.c == cz) || decide (0 < bottom (n*n-sq a) ∧ 0 ≤ bottom det)

structure Data where
  p : Row
  q : Row
  r : Row
  s : Row

/-- In these formulas a and b perturb entries 01 and 23.
Entry 03 repeats 01, and 12 is the conjugate of 23. -/
def valid (z : Data) : Bool :=
  z.p.a != cz && minors z.p && minors z.q && minors z.r && minors z.s &&
  z.r.c == t*z.p.c && z.s.c == t*z.q.c &&
  j*z.p.a-t*z.q.a+z.r.a-j*t*z.s.a == cz &&
  t*z.p.b+j*z.q.b+j*t*z.r.b+z.s.b == cz

def extra (z : Data) : ℕ → Bool
  | 3 => z.r.a == -j*z.p.a && z.r.b == j*z.p.b
  | 6 => t*z.q.a == j*z.p.a && z.q.b == j*t*z.p.b
  | 10 => -j*z.p.a+j*t*z.q.a-t*z.r.a-z.s.a == cz &&
      j*t*z.p.b+j*z.q.b-z.r.b+t*z.s.b == cz
  | _ => false

def star : Data :=
  let a := cn (-2500) 0 * (t+j)
  let c := cn 0 1250 * (t+j)*(t+j)*(cn 5 0-t*t)
  ⟨⟨a,bar a,c⟩,⟨cz,cz,cz⟩,⟨-j*a,j*bar a,t*c⟩,⟨cz,cz,cz⟩⟩

def path : Data :=
  let inv := t*t*t-cn 4 0*t
  let a := cn (-4000) 3000
  let b := cn (-6000) (-4000)
  let c := cn (-3000) 0
  let d := j*a*inv
  let e := -j*b*inv
  ⟨⟨a,bar d,c⟩,⟨d,bar a,c⟩,⟨b,bar e,t*c⟩,⟨e,bar b,t*c⟩⟩

def other : Data :=
  let a := cn (-146) (-6)
  let b := cn (-114) 68
  let c := cn (-143) (-1)
  let d := cn (-89) (-34)
  let e := cn (-130) 720
  let f := cn (-1010) (-690)
  let ten := cn 10 0
  let factor := (cn 9 0-cn 2 0*t*t)*(cn 1 0-j*t*t)
  let u := -j*a+j*t*b
  let v := -t*c-j*d
  let g := factor*(-j*a+t*b+j*t*u)
  let h := factor*(j*t*c+j*d+t*v)
  ⟨⟨ten*a,ten*c,e⟩,⟨ten*b,ten*d,f⟩,⟨g,h,t*e⟩,⟨ten*u-t*g,ten*v-j*t*h,t*f⟩⟩

theorem star_ok : valid star && extra star 3 := by decide +kernel
theorem path_ok : valid path && extra path 6 := by decide +kernel
theorem other_ok : valid other && extra other 10 := by decide +kernel

end DDF.UnifiedReality.QuantumAndRelativity.PanelRows.Special
end
