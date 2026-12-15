module
public import DDF.UnifiedReality.QuantumAndRelativity.PanelSeparation

/-!
# Control of the ordinary triple cells

A small error in a kernel direction controls a whole split cell. The estimates
use positivity on vector inputs, without choosing eigenvectors of the error.
-/

@[expose] public section
set_option autoImplicit false
namespace DDF.UnifiedReality.QuantumAndRelativity.PanelRows
open Finset Module
open scoped InnerProductSpace
noncomputable section
open scoped Classical
open Table

namespace Conditioning
variable {I V W E : Type} [DecidableEq I] [Fintype V] [Fintype W]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {M : Table I V E} {N : Table I W E}

variable {T A S B : Finset I} {d H : ℝ} {x y : E}

variable {P : Finset (Finset I)} {w : Finset I}

structure Peak (M : Table I V E) (N : Table I W E) (T w : Finset I)
    (P : Finset (Finset I)) (x y : E) (H d : ℝ) : Prop where
  nn : 0 ≤ d
  large : 10000000000*d < H
  nx : ‖x‖ = 1
  ny : ‖y‖ = 1
  triple : T.card = 3
  sub : P ⊆ T.powerset
  four : P.card = 4
  few : Fintype.card V ≤ 6
  pairs : Ends M N 2 d
  bigger : Ends M N 5 (80*H)
  high : H/4 ≤ N.mass T w x
  low : N.mass T w y ≤ 6*d
  down : N.mass T w x ≤ H
  plus : ∀ z ∈ P, ∀ v, |M.gap N T z v - N.mass T w v| ≤ 6*(d*‖v‖^2)
  small : ∀ z ⊆ T, |M.gap N T z y| ≤ 12*d

theorem top (p : Peak M N T w P x y H d) (h : A ∈ P) :
    H/8 ≤ M.gap N T A x := by
  have l := (abs_le.mp (p.plus A h x)).1
  rw [p.nx] at l
  linarith [p.high,p.large,p.nn]

omit [InnerProductSpace ℂ E] in
theorem small_add (X Y : E) : ‖Y+X‖^2 ≤ 2*‖Y‖^2 + 2*‖X‖^2 := by
  nlinarith [norm_add_le Y X,norm_nonneg (Y+X),sq_nonneg (‖Y‖-‖X‖)]

theorem shifted {a : ℂ} (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (hd : 0 ≤ d) :
    d*‖y+a • x‖^2 ≤ 2*d+2*‖a‖^2*d := by
  have b := small_add (a • x) y
  rw [norm_smul,nx,ny] at b
  linarith [mul_le_mul_of_nonneg_left b hd]

omit [DecidableEq I] [Fintype W] in
theorem reverse_quad (N : Table I W E) (L : Finset W) (x y : E) (a : ℂ) :
    ‖a‖^2*val N L x ≤ 2*val N L (y+a • x) + 2*val N L y := by
  have t := quad N L (-y) (y+a • x)
  have e : val N L (-y) = val N L y := by simp [val]
  rw [add_comm y,add_assoc,add_neg_cancel,add_zero,e,val_smul,add_comm _ y] at t
  exact t

theorem leak (p : Peak M N T w P x y H d) (h : A ∈ P)
    (one : (M.bucket T A).card ≤ 1) {L : Finset W} (sl : L ⊆ N.bucket T A)
    (b : val N L x ≤ 160*H) : val N L y ≤ 1000000*d := by
  have hp := p.large
  have hd := p.nn
  have m : 0 < M.mass T A x := by
    have g := top p h
    rw [gap] at g
    linarith [N.nonneg T A x]
  obtain ⟨a,ca,_⟩ := cancel_row one m y
  have l := (abs_le.mp (p.plus A h (y+a • x))).1
  rw [gap,ca] at l
  have n := N.nonneg T A (y+a • x)
  have r := reverse_quad N (N.bucket T w) x y a
  change ‖a‖^2*N.mass T w x ≤ 2*N.mass T w (y+a • x)+2*N.mass T w y at r
  have s := shifted (a:=a) p.nx p.ny hd
  have f := mul_le_mul_of_nonneg_left hp.le (sq_nonneg ‖a‖)
  have a₁ : ‖a‖^2*H ≤ 200*d := by
    linarith only [f,l,n,r,s,p.low, mul_le_mul_of_nonneg_left p.high (sq_nonneg ‖a‖),hd]
  have a₂ : val N L (y+a • x) ≤ 20*d := by
    have u : val N L (y+a • x) ≤ N.mass T A (y+a • x) := val_le N sl _
    linarith only [l,u,s,f,a₁,N.nonneg T w (y+a • x),hd]
  have t := quad N L ((-a) • x) (y+a • x)
  rw [neg_smul,add_assoc,add_neg_cancel,add_zero,← neg_smul,val_smul,norm_neg] at t
  linarith only [t,a₂,a₁,hd,mul_le_mul_of_nonneg_left b (sq_nonneg ‖a‖)]


def diff (f : E → ℝ) (x y : E) (a : ℂ) := f (y+a • x) - ‖a‖^2*f x

theorem ordinary (p : Peak M N T w P x y H d) (st : T ⊆ S) (cs : S.card ≤ 5)
    (bs : B ⊆ S) (bt : B ∩ T = A) (ok : A ∉ extra M T P) (a : ℂ) :
    |diff (M.gap N S B) x y a| ≤ 1000000000000000*d+‖a‖^2*H/100000 := by
  have sb := refine_bucket M st bt
  have sn := refine_bucket N st bt
  have at₁ : A ⊆ T := bt ▸ inter_subset_right (s₁:=B)
  have c : (M.bucket T A).card ≤ if A ∈ P then 1 else 0 := by
    by_contra! k
    exact ok (mem_filter.mpr ⟨mem_powerset.mpr at₁,k⟩)
  have l₁ := abs_le.mp (p.bigger S cs B bs x)
  have l₂ := abs_le.mp (p.bigger T (by rw [p.triple]; decide) A at₁ x)
  rw [p.nx] at l₁ l₂
  have hd := p.nn
  have hp := p.large
  have nn := mul_nonneg (sq_nonneg ‖a‖) (show 0 ≤ H by linarith)
  have dev (L : Finset W) (sl : L ⊆ N.bucket T A) (u : val N L x ≤ 160*H) :
      |diff (val N L) x y a| ≤ 200000000000000*d + ‖a‖^2*H/200000 := by
    have v : val N L y ≤ 1000000*d := by
      by_cases h : A ∈ P
      · rw [ite_eq_left h] at c
        exact leak p h c sl u
      · simp [h] at c
        have k := (abs_le.mp (p.small A at₁)).1
        rw [gap,mass,c,sum_empty] at k
        have t : val N L y ≤ N.mass T A y := val_le N sl y
        linarith only [k,t,hd]
    apply (variation N L x y a).trans
    linarith only [v,mul_le_mul_of_nonneg_left u (sq_nonneg ‖a‖),hd,nn]
  by_cases empty : M.bucket S B = ∅
  · have eq : M.gap N S B = fun v => -val N (N.bucket S B) v := by
      funext v; simp [gap,mass,empty,val]
    rw [eq] at l₁
    have t := dev _ sn (by linarith)
    have e : diff (M.gap N S B) x y a = -diff (val N (N.bucket S B)) x y a := by
      rw [eq]; unfold diff; ring
    rw [e,abs_neg]
    linarith
  have h : A ∈ P := by
    by_contra h
    simp [h] at c
    exact empty (subset_empty.mp (c ▸ sb))
  rw [ite_eq_left h] at c
  have eq : M.bucket S B = M.bucket T A := eq_of_subset_of_card_le sb
    (c.trans (card_pos.mpr (nonempty_iff_ne_empty.mpr empty)))
  let L := N.bucket T A \ N.bucket S B
  have e (v : E) : M.gap N S B v = M.gap N T A v + val N L v := by
    unfold gap mass val L
    rw [eq,sum_sdiff_eq_sub sn]; ring
  rw [e] at l₁
  have r := abs_le.mp (dev L sdiff_subset (by linarith))
  have u := abs_le.mp (p.plus A h (y+a • x))
  have v := abs_le.mp (p.plus A h x)
  rw [p.nx] at v
  have j := abs_le.mp (variation N (N.bucket T w) x y a)
  change -(100000001*N.mass T w y + ‖a‖^2*N.mass T w x/100000000) ≤
    N.mass T w (y+a • x)-‖a‖^2*N.mass T w x ∧
    N.mass T w (y+a • x)-‖a‖^2*N.mass T w x ≤
      100000001*N.mass T w y + ‖a‖^2*N.mass T w x/100000000 at j
  unfold diff at r ⊢
  rw [e,e,abs_le]
  have k := sq_nonneg ‖a‖
  constructor <;> linarith only [hd,nn,r,j,u,p.low,mul_le_mul_of_nonneg_left v.1 k,
    mul_le_mul_of_nonneg_left v.2 k,shifted (a:=a) p.nx p.ny hd,
    mul_le_mul_of_nonneg_left hp.le k,mul_le_mul_of_nonneg_left p.down k]
end Conditioning
end
end DDF.UnifiedReality.QuantumAndRelativity.PanelRows
end
