import DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion
import Mathlib.Tactic.Ring

/-!
# Phase contrast at fixed calibration

The four-rate characterization leaves a design question. If the two
calibration errors are fixed, how much can the coherent sign gate change
disagreement? The sharp answer is a geometric mean. The same calculation
localizes the midpoint of every near maximizer.
-/

namespace DDF.UnifiedReality.QuantumAndRelativity.PhaseContrast

open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion.Realization
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement
open DDF.Physics.QuantumDecoherenceAndMeasurement (qubitState)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection (Z)

noncomputable section

def center (a b : ℝ) := a + b - 2*a*b
def capacity (a b : ℝ) := 16*a*(1-a)*b*(1-b)

/-- The two slacks are multiplied by the observed disagreement and agreement
masses. The center equals independent XOR probability, without assuming
independence in the experiment. -/
theorem slack_identity (a b d r : ℝ) :
    capacity a b - (d-r)^2 =
      (d+r-2*center a b)^2 +
      2*(d+r)*((1-d)*(1-r)-(1-a-b)^2) +
      2*(2-d-r)*(d*r-(b-a)^2) := by
  unfold capacity center
  ring

/-- Stability is in the same squared units as the objective. -/
theorem stability {a b d r : ℝ} (h : Region a b d r) :
    (d+r-2*center a b)^2 ≤ capacity a b - (d-r)^2 := by
  rw [slack_identity]
  obtain ⟨⟨d0,d1⟩, ⟨r0,r1⟩, ha, hb⟩ := h
  exact (le_add_of_nonneg_right (mul_nonneg (by linarith) (sub_nonneg.mpr ha))).trans
    (le_add_of_nonneg_right (mul_nonneg (by linarith) (sub_nonneg.mpr hb)))

theorem extremal_center {a b d r : ℝ} (h : Region a b d r)
    (eq : (d-r)^2 = capacity a b) : d+r = 2*center a b := by
  have bound := stability h
  rw [eq, sub_self] at bound
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm bound (sq_nonneg _)))

/-- At the distinguished midpoint every allowed signed contrast works,
including zero and both endpoints. -/
theorem attain {a b z : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hz : z^2 ≤ capacity a b) :
    Region a b (center a b + z/2) (center a b - z/2) := by
  have c0 : 0 ≤ center a b := by
    unfold center
    nlinarith [mul_nonneg ha.1 (sub_nonneg.mpr hb.2), mul_nonneg hb.1 (sub_nonneg.mpr ha.2)]
  have c1 : center a b ≤ 1 := by
    unfold center
    nlinarith [mul_nonneg ha.1 hb.1, mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)]
  have id₀ : capacity a b = 4*(center a b)^2 - 4*(b-a)^2 := by
    unfold capacity center
    ring
  have id₁ : capacity a b = 4*(1-center a b)^2 - 4*(1-a-b)^2 := by
    unfold capacity center
    ring
  have lo : |z| ≤ 2*center a b := by
    rw [← sq_le_sq₀ (abs_nonneg z) (by linarith : 0 ≤ 2*center a b), sq_abs]
    nlinarith [sq_nonneg (b-a)]
  have hi : |z| ≤ 2*(1-center a b) := by
    rw [← sq_le_sq₀ (abs_nonneg z) (by linarith : 0 ≤ 2*(1-center a b)), sq_abs]
    nlinarith [sq_nonneg (1-a-b)]
  rw [abs_le] at lo hi
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by nlinarith, by nlinarith⟩

/-- Exact projection onto the signed contrast. Sufficiency constructs an
actual qubit device through the existing realization theorem. -/
theorem contrast_iff (a b z : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    (∃ M : Device Bool Unit Port,
      M.errorRate (qubitState false) Z left = a ∧
      M.errorRate (qubitState false) Z right = b ∧
      M.disagreement (qubitState false) left right -
        (phased M Z).disagreement (qubitState false) left right = z) ↔
      z^2 ≤ capacity a b := by
  constructor
  · rintro ⟨M, rfl, rfl, rfl⟩
    exact sub_nonneg.mp ((sq_nonneg _).trans
      (stability (necessary M (qubitState false) Z left right)))
  · intro hz
    obtain ⟨M, u, v, d, r⟩ := (realizable_iff _ _ _ _).mpr (attain ha hb hz)
    exact ⟨M, u, v, by rw [d, r]; ring⟩

/-- Retaining only the average calibration error loses an exactly
quantifiable amount of squared contrast. -/
theorem pooled_loss (a b : ℝ) :
    ((a+b)*(2-a-b))^2 - capacity a b =
      (a-b)^2 * ((a+b)^2 + (2-a-b)^2 - (a-b)^2) := by
  unfold capacity
  ring

theorem pooling_tight_iff {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) :
    capacity a b ≤ ((a+b)*(2-a-b))^2 ∧
      (capacity a b = ((a+b)*(2-a-b))^2 ↔ a = b) := by
  have pos : 0 < (a+b)^2 + (2-a-b)^2 - (a-b)^2 := by
    have unit : (a-b)^2 ≤ 1 := by
      nlinarith [mul_nonneg (show 0 ≤ 1-(a-b) by linarith [ha.2, hb.1])
        (show 0 ≤ 1+(a-b) by linarith [ha.1, hb.2])]
    nlinarith [sq_nonneg (a+b-1)]
  have eq := pooled_loss a b
  refine ⟨by linarith [mul_nonneg (sq_nonneg (a-b)) pos.le], ?_⟩
  constructor
  · intro tight
    by_contra ne
    linarith [mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) pos]
  · rintro rfl
    unfold capacity
    ring

namespace PortBudget

/-- The squared norms in two rows. The construction factors a nonnegative
rank-one matrix with prescribed diagonal and total mass. -/
theorem allocate {P Q p q : ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (a : 0 ≤ p) (b : 0 ≤ q) (h : (p+q)^2 ≤ P*Q) :
    ∃ u v s t : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ s ∧ 0 ≤ t ∧
      u+v = P ∧ s+t = Q ∧ u*s = p^2 ∧ v*t = q^2 := by
  by_cases z : P*Q = 0
  · obtain ⟨rfl,rfl⟩ : p = 0 ∧ q = 0 := by
      have : p+q = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (p+q)])
      constructor <;> linarith
    exact ⟨P,0,0,Q,hp,le_rfl,le_rfl,hq,by simp⟩
  have P0 : 0 < P := hp.lt_of_ne (fun e => z (by rw [← e, zero_mul]))
  have Q0 : 0 < Q := hq.lt_of_ne (fun e => z (by rw [← e, mul_zero]))
  let d := Real.sqrt (P*Q-(p-q)^2)
  let e := Real.sqrt (P*Q-(p+q)^2)
  let x := (d+e)/2
  let y := (d-e)/2
  have d2 : d^2 = P*Q-(p-q)^2 := Real.sq_sqrt (by nlinarith [mul_nonneg a b])
  have e2 : e^2 = P*Q-(p+q)^2 := Real.sq_sqrt (by linarith)
  have area : p^2+x^2+y^2+q^2 = P*Q := by unfold x y; linarith
  have prod : x*y = p*q := by unfold x y; linarith
  refine ⟨(p^2+x^2)/Q,(y^2+q^2)/Q,(p^2+y^2)/P,(x^2+q^2)/P,
    by positivity, by positivity, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · field_simp; linarith
  · field_simp; linarith
  · field_simp
    linarith only [congrArg (fun z => z^2) prod, congrArg (fun z => p^2*z) area]
  · field_simp
    linarith only [congrArg (fun z => z^2) prod, congrArg (fun z => q^2*z) area]

/-- The real and imaginary parts of two row products, with signs + and -. -/
def Split (M k x y : ℝ) : Prop :=
  ∃ c d i j p q : ℝ, c+d = x ∧ c-d = k ∧ i+j = y ∧
    0 ≤ p ∧ 0 ≤ q ∧ p^2 = c^2+i^2 ∧ q^2 = d^2+j^2 ∧ (p+q)^2 ≤ M

private theorem split_aux {c d y M : ℝ} (h : (|c|+|d|)^2+y^2 ≤ M) :
    Split M (c-d) (c+d) y := by
  let l := |c|+|d|
  have hl : 0 ≤ l := by unfold l; positivity
  rcases hl.eq_or_lt with he|he
  · unfold l at he
    obtain ⟨rfl,rfl⟩ : c = 0 ∧ d = 0 :=
      ⟨abs_eq_zero.mp (by linarith [abs_nonneg c,abs_nonneg d]),
       abs_eq_zero.mp (by linarith [abs_nonneg c,abs_nonneg d])⟩
    exact ⟨0,0,y,0,|y|,0,rfl,rfl,add_zero _,abs_nonneg _,le_rfl,by simp,by simp,by simpa using h⟩
  let r := Real.sqrt (l^2+y^2)
  have hr : r^2 = l^2+y^2 := Real.sq_sqrt (by positivity)
  have leg (v : ℝ) : (|v| * r/l)^2 = v^2+(|v| * y/l)^2 := by
    rw [div_pow, div_pow, mul_pow, mul_pow, sq_abs, hr]
    field_simp
  refine ⟨c,d,|c| * y/l,|d| * y/l,|c| * r/l,|d| * r/l,rfl,rfl,?_,
    by unfold r; positivity,by unfold r; positivity,leg c,leg d,?_⟩
  · rw [← add_div, ← add_mul]
    exact mul_div_cancel_left₀ _ he.ne'
  · rw [← add_div, ← add_mul, show (|c|+|d|)*r/l = r from mul_div_cancel_left₀ _ he.ne', hr]
    exact h

theorem split_iff (M k x y : ℝ) :
    Split M k x y ↔ x^2+y^2 ≤ M ∧ k^2+y^2 ≤ M := by
  constructor
  · rintro ⟨c,d,i,j,p,q,rfl,rfl,rfl,hp,hq,P,Q,h⟩
    have prod : p^2*q^2 = (c^2+i^2)*(d^2+j^2) := by rw [P,Q]
    have bound (z : ℝ) (hz : z^2 ≤ (c^2+i^2)*(d^2+j^2)) : z ≤ p*q := by
      by_contra! gt
      have := pow_lt_pow_left₀ gt (mul_nonneg hp hq) (by decide : 2 ≠ 0)
      rw [mul_pow,prod] at this
      exact this.not_ge hz
    constructor
    · linarith [bound (c*d+i*j) (by linarith [sq_nonneg (c*j-i*d)])]
    · linarith [bound (-c*d+i*j) (by linarith [sq_nonneg (c*j+i*d)])]
  · rintro ⟨a,b⟩
    let c := (x+k)/2
    let d := (x-k)/2
    have u : c+d = x := by unfold c d; ring
    have v : c-d = k := by unfold c d; ring
    rw [← u, ← v]
    apply split_aux
    rw [← u] at a
    rw [← v] at b
    rcases le_total 0 c with hc|hc <;> rcases le_total 0 d with hd|hd <;>
      simp only [abs_of_nonneg,abs_of_nonpos,hc,hd] <;> linarith

/-- Squared constraints for an occupied sector with a single row. -/
def Single (M k x y : ℝ) : Prop := x^2 = k^2 ∧ x^2+y^2 = M

theorem two_iff {M k N l : ℝ} (h : k^2 ≤ M) :
    (∃ x y, Single M k x y ∧ Single N l (-x) (-y)) ↔
      M = N ∧ M-k^2 = N-l^2 := by
  constructor
  · rintro ⟨x,y,⟨a,b⟩,⟨c,d⟩⟩
    constructor <;> linarith
  · rintro ⟨a,b⟩
    have e := Real.sq_sqrt (sub_nonneg.mpr h)
    exact ⟨k,Real.sqrt (M-k^2),⟨rfl,by linarith⟩,by unfold Single; constructor <;> linarith⟩

theorem three_iff {M k N l : ℝ} (h : k^2 ≤ M) :
    (∃ x y, Single M k x y ∧ Split N l (-x) (-y)) ↔
      M ≤ N ∧ M-k^2 ≤ N-l^2 := by
  simp only [split_iff]
  constructor
  · rintro ⟨x,y,⟨a,b⟩,c,d⟩
    constructor <;> linarith
  · rintro ⟨a,b⟩
    have e := Real.sq_sqrt (sub_nonneg.mpr h)
    exact ⟨k,Real.sqrt (M-k^2),⟨rfl,by linarith⟩,by linarith,by linarith⟩

theorem real_three_iff (M k N l : ℝ) :
    (∃ x, Single M k x 0 ∧ Split N l (-x) 0) ↔
      M ≤ N ∧ M = k^2 ∧ l^2 ≤ N := by
  simp only [split_iff]
  constructor
  · rintro ⟨x,⟨a,b⟩,c,d⟩
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨a,b,c⟩
    exact ⟨k,⟨rfl,by linarith⟩,by linarith,by linarith⟩

/-- The difference of the slacks depends only on the midpoint. -/
theorem slack_difference (a b d r : ℝ) :
    ((1-d)*(1-r)-(1-a-b)^2) - (d*r-(b-a)^2) = 2*center a b-(d+r) := by
  unfold center
  ring

theorem two_rates_iff {a b d r : ℝ} (h : (1-a-b)^2 ≤ (1-d)*(1-r)) :
    (∃ x y, Single ((1-d)*(1-r)) (1-a-b) x y ∧ Single (d*r) (b-a) (-x) (-y)) ↔
      d+r = 1 ∧ (a = 1/2 ∨ b = 1/2) := by
  rw [two_iff h]
  constructor
  · rintro ⟨u,v⟩
    have hz : (a-1/2)*(b-1/2) = 0 := by linarith
    exact ⟨by linarith, (mul_eq_zero.mp hz).imp sub_eq_zero.mp sub_eq_zero.mp⟩
  · rintro ⟨u,v|v⟩ <;> subst_vars <;> constructor <;> linarith

/-- For two occupied sectors the open interval between the two midpoints
is exactly the obstruction to using at most three complex rows. -/
theorem four_rates_iff {a b d r : ℝ} (h : Region a b d r) :
    (¬ ((∃ x y, Single ((1-d)*(1-r)) (1-a-b) x y ∧ Split (d*r) (b-a) (-x) (-y)) ∨
        (∃ x y, Single (d*r) (b-a) x y ∧ Split ((1-d)*(1-r)) (1-a-b) (-x) (-y)))) ↔
      (1 < d+r ∧ d+r < 2*center a b) ∨ (2*center a b < d+r ∧ d+r < 1) := by
  rw [three_iff h.2.2.1, three_iff h.2.2.2]
  have hs := slack_difference a b d r
  have hm : (1-d)*(1-r)-d*r = 1-(d+r) := by ring
  constructor
  · intro no
    rcases lt_trichotomy (d+r) 1 with lt|eq|gt
    · right
      exact ⟨by by_contra! bad; exact no (.inr ⟨by linarith,by linarith⟩),lt⟩
    · rcases le_total (2*center a b) (d+r) with a|a
      · exact (no (.inl ⟨by linarith,by linarith⟩)).elim
      · exact (no (.inr ⟨by linarith,by linarith⟩)).elim
    · left
      exact ⟨gt,by by_contra! bad; exact no (.inl ⟨by linarith,by linarith⟩)⟩
  · rintro (⟨u,v⟩|⟨u,v⟩) (⟨w,z⟩|⟨w,z⟩) <;> linarith

end PortBudget

end
end DDF.UnifiedReality.QuantumAndRelativity.PhaseContrast
