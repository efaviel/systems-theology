import DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion
import DDF.UnifiedReality.QuantumAndRelativity.QuantumPersonalRecords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A marginal test for three scalar rows

For a scalar row in the X basis with entries u and v, p and q are their squared
moduli. The two remaining coordinates encode the real and imaginary parts of
conj(u) v. Frame states the four real normalization equations. Row a is the
only row of its parity, padding the other parity with zero rows if necessary.
-/

namespace DDF.UnifiedReality.QuantumAndRelativity.PairedRecordResponse
noncomputable section

structure Row where
  p : ℝ
  q : ℝ
  x : ℝ
  y : ℝ
  hp : 0 ≤ p
  hq : 0 ≤ q
  gram : x^2 + y^2 = p*q

structure Frame (a b c : Row) : Prop where
  p : a.p + b.p + c.p = 1
  q : a.q + b.q + c.q = 1
  x : a.x + b.x + c.x = 0
  y : a.y + b.y + c.y = 0

def delta (a : Row) := a.p - a.q

/-- The probability difference for the selected value of the second bit. -/
def response (a b c : Row) (i j k : Bool) :=
  (if i then delta a else 0) + (if j then delta b else 0) +
  (if k then delta c else 0)

private theorem overlap (b c : Row) :
    0 ≤ b.p*c.p + b.q*c.q - 2*(b.x*c.x + b.y*c.y) := by
  have h : (b.p*c.p + b.q*c.q)^2 - (2*(b.x*c.x + b.y*c.y))^2 =
      (b.p*c.p - b.q*c.q)^2 + 4*(b.x*c.y - b.y*c.x)^2 := by
    have e := congrArg₂ (· * ·) b.gram c.gram
    linarith only [e]
  have hn := add_nonneg (mul_nonneg b.hp c.hp) (mul_nonneg b.hq c.hq)
  by_contra! he
  have hp : 0 < 2*(b.x*c.x + b.y*c.y) - (b.p*c.p + b.q*c.q) := by linarith
  have hq : 0 < 2*(b.x*c.x + b.y*c.y) + (b.p*c.p + b.q*c.q) := by linarith
  nlinarith only [h, mul_pos hp hq, sq_nonneg (b.p*c.p - b.q*c.q),
    sq_nonneg (b.x*c.y - b.y*c.x)]

private theorem det_id {a b c : Row} (h : Frame a b c) :
    1 - a.p - a.q = b.p*c.q + b.q*c.p - 2*(b.x*c.x + b.y*c.y) := by
  have hp : b.p+c.p = 1-a.p := by linarith only [h.p]
  have hq : b.q+c.q = 1-a.q := by linarith only [h.q]
  have hx : b.x+c.x = -a.x := by linarith only [h.x]
  have hy : b.y+c.y = -a.y := by linarith only [h.y]
  have hd : (b.p+c.p)*(b.q+c.q) - ((b.x+c.x)^2+(b.y+c.y)^2) =
      1-a.p-a.q := by
    rw [hp,hq,hx,hy]
    linarith only [a.gram]
  linarith only [hd,b.gram,c.gram]

/-- A continuous lower bound on the cost of reproducing two bit records.
The statistic t is Pr(B=+ | +X) minus Pr(B=+ | -X). -/
theorem three_rows {a b c : Row} (h : Frame a b c) (i j k : Bool) :
    (response a b c i j k)^2 ≤
      |delta a| * |response a b c i j k| + |1-a.p-a.q| := by
  have hz : delta a + delta b + delta c = 0 := by
    unfold delta
    linarith only [h.p,h.q]
  have hbc : -(delta b * delta c) ≤ |1-a.p-a.q| := by
    unfold delta
    linarith only [det_id h, overlap b c, le_abs_self (1-a.p-a.q)]
  have haux (x y : ℝ) (hs : delta a + x + y = 0)
      (hl : -(x*y) ≤ |1-a.p-a.q|) :
      x^2 ≤ |delta a| * |x| + |1-a.p-a.q| := by
    rw [← abs_mul]
    nlinarith only [congrArg (fun z => z*x) hs, hl, neg_le_abs (delta a*x)]
  have hb := haux (delta b) (delta c) hz hbc
  have hc := haux (delta c) (delta b) (by linarith only [hz])
    (by rw [mul_comm]; exact hbc)
  have ha : (delta a)^2 ≤ |delta a| * |delta a| + |1-a.p-a.q| := by
    rw [← sq, sq_abs]
    exact le_add_of_nonneg_right (abs_nonneg _)
  have hab : delta a + delta b = -delta c := by linarith only [hz]
  have hac : delta a + delta c = -delta b := by linarith only [hz]
  have hrest : delta b + delta c = -delta a := by linarith only [hz]
  cases i <;> cases j <;> cases k <;>
    simp only [response, ite_true, Bool.false_eq_true, ite_false, zero_add, add_zero] <;>
    try first | rw [hz] | rw [hab] | rw [hac] | rw [hrest]
  all_goals try simp only [abs_neg, neg_sq, abs_zero, mul_zero, zero_add, show (0:ℝ)^2 = 0 by ring]
  all_goals first | exact ha | exact hb | exact hc | exact abs_nonneg _

/-- If both parity probabilities are one half, each bit has zero response. -/
theorem balanced {a b c : Row} (h : Frame a b c)
    (hp : a.p = 1/2) (hq : a.q = 1/2) (i j k : Bool) :
    response a b c i j k = 0 := by
  have hb := three_rows h i j k
  rw [delta, hp, hq, sub_self, abs_zero, zero_mul, zero_add,
    show (1:ℝ)-1/2-1/2 = 0 by ring, abs_zero] at hb
  nlinarith only [hb]

/-- Agreement or disagreement can supply the singleton row. -/
theorem observed_bound {a b c : Row} (h : Frame a b c) (i j k : Bool)
    (d r : ℝ) (singleton : (a.p = d ∧ a.q = r) ∨ (a.p = 1-d ∧ a.q = 1-r)) :
    (response a b c i j k)^2 ≤
      |d-r| * |response a b c i j k| + |1-d-r| := by
  have hb := three_rows h i j k
  unfold delta at hb
  rcases singleton with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · rwa [hp,hq] at hb
  · rwa [hp,hq, show (1-d)-(1-r) = -(d-r) by ring,
      show 1-(1-d)-(1-r) = -(1-d-r) by ring, abs_neg, abs_neg] at hb

/-- A row labelled by the two displayed bits. -/
structure Labelled where
  row : Row
  first : Bool
  second : Bool

def total (L : List Labelled) (f : Labelled → ℝ) := (L.map f).sum

def normalized (L : List Labelled) : Prop :=
  total L (fun e => e.row.p) = 1 ∧ total L (fun e => e.row.q) = 1 ∧
  total L (fun e => e.row.x) = 0 ∧ total L (fun e => e.row.y) = 0

def statistics (L : List Labelled) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  ((1 - total L (fun e => if e.first then e.row.x else -e.row.x))/2,
   (1 - total L (fun e => if e.second then e.row.x else -e.row.x))/2,
   total L (fun e => if e.first = e.second then 0 else e.row.p),
   total L (fun e => if e.first = e.second then 0 else e.row.q),
   total L (fun e => if e.second then delta e.row else 0))

def two : List Labelled :=
  [⟨⟨1/2, 1/2, 3/10, 2/5, by norm_num, by norm_num, by norm_num⟩, true, true⟩,
   ⟨⟨1/2, 1/2, -3/10, -2/5, by norm_num, by norm_num, by norm_num⟩, false, true⟩]

def four : List Labelled :=
  [⟨⟨9/20, 1/20, 3/20, 0, by norm_num, by norm_num, by norm_num⟩, true, true⟩,
   ⟨⟨1/20, 9/20, 3/20, 0, by norm_num, by norm_num, by norm_num⟩, true, false⟩,
   ⟨⟨9/20, 1/20, -3/20, 0, by norm_num, by norm_num, by norm_num⟩, false, true⟩,
   ⟨⟨1/20, 9/20, -3/20, 0, by norm_num, by norm_num, by norm_num⟩, false, false⟩]

theorem examples :
    normalized two ∧ normalized four ∧
    statistics two = (1/5, 1/2, 1/2, 1/2, 0) ∧
    statistics four = (1/5, 1/2, 1/2, 1/2, 4/5) := by
  norm_num [normalized, total, statistics, two, four, delta, List.sum_cons]

private theorem Frame.cycle {a b c : Row} (h : Frame a b c) : Frame b c a := by
  constructor
  · linarith only [h.p]
  · linarith only [h.q]
  · linarith only [h.x]
  · linarith only [h.y]

private theorem response_cycle (a b c : Row) (i j k : Bool) :
    response b c a j k i = response a b c i j k := by
  unfold response
  ac_rfl

private theorem bound_list (u v w : Labelled) (A B d r t : ℝ)
    (hn : normalized [u,v,w]) (hs : statistics [u,v,w] = (A,B,d,r,t))
    (hd : 0 < d) (hd' : d < 1) :
    t^2 ≤ |d-r| * |t| + |1-d-r| := by
  simp only [normalized, total, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, ← add_assoc] at hn
  have h : Frame u.row v.row w.row := ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2⟩
  simp only [statistics, total, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, ← add_assoc, Prod.mk.injEq] at hs
  have eqd := hs.2.2.1
  have eqr := hs.2.2.2.1
  have eqt : response u.row v.row w.row u.second v.second w.second = t := hs.2.2.2.2
  have single :
      ((u.row.p = d ∧ u.row.q = r) ∨ (u.row.p = 1-d ∧ u.row.q = 1-r)) ∨
      ((v.row.p = d ∧ v.row.q = r) ∨ (v.row.p = 1-d ∧ v.row.q = 1-r)) ∨
      ((w.row.p = d ∧ w.row.q = r) ∨ (w.row.p = 1-d ∧ w.row.q = 1-r)) := by
    by_cases hu : u.first = u.second <;> by_cases hv : v.first = v.second <;>
      by_cases hw : w.first = w.second <;> simp [hu, hv, hw] at eqd eqr
    · exfalso
      linarith only [eqd,hd]
    · exact Or.inr (Or.inr (Or.inl ⟨eqd,eqr⟩))
    · exact Or.inr (Or.inl (Or.inl ⟨eqd,eqr⟩))
    · left
      right
      constructor <;> linarith only [h.p,h.q,eqd,eqr]
    · exact Or.inl (Or.inl ⟨eqd,eqr⟩)
    · right
      left
      right
      constructor <;> linarith only [h.p,h.q,eqd,eqr]
    · right
      right
      right
      constructor <;> linarith only [h.p,h.q,eqd,eqr]
    · exfalso
      linarith only [eqd,h.p,hd']
  rw [← eqt]
  rcases single with hu | hv | hw
  · exact observed_bound h _ _ _ _ _ hu
  · rw [← response_cycle]
    exact observed_bound h.cycle _ _ _ _ _ hv
  · rw [← response_cycle, ← response_cycle]
    exact observed_bound h.cycle.cycle _ _ _ _ _ hw

private def pad : Labelled :=
  ⟨⟨0,0,0,0,le_rfl,le_rfl,by norm_num⟩,true,true⟩

/-- Any list of scalar rows that violates the test needs at least four entries.
Zero rows can be removed first. The test applies to interior disagreement d. -/
theorem four_needed (L : List Labelled) (A B d r t : ℝ)
    (hn : normalized L) (hs : statistics L = (A,B,d,r,t))
    (hd : 0 < d) (hd' : d < 1)
    (violation : |d-r| * |t| + |1-d-r| < t^2) : 4 ≤ L.length := by
  match L with
  | [] => simp [normalized, total] at hn
  | [u] =>
    have hn' : normalized [u,pad,pad] := by
      simpa [normalized,total,pad,List.sum_cons] using hn
    have hs' : statistics [u,pad,pad] = (A,B,d,r,t) := by
      simpa [statistics,total,pad,delta,List.sum_cons] using hs
    exact False.elim (violation.not_ge (bound_list _ _ _ A B d r t hn' hs' hd hd'))
  | [u,v] =>
    have hn' : normalized [u,v,pad] := by
      simpa [normalized,total,pad,List.sum_cons] using hn
    have hs' : statistics [u,v,pad] = (A,B,d,r,t) := by
      simpa [statistics,total,pad,delta,List.sum_cons] using hs
    exact False.elim (violation.not_ge (bound_list _ _ _ A B d r t hn' hs' hd hd'))
  | [u,v,w] =>
    exact False.elim (violation.not_ge (bound_list u v w A B d r t hn hs hd hd'))
  | _::_::_::_::_ => simp

theorem example_cost (L : List Labelled) (hn : normalized L)
    (hs : statistics L = statistics four) : 4 ≤ L.length := by
  apply four_needed L (1/5) (1/2) (1/2) (1/2) (4/5) hn
    (hs.trans examples.2.2.2) <;> norm_num

/-- A single scalar row cannot normalize both columns. -/
theorem at_least_two (L : List Labelled) (hn : normalized L) : 2 ≤ L.length := by
  match L with
  | [] => simp [normalized,total] at hn
  | [u] =>
    simp [normalized,total,List.sum_cons] at hn
    have h := u.row.gram
    rw [hn.1,hn.2.1,hn.2.2.1,hn.2.2.2] at h
    norm_num at h
  | _::_::_ => simp

/-- A uniform tolerance on the two disagreement rates suffices. -/
theorem robust_test (L : List Labelled) (A B d r t ε : ℝ)
    (hn : normalized L) (hs : statistics L = (A,B,d,r,t))
    (hd : |d-1/2| ≤ ε) (hr : |r-1/2| ≤ ε)
    (small : ε < 1/2) (ht : |t| ≤ 1) (margin : 2*ε < t^2) :
    4 ≤ L.length := by
  obtain ⟨hd₁,hd₂⟩ := abs_le.mp hd
  obtain ⟨hr₁,hr₂⟩ := abs_le.mp hr
  have hsum : |d-r| + |1-d-r| ≤ 2*ε := by
    rcases le_total 0 (d-r) with h | h <;>
      rcases le_total 0 (1-d-r) with g | g
    · rw [abs_of_nonneg h, abs_of_nonneg g]
      linarith
    · rw [abs_of_nonneg h, abs_of_nonpos g]
      linarith
    · rw [abs_of_nonpos h, abs_of_nonneg g]
      linarith
    · rw [abs_of_nonpos h, abs_of_nonpos g]
      linarith
  apply four_needed L A B d r t hn hs (by linarith) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left ht (abs_nonneg (d-r))
  linarith only [hmul,hsum,margin]

/-! ## From a DDF measurement to the row coordinates -/

open DDF.Physics.QuantumCore
open DDF.Physics.QuantumDecoherenceAndMeasurement (qubitState)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumPersonalRecords (plus_entry)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement
open DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection (Z)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion (phased signGate)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordNoise (reference weight weight_total)
open Matrix Finset
open scoped Matrix

variable {W : Type} [Fintype W] (M : Device Bool Unit W) (f g : W → Bool)

private theorem port_prob (w : W) :
    M.prob (qubitState false) w =
      ((star (M.K w () false + M.K w () true) *
        (M.K w () false + M.K w () true)) / 2).re := by
  unfold Device.prob Device.effect Density.expect
  congr 1
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, plus_entry]
  ring

private theorem flipped_prob (w : W) :
    (phased M Z).prob (qubitState false) w =
      ((star (M.K w () false - M.K w () true) *
        (M.K w () false - M.K w () true)) / 2).re := by
  have eq : (phased M Z).K w () false + (phased M Z).K w () true =
      M.K w () false - M.K w () true := by
    simp [phased,signGate,Z,DDF.Physics.QuantumStatesAndObservables.coordinateMeasurement,
      Matrix.mul_apply,sub_eq_add_neg]
  rw [port_prob, eq]

def crossTerm (w : W) : ℂ :=
  star (M.K w () false + M.K w () true) * (M.K w () false - M.K w () true) / 2

private theorem gram_eq (a b : ℂ) :
    ((star a * b / 2).re)^2 + ((star a * b / 2).im)^2 =
      (star a * a / 2).re * (star b * b / 2).re := by
  simp [Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring

def port (w : W) : Row where
  p := M.prob (qubitState false) w
  q := (phased M Z).prob (qubitState false) w
  x := (crossTerm M w).re
  y := (crossTerm M w).im
  hp := M.nonneg _ _
  hq := (phased M Z).nonneg _ _
  gram := by rw [port_prob, flipped_prob]; exact gram_eq _ _

theorem cross_sum : ∑ w, crossTerm M w = 0 := by
  have h (i j : Bool) :
      ∑ w, star (M.K w () i) * M.K w () j = if i = j then 1 else 0 := by
    have e := congrArg (fun N : Matrix Bool Bool ℂ => N i j) M.complete
    simpa [Matrix.sum_apply,Matrix.mul_apply, Matrix.one_apply] using e
  unfold crossTerm
  simp only [star_add,add_mul,mul_sub, ← Finset.sum_div,
    Finset.sum_add_distrib, Finset.sum_sub_distrib,h]
  norm_num

/-- The first and second bits in the paper use false for the positive result. -/
def encode (w : W) : Labelled := ⟨port M w, !(f w), !(g w)⟩

open Classical in
def live := univ.filter fun w => M.K w ≠ 0

def rows := (live M).toList.map (encode M f g)

private theorem totals (F : Labelled → ℝ)
    (zero : ∀ w, M.K w = 0 → F (encode M f g w) = 0) :
    total (rows M f g) F = ∑ w, F (encode M f g w) := by
  classical
  unfold total rows
  rw [List.map_map, Finset.sum_map_toList]
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro w _ hw
  exact zero w (by simpa [live] using hw)

private theorem port_zero (w : W) (h : M.K w = 0) :
    (port M w).p = 0 ∧ (port M w).q = 0 ∧ (port M w).x = 0 ∧ (port M w).y = 0 := by
  simp [port,port_prob,crossTerm,h,phased]

theorem normalized_rows : normalized (rows M f g) := by
  unfold normalized
  refine ⟨?_,?_,?_,?_⟩
  · rw [totals M f g _ (fun w h => (port_zero M w h).1)]
    exact M.total _
  · rw [totals M f g _ (fun w h => (port_zero M w h).2.1)]
    exact (phased M Z).total _
  · rw [totals M f g _ (fun w h => (port_zero M w h).2.2.1)]
    change ∑ w, (crossTerm M w).re = 0
    rw [← Complex.re_sum,cross_sum,Complex.zero_re]
  · rw [totals M f g _ (fun w h => (port_zero M w h).2.2.2)]
    change ∑ w, (crossTerm M w).im = 0
    rw [← Complex.im_sum,cross_sum,Complex.zero_im]

/-- Probability of the positive second result on +X minus that on -X. -/
def responseOf (g : W → Bool) : ℝ :=
  ∑ w, if g w then 0 else
    M.prob (qubitState false) w - (phased M Z).prob (qubitState false) w

def ordinaryDisagreement := M.disagreement (qubitState false) f g

def phaseDisagreement := (phased M Z).disagreement (qubitState false) f g

private theorem ref_prob (w : W) (b : Bool) :
    reference M (qubitState false) Z w b =
      (star (M.K w () b) * M.K w () b / 2).re := by
  let L := (Device.measure Z).follow (fun _ => M)
  have h : L.K (b,w) () false + L.K (b,w) () true = M.K w () b := by
    cases b <;> simp [L, Device.follow, Device.measure, Z,
      DDF.Physics.QuantumStatesAndObservables.coordinateMeasurement, Matrix.mul_apply]
  change L.prob _ _ = _
  rw [port_prob, h]

private theorem calibration (read : W → Bool) :
    (1 - ∑ w, if !(read w) then (port M w).x else -(port M w).x) / 2 =
        M.errorRate (qubitState false) Z read := by
  have h (w : W) : (if !(read w) then (port M w).x else -(port M w).x) =
      weight M (qubitState false) Z w - 2 * reference M (qubitState false) Z w (!(read w)) := by
    cases e : read w <;> simp [weight, ref_prob,port,crossTerm,Complex.div_ofNat_re] <;> ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib,weight_total,← Finset.mul_sum]
  unfold reference Device.errorRate
  ring

/-- The same four rates as the original device, together with its marginal response. -/
theorem observable_stats :
    statistics (rows M f g) =
      (M.errorRate (qubitState false) Z f, M.errorRate (qubitState false) Z g,
       ordinaryDisagreement M f g,phaseDisagreement M f g,responseOf M g) := by
  unfold statistics
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> dsimp only
  · rw [totals M f g _ (by
      intro w h
      simp [encode,(port_zero M w h).2.2.1])]
    exact calibration M f
  · rw [totals M f g _ (by
      intro w h
      simp [encode,(port_zero M w h).2.2.1])]
    exact calibration M g
  · rw [totals M f g _ (by
      intro w h
      simp [encode,(port_zero M w h).1])]
    simp [ordinaryDisagreement,Device.disagreement,encode,port]
  · rw [totals M f g _ (by
      intro w h
      simp [encode,(port_zero M w h).2.1])]
    simp [phaseDisagreement,Device.disagreement,encode,port]
  · rw [totals M f g _ (by
      intro w h
      simp [encode,delta,(port_zero M w h).1,(port_zero M w h).2.1])]
    simp [encode,delta,port,responseOf]
    apply Finset.sum_congr rfl
    intro w _
    cases g w <;> simp

theorem four_live_rows (hd : 0 < ordinaryDisagreement M f g)
    (hd' : ordinaryDisagreement M f g < 1)
    (test : |ordinaryDisagreement M f g - phaseDisagreement M f g| * |responseOf M g| +
        |1 - ordinaryDisagreement M f g - phaseDisagreement M f g| < (responseOf M g)^2) :
    4 ≤ (live M).card := by
  simpa [rows] using four_needed _ _ _ _ _ _ (normalized_rows M f g)
    (observable_stats M f g) hd hd' test

/-- With balanced disagreement, even a small nonzero marginal is decisive. -/
theorem balanced_device (hd : ordinaryDisagreement M f g = 1/2)
    (hr : phaseDisagreement M f g = 1/2) (ht : responseOf M g ≠ 0) :
    4 ≤ (live M).card := by
  apply four_live_rows M f g
  · rw [hd]
    norm_num
  · rw [hd]
    norm_num
  · rw [hd,hr,sub_self,abs_zero,zero_mul,zero_add,
      show (1:ℝ) - 1/2 - 1/2 = 0 by ring, abs_zero]
    exact sq_pos_of_ne_zero ht

end
end DDF.UnifiedReality.QuantumAndRelativity.PairedRecordResponse
