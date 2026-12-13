import DDF.UnifiedReality.QuantumAndRelativity.SignedRecordCells

/-!
# A polynomial test for three binary readers

Collect the two distributions into four cells modulo complements.
Calibration leaves one common scalar free. The four allowed intervals
for it have a joint intersection precisely when they meet pairwise.
The final inequalities contain no square roots or existential variables.
-/

namespace DDF.UnifiedReality.QuantumAndRelativity.ThreeReaderCriterion

open Finset
open DDF.UnifiedReality.QuantumAndRelativity.SignedRecordCells
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion (discriminant)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement (Device)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion (phased)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection (Z)
open DDF.Physics.QuantumDecoherenceAndMeasurement (qubitState)

noncomputable section

section Compress

variable {I J K : Type} [Fintype J] [Fintype K] [DecidableEq K]

def pool (s : J → K) (v : J → ℝ) (k : K) :=
  ∑ j, if s j = k then v j else 0

theorem weighted (s : J → K) (v : J → ℝ) (w : K → ℝ) :
    ∑ k, w k * pool s v k = ∑ j, w (s j) * v j := by
  simp only [pool, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

theorem total (s : J → K) (v : J → ℝ) : ∑ k, pool s v k = ∑ j, v j := by
  simpa using weighted s v (fun _ => 1)

theorem linear {p q u : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (b : u^2 ≤ p*q) (t : ℝ) :
    2*t*u ≤ p + t^2*q := by
  rcases hq.eq_or_lt with h | h
  · subst q
    have hu : u = 0 := by nlinarith [sq_nonneg u]
    simpa [hu] using hp
  apply le_of_mul_le_mul_right _ h
  nlinarith only [b, sq_nonneg (u-t*q)]

omit [Fintype K] in
theorem pool_bound (s : J → K) (p q u : J → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) (h : ∀ j, (u j)^2 ≤ p j * q j) (k : K) :
    (pool s u k)^2 ≤ pool s p k * pool s q k := by
  apply discriminant (Finset.sum_nonneg fun j _ => ite_nonneg (hq j) le_rfl)
  intro t
  simp only [pool, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  split
  · exact linear (hp j) (hq j) (h j) t
  · simp

/-- A finite list of outcomes may be pushed through any classification
whose labels specify colors up to simultaneous complement. -/
theorem compress (C : Cells I J) (a : I → ℝ) (d r : I → I → ℝ) (h : Fits C a d r)
    (s : J → K) (flip : J → Bool) (paint : K → I → Bool)
    (matchColor : ∀ j i, C.color j i =
      if flip j then !(paint (s j) i) else paint (s j) i) :
    ∃ D : Cells I K, D.color = paint ∧ Fits D a d r := by
  let v := fun j => if flip j then -C.u j else C.u j
  have pos (k : K) : 0 ≤ pool s C.p k :=
    Finset.sum_nonneg fun j _ => ite_nonneg (C.pos j) le_rfl
  have pos' (k : K) : 0 ≤ pool s C.q k :=
    Finset.sum_nonneg fun j _ => ite_nonneg (C.pos' j) le_rfl
  have b (j) : (v j)^2 ≤ C.p j * C.q j := by
    dsimp only [v]
    split <;> simpa using C.bound j
  have pair (x : J → ℝ) (i l : I) :
      (∑ j, if C.color j i = C.color j l then 0 else x j) =
      ∑ k, if paint k i = paint k l then 0 else pool s x k := by
    have eq := weighted s x (fun k => if paint k i = paint k l then 0 else 1)
    simp only [ite_mul, zero_mul, one_mul] at eq
    rw [eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [matchColor, matchColor]
    cases flip j <;> simp
  refine ⟨⟨pool s C.p, pool s C.q, pool s v, paint, pos, pos',
    pool_bound s C.p C.q v C.pos C.pos' b, (total s C.p).trans C.total,
    (total s C.q).trans C.total'⟩, rfl, ?_, fun i l => (h.2.1 i l).trans (pair C.p i l),
    fun i l => (h.2.2 i l).trans (pair C.q i l)⟩
  intro i
  change 1 - 2 * a i = ∑ k, if paint k i then -(pool s v k) else pool s v k
  have eq := weighted s v (fun k => if paint k i then -1 else 1)
  simp only [ite_mul, neg_one_mul, one_mul] at eq
  rw [eq, h.1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [matchColor]
  dsimp only [v]
  cases flip j <;> cases paint (s j) i <;> simp

end Compress

section Intervals

variable {K : Type} [Fintype K] [Nonempty K]

/-- Sign-sensitive squaring avoids false rejections when radii differ. -/
def pairTest (x y p q : ℝ) : Prop :=
  let gap := (x-y)^2 - p - q
  gap ≤ 0 ∨ gap^2 ≤ 4*p*q

theorem pair_iff {x y p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    pairTest x y p q ↔ |x-y| ≤ Real.sqrt p + Real.sqrt q := by
  have ep := Real.sq_sqrt hp
  have eq := Real.sq_sqrt hq
  let gap := (x-y)^2 - p - q
  let z := 2 * Real.sqrt p * Real.sqrt q
  have pos : 0 ≤ z := by unfold z; positivity
  have zz : z^2 = 4*p*q := by unfold z; rw [mul_pow, mul_pow, ep, eq]; ring
  have aux : pairTest x y p q ↔ gap ≤ z := by
    change (gap ≤ 0 ∨ gap^2 ≤ 4*p*q) ↔ _
    rw [← zz]
    constructor
    · rintro (h | h)
      · exact h.trans pos
      · nlinarith
    · intro h
      by_cases h0 : gap ≤ 0
      · exact Or.inl h0
      · right
        nlinarith
  rw [aux, ← sq_le_sq₀ (abs_nonneg _) (show 0 ≤ Real.sqrt p + Real.sqrt q by positivity),
    sq_abs]
  unfold gap z
  constructor <;> intro h <;> nlinarith only [h, ep, eq]

theorem intervals (x r : K → ℝ) (hr : ∀ i, 0 ≤ r i) :
    (∃ c : ℝ, ∀ i, (c - x i)^2 ≤ r i) ↔
    ∀ i j, pairTest (x i) (x j) (r i) (r j) := by
  have sq (c : ℝ) (i : K) : (c - x i)^2 ≤ r i ↔
      x i - Real.sqrt (r i) ≤ c ∧ c ≤ x i + Real.sqrt (r i) := by
    conv => lhs; rhs; rw [← Real.sq_sqrt (hr i)]
    rw [sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg _), abs_le]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  simp_rw [sq, pair_iff (hr _) (hr _), abs_le]
  constructor
  · rintro ⟨c,h⟩ i j
    obtain ⟨a,b⟩ := h i
    obtain ⟨u,v⟩ := h j
    constructor <;> linarith
  · intro h
    obtain ⟨m,_,hmax⟩ := Finset.exists_max_image Finset.univ
      (fun i => x i - Real.sqrt (r i)) Finset.univ_nonempty
    refine ⟨x m - Real.sqrt (r m), fun i => ⟨hmax i (mem_univ _), ?_⟩⟩
    linarith only [(h m i).2]

end Intervals

/-- Coordinate order is 01, 02, 12. -/
def distance (v : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![0,v 0,v 1], ![v 0,0,v 2], ![v 1,v 2,0]]

def weights (v : Fin 3 → ℝ) : Fin 4 → ℝ :=
  let s := (v 0 + v 1 + v 2)/2
  ![1-s, s-v 2, s-v 1, s-v 0]

def paint : Fin 4 → Fin 3 → Bool :=
  ![![false,false,false], ![true,false,false], ![false,true,false], ![false,false,true]]

def majority (f : Fin 3 → Bool) := (f 0 && f 1) || (f 1 && f 2) || (f 0 && f 2)

def tag (f : Fin 3 → Bool) : Fin 4 :=
  if f 0 ≠ majority f then 1 else
  if f 1 ≠ majority f then 2 else
  if f 2 ≠ majority f then 3 else 0

theorem color_rule (f : Fin 3 → Bool) (i : Fin 3) :
    f i = if majority f then !(paint (tag f) i) else paint (tag f) i := by
  fin_cases i <;> cases h₀ : f 0 <;> cases h₁ : f 1 <;> cases h₂ : f 2 <;>
    simp [tag, majority, paint, h₀, h₁, h₂]

theorem weights_iff (v : Fin 3 → ℝ) (p : Fin 4 → ℝ) :
    (∀ i j, distance v i j = ∑ k, if paint k i = paint k j then 0 else p k) ∧
      ∑ k, p k = 1 ↔ p = weights v := by
  constructor
  · rintro ⟨h, t⟩
    have x := h 0 1
    have y := h 0 2
    have z := h 1 2
    simp [Fin.sum_univ_four, distance, paint] at x y z t
    funext i
    fin_cases i <;> simp [weights] <;> linarith
  · rintro rfl
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, distance, paint, weights] <;> ring
    · simp [Fin.sum_univ_four, weights]
      ring

def centers (a : Fin 3 → ℝ) : Fin 4 → ℝ :=
  let t := fun i => 1-2*a i
  ![t 0+t 1+t 2, t 0, t 1, t 2]

def signed (a : Fin 3 → ℝ) (c : ℝ) : Fin 4 → ℝ :=
  let t := fun i => 1-2*a i
  ![(t 0+t 1+t 2-c)/2, (c-t 0)/2, (c-t 1)/2, (c-t 2)/2]

theorem bias_iff (a : Fin 3 → ℝ) (u : Fin 4 → ℝ) :
    (∀ i, 1-2*a i = ∑ k, if paint k i then -u k else u k) ↔
      ∃ c : ℝ, u = signed a c := by
  constructor
  · intro h
    have x := h 0
    have y := h 1
    have z := h 2
    simp [Fin.sum_univ_four, paint] at x y z
    refine ⟨u 0 + u 1 + u 2 + u 3, ?_⟩
    funext i
    fin_cases i <;> simp [signed] <;> linarith
  · rintro ⟨c, rfl⟩ i
    fin_cases i <;> simp [Fin.sum_univ_four, paint, signed] <;> ring

theorem signed_bound (a : Fin 3 → ℝ) (c : ℝ) (i : Fin 4) (p q : ℝ) :
    (signed a c i)^2 ≤ p*q ↔ (c - centers a i)^2 ≤ 4*p*q := by
  have e : (c - centers a i)^2 = 4*(signed a c i)^2 := by
    fin_cases i <;> simp [signed, centers] <;> ring
  rw [e]
  constructor <;> intro h <;> linarith

def Test (a d r : Fin 3 → ℝ) : Prop :=
  (∀ k, 0 ≤ weights d k) ∧ (∀ k, 0 ≤ weights r k) ∧
  ∀ i j, pairTest (centers a i) (centers a j)
    (4*weights d i*weights r i) (4*weights d j*weights r j)

theorem three_iff (a d r : Fin 3 → ℝ) :
    (∃ (W : Type) (_ : Fintype W) (M : Device Bool Unit W) (f : Fin 3 → W → Bool),
       (∀ i, M.errorRate (qubitState false) Z (f i) = a i) ∧
       (∀ i k, M.disagreement (qubitState false) (f i) (f k) = distance d i k) ∧
       (∀ i k, (phased M Z).disagreement (qubitState false) (f i) (f k) = distance r i k)) ↔
    Test a d r := by
  rw [signed_iff]
  let R := fun i => 4*weights d i*weights r i
  have aux (hp : ∀ k, 0 ≤ weights d k) (hq : ∀ k, 0 ≤ weights r k) :=
    intervals (centers a) R (fun i => mul_nonneg (mul_nonneg (by norm_num) (hp i)) (hq i))
  constructor
  · rintro ⟨J, inst, C, h⟩
    obtain ⟨D, col, b, x, y⟩ := compress C a _ _ h
      (fun j => tag (C.color j)) (fun j => majority (C.color j)) paint (fun j => color_rule _)
    rw [col] at b x y
    have pd := (weights_iff d D.p).mp ⟨x, D.total⟩
    have qr := (weights_iff r D.q).mp ⟨y, D.total'⟩
    obtain ⟨c, sc⟩ := (bias_iff a D.u).mp b
    have hp := D.pos
    have hq := D.pos'
    rw [pd] at hp
    rw [qr] at hq
    refine ⟨hp, hq, (aux hp hq).mp ⟨c, fun i => (signed_bound a c i _ _).mp ?_⟩⟩
    rw [← pd, ← qr, ← sc]
    exact D.bound i
  · rintro ⟨hp,hq,test⟩
    obtain ⟨c, hc⟩ := (aux hp hq).mpr test
    obtain ⟨x,t⟩ := (weights_iff d (weights d)).mpr rfl
    obtain ⟨y,v⟩ := (weights_iff r (weights r)).mpr rfl
    exact ⟨Fin 4, inferInstance, ⟨weights d, weights r, signed a c, paint, hp, hq,
      fun i => (signed_bound a c i _ _).mpr (hc i), t, v⟩,
      (bias_iff a (signed a c)).mpr ⟨c,rfl⟩, x, y⟩

open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion (Region)

/-- Each pair and even the aggregate split test passes. The four interval test fails. -/
theorem strict_separation :
    Region (1/8) (1/8) (1/10) (7/20) ∧
    Region (1/8) (1/4) (3/20) (21/40) ∧
    ¬ Test (fun _ => 1/8) (fun _ => 1/10) (fun _ => 7/20) := by
  refine ⟨by norm_num [Region], by norm_num [Region], fun h => ?_⟩
  have b := h.2.2 0 1
  norm_num [pairTest, centers, weights] at b

end
end DDF.UnifiedReality.QuantumAndRelativity.ThreeReaderCriterion
