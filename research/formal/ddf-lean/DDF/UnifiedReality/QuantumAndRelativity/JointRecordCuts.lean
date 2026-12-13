import DDF.UnifiedReality.QuantumAndRelativity.PhaseContrast

/-!
# Simultaneous phase disagreements after ordinary unanimity

The same ordinary, reference and sign protocols are used throughout.
Each reader is a binary function of the same fine outcome. When the
ordinary readings agree almost surely, the possible matrices of phased
disagreements are the cut polytope scaled by 4a(1-a), where a is the
calibration error of any one reader. A mixture of labeled copies of the
two-pointer qubit realizes every such matrix.
-/

namespace DDF.UnifiedReality.QuantumAndRelativity.JointRecordCuts

open DDF.Physics.QuantumCore
open DDF.Physics.QuantumDecoherenceAndMeasurement (qubitState)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection (Z)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion.Realization
open Matrix Finset

noncomputable section

variable {I J : Type} {S R W : Type} [Fintype S] [DecidableEq S]
  [Fintype R] [Fintype W]

/-- A finite random cut. Constant colorings are permitted. -/
structure Law (I J : Type) [Fintype J] where
  mass : J → ℝ
  nonneg : ∀ j, 0 ≤ mass j
  total : ∑ j, mass j = 1
  color : J → I → Bool

variable [Fintype J]

def Law.dist (L : Law I J) (i k : I) : ℝ :=
  ∑ j, if L.color j i = L.color j k then 0 else L.mass j

def cap (a : ℝ) := 4*a*(1-a)

/-- The free scale is equivalent to mixing in a constant coloring. -/
def Represented (a : ℝ) (r : I → I → ℝ) :=
  ∃ (J : Type) (_ : Fintype J) (L : Law I J) (t : ℝ),
    0 ≤ t ∧ t ≤ cap a ∧ ∀ i k, r i k = t * L.dist i k

section Necessary

variable (M : Device S R W) (ρ : Density S) (P : ProjectiveMeasurement S Bool)
  (f : I → W → Bool)

theorem same_errors (g h : W → Bool) (d : M.disagreement ρ g h = 0) :
    M.errorRate ρ P h = M.errorRate ρ P g ∧
      (phased M P).disagreement ρ g h ≤ cap (M.errorRate ρ P g) := by
  obtain ⟨_, _, b, c⟩ := necessary M ρ P g h
  rw [d, zero_mul] at c
  have eq := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm c (sq_nonneg _)))
  rw [d, eq] at b
  exact ⟨eq, by unfold cap; nlinarith only [b]⟩

open scoped Classical in
/-- A synthetic second readout flips precisely on a split of the panel.
It uses the same carrier as the original readers. -/
def splitBit (a : I) (w : W) :=
  if ∃ i k, f i w ≠ f k w then !(f a w) else f a w

open scoped Classical in
theorem split_prob (a : I) (w : W) :
    (if f a w = splitBit f a w then 0 else M.prob ρ w) =
      if ∃ i k, f i w ≠ f k w then M.prob ρ w else 0 := by
  unfold splitBit
  split <;> cases h : f a w <;> simp

theorem joint_necessary (a : I) (unanimous : ∀ i k, M.disagreement ρ (f i) (f k) = 0) :
    Represented (M.errorRate ρ P (f a))
      (fun i k => (phased M P).disagreement ρ (f i) (f k)) := by
  classical
  let split := fun w => ∃ i k, f i w ≠ f k w
  have vanishes (w : W) (d : split w) : M.prob ρ w = 0 := by
    obtain ⟨i,k,ne⟩ := d
    have h : (if f i w = f k w then 0 else M.prob ρ w) ≤ M.disagreement ρ (f i) (f k) :=
      single_le_sum (s := univ) (f := fun v => if f i v = f k v then 0 else M.prob ρ v)
        (fun v _ => by split <;> first | exact le_rfl | exact M.nonneg ρ v) (mem_univ w)
    rw [ite_eq_right ne, unanimous] at h
    exact le_antisymm h (M.nonneg ρ w)
  have zero : M.disagreement ρ (f a) (splitBit f a) = 0 := by
    apply sum_eq_zero
    intro w _
    rw [split_prob]
    split
    · exact vanishes _ ‹_›
    · rfl
  let N := phased M P
  let weight := fun w => if split w then N.prob ρ w else 0
  let t := ∑ w, weight w
  have wt (w : W) : 0 ≤ weight w := by
    unfold weight
    split <;> first | exact N.nonneg ρ w | exact le_rfl
  have pos : 0 ≤ t := sum_nonneg fun w _ => wt w
  have upper : t ≤ cap (M.errorRate ρ P (f a)) := by
    have bound := (same_errors M ρ P (f a) (splitBit f a) zero).2
    unfold Device.disagreement at bound
    simp_rw [split_prob] at bound
    exact bound
  let mass : W → ℝ := fun w => if t = 0 then M.prob ρ w else weight w / t
  have total : ∑ w, mass w = 1 := by
    by_cases h : t = 0
    · simp only [mass, ite_eq_left h, M.total]
    · simp only [mass, ite_eq_right h, ← Finset.sum_div]
      exact div_self h
  have nonneg (w : W) : 0 ≤ mass w := by
    unfold mass
    split
    · exact M.nonneg ρ w
    · exact div_nonneg (wt w) pos
  let L : Law I W := ⟨mass, nonneg, total, fun w i => f i w⟩
  refine ⟨W, inferInstance, L, t, pos, upper, ?_⟩
  intro i k
  unfold Law.dist Device.disagreement
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  change (if f i w = f k w then 0 else N.prob ρ w) =
    t * (if f i w = f k w then 0 else mass w)
  split
  · rw [mul_zero]
  · next ne =>
    have sw : split w := ⟨i,k,ne⟩
    have hw : weight w = N.prob ρ w := ite_eq_left sw
    rw [← hw]
    by_cases h : t = 0
    · have small : weight w ≤ t := single_le_sum (fun v _ => wt v) (mem_univ w)
      rw [h, zero_mul]
      exact le_antisymm (small.trans h.le) (wt w)
    · simp only [mass, ite_eq_right h, mul_div_cancel₀ _ h]

end Necessary

section Construction

variable (L : Law I J) (M : Device S R W) (ρ : Density S) (P : ProjectiveMeasurement S Bool)

omit [Fintype S] [DecidableEq S] in
private theorem scale (j : J) (A : Matrix R S ℂ) :
    (Real.sqrt (L.mass j) • A)ᴴ * (Real.sqrt (L.mass j) • A) =
      L.mass j • (Aᴴ * A) := by
  rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Real.mul_self_sqrt (L.nonneg j)]

def mix : Device S R (J × W) where
  K v := Real.sqrt (L.mass v.1) • M.K v.2
  complete := by
    rw [Fintype.sum_prod_type]
    simp only [scale, ← Finset.smul_sum, M.complete, ← Finset.sum_smul, L.total, one_smul]

def chooseBit (g h : W → Bool) (i : I) (v : J × W) :=
  if L.color v.1 i then h v.2 else g v.2

theorem mix_error (g h : W → Bool) (a : ℝ) (hg : M.errorRate ρ P g = a)
    (hh : M.errorRate ρ P h = a) (i : I) :
    (mix L M).errorRate ρ P (chooseBit L g h i) = a := by
  have prob (j : J) (w : W) (b : Bool) :
      ((Device.measure P).follow fun _ => mix L M).prob ρ (b,j,w) =
        L.mass j * ((Device.measure P).follow fun _ => M).prob ρ (b,w) := by
    simp only [Device.prob, Device.effect, Device.follow, mix, Matrix.smul_mul,
      scale, Density.expect_smul]
  unfold Device.errorRate
  rw [Fintype.sum_prod_type, ← one_mul a, ← L.total, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [prob, chooseBit, ← mul_sum]
  cases v : L.color j i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact congrArg (L.mass j * ·) hg
  · simp only [↓reduceIte]
    exact congrArg (L.mass j * ·) hh

theorem mix_disagreement (g h : W → Bool) (i k : I) :
    (mix L M).disagreement ρ (chooseBit L g h i) (chooseBit L g h k) =
      M.disagreement ρ g h * L.dist i k := by
  have prob (j : J) (w : W) : (mix L M).prob ρ (j,w) = L.mass j * M.prob ρ w := by
    simp only [Device.prob, Device.effect, mix, scale, Density.expect_smul]
  unfold Device.disagreement Law.dist
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_comm, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  cases a : L.color j i <;> cases b : L.color j k <;>
    cases c : g w <;> cases d : h w <;> simp [chooseBit, a, b, c, d, prob]

theorem phase_mix : phased (mix L M) P = mix L (phased M P) := by
  simp only [phased, mix, Matrix.smul_mul]

theorem joint_sufficient (a : ℝ) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ cap a) :
    ∃ (M : Device Bool Unit (J × Port)) (f : I → J × Port → Bool),
      (∀ i, M.errorRate (qubitState false) Z (f i) = a) ∧
      (∀ i k, M.disagreement (qubitState false) (f i) (f k) = 0) ∧
      ∀ i k, (phased M Z).disagreement (qubitState false) (f i) (f k) = t * L.dist i k := by
  unfold cap at hi
  have region : Region a a 0 t := by
    exact ⟨by norm_num, ⟨lo, by nlinarith [sq_nonneg (1-2*a)]⟩, by nlinarith, by simp⟩
  obtain ⟨M,u,v,d,r⟩ := (realizable_iff _ _ _ _).mpr region
  refine ⟨mix L M, chooseBit L left right, mix_error L M _ _ _ _ _ u v, ?_, ?_⟩
  · intro i k
    rw [mix_disagreement, d, zero_mul]
  · intro i k
    rw [phase_mix, mix_disagreement, r]

end Construction

/-- Exact common-device criterion. Necessity above also applies with
arbitrary finite input and residual dimensions. -/
theorem panel_iff (anchor : I) (a : ℝ) (r : I → I → ℝ) :
    (∃ (W : Type) (_ : Fintype W) (M : Device Bool Unit W) (f : I → W → Bool),
      (∀ i, M.errorRate (qubitState false) Z (f i) = a) ∧
      (∀ i k, M.disagreement (qubitState false) (f i) (f k) = 0) ∧
      ∀ i k, (phased M Z).disagreement (qubitState false) (f i) (f k) = r i k) ↔
      Represented a r := by
  constructor
  · rintro ⟨W,inst,M,f,err,zero,eq⟩
    have h := joint_necessary M (qubitState false) Z f anchor zero
    rw [err] at h
    simpa only [eq] using h
  · rintro ⟨U,inst,L,t,lo,hi,dist⟩
    obtain ⟨M,f,err,zero,eq⟩ := joint_sufficient L a t lo hi
    exact ⟨_, inferInstance, M, f, err, zero, fun i k => (eq i k).trans (dist i k).symm⟩

/-- A three-reader inequality missing from separate pair tests. -/
theorem triangle_budget {a : ℝ} {r : I → I → ℝ} (h : Represented a r) (i j k : I) :
    r i j + r j k + r k i ≤ 2 * cap a := by
  obtain ⟨U,inst,L,t,lo,hi,law⟩ := h
  have bound : L.dist i j + L.dist j k + L.dist k i ≤ 2 := by
    unfold Law.dist
    rw [← sum_add_distrib, ← sum_add_distrib, ← mul_one (2:ℝ), ← L.total, mul_sum]
    refine sum_le_sum fun v _ => ?_
    cases x : L.color v i <;> cases y : L.color v j <;> cases z : L.color v k <;>
      simp <;> linarith [L.nonneg v]
  rw [law, law, law, ← mul_add, ← mul_add]
  exact (mul_le_mul_of_nonneg_left bound lo).trans (by linarith)

/-- Each pair is realizable. Even the ordinary and phase disagreement
triangles separately admit classical laws. The shared device is impossible. -/
theorem three_reader_obstruction :
    Region (1/8) (1/8) 0 (7/16) ∧
    ¬ Represented (1/8) (fun i j : Fin 3 => if i = j then 0 else 7/16) := by
  constructor
  · norm_num [Region]
  · intro h
    have b := triangle_budget h 0 1 2
    norm_num [cap] at b

/-- Binary postprocessing turns the event "not all three agree" into a
single disagreement. It requires no extra measurement or hidden labels. -/
def flag (f g h : W → Bool) (w : W) :=
  if f w = g w ∧ g w = h w then f w else !(f w)

theorem perimeter (M : Device S R W) (ρ : Density S) (f g h : W → Bool) :
    (M.disagreement ρ f g + M.disagreement ρ g h + M.disagreement ρ h f) / 2 =
      M.disagreement ρ f (flag f g h) := by
  unfold Device.disagreement
  rw [← sum_add_distrib, ← sum_add_distrib, Finset.sum_div]
  refine sum_congr rfl fun w _ => ?_
  cases u : f w <;> cases v : g w <;> cases z : h w <;>
    simp [flag, u, v, z]

/-- Still necessary when ordinary disagreements are nonzero. The auxiliary
calibration error b need not be supplied by an experimenter. -/
theorem perimeter_region (M : Device S R W) (ρ : Density S)
    (P : ProjectiveMeasurement S Bool) (f g h : W → Bool) :
    let N := phased M P
    ∃ b, Region (M.errorRate ρ P f) b
      ((M.disagreement ρ f g + M.disagreement ρ g h + M.disagreement ρ h f)/2)
      ((N.disagreement ρ f g + N.disagreement ρ g h + N.disagreement ρ h f)/2) := by
  dsimp only
  rw [perimeter, perimeter]
  exact ⟨_, necessary M ρ P f (flag f g h)⟩

/-- Interior obstruction for a symmetric triangle. All pair tests are
strict, yet no single device with these three pairs can exist. -/
theorem interior_obstruction :
    Region (1/8) (1/8) (1/100) (2/5) ∧
    ¬ ∃ b, Region (1/8) b (3*(1/100)/2) (3*(2/5)/2) := by
  constructor
  · norm_num [Region]
  · rintro ⟨b,_,_,h,k⟩
    have hi : b < 11/50 := by
      by_contra! ge
      nlinarith only [k, ge]
    nlinarith only [h, hi]

end
end DDF.UnifiedReality.QuantumAndRelativity.JointRecordCuts
