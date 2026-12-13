import DDF.UnifiedReality.CrossLayerSpine.OntologyToPhysics
import Lean.Util.CollectAxioms

/-!
# Side information in the planar singlet experiment

For any fixed event Z in a proposed record, q is the *unnormalized* mass
of (Z,a,b) given the two settings. Keeping the record in each wing's
marginal is a substantive assumption. Unconditional no-signaling is weaker.
A chained argument bounds the bias with finite angular resolution and
additive error. Its zero-error limit assumes all indicated settings.

This is a special case of the chained Bell approach to predictive extensions
(Colbeck and Renner, arXiv:1005.5173, and Leegwater, arXiv:1705.08341).
No decomposition into products, finite hidden alphabet or physical
interpretation of a person as a quantum vector is required.
-/

namespace DDF.UnifiedReality.QuantumAndRelativity.SingletSideInformation

open DDF.UnifiedReality.CrossLayerSpine.OntologyToPhysics
open DDF.Physics.QuantumEntanglementAndBellInequality
open Real hiding sign

noncomputable section

abbrev Table := ℝ → ℝ → Bool → Bool → ℝ

/-- A record event has the same mass for every setting pair. The two sums
include the event itself. The joint cells may depend on both settings. -/
structure Slice where
  q : Table
  left : ℝ → ℝ
  right : ℝ → ℝ
  mass : ℝ
  pos : ∀ x y a b, 0 ≤ q x y a b
  row : ∀ x y, q x y true true + q x y true false = left x
  col : ∀ x y, q x y false false + q x y true false = right y
  total : ∀ x y, q x y true true + q x y true false +
    q x y false false + q x y false true = mass

theorem born_cell (x y : ℝ) (a b : Bool) :
    singletExperiment.probability x y a b = (1 - sign a * sign b * cos (x-y)) / 4 := by
  simp only [Experiment.probability, moment_eq_joint, Complex.ofReal_re, singletExperiment,
    singlet_joint]

/-- Any subevent of an observed cell inherits its upper bound. The error
is absolute joint probability, before dividing by the record mass. -/
def Dominated (q : Table) (ε : ℝ) : Prop :=
  ∀ x y a b, q x y a b ≤ singletExperiment.probability x y a b + ε

theorem cosine_budget (z : ℝ) : (1 - cos z) / 4 ≤ z ^ 2 / 8 := by
  have h := sin_sq_eq_half_sub (z/2)
  rw [show 2 * (z/2) = z by ring] at h
  have s := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_abs (x := z/2)) 2
  rw [sq_abs, sq_abs] at s
  linarith

/-- The finite check only uses four cells at each named pair. -/
def CapAt (q : Table) (ε x y : ℝ) : Prop :=
  ∀ a b, q x y a b ≤ singletExperiment.probability x y a b + ε

def MeshChecks (q : Table) (ε x d : ℝ) (n : ℕ) : Prop :=
  ∀ k : ℕ, k < n →
    let y := x + k*d
    CapAt q ε y (y+d) ∧ CapAt q ε (y+d) (y+d)

namespace Slice

variable (s : Slice) {ε : ℝ}

theorem near (x y : ℝ) (cap : CapAt s.q ε x y) :
    |s.left x - s.right y| ≤ (x-y)^2 / 8 + ε := by
  have h (b : Bool) : s.q x y b b ≤ (x-y)^2 / 8 + ε := by
    refine (cap b b).trans ?_
    rw [born_cell, show sign b * sign b = 1 by cases b <;> norm_num [sign], one_mul]
    exact add_le_add_left (cosine_budget _) _
  rw [← s.row x y, ← s.col x y]
  exact abs_le.mpr ⟨by linarith [h false, s.pos x y true true],
    by linarith [h true, s.pos x y false false]⟩

theorem antipodal (x : ℝ) (cap : CapAt s.q ε x (x+π)) :
    |s.left x + s.right (x+π) - s.mass| ≤ ε := by
  have h₁ := cap true false
  have h₂ := cap false true
  rw [born_cell, show x - (x+π) = -π by ring, cos_neg, cos_pi] at h₁ h₂
  norm_num [sign] at h₁ h₂
  rw [← s.row x (x+π), ← s.col x (x+π), ← s.total x (x+π)]
  exact abs_le.mpr ⟨by linarith [s.pos x (x+π) true false],
    by linarith [s.pos x (x+π) false true]⟩

/-- Triangle inequality on a finite mesh. Only two comparisons per step
are needed, plus the comparison at the two ends. -/
theorem mesh (x d : ℝ) (n : ℕ) (checks : MeshChecks s.q ε x d n) :
    |s.left x - s.left (x + n*d)| ≤ n * (d^2 / 8 + 2*ε) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let y := x + n*d
    have ih' := ih (fun k hk => checks k (Nat.lt_succ_of_lt hk))
    have nearStep := s.near y (y+d) (checks n (Nat.lt_succ_self n)).1
    have same := s.near (y+d) (y+d) (checks n (Nat.lt_succ_self n)).2
    rw [show y - (y+d) = -d by ring, neg_sq] at nearStep
    rw [sub_self, zero_pow (by decide : 2 ≠ 0)] at same
    rw [Nat.cast_succ, show x + (↑n+1)*d = y+d by unfold y; ring]
    change |s.left x - s.left y| ≤ _ at ih'
    have link := abs_sub_le (s.left y) (s.right (y+d)) (s.left (y+d))
    rw [abs_sub_comm (s.right (y+d))] at link
    linarith [abs_sub_le (s.left x) (s.left y) (s.left (y+d))]

/-- A finite, noise-aware bias bound. The estimate grows with the number
of noisy links, so a noisy finite sample cannot justify the exact limit. -/
theorem finite_bias (x : ℝ) (n : ℕ) (hn : 0 < n)
    (checks : MeshChecks s.q ε x (π/n) n) (last : CapAt s.q ε (x+π) (x+π))
    (opposite : CapAt s.q ε x (x+π)) :
    |2 * s.left x - s.mass| ≤ π^2 / (8 * n) + (2 * n + 2) * ε := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have chain := s.mesh x (π/n) n checks
  rw [mul_div_cancel₀ _ hn'.ne'] at chain
  have same := s.near (x+π) (x+π) last
  rw [sub_self, zero_pow (by decide : 2 ≠ 0)] at same
  have endpoint := s.antipodal x opposite
  rw [show (n : ℝ) * ((π/n)^2 / 8 + 2*ε) = π^2/(8*n) + 2*n*ε by
    field_simp] at chain
  rw [abs_le] at chain same endpoint ⊢
  constructor <;> linarith

/-- No predictive refinement for a record with two-sided setting locality,
even when correlations within that record are allowed to be nonlocal. -/
theorem fair (cap : Dominated s.q 0) (x : ℝ) :
    s.left x = s.mass / 2 ∧ s.right x = s.mass / 2 := by
  have eq : 2 * s.left x - s.mass = 0 := by
    by_contra ne
    have pos := abs_pos.mpr ne
    obtain ⟨n, hn⟩ := exists_nat_gt (π^2 / (8 * |2 * s.left x - s.mass|))
    have hn' : 0 < (n : ℝ) := lt_trans (by positivity) hn
    have bound := s.finite_bias x n (by exact_mod_cast hn')
      (fun _ _ => ⟨cap _ _, cap _ _⟩) (cap _ _) (cap _ _)
    rw [mul_zero, add_zero, le_div_iff₀ (by positivity : (0 : ℝ) < 8 * n)] at bound
    rw [div_lt_iff₀ (by positivity : 0 < 8 * |2 * s.left x - s.mass|)] at hn
    linarith
  have same := s.near x x (cap _ _)
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero, abs_nonpos_iff,
    sub_eq_zero] at same
  constructor <;> linarith

/-- Conditioning on a positive-probability tag cannot improve either guess. -/
theorem conditional_fair (cap : Dominated s.q 0) (hm : 0 < s.mass) (x : ℝ) :
    s.left x / s.mass = 1/2 ∧ s.right x / s.mass = 1/2 := by
  rw [(s.fair cap x).1, (s.fair cap x).2]
  constructor <;> field_simp

end Slice

/-- Selecting runs after learning the left bit passes one wing's tests,
keeps a fixed mass, and trivially predicts the bit. It fails exactly the
missing locality test on the right. -/
def postselect : Table := fun x y a b =>
  if a then singletExperiment.probability x y a b else 0

theorem born_nonneg (x y : ℝ) (a b : Bool) :
    0 ≤ singletExperiment.probability x y a b := by
  rw [born_cell]
  cases a <;> cases b <;> norm_num [sign] <;> linarith [cos_le_one (x-y), neg_one_le_cos (x-y)]

theorem postselection_boundary :
    Dominated postselect 0 ∧
    (∀ x y, postselect x y true true + postselect x y true false = 1/2 ∧
      postselect x y false false + postselect x y false true = 0) ∧
    ¬ ∃ r : ℝ → ℝ, ∀ x y, postselect x y false false + postselect x y true false = r y := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y a b
    cases a <;> simp [postselect, born_nonneg]
  · intro x y
    norm_num [postselect, born_cell, sign]
    ring
  · rintro ⟨r, h⟩
    have h₀ := h 0 0
    have hπ := h π 0
    norm_num [postselect, born_cell, sign] at h₀ hπ
    linarith

/-- A continuous counterexample to the stronger claim that a tag cannot
inform a *joint* result. The subtable and its complement each have mass 1/2
and setting-independent one-party marginals. -/
def jointTag : Slice where
  q x y a b :=
    let z := min ((1 - cos (x-y)) / 4) (1/4)
    if a = b then z else 1/4 - z
  left _ := 1/4
  right _ := 1/4
  mass := 1/2
  pos x y a b := by
    dsimp only
    split
    · exact le_min (by linarith [cos_le_one (x-y)]) (by norm_num)
    · exact sub_nonneg.mpr (min_le_right _ _)
  row x y := by simp
  col x y := by simp
  total x y := by norm_num

theorem jointTag_dominated : Dominated jointTag.q 0 := by
  intro x y a b
  have h := neg_one_le_cos (x-y)
  cases a <;> cases b <;> norm_num [jointTag, born_cell, sign, min_def] <;>
    split <;> linarith

theorem joint_only :
    (∀ x, jointTag.left x / jointTag.mass = 1/2 ∧ jointTag.right x / jointTag.mass = 1/2) ∧
    ∀ a b, jointTag.q (π/2) 0 a b =
      if a = b then singletExperiment.probability (π/2) 0 a b else 0 := by
  refine ⟨jointTag.conditional_fair jointTag_dominated (by norm_num [jointTag]), ?_⟩
  intro a b
  cases a <;> cases b <;> norm_num [jointTag, born_cell, sign]


/-! ## Stronger interface: a quantum subensemble of the same pure source

A mere table refinement need not be obtainable by sorting the preparation
into positive density components. The distinction matters even when both
interfaces respect all one-party no-signaling tests.
-/
section Substates
open Matrix
open scoped Matrix ComplexOrder

variable {S : Type*} [Fintype S]

/-- A rank-one operator sandwiches any matrix down to one scalar. -/
theorem rank_one_sandwich (c : ℂ) (v : S → ℂ) (A : Matrix S S ℂ) :
    let P := c • vecMulVec v (star v)
    P * A * P = (A * P).trace • P := by
  dsimp only
  rw [Matrix.mul_assoc, Matrix.mul_smul, mul_vecMulVec, Matrix.smul_mul,
    Matrix.mul_smul, vecMulVec_mul_vecMulVec, vecMulVec_smul, trace_smul, trace_vecMulVec,
    dotProduct_comm (star v) (A *ᵥ v)]
  simp only [smul_smul, smul_eq_mul, mul_comm]

/-- Every positive part of a rank-one density is proportional to the whole.
This argument is independent of the dimension and choice of observable. -/
theorem pure_substate (ρ : Density S)
    (rankOne : ∃ (c : ℂ) (v : S → ℂ), ρ.matrix = c • vecMulVec v (star v))
    {A : Matrix S S ℂ} (ha : A.PosSemidef) (rest : (ρ.matrix - A).PosSemidef) :
    A = A.trace • ρ.matrix := by
  classical
  have sandwich (B : Matrix S S ℂ) :
      ρ.matrix * B * ρ.matrix = (B * ρ.matrix).trace • ρ.matrix := by
    obtain ⟨c, v, hv⟩ := rankOne
    rw [hv]
    exact rank_one_sandwich c v B
  have idem : ρ.matrix * ρ.matrix = ρ.matrix := by
    simpa only [mul_one, one_mul, ρ.trace_one, one_smul] using sandwich 1
  have kernel (z : S → ℂ) (h : ρ.matrix *ᵥ z = 0) : A *ᵥ z = 0 := by
    have k := rest.dotProduct_mulVec_nonneg z
    rw [sub_mulVec, h, zero_sub, dotProduct_neg, neg_nonneg] at k
    exact ha.dotProduct_mulVec_zero_iff.mp (le_antisymm k (ha.dotProduct_mulVec_nonneg z))
  have fix : A * ρ.matrix = A := by
    apply Matrix.ext_iff_mulVec.mpr
    intro z
    have h := kernel (ρ.matrix *ᵥ z - z) (by rw [mulVec_sub, mulVec_mulVec, idem, sub_self])
    rwa [mulVec_sub, mulVec_mulVec, sub_eq_zero] at h
  have fix' : ρ.matrix * A = A := by
    simpa only [conjTranspose_mul, ha.isHermitian.eq, ρ.hermitian] using congrArg Matrix.conjTranspose fix
  simpa only [fix', fix] using sandwich A

/-- Subnormalized state contributing the cells of a tag. -/
def SourcePart (s : Slice) : Prop :=
  ∃ A : Matrix SpinIndex SpinIndex ℂ, A.PosSemidef ∧
    (singlet.matrix - A).PosSemidef ∧ A.trace = (s.mass : ℂ) ∧
    ∀ x y a b, s.q x y a b = (A * (spinPairEffect x y a b).matrix).trace.re

theorem singlet_is_rank_one :
    ∃ (c : ℂ) (v : SpinIndex → ℂ), singlet.matrix = c • vecMulVec v (star v) :=
  ⟨(2 : ℂ)⁻¹, fun ij => if ij = (0, 1) then 1 else if ij = (1, 0) then -1 else 0, rfl⟩

theorem source_independence {s : Slice} (part : SourcePart s) (x y : ℝ) (a b : Bool) :
    s.q x y a b = s.mass * singletExperiment.probability x y a b := by
  obtain ⟨A, ha, rest, tr, cell⟩ := part
  have eq := pure_substate singlet singlet_is_rank_one ha rest
  rw [tr] at eq
  rw [cell, eq, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rfl

/-- No-signaling and quantum subensemble constraints disagree about a
joint prediction, despite identical individual statistics. -/
theorem joint_tag_separation :
    Dominated jointTag.q 0 ∧ ¬ SourcePart jointTag := by
  refine ⟨jointTag_dominated, ?_⟩
  intro part
  have h := source_independence part (π/2) 0 true true
  norm_num [jointTag, born_cell, sign] at h

/-- Nonempty interface. The unsorted sample is a quantum source part,
satisfies both locality constraints and saturates every cell cap. -/
def fullSample : Slice where
  q := singletExperiment.probability
  left _ := 1/2
  right _ := 1/2
  mass := 1
  pos := born_nonneg
  row x y := by simpa [Fintype.sum_bool, add_comm] using
    (detector_statistics.marginal x y true true).1
  col x y := by simpa [Fintype.sum_bool, add_comm] using
    (detector_statistics.marginal x y false false).2
  total x y := by
    have h := detector_statistics.marginal x y
    have a := (h true true).1
    have b := (h false false).1
    simp only [Fintype.sum_bool] at a b
    linarith

theorem physical_witness : SourcePart fullSample ∧ Dominated fullSample.q 0 ∧
    0 < fullSample.mass := by
  refine ⟨⟨singlet.matrix, singlet.positive, ?_, ?_, fun _ _ _ _ => rfl⟩,
    fun _ _ _ _ => by simp [fullSample], by simp [fullSample]⟩
  · rw [sub_self]
    exact Matrix.PosSemidef.zero
  · simp [fullSample, singlet.trace_one]

end Substates
end

end DDF.UnifiedReality.QuantumAndRelativity.SingletSideInformation

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
