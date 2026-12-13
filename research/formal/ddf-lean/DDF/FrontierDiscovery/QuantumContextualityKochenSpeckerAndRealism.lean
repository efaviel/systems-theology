import DDF.Physics.QuantumStatesAndObservables
import Mathlib

/-!
# Two algebraic obstructions to predetermined signs

The square has a state-independent operator identity in each context. The GHZ
identities hold on a particular normalized vector. In both cases the classical
context products fill exactly the even-parity sector. Constructive converses
make it possible to place a single failed prediction at any prescribed context.
-/

namespace DDF.FrontierDiscovery.QuantumContextualityKochenSpeckerAndRealism

open Matrix DDF.Physics.QuantumStatesAndObservables
open scoped Kronecker Matrix BigOperators

noncomputable section

/-! ## Two-qubit operators -/

abbrev TwoQubit := Matrix (Fin 4) (Fin 4) ℂ

/-- Tensor product in computational basis order 00, 01, 10, 11. -/
def pair (A B : QubitMatrix) : TwoQubit :=
  reindexAlgEquiv ℂ ℂ finProdFinEquiv (A ⊗ₖ B)

private theorem pair_mul (A B C D : QubitMatrix) :
    pair A B * pair C D = pair (A * C) (B * D) := by
  unfold pair
  rw [← map_mul, ← mul_kronecker_mul]

private theorem pair_one : pair 1 1 = 1 := by
  unfold pair
  rw [one_kronecker_one, map_one]

private theorem pair_phase (a b : ℂ) (A B : QubitMatrix) :
    pair (a • A) (b • B) = (a * b) • pair A B := by
  unfold pair
  rw [smul_kronecker, kronecker_smul, smul_smul, map_smul]

private theorem pair_hermitian {A B : QubitMatrix}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (pair A B).IsHermitian := by
  change (reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B))ᴴ = _
  rw [conjTranspose_reindex, conjTranspose_kronecker, hA.eq, hB.eq]
  rfl

private theorem pair_involution {A B : QubitMatrix} (hA : A * A = 1) (hB : B * B = 1) :
    pair A B * pair A B = 1 := by
  rw [pair_mul, hA, hB, pair_one]

local macro "pauli_entries" : tactic =>
  `(tactic| (apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    norm_num [pauliX, pauliY, pauliZ, conjTranspose_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.one_apply, smul_eq_mul, Complex.star_def]))

private theorem x_hermitian : pauliX.IsHermitian := by pauli_entries
private theorem y_hermitian : pauliY.IsHermitian := by pauli_entries
private theorem z_hermitian : pauliZ.IsHermitian := by pauli_entries
private theorem xx : pauliX * pauliX = 1 := by pauli_entries
private theorem yy : pauliY * pauliY = 1 := by pauli_entries
private theorem zz : pauliZ * pauliZ = 1 := by pauli_entries
private theorem xz : pauliX * pauliZ = (-Complex.I) • pauliY := by pauli_entries
private theorem zx : pauliZ * pauliX = Complex.I • pauliY := by pauli_entries

/-- The third column contains XX, ZZ and YY in that order. -/
def magicSquare : Fin 3 → Fin 3 → TwoQubit :=
  ![![pair pauliX 1, pair 1 pauliX, pair pauliX pauliX],
    ![pair 1 pauliZ, pair pauliZ 1, pair pauliZ pauliZ],
    ![pair pauliX pauliZ, pair pauliZ pauliX, pair pauliY pauliY]]

theorem magicSquare_hermitian (r c : Fin 3) : (magicSquare r c).IsHermitian := by
  fin_cases r <;> fin_cases c <;> apply pair_hermitian <;>
    first | exact x_hermitian | exact y_hermitian | exact z_hermitian | exact isHermitian_one

theorem magicSquare_sq (r c : Fin 3) : magicSquare r c ^ 2 = 1 := by
  rw [sq]
  fin_cases r <;> fin_cases c <;> apply pair_involution <;>
    first | exact xx | exact yy | exact zz | exact one_mul _

/-- The first three contexts are rows and the last three are columns. -/
def squareLine {α : Type*} (v : Fin 3 → Fin 3 → α) : Fin 6 → Fin 3 → α :=
  ![v 0, v 1, v 2, fun r => v r 0, fun r => v r 1, fun r => v r 2]

/-- Negation of the last column comes from two factors of the same phase. -/
private theorem square_first_pair (k : Fin 6) :
    squareLine magicSquare k 0 * squareLine magicSquare k 1 =
      if k = 5 then -squareLine magicSquare k 2 else squareLine magicSquare k 2 := by
  fin_cases k <;>
    simp [squareLine, magicSquare, pair_mul, xz, zx, pair_phase, -neg_smul]
  simp

private theorem line_hermitian (k : Fin 6) (j : Fin 3) :
    (squareLine magicSquare k j).IsHermitian := by
  fin_cases k <;> simp [squareLine, magicSquare_hermitian]

private theorem line_sq (k : Fin 6) (j : Fin 3) :
    squareLine magicSquare k j ^ 2 = 1 := by
  fin_cases k <;> simp [squareLine, magicSquare_sq]

/-- The signed product relation and self-adjointness imply compatibility. -/
theorem magicSquare_commute (k : Fin 6) (i j : Fin 3) :
    Commute (squareLine magicSquare k i) (squareLine magicSquare k j) := by
  let t := squareLine magicSquare k
  have hab : (t 0 * t 1).IsHermitian := by
    change (squareLine magicSquare k 0 * squareLine magicSquare k 1).IsHermitian
    rw [square_first_pair]
    split
    · exact (line_hermitian k 2).neg
    · exact line_hermitian k 2
  have h01 : Commute (t 0) (t 1) := by
    have h := hab.eq.symm
    rw [conjTranspose_mul, show (t 1)ᴴ = t 1 from (line_hermitian k 1).eq,
      show (t 0)ᴴ = t 0 from (line_hermitian k 0).eq] at h
    exact h
  have hlast (a : TwoQubit) (h : Commute a (t 0 * t 1)) : Commute a (t 2) := by
    change Commute a (squareLine magicSquare k 0 * squareLine magicSquare k 1) at h
    rw [square_first_pair] at h
    split at h
    · simpa [Commute, SemiconjBy] using h
    · exact h
  have h02 := hlast _ ((Commute.refl _).mul_right h01)
  have h12 := hlast _ (h01.symm.mul_right (Commute.refl _))
  change Commute (t i) (t j)
  fin_cases i <;> fin_cases j
  exacts [Commute.refl _, h01, h02, h01.symm, Commute.refl _, h12,
    h02.symm, h12.symm, Commute.refl _]

/-- The six ordered operator products, including the exceptional negative identity. -/
theorem magicSquare_product (k : Fin 6) :
    squareLine magicSquare k 0 * squareLine magicSquare k 1 * squareLine magicSquare k 2 =
      if k = 5 then -1 else 1 := by
  rw [square_first_pair]
  split <;> simp [← sq, line_sq]

/-! ## The normalized GHZ vector and the four operator predictions -/

abbrev ThreeBits := Fin 2 × Fin 2 × Fin 2
abbrev ThreeQubit := Matrix ThreeBits ThreeBits ℂ

/-- Site 0 is the leftmost tensor factor. Each setting is 0 for X or 1 for Y. -/
def ghzSettings : Fin 4 → Fin 3 → Fin 2 :=
  ![![0, 0, 0], ![0, 1, 1], ![1, 0, 1], ![1, 1, 0]]

def equatorialPauli : Fin 2 → QubitMatrix := ![pauliX, pauliY]

def ghzOperator (k : Fin 4) : ThreeQubit :=
  let s := fun j => equatorialPauli (ghzSettings k j)
  s 0 ⊗ₖ (s 1 ⊗ₖ s 2)

private theorem equatorial_adj (b : Fin 2) : (equatorialPauli b)ᴴ = equatorialPauli b := by
  fin_cases b
  · exact x_hermitian.eq
  · exact y_hermitian.eq

private theorem equatorial_sq (b : Fin 2) : equatorialPauli b * equatorialPauli b = 1 := by
  fin_cases b
  · exact xx
  · exact yy

theorem ghzOperator_hermitian (k : Fin 4) : (ghzOperator k).IsHermitian := by
  unfold IsHermitian ghzOperator
  simp only [conjTranspose_kronecker, equatorial_adj]

theorem ghzOperator_sq (k : Fin 4) : ghzOperator k ^ 2 = 1 := by
  simp only [ghzOperator, sq, ← mul_kronecker_mul, equatorial_sq, one_kronecker_one]

/-- The two amplitudes are real, positive, and equal to 1/√2. -/
def ghzAmplitude : ℂ := (Real.sqrt 2 : ℂ)⁻¹

def catKet (a b : ℂ) : ThreeBits → ℂ :=
  Pi.single (0, 0, 0) a + Pi.single (1, 1, 1) b

def ghzState : ThreeBits → ℂ := catKet ghzAmplitude ghzAmplitude

private theorem ghzAmplitude_sq : ghzAmplitude * ghzAmplitude = (2 : ℂ)⁻¹ := by
  have h : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [ghzAmplitude, ← _root_.mul_inv_rev, h]

theorem ghzState_normalized : star ghzState ⬝ᵥ ghzState = 1 := by
  have hs : star ghzAmplitude = ghzAmplitude := by simp [ghzAmplitude]
  change star (catKet _ _) ⬝ᵥ catKet _ _ = _
  simp [catKet, dotProduct_add, dotProduct_single, hs, ghzAmplitude_sq]
  norm_num

/-- All coefficients, including zeros off the cat subspace, are accounted for.
Two Y factors each contribute a phase and change the sign of the swap. -/
theorem ghzOperator_cat (k : Fin 4) (a b : ℂ) :
    (ghzOperator k).mulVec (catKet a b) =
      if k = 0 then catKet b a else -catKet b a := by
  funext u
  rcases u with ⟨i, j, l⟩
  fin_cases k <;> fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [catKet, ghzOperator, ghzSettings, equatorialPauli, pauliX, pauliY,
      mulVec_add, mulVec_single, Complex.I_mul_I]

/-- Four perfect correlations for the same unit vector, in order XXX, XYY, YXY, YYX. -/
theorem ghzState_eigenvalue (k : Fin 4) :
    (ghzOperator k).mulVec ghzState = if k = 0 then ghzState else -ghzState :=
  ghzOperator_cat k _ _



/-- The signed sum tests the four GHZ predictions with their quantum signs. -/
def merminOperator : ThreeQubit :=
  ghzOperator 0 - ghzOperator 1 - ghzOperator 2 - ghzOperator 3

set_option maxHeartbeats 800000 in
/-- The only surviving transitions are 000 to 111 and its reverse. -/
theorem mermin_sparse : merminOperator =
    Matrix.single (0, 0, 0) (1, 1, 1) 4 + Matrix.single (1, 1, 1) (0, 0, 0) 4 := by
  apply Matrix.ext
  rintro ⟨i, j, k⟩ ⟨p, q, r⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    fin_cases p <;> fin_cases q <;> fin_cases r <;>
    norm_num [merminOperator, ghzOperator, ghzSettings, equatorialPauli, pauliX, pauliY,
      Matrix.single_apply, Complex.I_mul_I]

theorem mermin_action (ψ : ThreeBits → ℂ) :
    merminOperator.mulVec ψ = (4 : ℂ) • catKet (ψ (1, 1, 1)) (ψ (0, 0, 0)) := by
  rw [mermin_sparse, add_mulVec, single_mulVec, single_mulVec]
  simp [catKet, smul_add, Pi.single, ← Function.update_smul]

/-- The +4 eigenspace consists exactly of multiples of the unnormalized GHZ vector. -/
theorem mermin_four_iff (ψ : ThreeBits → ℂ) :
    merminOperator.mulVec ψ = (4 : ℂ) • ψ ↔ ∃ a, ψ = catKet a a := by
  rw [mermin_action]
  constructor
  · intro h
    have hψ := smul_right_injective (ThreeBits → ℂ) (by norm_num : (4 : ℂ) ≠ 0) h
    have hcoeff := congrFun hψ (0, 0, 0)
    simp [catKet] at hcoeff
    exact ⟨ψ (0, 0, 0), by simpa [hcoeff] using hψ.symm⟩
  · rintro ⟨a, rfl⟩
    simp [catKet]

/-- Even with no normalization assumption, the four equations fix a unique ray
among nonzero vectors. The coefficient parameter also covers the zero vector. -/
theorem ghz_perfect_iff (ψ : ThreeBits → ℂ) :
    (∀ k, (ghzOperator k).mulVec ψ = if k = 0 then ψ else -ψ) ↔
      ∃ a, ψ = catKet a a := by
  constructor
  · intro h
    apply (mermin_four_iff ψ).1
    funext u
    simp [merminOperator, sub_mulVec, h, smul_eq_mul]
    ring
  · rintro ⟨a, rfl⟩ k
    exact ghzOperator_cat k a a

/-! ## Realizable sign profiles

Integer units are exactly the two signs. A square assignment gives each cell
one value across its two contexts. A local GHZ assignment gives each site one
value per setting across all choices of the distant settings.
-/

abbrev Sign := ℤˣ
abbrev SquareAssignment := Fin 3 → Fin 3 → Sign
abbrev LocalAssignment := Fin 3 → Fin 2 → Sign

def triple {M : Type*} [Mul M] (v : Fin 3 → M) : M := v 0 * v 1 * v 2

def squareProfile (v : SquareAssignment) (k : Fin 6) : Sign := triple (squareLine v k)

def localProfile (v : LocalAssignment) (k : Fin 4) : Sign :=
  triple fun j => v j (ghzSettings k j)

def squareTarget (k : Fin 6) : Sign := if k = 5 then -1 else 1
def ghzTarget (k : Fin 4) : Sign := if k = 0 then 1 else -1

/-- The classical target for each line is read directly from its operator product. -/
theorem square_product_sign (k : Fin 6) :
    triple (squareLine magicSquare k) = ((squareTarget k : ℤ) : ℂ) • (1 : TwoQubit) := by
  rw [triple, magicSquare_product]
  by_cases h : k = 5 <;> simp [squareTarget, h]

/-- The local target is the eigenvalue of the measured tensor product on the GHZ state. -/
theorem ghz_eigen_sign (k : Fin 4) :
    (ghzOperator k).mulVec ghzState = ((ghzTarget k : ℤ) : ℂ) • ghzState := by
  rw [ghzState_eigenvalue]
  by_cases h : k = 0 <;> simp [ghzTarget, h]

theorem squareTarget_parity : ∏ k, squareTarget k = -1 := by
  decide

theorem ghzTarget_parity : ∏ k, ghzTarget k = -1 := by
  decide

/-- Read the nine signs by rows or by columns. Every cell occurs once each way. -/
theorem squareProfile_parity (v : SquareAssignment) : ∏ k, squareProfile v k = 1 := by
  let p := triple (v 0) * triple (v 1) * triple (v 2)
  calc
    ∏ k, squareProfile v k = p * p := by
      simp [p, squareProfile, squareLine, triple, Fin.prod_univ_succ, -Int.units_mul_self]
      ac_rfl
    _ = 1 := Int.units_mul_self p

/-- Four entries can be fixed to +1. The last column product is then forced. -/
def squareWitness (s : Fin 6 → Sign) : SquareAssignment :=
  ![![1, 1, s 0], ![1, 1, s 1], ![s 3, s 4, (s 3 * s 4) * s 2]]

theorem squareWitness_realizes {s : Fin 6 → Sign} (hs : ∏ k, s k = 1) :
    squareProfile (squareWitness s) = s := by
  have h : (s 0 * s 1 * s 2 * s 3 * s 4) * s 5 = 1 := by
    simpa [Fin.prod_univ_succ, mul_assoc] using hs
  have last : s 0 * s 1 * s 2 * s 3 * s 4 = s 5 := by
    simpa using eq_inv_of_mul_eq_one_left h
  funext k
  fin_cases k <;> simp [squareProfile, squareLine, squareWitness, triple]
  · rw [← mul_assoc, Int.units_mul_self, one_mul]
  · exact (by ac_rfl : s 0 * s 1 * (s 3 * s 4 * s 2) =
        s 0 * s 1 * s 2 * s 3 * s 4).trans last

/-- A complete signed list of six line products has precisely one obstruction. -/
theorem squareProfile_iff (s : Fin 6 → Sign) :
    (∃ v, squareProfile v = s) ↔ ∏ k, s k = 1 := by
  constructor
  · rintro ⟨v, rfl⟩
    exact squareProfile_parity v
  · exact fun hs => ⟨squareWitness s, squareWitness_realizes hs⟩

/-- State-independent Kochen-Specker contradiction for all nine predetermined values. -/
theorem no_noncontextual_magic_square : ¬ ∃ v, squareProfile v = squareTarget := by
  rw [squareProfile_iff, squareTarget_parity]
  decide

/-- Across the four settings, each of the six local signs occurs exactly twice. -/
theorem localProfile_parity (v : LocalAssignment) : ∏ k, localProfile v k = 1 := by
  let p := v 0 0 * v 0 1 * v 1 0 * v 1 1 * v 2 0 * v 2 1
  calc
    ∏ k, localProfile v k = p * p := by
      simp [localProfile, triple, ghzSettings, Fin.prod_univ_succ, p, -Int.units_mul_self]
      ac_rfl
    _ = 1 := Int.units_mul_self p

/-- Fix the first two X values and the last Y value to +1. -/
def localWitness (s : Fin 4 → Sign) : LocalAssignment :=
  ![![1, s 2], ![1, s 1], ![s 0, 1]]

theorem localWitness_realizes {s : Fin 4 → Sign} (hs : ∏ k, s k = 1) :
    localProfile (localWitness s) = s := by
  have h : (s 0 * s 1 * s 2) * s 3 = 1 := by
    simpa [Fin.prod_univ_succ, mul_assoc] using hs
  have last : s 0 * s 1 * s 2 = s 3 := by
    simpa using eq_inv_of_mul_eq_one_left h
  funext k
  fin_cases k <;> simp [localProfile, triple, ghzSettings, localWitness]
  exact (by ac_rfl : s 2 * s 1 * s 0 = s 0 * s 1 * s 2).trans last

/-- Every even list of four predictions has an explicit local realization. -/
theorem localProfile_iff (s : Fin 4 → Sign) :
    (∃ v, localProfile v = s) ↔ ∏ k, s k = 1 := by
  constructor
  · rintro ⟨v, rfl⟩
    exact localProfile_parity v
  · exact fun hs => ⟨localWitness s, localWitness_realizes hs⟩

theorem no_local_ghz : ¬ ∃ v, localProfile v = ghzTarget := by
  rw [localProfile_iff, ghzTarget_parity]
  decide

/-! ## The exact classical optimum for arbitrary context weights -/

/-- Change the proposed outcome at just one context. -/
def flipAt {ι : Type*} [DecidableEq ι] (t : ι → Sign) (j i : ι) : Sign :=
  (if i = j then -1 else 1) * t i

theorem flipAt_parity {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ι → Sign) (j : ι) :
    ∏ i, flipAt t j i = -(∏ i, t i) := by
  unfold flipAt
  rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  simp

/-- Deleting any one square context restores consistency on the others. -/
theorem square_single_failure (j : Fin 6) :
    squareProfile (squareWitness (flipAt squareTarget j)) = flipAt squareTarget j := by
  apply squareWitness_realizes
  rw [flipAt_parity, squareTarget_parity, neg_neg]

/-- The analogous minimality witness uses the same six local values at every context. -/
theorem ghz_single_failure (j : Fin 4) :
    localProfile (localWitness (flipAt ghzTarget j)) = flipAt ghzTarget j := by
  apply localWitness_realizes
  rw [flipAt_parity, ghzTarget_parity, neg_neg]

/-- Total weight of the contexts where a prediction agrees with the target. -/
def agreement {ι : Type*} [Fintype ι] (w : ι → ℝ) (s t : ι → Sign) : ℝ :=
  (∑ i, w i) - ∑ i, if s i = t i then 0 else w i

/-- If the classical image is the even sector and the target is odd, the optimal
assignment sacrifices exactly one least-weight context. A zero weight is allowed. -/
theorem parity_agreement_optimum {ι V : Type*} [Fintype ι] [DecidableEq ι]
    (profile : V → ι → Sign)
    (image_even : ∀ s, (∃ v, profile v = s) ↔ ∏ i, s i = 1)
    (t : ι → Sign) (odd : ∏ i, t i = -1) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (j : ι) (hj : ∀ i, w j ≤ w i) :
    IsGreatest (Set.range fun v => agreement w (profile v) t) ((∑ i, w i) - w j) := by
  classical
  constructor
  · obtain ⟨v, hv⟩ := (image_even (flipAt t j)).2 (by rw [flipAt_parity, odd, neg_neg])
    refine ⟨v, ?_⟩
    change agreement w (profile v) t = _
    rw [hv, agreement]
    congr 1
    calc
      _ = ∑ i, if i = j then w i else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i = j <;> simp [flipAt, h]
      _ = w j := Fintype.sum_ite_eq' j w
  · rintro _ ⟨v, rfl⟩
    have different : ∃ i, profile v i ≠ t i := by
      by_contra! hall
      have even := (image_even t).1 ⟨v, funext hall⟩
      rw [odd] at even
      exact (by decide : (-1 : Sign) ≠ 1) even
    obtain ⟨i, hi⟩ := different
    apply sub_le_sub_left
    calc
      w j ≤ w i := hj i
      _ = (if profile v i = t i then 0 else w i) := by simp [hi]
      _ ≤ ∑ k, if profile v k = t k then 0 else w k := by
        apply Finset.single_le_sum (f := fun k => if profile v k = t k then 0 else w k)
        · intro k _
          split <;> simp [hw]
        · exact Finset.mem_univ _

theorem square_weighted_optimum (w : Fin 6 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (j : Fin 6) (hj : ∀ i, w j ≤ w i) :
    IsGreatest (Set.range fun v => agreement w (squareProfile v) squareTarget)
      ((∑ i, w i) - w j) :=
  parity_agreement_optimum _ squareProfile_iff _ squareTarget_parity w hw j hj

theorem ghz_weighted_optimum (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (j : Fin 4) (hj : ∀ i, w j ≤ w i) :
    IsGreatest (Set.range fun v => agreement w (localProfile v) ghzTarget)
      ((∑ i, w i) - w j) :=
  parity_agreement_optimum _ localProfile_iff _ ghzTarget_parity w hw j hj

theorem square_uniform_optimum :
    IsGreatest (Set.range fun v =>
      agreement (fun _ => 1 / 6) (squareProfile v) squareTarget) (5 / 6) := by
  convert square_weighted_optimum (fun _ => 1 / 6) (by intro i; norm_num) 0
    (fun _ => le_rfl) using 1
  norm_num

theorem ghz_uniform_optimum :
    IsGreatest (Set.range fun v =>
      agreement (fun _ => 1 / 4) (localProfile v) ghzTarget) (3 / 4) := by
  convert ghz_weighted_optimum (fun _ => 1 / 4) (by intro i; norm_num) 0
    (fun _ => le_rfl) using 1
  norm_num

/-! ## A common probability law for the predetermined values -/

open MeasureTheory

/-- Expected scores from all random assignments having an integrable score. -/
def mixedScores {Ω V : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (score : V → ℝ) : Set ℝ :=
  {z | ∃ v : Ω → V, Integrable (fun ω => score (v ω)) μ ∧ (∫ ω, score (v ω) ∂μ) = z}

/-- Integration preserves the upper bound, and a constant assignment attains it. -/
theorem mixedScores_optimum {Ω V : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (score : V → ℝ) {b : ℝ}
    (best : IsGreatest (Set.range score) b) : IsGreatest (mixedScores μ score) b := by
  obtain ⟨v, hv⟩ := best.1
  constructor
  · refine ⟨fun _ => v, integrable_const _, ?_⟩
    simpa using hv
  · rintro z ⟨a, ha, rfl⟩
    calc
      _ ≤ ∫ _ : Ω, b ∂μ := integral_mono ha (integrable_const b)
        (fun ω => best.2 (Set.mem_range_self (a ω)))
      _ = b := by simp

theorem square_randomized_optimum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w : Fin 6 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (j : Fin 6) (hj : ∀ i, w j ≤ w i) :
    IsGreatest (mixedScores μ fun v => agreement w (squareProfile v) squareTarget)
      ((∑ i, w i) - w j) :=
  mixedScores_optimum μ _ (square_weighted_optimum w hw j hj)

theorem ghz_randomized_optimum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w : Fin 4 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (j : Fin 4) (hj : ∀ i, w j ≤ w i) :
    IsGreatest (mixedScores μ fun v => agreement w (localProfile v) ghzTarget)
      ((∑ i, w i) - w j) :=
  mixedScores_optimum μ _ (ghz_weighted_optimum w hw j hj)

/-- Context-specific null exceptions have null union for a finite set of contexts. -/
theorem no_almost_sure_profile {ι V Ω : Type*} [Finite ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [NeZero μ] (profile : V → ι → Sign) (t : ι → Sign)
    (impossible : ¬ ∃ v, profile v = t) (assignment : Ω → V) :
    ¬ ∀ i, ∀ᵐ ω ∂μ, profile (assignment ω) i = t i := by
  intro h
  obtain ⟨ω, hω⟩ := (Filter.eventually_all.2 h).exists
  exact impossible ⟨assignment ω, funext hω⟩

theorem no_almost_sure_magic_square {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Ω → SquareAssignment) :
    ¬ ∀ i, ∀ᵐ ω ∂μ, squareProfile (v ω) i = squareTarget i :=
  no_almost_sure_profile μ _ _ no_noncontextual_magic_square v

theorem no_almost_sure_ghz {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Ω → LocalAssignment) :
    ¬ ∀ i, ∀ᵐ ω ∂μ, localProfile (v ω) i = ghzTarget i :=
  no_almost_sure_profile μ _ _ no_local_ghz v


/- Check every theorem introduced by this module, including the private lemmas. -/
open Lean in
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, info) in (← getEnv).checked.get.constants.map₂ do
    if let .thmInfo _ := info then
      for dep in ← collectAxioms name do
        unless allowed.contains dep do
          throwError "{name} depends on an unexpected foundation: {dep}"
      count := count + 1
  if count == 0 then throwError "No local theorems were found"
  logInfo m!"Checked foundational dependencies of {count} local theorems."

end
end DDF.FrontierDiscovery.QuantumContextualityKochenSpeckerAndRealism
