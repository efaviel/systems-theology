import DDF.FrontierDiscovery.QuantumNoCloningAndNoBroadcasting
import DDF.Physics.QuantumDecoherenceAndMeasurement
import DDF.Rivals.SimulationAndComputationalism
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Universal `1 → M` Qubit Cloning Decay vs. Decohered Pointer Broadcasting

This module formalizes the exact quantitative separation between universal
approximate cloning of unknown coherent qubit states and exact classical
broadcasting of decohered pointer-basis states, together with the numerical
identity obstruction that persists under symmetric multi-copy fan-out.

## Main Results

1. **Universal `1 → M` Qubit Cloning Ceiling (`gisin_massar_slot_sum_bound`,
   `gisin_massar_1toM_cloning_bound`, `gisinMassarCeiling_strictAnti`,
   `gisinMassarCeiling_tendsto`)**:
   Generalizing `QubitCloner` to arbitrary fan-out `M > 0` (`QubitMultiCloner M κ`),
   the six-state Bloch average combined with the weighted Hamming-cube edge
   inequality
   `|a + b|^2 ≤ ((M + 1) / (M - k)) * |a|^2 + ((M + 1) / (k + 1)) * |b|^2`
   (for adjacent words of Hamming weight `k` and `k + 1`) yields:
   - `∑ r : Fin M, F r ≤ (2 * M + 1) / 3` for any universal per-slot fidelity
     guarantees `F : Fin M → ℝ`,
   - `F ≤ (2 * M + 1) / (3 * M)` for any symmetric universal `1 → M` cloner,
     recovering `1` at `M = 1`, `5 / 6` at `M = 2`, strictly decreasing in `M`,
     and converging to `2 / 3` as `M → ∞`.

2. **Exact Gisin-Massar Attainment (`gisinMassarCloner`,
   `gisinMassarKraus_zero_slack`, `gisin_massar_optimal_attainment`,
   `gisin_massar_optimal_feasibility_iff`)**:
   Explicit `Fin M`-environment Kraus operators hit zero slack on every
   Hamming-cube edge and achieve exact single-copy fidelity
   `(2 * M + 1) / (3 * M)` uniformly across every output slot `r : Fin M` and
   every unit qubit `ψ`.

3. **Sharp Decoherence Pointer-Basis Split (`pointerFanOut`,
   `pointerFanOut_fidelity_basis`, `pointerFanOut_fidelity_dephased`,
   `symmetric_multi_copy_identity_paradox`,
   `pointer_fanout_perfect_broadcasting_vs_identity_paradox`,
   `decohered_pointer_record_split`)**:
   The explicit `Unit`-environment pointer fan-out channel `pointerFanOut M hM`
   maps each computational basis state `|b⟩` (`b : Fin 2`) to `|b⟩^{⊗ M}`,
   achieving exact fidelity `1` at every output slot `r : Fin M` for every
   `M ≥ 1` while dephasing arbitrary superpositions to `|ψ 0|^4 + |ψ 1|^4`
   (in particular `1 / 2` on equatorial states) for `M ≥ 2`. Yet for every
   `M ≥ 2`, `RealizableSurvivors` still rejects every copy under any
   slot-symmetric or fidelity-based qualitative survival criterion.

## Two-Sided Philosophical Consequence

This split cuts sharply in both directions:
- **Refutation of naive "quantum no-cloning proves soul uniqueness" apologetics**:
  Trace-preserving quantum channels (and hence unitary quantum mechanics with
  arbitrary finite environments) forbid perfect `1 → M` cloning only for unknown
  coherent superpositions (bounded by `(2M + 1) / (3M) → 2/3`). Once
  environmental decoherence selects an orthogonal pointer basis, quantum
  mechanics itself admits a trace-preserving channel (`pointerFanOut M`) that
  broadcasts pointer states with exact fidelity `1` to arbitrarily many copies
  `M`. Quantum no-cloning therefore does not block macroscopic classical copying
  of decohered neural or computational records.
- **Refutation of naive computational mind-uploading identity**:
  Precisely because decohered pointer states can be broadcast with exact
  fidelity `1` across `M ≥ 2` contemporary slots, any account of personal
  survival grounded purely in qualitative or state-copy fidelity triggers the
  `M`-way symmetric branching paradox: every numerical identity equivalence
  (`RealizableSurvivors`) keeping distinct contemporary bearers separate must
  reject all `M` copies.
-/

namespace DDF.FrontierDiscovery.GisinMassarCloningVsPointerBroadcasting

noncomputable section

open scoped BigOperators ComplexConjugate
open DDF.FrontierDiscovery.QuantumNoCloningAndNoBroadcasting
  (Qubit ketZero ketOne Probe projector equator sixKets equatorialProbe sixProbes
   equator_projector projector_six qubit_mass six_unit six_score)
open DDF.Physics.QuantumDecoherenceAndMeasurement
  (PointerWord repeatedBit recordMass bellKet amplified_bell_records
   amplified_record_irreversible)
open DDF.Rivals.SimulationAndComputationalism
  (RealizableSurvivors realizable_survivors_iff)

/-! ## Multi-copy qubit cloning model and Hamming-cube primitives -/

/-- A single Kraus operator mapping one input qubit to `M` output qubits,
indexed by output computational-basis word `v : Fin M → Fin 2` and input
basis bit `t : Fin 2`. -/
abbrev MultiBranch (M : ℕ) := (Fin M → Fin 2) → Fin 2 → ℂ

/-- A finite-environment trace-preserving quantum channel from one input qubit
to `M` output qubits. Completeness is preservation of total Born probability
for every input amplitude pair `(x, y)`. -/
structure QubitMultiCloner (M : ℕ) (κ : Type*) [Fintype κ] where
  kraus : κ → MultiBranch M
  complete : ∀ x y : ℂ,
    (∑ k : κ, ∑ v : Fin M → Fin 2,
      Complex.normSq (kraus k v 0 * x + kraus k v 1 * y)) =
        Complex.normSq x + Complex.normSq y

/-- Output words whose `r`-th bit equals `0`, indexing configurations of the
other `M - 1` output slots when tracing out everything except slot `r`. -/
def zeroSlice (M : ℕ) (r : Fin M) : Finset (Fin M → Fin 2) :=
  Finset.univ.filter fun v ↦ v r = 0

/-- Output words whose `r`-th bit equals `1`. -/
def oneSlice (M : ℕ) (r : Fin M) : Finset (Fin M → Fin 2) :=
  Finset.univ.filter fun v ↦ v r = 1

/-- Single-slot marginal Born score of slot `r` in one Kraus branch, summing
over all computational-basis outcomes of the remaining `M - 1` registers. -/
def marginalAt {M : ℕ} (r : Fin M) (P : Probe) (K : MultiBranch M) : ℝ :=
  ∑ v ∈ zeroSlice M r, P.score (fun i t ↦ K (Function.update v r i) t)

/-- Per-slot marginal single-copy fidelity of output register `r` on input
qubit `ψ`, tracing out both the environment `κ` and the other `M - 1` slots. -/
def fidelityAt {M : ℕ} {κ : Type*} [Fintype κ]
    (C : QubitMultiCloner M κ) (r : Fin M) (ψ : Qubit) : ℝ :=
  ∑ k : κ, marginalAt r (projector ψ) (C.kraus k)

/-- Hamming weight of an `M`-bit output word (number of coordinates equal to `1`). -/
def hammingWeight {M : ℕ} (v : Fin M → Fin 2) : ℕ :=
  (Finset.univ.filter fun j : Fin M ↦ v j = 1).card

/-- Total squared Hilbert-Schmidt mass of a single multi-copy Kraus operator. -/
def branchMass {M : ℕ} (K : MultiBranch M) : ℝ :=
  ∑ w : Fin M → Fin 2, (Complex.normSq (K w 0) + Complex.normSq (K w 1))

private theorem fin2_ne_zero_iff (b : Fin 2) : b ≠ 0 ↔ b = 1 := by
  fin_cases b <;> decide

private theorem fin2_ne_one_iff (b : Fin 2) : b ≠ 1 ↔ b = 0 := by
  fin_cases b <;> decide

private theorem mem_zeroSlice {M : ℕ} {r : Fin M} {v : Fin M → Fin 2} :
    v ∈ zeroSlice M r ↔ v r = 0 := by
  simp only [zeroSlice, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem mem_oneSlice {M : ℕ} {r : Fin M} {v : Fin M → Fin 2} :
    v ∈ oneSlice M r ↔ v r = 1 := by
  simp only [oneSlice, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem hammingWeight_update_one {M : ℕ} {r : Fin M} {v : Fin M → Fin 2}
    (hv : v r = 0) :
    hammingWeight (Function.update v r 1) = hammingWeight v + 1 := by
  let S₀ : Finset (Fin M) := Finset.univ.filter fun j ↦ v j = 1
  let S₁ : Finset (Fin M) := Finset.univ.filter fun j ↦ Function.update v r 1 j = 1
  have hr_not : r ∉ S₀ := by
    intro h
    have h1 : v r = 1 := (Finset.mem_filter.mp h).2
    rw [hv] at h1
    exact (by decide : (0 : Fin 2) ≠ 1) h1
  have hS₁ : S₁ = insert r S₀ := by
    ext j
    simp only [S₁, S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hj : j = r
    · subst hj
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Function.update_self j 1 v⟩
    · rw [Function.update_of_ne hj]
      exact ⟨Or.inr, fun h ↦ h.resolve_left hj⟩
  change S₁.card = S₀.card + 1
  rw [hS₁, Finset.card_insert_of_notMem hr_not]

private theorem card_zero_coords_add_hammingWeight {M : ℕ} (v : Fin M → Fin 2) :
    (Finset.univ.filter fun j : Fin M ↦ v j = 0).card + hammingWeight v = M := by
  have hfilt : (Finset.univ.filter fun j : Fin M ↦ v j = 0) =
      Finset.univ.filter fun j : Fin M ↦ ¬ (v j = 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (fin2_ne_one_iff (v j)).symm
  rw [hfilt, hammingWeight, add_comm]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
      (fun j : Fin M ↦ v j = 1)

private theorem hammingWeight_le {M : ℕ} (v : Fin M → Fin 2) :
    hammingWeight v ≤ M := by
  have h := card_zero_coords_add_hammingWeight v
  omega

private theorem card_zero_coords {M : ℕ} (v : Fin M → Fin 2) :
    (Finset.univ.filter fun j : Fin M ↦ v j = 0).card = M - hammingWeight v := by
  have h := card_zero_coords_add_hammingWeight v
  omega

private theorem hammingWeight_lt_of_eq_zero {M : ℕ} {r : Fin M} {v : Fin M → Fin 2}
    (hv : v r = 0) :
    hammingWeight v < M := by
  have hpos : 0 < (Finset.univ.filter fun j : Fin M ↦ v j = 0).card :=
    Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hv⟩⟩
  have h := card_zero_coords_add_hammingWeight v
  omega

private theorem sum_zeroSlice_update_one {M : ℕ} (r : Fin M) (f : (Fin M → Fin 2) → ℝ) :
    (∑ v ∈ zeroSlice M r, f (Function.update v r 1)) = ∑ w ∈ oneSlice M r, f w := by
  refine Finset.sum_bij (fun v _ ↦ Function.update v r 1) ?_ ?_ ?_ ?_
  · intro v _
    exact mem_oneSlice.mpr (Function.update_self r 1 v)
  · intro v₁ hv₁ v₂ hv₂ heq
    have h1 : v₁ = Function.update (Function.update v₁ r 1) r 0 := by
      rw [Function.update_idem, ← mem_zeroSlice.mp hv₁, Function.update_eq_self]
    have h2 : v₂ = Function.update (Function.update v₂ r 1) r 0 := by
      rw [Function.update_idem, ← mem_zeroSlice.mp hv₂, Function.update_eq_self]
    rw [h1, h2, heq]
  · intro w hw
    refine ⟨Function.update w r 0, mem_zeroSlice.mpr (Function.update_self r 0 w), ?_⟩
    rw [Function.update_idem, ← mem_oneSlice.mp hw, Function.update_eq_self]
  · intro _ _
    rfl

private theorem sum_zeroSlice_pair {M : ℕ} (r : Fin M) (f : (Fin M → Fin 2) → ℝ) :
    (∑ v ∈ zeroSlice M r, (f v + f (Function.update v r 1))) = ∑ w : Fin M → Fin 2, f w := by
  rw [Finset.sum_add_distrib, sum_zeroSlice_update_one]
  have hone : oneSlice M r = Finset.univ.filter fun w : Fin M → Fin 2 ↦ ¬ (w r = 0) := by
    ext w
    simp only [oneSlice, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (fin2_ne_zero_iff (w r)).symm
  rw [zeroSlice, hone]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : Fin M → Fin 2 ↦ w r = 0) f

/-! ## Six-state Bloch average and weighted Hamming-cube edge inequality -/

/-- Equatorial Bloch-sphere qubit with relative phase `z` (unit-norm whenever
`Complex.normSq z = 1`), re-exported from `QuantumNoCloningAndNoBroadcasting.equator`. -/
abbrev equatorKet (z : ℂ) : Qubit := equator z

private abbrev equatorKet_projector := equator_projector

/-- Exact sum-of-squares slack identity for the weighted complex edge inequality. -/
theorem weighted_edge_normSq_slack {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (a b : ℂ) :
    ((p + q) / p) * Complex.normSq a + ((p + q) / q) * Complex.normSq b -
      Complex.normSq (a + b) =
    (1 / (p * q)) * Complex.normSq ((q : ℂ) * a - (p : ℂ) * b) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp <;> ring

/-- Weighted Cauchy-Schwarz inequality for a complex sum with positive weights `p, q`. -/
theorem weighted_edge_normSq_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (a b : ℂ) :
    Complex.normSq (a + b) ≤
      ((p + q) / p) * Complex.normSq a + ((p + q) / q) * Complex.normSq b := by
  have hslack := weighted_edge_normSq_slack hp hq a b
  have hnn : 0 ≤ (1 / (p * q)) * Complex.normSq ((q : ℂ) * a - (p : ℂ) * b) :=
    mul_nonneg (by positivity) (Complex.normSq_nonneg _)
  linarith

/-- Weighted Hamming-cube edge inequality for adjacent vertices of weight `k` and `k + 1`. -/
theorem hamming_edge_bound {M k : ℕ} (hk : k < M) (a b : ℂ) :
    Complex.normSq (a + b) ≤
      (((M : ℝ) + 1) / ((M : ℝ) - (k : ℝ))) * Complex.normSq a +
      (((M : ℝ) + 1) / ((k : ℝ) + 1)) * Complex.normSq b := by
  have hp : (0 : ℝ) < (M : ℝ) - (k : ℝ) := by
    have hkR : (k : ℝ) < (M : ℝ) := Nat.cast_lt.mpr hk
    linarith
  have hq : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsum : ((M : ℝ) - (k : ℝ)) + ((k : ℝ) + 1) = (M : ℝ) + 1 := by ring
  simpa only [hsum] using weighted_edge_normSq_le hp hq a b

private theorem six_sum_marginalAt {M : ℕ} (r : Fin M) (K : MultiBranch M) :
    (∑ t : Fin 6, marginalAt r (sixProbes t) K) =
      branchMass K +
        ∑ v ∈ zeroSlice M r, Complex.normSq (K v 0 + K (Function.update v r 1) 1) := by
  unfold marginalAt
  rw [Finset.sum_comm]
  have hstep : ∀ v ∈ zeroSlice M r,
      (∑ t : Fin 6, (sixProbes t).score (fun i s ↦ K (Function.update v r i) s)) =
        (Complex.normSq (K v 0) + Complex.normSq (K (Function.update v r 1) 0)) +
        (Complex.normSq (K v 1) + Complex.normSq (K (Function.update v r 1) 1)) +
        Complex.normSq (K v 0 + K (Function.update v r 1) 1) := by
    intro v hv
    rw [six_score]
    have hv0 : Function.update v r 0 = v := by
      rw [← mem_zeroSlice.mp hv, Function.update_eq_self]
    rw [hv0]
    ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [sum_zeroSlice_pair r (fun w ↦ Complex.normSq (K w 0)),
      sum_zeroSlice_pair r (fun w ↦ Complex.normSq (K w 1))]
  unfold branchMass
  rw [Finset.sum_add_distrib]

private theorem sum_zero_endpoints_le {M : ℕ} (K : MultiBranch M) :
    (∑ r : Fin M, ∑ v ∈ zeroSlice M r,
      (((M : ℝ) + 1) / ((M : ℝ) - (hammingWeight v : ℝ))) * Complex.normSq (K v 0)) ≤
      ((M : ℝ) + 1) * ∑ w : Fin M → Fin 2, Complex.normSq (K w 0) := by
  have hlhs :
      (∑ r : Fin M, ∑ v ∈ zeroSlice M r,
        (((M : ℝ) + 1) / ((M : ℝ) - (hammingWeight v : ℝ))) * Complex.normSq (K v 0)) =
      ∑ w : Fin M → Fin 2,
        ((Finset.univ.filter fun r : Fin M ↦ w r = 0).card : ℝ) *
          ((((M : ℝ) + 1) / ((M : ℝ) - (hammingWeight w : ℝ))) * Complex.normSq (K w 0)) := by
    simp only [zeroSlice, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hlhs, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  rw [card_zero_coords w, Nat.cast_sub (hammingWeight_le w)]
  by_cases hfull : hammingWeight w = M
  · simp only [hfull, sub_self, zero_mul]
    exact mul_nonneg (by positivity) (Complex.normSq_nonneg _)
  · have hlt : hammingWeight w < M := lt_of_le_of_ne (hammingWeight_le w) hfull
    have hne : (M : ℝ) - (hammingWeight w : ℝ) ≠ 0 := by
      have hltR : (hammingWeight w : ℝ) < (M : ℝ) := Nat.cast_lt.mpr hlt
      linarith
    have heq : ((M : ℝ) - (hammingWeight w : ℝ)) *
        ((((M : ℝ) + 1) / ((M : ℝ) - (hammingWeight w : ℝ))) * Complex.normSq (K w 0)) =
        ((M : ℝ) + 1) * Complex.normSq (K w 0) := by
      rw [← mul_assoc, mul_div_cancel₀ _ hne]
    exact heq.le

private theorem sum_one_endpoints_le {M : ℕ} (K : MultiBranch M) :
    (∑ r : Fin M, ∑ v ∈ zeroSlice M r,
      (((M : ℝ) + 1) / ((hammingWeight v : ℝ) + 1)) *
        Complex.normSq (K (Function.update v r 1) 1)) ≤
      ((M : ℝ) + 1) * ∑ w : Fin M → Fin 2, Complex.normSq (K w 1) := by
  have hshift : ∀ r : Fin M,
      (∑ v ∈ zeroSlice M r,
        (((M : ℝ) + 1) / ((hammingWeight v : ℝ) + 1)) *
          Complex.normSq (K (Function.update v r 1) 1)) =
      ∑ w ∈ oneSlice M r,
        (((M : ℝ) + 1) / (hammingWeight w : ℝ)) * Complex.normSq (K w 1) := by
    intro r
    have hcongr :
        (∑ v ∈ zeroSlice M r,
          (((M : ℝ) + 1) / ((hammingWeight v : ℝ) + 1)) *
            Complex.normSq (K (Function.update v r 1) 1)) =
        ∑ v ∈ zeroSlice M r,
          (((M : ℝ) + 1) / (hammingWeight (Function.update v r 1) : ℝ)) *
            Complex.normSq (K (Function.update v r 1) 1) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [hammingWeight_update_one (mem_zeroSlice.mp hv), Nat.cast_add, Nat.cast_one]
    rw [hcongr]
    exact sum_zeroSlice_update_one r
      (fun w ↦ (((M : ℝ) + 1) / (hammingWeight w : ℝ)) * Complex.normSq (K w 1))
  have hlhs :
      (∑ r : Fin M, ∑ v ∈ zeroSlice M r,
        (((M : ℝ) + 1) / ((hammingWeight v : ℝ) + 1)) *
          Complex.normSq (K (Function.update v r 1) 1)) =
      ∑ w : Fin M → Fin 2,
        (hammingWeight w : ℝ) *
          ((((M : ℝ) + 1) / (hammingWeight w : ℝ)) * Complex.normSq (K w 1)) := by
    simp_rw [hshift]
    simp only [oneSlice, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hammingWeight, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hlhs, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  by_cases hzero : hammingWeight w = 0
  · simp only [hzero, Nat.cast_zero, zero_mul]
    exact mul_nonneg (by positivity) (Complex.normSq_nonneg _)
  · have hne : (hammingWeight w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hzero
    have heq : (hammingWeight w : ℝ) *
        ((((M : ℝ) + 1) / (hammingWeight w : ℝ)) * Complex.normSq (K w 1)) =
        ((M : ℝ) + 1) * Complex.normSq (K w 1) := by
      rw [← mul_assoc, mul_div_cancel₀ _ hne]
    exact heq.le

private theorem branch_multi_bound {M : ℕ} (K : MultiBranch M) :
    (∑ r : Fin M, ∑ t : Fin 6, marginalAt r (sixProbes t) K) ≤
      (2 * (M : ℝ) + 1) * branchMass K := by
  simp_rw [six_sum_marginalAt]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hedge :
      (∑ r : Fin M, ∑ v ∈ zeroSlice M r,
        Complex.normSq (K v 0 + K (Function.update v r 1) 1)) ≤
      (∑ r : Fin M, ∑ v ∈ zeroSlice M r,
        (((M : ℝ) + 1) / ((M : ℝ) - (hammingWeight v : ℝ))) * Complex.normSq (K v 0)) +
      (∑ r : Fin M, ∑ v ∈ zeroSlice M r,
        (((M : ℝ) + 1) / ((hammingWeight v : ℝ) + 1)) *
          Complex.normSq (K (Function.update v r 1) 1)) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun v hv ↦
      hamming_edge_bound (hammingWeight_lt_of_eq_zero (mem_zeroSlice.mp hv)) _ _
  have h0 := sum_zero_endpoints_le K
  have h1 := sum_one_endpoints_le K
  have hmass : branchMass K =
      (∑ w : Fin M → Fin 2, Complex.normSq (K w 0)) +
      (∑ w : Fin M → Fin 2, Complex.normSq (K w 1)) := by
    unfold branchMass
    exact Finset.sum_add_distrib
  have hcomb :
      ((M : ℝ) + 1) * (∑ w : Fin M → Fin 2, Complex.normSq (K w 0)) +
      ((M : ℝ) + 1) * (∑ w : Fin M → Fin 2, Complex.normSq (K w 1)) =
      ((M : ℝ) + 1) * branchMass K := by
    rw [hmass]
    ring
  have htot :
      (M : ℝ) * branchMass K + ((M : ℝ) + 1) * branchMass K =
      (2 * (M : ℝ) + 1) * branchMass K := by
    ring
  linarith

private theorem total_multi_mass {M : ℕ} {κ : Type*} [Fintype κ] (C : QubitMultiCloner M κ) :
    (∑ k : κ, branchMass (C.kraus k)) = 2 := by
  have h₀ := C.complete 1 0
  have h₁ := C.complete 0 1
  simp only [mul_one, mul_zero, add_zero, zero_add, map_one, map_zero] at h₀ h₁
  simp only [branchMass, Finset.sum_add_distrib, h₀, h₁]
  norm_num

/-! ## Universal `1 → M` cloning ceiling, monotonicity, and `2 / 3` limit -/

/-- Optimal symmetric universal `1 → M` qubit cloning fidelity `(2M + 1) / (3M)`. -/
def gisinMassarCeiling (M : ℕ) : ℝ :=
  (2 * (M : ℝ) + 1) / (3 * (M : ℝ))

/-- Universal slot-sum cloning ceiling: any per-slot fidelity lower bounds
`F : Fin M → ℝ` valid on all unit qubits satisfy `∑ r, F r ≤ (2M + 1) / 3`. -/
theorem gisin_massar_slot_sum_bound {M : ℕ} {κ : Type*} [Fintype κ]
    (C : QubitMultiCloner M κ) {F : Fin M → ℝ}
    (hF : ∀ (r : Fin M) (ψ : Qubit), ‖ψ‖ = 1 → F r ≤ fidelityAt C r ψ) :
    (∑ r : Fin M, F r) ≤ (2 * (M : ℝ) + 1) / 3 := by
  have lower : (∑ t : Fin 6, ∑ r : Fin M, F r) ≤
      ∑ t : Fin 6, ∑ r : Fin M, fidelityAt C r (sixKets t) :=
    Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun r _ ↦ hF r (sixKets t) (six_unit t)
  have hlower_lhs : (∑ _t : Fin 6, ∑ r : Fin M, F r) = 6 * ∑ r : Fin M, F r := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [hlower_lhs] at lower
  have hreorg : (∑ t : Fin 6, ∑ r : Fin M, fidelityAt C r (sixKets t)) =
      ∑ k : κ, ∑ r : Fin M, ∑ t : Fin 6, marginalAt r (sixProbes t) (C.kraus k) := by
    simp only [fidelityAt, projector_six]
    calc
      (∑ t : Fin 6, ∑ r : Fin M, ∑ k : κ, marginalAt r (sixProbes t) (C.kraus k))
          = ∑ r : Fin M, ∑ t : Fin 6, ∑ k : κ, marginalAt r (sixProbes t) (C.kraus k) :=
        Finset.sum_comm
      _ = ∑ r : Fin M, ∑ k : κ, ∑ t : Fin 6, marginalAt r (sixProbes t) (C.kraus k) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : κ, ∑ r : Fin M, ∑ t : Fin 6, marginalAt r (sixProbes t) (C.kraus k) :=
        Finset.sum_comm
  have upper : (∑ k : κ, ∑ r : Fin M, ∑ t : Fin 6, marginalAt r (sixProbes t) (C.kraus k)) ≤
      (2 * (M : ℝ) + 1) * 2 := by
    calc
      (∑ k : κ, ∑ r : Fin M, ∑ t : Fin 6, marginalAt r (sixProbes t) (C.kraus k))
          ≤ ∑ k : κ, (2 * (M : ℝ) + 1) * branchMass (C.kraus k) :=
        Finset.sum_le_sum fun k _ ↦ branch_multi_bound (C.kraus k)
      _ = (2 * (M : ℝ) + 1) * ∑ k : κ, branchMass (C.kraus k) :=
        (Finset.mul_sum Finset.univ _ _).symm
      _ = (2 * (M : ℝ) + 1) * 2 := by rw [total_multi_mass C]
  rw [hreorg] at lower
  linarith

/-- Any symmetric universal `1 → M` qubit cloner (`M > 0`) satisfies
`F ≤ (2M + 1) / (3M)`. -/
theorem gisin_massar_1toM_cloning_bound {M : ℕ} (hM : 0 < M) {κ : Type*} [Fintype κ]
    (C : QubitMultiCloner M κ) {F : ℝ}
    (hF : ∀ (r : Fin M) (ψ : Qubit), ‖ψ‖ = 1 → F ≤ fidelityAt C r ψ) :
    F ≤ gisinMassarCeiling M := by
  have hsum := gisin_massar_slot_sum_bound C (F := fun _ ↦ F) hF
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  unfold gisinMassarCeiling
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * (M : ℝ))]
  have hmul : F * (3 * (M : ℝ)) = 3 * ((M : ℝ) * F) := by ring
  linarith

theorem gisinMassarCeiling_one : gisinMassarCeiling 1 = 1 := by
  unfold gisinMassarCeiling
  norm_num

theorem gisinMassarCeiling_two : gisinMassarCeiling 2 = 5 / 6 := by
  unfold gisinMassarCeiling
  norm_num

theorem gisinMassarCeiling_lt_one {M : ℕ} (hM : 2 ≤ M) : gisinMassarCeiling M < 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  unfold gisinMassarCeiling
  rw [div_lt_one (by positivity : (0 : ℝ) < 3 * (M : ℝ))]
  linarith

theorem two_thirds_lt_gisinMassarCeiling {M : ℕ} (hM : 0 < M) :
    (2 / 3 : ℝ) < gisinMassarCeiling M := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  unfold gisinMassarCeiling
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) (by positivity : (0 : ℝ) < 3 * (M : ℝ))]
  linarith

/-- The optimal universal `1 → M` cloning fidelity decays strictly monotonically
with the number of copies `M ≥ 1`. -/
theorem gisinMassarCeiling_strictAnti {M₁ M₂ : ℕ} (h1 : 0 < M₁) (h12 : M₁ < M₂) :
    gisinMassarCeiling M₂ < gisinMassarCeiling M₁ := by
  have hM1 : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr h1
  have hM2 : (0 : ℝ) < (M₂ : ℝ) := Nat.cast_pos.mpr (lt_trans h1 h12)
  have hlt : (M₁ : ℝ) < (M₂ : ℝ) := Nat.cast_lt.mpr h12
  unfold gisinMassarCeiling
  rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * (M₂ : ℝ))
    (by positivity : (0 : ℝ) < 3 * (M₁ : ℝ))]
  have hdiff :
      (2 * (M₁ : ℝ) + 1) * (3 * (M₂ : ℝ)) - (2 * (M₂ : ℝ) + 1) * (3 * (M₁ : ℝ)) =
      3 * ((M₂ : ℝ) - (M₁ : ℝ)) := by
    ring
  linarith

/-- As the fan-out `M → ∞`, the optimal universal `1 → M` qubit cloning ceiling
converges to the state-estimation limit `2 / 3`. -/
theorem gisinMassarCeiling_tendsto :
    Filter.Tendsto gisinMassarCeiling Filter.atTop (nhds (2 / 3)) := by
  have hbase : Filter.Tendsto (fun M : ℕ ↦ (2 / 3 : ℝ) + (1 / 3 : ℝ) / (M : ℝ))
      Filter.atTop (nhds (2 / 3)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (2 / 3 : ℝ))).add
        (tendsto_const_div_atTop_nhds_zero_nat (1 / 3 : ℝ))
  refine hbase.congr' (Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold gisinMassarCeiling
  field_simp <;> ring

/-- No universal `1 → M` qubit channel with `M ≥ 2` can broadcast every pure
qubit at fidelity `1`. -/
theorem no_universal_1toM_broadcaster {M : ℕ} (hM : 2 ≤ M) {κ : Type*} [Fintype κ]
    (C : QubitMultiCloner M κ) :
    ¬ ∀ (r : Fin M) (ψ : Qubit), ‖ψ‖ = 1 → fidelityAt C r ψ = 1 := by
  intro h
  have hbound := gisin_massar_1toM_cloning_bound (by omega : 0 < M) C (F := 1)
    (fun r ψ hψ ↦ (h r ψ hψ).ge)
  linarith [gisinMassarCeiling_lt_one hM]

/-! ## Exact Gisin-Massar `1 → M` attainment -/

private def wordToFinset {M : ℕ} (v : Fin M → Fin 2) : Finset (Fin M) :=
  Finset.univ.filter fun i ↦ v i = 1

private def finsetToWord {M : ℕ} (s : Finset (Fin M)) : Fin M → Fin 2 :=
  fun i ↦ if i ∈ s then 1 else 0

private theorem finsetToWord_wordToFinset {M : ℕ} (v : Fin M → Fin 2) :
    finsetToWord (wordToFinset v) = v := by
  funext i
  simp only [finsetToWord, wordToFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h
  · exact h.symm
  · exact ((fin2_ne_one_iff (v i)).mp h).symm

private theorem wordToFinset_finsetToWord {M : ℕ} (s : Finset (Fin M)) :
    wordToFinset (finsetToWord s) = s := by
  ext i
  unfold wordToFinset
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, finsetToWord]
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi]
    exact ⟨fun _ ↦ hi, fun _ ↦ rfl⟩
  · rw [ite_eq_right hi]
    exact ⟨fun h ↦ ((by decide : (0 : Fin 2) ≠ 1) h).elim, fun h ↦ (hi h).elim⟩

private theorem card_hammingWeight_eq (M j : ℕ) :
    (Finset.univ.filter fun v : Fin M → Fin 2 ↦ hammingWeight v = j).card =
      Nat.choose M j := by
  have hcard : (Finset.univ.filter fun v : Fin M → Fin 2 ↦ hammingWeight v = j).card =
      (Finset.powersetCard j (Finset.univ : Finset (Fin M))).card := by
    refine Finset.card_bij' (fun v _ ↦ wordToFinset v) (fun s _ ↦ finsetToWord s)
      ?_ ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hv).2⟩
    · intro s hs
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change (wordToFinset (finsetToWord s)).card = j
      rw [wordToFinset_finsetToWord]
      exact (Finset.mem_powersetCard.mp hs).2
    · intro v _
      exact finsetToWord_wordToFinset v
    · intro s _
      exact wordToFinset_finsetToWord s
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem card_zeroSlice_hammingWeight_eq {M : ℕ} (r : Fin M) (j : ℕ) :
    ((zeroSlice M r).filter fun v ↦ hammingWeight v = j).card =
      Nat.choose (M - 1) j := by
  have hcard : ((zeroSlice M r).filter fun v ↦ hammingWeight v = j).card =
      (Finset.powersetCard j ((Finset.univ : Finset (Fin M)).erase r)).card := by
    refine Finset.card_bij' (fun v _ ↦ wordToFinset v) (fun s _ ↦ finsetToWord s)
      ?_ ?_ ?_ ?_
    · intro v hv
      obtain ⟨hvz, hvw⟩ := Finset.mem_filter.mp hv
      have hvr : v r = 0 := mem_zeroSlice.mp hvz
      rw [Finset.mem_powersetCard]
      refine ⟨?_, hvw⟩
      intro i hi
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ i⟩
      intro hir
      subst hir
      simp only [wordToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [hvr] at hi
      exact (by decide : (0 : Fin 2) ≠ 1) hi
    · intro s hs
      obtain ⟨hsub, hscard⟩ := Finset.mem_powersetCard.mp hs
      rw [Finset.mem_filter]
      refine ⟨mem_zeroSlice.mpr ?_, ?_⟩
      · have hr_not : r ∉ s := fun hr ↦ (Finset.mem_erase.mp (hsub hr)).1 rfl
        exact ite_eq_right hr_not
      · change (wordToFinset (finsetToWord s)).card = j
        rw [wordToFinset_finsetToWord]
        exact hscard
    · intro v _
      exact finsetToWord_wordToFinset v
    · intro s _
      exact wordToFinset_finsetToWord s
  rw [hcard, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ r),
    Finset.card_univ, Fintype.card_fin]

private theorem card_zeroSlice_hammingWeight_succ_mul {M : ℕ} (r : Fin M) (j : ℕ) :
    (((zeroSlice M r).filter fun v ↦ hammingWeight v + 1 = j).card : ℝ) *
      ((M - j : ℕ) : ℝ) =
    (j : ℝ) * (Nat.choose (M - 1) j : ℝ) := by
  cases j with
  | zero =>
    have hempty : ((zeroSlice M r).filter fun v ↦ hammingWeight v + 1 = 0) = ∅ := by
      ext v
      simp
    rw [hempty]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
  | succ i =>
    have hfilt : ((zeroSlice M r).filter fun v ↦ hammingWeight v + 1 = i + 1) =
        ((zeroSlice M r).filter fun v ↦ hammingWeight v = i) := by
      ext v
      simp
    rw [hfilt, card_zeroSlice_hammingWeight_eq]
    have hsub : M - (i + 1) = (M - 1) - i := by omega
    rw [hsub]
    have hnat : Nat.choose (M - 1) i * ((M - 1) - i) =
        (i + 1) * Nat.choose (M - 1) (i + 1) := by
      rw [Nat.mul_comm (i + 1), Nat.choose_succ_right_eq]
    have hreal : ((Nat.choose (M - 1) i * ((M - 1) - i) : ℕ) : ℝ) =
        (((i + 1) * Nat.choose (M - 1) (i + 1) : ℕ) : ℝ) :=
      congrArg (Nat.cast (R := ℝ)) hnat
    simpa only [Nat.cast_mul] using hreal

private theorem choose_mul_sub_eq {M : ℕ} (hM : 0 < M) (j : ℕ) :
    (Nat.choose M j : ℝ) * ((M - j : ℕ) : ℝ) = (M : ℝ) * (Nat.choose (M - 1) j : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  have hnat : Nat.choose (m + 1) j * (m + 1 - j) = (m + 1) * Nat.choose m j :=
    (Nat.choose_mul_succ_eq m j).symm.trans (Nat.mul_comm _ _)
  simpa only [Nat.cast_mul, Nat.succ_eq_add_one, Nat.add_sub_cancel] using
    congrArg (Nat.cast (R := ℝ)) hnat

private theorem choose_succ_mul_succ_eq {M : ℕ} (hM : 0 < M) (j : ℕ) :
    (Nat.choose M (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) = (M : ℝ) * (Nat.choose (M - 1) j : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  have hnat : Nat.choose (m + 1) (j + 1) * (j + 1) = (m + 1) * Nat.choose m j :=
    (Nat.add_one_mul_choose_eq m j).symm
  simpa only [Nat.cast_mul, Nat.succ_eq_add_one, Nat.add_sub_cancel] using
    congrArg (Nat.cast (R := ℝ)) hnat

private theorem choose_pred_succ_mul_eq (M j : ℕ) :
    (Nat.choose (M - 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
      ((M - 1 - j : ℕ) : ℝ) * (Nat.choose (M - 1) j : ℝ) := by
  have hnat : Nat.choose (M - 1) (j + 1) * (j + 1) = (M - 1 - j) * Nat.choose (M - 1) j :=
    (Nat.choose_succ_right_eq (M - 1) j).trans (Nat.mul_comm _ _)
  simpa only [Nat.cast_mul] using congrArg (Nat.cast (R := ℝ)) hnat

private theorem sum_fin_val (M : ℕ) :
    (∑ j : Fin M, (j.val : ℝ)) = (M : ℝ) * ((M : ℝ) - 1) / 2 := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

private theorem sum_fin_val_sq (M : ℕ) :
    (∑ j : Fin M, (j.val : ℝ) ^ 2) = (M : ℝ) * ((M : ℝ) - 1) * (2 * (M : ℝ) - 1) / 6 := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

private theorem sum_fin_succ (M : ℕ) :
    (∑ j : Fin M, ((j.val : ℝ) + 1)) = (M : ℝ) * ((M : ℝ) + 1) / 2 := by
  rw [Finset.sum_add_distrib, sum_fin_val]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

private theorem sum_fin_sub (M : ℕ) :
    (∑ j : Fin M, ((M : ℝ) - (j.val : ℝ))) = (M : ℝ) * ((M : ℝ) + 1) / 2 := by
  rw [Finset.sum_sub_distrib, sum_fin_val]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem sum_fin_sub_sq (M : ℕ) :
    (∑ j : Fin M, ((M : ℝ) - (j.val : ℝ)) ^ 2) =
      (M : ℝ) * ((M : ℝ) + 1) * (2 * (M : ℝ) + 1) / 6 := by
  have hexp : ∀ j : Fin M,
      ((M : ℝ) - (j.val : ℝ)) ^ 2 =
        (M : ℝ) ^ 2 - (2 * (M : ℝ)) * (j.val : ℝ) + (j.val : ℝ) ^ 2 := fun j ↦ by ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_fin_val, sum_fin_val_sq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem sum_fin_succ_sq (M : ℕ) :
    (∑ j : Fin M, ((j.val : ℝ) + 1) ^ 2) =
      (M : ℝ) * ((M : ℝ) + 1) * (2 * (M : ℝ) + 1) / 6 := by
  have hexp : ∀ j : Fin M,
      ((j.val : ℝ) + 1) ^ 2 = (j.val : ℝ) ^ 2 + 2 * (j.val : ℝ) + 1 := fun j ↦ by ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_fin_val_sq, sum_fin_val]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

private theorem sum_fin_cross_poly (M : ℕ) :
    (∑ j : Fin M,
      (2 * ((M : ℝ) - (j.val : ℝ)) * ((j.val : ℝ) + 1) +
       ((M : ℝ) - 1 - (j.val : ℝ)) * ((j.val : ℝ) + 1) +
       (j.val : ℝ) * ((M : ℝ) - (j.val : ℝ)))) =
      (M : ℝ) * ((M : ℝ) + 1) * (2 * (M : ℝ) + 1) / 3 := by
  have hexp : ∀ j : Fin M,
      (2 * ((M : ℝ) - (j.val : ℝ)) * ((j.val : ℝ) + 1) +
       ((M : ℝ) - 1 - (j.val : ℝ)) * ((j.val : ℝ) + 1) +
       (j.val : ℝ) * ((M : ℝ) - (j.val : ℝ))) =
      (3 * (M : ℝ) - 1) + (4 * (M : ℝ) - 4) * (j.val : ℝ) - 4 * (j.val : ℝ) ^ 2 := fun j ↦ by
    ring
  simp_rw [hexp]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_fin_val, sum_fin_val_sq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Normalization scale for the `j`-th symmetric-subspace Kraus branch of the
optimal `1 → M` Gisin-Massar cloner. -/
def gmScale (M : ℕ) (j : Fin M) : ℝ :=
  Real.sqrt (2 / (((M : ℝ) ^ 2 * ((M : ℝ) + 1)) * (Nat.choose (M - 1) j.val : ℝ)))

private theorem gmScale_sq (M : ℕ) (j : Fin M) :
    gmScale M j ^ 2 =
      2 / (((M : ℝ) ^ 2 * ((M : ℝ) + 1)) * (Nat.choose (M - 1) j.val : ℝ)) := by
  unfold gmScale
  exact Real.sq_sqrt (by positivity)

/-- Real amplitude of the `j`-th Gisin-Massar Kraus branch on input `|0⟩` (weight `j`). -/
def gmAmp0 (M : ℕ) (j : Fin M) : ℝ := ((M - j.val : ℕ) : ℝ) * gmScale M j

/-- Real amplitude of the `j`-th Gisin-Massar Kraus branch on input `|1⟩` (weight `j + 1`). -/
def gmAmp1 (M : ℕ) (j : Fin M) : ℝ := ((j.val + 1 : ℕ) : ℝ) * gmScale M j

/-- Explicit `j`-th Kraus operator of the optimal `1 → M` Gisin-Massar qubit cloner. -/
def gisinMassarKraus (M : ℕ) (j : Fin M) : MultiBranch M := fun v t ↦
  if t = 0 then
    if hammingWeight v = j.val then (gmAmp0 M j : ℂ) else 0
  else
    if hammingWeight v = j.val + 1 then (gmAmp1 M j : ℂ) else 0

private theorem gisinMassarKraus_zero (M : ℕ) (j : Fin M) (v : Fin M → Fin 2) :
    gisinMassarKraus M j v 0 = if hammingWeight v = j.val then (gmAmp0 M j : ℂ) else 0 :=
  ite_eq_left rfl

private theorem gisinMassarKraus_one (M : ℕ) (j : Fin M) (v : Fin M → Fin 2) :
    gisinMassarKraus M j v 1 = if hammingWeight v = j.val + 1 then (gmAmp1 M j : ℂ) else 0 :=
  ite_eq_right (by decide : (1 : Fin 2) ≠ 0)

/-- Every Gisin-Massar Kraus branch hits exact zero slack on every Hamming-cube
edge `(v, Function.update v r 1)` in `weighted_edge_normSq_slack`. -/
theorem gisinMassarKraus_zero_slack {M : ℕ} (j r : Fin M) {v : Fin M → Fin 2}
    (hv : v ∈ zeroSlice M r) :
    (((hammingWeight v : ℝ) + 1 : ℝ) : ℂ) * gisinMassarKraus M j v 0 -
      (((M : ℝ) - (hammingWeight v : ℝ) : ℝ) : ℂ) *
        gisinMassarKraus M j (Function.update v r 1) 1 = 0 := by
  have hw1 : hammingWeight (Function.update v r 1) = hammingWeight v + 1 :=
    hammingWeight_update_one (mem_zeroSlice.mp hv)
  simp only [gisinMassarKraus_zero, gisinMassarKraus_one, hw1]
  by_cases h : hammingWeight v = j.val
  · have h' : hammingWeight v + 1 = j.val + 1 := by omega
    rw [ite_eq_left h, ite_eq_left h', h]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    have hzero :
        ((j.val : ℝ) + 1) * gmAmp0 M j - ((M : ℝ) - (j.val : ℝ)) * gmAmp1 M j = 0 := by
      unfold gmAmp0 gmAmp1
      rw [Nat.cast_sub (le_of_lt j.isLt), Nat.cast_add, Nat.cast_one]
      ring
    rw [hzero, Complex.ofReal_zero]
  · have h' : hammingWeight v + 1 ≠ j.val + 1 := by omega
    rw [ite_eq_right h, ite_eq_right h', mul_zero, mul_zero, sub_self]

/-- The explicit `Fin M`-environment optimal symmetric `1 → M` Gisin-Massar
universal qubit cloner (`M > 0`). -/
def gisinMassarCloner (M : ℕ) (hM : 0 < M) : QubitMultiCloner M (Fin M) where
  kraus := gisinMassarKraus M
  complete x y := by
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hbranch : ∀ j : Fin M,
        (∑ v : Fin M → Fin 2,
          Complex.normSq (gisinMassarKraus M j v 0 * x + gisinMassarKraus M j v 1 * y)) =
        (2 / ((M : ℝ) * ((M : ℝ) + 1))) * ((M : ℝ) - (j.val : ℝ)) * Complex.normSq x +
        (2 / ((M : ℝ) * ((M : ℝ) + 1))) * ((j.val : ℝ) + 1) * Complex.normSq y := by
      intro j
      have hjle : j.val ≤ M - 1 := by omega
      have hcpos : (0 : ℝ) < (Nat.choose (M - 1) j.val : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hjle)
      have hpoint : ∀ v : Fin M → Fin 2,
          Complex.normSq (gisinMassarKraus M j v 0 * x + gisinMassarKraus M j v 1 * y) =
          (if hammingWeight v = j.val then gmAmp0 M j ^ 2 * Complex.normSq x else 0) +
          (if hammingWeight v = j.val + 1 then gmAmp1 M j ^ 2 * Complex.normSq y else 0) := by
        intro v
        simp only [gisinMassarKraus_zero, gisinMassarKraus_one]
        by_cases h0 : hammingWeight v = j.val
        · have h1 : hammingWeight v ≠ j.val + 1 := by omega
          simp only [ite_eq_left h0, ite_eq_right h1, zero_mul, add_zero, map_mul,
            Complex.normSq_ofReal, sq]
        · by_cases h1 : hammingWeight v = j.val + 1
          · simp only [ite_eq_right h0, ite_eq_left h1, zero_mul, zero_add, map_mul,
              Complex.normSq_ofReal, sq]
          · simp only [ite_eq_right h0, ite_eq_right h1, zero_mul, add_zero, map_zero]
      simp_rw [hpoint]
      rw [Finset.sum_add_distrib]
      simp_rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, card_hammingWeight_eq]
      have hcoeff0 : (Nat.choose M j.val : ℝ) * gmAmp0 M j ^ 2 =
          (2 / ((M : ℝ) * ((M : ℝ) + 1))) * ((M : ℝ) - (j.val : ℝ)) := by
        unfold gmAmp0
        rw [mul_pow, gmScale_sq]
        have hch := choose_mul_sub_eq hM j.val
        have hsub : ((M - j.val : ℕ) : ℝ) = (M : ℝ) - (j.val : ℝ) :=
          Nat.cast_sub (le_of_lt j.isLt)
        calc
          (Nat.choose M j.val : ℝ) *
              (((M - j.val : ℕ) : ℝ) ^ 2 *
                (2 / (((M : ℝ) ^ 2 * ((M : ℝ) + 1)) * (Nat.choose (M - 1) j.val : ℝ))))
              = ((Nat.choose M j.val : ℝ) * ((M - j.val : ℕ) : ℝ)) *
                  ((M - j.val : ℕ) : ℝ) *
                  (2 / (((M : ℝ) ^ 2 * ((M : ℝ) + 1)) * (Nat.choose (M - 1) j.val : ℝ))) := by
                ring
          _ = ((M : ℝ) * (Nat.choose (M - 1) j.val : ℝ)) *
                ((M : ℝ) - (j.val : ℝ)) *
                (2 / (((M : ℝ) ^ 2 * ((M : ℝ) + 1)) * (Nat.choose (M - 1) j.val : ℝ))) := by
                rw [hch, hsub]
          _ = (2 / ((M : ℝ) * ((M : ℝ) + 1))) * ((M : ℝ) - (j.val : ℝ)) := by
                field_simp <;> ring
      have hcoeff1 : (Nat.choose M (j.val + 1) : ℝ) * gmAmp1 M j ^ 2 =
          (2 / ((M : ℝ) * ((M : ℝ) + 1))) * ((j.val : ℝ) + 1) := by
        unfold gmAmp1
        rw [mul_pow, gmScale_sq]
        have hch := choose_succ_mul_succ_eq hM j.val
        have hadd : ((j.val + 1 : ℕ) : ℝ) = (j.val : ℝ) + 1 := by
          rw [Nat.cast_add, Nat.cast_one]
        calc
          (Nat.choose M (j.val + 1) : ℝ) *
              (((j.val + 1 : ℕ) : ℝ) ^ 2 *
                (2 / (((M : ℝ) ^ 2 * ((M : ℝ) + 1)) * (Nat.choose (M - 1) j.val : ℝ))))
              = ((Nat.choose M (j.val + 1) : ℝ) * ((j.val + 1 : ℕ) : ℝ)) *
                  ((j.val + 1 : ℕ) : ℝ) *
                  (2 / (((M : ℝ) ^ 2 * ((M : ℝ) + 1)) * (Nat.choose (M - 1) j.val : ℝ))) := by
                ring
          _ = ((M : ℝ) * (Nat.choose (M - 1) j.val : ℝ)) *
                ((j.val : ℝ) + 1) *
                (2 / (((M : ℝ) ^ 2 * ((M : ℝ) + 1)) * (Nat.choose (M - 1) j.val : ℝ))) := by
                rw [hch, hadd]
          _ = (2 / ((M : ℝ) * ((M : ℝ) + 1))) * ((j.val : ℝ) + 1) := by
                field_simp <;> ring
      rw [← mul_assoc, hcoeff0, ← mul_assoc, hcoeff1]
    simp_rw [hbranch]
    rw [Finset.sum_add_distrib]
    have hsum0 :
        (∑ j : Fin M, (2 / ((M : ℝ) * ((M : ℝ) + 1))) * ((M : ℝ) - (j.val : ℝ)) *
          Complex.normSq x) = Complex.normSq x := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, sum_fin_sub]
      field_simp <;> ring
    have hsum1 :
        (∑ j : Fin M, (2 / ((M : ℝ) * ((M : ℝ) + 1))) * ((j.val : ℝ) + 1) *
          Complex.normSq y) = Complex.normSq y := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, sum_fin_succ]
      field_simp <;> ring
    rw [hsum0, hsum1]

private theorem gisinMassarKraus_marginalAt {M : ℕ} (hM : 0 < M)
    (r : Fin M) (P : Probe) (j : Fin M) :
    marginalAt r P (gisinMassarKraus M j) =
      (2 / ((M : ℝ) ^ 2 * ((M : ℝ) + 1))) *
        ((P.p * ((M : ℝ) - (j.val : ℝ)) + P.q * ((j.val : ℝ) + 1)) ^ 2 +
         (((M : ℝ) - 1 - (j.val : ℝ)) * ((j.val : ℝ) + 1) +
           (j.val : ℝ) * ((M : ℝ) - (j.val : ℝ))) * Complex.normSq P.s) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hjle : j.val ≤ M - 1 := by omega
  have hcpos : (0 : ℝ) < (Nat.choose (M - 1) j.val : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hjle)
  have hsub : ((M - j.val : ℕ) : ℝ) = (M : ℝ) - (j.val : ℝ) :=
    Nat.cast_sub (le_of_lt j.isLt)
  have hsub1 : ((M - 1 - j.val : ℕ) : ℝ) = (M : ℝ) - 1 - (j.val : ℝ) := by
    rw [Nat.cast_sub hjle, Nat.cast_sub hM, Nat.cast_one]
  have hadd1 : ((j.val + 1 : ℕ) : ℝ) = (j.val : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_one]
  unfold marginalAt
  have hpoint : ∀ v ∈ zeroSlice M r,
      P.score (fun i t ↦ gisinMassarKraus M j (Function.update v r i) t) =
      (if hammingWeight v = j.val then (P.p * gmAmp0 M j + P.q * gmAmp1 M j) ^ 2 else 0) +
      (if hammingWeight v = j.val + 1 then Complex.normSq P.s * gmAmp1 M j ^ 2 else 0) +
      (if hammingWeight v + 1 = j.val then Complex.normSq P.s * gmAmp0 M j ^ 2 else 0) := by
    intro v hv
    have hv0 : Function.update v r 0 = v := by
      rw [← mem_zeroSlice.mp hv, Function.update_eq_self]
    have hw1 : hammingWeight (Function.update v r 1) = hammingWeight v + 1 :=
      hammingWeight_update_one (mem_zeroSlice.mp hv)
    unfold Probe.score
    simp only [gisinMassarKraus_zero, gisinMassarKraus_one, hv0, hw1]
    by_cases hc1 : hammingWeight v = j.val
    · have hc1' : hammingWeight v + 1 = j.val + 1 := by omega
      have hc2 : hammingWeight v ≠ j.val + 1 := by omega
      have hc3 : hammingWeight v + 1 ≠ j.val := by omega
      simp only [ite_eq_left hc1, ite_eq_left hc1', ite_eq_right hc2, ite_eq_right hc3,
        mul_zero, add_zero]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        Complex.normSq_ofReal, ← sq]
    · have hc1' : hammingWeight v + 1 ≠ j.val + 1 := by omega
      by_cases hc2 : hammingWeight v = j.val + 1
      · have hc3 : hammingWeight v + 1 ≠ j.val := by omega
        simp only [ite_eq_right hc1, ite_eq_right hc1', ite_eq_left hc2, ite_eq_right hc3,
          mul_zero, add_zero, zero_add, map_mul, Complex.normSq_ofReal, sq]
      · by_cases hc3 : hammingWeight v + 1 = j.val
        · simp only [ite_eq_right hc1, ite_eq_right hc1', ite_eq_right hc2, ite_eq_left hc3,
            mul_zero, add_zero, zero_add, map_mul, Complex.normSq_conj,
            Complex.normSq_ofReal, sq]
        · simp only [ite_eq_right hc1, ite_eq_right hc1', ite_eq_right hc2, ite_eq_right hc3,
            mul_zero, add_zero, map_zero]
  rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp_rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, card_zeroSlice_hammingWeight_eq]
  have ht1 :
      (Nat.choose (M - 1) j.val : ℝ) * (P.p * gmAmp0 M j + P.q * gmAmp1 M j) ^ 2 =
      (2 / ((M : ℝ) ^ 2 * ((M : ℝ) + 1))) *
        (P.p * ((M : ℝ) - (j.val : ℝ)) + P.q * ((j.val : ℝ) + 1)) ^ 2 := by
    unfold gmAmp0 gmAmp1
    have hfac :
        P.p * (((M - j.val : ℕ) : ℝ) * gmScale M j) +
          P.q * (((j.val + 1 : ℕ) : ℝ) * gmScale M j) =
        (P.p * ((M : ℝ) - (j.val : ℝ)) + P.q * ((j.val : ℝ) + 1)) * gmScale M j := by
      rw [hsub, hadd1]
      ring
    rw [hfac, mul_pow, gmScale_sq]
    field_simp <;> ring
  have ht2 :
      (Nat.choose (M - 1) (j.val + 1) : ℝ) * (Complex.normSq P.s * gmAmp1 M j ^ 2) =
      (2 / ((M : ℝ) ^ 2 * ((M : ℝ) + 1))) *
        (((M : ℝ) - 1 - (j.val : ℝ)) * ((j.val : ℝ) + 1) * Complex.normSq P.s) := by
    unfold gmAmp1
    rw [mul_pow, gmScale_sq]
    have hch := choose_pred_succ_mul_eq M j.val
    calc
      (Nat.choose (M - 1) (j.val + 1) : ℝ) *
          (Complex.normSq P.s * (((j.val + 1 : ℕ) : ℝ) ^ 2 *
            (2 / (((M : ℝ) ^ 2 * ((M : ℝ) + 1)) * (Nat.choose (M - 1) j.val : ℝ)))))
          = ((Nat.choose (M - 1) (j.val + 1) : ℝ) * ((j.val + 1 : ℕ) : ℝ)) *
              ((j.val + 1 : ℕ) : ℝ) * Complex.normSq P.s *
              (2 / (((M : ℝ) ^ 2 * ((M : ℝ) + 1)) * (Nat.choose (M - 1) j.val : ℝ))) := by
            ring
      _ = (((M - 1 - j.val : ℕ) : ℝ) * (Nat.choose (M - 1) j.val : ℝ)) *
            ((j.val : ℝ) + 1) * Complex.normSq P.s *
            (2 / (((M : ℝ) ^ 2 * ((M : ℝ) + 1)) * (Nat.choose (M - 1) j.val : ℝ))) := by
            rw [hch, hadd1]
      _ = (2 / ((M : ℝ) ^ 2 * ((M : ℝ) + 1))) *
            (((M : ℝ) - 1 - (j.val : ℝ)) * ((j.val : ℝ) + 1) * Complex.normSq P.s) := by
            rw [hsub1]
            field_simp <;> ring
  have ht3 :
      (((zeroSlice M r).filter fun v ↦ hammingWeight v + 1 = j.val).card : ℝ) *
        (Complex.normSq P.s * gmAmp0 M j ^ 2) =
      (2 / ((M : ℝ) ^ 2 * ((M : ℝ) + 1))) *
        ((j.val : ℝ) * ((M : ℝ) - (j.val : ℝ)) * Complex.normSq P.s) := by
    unfold gmAmp0
    rw [mul_pow, gmScale_sq]
    have hch := card_zeroSlice_hammingWeight_succ_mul r j.val
    calc
      (((zeroSlice M r).filter fun v ↦ hammingWeight v + 1 = j.val).card : ℝ) *
          (Complex.normSq P.s * (((M - j.val : ℕ) : ℝ) ^ 2 *
            (2 / (((M : ℝ) ^ 2 * ((M : ℝ) + 1)) * (Nat.choose (M - 1) j.val : ℝ)))))
          = ((((zeroSlice M r).filter fun v ↦ hammingWeight v + 1 = j.val).card : ℝ) *
              ((M - j.val : ℕ) : ℝ)) * ((M - j.val : ℕ) : ℝ) * Complex.normSq P.s *
              (2 / (((M : ℝ) ^ 2 * ((M : ℝ) + 1)) * (Nat.choose (M - 1) j.val : ℝ))) := by
            ring
      _ = ((j.val : ℝ) * (Nat.choose (M - 1) j.val : ℝ)) *
            ((M : ℝ) - (j.val : ℝ)) * Complex.normSq P.s *
            (2 / (((M : ℝ) ^ 2 * ((M : ℝ) + 1)) * (Nat.choose (M - 1) j.val : ℝ))) := by
            rw [hch, hsub]
      _ = (2 / ((M : ℝ) ^ 2 * ((M : ℝ) + 1))) *
            ((j.val : ℝ) * ((M : ℝ) - (j.val : ℝ)) * Complex.normSq P.s) := by
            field_simp <;> ring
  rw [ht1, ht2, ht3]
  ring

/-- Exact Gisin-Massar attainment: for every `M > 0`, every output slot
`r : Fin M`, and every unit qubit `ψ`, the explicit `Fin M`-environment
Gisin-Massar cloner achieves marginal fidelity `(2M + 1) / (3M)`. -/
theorem gisin_massar_optimal_attainment {M : ℕ} (hM : 0 < M)
    (r : Fin M) (ψ : Qubit) (hψ : ‖ψ‖ = 1) :
    fidelityAt (gisinMassarCloner M hM) r ψ = gisinMassarCeiling M := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hmass : (projector ψ).p + (projector ψ).q = 1 := by
    change Complex.normSq (ψ 0) + Complex.normSq (ψ 1) = 1
    rw [qubit_mass ψ, hψ, one_pow]
  have hs : Complex.normSq (projector ψ).s = (projector ψ).p * (projector ψ).q := by
    simp only [projector, map_mul, Complex.normSq_conj]
  unfold fidelityAt
  change (∑ j : Fin M, marginalAt r (projector ψ) (gisinMassarKraus M j)) = _
  simp_rw [gisinMassarKraus_marginalAt hM r (projector ψ), hs]
  rw [← Finset.mul_sum]
  have hsplit : ∀ j : Fin M,
      ((projector ψ).p * ((M : ℝ) - (j.val : ℝ)) +
          (projector ψ).q * ((j.val : ℝ) + 1)) ^ 2 +
        (((M : ℝ) - 1 - (j.val : ℝ)) * ((j.val : ℝ) + 1) +
          (j.val : ℝ) * ((M : ℝ) - (j.val : ℝ))) *
          ((projector ψ).p * (projector ψ).q) =
      ((projector ψ).p ^ 2) * ((M : ℝ) - (j.val : ℝ)) ^ 2 +
      ((projector ψ).q ^ 2) * ((j.val : ℝ) + 1) ^ 2 +
      ((projector ψ).p * (projector ψ).q) *
        (2 * ((M : ℝ) - (j.val : ℝ)) * ((j.val : ℝ) + 1) +
         ((M : ℝ) - 1 - (j.val : ℝ)) * ((j.val : ℝ) + 1) +
         (j.val : ℝ) * ((M : ℝ) - (j.val : ℝ))) := fun j ↦ by ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_fin_sub_sq, sum_fin_succ_sq, sum_fin_cross_poly]
  have hfactor :
      (2 / ((M : ℝ) ^ 2 * ((M : ℝ) + 1))) *
        ((projector ψ).p ^ 2 * ((M : ℝ) * ((M : ℝ) + 1) * (2 * (M : ℝ) + 1) / 6) +
         (projector ψ).q ^ 2 * ((M : ℝ) * ((M : ℝ) + 1) * (2 * (M : ℝ) + 1) / 6) +
         (projector ψ).p * (projector ψ).q *
           ((M : ℝ) * ((M : ℝ) + 1) * (2 * (M : ℝ) + 1) / 3)) =
      gisinMassarCeiling M * ((projector ψ).p + (projector ψ).q) ^ 2 := by
    unfold gisinMassarCeiling
    field_simp <;> ring
  rw [hfactor, hmass, one_pow, mul_one]

/-- Exact feasibility characterization for universal symmetric `1 → M` qubit
cloning (`M > 0`): a uniform guarantee `F` is achievable if and only if
`F ≤ (2M + 1) / (3M)`. -/
theorem gisin_massar_optimal_feasibility_iff {M : ℕ} (hM : 0 < M) (F : ℝ) :
    (∃ (n : ℕ) (C : QubitMultiCloner M (Fin n)),
      ∀ (r : Fin M) (ψ : Qubit), ‖ψ‖ = 1 → F ≤ fidelityAt C r ψ) ↔
      F ≤ gisinMassarCeiling M := by
  constructor
  · rintro ⟨_, C, h⟩
    exact gisin_massar_1toM_cloning_bound hM C h
  · intro hF
    refine ⟨M, gisinMassarCloner M hM, fun r ψ hψ ↦ ?_⟩
    rw [gisin_massar_optimal_attainment hM r ψ hψ]
    exact hF

/-- At `M = 2`, `gisinMassarCloner 2` matches both single-copy fidelities of
`buzekHillery` (`5 / 6`) on every unit qubit. -/
theorem gisinMassar_two_matches_buzek_hillery (ψ : Qubit) (hψ : ‖ψ‖ = 1) :
    fidelityAt (gisinMassarCloner 2 (Nat.zero_lt_succ 1)) 0 ψ =
      DDF.FrontierDiscovery.QuantumNoCloningAndNoBroadcasting.fidelityA
        DDF.FrontierDiscovery.QuantumNoCloningAndNoBroadcasting.buzekHillery ψ ∧
    fidelityAt (gisinMassarCloner 2 (Nat.zero_lt_succ 1)) 1 ψ =
      DDF.FrontierDiscovery.QuantumNoCloningAndNoBroadcasting.fidelityB
        DDF.FrontierDiscovery.QuantumNoCloningAndNoBroadcasting.buzekHillery ψ ∧
    gisinMassarCeiling 2 = 5 / 6 := by
  obtain ⟨hA, hB⟩ :=
    DDF.FrontierDiscovery.QuantumNoCloningAndNoBroadcasting.buzek_hillery_fidelity ψ hψ
  have h0 := gisin_massar_optimal_attainment (Nat.zero_lt_succ 1) 0 ψ hψ
  have h1 := gisin_massar_optimal_attainment (Nat.zero_lt_succ 1) 1 ψ hψ
  rw [gisinMassarCeiling_two] at h0 h1
  exact ⟨h0.trans hA.symm, h1.trans hB.symm, gisinMassarCeiling_two⟩

/-! ## Sharp decoherence pointer-basis split and multi-copy identity paradox -/

/-- Computational (decohered pointer) basis kets indexed by `b : Fin 2`. -/
def basisKet (b : Fin 2) : Qubit :=
  if b = 0 then ketZero else ketOne

private theorem basisKet_zero : basisKet 0 = ketZero :=
  ite_eq_left rfl

private theorem basisKet_one : basisKet 1 = ketOne :=
  ite_eq_right (by decide : (1 : Fin 2) ≠ 0)

theorem basisKet_norm (b : Fin 2) : ‖basisKet b‖ = 1 := by
  by_cases hb : b = 0
  · subst hb
    rw [basisKet_zero]
    simpa only [sixKets, Matrix.cons_val_zero] using six_unit 0
  · have hb1 : b = 1 := (fin2_ne_zero_iff b).mp hb
    subst hb1
    rw [basisKet_one]
    simpa only [sixKets, Matrix.cons_val_one, Matrix.cons_val_zero] using six_unit 1

private theorem projector_basisKet_zero : projector (basisKet 0) = ⟨1, 0, 0⟩ := by
  rw [basisKet_zero]
  simpa only [sixKets, sixProbes, Matrix.cons_val_zero] using projector_six 0

private theorem projector_basisKet_one : projector (basisKet 1) = ⟨0, 1, 0⟩ := by
  rw [basisKet_one]
  simpa only [sixKets, sixProbes, Matrix.cons_val_one, Matrix.cons_val_zero] using
    projector_six 1

/-- Constant `M`-bit output word repeating bit `b` across every output slot. -/
def constWord (M : ℕ) (b : Fin 2) : Fin M → Fin 2 := fun _ ↦ b

private theorem constWord_zero_ne_one {M : ℕ} (hM : 0 < M) :
    constWord M 0 ≠ constWord M 1 := by
  intro h
  have h0 : (0 : Fin 2) = 1 := congrFun h ⟨0, hM⟩
  exact (by decide : (0 : Fin 2) ≠ 1) h0

/-- Exact `1 → M` pointer-basis fan-out channel (`M > 0`), with trivial `Unit`
environment. Mapping `|b⟩ ↦ |b⟩^{⊗ M}` is isometric whenever `M > 0`, perfectly
broadcasting computational-basis pointer states for arbitrary fan-out `M` while
completely dephasing coherent superpositions across slots for `M ≥ 2`. -/
def pointerFanOut (M : ℕ) (hM : 0 < M) : QubitMultiCloner M Unit where
  kraus _ v t := if v = constWord M t then 1 else 0
  complete x y := by
    have hne : constWord M 0 ≠ constWord M 1 := constWord_zero_ne_one hM
    rw [Fintype.sum_subsingleton _ ()]
    have hsplit : ∀ v : Fin M → Fin 2,
        Complex.normSq ((if v = constWord M 0 then (1 : ℂ) else 0) * x +
          (if v = constWord M 1 then (1 : ℂ) else 0) * y) =
        (if v = constWord M 0 then Complex.normSq x else 0) +
        (if v = constWord M 1 then Complex.normSq y else 0) := by
      intro v
      by_cases h0 : v = constWord M 0
      · have h1 : v ≠ constWord M 1 := fun h ↦ hne (h0.symm.trans h)
        simp only [ite_eq_left h0, ite_eq_right h1, one_mul, zero_mul, add_zero]
      · by_cases h1 : v = constWord M 1
        · simp only [ite_eq_right h0, ite_eq_left h1, one_mul, zero_mul, zero_add]
        · simp only [ite_eq_right h0, ite_eq_right h1, zero_mul, add_zero, map_zero]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ (constWord M 0)),
      ite_eq_left (Finset.mem_univ (constWord M 1))]

/-- Perfect classical broadcasting of decohered pointer states: for every
`M > 0`, every basis state `b : Fin 2`, and every output slot `r : Fin M`,
`pointerFanOut M hM` attains exact single-copy fidelity `1`. -/
theorem pointerFanOut_fidelity_basis {M : ℕ} (hM : 0 < M) (r : Fin M) (b : Fin 2) :
    fidelityAt (pointerFanOut M hM) r (basisKet b) = 1 := by
  unfold fidelityAt marginalAt
  rw [Fintype.sum_subsingleton _ ()]
  by_cases hb : b = 0
  · subst hb
    rw [projector_basisKet_zero]
    have hpoint : ∀ v ∈ zeroSlice M r,
        (⟨1, 0, 0⟩ : Probe).score
          (fun i t ↦ (pointerFanOut M hM).kraus () (Function.update v r i) t) =
        if v = constWord M 0 then (1 : ℝ) else 0 := by
      intro v hv
      have hv0 : Function.update v r 0 = v := by
        rw [← mem_zeroSlice.mp hv, Function.update_eq_self]
      unfold Probe.score
      dsimp only [pointerFanOut]
      rw [hv0]
      simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, map_zero,
        add_zero]
      by_cases h0 : v = constWord M 0
      · rw [ite_eq_left h0, ite_eq_left h0, map_one]
      · rw [ite_eq_right h0, ite_eq_right h0, map_zero]
    rw [Finset.sum_congr rfl hpoint]
    have hmem : constWord M 0 ∈ zeroSlice M r := mem_zeroSlice.mpr rfl
    rw [Finset.sum_ite_eq', ite_eq_left hmem]
  · have hb1 : b = 1 := (fin2_ne_zero_iff b).mp hb
    subst hb1
    rw [projector_basisKet_one]
    let w1 : Fin M → Fin 2 := Function.update (constWord M 1) r 0
    have hpoint : ∀ v ∈ zeroSlice M r,
        (⟨0, 1, 0⟩ : Probe).score
          (fun i t ↦ (pointerFanOut M hM).kraus () (Function.update v r i) t) =
        if v = w1 then (1 : ℝ) else 0 := by
      intro v hv
      have hv_zero : v r = 0 := mem_zeroSlice.mp hv
      have hiff : Function.update v r 1 = constWord M 1 ↔ v = w1 := by
        constructor
        · intro h
          have h1 : Function.update (Function.update v r 1) r 0 = v := by
            rw [Function.update_idem, ← hv_zero, Function.update_eq_self]
          rw [← h1, h]
        · intro h
          rw [h]
          simp only [w1, Function.update_idem]
          exact Function.update_eq_self r (constWord M 1)
      unfold Probe.score
      dsimp only [pointerFanOut]
      simp only [Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, map_zero,
        zero_add, hiff]
      by_cases h1 : v = w1
      · rw [ite_eq_left h1, ite_eq_left h1, map_one]
      · rw [ite_eq_right h1, ite_eq_right h1, map_zero]
    rw [Finset.sum_congr rfl hpoint]
    have hmem : w1 ∈ zeroSlice M r := mem_zeroSlice.mpr (Function.update_self r 0 _)
    rw [Finset.sum_ite_eq', ite_eq_left hmem]

/-- Helper witness `0 < M` from `2 ≤ M` for multi-copy channel constructors. -/
theorem pos_of_two_le {M : ℕ} (hM2 : 2 ≤ M) : 0 < M :=
  Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hM2

/-- For `M ≥ 2`, an explicit output slot distinct from `r`. -/
def otherSlot {M : ℕ} (hM2 : 2 ≤ M) (r : Fin M) : Fin M :=
  if r.val = 0 then ⟨1, hM2⟩ else ⟨0, pos_of_two_le hM2⟩

theorem otherSlot_ne {M : ℕ} (hM2 : 2 ≤ M) (r : Fin M) : otherSlot hM2 r ≠ r := by
  unfold otherSlot
  split_ifs with hr
  · intro heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    omega
  · intro heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    omega

/-- Exact dephasing law of `pointerFanOut` for `M ≥ 2`: tracing out the other
`M - 1` copies leaves the completely dephased computational-basis mixture, so
slot `r` has fidelity `|ψ 0|^4 + |ψ 1|^4` for every input qubit `ψ`. -/
theorem pointerFanOut_fidelity_dephased {M : ℕ} (hM2 : 2 ≤ M)
    (r : Fin M) (ψ : Qubit) :
    fidelityAt (pointerFanOut M (pos_of_two_le hM2)) r ψ =
      Complex.normSq (ψ 0) ^ 2 + Complex.normSq (ψ 1) ^ 2 := by
  let hM : 0 < M := pos_of_two_le hM2
  let w1 : Fin M → Fin 2 := Function.update (constWord M 1) r 0
  have hw0_mem : constWord M 0 ∈ zeroSlice M r := mem_zeroSlice.mpr rfl
  have hw1_mem : w1 ∈ zeroSlice M r := mem_zeroSlice.mpr (Function.update_self r 0 _)
  have hw01_ne : constWord M 0 ≠ w1 := by
    intro heq
    let r' : Fin M := otherSlot hM2 r
    have hr' : r' ≠ r := otherSlot_ne hM2 r
    have hval := congrFun heq r'
    simp only [w1, constWord, Function.update_of_ne hr'] at hval
    exact (by decide : (0 : Fin 2) ≠ 1) hval
  unfold fidelityAt marginalAt
  rw [Fintype.sum_subsingleton _ ()]
  have hpoint : ∀ v ∈ zeroSlice M r,
      (projector ψ).score
        (fun i t ↦ (pointerFanOut M hM).kraus () (Function.update v r i) t) =
      (if v = constWord M 0 then Complex.normSq (ψ 0) ^ 2 else 0) +
      (if v = w1 then Complex.normSq (ψ 1) ^ 2 else 0) := by
    intro v hv
    have hv_zero : v r = 0 := mem_zeroSlice.mp hv
    have hv0 : Function.update v r 0 = v := by
      rw [← hv_zero, Function.update_eq_self]
    have hne01 : v ≠ constWord M 1 := by
      intro h
      have h0 := congrFun h r
      rw [hv_zero] at h0
      exact (by decide : (0 : Fin 2) ≠ 1) h0
    have hne10 : Function.update v r 1 ≠ constWord M 0 := by
      intro h
      have h1 := congrFun h r
      rw [Function.update_self] at h1
      exact (by decide : (1 : Fin 2) ≠ 0) h1
    have hiff11 : Function.update v r 1 = constWord M 1 ↔ v = w1 := by
      constructor
      · intro h
        have h1 : Function.update (Function.update v r 1) r 0 = v := by
          rw [Function.update_idem, ← hv_zero, Function.update_eq_self]
        rw [← h1, h]
      · intro h
        rw [h]
        simp only [w1, Function.update_idem]
        exact Function.update_eq_self r (constWord M 1)
    unfold Probe.score
    dsimp only [pointerFanOut]
    rw [hv0, ite_eq_right hne01, ite_eq_right hne10]
    simp only [mul_zero, add_zero, hiff11]
    by_cases hvw0 : v = constWord M 0
    · have hvw1 : v ≠ w1 := fun h ↦ hw01_ne (hvw0.symm.trans h)
      simp only [ite_eq_left hvw0, ite_eq_right hvw1, mul_one, mul_zero, add_zero,
        projector, Complex.normSq_ofReal, sq]
    · by_cases hvw1 : v = w1
      · simp only [ite_eq_right hvw0, ite_eq_left hvw1, mul_one, mul_zero, zero_add,
          projector, Complex.normSq_ofReal, sq]
      · simp only [ite_eq_right hvw0, ite_eq_right hvw1, mul_zero, add_zero, map_zero]
  rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left hw0_mem, ite_eq_left hw1_mem]

/-- On every equatorial coherent superposition `equatorKet z` (`|z|^2 = 1`),
`pointerFanOut M` (`M ≥ 2`) drops to fidelity `1 / 2`, strictly below the
asymptotic universal cloning floor `2 / 3`. -/
theorem pointerFanOut_fidelity_equator {M : ℕ} (hM2 : 2 ≤ M)
    (r : Fin M) {z : ℂ} (hz : Complex.normSq z = 1) :
    fidelityAt (pointerFanOut M (pos_of_two_le hM2)) r
      (equatorKet z) = 1 / 2 := by
  rw [pointerFanOut_fidelity_dephased hM2 r (equatorKet z)]
  have hproj := equatorKet_projector z hz
  have hp : Complex.normSq (equatorKet z 0) = 1 / 2 := congrArg Probe.p hproj
  have hq : Complex.normSq (equatorKet z 1) = 1 / 2 := congrArg Probe.q hproj
  rw [hp, hq]
  norm_num

/-- Multi-copy branching identity paradox: for `M ≥ 2` contemporary copies,
any slot-symmetric survival predicate consistent with `RealizableSurvivors`
must reject every copy. -/
theorem symmetric_multi_copy_identity_paradox {M : ℕ} (hM2 : 2 ≤ M)
    {survives : Fin M → Prop}
    (identity : RealizableSurvivors survives)
    (symmetric : ∀ r₁ r₂ : Fin M, survives r₁ ↔ survives r₂) :
    ∀ r : Fin M, ¬ survives r := by
  intro r hr
  have exclusive := (realizable_survivors_iff survives).mp identity
  have hr' : survives (otherSlot hM2 r) := (symmetric r (otherSlot hM2 r)).mp hr
  exact otherSlot_ne hM2 r (exclusive (otherSlot hM2 r) r hr' hr)

/-- Any qualitative survival criterion depending solely on per-slot fidelity
is realizable as numerical identity across `M ≥ 2` equal-fidelity output slots
if and only if it rejects all of them. -/
theorem qualitative_fidelity_survival_iff {M : ℕ} (hM2 : 2 ≤ M)
    {κ : Type*} [Fintype κ] (C : QubitMultiCloner M κ) (ψ : Qubit)
    (hEq : ∀ r₁ r₂ : Fin M, fidelityAt C r₁ ψ = fidelityAt C r₂ ψ)
    (criterion : ℝ → Prop) :
    RealizableSurvivors (fun r : Fin M ↦ criterion (fidelityAt C r ψ)) ↔
      ¬ criterion (fidelityAt C ⟨0, pos_of_two_le hM2⟩ ψ) := by
  rw [realizable_survivors_iff]
  constructor
  · intro unique h0
    have h1 : criterion (fidelityAt C ⟨1, hM2⟩ ψ) := by
      rwa [hEq ⟨1, hM2⟩ ⟨0, pos_of_two_le hM2⟩]
    have h01 : (⟨0, pos_of_two_le hM2⟩ : Fin M) = ⟨1, hM2⟩ :=
      unique ⟨0, pos_of_two_le hM2⟩ ⟨1, hM2⟩ h0 h1
    have hval : (0 : ℕ) = 1 := congrArg Fin.val h01
    omega
  · intro hno r₁ _ hr₁ _
    rw [hEq r₁ ⟨0, pos_of_two_le hM2⟩] at hr₁
    exact (hno hr₁).elim

/-- Sharp decoherence pointer-basis split, cutting both ways simultaneously:
for every fan-out `M ≥ 2`,
(1) universal `1 → M` cloning of arbitrary coherent qubits is strictly capped
    at `(2M + 1) / (3M) < 1`;
(2) `gisinMassarCloner M` attains `(2M + 1) / (3M)` on every unit qubit and
    every slot;
(3) `pointerFanOut M` broadcasts every computational pointer basis state
    `basisKet b` with exact fidelity `1` across all `M` slots (refuting naive
    appeals to quantum no-cloning against copying decohered classical states),
    while dephasing equatorial superpositions to `1 / 2`; and
(4) `RealizableSurvivors` still rejects all `M` copies under every
    slot-symmetric or fidelity-based survival predicate, including exact
    fidelity-1 pointer copies (refuting naive patternist/computational
    mind-uploading identity). -/
theorem pointer_fanout_perfect_broadcasting_vs_identity_paradox
    {M : ℕ} (hM2 : 2 ≤ M) :
    (gisinMassarCeiling M < 1 ∧
      ∀ (n : ℕ) (C : QubitMultiCloner M (Fin n)) (F : ℝ),
        (∀ (r : Fin M) (ψ : Qubit), ‖ψ‖ = 1 → F ≤ fidelityAt C r ψ) →
        F ≤ gisinMassarCeiling M) ∧
    (∀ (r : Fin M) (ψ : Qubit), ‖ψ‖ = 1 →
      fidelityAt (gisinMassarCloner M (pos_of_two_le hM2)) r ψ = gisinMassarCeiling M) ∧
    (∀ (b : Fin 2) (r : Fin M),
      fidelityAt (pointerFanOut M (pos_of_two_le hM2)) r (basisKet b) = 1) ∧
    (∀ (z : ℂ), Complex.normSq z = 1 → ∀ (r : Fin M),
      fidelityAt (pointerFanOut M (pos_of_two_le hM2)) r (equatorKet z) = 1 / 2) ∧
    (∀ (survives : Fin M → Prop),
      RealizableSurvivors survives →
      (∀ r₁ r₂ : Fin M, survives r₁ ↔ survives r₂) →
      ∀ r : Fin M, ¬ survives r) ∧
    (∀ (b : Fin 2) (criterion : ℝ → Prop), criterion 1 →
      ¬ RealizableSurvivors fun r : Fin M ↦
        criterion (fidelityAt (pointerFanOut M (pos_of_two_le hM2)) r (basisKet b))) := by
  have hM : 0 < M := pos_of_two_le hM2
  refine ⟨⟨gisinMassarCeiling_lt_one hM2,
      fun _ C _ hF ↦ gisin_massar_1toM_cloning_bound hM C hF⟩,
    fun r ψ hψ ↦ gisin_massar_optimal_attainment hM r ψ hψ,
    fun b r ↦ pointerFanOut_fidelity_basis hM r b,
    fun _ hz r ↦ pointerFanOut_fidelity_equator hM2 r hz,
    fun _ hid hsym ↦ symmetric_multi_copy_identity_paradox hM2 hid hsym,
    fun b criterion hc1 hid ↦ ?_⟩
  have hsym : ∀ r₁ r₂ : Fin M,
      criterion (fidelityAt (pointerFanOut M hM) r₁ (basisKet b)) ↔
      criterion (fidelityAt (pointerFanOut M hM) r₂ (basisKet b)) := by
    intro r₁ r₂
    rw [pointerFanOut_fidelity_basis hM r₁ b, pointerFanOut_fidelity_basis hM r₂ b]
  have hreject := symmetric_multi_copy_identity_paradox hM2 hid hsym ⟨0, hM⟩
  rw [pointerFanOut_fidelity_basis] at hreject
  exact hreject hc1

/-- Direct bridge to decohered Bell-probe amplification: for any `n : ℕ`
(giving `n + 2 ≥ 2` copies), the amplified Bell-probe record puts mass `1 / 2`
on each repeated pointer word independently of the relative sign `m : Bool`
(so no readout recovers `m`), matching the `1 / 2` equatorial fidelity of
`pointerFanOut (n + 2)`, while computational pointer states broadcast at exact
fidelity `1` yet remain blocked from symmetric numerical identity. -/
theorem decohered_pointer_record_split (n : ℕ) :
    (∀ (m : Bool) (w : PointerWord (n + 1)),
      recordMass (DDF.Physics.QuantumDecoherenceAndMeasurement.projector (bellKet m)) (n + 1) w =
        if w = repeatedBit (n + 1) false ∨ w = repeatedBit (n + 1) true then 1 / 2 else 0) ∧
    (¬ ∃ recover : (PointerWord (n + 1) → ℝ) → Bool,
      ∀ m, recover (recordMass
        (DDF.Physics.QuantumDecoherenceAndMeasurement.projector (bellKet m)) (n + 1)) = m) ∧
    (∀ (b : Fin 2) (r : Fin (n + 2)),
      fidelityAt (pointerFanOut (n + 2) (Nat.zero_lt_succ (n + 1))) r (basisKet b) = 1) ∧
    (∀ (r : Fin (n + 2)),
      fidelityAt (pointerFanOut (n + 2) (Nat.zero_lt_succ (n + 1))) r (equatorKet 1) = 1 / 2 ∧
      fidelityAt (pointerFanOut (n + 2) (Nat.zero_lt_succ (n + 1))) r (equatorKet (-1)) = 1 / 2) ∧
    (∀ (b : Fin 2),
      ¬ RealizableSurvivors fun r : Fin (n + 2) ↦
        fidelityAt (pointerFanOut (n + 2) (Nat.zero_lt_succ (n + 1))) r (basisKet b) = 1) := by
  have h2 : 2 ≤ n + 2 := by omega
  refine ⟨fun m ↦ (amplified_bell_records m (n + 1)).2,
    amplified_record_irreversible (n + 1),
    fun b r ↦ pointerFanOut_fidelity_basis (Nat.zero_lt_succ (n + 1)) r b,
    fun r ↦ ⟨pointerFanOut_fidelity_equator h2 r (z := 1) (by norm_num),
      pointerFanOut_fidelity_equator h2 r (z := -1) (by norm_num)⟩,
    fun b ↦ (pointer_fanout_perfect_broadcasting_vs_identity_paradox h2).2.2.2.2.2 b
      (fun x ↦ x = 1) rfl⟩

end

end DDF.FrontierDiscovery.GisinMassarCloningVsPointerBroadcasting
