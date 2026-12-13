/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.Foundations.BudgetedExclusionAndProtection
import DDF.Foundations.FiniteIncidenceComplex
import DDF.Foundations.ModalAndOntology
import DDF.Foundations.WeightedGraphLaplaciansAndFlows
import DDF.Foundations.WeightedSpectralAndBlockRayleigh
import DDF.Meta.KernelHygieneAndVacuityAudit
import DDF.Reality.TypedBridgeConstitution
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# All-orders elimination of all 2-run and 4-run threshold graphs for Kemeny's constant

Part of the Divine Design Framework (DDF) in **systems theology**.

## Problem, attribution, and exact scope

This module studies the Pineapple Conjecture for Kemeny's constant on connected
threshold graphs, formulated by **Jane Breen, Sooyeong Kim, Alexander Low Fung,
Amy Mann, Andrei A. Parfeni, and Giovanni Tedesco (2025, *Linear Algebra and its
Applications*, arXiv:2310.08552, Theorem 3.8 and Conjecture 3.13; see also
arXiv:2310.08552 v1 Proposition 3.15 / Conjecture 3.16)**.

- **Creation-code functional:** We define the exact Breen et al. Theorem 3.8
  creation-code functional `kemenyCode` recursively on binary creation codes
  `code : List Bool` and derive every family closed form from it (zero
  postulated family formulas).
- **General run-telescoping and universal sign separation:** For arbitrary
  creation codes of arbitrary order and arbitrary run count, we prove exact
  telescoping across any `0`-run and any `1`-run (via invariance of `z = idx + rem`
  and `w = 2 * pref - idx * (idx - 1)` across every `1`-run), and universal
  bit-sign separation: at every `1`-bit of every connected threshold graph,
  `w <= 0` and the step contribution is strictly negative (`<= -1 / z < 0`),
  while at every `0`-bit, `0 <= w <= V` and the step contribution is nonnegative.
- **Complete all-orders 2-run and 4-run elimination:** Using exact all-positive
  Horner polynomial certificates and an exact degree-4 Bernstein decomposition,
  we prove that EVERY non-star 2-run threshold graph `0^p 1^q` (`p >= 1, q >= 2`)
  and EVERY non-pineapple 4-run threshold graph `0^p 1^q 0^s 1^t`
  (`p, q, s, t >= 1`, `not (p = 1 and t = 1)`) is strictly dominated in
  `kemenyCode` by a pineapple graph of the exact same vertex order. This strictly
  subsumes all non-star complete split graphs `K_q ∨ K̄_p` (`0^p 1^q`, noting
  that non-threshold split graphs such as `P_4` lie outside threshold graphs),
  all one-missing-edge pineapple competitors `G_{r, b}` (`r >= 3, b >= 0`),
  all missing-`K_p` clique competitors (`p >= 2, t = 1`), and all multi-hub
  pineapples (`p = 1, t >= 2`).
- **Honest scope and open frontier:** The general identification of random-walk
  Kemeny's constant with `kemenyCode` is Breen et al. (2025) Theorem 3.8; here
  we additionally cross-check it by exact rational fundamental matrices
  `Z = (I - P + W)^(-1)` (`tr(Z) - 1 = kemenyCode`) on all four connected
  threshold graphs of order 4, by an explicit Walsh-Hadamard
  `OrthogonalModeBasis` for `K_4`, and by direct spectral decomposition of
  `I - P_(S_4)` for `S_4`. The remaining structural open problem is **Breen et al.
  Conjecture 3.13**: whether for every order `n >= 4`, some same-order pineapple
  maximizes Kemeny's constant over all connected threshold graphs, including
  codes with `>= 6` alternating runs. For arXiv:2310.08552 v1 Proposition 3.15
  and Conjecture 3.16 specifically, we certify at `n = 8` that the 6-run code
  `01010001` attains `137 / 20`, strictly exceeding arXiv v1's literal printed
  exponents (`887 / 130` for `pineappleCode 8 4` and `673 / 102` for
  `pineappleCode 8 5`), while `pineappleCode 8 3` (`01100001`) attains
  `139 / 20 > 137 / 20` (preserving Conjecture 3.13). Furthermore, we certify the
  34-vertex 6-run witness `0 1^20 0^10 1 0 1`, showing that the general
  rightmost-interior-zero flip-or-slide rule (`InteriorZeroAscent`) strictly
  decreases `kemenyCode` in both directions when interior `1`-runs are present.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination

open scoped BigOperators Matrix
open DDF.Foundations.BudgetedExclusionAndProtection (BudgetedEnvelope no_universal_escape)
open DDF.Foundations.FiniteIncidenceComplex (CellularSheaf)
open DDF.Foundations.ModalAndOntology (no_readout_of_fiber_split)
open DDF.Foundations.WeightedGraphLaplaciansAndFlows (WeightedGraph)
open DDF.Foundations.WeightedSpectralAndBlockRayleigh
  (l2Sq weightedDirichletN weightedSpectralGapN weightedSpectralGapN_mono
   lamMin2x2 sym2x2_rayleigh_exact OrthogonalModeBasis
   spectral_rayleigh_posDef_and_subspace_jump)
open DDF.Reality.TypedBridgeConstitution (ConstraintTransfer)

/-! ## Part I. Creation-code functional, general run-telescoping, and universal sign separation -/

/-- Exact total degree volume contribution `sum (2 * i)` over `true` bits starting
at index `idx`. -/
def codeVolumeFrom (idx : ℕ) : List Bool → ℕ
  | [] => 0
  | b :: rest => (if b then 2 * idx else 0) + codeVolumeFrom (idx + 1) rest

/-- Total degree volume `2 * |E|` of the threshold graph specified by `code`. -/
def codeVolume (code : List Bool) : ℕ :=
  codeVolumeFrom 1 code.tail

/-- Prefix index sum `sum i` over `true` bits starting at index `idx`. -/
def prefixSumFrom (idx : ℕ) : List Bool → ℕ
  | [] => 0
  | b :: rest => (if b then idx else 0) + prefixSumFrom (idx + 1) rest

/-- Single-bit step contribution in the Breen et al. (2025) Theorem 3.8
creation-code formula for Kemeny's constant. -/
def kemenyStep (V : ℚ) (idx rem pref : ℕ) (b : Bool) : ℚ :=
  if b then
    let w : ℚ := (2 * pref : ℚ) - (idx : ℚ) * ((idx : ℚ) - 1)
    let z : ℚ := (idx : ℚ) + (rem : ℚ)
    (w * (V - w)) / (V * z) * (1 / (idx : ℚ) - 1 / ((idx : ℚ) + 1)) - 1 / z
  else
    let w : ℚ := (2 * pref : ℚ)
    let z : ℚ := (rem : ℚ)
    (w * (V - w)) / (V * z) * (1 / (idx : ℚ) - 1 / ((idx : ℚ) + 1))

/-- Recursive accumulation of step terms over the tail of a creation code. -/
def kemenyLoop (V : ℚ) (idx rem pref : ℕ) : List Bool → ℚ
  | [] => 0
  | b :: rest =>
    kemenyStep V idx rem pref b +
      if b then kemenyLoop V (idx + 1) (rem - 1) (pref + idx) rest
      else kemenyLoop V (idx + 1) rem pref rest

/-- Breen et al. (2025, Theorem 3.8) creation-code Kemeny functional. On its
intended domain of connected threshold creation sequences `code` of length
`>= 2` starting with an initial isolated vertex `false` and ending with a
dominating vertex `true` (so every vertex has positive degree and
`0 < codeVolume code`), this equals the random-walk Kemeny's constant. -/
def kemenyCode (code : List Bool) : ℚ :=
  let cs := code.tail
  (cs.length : ℚ) + kemenyLoop (codeVolume code : ℚ) 1 (cs.count true) 0 cs

/-- A `0`-run adds no edges to the creation-code volume. -/
theorem codeVolumeFrom_replicate_false (idx L : ℕ) (rest : List Bool) :
    codeVolumeFrom idx (List.replicate L false ++ rest) = codeVolumeFrom (idx + L) rest := by
  induction L generalizing idx with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, codeVolumeFrom, ite_eq_right (by decide), zero_add, ih]
    congr 1
    omega

/-- A `1`-run of length `L` starting at index `idx` adds exactly `2 * L * idx + L * (L - 1)`
to the total degree volume. -/
theorem codeVolumeFrom_replicate_true (idx L : ℕ) (rest : List Bool) :
    codeVolumeFrom idx (List.replicate L true ++ rest) =
      2 * L * idx + L * (L - 1) + codeVolumeFrom (idx + L) rest := by
  induction L generalizing idx with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, codeVolumeFrom, ite_eq_left rfl, ih]
    have hidx : idx + 1 + k = idx + (k + 1) := by omega
    rw [hidx]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

/-- General `0`-run telescoping for arbitrary creation codes: across any run of
`L` consecutive `false` bits, both `rem` and `pref` stay constant and the
harmonic differences telescope identically. -/
theorem kemenyLoop_replicate_false (V : ℚ) (idx rem pref L : ℕ) (rest : List Bool) :
    kemenyLoop V idx rem pref (List.replicate L false ++ rest) =
      ((2 * pref : ℚ) * (V - 2 * pref)) / (V * rem) *
          (1 / (idx : ℚ) - 1 / ((idx + L : ℕ) : ℚ)) +
        kemenyLoop V (idx + L) rem pref rest := by
  induction L generalizing idx with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, kemenyLoop, ite_eq_right (by decide), ih]
    have hidx : idx + 1 + k = idx + (k + 1) := by omega
    rw [hidx]
    simp only [kemenyStep, Bool.false_eq_true, ↓reduceIte]
    push_cast
    ring

private theorem nat_pref_run_step (idx pref k : ℕ) :
    pref + idx + k * (idx + 1) + k * (k - 1) / 2 =
      pref + (k + 1) * idx + (k + 1) * k / 2 := by
  have h1 : 2 * (k * (k - 1) / 2) = k * (k - 1) :=
    Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one k)
  have h2 : 2 * ((k + 1) * k / 2) = (k + 1) * k := by
    have hd : 2 ∣ (k + 1) * ((k + 1) - 1) := Nat.two_dvd_mul_sub_one (k + 1)
    simpa only [Nat.add_sub_cancel] using Nat.mul_div_cancel' hd
  have h3 : k * (k - 1) + 2 * k = (k + 1) * k := by
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  have h4 : idx + k * (idx + 1) = (k + 1) * idx + k := by ring
  omega

/-- General `1`-run telescoping for arbitrary creation codes: across any run of
`L <= rem` consecutive `true` bits, both `z = idx + rem` and
`w = 2 * pref - idx * (idx - 1)` remain strictly invariant at every step, so
the entire `1`-run collapses into one closed expression. -/
theorem kemenyLoop_replicate_true (V : ℚ) (idx rem pref L : ℕ) (rest : List Bool)
    (hL : L ≤ rem) :
    let w : ℚ := (2 * pref : ℚ) - (idx : ℚ) * ((idx : ℚ) - 1)
    let z : ℚ := (idx : ℚ) + (rem : ℚ)
    kemenyLoop V idx rem pref (List.replicate L true ++ rest) =
      (w * (V - w)) / (V * z) * (1 / (idx : ℚ) - 1 / ((idx + L : ℕ) : ℚ)) -
        (L : ℚ) / z +
        kemenyLoop V (idx + L) (rem - L) (pref + L * idx + L * (L - 1) / 2) rest := by
  dsimp only
  induction L generalizing idx rem pref with
  | zero => simp
  | succ k ih =>
    have hk : k ≤ rem - 1 := by omega
    have hrem1 : 1 ≤ rem := by omega
    rw [List.replicate_succ, List.cons_append, kemenyLoop, ite_eq_left rfl, ih (idx + 1) (rem - 1) (pref + idx) hk]
    have hidx : idx + 1 + k = idx + (k + 1) := by omega
    have hremSub : rem - 1 - k = rem - (k + 1) := by omega
    have hpref : pref + idx + k * (idx + 1) + k * (k - 1) / 2 =
        pref + (k + 1) * idx + (k + 1) * k / 2 := nat_pref_run_step idx pref k
    have hsub1 : ((rem - 1 : ℕ) : ℚ) = (rem : ℚ) - 1 := Nat.cast_sub hrem1
    rw [hidx, hremSub, hpref]
    simp only [kemenyStep, ↓reduceIte, Nat.add_sub_cancel]
    push_cast
    rw [hsub1]
    have hwInv : (2 * ((pref : ℚ) + (idx : ℚ))) - ((idx : ℚ) + 1) * ((idx : ℚ) + 1 - 1) =
        2 * (pref : ℚ) - (idx : ℚ) * ((idx : ℚ) - 1) := by ring
    have hzInv : ((idx : ℚ) + 1) + ((rem : ℚ) - 1) = (idx : ℚ) + (rem : ℚ) := by ring
    rw [hwInv, hzInv]
    ring

private theorem two_mul_prefixSumFrom_le_and_eq (i : ℕ) (xs : List Bool) :
    2 * prefixSumFrom i xs ≤ 2 * xs.length * i + xs.length * (xs.length - 1) ∧
    (1 ≤ i →
      (2 * prefixSumFrom i xs = 2 * xs.length * i + xs.length * (xs.length - 1) ↔
        ∀ b ∈ xs, b = true)) := by
  induction xs generalizing i with
  | nil =>
    exact ⟨by simp [prefixSumFrom], fun _ => by simp [prefixSumFrom]⟩
  | cons b rest ih =>
    obtain ⟨hle, heq⟩ := ih (i + 1)
    have hmax : 2 * i + (2 * rest.length * (i + 1) + rest.length * (rest.length - 1)) =
        2 * (rest.length + 1) * i + (rest.length + 1) * rest.length := by
      cases hlen : rest.length with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        ring
    simp only [prefixSumFrom, List.length_cons, Nat.add_sub_cancel]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      refine ⟨by omega, fun hi => ?_⟩
      constructor
      · intro h
        omega
      · intro hall
        exact absurd (hall false List.mem_cons_self) (by decide)
    | true =>
      simp only [↓reduceIte]
      refine ⟨by omega, fun hi => ?_⟩
      have heq' := heq (by omega)
      constructor
      · intro h
        have hrest : ∀ c ∈ rest, c = true := heq'.mp (by omega)
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · rfl
        · exact hrest c hc'
      · intro hall
        have hrest : ∀ c ∈ rest, c = true := fun c hc => hall c (List.mem_cons_of_mem true hc)
        have hEqRest := heq'.mpr hrest
        omega

/-- Universal prefix bound: at any tail position `idx = xs.length + 1` of any
threshold creation code, `2 * pref <= idx * (idx - 1)`, with equality if and
only if every earlier tail bit in `xs` is `true`. -/
theorem kemeny_prefix_double_bound_and_eq_iff (xs : List Bool) :
    let idx := xs.length + 1
    let pref := prefixSumFrom 1 xs
    2 * pref ≤ idx * (idx - 1) ∧
    (2 * pref = idx * (idx - 1) ↔ ∀ b ∈ xs, b = true) := by
  obtain ⟨hle, heq⟩ := two_mul_prefixSumFrom_le_and_eq 1 xs
  have hmax : 2 * xs.length * 1 + xs.length * (xs.length - 1) = (xs.length + 1) * xs.length := by
    cases hlen : xs.length with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  dsimp only
  simp only [Nat.add_sub_cancel]
  rw [← hmax]
  exact ⟨hle, heq (Nat.le_refl 1)⟩

/-- Universal `w <= 0` law at every `1`-bit of every threshold creation code,
with `w = 0` if and only if every preceding tail bit is `true`. -/
theorem kemeny_one_bit_nonpositive_w (xs : List Bool) :
    let idx := xs.length + 1
    let pref := prefixSumFrom 1 xs
    let w : ℚ := (2 * pref : ℚ) - (idx : ℚ) * ((idx : ℚ) - 1)
    w ≤ 0 ∧ (w = 0 ↔ ∀ b ∈ xs, b = true) := by
  obtain ⟨hle, heq⟩ := kemeny_prefix_double_bound_and_eq_iff xs
  dsimp only
  have hcast : ((xs.length + 1 : ℕ) : ℚ) * (((xs.length + 1 : ℕ) : ℚ) - 1) =
      (((xs.length + 1) * xs.length : ℕ) : ℚ) := by
    push_cast
    ring
  have hcastL : (2 * (prefixSumFrom 1 xs : ℚ)) = ((2 * prefixSumFrom 1 xs : ℕ) : ℚ) := by
    push_cast
    ring
  rw [hcast, hcastL]
  simp only [Nat.add_sub_cancel] at hle heq
  constructor
  · have hleQ : ((2 * prefixSumFrom 1 xs : ℕ) : ℚ) ≤ (((xs.length + 1) * xs.length : ℕ) : ℚ) := by
      exact_mod_cast hle
    linarith
  · constructor
    · intro hw0
      have hEqQ : ((2 * prefixSumFrom 1 xs : ℕ) : ℚ) = (((xs.length + 1) * xs.length : ℕ) : ℚ) := by
        linarith
      exact heq.mp (by exact_mod_cast hEqQ)
    · intro hall
      have hEqN := heq.mpr hall
      have hEqQ : ((2 * prefixSumFrom 1 xs : ℕ) : ℚ) = (((xs.length + 1) * xs.length : ℕ) : ℚ) := by
        exact_mod_cast hEqN
      linarith

private theorem codeVolumeFrom_append (idx : ℕ) (xs ys : List Bool) :
    codeVolumeFrom idx (xs ++ ys) =
      2 * prefixSumFrom idx xs + codeVolumeFrom (idx + xs.length) ys := by
  induction xs generalizing idx with
  | nil => simp [prefixSumFrom]
  | cons b rest ih =>
    simp only [List.cons_append, codeVolumeFrom, prefixSumFrom, List.length_cons]
    rw [ih (idx + 1)]
    have hidx : idx + 1 + rest.length = idx + (rest.length + 1) := by omega
    rw [hidx]
    cases b with
    | false => simp
    | true => simp; ring

private theorem codeVolumeFrom_pos_of_count_true_pos (idx : ℕ) (hidx : 1 ≤ idx)
    (ys : List Bool) (hrem : 1 ≤ ys.count true) :
    0 < codeVolumeFrom idx ys := by
  induction ys generalizing idx with
  | nil => simp at hrem
  | cons b rest ih =>
    cases b with
    | true =>
      simp only [codeVolumeFrom, ↓reduceIte]
      omega
    | false =>
      simp only [List.count_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, add_zero] at hrem
      simp only [codeVolumeFrom, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact ih (idx + 1) (by omega) hrem

private theorem prefixSumFrom_pos_iff (idx : ℕ) (hidx : 1 ≤ idx) (xs : List Bool) :
    0 < prefixSumFrom idx xs ↔ ∃ b ∈ xs, b = true := by
  induction xs generalizing idx with
  | nil => simp [prefixSumFrom]
  | cons b rest ih =>
    cases b with
    | true =>
      simp only [prefixSumFrom, ↓reduceIte]
      exact ⟨fun _ => ⟨true, List.mem_cons_self, rfl⟩, fun _ => by omega⟩
    | false =>
      simp only [prefixSumFrom, Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [ih (idx + 1) (by omega)]
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact ⟨true, List.mem_cons_of_mem false hc, rfl⟩
      · rintro ⟨c, hc, rfl⟩
        rcases List.mem_cons.mp hc with h | hc'
        · exact absurd h (by decide)
        · exact ⟨true, hc', rfl⟩

/-- Universal bit-sign separation across every connected threshold graph of
arbitrary order and arbitrary run count:
- At every `1`-bit (`b = true`), `w <= 0` and the step term is strictly negative
  (`kemenyStep <= -1 / (idx + rem) < 0`).
- At every `0`-bit (`b = false`) followed by at least one `true` bit (`1 <= rem`),
  `0 <= 2 * pref < V` and `0 <= kemenyStep`, with strict positivity `0 < kemenyStep`
  if and only if at least one earlier tail bit is `true`. -/
theorem kemeny_bit_sign_separation (xs ys : List Bool) (b : Bool)
    (hrem : 1 ≤ (b :: ys).count true) :
    let cs := xs ++ b :: ys
    let V : ℚ := (codeVolume (false :: cs) : ℚ)
    let idx := xs.length + 1
    let rem := (b :: ys).count true
    let pref := prefixSumFrom 1 xs
    0 < V ∧
    (b = true →
      (2 * pref : ℚ) - (idx : ℚ) * ((idx : ℚ) - 1) ≤ 0 ∧
      kemenyStep V idx rem pref true ≤ -1 / ((idx : ℚ) + (rem : ℚ)) ∧
      kemenyStep V idx rem pref true < 0) ∧
    (b = false →
      0 ≤ (2 * pref : ℚ) ∧ (2 * pref : ℚ) < V ∧
      0 ≤ kemenyStep V idx rem pref false ∧
      (0 < kemenyStep V idx rem pref false ↔ ∃ c ∈ xs, c = true)) := by
  dsimp only
  have hvolSplit : codeVolume (false :: (xs ++ b :: ys)) =
      2 * prefixSumFrom 1 xs + codeVolumeFrom (xs.length + 1) (b :: ys) := by
    simp only [codeVolume, List.tail_cons, codeVolumeFrom_append, Nat.add_comm 1 xs.length]
  have htailPos : 0 < codeVolumeFrom (xs.length + 1) (b :: ys) :=
    codeVolumeFrom_pos_of_count_true_pos (xs.length + 1) (by omega) (b :: ys) hrem
  have hVpos : (0 : ℚ) < (codeVolume (false :: (xs ++ b :: ys)) : ℚ) := by
    rw [hvolSplit]
    have : 0 < 2 * prefixSumFrom 1 xs + codeVolumeFrom (xs.length + 1) (b :: ys) := by omega
    exact_mod_cast this
  have hidxPos : (0 : ℚ) < (xs.length + 1 : ℕ) := by positivity
  have hdiffPos : (0 : ℚ) < 1 / ((xs.length + 1 : ℕ) : ℚ) - 1 / (((xs.length + 1 : ℕ) : ℚ) + 1) := by
    have h1 : (0 : ℚ) < ((xs.length + 1 : ℕ) : ℚ) + 1 := by positivity
    rw [show 1 / ((xs.length + 1 : ℕ) : ℚ) - 1 / (((xs.length + 1 : ℕ) : ℚ) + 1) =
        1 / (((xs.length + 1 : ℕ) : ℚ) * (((xs.length + 1 : ℕ) : ℚ) + 1)) by
      field_simp [ne_of_gt hidxPos, ne_of_gt h1]; ring]
    positivity
  refine ⟨hVpos, ?_, ?_⟩
  · intro hb
    subst hb
    have hwLe := (kemeny_one_bit_nonpositive_w xs).1
    have hzPos : (0 : ℚ) < ((xs.length + 1 : ℕ) : ℚ) + ((List.count true (true :: ys) : ℕ) : ℚ) := by
      positivity
    have hVwPos : 0 < (codeVolume (false :: (xs ++ true :: ys)) : ℚ) -
        ((2 * (prefixSumFrom 1 xs : ℚ)) - ((xs.length + 1 : ℕ) : ℚ) * (((xs.length + 1 : ℕ) : ℚ) - 1)) := by
      linarith
    have hprodNonpos :
        (((2 * (prefixSumFrom 1 xs : ℚ)) - ((xs.length + 1 : ℕ) : ℚ) * (((xs.length + 1 : ℕ) : ℚ) - 1)) *
          ((codeVolume (false :: (xs ++ true :: ys)) : ℚ) -
            ((2 * (prefixSumFrom 1 xs : ℚ)) - ((xs.length + 1 : ℕ) : ℚ) * (((xs.length + 1 : ℕ) : ℚ) - 1)))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hwLe hVwPos.le
    have hfirstNonpos :
        (((2 * (prefixSumFrom 1 xs : ℚ)) - ((xs.length + 1 : ℕ) : ℚ) * (((xs.length + 1 : ℕ) : ℚ) - 1)) *
          ((codeVolume (false :: (xs ++ true :: ys)) : ℚ) -
            ((2 * (prefixSumFrom 1 xs : ℚ)) - ((xs.length + 1 : ℕ) : ℚ) * (((xs.length + 1 : ℕ) : ℚ) - 1)))) /
          ((codeVolume (false :: (xs ++ true :: ys)) : ℚ) *
            (((xs.length + 1 : ℕ) : ℚ) + ((List.count true (true :: ys) : ℕ) : ℚ))) *
          (1 / ((xs.length + 1 : ℕ) : ℚ) - 1 / (((xs.length + 1 : ℕ) : ℚ) + 1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hprodNonpos (by positivity)) hdiffPos.le
    have hstepLe : kemenyStep (codeVolume (false :: (xs ++ true :: ys)) : ℚ)
        (xs.length + 1) (List.count true (true :: ys)) (prefixSumFrom 1 xs) true ≤
        -1 / (((xs.length + 1 : ℕ) : ℚ) + ((List.count true (true :: ys) : ℕ) : ℚ)) := by
      simp only [kemenyStep, ↓reduceIte]
      rw [neg_div]
      linarith
    have hneg : -1 / (((xs.length + 1 : ℕ) : ℚ) + ((List.count true (true :: ys) : ℕ) : ℚ)) < 0 := by
      rw [neg_div]
      exact neg_lt_zero.mpr (by positivity)
    exact ⟨hwLe, hstepLe, lt_of_le_of_lt hstepLe hneg⟩
  · intro hb
    subst hb
    have hprefNonneg : (0 : ℚ) ≤ 2 * (prefixSumFrom 1 xs : ℚ) := by positivity
    have hprefLtV : 2 * (prefixSumFrom 1 xs : ℚ) < (codeVolume (false :: (xs ++ false :: ys)) : ℚ) := by
      rw [hvolSplit]
      push_cast
      have htailQ : (0 : ℚ) < (codeVolumeFrom (xs.length + 1) (false :: ys) : ℚ) := by
        exact_mod_cast htailPos
      linarith
    have hremPos : (0 : ℚ) < (List.count true (false :: ys) : ℚ) := by exact_mod_cast hrem
    have hdenomPos : (0 : ℚ) < (codeVolume (false :: (xs ++ false :: ys)) : ℚ) *
        (List.count true (false :: ys) : ℚ) := by positivity
    have hVwPos : (0 : ℚ) < (codeVolume (false :: (xs ++ false :: ys)) : ℚ) -
        2 * (prefixSumFrom 1 xs : ℚ) := sub_pos.mpr hprefLtV
    have hstepNonneg : 0 ≤ kemenyStep (codeVolume (false :: (xs ++ false :: ys)) : ℚ)
        (xs.length + 1) (List.count true (false :: ys)) (prefixSumFrom 1 xs) false := by
      simp only [kemenyStep, Bool.false_eq_true, ↓reduceIte]
      exact mul_nonneg (div_nonneg (mul_nonneg hprefNonneg hVwPos.le) hdenomPos.le) hdiffPos.le
    refine ⟨hprefNonneg, hprefLtV, hstepNonneg, ?_⟩
    rw [← prefixSumFrom_pos_iff 1 (Nat.le_refl 1) xs]
    simp only [kemenyStep, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro hpos
      by_contra hzero
      have hpref0 : prefixSumFrom 1 xs = 0 := by omega
      rw [hpref0] at hpos
      simp at hpos
    · intro hprefPos
      have hprefQ : (0 : ℚ) < 2 * (prefixSumFrom 1 xs : ℚ) := by
        have : (0 : ℚ) < (prefixSumFrom 1 xs : ℚ) := by exact_mod_cast hprefPos
        linarith
      exact mul_pos (div_pos (mul_pos hprefQ hVwPos) hdenomPos) hdiffPos

/-! ## Part II. Exact derived closed forms for 2-run, 4-run, star, and pineapple codes -/

/-- Two-run threshold creation code `0^p 1^q`: complete split graph `K_q ∨ K̄_p`
on `p + q` vertices (intended domain `1 <= p`, `1 <= q`). -/
def twoRunCode (p q : ℕ) : List Bool :=
  List.replicate p false ++ List.replicate q true

/-- Four-run threshold creation code `0^p 1^q 0^s 1^t` (intended domain
`1 <= p, q, s, t`). -/
def fourRunCode (p q s t : ℕ) : List Bool :=
  List.replicate p false ++ List.replicate q true ++ List.replicate s false ++ List.replicate t true

/-- Pineapple creation code on `n` vertices with parameter `r`. On its intended
domain `1 <= r < n`, `pineappleCode n r` has exact length `n`: `r = 1` is the
star `S_n = twoRunCode (n - 1) 1`, `2 <= r <= n - 2` is the proper pineapple
`fourRunCode 1 (r - 1) (n - 1 - r) 1` (clique `K_{r + 1}` with `n - 1 - r`
pendant leaves attached to the hub), and `r = n - 1` is `K_n`. -/
def pineappleCode (n r : ℕ) : List Bool :=
  [false] ++ List.replicate (r - 1) true ++ List.replicate (n - 1 - r) false ++ [true]

/-- At `r = 1`, `pineappleCode n 1` is the star `twoRunCode (n - 1) 1`. -/
theorem pineappleCode_eq_star (n : ℕ) (hn : 2 ≤ n) :
    pineappleCode n 1 = twoRunCode (n - 1) 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : 2 + m - 1 = m + 1 := by omega
  simp [pineappleCode, twoRunCode, h1, List.replicate_succ]

/-- For `2 <= r` and `r + 2 <= n`, `pineappleCode n r` is the 4-run code
`fourRunCode 1 (r - 1) (n - 1 - r) 1`. -/
theorem pineappleCode_eq_fourRun (n r : ℕ) :
    pineappleCode n r = fourRunCode 1 (r - 1) (n - 1 - r) 1 := by
  simp [pineappleCode, fourRunCode]

/-- Exact total degree volume of `twoRunCode p q`. -/
def twoRunVol (p q : ℚ) : ℚ := q * (2 * p + q - 1)

/-- Exact numerator of `kemenyCode (twoRunCode p q) - (p + q - 1)` over
`((p + q) * twoRunVol p q)`. -/
def twoRunNum (p q : ℚ) : ℚ :=
  -q * ((p - 1) * (p + q - 1) + twoRunVol p q)

/-- Exact total degree volume of `fourRunCode p q s t`. -/
def fourRunVol (p q s t : ℚ) : ℚ :=
  let n := p + q + s + t
  q * (2 * p + q - 1) + t * (2 * n - t - 1)

/-- Exact numerator of `kemenyCode (fourRunCode p q s t) - (p + q + s + t - 1)`
over `((p + q + s + t) * (p + q) * fourRunDen p q s t)`. -/
def fourRunNum (p q s t : ℚ) : ℚ :=
  let n := p + q + s + t
  let Eq := q * (2 * p + q - 1)
  let V := Eq + t * (2 * n - t - 1)
  let num2 := n * q * (-(p - 1) * (V + p * (p - 1)) - V * (p + q))
  let num34 := n * Eq * (2 * n - t - 1) * s +
    (p + q) * t * ((V - n * (n - 1)) * (n - 1) - V * (p + q + s))
  num2 * (p + q + s) + num34 * (p + q + t)

/-- Exact denominator factor `V * (p + q + s) * (p + q + t)` for 4-run codes. -/
def fourRunDen (p q s t : ℚ) : ℚ :=
  fourRunVol p q s t * (p + q + s) * (p + q + t)

private theorem cast_nat_mul_sub_one_div_two (m : ℕ) :
    ((m * (m - 1) / 2 : ℕ) : ℚ) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
  rw [Nat.cast_div (Nat.two_dvd_mul_sub_one m) (by norm_num : (2 : ℚ) ≠ 0)]
  cases m with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    push_cast
    ring

private theorem cast_nat_two_mul_add_mul_sub_one (a b : ℕ) :
    ((2 * b * a + b * (b - 1) : ℕ) : ℚ) = (b : ℚ) * (2 * (a : ℚ) + (b : ℚ) - 1) := by
  cases b with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    push_cast
    ring

/-- Exact closed form for every 2-run threshold graph `0^p 1^q`, derived
directly from `kemenyCode` by run telescoping. -/
theorem kemenyCode_twoRun_exact (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    kemenyCode (twoRunCode p q) =
      ((p : ℚ) + (q : ℚ) - 1) + twoRunNum p q / (((p : ℚ) + (q : ℚ)) * twoRunVol p q) := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le hp
  have hpQ : (0 : ℚ) < ((1 + p' : ℕ) : ℚ) := by positivity
  have hqQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
  have htail : (twoRunCode (1 + p') q).tail = List.replicate p' false ++ List.replicate q true := by
    simp [twoRunCode, Nat.add_comm 1 p', List.replicate_succ]
  have hvolN : codeVolume (twoRunCode (1 + p') q) = 2 * q * (1 + p') + q * (q - 1) := by
    rw [codeVolume, htail, codeVolumeFrom_replicate_false]
    simpa [codeVolumeFrom] using codeVolumeFrom_replicate_true (1 + p') q []
  have hvolQ : (codeVolume (twoRunCode (1 + p') q) : ℚ) = twoRunVol (1 + p' : ℕ) q := by
    rw [hvolN, cast_nat_two_mul_add_mul_sub_one, twoRunVol]
  have hlenQ : ((twoRunCode (1 + p') q).tail.length : ℚ) = ((1 + p' : ℕ) : ℚ) + (q : ℚ) - 1 := by
    rw [htail, List.length_append, List.length_replicate, List.length_replicate]
    push_cast
    ring
  have hcnt : (twoRunCode (1 + p') q).tail.count true = q := by
    rw [htail, List.count_append, List.count_replicate, List.count_replicate]
    simp
  rw [kemenyCode, hlenQ, hcnt, hvolQ]
  rw [htail, kemenyLoop_replicate_false]
  have hloop2 : kemenyLoop (twoRunVol (1 + p' : ℕ) q) (1 + p') q 0 (List.replicate q true) =
      ((0 - ((1 + p' : ℕ) : ℚ) * (((1 + p' : ℕ) : ℚ) - 1)) *
        (twoRunVol (1 + p' : ℕ) q - (0 - ((1 + p' : ℕ) : ℚ) * (((1 + p' : ℕ) : ℚ) - 1)))) /
        (twoRunVol (1 + p' : ℕ) q * (((1 + p' : ℕ) : ℚ) + (q : ℚ))) *
        (1 / ((1 + p' : ℕ) : ℚ) - 1 / (((1 + p' + q : ℕ) : ℚ))) -
        (q : ℚ) / (((1 + p' : ℕ) : ℚ) + (q : ℚ)) := by
    have h := kemenyLoop_replicate_true (twoRunVol (1 + p' : ℕ) q) (1 + p') q 0 q [] (Nat.le_refl q)
    simpa [kemenyLoop] using h
  rw [hloop2]
  have hVpos : (0 : ℚ) < twoRunVol (1 + p' : ℕ) q := by
    unfold twoRunVol
    have : (0 : ℚ) < 2 * ((1 + p' : ℕ) : ℚ) + (q : ℚ) - 1 := by
      have : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
      linarith
    positivity
  have hnPos : (0 : ℚ) < ((1 + p' : ℕ) : ℚ) + (q : ℚ) := by positivity
  set pQ : ℚ := ((1 + p' : ℕ) : ℚ)
  set qQ : ℚ := (q : ℚ)
  set VQ : ℚ := twoRunVol pQ qQ
  have hsum : ((1 + p' + q : ℕ) : ℚ) = pQ + qQ := by
    dsimp only [pQ, qQ]
    push_cast
    ring
  rw [hsum]
  field_simp [ne_of_gt hpQ, ne_of_gt hVpos, ne_of_gt hnPos]
  dsimp only [VQ]
  unfold twoRunNum twoRunVol
  ring

/-- Exact closed form for the star graph `S_n = twoRunCode (n - 1) 1`:
`kemenyCode (twoRunCode (n - 1) 1) = n - 3 / 2` for every `n >= 2`. -/
theorem kemenyCode_star_exact (n : ℕ) (hn : 2 ≤ n) :
    kemenyCode (twoRunCode (n - 1) 1) = (n : ℚ) - 3 / 2 := by
  have hp : 1 ≤ n - 1 := by omega
  rw [kemenyCode_twoRun_exact (n - 1) 1 hp (Nat.le_refl 1)]
  have hsub : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := Nat.cast_sub (by omega)
  rw [hsub]
  have hnQ : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have h1 : (n : ℚ) ≠ 0 := by linarith
  have h2 : (n : ℚ) - 1 ≠ 0 := by linarith
  unfold twoRunNum twoRunVol
  field_simp [h1, h2]
  ring

/-- Exact closed form for every 4-run threshold graph `0^p 1^q 0^s 1^t`, derived
directly from `kemenyCode` by alternating `0`-run and `1`-run telescoping. -/
theorem kemenyCode_fourRun_exact (p q s t : ℕ)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    kemenyCode (fourRunCode p q s t) =
      ((p : ℚ) + (q : ℚ) + (s : ℚ) + (t : ℚ) - 1) +
        fourRunNum p q s t /
          (((p : ℚ) + (q : ℚ) + (s : ℚ) + (t : ℚ)) * ((p : ℚ) + (q : ℚ)) *
            fourRunDen p q s t) := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le hp
  have hpQ : (0 : ℚ) < ((1 + p' : ℕ) : ℚ) := by positivity
  have hqQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
  have hsQ : (0 : ℚ) < (s : ℚ) := by exact_mod_cast hs
  have htQ : (0 : ℚ) < (t : ℚ) := by exact_mod_cast ht
  have htail : (fourRunCode (1 + p') q s t).tail =
      List.replicate p' false ++ (List.replicate q true ++ (List.replicate s false ++ List.replicate t true)) := by
    simp [fourRunCode, Nat.add_comm 1 p', List.replicate_succ, List.append_assoc]
  have hvolN : codeVolume (fourRunCode (1 + p') q s t) =
      (2 * q * (1 + p') + q * (q - 1)) +
        (2 * t * (1 + p' + q + s) + t * (t - 1)) := by
    rw [codeVolume, htail, codeVolumeFrom_replicate_false, codeVolumeFrom_replicate_true,
      codeVolumeFrom_replicate_false]
    simpa [codeVolumeFrom] using codeVolumeFrom_replicate_true (1 + p' + q + s) t []
  have hvolQ : (codeVolume (fourRunCode (1 + p') q s t) : ℚ) =
      fourRunVol (1 + p' : ℕ) q s t := by
    rw [hvolN, Nat.cast_add, cast_nat_two_mul_add_mul_sub_one, cast_nat_two_mul_add_mul_sub_one]
    unfold fourRunVol
    push_cast
    ring
  have hlenQ : ((fourRunCode (1 + p') q s t).tail.length : ℚ) =
      ((1 + p' : ℕ) : ℚ) + (q : ℚ) + (s : ℚ) + (t : ℚ) - 1 := by
    rw [htail]
    simp only [List.length_append, List.length_replicate]
    push_cast
    ring
  have hcnt : (fourRunCode (1 + p') q s t).tail.count true = q + t := by
    rw [htail]
    simp only [List.count_append, List.count_replicate, beq_self_eq_true,
      show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    omega
  rw [kemenyCode, hlenQ, hcnt, hvolQ]
  rw [htail, kemenyLoop_replicate_false]
  rw [kemenyLoop_replicate_true _ (1 + p') (q + t) 0 q _ (by omega)]
  have hremqt : q + t - q = t := by omega
  rw [hremqt, kemenyLoop_replicate_false]
  have hloop4 := kemenyLoop_replicate_true (fourRunVol (1 + p' : ℕ) q s t)
      (1 + p' + q + s) t (0 + q * (1 + p') + q * (q - 1) / 2) t [] (Nat.le_refl t)
  simp only [List.append_nil, kemenyLoop, add_zero] at hloop4
  rw [hloop4]
  have hprefCast : ((0 + q * (1 + p') + q * (q - 1) / 2 : ℕ) : ℚ) =
      (q : ℚ) * ((1 + p' : ℕ) : ℚ) + (q : ℚ) * ((q : ℚ) - 1) / 2 := by
    rw [zero_add, Nat.cast_add, Nat.cast_mul, cast_nat_mul_sub_one_div_two]
  rw [hprefCast]
  have hVpos : (0 : ℚ) < fourRunVol (1 + p' : ℕ) q s t := by
    unfold fourRunVol
    have h1 : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    have h2 : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
    have hEq : (0 : ℚ) < (q : ℚ) * (2 * ((1 + p' : ℕ) : ℚ) + (q : ℚ) - 1) := by nlinarith
    have hEt : (0 : ℚ) < (t : ℚ) * (2 * (((1 + p' : ℕ) : ℚ) + (q : ℚ) + (s : ℚ) + (t : ℚ)) - (t : ℚ) - 1) := by
      nlinarith
    linarith
  have hpqPos : (0 : ℚ) < ((1 + p' : ℕ) : ℚ) + (q : ℚ) := by positivity
  have hpqtPos : (0 : ℚ) < ((1 + p' : ℕ) : ℚ) + (q : ℚ) + (t : ℚ) := by positivity
  have hpqsPos : (0 : ℚ) < ((1 + p' : ℕ) : ℚ) + (q : ℚ) + (s : ℚ) := by positivity
  have hnPos : (0 : ℚ) < ((1 + p' : ℕ) : ℚ) + (q : ℚ) + (s : ℚ) + (t : ℚ) := by positivity
  set pQ : ℚ := ((1 + p' : ℕ) : ℚ)
  set qQ : ℚ := (q : ℚ)
  set sQ : ℚ := (s : ℚ)
  set tQ : ℚ := (t : ℚ)
  set VQ : ℚ := fourRunVol pQ qQ sQ tQ
  have hcastSum :
      (((1 + p' + q : ℕ) : ℚ) = pQ + qQ) ∧
      (((1 + p' + q + s : ℕ) : ℚ) = pQ + qQ + sQ) ∧
      (((1 + p' + q + s + t : ℕ) : ℚ) = pQ + qQ + sQ + tQ) ∧
      (((q + t : ℕ) : ℚ) = qQ + tQ) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (dsimp only [pQ, qQ, sQ, tQ]; push_cast; ring)
  rw [hcastSum.1, hcastSum.2.1, hcastSum.2.2.1, hcastSum.2.2.2]
  have hdenEq : fourRunDen pQ qQ sQ tQ = VQ * (pQ + qQ + sQ) * (pQ + qQ + tQ) := rfl
  rw [hdenEq]
  have h1 : pQ + (qQ + tQ) = pQ + qQ + tQ := by ring
  have h2 : pQ + qQ + sQ + tQ ≠ 0 := ne_of_gt hnPos
  have h3 : pQ + qQ ≠ 0 := ne_of_gt hpqPos
  have h4 : pQ + qQ + sQ ≠ 0 := ne_of_gt hpqsPos
  have h5 : pQ + qQ + tQ ≠ 0 := ne_of_gt hpqtPos
  have h6 : pQ ≠ 0 := ne_of_gt hpQ
  have h7 : tQ ≠ 0 := ne_of_gt htQ
  have h8 : VQ ≠ 0 := ne_of_gt hVpos
  rw [h1]
  field_simp [h2, h3, h4, h5, h6, h7, h8]
  dsimp only [VQ]
  unfold fourRunNum fourRunVol
  ring

/-! ## Part III. Complete all-orders elimination of all 2-run and 4-run threshold graphs -/

/-- Every 2-run code `0^p 1^2` (`p >= 1`) is strictly dominated by the star
`0^(p + 1) 1` of the same order, with exact closed-form positive gap
`3 * p / (2 * (p + 2) * (2 * p + 1))`. -/
theorem kemenyCode_twoRun_q2_dominated_by_star (p : ℕ) (hp : 1 ≤ p) :
    kemenyCode (twoRunCode (p + 1) 1) - kemenyCode (twoRunCode p 2) =
      3 * (p : ℚ) / (2 * ((p : ℚ) + 2) * (2 * (p : ℚ) + 1)) ∧
    kemenyCode (twoRunCode p 2) < kemenyCode (twoRunCode (p + 1) 1) := by
  have hpQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have hstar : kemenyCode (twoRunCode (p + 1) 1) = ((p + 2 : ℕ) : ℚ) - 3 / 2 := by
    simpa [Nat.add_sub_cancel] using kemenyCode_star_exact (p + 2) (by omega)
  rw [hstar, kemenyCode_twoRun_exact p 2 hp (by omega)]
  have hgap :
      (((p + 2 : ℕ) : ℚ) - 3 / 2) -
        (((p : ℚ) + (2 : ℕ) - 1) + twoRunNum p 2 / (((p : ℚ) + (2 : ℕ)) * twoRunVol p 2)) =
      3 * (p : ℚ) / (2 * ((p : ℚ) + 2) * (2 * (p : ℚ) + 1)) := by
    have hvol : twoRunVol (p : ℚ) 2 = 2 * (2 * (p : ℚ) + 1) := by unfold twoRunVol; ring
    have hnum : twoRunNum (p : ℚ) 2 = -2 * (((p : ℚ) - 1) * ((p : ℚ) + 1) + 2 * (2 * (p : ℚ) + 1)) := by
      unfold twoRunNum; rw [hvol]; ring
    rw [Nat.cast_ofNat, hvol, hnum]
    push_cast
    have h1 : (p : ℚ) + 2 ≠ 0 := by linarith
    have h2 : 2 * (p : ℚ) + 1 ≠ 0 := by linarith
    field_simp [h1, h2]
    ring
  refine ⟨hgap, ?_⟩
  have hpos : (0 : ℚ) < 3 * (p : ℚ) / (2 * ((p : ℚ) + 2) * (2 * (p : ℚ) + 1)) := by positivity
  linarith

private def twoRunCertPoly (P Q : ℚ) : ℚ :=
  (((((((11) * Q + 47) * Q + 42) * P + (((40) * Q + 296) * Q + 688) * Q + 480) * P + ((((57) * Q + 604) * Q + 2314) * Q + 3759) * Q + 2142) * P + (((((40) * Q + 553) * Q + 2972) * Q + 7737) * Q + 9706) * Q + 4656) * P + ((((((14) * Q + 238) * Q + 1646) * Q + 5922) * Q + 11672) * Q + 11924) * Q + 4920) * P + (((((((2) * Q + 40) * Q + 336) * Q + 1536) * Q + 4126) * Q + 6512) * Q + 5592) * Q + 2016

private theorem twoRun_diff_poly_eq (P Q : ℚ) :
    let p := P + 1
    let q := Q + 3
    let n := p + q
    fourRunNum p (q - 2) 1 1 * twoRunVol p q -
      twoRunNum p q * (p + q - 2) * (p + q - 1) * (n - 1) * fourRunVol p (q - 2) 1 1 =
      twoRunCertPoly P Q := by
  dsimp only
  unfold fourRunNum fourRunVol twoRunNum twoRunVol twoRunCertPoly
  ring

/-- Every 2-run threshold graph `0^p 1^q` with `p >= 1` and `q >= 3` is strictly
dominated by the 4-run code `0^p 1^(q - 2) 0 1` of the exact same order. -/
theorem kemenyCode_twoRun_ge3_dominated_by_fourRun (p q : ℕ) (hp : 1 ≤ p) (hq : 3 ≤ q) :
    kemenyCode (twoRunCode p q) < kemenyCode (fourRunCode p (q - 2) 1 1) := by
  obtain ⟨P, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨Q, rfl⟩ := Nat.exists_eq_add_of_le hq
  have hqSub : 3 + Q - 2 = 1 + Q := by omega
  rw [hqSub, kemenyCode_twoRun_exact (1 + P) (3 + Q) (by omega) (by omega),
    kemenyCode_fourRun_exact (1 + P) (1 + Q) 1 1 (by omega) (by omega) (by omega) (by omega)]
  set Pq : ℚ := (P : ℚ)
  set Qq : ℚ := (Q : ℚ)
  have hP0 : 0 ≤ Pq := by positivity
  have hQ0 : 0 ≤ Qq := by positivity
  have hpCast : ((1 + P : ℕ) : ℚ) = Pq + 1 := by push_cast; ring
  have hqCast : ((3 + Q : ℕ) : ℚ) = Qq + 3 := by push_cast; ring
  have hqSubCast : ((1 + Q : ℕ) : ℚ) = (Qq + 3) - 2 := by push_cast; ring
  rw [hpCast, hqCast, hqSubCast]
  simp only [Nat.cast_one]
  have hV0 : 0 < twoRunVol (Pq + 1) (Qq + 3) := by
    unfold twoRunVol; nlinarith
  have hV1 : 0 < fourRunVol (Pq + 1) (Qq + 3 - 2) 1 1 := by
    unfold fourRunVol
    have : 2 * (Pq + 1) + (Qq + 3 - 2) - 1 = 2 * Pq + Qq + 2 := by ring
    have : 2 * (Pq + 1 + (Qq + 3 - 2) + 1 + 1) - 1 - 1 = 2 * Pq + 2 * Qq + 6 := by ring
    nlinarith
  have hden0 : 0 < (Pq + 1 + (Qq + 3)) * twoRunVol (Pq + 1) (Qq + 3) := by positivity
  have hden1 : 0 < (Pq + 1 + (Qq + 3 - 2) + 1 + 1) * (Pq + 1 + (Qq + 3 - 2)) *
      fourRunDen (Pq + 1) (Qq + 3 - 2) 1 1 := by
    unfold fourRunDen
    have h1 : 0 < Pq + 1 + (Qq + 3 - 2) := by linarith
    have h2 : 0 < Pq + 1 + (Qq + 3 - 2) + 1 := by linarith
    have h3 : 0 < Pq + 1 + (Qq + 3 - 2) + 1 + 1 := by linarith
    positivity
  have hcertPos : 0 < twoRunCertPoly Pq Qq := by
    unfold twoRunCertPoly
    positivity
  have hnumPos : 0 < fourRunNum (Pq + 1) (Qq + 3 - 2) 1 1 * twoRunVol (Pq + 1) (Qq + 3) -
      twoRunNum (Pq + 1) (Qq + 3) * (Pq + 1 + (Qq + 3) - 2) * (Pq + 1 + (Qq + 3) - 1) *
        (Pq + 1 + (Qq + 3) - 1) * fourRunVol (Pq + 1) (Qq + 3 - 2) 1 1 := by
    simpa only [twoRun_diff_poly_eq Pq Qq] using hcertPos
  have hbase : Pq + 1 + (Qq + 3) - 1 = Pq + 1 + (Qq + 3 - 2) + 1 + 1 - 1 := by ring
  rw [← hbase]
  suffices hfrac :
      twoRunNum (Pq + 1) (Qq + 3) / ((Pq + 1 + (Qq + 3)) * twoRunVol (Pq + 1) (Qq + 3)) <
        fourRunNum (Pq + 1) (Qq + 3 - 2) 1 1 /
          ((Pq + 1 + (Qq + 3 - 2) + 1 + 1) * (Pq + 1 + (Qq + 3 - 2)) *
            fourRunDen (Pq + 1) (Qq + 3 - 2) 1 1) by
    linarith
  rw [div_lt_div_iff₀ hden0 hden1]
  have hfac :
      fourRunNum (Pq + 1) (Qq + 3 - 2) 1 1 * ((Pq + 1 + (Qq + 3)) * twoRunVol (Pq + 1) (Qq + 3)) -
        twoRunNum (Pq + 1) (Qq + 3) *
          ((Pq + 1 + (Qq + 3 - 2) + 1 + 1) * (Pq + 1 + (Qq + 3 - 2)) *
            fourRunDen (Pq + 1) (Qq + 3 - 2) 1 1) =
      (Pq + 1 + (Qq + 3)) *
        (fourRunNum (Pq + 1) (Qq + 3 - 2) 1 1 * twoRunVol (Pq + 1) (Qq + 3) -
          twoRunNum (Pq + 1) (Qq + 3) * (Pq + 1 + (Qq + 3) - 2) * (Pq + 1 + (Qq + 3) - 1) *
            (Pq + 1 + (Qq + 3) - 1) * fourRunVol (Pq + 1) (Qq + 3 - 2) 1 1) := by
    unfold fourRunDen
    ring
  have hpos : 0 < (Pq + 1 + (Qq + 3)) *
      (fourRunNum (Pq + 1) (Qq + 3 - 2) 1 1 * twoRunVol (Pq + 1) (Qq + 3) -
        twoRunNum (Pq + 1) (Qq + 3) * (Pq + 1 + (Qq + 3) - 2) * (Pq + 1 + (Qq + 3) - 1) *
          (Pq + 1 + (Qq + 3) - 1) * fourRunVol (Pq + 1) (Qq + 3 - 2) 1 1) :=
    mul_pos (by positivity) hnumPos
  linarith

/-! ### Exact `S`-slice decomposition of the 4-run `t`-reduction certificate -/

private def tRedA0 (T P Q : ℚ) : ℚ := ((((((-1) * P + (-2) * Q - 6) * P + ((-1) * Q - 6) * Q - 8) * T + (((-4) * P + (-12) * Q - 40) * P + ((-12) * Q - 80) * Q - 128) * P + (((-4) * Q - 40) * Q - 128) * Q - 128) * T + ((((-4) * P + (-20) * Q - 62) * P + ((-34) * Q - 212) * Q - 335) * P + (((-24) * Q - 226) * Q - 714) * Q - 754) * P + ((((-6) * Q - 76) * Q - 363) * Q - 770) * Q - 600) * T + (((((-1) * P + (-10) * Q - 27) * P + ((-29) * Q - 156) * Q - 230) * P + (((-36) * Q - 293) * Q - 846) * Q - 874) * P + ((((-20) * Q - 220) * Q - 952) * Q - 1940) * Q - 1548) * P + (((((-4) * Q - 56) * Q - 328) * Q - 1010) * Q - 1612) * Q - 1040) * T + ((((((-1) * Q - 2) * P + ((-6) * Q - 21) * Q - 28) * P + (((-13) * Q - 76) * Q - 150) * Q - 152) * P + ((((-13) * Q - 111) * Q - 331) * Q - 496) * Q - 418) * P + (((((-6) * Q - 68) * Q - 286) * Q - 614) * Q - 836) * Q - 620) * P + ((((((-1) * Q - 14) * Q - 77) * Q - 230) * Q - 458) * Q - 620) * Q - 400
private def tRedA1 (T P Q : ℚ) : ℚ := (((((-1) * P + (-1) * Q - 2) * T + ((-7) * P + (-14) * Q - 42) * P + ((-7) * Q - 42) * Q - 56) * T + (((-9) * P + (-31) * Q - 97) * P + ((-33) * Q - 204) * Q - 317) * P + (((-11) * Q - 103) * Q - 321) * Q - 318) * T + ((((-3) * P + (-15) * Q - 53) * P + ((-27) * Q - 174) * Q - 305) * P + (((-20) * Q - 186) * Q - 632) * Q - 724) * P + ((((-5) * Q - 63) * Q - 321) * Q - 732) * Q - 604) * T + (((((2) * Q - 1) * P + ((4) * Q + 29) * Q - 4) * P + (((2) * Q + 56) * Q + 144) * Q - 9) * P + (((34) * Q + 193) * Q + 218) * Q - 80) * P + ((((8) * Q + 63) * Q + 129) * Q) * Q - 140
private def tRedA2 (T P Q : ℚ) : ℚ := ((((-3) * P + (-3) * Q - 6) * T + ((-6) * P + (-12) * Q - 37) * P + ((-6) * Q - 37) * Q - 50) * T + (((-3) * P + (-7) * Q - 32) * P + ((-6) * Q - 59) * Q - 111) * P + (((-2) * Q - 29) * Q - 109) * Q - 118) * T + ((((7) * Q + 4) * P + ((16) * Q + 66) * Q + 31) * P + (((12) * Q + 91) * Q + 160) * Q + 45) * P + ((((3) * Q + 31) * Q + 91) * Q + 81) * Q - 2
private def tRedA3 (T P Q : ℚ) : ℚ := (((-1) * P + (-1) * Q - 2) * T + ((-1) * P + (-2) * Q - 6) * P + ((-1) * Q - 6) * Q - 8) * T + (((4) * Q + 3) * P + ((6) * Q + 16) * Q + 7) * P + (((2) * Q + 9) * Q + 11) * Q + 2

private def tRedB0 (T P Q : ℚ) : ℚ := ((((1) * P + (1) * Q + 3) * T + ((3) * P + (6) * Q + 22) * P + ((3) * Q + 22) * Q + 39) * T + (((2) * P + (8) * Q + 29) * P + ((9) * Q + 65) * Q + 121) * P + (((3) * Q + 33) * Q + 124) * Q + 156) * T + ((((2) * Q + 6) * P + ((5) * Q + 33) * Q + 58) * P + (((4) * Q + 41) * Q + 147) * Q + 184) * P + ((((1) * Q + 14) * Q + 77) * Q + 196) * Q + 192
private def tRedB1 (T P Q : ℚ) : ℚ := (((1) * T + (5) * P + (5) * Q + 19) * T + ((4) * P + (10) * Q + 41) * P + ((5) * Q + 42) * Q + 88) * T + (((2) * Q + 10) * P + ((3) * Q + 29) * Q + 68) * P + (((1) * Q + 15) * Q + 72) * Q + 112
private def tRedB2 (T P Q : ℚ) : ℚ := ((2) * T + (2) * P + (2) * Q + 12) * T + (4) * P + (4) * Q + 16

private def tRedC0 (T P Q : ℚ) : ℚ := ((((((-1) * P + (-2) * Q - 5) * P + ((-1) * Q - 5) * Q - 6) * T + (((-4) * P + (-12) * Q - 37) * P + ((-12) * Q - 74) * Q - 109) * P + (((-4) * Q - 37) * Q - 109) * Q - 102) * T + ((((-4) * P + (-20) * Q - 65) * P + ((-34) * Q - 217) * Q - 349) * P + (((-24) * Q - 229) * Q - 732) * Q - 770) * P + ((((-6) * Q - 77) * Q - 371) * Q - 782) * Q - 600) * T + (((((-1) * P + (-10) * Q - 32) * P + ((-29) * Q - 181) * Q - 298) * P + (((-36) * Q - 334) * Q - 1077) * Q - 1191) * P + ((((-20) * Q - 248) * Q - 1194) * Q - 2615) * Q - 2162) * P + (((((-4) * Q - 63) * Q - 409) * Q - 1352) * Q - 2240) * Q - 1464) * T + ((((((-1) * Q - 3) * P + ((-6) * Q - 33) * Q - 55) * P + (((-13) * Q - 109) * Q - 333) * Q - 381) * P + ((((-13) * Q - 149) * Q - 671) * Q - 1450) * Q - 1259) * P + (((((-6) * Q - 88) * Q - 532) * Q - 1699) * Q - 2865) * Q - 1998) * P + ((((((-1) * Q - 18) * Q - 139) * Q - 600) * Q - 1522) * Q - 2112) * Q - 1224
private def tRedC1 (T P Q : ℚ) : ℚ := (((((-1) * P + (-1) * Q - 2) * T + ((-7) * P + (-14) * Q - 40) * P + ((-7) * Q - 40) * Q - 52) * T + (((-9) * P + (-31) * Q - 106) * P + ((-33) * Q - 222) * Q - 360) * P + (((-11) * Q - 112) * Q - 364) * Q - 368) * T + ((((-3) * P + (-15) * Q - 65) * P + ((-27) * Q - 222) * Q - 435) * P + (((-20) * Q - 240) * Q - 922) * Q - 1124) * P + ((((-5) * Q - 81) * Q - 469) * Q - 1144) * Q - 980) * T + (((((2) * Q - 4) * P + ((4) * Q) * Q - 68) * P + (((2) * Q - 3) * Q - 167) * Q - 398) * P + (((-10) * Q - 178) * Q - 768) * Q - 952) * P + ((((-3) * Q - 63) * Q - 390) * Q - 948) * Q - 792
private def tRedC2 (T P Q : ℚ) : ℚ := ((((-3) * P + (-3) * Q - 6) * T + ((-6) * P + (-12) * Q - 43) * P + ((-6) * Q - 43) * Q - 62) * T + (((-3) * P + (-7) * Q - 41) * P + ((-6) * Q - 77) * Q - 170) * P + (((-2) * Q - 38) * Q - 168) * Q - 200) * T + ((((7) * Q + 1) * P + ((16) * Q + 47) * Q - 13) * P + (((12) * Q + 67) * Q + 47) * Q - 106) * P + ((((3) * Q + 23) * Q + 32) * Q - 80) * Q - 152
private def tRedC3 (T P Q : ℚ) : ℚ := (((-1) * P + (-1) * Q - 2) * T + ((-1) * P + (-2) * Q - 8) * P + ((-1) * Q - 8) * Q - 12) * T + (((4) * Q + 2) * P + ((6) * Q + 14) * Q) * P + (((2) * Q + 8) * Q + 4) * Q - 8

private def tRedD0 (T P Q : ℚ) : ℚ := ((((1) * P + (1) * Q + 4) * T + ((3) * P + (6) * Q + 24) * P + ((3) * Q + 24) * Q + 48) * T + (((2) * P + (8) * Q + 27) * P + ((9) * Q + 63) * Q + 113) * P + (((3) * Q + 32) * Q + 117) * Q + 148) * T + ((((2) * Q + 4) * P + ((5) * Q + 27) * Q + 38) * P + (((4) * Q + 35) * Q + 107) * Q + 118) * P + ((((1) * Q + 12) * Q + 57) * Q + 130) * Q + 120
private def tRedD1 (T P Q : ℚ) : ℚ := (((1) * T + (5) * P + (5) * Q + 20) * T + ((4) * P + (10) * Q + 35) * P + ((5) * Q + 36) * Q + 69) * T + (((2) * Q + 6) * P + ((3) * Q + 19) * Q + 36) * P + (((1) * Q + 10) * Q + 39) * Q + 54
private def tRedD2 (T P Q : ℚ) : ℚ := ((2) * T + (2) * P + (2) * Q + 8) * T + (2) * P + (2) * Q + 6

private def tRedSlice0 (T P Q : ℚ) : ℚ := (((((((((2) * P + (8) * Q + 24) * P + ((12) * Q + 72) * Q + 106) * P + (((8) * Q + 72) * Q + 212) * Q + 204) * P + ((((2) * Q + 24) * Q + 106) * Q + 204) * Q + 144) * T + (((((7) * P + (41) * Q + 122) * P + ((91) * Q + 545) * Q + 815) * P + (((97) * Q + 876) * Q + 2628) * Q + 2620) * P + ((((50) * Q + 605) * Q + 2733) * Q + 5462) * Q + 4068) * P + (((((10) * Q + 152) * Q + 920) * Q + 2770) * Q + 4140) * Q + 2448) * T + ((((((8) * P + (73) * Q + 201) * P + ((231) * Q + 1349) * Q + 1932) * P + (((355) * Q + 3206) * Q + 9502) * Q + 9291) * P + ((((289) * Q + 3543) * Q + 16064) * Q + 32044) * Q + 23836) * P + (((((120) * Q + 1859) * Q + 11376) * Q + 34475) * Q + 51906) * Q + 31140) * P + ((((((20) * Q + 374) * Q + 2882) * Q + 11746) * Q + 26774) * Q + 32412) * Q + 16272) * T + (((((((3) * P + (54) * Q + 126) * P + ((249) * Q + 1394) * Q + 1804) * P + (((533) * Q + 4788) * Q + 13796) * Q + 12640) * P + ((((620) * Q + 7683) * Q + 34820) * Q + 68198) * Q + 48663) * P + (((((405) * Q + 6398) * Q + 39668) * Q + 120478) * Q + 179298) * Q + 104888) * P + ((((((140) * Q + 2685) * Q + 21118) * Q + 87118) * Q + 198935) * Q + 238966) * Q + 118412) * P + (((((((20) * Q + 450) * Q + 4278) * Q + 22270) * Q + 68636) * Q + 125534) * Q + 126548) * Q + 54384) * T + ((((((((14) * Q + 23) * P + ((108) * Q + 572) * Q + 624) * P + (((331) * Q + 2947) * Q + 8190) * Q + 6760) * P + ((((535) * Q + 6685) * Q + 30240) * Q + 57824) * Q + 38486) * P + (((((499) * Q + 8023) * Q + 50386) * Q + 153476) * Q + 224798) * Q + 125289) * P + ((((((271) * Q + 5323) * Q + 42770) * Q + 179268) * Q + 411668) * Q + 489048) * Q + 234034) * P + (((((((80) * Q + 1853) * Q + 18110) * Q + 96572) * Q + 302710) * Q + 556681) * Q + 555690) * Q + 232512) * P + ((((((((10) * Q + 266) * Q + 3052) * Q + 19692) * Q + 78026) * Q + 194266) * Q + 296936) * Q + 255240) * Q + 94752) * T + (((((((((11) * Q + 55) * Q + 50) * P + (((62) * Q + 542) * Q + 1448) * Q + 1064) * P + ((((148) * Q + 1850) * Q + 8302) * Q + 15456) * Q + 9504) * P + (((((194) * Q + 3156) * Q + 19960) * Q + 60740) * Q + 87438) * Q + 46084) * P + ((((((151) * Q + 3025) * Q + 24711) * Q + 104821) * Q + 241761) * Q + 284245) * Q + 130646) * P + (((((((70) * Q + 1664) * Q + 16652) * Q + 90642) * Q + 288734) * Q + 535464) * Q + 531546) * Q + 215820) * P + ((((((((18) * Q + 494) * Q + 5839) * Q + 38731) * Q + 157311) * Q + 399487) * Q + 617340) * Q + 528812) * Q + 191552) * P + (((((((((2) * Q + 62) * Q + 842) * Q + 6562) * Q + 32284) * Q + 103792) * Q + 217664) * Q + 286712) * Q + 215120) * Q + 70080
private def tRedSlice1 (T P Q : ℚ) : ℚ := ((((((((6) * P + (18) * Q + 52) * P + ((18) * Q + 104) * Q + 146) * P + (((6) * Q + 52) * Q + 146) * Q + 132) * T + ((((24) * P + (108) * Q + 326) * P + ((174) * Q + 1050) * Q + 1580) * P + (((120) * Q + 1089) * Q + 3277) * Q + 3254) * P + ((((30) * Q + 365) * Q + 1655) * Q + 3296) * Q + 2412) * T + (((((30) * P + (220) * Q + 620) * P + ((542) * Q + 3183) * Q + 4653) * P + (((608) * Q + 5477) * Q + 16334) * Q + 16239) * P + ((((320) * Q + 3896) * Q + 17659) * Q + 35467) * Q + 26692) * P + (((((64) * Q + 982) * Q + 5992) * Q + 18232) * Q + 27674) * Q + 16692) * T + ((((((12) * P + (195) * Q + 447) * P + ((735) * Q + 4076) * Q + 5267) * P + (((1221) * Q + 10879) * Q + 31134) * Q + 28650) * P + ((((1029) * Q + 12647) * Q + 56781) * Q + 110601) * Q + 79404) * P + (((((432) * Q + 6759) * Q + 41414) * Q + 124490) * Q + 184491) * Q + 108602) * P + ((((((72) * Q + 1362) * Q + 10542) * Q + 42855) * Q + 96959) * Q + 116372) * Q + 58052) * T + (((((((74) * Q + 110) * P + ((442) * Q + 2303) * Q + 2407) * P + (((1048) * Q + 9293) * Q + 25462) * Q + 20555) * P + ((((1276) * Q + 15936) * Q + 71499) * Q + 134800) * Q + 88483) * P + (((((848) * Q + 13632) * Q + 85014) * Q + 255653) * Q + 368692) * Q + 203255) * P + ((((((294) * Q + 5762) * Q + 45896) * Q + 189608) * Q + 427611) * Q + 499161) * Q + 236446) * P + (((((((42) * Q + 966) * Q + 9312) * Q + 48688) * Q + 149074) * Q + 267782) * Q + 262424) * Q + 108840) * T + ((((((((8) * Q + 8) * P + ((86) * Q + 426) * Q + 364) * P + (((301) * Q + 2640) * Q + 6973) * Q + 4958) * P + ((((517) * Q + 6497) * Q + 29037) * Q + 53363) * Q + 32094) * P + (((((495) * Q + 8094) * Q + 51036) * Q + 153814) * Q + 218031) * Q + 112802) * P + ((((((271) * Q + 5448) * Q + 44313) * Q + 186047) * Q + 422568) * Q + 487439) * Q + 219906) * P + (((((((80) * Q + 1902) * Q + 18890) * Q + 101461) * Q + 317378) * Q + 575729) * Q + 558012) * Q + 221892) * P + ((((((((10) * Q + 273) * Q + 3185) * Q + 20729) * Q + 82189) * Q + 202886) * Q + 304032) * Q + 252824) * Q + 89456
private def tRedSlice2 (T P Q : ℚ) : ℚ := (((((((6) * P + (12) * Q + 32) * P + ((6) * Q + 32) * Q + 40) * T + (((30) * P + (96) * Q + 292) * P + ((99) * Q + 599) * Q + 889) * P + (((33) * Q + 301) * Q + 895) * Q + 850) * T + ((((42) * P + (233) * Q + 679) * P + ((413) * Q + 2446) * Q + 3671) * P + (((296) * Q + 2663) * Q + 8023) * Q + 8100) * P + ((((74) * Q + 898) * Q + 4104) * Q + 8346) * Q + 6276) * T + (((((18) * P + (263) * Q + 587) * P + ((775) * Q + 4195) * Q + 5397) * P + (((930) * Q + 8080) * Q + 22678) * Q + 20924) * P + ((((500) * Q + 5978) * Q + 26158) * Q + 50195) * Q + 36185) * P + (((((100) * Q + 1512) * Q + 8975) * Q + 26413) * Q + 38939) * Q + 23034) * T + ((((((154) * Q + 208) * P + ((706) * Q + 3549) * Q + 3521) * P + (((1253) * Q + 10817) * Q + 28603) * Q + 22298) * P + ((((1081) * Q + 13167) * Q + 57152) * Q + 103813) * Q + 66223) * P + (((((456) * Q + 7131) * Q + 42926) * Q + 123947) * Q + 171805) * Q + 92226) * P + ((((((76) * Q + 1438) * Q + 10968) * Q + 43158) * Q + 92768) * Q + 104204) * Q + 48264) * T + (((((((32) * Q + 32) * P + ((216) * Q + 1040) * Q + 860) * P + (((545) * Q + 4650) * Q + 11927) * Q + 8218) * P + ((((685) * Q + 8361) * Q + 36270) * Q + 64568) * Q + 37672) * P + (((((462) * Q + 7313) * Q + 44631) * Q + 129971) * Q + 177673) * Q + 89010) * P + ((((((161) * Q + 3117) * Q + 24418) * Q + 98590) * Q + 214806) * Q + 237440) * Q + 103284) * P + (((((((23) * Q + 523) * Q + 4966) * Q + 25445) * Q + 75681) * Q + 130266) * Q + 120120) * Q + 45888
private def tRedSlice3 (T P Q : ℚ) : ℚ := ((((((2) * P + (2) * Q + 4) * T + ((16) * P + (32) * Q + 94) * P + ((16) * Q + 94) * Q + 124) * T + (((26) * P + (98) * Q + 302) * P + ((108) * Q + 654) * Q + 1010) * P + (((36) * Q + 332) * Q + 1030) * Q + 1020) * T + ((((12) * P + (157) * Q + 337) * P + ((337) * Q + 1720) * Q + 2195) * P + (((256) * Q + 2083) * Q + 5589) * Q + 5152) * P + ((((64) * Q + 710) * Q + 2950) * Q + 5586) * Q + 4028) * T + (((((158) * Q + 194) * P + ((542) * Q + 2549) * Q + 2365) * P + (((680) * Q + 5507) * Q + 13536) * Q + 9957) * P + ((((370) * Q + 4212) * Q + 16913) * Q + 28371) * Q + 17090) * P + (((((74) * Q + 1068) * Q + 5872) * Q + 15470) * Q + 19896) * Q + 10168) * T + ((((((48) * Q + 48) * P + ((238) * Q + 1106) * Q + 892) * P + (((443) * Q + 3620) * Q + 8899) * Q + 5926) * P + ((((393) * Q + 4565) * Q + 18851) * Q + 31869) * Q + 17814) * P + (((((168) * Q + 2513) * Q + 14498) * Q + 39761) * Q + 51016) * Q + 24212) * P + ((((((28) * Q + 508) * Q + 3724) * Q + 13992) * Q + 28220) * Q + 28952) * Q + 11840
private def tRedSlice4 (T P Q : ℚ) : ℚ := (((((3) * P + (3) * Q + 6) * T + ((6) * P + (12) * Q + 42) * P + ((6) * Q + 42) * Q + 60) * T + (((3) * P + (35) * Q + 71) * P + ((48) * Q + 207) * Q + 261) * P + (((16) * Q + 110) * Q + 287) * Q + 262) * T + ((((80) * Q + 89) * P + ((194) * Q + 803) * Q + 675) * P + (((152) * Q + 1076) * Q + 2269) * Q + 1486) * P + ((((38) * Q + 370) * Q + 1252) * Q + 1820) * Q + 984) * T + (((((32) * Q + 32) * P + ((117) * Q + 521) * Q + 410) * P + (((153) * Q + 1184) * Q + 2733) * Q + 1738) * P + ((((85) * Q + 927) * Q + 3556) * Q + 5508) * Q + 2860) * P + (((((17) * Q + 236) * Q + 1245) * Q + 3070) * Q + 3544) * Q + 1536
private def tRedSlice5 (T P Q : ℚ) : ℚ := ((((16) * Q + 16) * P + ((24) * Q + 72) * Q + 48) * P + (((8) * Q + 40) * Q + 64) * Q + 32) * T + ((((8) * Q + 8) * P + ((20) * Q + 84) * Q + 64) * P + (((16) * Q + 116) * Q + 236) * Q + 136) * P + ((((4) * Q + 40) * Q + 132) * Q + 176) * Q + 80

private theorem tRed_N1_decomp (P Q S T : ℚ) :
    fourRunNum (P + 1) (Q + 1) (S + 2) (T + 1) =
      tRedA0 T P Q + tRedA1 T P Q * S + tRedA2 T P Q * S ^ 2 + tRedA3 T P Q * S ^ 3 := by
  unfold fourRunNum tRedA0 tRedA1 tRedA2 tRedA3
  ring

private theorem tRed_D0_decomp (P Q S T : ℚ) :
    fourRunDen (P + 1) (Q + 1) (S + 1) (T + 2) =
      tRedB0 T P Q + tRedB1 T P Q * S + tRedB2 T P Q * S ^ 2 := by
  unfold fourRunDen fourRunVol tRedB0 tRedB1 tRedB2
  ring

private theorem tRed_N0_decomp (P Q S T : ℚ) :
    fourRunNum (P + 1) (Q + 1) (S + 1) (T + 2) =
      tRedC0 T P Q + tRedC1 T P Q * S + tRedC2 T P Q * S ^ 2 + tRedC3 T P Q * S ^ 3 := by
  unfold fourRunNum tRedC0 tRedC1 tRedC2 tRedC3
  ring

private theorem tRed_D1_decomp (P Q S T : ℚ) :
    fourRunDen (P + 1) (Q + 1) (S + 2) (T + 1) =
      tRedD0 T P Q + tRedD1 T P Q * S + tRedD2 T P Q * S ^ 2 := by
  unfold fourRunDen fourRunVol tRedD0 tRedD1 tRedD2
  ring

private theorem tRed_slice0_eq (T P Q : ℚ) :
    tRedA0 T P Q * tRedB0 T P Q - tRedC0 T P Q * tRedD0 T P Q = tRedSlice0 T P Q := by
  unfold tRedA0 tRedB0 tRedC0 tRedD0 tRedSlice0
  ring

private theorem tRed_slice1_eq (T P Q : ℚ) :
    (tRedA0 T P Q * tRedB1 T P Q + tRedA1 T P Q * tRedB0 T P Q) -
      (tRedC0 T P Q * tRedD1 T P Q + tRedC1 T P Q * tRedD0 T P Q) = tRedSlice1 T P Q := by
  unfold tRedA0 tRedA1 tRedB0 tRedB1 tRedC0 tRedC1 tRedD0 tRedD1 tRedSlice1
  ring

private theorem tRed_slice2_eq (T P Q : ℚ) :
    (tRedA0 T P Q * tRedB2 T P Q + tRedA1 T P Q * tRedB1 T P Q + tRedA2 T P Q * tRedB0 T P Q) -
      (tRedC0 T P Q * tRedD2 T P Q + tRedC1 T P Q * tRedD1 T P Q + tRedC2 T P Q * tRedD0 T P Q) =
      tRedSlice2 T P Q := by
  unfold tRedA0 tRedA1 tRedA2 tRedB0 tRedB1 tRedB2 tRedC0 tRedC1 tRedC2 tRedD0 tRedD1 tRedD2 tRedSlice2
  ring

private theorem tRed_slice3_eq (T P Q : ℚ) :
    (tRedA1 T P Q * tRedB2 T P Q + tRedA2 T P Q * tRedB1 T P Q + tRedA3 T P Q * tRedB0 T P Q) -
      (tRedC1 T P Q * tRedD2 T P Q + tRedC2 T P Q * tRedD1 T P Q + tRedC3 T P Q * tRedD0 T P Q) =
      tRedSlice3 T P Q := by
  unfold tRedA1 tRedA2 tRedA3 tRedB0 tRedB1 tRedB2 tRedC1 tRedC2 tRedC3 tRedD0 tRedD1 tRedD2 tRedSlice3
  ring

private theorem tRed_slice4_eq (T P Q : ℚ) :
    (tRedA2 T P Q * tRedB2 T P Q + tRedA3 T P Q * tRedB1 T P Q) -
      (tRedC2 T P Q * tRedD2 T P Q + tRedC3 T P Q * tRedD1 T P Q) = tRedSlice4 T P Q := by
  unfold tRedA2 tRedA3 tRedB1 tRedB2 tRedC2 tRedC3 tRedD1 tRedD2 tRedSlice4
  ring

private theorem tRed_slice5_eq (T P Q : ℚ) :
    tRedA3 T P Q * tRedB2 T P Q - tRedC3 T P Q * tRedD2 T P Q = tRedSlice5 T P Q := by
  unfold tRedA3 tRedB2 tRedC3 tRedD2 tRedSlice5
  ring

private theorem tRed_diff_poly_pos {P Q S T : ℚ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hS : 0 ≤ S) (hT : 0 ≤ T) :
    0 < fourRunNum (P + 1) (Q + 1) (S + 2) (T + 1) * fourRunDen (P + 1) (Q + 1) (S + 1) (T + 2) -
        fourRunNum (P + 1) (Q + 1) (S + 1) (T + 2) * fourRunDen (P + 1) (Q + 1) (S + 2) (T + 1) := by
  rw [tRed_N1_decomp, tRed_D0_decomp, tRed_N0_decomp, tRed_D1_decomp]
  have hexp :
      (tRedA0 T P Q + tRedA1 T P Q * S + tRedA2 T P Q * S ^ 2 + tRedA3 T P Q * S ^ 3) *
        (tRedB0 T P Q + tRedB1 T P Q * S + tRedB2 T P Q * S ^ 2) -
      (tRedC0 T P Q + tRedC1 T P Q * S + tRedC2 T P Q * S ^ 2 + tRedC3 T P Q * S ^ 3) *
        (tRedD0 T P Q + tRedD1 T P Q * S + tRedD2 T P Q * S ^ 2) =
      (tRedA0 T P Q * tRedB0 T P Q - tRedC0 T P Q * tRedD0 T P Q) +
      ((tRedA0 T P Q * tRedB1 T P Q + tRedA1 T P Q * tRedB0 T P Q) -
        (tRedC0 T P Q * tRedD1 T P Q + tRedC1 T P Q * tRedD0 T P Q)) * S +
      ((tRedA0 T P Q * tRedB2 T P Q + tRedA1 T P Q * tRedB1 T P Q + tRedA2 T P Q * tRedB0 T P Q) -
        (tRedC0 T P Q * tRedD2 T P Q + tRedC1 T P Q * tRedD1 T P Q + tRedC2 T P Q * tRedD0 T P Q)) * S ^ 2 +
      ((tRedA1 T P Q * tRedB2 T P Q + tRedA2 T P Q * tRedB1 T P Q + tRedA3 T P Q * tRedB0 T P Q) -
        (tRedC1 T P Q * tRedD2 T P Q + tRedC2 T P Q * tRedD1 T P Q + tRedC3 T P Q * tRedD0 T P Q)) * S ^ 3 +
      ((tRedA2 T P Q * tRedB2 T P Q + tRedA3 T P Q * tRedB1 T P Q) -
        (tRedC2 T P Q * tRedD2 T P Q + tRedC3 T P Q * tRedD1 T P Q)) * S ^ 4 +
      (tRedA3 T P Q * tRedB2 T P Q - tRedC3 T P Q * tRedD2 T P Q) * S ^ 5 := by
    ring
  rw [hexp, tRed_slice0_eq, tRed_slice1_eq, tRed_slice2_eq, tRed_slice3_eq, tRed_slice4_eq, tRed_slice5_eq]
  have hs0 : 0 < tRedSlice0 T P Q := by unfold tRedSlice0; positivity
  have hs1 : 0 < tRedSlice1 T P Q := by unfold tRedSlice1; positivity
  have hs2 : 0 < tRedSlice2 T P Q := by unfold tRedSlice2; positivity
  have hs3 : 0 < tRedSlice3 T P Q := by unfold tRedSlice3; positivity
  have hs4 : 0 < tRedSlice4 T P Q := by unfold tRedSlice4; positivity
  have hs5 : 0 < tRedSlice5 T P Q := by unfold tRedSlice5; positivity
  positivity

/-- All-orders 4-run `t`-reduction: whenever `t >= 2`, converting the first bit
of the final `1`-run into a `0` strictly increases `kemenyCode`. -/
theorem kemenyCode_fourRun_t_reduction (p q s t : ℕ)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : 1 ≤ s) (ht : 2 ≤ t) :
    kemenyCode (fourRunCode p q s t) < kemenyCode (fourRunCode p q (s + 1) (t - 1)) := by
  obtain ⟨P, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨Q, rfl⟩ := Nat.exists_eq_add_of_le hq
  obtain ⟨S, rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le ht
  have htSub : 2 + T - 1 = 1 + T := by omega
  rw [htSub,
    kemenyCode_fourRun_exact (1 + P) (1 + Q) (1 + S) (2 + T) (by omega) (by omega) (by omega) (by omega),
    kemenyCode_fourRun_exact (1 + P) (1 + Q) (1 + S + 1) (1 + T) (by omega) (by omega) (by omega) (by omega)]
  set Pq : ℚ := (P : ℚ)
  set Qq : ℚ := (Q : ℚ)
  set Sq : ℚ := (S : ℚ)
  set Tq : ℚ := (T : ℚ)
  have hP0 : 0 ≤ Pq := by positivity
  have hQ0 : 0 ≤ Qq := by positivity
  have hS0 : 0 ≤ Sq := by positivity
  have hT0 : 0 ≤ Tq := by positivity
  have hcast :
      ((1 + P : ℕ) : ℚ) = Pq + 1 ∧ ((1 + Q : ℕ) : ℚ) = Qq + 1 ∧
      ((1 + S : ℕ) : ℚ) = Sq + 1 ∧ ((1 + S + 1 : ℕ) : ℚ) = Sq + 2 ∧
      ((2 + T : ℕ) : ℚ) = Tq + 2 ∧ ((1 + T : ℕ) : ℚ) = Tq + 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (push_cast; ring)
  rw [hcast.1, hcast.2.1, hcast.2.2.1, hcast.2.2.2.1, hcast.2.2.2.2.1, hcast.2.2.2.2.2]
  have hsameBase : Pq + 1 + (Qq + 1) + (Sq + 1) + (Tq + 2) - 1 =
      Pq + 1 + (Qq + 1) + (Sq + 2) + (Tq + 1) - 1 := by ring
  have hsameN : Pq + 1 + (Qq + 1) + (Sq + 1) + (Tq + 2) =
      Pq + 1 + (Qq + 1) + (Sq + 2) + (Tq + 1) := by ring
  rw [← hsameBase, ← hsameN]
  suffices hfrac :
      fourRunNum (Pq + 1) (Qq + 1) (Sq + 1) (Tq + 2) /
        ((Pq + 1 + (Qq + 1) + (Sq + 1) + (Tq + 2)) * (Pq + 1 + (Qq + 1)) *
          fourRunDen (Pq + 1) (Qq + 1) (Sq + 1) (Tq + 2)) <
      fourRunNum (Pq + 1) (Qq + 1) (Sq + 2) (Tq + 1) /
        ((Pq + 1 + (Qq + 1) + (Sq + 1) + (Tq + 2)) * (Pq + 1 + (Qq + 1)) *
          fourRunDen (Pq + 1) (Qq + 1) (Sq + 2) (Tq + 1)) by
    linarith
  have hD0pos : 0 < fourRunDen (Pq + 1) (Qq + 1) (Sq + 1) (Tq + 2) := by
    unfold fourRunDen fourRunVol
    have h1 : 0 < 2 * (Pq + 1) + (Qq + 1) - 1 := by linarith
    have h2 : 0 < 2 * (Pq + 1 + (Qq + 1) + (Sq + 1) + (Tq + 2)) - (Tq + 2) - 1 := by linarith
    positivity
  have hD1pos : 0 < fourRunDen (Pq + 1) (Qq + 1) (Sq + 2) (Tq + 1) := by
    unfold fourRunDen fourRunVol
    have h1 : 0 < 2 * (Pq + 1) + (Qq + 1) - 1 := by linarith
    have h2 : 0 < 2 * (Pq + 1 + (Qq + 1) + (Sq + 2) + (Tq + 1)) - (Tq + 1) - 1 := by linarith
    positivity
  have hCpos : 0 < (Pq + 1 + (Qq + 1) + (Sq + 1) + (Tq + 2)) * (Pq + 1 + (Qq + 1)) := by positivity
  rw [div_lt_div_iff₀ (mul_pos hCpos hD0pos) (mul_pos hCpos hD1pos)]
  have hnum := tRed_diff_poly_pos hP0 hQ0 hS0 hT0
  have hfac :
      fourRunNum (Pq + 1) (Qq + 1) (Sq + 2) (Tq + 1) *
        ((Pq + 1 + (Qq + 1) + (Sq + 1) + (Tq + 2)) * (Pq + 1 + (Qq + 1)) *
          fourRunDen (Pq + 1) (Qq + 1) (Sq + 1) (Tq + 2)) -
      fourRunNum (Pq + 1) (Qq + 1) (Sq + 1) (Tq + 2) *
        ((Pq + 1 + (Qq + 1) + (Sq + 1) + (Tq + 2)) * (Pq + 1 + (Qq + 1)) *
          fourRunDen (Pq + 1) (Qq + 1) (Sq + 2) (Tq + 1)) =
      ((Pq + 1 + (Qq + 1) + (Sq + 1) + (Tq + 2)) * (Pq + 1 + (Qq + 1))) *
        (fourRunNum (Pq + 1) (Qq + 1) (Sq + 2) (Tq + 1) * fourRunDen (Pq + 1) (Qq + 1) (Sq + 1) (Tq + 2) -
          fourRunNum (Pq + 1) (Qq + 1) (Sq + 1) (Tq + 2) * fourRunDen (Pq + 1) (Qq + 1) (Sq + 2) (Tq + 1)) := by
    ring
  have hpos := mul_pos hCpos hnum
  linarith

/-! ### Exact large-`s` certificates (odd and even `q`) for 4-run `p`-reduction -/

private def largeSOddPoly (D P K : ℚ) : ℚ :=
  ((((((8) * P + (16) * K + 32) * P + (16) * K + 24) * D + ((((64) * K + 56) * P + ((192) * K + 564) * K + 356) * P + (((128) * K + 776) * K + 1352) * K + 696) * P + (((128) * K + 584) * K + 852) * K + 396) * D + ((((((192) * K + 336) * K + 144) * P + (((768) * K + 2940) * K + 3414) * K + 1234) * P + ((((960) * K + 6080) * K + 13320) * K + 12020) * K + 3796) * P + (((((384) * K + 3856) * K + 13808) * K + 22656) * K + 17246) * K + 4902) * P + (((((384) * K + 2896) * K + 8496) * K + 12084) * K + 8304) * K + 2196) * D + ((((((((256) * K + 672) * K + 576) * K + 160) * P + ((((1280) * K + 6016) * K + 9912) * K + 6864) * K + 1688) * P + (((((2304) * K + 16144) * K + 42608) * K + 52992) * K + 31078) * K + 6854) * P + ((((((1792) * K + 17424) * K + 66400) * K + 127372) * K + 129784) * K + 66460) * K + 13280) * P + (((((((512) * K + 7136) * K + 38432) * K + 106472) * K + 165752) * K + 145548) * K + 66638) * K + 12178) * P + (((((((512) * K + 5344) * K + 23312) * K + 54936) * K + 75228) * K + 59516) * K + 24968) * K + 4224) * D + ((((((((((128) * K + 448) * K + 576) * K + 320) * K + 64) * P + (((((768) * K + 4272) * K + 9016) * K + 9064) * K + 4328) * K + 776) * P + ((((((1792) * K + 13920) * K + 42848) * K + 66832) * K + 55548) * K + 23144) * K + 3708) * P + (((((((2048) * K + 20848) * K + 86696) * K + 190692) * K + 238806) * K + 169108) * K + 61838) * K + 8740) * P + ((((((((1152) * K + 15040) * K + 81344) * K + 238672) * K + 415112) * K + 436088) * K + 267276) * K + 85376) * K + 10292) * P + (((((((((256) * K + 4544) * K + 32448) * K + 125424) * K + 292056) * K + 425416) * K + 385218) * K + 205488) * K + 56162) * K + 5268) * P + (((((((((256) * K + 3392) * K + 19456) * K + 63136) * K + 126928) * K + 162292) * K + 129672) * K + 60260) * K + 13488) * K + 720

private def largeSEvenPoly (D P K : ℚ) : ℚ :=
  ((((((8) * P + (16) * K + 40) * P + (16) * K + 32) * D + ((((64) * K + 88) * P + ((192) * K + 756) * K + 686) * P + (((128) * K + 968) * K + 2224) * K + 1582) * P + (((128) * K + 776) * K + 1532) * K + 984) * D + ((((((192) * K + 528) * K + 360) * P + (((768) * K + 4092) * K + 6930) * K + 3772) * P + ((((960) * K + 8000) * K + 23880) * K + 30380) * K + 13956) * P + (((((384) * K + 4816) * K + 22480) * K + 49632) * K + 52306) * K + 21168) * P + (((((384) * K + 3856) * K + 15248) * K + 29652) * K + 28328) * K + 10624) * D + ((((((((256) * K + 1056) * K + 1440) * K + 648) * P + ((((1280) * K + 8576) * K + 20856) * K + 21928) * K + 8430) * P + (((((2304) * K + 21904) * K + 80656) * K + 144000) * K + 124818) * K + 42048) * P + ((((((1792) * K + 22800) * K + 116680) * K + 308212) * K + 443902) * K + 330754) * K + 99600) * P + (((((((512) * K + 8928) * K + 62528) * K + 231552) * K + 493736) * K + 608950) * K + 403140) * K + 110574) * P + (((((((512) * K + 7136) * K + 42032) * K + 135496) * K + 257860) * K + 289248) * K + 176716) * K + 45240) * D + ((((((((((128) * K + 704) * K + 1440) * K + 1296) * K + 432) * P + (((((768) * K + 6192) * K + 19480) * K + 29956) * K + 22530) * K + 6624) * P + ((((((1792) * K + 19296) * K + 84368) * K + 191808) * K + 239148) * K + 154926) * K + 40662) * P + (((((((2048) * K + 28016) * K + 159992) * K + 494572) * K + 893530) * K + 942614) * K + 536622) * K + 126756) * P + ((((((((1152) * K + 19648) * K + 142048) * K + 569728) * K + 1387672) * K + 2101268) * K + 1929050) * K + 978828) * K + 209106) * P + (((((((((256) * K + 5696) * K + 52928) * K + 273488) * K + 872504) * K + 1788744) * K + 2359018) * K + 1927448) * K + 881898) * K + 170820) * P + (((((((((256) * K + 4544) * K + 35328) * K + 157664) * K + 444240) * K + 817340) * K + 978248) * K + 730380) * K + 306000) * K + 54000

private theorem largeS_odd_poly_eq (D P K : ℚ) :
    let p := P + 2
    let q := 2 * K + 1
    let s := (2 * K + 1) * (P + 2 + K) + D
    fourRunNum (p - 1) (q + 1) s 1 * fourRunVol p q s 1 -
      fourRunNum p q s 1 * fourRunVol (p - 1) (q + 1) s 1 =
      largeSOddPoly D P K := by
  dsimp only
  unfold fourRunNum fourRunVol largeSOddPoly
  ring

private theorem largeS_even_poly_eq (D P K : ℚ) :
    let p := P + 2
    let q := 2 * K + 2
    let s := (K + 1) * (2 * (P + 2) + 2 * K + 1) + D
    fourRunNum (p - 1) (q + 1) s 1 * fourRunVol p q s 1 -
      fourRunNum p q s 1 * fourRunVol (p - 1) (q + 1) s 1 =
      largeSEvenPoly D P K := by
  dsimp only
  unfold fourRunNum fourRunVol largeSEvenPoly
  ring

private theorem fourRun_p_reduction_large_s_core (p q s : ℕ)
    (hp : 2 ≤ p) (hq : 1 ≤ q) (hs : 1 ≤ s)
    (hnum : 0 < fourRunNum ((p : ℚ) - 1) ((q : ℚ) + 1) s 1 * fourRunVol p q s 1 -
        fourRunNum p q s 1 * fourRunVol ((p : ℚ) - 1) ((q : ℚ) + 1) s 1) :
    kemenyCode (fourRunCode p q s 1) < kemenyCode (fourRunCode (p - 1) (q + 1) s 1) := by
  rw [kemenyCode_fourRun_exact p q s 1 (by omega) hq hs (Nat.le_refl 1),
    kemenyCode_fourRun_exact (p - 1) (q + 1) s 1 (by omega) (by omega) hs (Nat.le_refl 1)]
  have hpCast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := Nat.cast_sub (by omega)
  have hqCast : ((q + 1 : ℕ) : ℚ) = (q : ℚ) + 1 := by push_cast; ring
  rw [hpCast, hqCast]
  simp only [Nat.cast_one]
  have hpQ : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hqQ : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hsQ : (1 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs
  have hsameBase : (p : ℚ) + (q : ℚ) + (s : ℚ) + 1 - 1 =
      ((p : ℚ) - 1) + ((q : ℚ) + 1) + (s : ℚ) + 1 - 1 := by ring
  rw [← hsameBase]
  suffices hfrac :
      fourRunNum (p : ℚ) (q : ℚ) (s : ℚ) 1 /
        (((p : ℚ) + (q : ℚ) + (s : ℚ) + 1) * ((p : ℚ) + (q : ℚ)) * fourRunDen (p : ℚ) (q : ℚ) (s : ℚ) 1) <
      fourRunNum ((p : ℚ) - 1) ((q : ℚ) + 1) (s : ℚ) 1 /
        ((((p : ℚ) - 1) + ((q : ℚ) + 1) + (s : ℚ) + 1) * (((p : ℚ) - 1) + ((q : ℚ) + 1)) *
          fourRunDen ((p : ℚ) - 1) ((q : ℚ) + 1) (s : ℚ) 1) by
    linarith
  have hV0pos : 0 < fourRunVol (p : ℚ) (q : ℚ) (s : ℚ) 1 := by
    unfold fourRunVol; nlinarith
  have hV1pos : 0 < fourRunVol ((p : ℚ) - 1) ((q : ℚ) + 1) (s : ℚ) 1 := by
    unfold fourRunVol; nlinarith
  have hCpos : 0 < ((p : ℚ) + (q : ℚ) + (s : ℚ) + 1) * ((p : ℚ) + (q : ℚ)) *
      ((p : ℚ) + (q : ℚ) + (s : ℚ)) * ((p : ℚ) + (q : ℚ) + 1) := by positivity
  have hden0 : ((p : ℚ) + (q : ℚ) + (s : ℚ) + 1) * ((p : ℚ) + (q : ℚ)) *
      fourRunDen (p : ℚ) (q : ℚ) (s : ℚ) 1 =
      (((p : ℚ) + (q : ℚ) + (s : ℚ) + 1) * ((p : ℚ) + (q : ℚ)) *
        ((p : ℚ) + (q : ℚ) + (s : ℚ)) * ((p : ℚ) + (q : ℚ) + 1)) *
      fourRunVol (p : ℚ) (q : ℚ) (s : ℚ) 1 := by
    unfold fourRunDen; ring
  have hden1 : (((p : ℚ) - 1) + ((q : ℚ) + 1) + (s : ℚ) + 1) * (((p : ℚ) - 1) + ((q : ℚ) + 1)) *
      fourRunDen ((p : ℚ) - 1) ((q : ℚ) + 1) (s : ℚ) 1 =
      (((p : ℚ) + (q : ℚ) + (s : ℚ) + 1) * ((p : ℚ) + (q : ℚ)) *
        ((p : ℚ) + (q : ℚ) + (s : ℚ)) * ((p : ℚ) + (q : ℚ) + 1)) *
      fourRunVol ((p : ℚ) - 1) ((q : ℚ) + 1) (s : ℚ) 1 := by
    unfold fourRunDen; ring
  rw [hden0, hden1, div_lt_div_iff₀ (mul_pos hCpos hV0pos) (mul_pos hCpos hV1pos)]
  have hpos := mul_pos hCpos hnum
  linarith

/-- All-orders 4-run `p`-reduction in the large-`s` regime `p * q + q * (q - 1) / 2 <= s`:
flipping the rightmost initial `0` to `1` strictly increases `kemenyCode`. -/
theorem kemenyCode_fourRun_p_reduction_large_s (p q s : ℕ)
    (hp : 2 ≤ p) (hq : 1 ≤ q) (hcut : p * q + q * (q - 1) / 2 ≤ s) :
    kemenyCode (fourRunCode p q s 1) < kemenyCode (fourRunCode (p - 1) (q + 1) s 1) := by
  have hs : 1 ≤ s := by
    have : 2 ≤ p * q := by nlinarith
    omega
  obtain ⟨P, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le hcut
  apply fourRun_p_reduction_large_s_core (2 + P) q s (by omega) hq hs
  rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk1 : 1 ≤ k := by omega
    obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hk1
    have hqEq : q = 2 * K + 2 := by omega
    subst hqEq
    have hM : (2 + P) * (2 * K + 2) + (2 * K + 2) * (2 * K + 2 - 1) / 2 =
        (K + 1) * (2 * (P + 2) + 2 * K + 1) := by
      have hsub : 2 * K + 2 - 1 = 2 * K + 1 := by omega
      rw [hsub]
      have hdiv : (2 * K + 2) * (2 * K + 1) / 2 = (K + 1) * (2 * K + 1) := by
        rw [show (2 * K + 2) * (2 * K + 1) = 2 * ((K + 1) * (2 * K + 1)) by ring]
        exact Nat.mul_div_right _ (by decide)
      rw [hdiv]
      ring
    have hsCast : (s : ℚ) = ((K : ℚ) + 1) * (2 * ((P : ℚ) + 2) + 2 * (K : ℚ) + 1) + (D : ℚ) := by
      rw [hD, hM]
      push_cast
      ring
    have hpCast : ((2 + P : ℕ) : ℚ) = (P : ℚ) + 2 := by push_cast; ring
    have hqCast : ((2 * K + 2 : ℕ) : ℚ) = 2 * (K : ℚ) + 2 := by push_cast; ring
    rw [hsCast, hpCast, hqCast, largeS_even_poly_eq]
    unfold largeSEvenPoly
    positivity
  · have hqEq : q = 2 * k + 1 := by omega
    subst hqEq
    have hM : (2 + P) * (2 * k + 1) + (2 * k + 1) * (2 * k + 1 - 1) / 2 =
        (2 * k + 1) * (P + 2 + k) := by
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      rw [hsub]
      have hdiv : (2 * k + 1) * (2 * k) / 2 = (2 * k + 1) * k := by
        rw [show (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) by ring]
        exact Nat.mul_div_right _ (by decide)
      rw [hdiv]
      ring
    have hsCast : (s : ℚ) = (2 * (k : ℚ) + 1) * ((P : ℚ) + 2 + (k : ℚ)) + (D : ℚ) := by
      rw [hD, hM]
      push_cast
      ring
    have hpCast : ((2 + P : ℕ) : ℚ) = (P : ℚ) + 2 := by push_cast; ring
    have hqCast : ((2 * k + 1 : ℕ) : ℚ) = 2 * (k : ℚ) + 1 := by push_cast; ring
    rw [hsCast, hpCast, hqCast, largeS_odd_poly_eq]
    unfold largeSOddPoly
    positivity

/-! ### Exact degree-4 Bernstein certificates (odd and even `q`) for 4-run small-`s` `p`-reduction -/

private theorem degree4_bernstein_identity (c0 c1 c2 c3 c4 u v L : ℚ) (hL : u + v = L) :
    L ^ 4 * (c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4) =
      c0 * v ^ 4 +
      (4 * c0 + c1 * L) * u * v ^ 3 +
      (6 * c0 + 3 * c1 * L + c2 * L ^ 2) * u ^ 2 * v ^ 2 +
      (4 * c0 + 3 * c1 * L + 2 * c2 * L ^ 2 + c3 * L ^ 3) * u ^ 3 * v +
      (c0 + c1 * L + c2 * L ^ 2 + c3 * L ^ 3 + c4 * L ^ 4) * u ^ 4 := by
  subst hL
  ring

private theorem degree4_bernstein_pos {B0 B1 B2 B3 B4 u v : ℚ}
    (h0 : 0 < B0) (h1 : 0 < B1) (h2 : 0 < B2) (h3 : 0 < B3) (h4 : 0 < B4)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hsum : 0 < u + v) :
    0 < B0 * v ^ 4 + B1 * u * v ^ 3 + B2 * u ^ 2 * v ^ 2 + B3 * u ^ 3 * v + B4 * u ^ 4 := by
  rcases lt_or_eq_of_le hu with huPos | rfl
  · have h4pos : 0 < B4 * u ^ 4 := by positivity
    have hrest : 0 ≤ B0 * v ^ 4 + B1 * u * v ^ 3 + B2 * u ^ 2 * v ^ 2 + B3 * u ^ 3 * v := by
      positivity
    linarith
  · have hvPos : 0 < v := by linarith
    have h0pos : 0 < B0 * v ^ 4 := by positivity
    simp only [mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
      zero_pow (by decide : 4 ≠ 0), add_zero]
    exact h0pos

private def smallOddC0 (P K : ℚ) : ℚ := ((((((((32) * K + 48) * K + 16) * P + (((296) * K + 1056) * K + 1066) * K + 306) * P + ((((1136) * K + 6400) * K + 12300) * K + 9380) * K + 2344) * P + (((((2336) * K + 17904) * K + 51424) * K + 68468) * K + 41722) * K + 9126) * P + ((((((2752) * K + 26432) * K + 100720) * K + 193472) * K + 195952) * K + 98248) * K + 18808) * P + (((((((1792) * K + 20416) * K + 95968) * K + 239696) * K + 341112) * K + 274464) * K + 114688) * K + 19080) * P + ((((((((512) * K + 6656) * K + 36736) * K + 111680) * K + 203008) * K + 224144) * K + 145664) * K + 50640) * K + 7200
private def smallOddC1 (P K : ℚ) : ℚ := (((((((96) * K + 144) * K + 48) * P + (((720) * K + 2464) * K + 2436) * K + 692) * P + ((((2144) * K + 11432) * K + 20856) * K + 15250) * K + 3706) * P + (((((3200) * K + 22992) * K + 61672) * K + 76420) * K + 43310) * K + 8922) * P + ((((((2432) * K + 21696) * K + 76176) * K + 133264) * K + 121020) * K + 53452) * K + 9008) * P + (((((((768) * K + 8064) * K + 34496) * K + 76800) * K + 94368) * K + 62600) * K + 20272) * K + 2440
private def smallOddC2 (P K : ℚ) : ℚ := ((((((96) * K + 144) * K + 48) * P + (((552) * K + 1744) * K + 1634) * K + 450) * P + ((((1168) * K + 5592) * K + 9044) * K + 5794) * K + 1262) * P + (((((1088) * K + 6864) * K + 15584) * K + 15348) * K + 6144) * K + 788) * P + ((((((384) * K + 2944) * K + 8288) * K + 10016) * K + 4016) * K - 912) * K - 640
private def smallOddC3 (P K : ℚ) : ℚ := (((((32) * K + 48) * K + 16) * P + (((128) * K + 320) * K + 224) * K + 48) * P + ((((160) * K + 528) * K + 376) * K - 188) * K - 132) * P + (((((64) * K + 224) * K - 112) * K - 1096) * K - 1152) * K - 328
private def smallOddC4 (P K : ℚ) : ℚ := (((-16) * K - 40) * K - 16) * P + (((-32) * K - 112) * K - 112) * K - 32

private def smallOddB1 (P K : ℚ) : ℚ := (((((((((192) * K + 512) * K + 432) * K + 112) * P + ((((1632) * K + 7600) * K + 12472) * K + 8468) * K + 1964) * P + (((((5728) * K + 38080) * K + 96656) * K + 116584) * K + 66078) * K + 13774) * P + ((((((10688) * K + 92112) * K + 318968) * K + 566420) * K + 541430) * K + 261822) * K + 49132) * P + (((((((11264) * K + 118816) * K + 521280) * K + 1229776) * K + 1679584) * K + 1322546) * K + 552380) * K + 93162) * P + ((((((((6400) * K + 79616) * K + 421984) * K + 1241072) * K + 2208856) * K + 2429284) * K + 1607296) * K + 582396) * K + 87768) * P + (((((((((1536) * K + 22016) * K + 136704) * K + 481088) * K + 1053952) * K + 1485872) * K + 1344488) * K + 751496) * K + 235032) * K + 31240
private def smallOddB2 (P K : ℚ) : ℚ := ((((((((((384) * K + 1536) * K + 2208) * K + 1344) * K + 288) * P + (((((2976) * K + 17536) * K + 40272) * K + 44520) * K + 23402) * K + 4602) * P + ((((((9472) * K + 73920) * K + 235648) * K + 390944) * K + 353312) * K + 162988) * K + 29468) * P + (((((((15904) * K + 154656) * K + 633536) * K + 1414680) * K + 1853598) * K + 1417184) * K + 579820) * K + 96402) * P + ((((((((14912) * K + 173856) * K + 871776) * K + 2454384) * K + 4239124) * K + 4589450) * K + 3028940) * K + 1105914) * K + 168836) * P + (((((((((7424) * K + 101184) * K + 601600) * K + 2047488) * K + 4395040) * K + 6168108) * K + 5653428) * K + 3254648) * K + 1062300) * K + 148332) * P + ((((((((((1536) * K + 24064) * K + 166144) * K + 665216) * K + 1709408) * K + 2944736) * K + 3443680) * K + 2699528) * K + 1356840) * K + 393944) * K + 49880
private def smallOddB3 (P K : ℚ) : ℚ := (((((((((((256) * K + 1536) * K + 3392) * K + 3520) * K + 1728) * K + 320) * P + ((((((1792) * K + 13888) * K + 43488) * K + 70000) * K + 60728) * K + 26752) * K + 4632) * P + (((((((5120) * K + 48896) * K + 197408) * K + 434368) * K + 559472) * K + 418664) * K + 166970) * K + 27050) * P + ((((((((7680) * K + 87360) * K + 431040) * K + 1203024) * K + 2070824) * K + 2239872) * K + 1475890) * K + 536502) * K + 81348) * P + (((((((((6400) * K + 84608) * K + 492928) * K + 1663136) * K + 3580560) * K + 5089720) * K + 4755248) * K + 2796598) * K + 930996) * K + 132086) * P + ((((((((((2816) * K + 42496) * K + 285632) * K + 1128448) * K + 2906608) * K + 5102480) * K + 6173468) * K + 5064084) * K + 2679152) * K + 818732) * K + 108564) * P + (((((((((((512) * K + 8704) * K + 66432) * K + 300928) * K + 900448) * K + 1871584) * K + 2759624) * K + 2885288) * K + 2091624) * K + 996904) * K + 279280) * K + 34512
private def smallOddB4 (P K : ℚ) : ℚ := (((((((((((256) * K + 1152) * K + 2048) * K + 1792) * K + 768) * K + 128) * P + ((((((1536) * K + 9760) * K + 25664) * K + 35432) * K + 26904) * K + 10584) * K + 1672) * P + (((((((3584) * K + 29952) * K + 106688) * K + 208912) * K + 241280) * K + 163220) * K + 59448) * K + 8916) * P + ((((((((4096) * K + 43040) * K + 197216) * K + 512960) * K + 823608) * K + 830502) * K + 510196) * K + 173342) * K + 24728) * P + (((((((((2304) * K + 29760) * K + 170592) * K + 567968) * K + 1204000) * K + 1674564) * K + 1518406) * K + 860268) * K + 274606) * K + 37348) * P + ((((((((((512) * K + 8320) * K + 60416) * K + 257472) * K + 709824) * K + 1315672) * K + 1651752) * K + 1380380) * K + 731720) * K + 221156) * K + 28776) * P + ((((((((((256) * K + 3968) * K + 27392) * K + 110528) * K + 287696) * K + 503096) * K + 596728) * K + 472632) * K + 238488) * K + 68976) * K + 8640

private theorem smallOdd_expand (P K u : ℚ) :
    let p := P + 2
    let q := 2 * K + 1
    let s := u + 1
    fourRunNum (p - 1) q (s + 1) 1 * (p + q + 1) * fourRunVol p q s 1 -
      fourRunNum p q s 1 * (p + q - 1) * fourRunVol (p - 1) q (s + 1) 1 =
      smallOddC0 P K + smallOddC1 P K * u + smallOddC2 P K * u ^ 2 +
        smallOddC3 P K * u ^ 3 + smallOddC4 P K * u ^ 4 := by
  dsimp only
  unfold fourRunNum fourRunVol smallOddC0 smallOddC1 smallOddC2 smallOddC3 smallOddC4
  ring

private theorem smallOdd_B1_eq (P K : ℚ) :
    let L := (2 * K + 1) * (P + 2 + K) - 1
    4 * smallOddC0 P K + smallOddC1 P K * L = smallOddB1 P K := by
  dsimp only; unfold smallOddC0 smallOddC1 smallOddB1; ring

private theorem smallOdd_B2_eq (P K : ℚ) :
    let L := (2 * K + 1) * (P + 2 + K) - 1
    6 * smallOddC0 P K + 3 * smallOddC1 P K * L + smallOddC2 P K * L ^ 2 = smallOddB2 P K := by
  dsimp only; unfold smallOddC0 smallOddC1 smallOddC2 smallOddB2; ring

private theorem smallOdd_B3_eq (P K : ℚ) :
    let L := (2 * K + 1) * (P + 2 + K) - 1
    4 * smallOddC0 P K + 3 * smallOddC1 P K * L + 2 * smallOddC2 P K * L ^ 2 +
      smallOddC3 P K * L ^ 3 = smallOddB3 P K := by
  dsimp only; unfold smallOddC0 smallOddC1 smallOddC2 smallOddC3 smallOddB3; ring

private theorem smallOdd_B4_eq (P K : ℚ) :
    let L := (2 * K + 1) * (P + 2 + K) - 1
    smallOddC0 P K + smallOddC1 P K * L + smallOddC2 P K * L ^ 2 +
      smallOddC3 P K * L ^ 3 + smallOddC4 P K * L ^ 4 = smallOddB4 P K := by
  dsimp only; unfold smallOddC0 smallOddC1 smallOddC2 smallOddC3 smallOddC4 smallOddB4; ring

private def smallEvenC0 (P K : ℚ) : ℚ := ((((((((32) * K + 80) * K + 48) * P + (((296) * K + 1500) * K + 2344) * K + 1140) * P + ((((1136) * K + 8672) * K + 23604) * K + 27048) * K + 10980) * P + (((((2336) * K + 23744) * K + 93072) * K + 175380) * K + 158440) * K + 54724) * P + ((((((2752) * K + 34688) * K + 177120) * K + 467872) * K + 672860) * K + 498440) * K + 148268) * P + (((((((1792) * K + 26688) * K + 166624) * K + 564016) * K + 1115384) * K + 1285952) * K + 798848) * K + 205992) * P + ((((((((512) * K + 8704) * K + 63616) * K + 260416) * K + 651328) * K + 1016656) * K + 965024) * K + 508464) * K + 113760
private def smallEvenC1 (P K : ℚ) : ℚ := (((((((96) * K + 240) * K + 144) * P + (((720) * K + 3544) * K + 5440) * K + 2616) * P + ((((2144) * K + 15720) * K + 41220) * K + 45752) * K + 18108) * P + (((((3200) * K + 30992) * K + 115656) * K + 207416) * K + 178480) * K + 58928) * P + ((((((2432) * K + 28992) * K + 139536) * K + 345936) * K + 464580) * K + 319744) * K + 88124) * P + (((((((768) * K + 10752) * K + 62720) * K + 196640) * K + 356048) * K + 370536) * K + 204424) * K + 46032
private def smallEvenC2 (P K : ℚ) : ℚ := ((((((96) * K + 240) * K + 144) * P + (((552) * K + 2572) * K + 3792) * K + 1772) * P + ((((1168) * K + 7928) * K + 19184) * K + 19616) * K + 7192) * P + (((((1088) * K + 9584) * K + 32032) * K + 50380) * K + 36952) * K + 10108) * P + ((((((384) * K + 4096) * K + 17088) * K + 34912) * K + 35512) * K + 15752) * K + 1776
private def smallEvenC3 (P K : ℚ) : ℚ := (((((32) * K + 80) * K + 48) * P + (((128) * K + 512) * K + 640) * K + 256) * P + ((((160) * K + 848) * K + 1408) * K + 664) * K - 56) * P + (((((64) * K + 384) * K + 496) * K - 848) * K - 2200) * K - 1176
private def smallEvenC4 (P K : ℚ) : ℚ := (((-16) * K - 56) * K - 40) * P + (((-32) * K - 160) * K - 248) * K - 120

private def smallEvenB1 (P K : ℚ) : ℚ := (((((((((192) * K + 800) * K + 1088) * K + 480) * P + ((((1632) * K + 10864) * K + 26320) * K + 27456) * K + 10368) * P + (((((5728) * K + 52400) * K + 187136) * K + 325848) * K + 275984) * K + 90600) * P + ((((((10688) * K + 124176) * K + 589328) * K + 1461356) * K + 1994672) * K + 1418340) * K + 409184) * P + (((((((11264) * K + 158240) * K + 936864) * K + 3027816) * K + 5764016) * K + 6456968) * K + 3935912) * K + 1005032) * P + ((((((((6400) * K + 105216) * K + 745440) * K + 2969808) * K + 7270296) * K + 11189996) * K + 10566504) * K + 5592148) * K + 1268528) * P + (((((((((1536) * K + 28928) * K + 238592) * K + 1129792) * K + 3381120) * K + 6625280) * K + 8493416) * K + 6865272) * K + 3173776) * K + 639168
private def smallEvenB2 (P K : ℚ) : ℚ := ((((((((((384) * K + 2304) * K + 5088) * K + 4896) * K + 1728) * P + (((((2976) * K + 24976) * K + 82784) * K + 134952) * K + 107824) * K + 33656) * P + ((((((9472) * K + 102336) * K + 455968) * K + 1070720) * K + 1394480) * K + 952208) * K + 265344) * P + (((((((15904) * K + 210320) * K + 1181000) * K + 3648060) * K + 6688228) * K + 7266948) * K + 4323260) * K + 1083064) * P + ((((((((14912) * K + 233504) * K + 1584656) * K + 6086840) * K + 14470104) * K + 21789504) * K + 20277688) * K + 10646904) * K + 2409392) * P + (((((((((7424) * K + 134592) * K + 1073152) * K + 4939328) * K + 14462656) * K + 27937700) * K + 35598780) * K + 28841428) * K + 13470812) * K + 2759776) * P + ((((((((((1536) * K + 31744) * K + 291712) * K + 1569408) * K + 5473504) * K + 12929952) * K + 20952792) * K + 23001184) * K + 16371416) * K + 6822032) * K + 1263360
private def smallEvenB3 (P K : ℚ) : ℚ := (((((((((((256) * K + 2176) * K + 7104) * K + 11232) * K + 8640) * K + 2592) * P + ((((((1792) * K + 19264) * K + 84928) * K + 196176) * K + 250000) * K + 166400) * K + 45120) * P + (((((((5120) * K + 66816) * K + 370976) * K + 1133648) * K + 2055168) * K + 2205384) * K + 1293840) * K + 319256) * P + ((((((((7680) * K + 118080) * K + 790560) * K + 3008544) * K + 7110584) * K + 10671220) * K + 9910504) * K + 5194508) * K + 1173024) * P + (((((((((6400) * K + 113408) * K + 888960) * K + 4047840) * K + 11800496) * K + 22829800) * K + 29278672) * K + 23961240) * K + 11329080) * K + 2351320) * P + ((((((((((2816) * K + 56576) * K + 508544) * K + 2695680) * K + 9338768) * K + 22102912) * K + 36192616) * K + 40460492) * K + 29516480) * K + 12665020) * K + 2421456) * P + (((((((((((512) * K + 11520) * K + 116992) * K + 708352) * K + 2843168) * K + 7948816) * K + 15803616) * K + 22350264) * K + 22032256) * K + 14409256) * K + 5620656) * K + 988992
private def smallEvenB4 (P K : ℚ) : ℚ := (((((((((((256) * K + 1792) * K + 4992) * K + 6912) * K + 4752) * K + 1296) * P + ((((((1536) * K + 14368) * K + 55824) * K + 115000) * K + 132188) * K + 80232) * K + 20052) * P + (((((((3584) * K + 42496) * K + 215360) * K + 603632) * K + 1008544) * K + 1002300) * K + 547432) * K + 126492) * P + ((((((((4096) * K + 59424) * K + 376528) * K + 1359240) * K + 3051788) * K + 4354476) * K + 3847488) * K + 1920460) * K + 413700) * P + (((((((((2304) * K + 40128) * K + 310368) * K + 1397552) * K + 4029976) * K + 7700056) * K + 9725728) * K + 7812812) * K + 3614304) * K + 732132) * P + ((((((((((512) * K + 10880) * K + 103616) * K + 581696) * K + 2127968) * K + 5289336) * K + 9027972) * K + 10427972) * K + 7787796) * K + 3390516) * K + 652536) * P + ((((((((((256) * K + 5248) * K + 48128) * K + 259648) * K + 911312) * K + 2171464) * K + 3553192) * K + 3938232) * K + 2826792) * K + 1185408) * K + 220320

private theorem smallEven_expand (P K u : ℚ) :
    let p := P + 2
    let q := 2 * K + 2
    let s := u + 1
    fourRunNum (p - 1) q (s + 1) 1 * (p + q + 1) * fourRunVol p q s 1 -
      fourRunNum p q s 1 * (p + q - 1) * fourRunVol (p - 1) q (s + 1) 1 =
      smallEvenC0 P K + smallEvenC1 P K * u + smallEvenC2 P K * u ^ 2 +
        smallEvenC3 P K * u ^ 3 + smallEvenC4 P K * u ^ 4 := by
  dsimp only
  unfold fourRunNum fourRunVol smallEvenC0 smallEvenC1 smallEvenC2 smallEvenC3 smallEvenC4
  ring

private theorem smallEven_B1_eq (P K : ℚ) :
    let L := (K + 1) * (2 * (P + 2) + 2 * K + 1) - 1
    4 * smallEvenC0 P K + smallEvenC1 P K * L = smallEvenB1 P K := by
  dsimp only; unfold smallEvenC0 smallEvenC1 smallEvenB1; ring

private theorem smallEven_B2_eq (P K : ℚ) :
    let L := (K + 1) * (2 * (P + 2) + 2 * K + 1) - 1
    6 * smallEvenC0 P K + 3 * smallEvenC1 P K * L + smallEvenC2 P K * L ^ 2 = smallEvenB2 P K := by
  dsimp only; unfold smallEvenC0 smallEvenC1 smallEvenC2 smallEvenB2; ring

private theorem smallEven_B3_eq (P K : ℚ) :
    let L := (K + 1) * (2 * (P + 2) + 2 * K + 1) - 1
    4 * smallEvenC0 P K + 3 * smallEvenC1 P K * L + 2 * smallEvenC2 P K * L ^ 2 +
      smallEvenC3 P K * L ^ 3 = smallEvenB3 P K := by
  dsimp only; unfold smallEvenC0 smallEvenC1 smallEvenC2 smallEvenC3 smallEvenB3; ring

private theorem smallEven_B4_eq (P K : ℚ) :
    let L := (K + 1) * (2 * (P + 2) + 2 * K + 1) - 1
    smallEvenC0 P K + smallEvenC1 P K * L + smallEvenC2 P K * L ^ 2 +
      smallEvenC3 P K * L ^ 3 + smallEvenC4 P K * L ^ 4 = smallEvenB4 P K := by
  dsimp only; unfold smallEvenC0 smallEvenC1 smallEvenC2 smallEvenC3 smallEvenC4 smallEvenB4; ring

private theorem fourRun_p_reduction_small_s_core (p q s : ℕ)
    (hp : 2 ≤ p) (hq : 1 ≤ q) (hs : 1 ≤ s)
    (hnum : 0 < fourRunNum ((p : ℚ) - 1) q ((s : ℚ) + 1) 1 * ((p : ℚ) + (q : ℚ) + 1) * fourRunVol p q s 1 -
        fourRunNum p q s 1 * ((p : ℚ) + (q : ℚ) - 1) * fourRunVol ((p : ℚ) - 1) q ((s : ℚ) + 1) 1) :
    kemenyCode (fourRunCode p q s 1) < kemenyCode (fourRunCode (p - 1) q (s + 1) 1) := by
  rw [kemenyCode_fourRun_exact p q s 1 (by omega) hq hs (Nat.le_refl 1),
    kemenyCode_fourRun_exact (p - 1) q (s + 1) 1 (by omega) hq (by omega) (Nat.le_refl 1)]
  have hpCast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := Nat.cast_sub (by omega)
  have hsCast : ((s + 1 : ℕ) : ℚ) = (s : ℚ) + 1 := by push_cast; ring
  rw [hpCast, hsCast]
  simp only [Nat.cast_one]
  have hpQ : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hqQ : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hsQ : (1 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs
  have hsameBase : (p : ℚ) + (q : ℚ) + (s : ℚ) + 1 - 1 =
      ((p : ℚ) - 1) + (q : ℚ) + ((s : ℚ) + 1) + 1 - 1 := by ring
  rw [← hsameBase]
  suffices hfrac :
      fourRunNum (p : ℚ) (q : ℚ) (s : ℚ) 1 /
        (((p : ℚ) + (q : ℚ) + (s : ℚ) + 1) * ((p : ℚ) + (q : ℚ)) * fourRunDen (p : ℚ) (q : ℚ) (s : ℚ) 1) <
      fourRunNum ((p : ℚ) - 1) (q : ℚ) ((s : ℚ) + 1) 1 /
        ((((p : ℚ) - 1) + (q : ℚ) + ((s : ℚ) + 1) + 1) * (((p : ℚ) - 1) + (q : ℚ)) *
          fourRunDen ((p : ℚ) - 1) (q : ℚ) ((s : ℚ) + 1) 1) by
    linarith
  have hV0pos : 0 < fourRunVol (p : ℚ) (q : ℚ) (s : ℚ) 1 := by
    unfold fourRunVol; nlinarith
  have hV1pos : 0 < fourRunVol ((p : ℚ) - 1) (q : ℚ) ((s : ℚ) + 1) 1 := by
    unfold fourRunVol; nlinarith
  have hCpos : 0 < ((p : ℚ) + (q : ℚ) + (s : ℚ) + 1) * ((p : ℚ) + (q : ℚ)) *
      ((p : ℚ) + (q : ℚ) + (s : ℚ)) := by positivity
  have hF0pos : 0 < ((p : ℚ) + (q : ℚ) + 1) * fourRunVol (p : ℚ) (q : ℚ) (s : ℚ) 1 := by positivity
  have hF1pos : 0 < ((p : ℚ) + (q : ℚ) - 1) * fourRunVol ((p : ℚ) - 1) (q : ℚ) ((s : ℚ) + 1) 1 := by
    have : 0 < (p : ℚ) + (q : ℚ) - 1 := by linarith
    positivity
  have hden0 : ((p : ℚ) + (q : ℚ) + (s : ℚ) + 1) * ((p : ℚ) + (q : ℚ)) *
      fourRunDen (p : ℚ) (q : ℚ) (s : ℚ) 1 =
      (((p : ℚ) + (q : ℚ) + (s : ℚ) + 1) * ((p : ℚ) + (q : ℚ)) *
        ((p : ℚ) + (q : ℚ) + (s : ℚ))) *
      (((p : ℚ) + (q : ℚ) + 1) * fourRunVol (p : ℚ) (q : ℚ) (s : ℚ) 1) := by
    unfold fourRunDen; ring
  have hden1 : (((p : ℚ) - 1) + (q : ℚ) + ((s : ℚ) + 1) + 1) * (((p : ℚ) - 1) + (q : ℚ)) *
      fourRunDen ((p : ℚ) - 1) (q : ℚ) ((s : ℚ) + 1) 1 =
      (((p : ℚ) + (q : ℚ) + (s : ℚ) + 1) * ((p : ℚ) + (q : ℚ)) *
        ((p : ℚ) + (q : ℚ) + (s : ℚ))) *
      (((p : ℚ) + (q : ℚ) - 1) * fourRunVol ((p : ℚ) - 1) (q : ℚ) ((s : ℚ) + 1) 1) := by
    unfold fourRunDen; ring
  rw [hden0, hden1, div_lt_div_iff₀ (mul_pos hCpos hF0pos) (mul_pos hCpos hF1pos)]
  have hfac :
      fourRunNum ((p : ℚ) - 1) (q : ℚ) ((s : ℚ) + 1) 1 *
        (((p : ℚ) + (q : ℚ) + (s : ℚ) + 1) * ((p : ℚ) + (q : ℚ)) * ((p : ℚ) + (q : ℚ) + (s : ℚ)) *
          (((p : ℚ) + (q : ℚ) + 1) * fourRunVol (p : ℚ) (q : ℚ) (s : ℚ) 1)) -
      fourRunNum (p : ℚ) (q : ℚ) (s : ℚ) 1 *
        (((p : ℚ) + (q : ℚ) + (s : ℚ) + 1) * ((p : ℚ) + (q : ℚ)) * ((p : ℚ) + (q : ℚ) + (s : ℚ)) *
          (((p : ℚ) + (q : ℚ) - 1) * fourRunVol ((p : ℚ) - 1) (q : ℚ) ((s : ℚ) + 1) 1)) =
      (((p : ℚ) + (q : ℚ) + (s : ℚ) + 1) * ((p : ℚ) + (q : ℚ)) * ((p : ℚ) + (q : ℚ) + (s : ℚ))) *
        (fourRunNum ((p : ℚ) - 1) q ((s : ℚ) + 1) 1 * ((p : ℚ) + (q : ℚ) + 1) * fourRunVol p q s 1 -
          fourRunNum p q s 1 * ((p : ℚ) + (q : ℚ) - 1) * fourRunVol ((p : ℚ) - 1) q ((s : ℚ) + 1) 1) := by
    ring
  have hpos := mul_pos hCpos hnum
  linarith

/-- All-orders 4-run `p`-reduction in the small-`s` regime `1 <= s <= p * q + q * (q - 1) / 2`:
sliding one initial `0` across the `q`-run into the leaf `s`-run strictly
increases `kemenyCode`, certified by an exact all-positive degree-4 Bernstein
polynomial expansion. -/
theorem kemenyCode_fourRun_p_reduction_small_s (p q s : ℕ)
    (hp : 2 ≤ p) (hq : 1 ≤ q) (hs : 1 ≤ s) (hcut : s ≤ p * q + q * (q - 1) / 2) :
    kemenyCode (fourRunCode p q s 1) < kemenyCode (fourRunCode (p - 1) q (s + 1) 1) := by
  obtain ⟨P, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨U, rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨V, hV⟩ := Nat.exists_eq_add_of_le hcut
  apply fourRun_p_reduction_small_s_core (2 + P) q (1 + U) (by omega) hq (by omega)
  rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk1 : 1 ≤ k := by omega
    obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hk1
    have hqEq : q = 2 * K + 2 := by omega
    subst hqEq
    have hM : (2 + P) * (2 * K + 2) + (2 * K + 2) * (2 * K + 2 - 1) / 2 =
        (K + 1) * (2 * (P + 2) + 2 * K + 1) := by
      have hsub : 2 * K + 2 - 1 = 2 * K + 1 := by omega
      rw [hsub]
      have hdiv : (2 * K + 2) * (2 * K + 1) / 2 = (K + 1) * (2 * K + 1) := by
        rw [show (2 * K + 2) * (2 * K + 1) = 2 * ((K + 1) * (2 * K + 1)) by ring]
        exact Nat.mul_div_right _ (by decide)
      rw [hdiv]
      ring
    set Pq : ℚ := (P : ℚ)
    set Kq : ℚ := (K : ℚ)
    set u : ℚ := (U : ℚ)
    set v : ℚ := (V : ℚ)
    set L : ℚ := (Kq + 1) * (2 * (Pq + 2) + 2 * Kq + 1) - 1
    have hpCast : ((2 + P : ℕ) : ℚ) = Pq + 2 := by push_cast; ring
    have hqCast : ((2 * K + 2 : ℕ) : ℚ) = 2 * Kq + 2 := by push_cast; ring
    have hsCast : ((1 + U : ℕ) : ℚ) = u + 1 := by push_cast; ring
    have huvL : u + v = L := by
      have hNat : 1 + U + V = (K + 1) * (2 * (P + 2) + 2 * K + 1) := by omega
      have hQ : ((1 + U + V : ℕ) : ℚ) = (((K + 1) * (2 * (P + 2) + 2 * K + 1) : ℕ) : ℚ) := by
        exact_mod_cast hNat
      dsimp only [u, v, L, Pq, Kq]
      push_cast at hQ
      linarith
    have hLpos : 0 < L := by
      dsimp only [L]
      have : 0 ≤ Pq := by positivity
      have : 0 ≤ Kq := by positivity
      nlinarith
    rw [hpCast, hqCast, hsCast, smallEven_expand]
    have hbern := degree4_bernstein_identity (smallEvenC0 Pq Kq) (smallEvenC1 Pq Kq)
      (smallEvenC2 Pq Kq) (smallEvenC3 Pq Kq) (smallEvenC4 Pq Kq) u v L huvL
    rw [smallEven_B1_eq, smallEven_B2_eq, smallEven_B3_eq, smallEven_B4_eq] at hbern
    have hB0 : 0 < smallEvenC0 Pq Kq := by unfold smallEvenC0; positivity
    have hB1 : 0 < smallEvenB1 Pq Kq := by unfold smallEvenB1; positivity
    have hB2 : 0 < smallEvenB2 Pq Kq := by unfold smallEvenB2; positivity
    have hB3 : 0 < smallEvenB3 Pq Kq := by unfold smallEvenB3; positivity
    have hB4 : 0 < smallEvenB4 Pq Kq := by unfold smallEvenB4; positivity
    have hRHS : 0 < smallEvenC0 Pq Kq * v ^ 4 + smallEvenB1 Pq Kq * u * v ^ 3 +
        smallEvenB2 Pq Kq * u ^ 2 * v ^ 2 + smallEvenB3 Pq Kq * u ^ 3 * v +
        smallEvenB4 Pq Kq * u ^ 4 :=
      degree4_bernstein_pos hB0 hB1 hB2 hB3 hB4 (by positivity) (by positivity) (huvL.symm ▸ hLpos)
    have hL4 : 0 < L ^ 4 := by positivity
    exact (mul_pos_iff_of_pos_left hL4).mp (hbern.symm ▸ hRHS)
  · have hqEq : q = 2 * k + 1 := by omega
    subst hqEq
    have hM : (2 + P) * (2 * k + 1) + (2 * k + 1) * (2 * k + 1 - 1) / 2 =
        (2 * k + 1) * (P + 2 + k) := by
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      rw [hsub]
      have hdiv : (2 * k + 1) * (2 * k) / 2 = (2 * k + 1) * k := by
        rw [show (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) by ring]
        exact Nat.mul_div_right _ (by decide)
      rw [hdiv]
      ring
    set Pq : ℚ := (P : ℚ)
    set Kq : ℚ := (k : ℚ)
    set u : ℚ := (U : ℚ)
    set v : ℚ := (V : ℚ)
    set L : ℚ := (2 * Kq + 1) * (Pq + 2 + Kq) - 1
    have hpCast : ((2 + P : ℕ) : ℚ) = Pq + 2 := by push_cast; ring
    have hqCast : ((2 * k + 1 : ℕ) : ℚ) = 2 * Kq + 1 := by push_cast; ring
    have hsCast : ((1 + U : ℕ) : ℚ) = u + 1 := by push_cast; ring
    have huvL : u + v = L := by
      have hNat : 1 + U + V = (2 * k + 1) * (P + 2 + k) := by omega
      have hQ : ((1 + U + V : ℕ) : ℚ) = (((2 * k + 1) * (P + 2 + k) : ℕ) : ℚ) := by
        exact_mod_cast hNat
      dsimp only [u, v, L, Pq, Kq]
      push_cast at hQ
      linarith
    have hLpos : 0 < L := by
      dsimp only [L]
      have : 0 ≤ Pq := by positivity
      have : 0 ≤ Kq := by positivity
      nlinarith
    rw [hpCast, hqCast, hsCast, smallOdd_expand]
    have hbern := degree4_bernstein_identity (smallOddC0 Pq Kq) (smallOddC1 Pq Kq)
      (smallOddC2 Pq Kq) (smallOddC3 Pq Kq) (smallOddC4 Pq Kq) u v L huvL
    rw [smallOdd_B1_eq, smallOdd_B2_eq, smallOdd_B3_eq, smallOdd_B4_eq] at hbern
    have hB0 : 0 < smallOddC0 Pq Kq := by unfold smallOddC0; positivity
    have hB1 : 0 < smallOddB1 Pq Kq := by unfold smallOddB1; positivity
    have hB2 : 0 < smallOddB2 Pq Kq := by unfold smallOddB2; positivity
    have hB3 : 0 < smallOddB3 Pq Kq := by unfold smallOddB3; positivity
    have hB4 : 0 < smallOddB4 Pq Kq := by unfold smallOddB4; positivity
    have hRHS : 0 < smallOddC0 Pq Kq * v ^ 4 + smallOddB1 Pq Kq * u * v ^ 3 +
        smallOddB2 Pq Kq * u ^ 2 * v ^ 2 + smallOddB3 Pq Kq * u ^ 3 * v +
        smallOddB4 Pq Kq * u ^ 4 :=
      degree4_bernstein_pos hB0 hB1 hB2 hB3 hB4 (by positivity) (by positivity) (huvL.symm ▸ hLpos)
    have hL4 : 0 < L ^ 4 := by positivity
    exact (mul_pos_iff_of_pos_left hL4).mp (hbern.symm ▸ hRHS)

private theorem fourRun_t1_reduces_to_pineapple :
    ∀ d p q s, p = d + 1 → 1 ≤ q → 1 ≤ s →
      ∃ r, 2 ≤ r ∧ r + 2 ≤ p + q + s + 1 ∧
        ((d = 0 ∧ fourRunCode p q s 1 = pineappleCode (p + q + s + 1) r) ∨
         (0 < d ∧ kemenyCode (fourRunCode p q s 1) < kemenyCode (pineappleCode (p + q + s + 1) r)))
  | 0, p, q, s, hp, hq, hs => by
    subst hp
    refine ⟨q + 1, by omega, by omega, Or.inl ⟨rfl, ?_⟩⟩
    rw [pineappleCode_eq_fourRun]
    have h1 : q + 1 - 1 = q := by omega
    have h2 : 0 + 1 + q + s + 1 - 1 - (q + 1) = s := by omega
    rw [h1, h2]
  | d + 1, p, q, s, hp, hq, hs => by
    subst hp
    by_cases hcut : (d + 1 + 1) * q + q * (q - 1) / 2 ≤ s
    · have hstep := kemenyCode_fourRun_p_reduction_large_s (d + 1 + 1) q s (by omega) hq hcut
      have hpSub : d + 1 + 1 - 1 = d + 1 := by omega
      rw [hpSub] at hstep
      obtain ⟨r, hr2, hrUp, hrec⟩ := fourRun_t1_reduces_to_pineapple d (d + 1) (q + 1) s rfl (by omega) hs
      have hsum : d + 1 + (q + 1) + s + 1 = d + 1 + 1 + q + s + 1 := by omega
      rw [hsum] at hrUp hrec
      refine ⟨r, hr2, hrUp, Or.inr ⟨by omega, ?_⟩⟩
      rcases hrec with ⟨_, heq⟩ | ⟨_, hlt⟩
      · rw [heq] at hstep
        exact hstep
      · exact lt_trans hstep hlt
    · have hstep := kemenyCode_fourRun_p_reduction_small_s (d + 1 + 1) q s (by omega) hq hs (by omega)
      have hpSub : d + 1 + 1 - 1 = d + 1 := by omega
      rw [hpSub] at hstep
      obtain ⟨r, hr2, hrUp, hrec⟩ := fourRun_t1_reduces_to_pineapple d (d + 1) q (s + 1) rfl hq (by omega)
      have hsum : d + 1 + q + (s + 1) + 1 = d + 1 + 1 + q + s + 1 := by omega
      rw [hsum] at hrUp hrec
      refine ⟨r, hr2, hrUp, Or.inr ⟨by omega, ?_⟩⟩
      rcases hrec with ⟨_, heq⟩ | ⟨_, hlt⟩
      · rw [heq] at hstep
        exact hstep
      · exact lt_trans hstep hlt

private theorem fourRun_t_reduces_to_t1 :
    ∀ k p q s t, t = k + 1 → 1 ≤ p → 1 ≤ q → 1 ≤ s →
      ∃ s', 1 ≤ s' ∧ p + q + s' + 1 = p + q + s + t ∧
        ((k = 0 ∧ s' = s) ∨
         (0 < k ∧ kemenyCode (fourRunCode p q s t) < kemenyCode (fourRunCode p q s' 1)))
  | 0, p, q, s, t, ht, _, _, hs => by
    subst ht
    exact ⟨s, hs, by omega, Or.inl ⟨rfl, rfl⟩⟩
  | k + 1, p, q, s, t, ht, hp, hq, hs => by
    subst ht
    have hstep := kemenyCode_fourRun_t_reduction p q s (k + 1 + 1) hp hq hs (by omega)
    have htSub : k + 1 + 1 - 1 = k + 1 := by omega
    rw [htSub] at hstep
    obtain ⟨s', hs', hsum, hrec⟩ := fourRun_t_reduces_to_t1 k p q (s + 1) (k + 1) rfl hp hq (by omega)
    refine ⟨s', hs', by omega, Or.inr ⟨by omega, ?_⟩⟩
    rcases hrec with ⟨rfl, rfl⟩ | ⟨_, hlt⟩
    · exact hstep
    · exact lt_trans hstep hlt

/-- **Grand All-Orders Elimination Theorem (2-run and 4-run threshold graphs):**
1. Every non-star 2-run threshold graph `0^p 1^q` (`p >= 1, q >= 2`) is strictly
   dominated in `kemenyCode` by a pineapple graph `pineappleCode (p + q) r` of
   the exact same vertex order (`1 <= r` and `r + 1 < p + q`).
2. Every non-pineapple 4-run threshold graph `0^p 1^q 0^s 1^t`
   (`p, q, s, t >= 1`, `not (p = 1 and t = 1)`) is strictly dominated in
   `kemenyCode` by a pineapple graph `pineappleCode (p + q + s + t) r` of the
   exact same vertex order (`1 <= r` and `r + 1 < p + q + s + t`). -/
theorem all_two_run_and_four_run_threshold_graphs_dominated_by_pineapple :
    (∀ p q, 1 ≤ p → 2 ≤ q →
      ∃ r, 1 ≤ r ∧ r + 1 < p + q ∧
        kemenyCode (twoRunCode p q) < kemenyCode (pineappleCode (p + q) r)) ∧
    (∀ p q s t, 1 ≤ p → 1 ≤ q → 1 ≤ s → 1 ≤ t → ¬ (p = 1 ∧ t = 1) →
      ∃ r, 1 ≤ r ∧ r + 1 < p + q + s + t ∧
        kemenyCode (fourRunCode p q s t) < kemenyCode (pineappleCode (p + q + s + t) r)) := by
  have h4 : ∀ p q s t, 1 ≤ p → 1 ≤ q → 1 ≤ s → 1 ≤ t → ¬ (p = 1 ∧ t = 1) →
      ∃ r, 1 ≤ r ∧ r + 1 < p + q + s + t ∧
        kemenyCode (fourRunCode p q s t) < kemenyCode (pineappleCode (p + q + s + t) r) := by
    intro p q s t hp hq hs ht hnot
    obtain ⟨s', hs', hsum, hstepT⟩ := fourRun_t_reduces_to_t1 (t - 1) p q s t (by omega) hp hq hs
    obtain ⟨r, hr2, hrUp, hstepP⟩ := fourRun_t1_reduces_to_pineapple (p - 1) p q s' (by omega) hq hs'
    rw [hsum] at hrUp hstepP
    refine ⟨r, by omega, by omega, ?_⟩
    rcases hstepT with ⟨ht0, rfl⟩ | ⟨_, hltT⟩
    · have ht1 : t = 1 := by omega
      subst ht1
      rcases hstepP with ⟨hp0, _⟩ | ⟨_, hltP⟩
      · exact absurd ⟨by omega, rfl⟩ hnot
      · exact hltP
    · rcases hstepP with ⟨_, heqP⟩ | ⟨_, hltP⟩
      · rw [heqP] at hltT
        exact hltT
      · exact lt_trans hltT hltP
  refine ⟨?_, h4⟩
  intro p q hp hq
  rcases eq_or_lt_of_le hq with rfl | hq3
  · refine ⟨1, Nat.le_refl 1, by omega, ?_⟩
    rw [pineappleCode_eq_star (p + 2) (by omega)]
    have hsub : p + 2 - 1 = p + 1 := by omega
    rw [hsub]
    exact (kemenyCode_twoRun_q2_dominated_by_star p hp).2
  · have h24 := kemenyCode_twoRun_ge3_dominated_by_fourRun p q hp (by omega)
    rcases eq_or_lt_of_le hp with rfl | hp2
    · refine ⟨q - 1, by omega, by omega, ?_⟩
      have heq : pineappleCode (1 + q) (q - 1) = fourRunCode 1 (q - 2) 1 1 := by
        rw [pineappleCode_eq_fourRun]
        have h1 : q - 1 - 1 = q - 2 := by omega
        have h2 : 1 + q - 1 - (q - 1) = 1 := by omega
        rw [h1, h2]
      rw [heq]
      exact h24
    · obtain ⟨r, hr1, hrLt, hlt⟩ := h4 p (q - 2) 1 1 (by omega) (by omega) (Nat.le_refl 1) (Nat.le_refl 1)
        (by omega)
      have hsum : p + (q - 2) + 1 + 1 = p + q := by omega
      rw [hsum] at hrLt hlt
      exact ⟨r, hr1, hrLt, lt_trans h24 hlt⟩

/-- One-missing-edge pineapple competitor `G_{r, b}` on `r + b + 1` vertices
(intended domain `r >= 3`, `b >= 0`): deletes one clique edge from
`pineappleCode (r + b + 1) r`. For `b = 0` this equals the 2-run complete split
graph `twoRunCode 2 (r - 1)`, and for `b >= 1` it equals `fourRunCode 2 (r - 2) b 1`. -/
def oneMissingEdgePineappleCode (r b : ℕ) : List Bool :=
  [false, false] ++ List.replicate (r - 2) true ++ List.replicate b false ++ [true]

/-- Explicit subsumption of the four canonical threshold subfamilies:
1. All non-star complete split graphs `K_q ∨ K̄_p` (`0^p 1^q`, `p >= 1, q >= 2`;
   non-threshold split graphs such as `P_4` lie outside threshold graphs),
2. All one-missing-edge pineapple competitors `G_{r, b}` for all `r >= 3` and
   all `b : ℕ` (including `b = 0` via `twoRunCode 2 (r - 1)` and `b >= 1` via
   `fourRunCode 2 (r - 2) b 1`),
3. All missing-`K_p` clique competitors `0^p 1^q 0^s 1` (`p >= 2, q >= 1, s >= 1`),
4. All multi-hub pineapples `0 1^q 0^s 1^t` (`q >= 1, s >= 1, t >= 2`). -/
theorem four_named_threshold_subfamilies_strictly_dominated_by_pineapple :
    (∀ p q, 1 ≤ p → 2 ≤ q →
      ∃ r, 1 ≤ r ∧ r + 1 < p + q ∧
        kemenyCode (twoRunCode p q) < kemenyCode (pineappleCode (p + q) r)) ∧
    (∀ r b, 3 ≤ r →
      ∃ r', 1 ≤ r' ∧ r' + 1 < r + b + 1 ∧
        kemenyCode (oneMissingEdgePineappleCode r b) < kemenyCode (pineappleCode (r + b + 1) r')) ∧
    (∀ p q s, 2 ≤ p → 1 ≤ q → 1 ≤ s →
      ∃ r, 1 ≤ r ∧ r + 1 < p + q + s + 1 ∧
        kemenyCode (fourRunCode p q s 1) < kemenyCode (pineappleCode (p + q + s + 1) r)) ∧
    (∀ q s t, 1 ≤ q → 1 ≤ s → 2 ≤ t →
      ∃ r, 1 ≤ r ∧ r + 1 < 1 + q + s + t ∧
        kemenyCode (fourRunCode 1 q s t) < kemenyCode (pineappleCode (1 + q + s + t) r)) := by
  obtain ⟨h2, h4⟩ := all_two_run_and_four_run_threshold_graphs_dominated_by_pineapple
  refine ⟨h2, ?_,
    fun p q s hp hq hs => h4 p q s 1 (by omega) hq hs (Nat.le_refl 1) (by omega),
    fun q s t hq hs ht => h4 1 q s t (Nat.le_refl 1) hq hs (by omega) (by omega)⟩
  intro r b hr
  cases b with
  | zero =>
    have heq : oneMissingEdgePineappleCode r 0 = twoRunCode 2 (r - 1) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
      have h1 : 3 + k - 2 = k + 1 := by omega
      have h2' : 3 + k - 1 = k + 2 := by omega
      simp only [oneMissingEdgePineappleCode, twoRunCode, h1, h2', List.replicate_zero,
        List.append_nil, List.replicate_succ, List.cons_append, List.nil_append]
      rw [← List.replicate_succ']
      simp [List.replicate_succ]
    rw [heq]
    obtain ⟨r', hr'1, hr'lt, hlt⟩ := h2 2 (r - 1) (by omega) (by omega)
    have hsum : 2 + (r - 1) = r + 0 + 1 := by omega
    rw [hsum] at hr'lt hlt
    exact ⟨r', hr'1, hr'lt, hlt⟩
  | succ b' =>
    have heq : oneMissingEdgePineappleCode r (b' + 1) = fourRunCode 2 (r - 2) (b' + 1) 1 := by
      simp [oneMissingEdgePineappleCode, fourRunCode]
    rw [heq]
    obtain ⟨r', hr'1, hr'lt, hlt⟩ :=
      h4 2 (r - 2) (b' + 1) 1 (by omega) (by omega) (by omega) (Nat.le_refl 1) (by omega)
    have hsum : 2 + (r - 2) + (b' + 1) + 1 = r + (b' + 1) + 1 := by omega
    rw [hsum] at hr'lt hlt
    exact ⟨r', hr'1, hr'lt, hlt⟩

/-! ## Part IV. Concrete witnesses, exact order-4 fundamental matrices, 6-run counterexample, and DDF spectral couplings -/

/-- Exact rational adjacency matrix on `Fin n` induced by creation code `code`
(realizes the full threshold graph when `n = code.length`). -/
def codeAdjQ {n : ℕ} (code : List Bool) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if i ≠ j ∧ code[max i.val j.val]? = some true then 1 else 0

/-- Exact rational degree of vertex `i` in `codeAdjQ code`. -/
def codeDegQ {n : ℕ} (code : List Bool) (i : Fin n) : ℚ :=
  ∑ j : Fin n, codeAdjQ (n := n) code i j

/-- Exact rational random-walk Laplacian `I - P = I - D^(-1) A` on `Fin n`.
The random-walk operator interpretation applies when `n = code.length` and
every vertex has positive degree (`codeDegQ code i > 0`, e.g., connected codes
of length `>= 2` ending in `true`). -/
def kemenyWalkLaplacian {n : ℕ} (code : List Bool) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j =>
    (if i = j then (1 : ℚ) else 0) - codeAdjQ (n := n) code i j / codeDegQ (n := n) code i

/-- Exact rational fundamental operator `I - P + W` of the simple random walk on
`Fin n`, where `P = D^(-1) A` and `W_{i,j} = deg(j) / V`. The random-walk
interpretation applies when `n = code.length` and every vertex has positive
degree (`codeDegQ code i > 0`, e.g., connected codes of length `>= 2` ending in
`true`). -/
def kemenyFundamentalOp {n : ℕ} (code : List Bool) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j =>
    (if i = j then (1 : ℚ) else 0) -
      codeAdjQ (n := n) code i j / codeDegQ (n := n) code i +
      codeDegQ (n := n) code j / (∑ k : Fin n, codeDegQ (n := n) code k)

/-- Exact rational inverse `(I - P + W)^(-1)` for `K_4 = twoRunCode 1 3`. -/
def fundInvK4 : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun i j => if i = j then 13 / 16 else 1 / 16

/-- Exact rational inverse `(I - P + W)^(-1)` for diamond `K_4 - e = twoRunCode 2 2`. -/
def fundInvDiamond : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 | 1, 1 => 22 / 25
    | 0, 1 | 1, 0 => -3 / 25
    | 0, 2 | 0, 3 | 1, 2 | 1, 3 => 3 / 25
    | 2, 0 | 2, 1 | 3, 0 | 3, 1 => 2 / 25
    | 2, 2 | 3, 3 => 159 / 200
    | 2, 3 | 3, 2 => 9 / 200
    | _, _ => 0

/-- Exact rational inverse `(I - P + W)^(-1)` for star `S_4 = twoRunCode 3 1`. -/
def fundInvStar4 : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 | 1, 1 | 2, 2 => 11 / 12
    | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => -1 / 12
    | 0, 3 | 1, 3 | 2, 3 => 1 / 4
    | 3, 0 | 3, 1 | 3, 2 => 1 / 12
    | 3, 3 => 3 / 4
    | _, _ => 0

/-- Exact rational inverse `(I - P + W)^(-1)` for paw `pineappleCode 4 2`. -/
def fundInvPaw : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 | 1, 1 => 83 / 96
    | 0, 1 | 1, 0 => 19 / 96
    | 0, 2 | 1, 2 => -7 / 64
    | 0, 3 | 1, 3 => 3 / 64
    | 2, 0 | 2, 1 => -7 / 32
    | 2, 2 => 65 / 64
    | 2, 3 => 27 / 64
    | 3, 0 | 3, 1 => 1 / 32
    | 3, 2 => 9 / 64
    | 3, 3 => 51 / 64
    | _, _ => 0

/-- Exact rational cross-check of Breen et al. (2025, Theorem 3.8) on all four
connected threshold graphs of order 4 (`K_4`, diamond `K_4 - e`, star `S_4`,
and paw `P(4, 2)`): for each graph, `Z = (I - P + W)^(-1)` is inverted exactly
over `ℚ` and satisfies `tr(Z) - 1 = kemenyCode`, with strict ordering
`9/4 < 47/20 < 5/2 < 61/24`. -/
theorem kemeny_order4_fundamental_matrix_crosscheck :
    (kemenyFundamentalOp (n := 4) (twoRunCode 1 3) * fundInvK4 = 1 ∧
      Matrix.trace fundInvK4 - 1 = kemenyCode (twoRunCode 1 3) ∧
      kemenyCode (twoRunCode 1 3) = 9 / 4) ∧
    (kemenyFundamentalOp (n := 4) (twoRunCode 2 2) * fundInvDiamond = 1 ∧
      Matrix.trace fundInvDiamond - 1 = kemenyCode (twoRunCode 2 2) ∧
      kemenyCode (twoRunCode 2 2) = 47 / 20) ∧
    (kemenyFundamentalOp (n := 4) (twoRunCode 3 1) * fundInvStar4 = 1 ∧
      Matrix.trace fundInvStar4 - 1 = kemenyCode (twoRunCode 3 1) ∧
      kemenyCode (twoRunCode 3 1) = 5 / 2) ∧
    (kemenyFundamentalOp (n := 4) (pineappleCode 4 2) * fundInvPaw = 1 ∧
      Matrix.trace fundInvPaw - 1 = kemenyCode (pineappleCode 4 2) ∧
      kemenyCode (pineappleCode 4 2) = 61 / 24) ∧
    kemenyCode (twoRunCode 1 3) < kemenyCode (twoRunCode 2 2) ∧
    kemenyCode (twoRunCode 2 2) < kemenyCode (twoRunCode 3 1) ∧
    kemenyCode (twoRunCode 3 1) < kemenyCode (pineappleCode 4 2) := by
  decide +kernel

/-- Search strictly below `hi` for the greatest positive index `i > 0` whose
bit in `c` equals `target`. -/
def lastIndexBefore (c : List Bool) (target : Bool) : ℕ → Option ℕ
  | 0 => none
  | k + 1 =>
    if k = 0 then none
    else if GetElem?.getElem? c k = some target then some k
    else lastIndexBefore c target k

/-- General rightmost-interior-zero selector on arbitrary creation codes:
returns the greatest index `i > 0` with `c[i]? = some false` that precedes
some `true` bit strictly before the final index `c.length - 1`. -/
def lastInteriorZero (c : List Bool) : Option ℕ :=
  match lastIndexBefore c true (c.length - 1) with
  | none => none
  | some j => lastIndexBefore c false j

/-- Flip the bit at index `i` of `c` (leaving `c` unchanged if out of bounds). -/
def flipAt (c : List Bool) (i : ℕ) : List Bool :=
  match GetElem?.getElem? c i with
  | none => c
  | some b => c.take i ++ [!b] ++ c.drop (i + 1)

/-- Delete the bit at index `i` (when `i + 1 < c.length`) and re-insert it
immediately before the final element of `c`. -/
def slideBeforeLast (c : List Bool) (i : ℕ) : List Bool :=
  match GetElem?.getElem? c i, c.reverse.head? with
  | some b, some last =>
    if i + 1 < c.length then
      c.take i ++ (c.drop (i + 1)).take (c.length - 2 - i) ++ [b, last]
    else c
  | _, _ => c

/-- General local-ascent predicate on arbitrary creation codes: `c` admits a
rightmost interior zero `i` such that either flipping bit `i` (`flipAt c i`)
or sliding bit `i` immediately before the final hub (`slideBeforeLast c i`)
strictly increases `kemenyCode`. -/
def InteriorZeroAscent (c : List Bool) : Prop :=
  match lastInteriorZero c with
  | none => False
  | some i =>
    kemenyCode c < kemenyCode (flipAt c i) ∨
      kemenyCode c < kemenyCode (slideBeforeLast c i)

/-- Six-run 8-vertex witness `01010001`: exceeds the literal printed exponents
of arXiv:2310.08552 v1 Proposition 3.15 / Conjecture 3.16 (`887/130` and
`673/102`), while still strictly below `pineappleCode 8 3` (`139/20`), so
Conjecture 3.13 stands at `n = 8`. -/
def sixRunWitness8 : List Bool :=
  [false, true, false, true, false, false, false, true]

/-- Six-run 34-vertex counterexample `0 1^20 0^10 1 0 1` demonstrating why the
general rightmost-interior-zero flip-or-slide rule fails at 6 alternating runs. -/
def sixRunCounterexample34 : List Bool :=
  [false] ++ List.replicate 20 true ++ List.replicate 10 false ++ [true, false, true]

/-- Flipping the rightmost interior zero (index 30) of `sixRunCounterexample34` to `1`. -/
def sixRunFlip34 : List Bool :=
  [false] ++ List.replicate 20 true ++ List.replicate 9 false ++ [true, true, false, true]

/-- Sliding the rightmost interior zero (index 30) of `sixRunCounterexample34`
immediately before the final hub `1`. -/
def sixRunSlide34 : List Bool :=
  [false] ++ List.replicate 20 true ++ List.replicate 9 false ++ [true, false, false, true]

/-- Concrete exact numerical witnesses at orders `n = 5`, `n = 8` (qualifying
arXiv:2310.08552 v1 Conjecture 3.16 while preserving Conjecture 3.13), `n = 42`,
and `n = 34` (certifying that `lastInteriorZero` selects index 30 on the 6-run
witness, where both `flipAt` and `slideBeforeLast` strictly decrease
`kemenyCode`, and selects index 1 on the 4-run control `fourRunCode 2 19 12 1`). -/
theorem kemeny_concrete_witnesses_n5_n42_and_sixRun_counterexample :
    (kemenyCode (fourRunCode 2 1 1 1) = 85 / 24 ∧
      kemenyCode (pineappleCode 5 3) = 7 / 2 ∧
      kemenyCode (pineappleCode 5 1) = 7 / 2 ∧
      kemenyCode (pineappleCode 5 2) = 11 / 3 ∧
      kemenyCode (pineappleCode 5 3) < kemenyCode (fourRunCode 2 1 1 1) ∧
      kemenyCode (fourRunCode 2 1 1 1) < kemenyCode (pineappleCode 5 2)) ∧
    (kemenyCode (pineappleCode 42 8) = 17915 / 414 ∧
      kemenyCode (fourRunCode 2 7 32 1) = 8213 / 190 ∧
      kemenyCode (pineappleCode 42 8) - kemenyCode (fourRunCode 2 7 32 1) = 917 / 19665) ∧
    (sixRunCounterexample34.length = 34 ∧
      kemenyCode sixRunCounterexample34 = 13650173 / 415932 ∧
      kemenyCode sixRunFlip34 = 655621 / 20064 ∧
      kemenyCode sixRunSlide34 = 2197945 / 66976 ∧
      kemenyCode (pineappleCode 34 21) = 58825 / 1782 ∧
      kemenyCode sixRunFlip34 < kemenyCode sixRunCounterexample34 ∧
      kemenyCode sixRunSlide34 < kemenyCode sixRunCounterexample34 ∧
      kemenyCode sixRunCounterexample34 < kemenyCode (pineappleCode 34 21)) ∧
    (lastInteriorZero sixRunCounterexample34 = some 30 ∧
      flipAt sixRunCounterexample34 30 = sixRunFlip34 ∧
      slideBeforeLast sixRunCounterexample34 30 = sixRunSlide34 ∧
      lastInteriorZero (fourRunCode 2 19 12 1) = some 1 ∧
      flipAt (fourRunCode 2 19 12 1) 1 = fourRunCode 1 20 12 1 ∧
      slideBeforeLast (fourRunCode 2 19 12 1) 1 = fourRunCode 1 19 13 1) ∧
    (kemenyCode sixRunWitness8 = 137 / 20 ∧
      kemenyCode (pineappleCode 8 4) = 887 / 130 ∧
      kemenyCode (pineappleCode 8 5) = 673 / 102 ∧
      kemenyCode (pineappleCode 8 3) = 139 / 20 ∧
      kemenyCode (pineappleCode 8 4) < kemenyCode sixRunWitness8 ∧
      kemenyCode (pineappleCode 8 5) < kemenyCode sixRunWitness8 ∧
      kemenyCode sixRunWitness8 < kemenyCode (pineappleCode 8 3)) := by
  have hn5 :
      kemenyCode (fourRunCode 2 1 1 1) = 85 / 24 ∧
      kemenyCode (pineappleCode 5 3) = 7 / 2 ∧
      kemenyCode (pineappleCode 5 1) = 7 / 2 ∧
      kemenyCode (pineappleCode 5 2) = 11 / 3 := by
    decide +kernel
  have hn8 :
      kemenyCode sixRunWitness8 = 137 / 20 ∧
      kemenyCode (pineappleCode 8 4) = 887 / 130 ∧
      kemenyCode (pineappleCode 8 5) = 673 / 102 ∧
      kemenyCode (pineappleCode 8 3) = 139 / 20 ∧
      kemenyCode (pineappleCode 8 4) < kemenyCode sixRunWitness8 ∧
      kemenyCode (pineappleCode 8 5) < kemenyCode sixRunWitness8 ∧
      kemenyCode sixRunWitness8 < kemenyCode (pineappleCode 8 3) := by
    decide +kernel
  have hsel :
      lastInteriorZero sixRunCounterexample34 = some 30 ∧
      flipAt sixRunCounterexample34 30 = sixRunFlip34 ∧
      slideBeforeLast sixRunCounterexample34 30 = sixRunSlide34 ∧
      lastInteriorZero (fourRunCode 2 19 12 1) = some 1 ∧
      flipAt (fourRunCode 2 19 12 1) 1 = fourRunCode 1 20 12 1 ∧
      slideBeforeLast (fourRunCode 2 19 12 1) 1 = fourRunCode 1 19 13 1 := by
    decide +kernel
  have hp42 : kemenyCode (pineappleCode 42 8) = 17915 / 414 := by
    rw [pineappleCode_eq_fourRun, kemenyCode_fourRun_exact 1 7 33 1 (by omega) (by omega) (by omega) (by omega)]
    unfold fourRunNum fourRunDen fourRunVol
    norm_num
  have hc42 : kemenyCode (fourRunCode 2 7 32 1) = 8213 / 190 := by
    rw [kemenyCode_fourRun_exact 2 7 32 1 (by omega) (by omega) (by omega) (by omega)]
    unfold fourRunNum fourRunDen fourRunVol
    norm_num
  have hp34 : kemenyCode (pineappleCode 34 21) = 58825 / 1782 := by
    rw [pineappleCode_eq_fourRun, kemenyCode_fourRun_exact 1 20 12 1 (by omega) (by omega) (by omega) (by omega)]
    unfold fourRunNum fourRunDen fourRunVol
    norm_num
  have h6orig : kemenyCode sixRunCounterexample34 = 13650173 / 415932 := by
    have htail : sixRunCounterexample34.tail =
        List.replicate 20 true ++ (List.replicate 10 false ++ [true, false, true]) := by
      simp [sixRunCounterexample34]
    have hvol : codeVolume sixRunCounterexample34 = 548 := by
      rw [codeVolume, htail, codeVolumeFrom_replicate_true, codeVolumeFrom_replicate_false]
      norm_num [codeVolumeFrom]
    have hlen : sixRunCounterexample34.tail.length = 33 := by
      rw [htail]; simp
    have hcnt : sixRunCounterexample34.tail.count true = 22 := by
      rw [htail]; simp
    rw [kemenyCode, hlen, hcnt, hvol]
    rw [htail, kemenyLoop_replicate_true _ 1 22 0 20 _ (by omega),
      kemenyLoop_replicate_false]
    norm_num [kemenyLoop, kemenyStep]
  have h6flip : kemenyCode sixRunFlip34 = 655621 / 20064 := by
    have htail : sixRunFlip34.tail =
        List.replicate 20 true ++ (List.replicate 9 false ++ [true, true, false, true]) := by
      simp [sixRunFlip34]
    have hvol : codeVolume sixRunFlip34 = 608 := by
      rw [codeVolume, htail, codeVolumeFrom_replicate_true, codeVolumeFrom_replicate_false]
      norm_num [codeVolumeFrom]
    have hlen : sixRunFlip34.tail.length = 33 := by
      rw [htail]; simp
    have hcnt : sixRunFlip34.tail.count true = 23 := by
      rw [htail]; simp
    rw [kemenyCode, hlen, hcnt, hvol]
    rw [htail, kemenyLoop_replicate_true _ 1 23 0 20 _ (by omega),
      kemenyLoop_replicate_false]
    norm_num [kemenyLoop, kemenyStep]
  have h6slide : kemenyCode sixRunSlide34 = 2197945 / 66976 := by
    have htail : sixRunSlide34.tail =
        List.replicate 20 true ++ (List.replicate 9 false ++ [true, false, false, true]) := by
      simp [sixRunSlide34]
    have hvol : codeVolume sixRunSlide34 = 546 := by
      rw [codeVolume, htail, codeVolumeFrom_replicate_true, codeVolumeFrom_replicate_false]
      norm_num [codeVolumeFrom]
    have hlen : sixRunSlide34.tail.length = 33 := by
      rw [htail]; simp
    have hcnt : sixRunSlide34.tail.count true = 22 := by
      rw [htail]; simp
    rw [kemenyCode, hlen, hcnt, hvol]
    rw [htail, kemenyLoop_replicate_true _ 1 22 0 20 _ (by omega),
      kemenyLoop_replicate_false]
    norm_num [kemenyLoop, kemenyStep]
  refine ⟨⟨hn5.1, hn5.2.1, hn5.2.2.1, hn5.2.2.2, by rw [hn5.1, hn5.2.1]; norm_num,
      by rw [hn5.1, hn5.2.2.2]; norm_num⟩,
    ⟨hp42, hc42, by rw [hp42, hc42]; norm_num⟩,
    ⟨by simp [sixRunCounterexample34], h6orig, h6flip, h6slide, hp34,
      by rw [h6flip, h6orig]; norm_num,
      by rw [h6slide, h6orig]; norm_num,
      by rw [h6orig, hp34]; norm_num⟩,
    hsel, hn8⟩

/-- Unit real conductance function on `Fin n` induced by `code` (realizes the
full threshold graph when `n = code.length`; truncates for `n < code.length`
and leaves vertices at indices `>= code.length` isolated for `n > code.length`). -/
noncomputable def codeConductance {n : ℕ} (code : List Bool) (i j : Fin n) : ℝ :=
  if i ≠ j ∧ code[max i.val j.val]? = some true then 1 else 0

/-- Undirected loopless `WeightedGraph` on `Fin n` realizing creation code
`code` on its intended domain `n = code.length`. -/
noncomputable def thresholdWeightedGraphOn (n : ℕ) (code : List Bool) : WeightedGraph (Fin n) where
  w := codeConductance code
  nonneg i j := by unfold codeConductance; split_ifs <;> norm_num
  symm i j := by
    unfold codeConductance
    by_cases h1 : i ≠ j ∧ code[max i.val j.val]? = some true
    · have h2 : j ≠ i ∧ code[max j.val i.val]? = some true :=
        ⟨h1.1.symm, by rw [max_comm]; exact h1.2⟩
      simp [h1, h2]
    · have h2 : ¬ (j ≠ i ∧ code[max j.val i.val]? = some true) := by
        intro h; exact h1 ⟨h.1.symm, by rw [max_comm]; exact h.2⟩
      simp [h1, h2]
  loopless i := by simp [codeConductance]

/-- Undirected loopless `WeightedGraph` on `Fin code.length` realizing `code`. -/
noncomputable def thresholdWeightedGraph (code : List Bool) : WeightedGraph (Fin code.length) :=
  thresholdWeightedGraphOn code.length code

private theorem codeVolumeFrom_eq_double_fin_sum (idx : ℕ) (cs : List Bool) :
    (codeVolumeFrom idx cs : ℝ) =
      2 * ∑ j : Fin cs.length, if cs[j.val]? = some true then ((idx + j.val : ℕ) : ℝ) else 0 := by
  induction cs generalizing idx with
  | nil => simp [codeVolumeFrom]
  | cons b rest ih =>
    rw [codeVolumeFrom, Nat.cast_add, ih (idx + 1)]
    have hsum :
        (∑ j : Fin (b :: rest).length, if (b :: rest)[j.val]? = some true then ((idx + j.val : ℕ) : ℝ) else 0) =
        (if b = true then (idx : ℝ) else 0) +
          ∑ j : Fin rest.length, if rest[j.val]? = some true then ((idx + 1 + j.val : ℕ) : ℝ) else 0 := by
      change (∑ j : Fin (rest.length + 1),
          if (b :: rest)[j.val]? = some true then ((idx + j.val : ℕ) : ℝ) else 0) = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hidx : idx + (j.val + 1) = idx + 1 + j.val := by omega
      rw [hidx]
    rw [hsum]
    cases b with
    | false => simp
    | true => simp; ring

private theorem fin_card_lt_val {n : ℕ} (j : Fin n) :
    (∑ i : Fin n, if i.val < j.val then (1 : ℝ) else 0) = (j.val : ℝ) := by
  have h1 : (∑ i : Fin n, if i.val < j.val then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun i : Fin n => i.val < j.val)).card : ℝ) := by
    rw [Finset.sum_boole]
  rw [h1]
  have hcard : (Finset.univ.filter (fun i : Fin n => i.val < j.val)).card = j.val := by
    have hbij : (Finset.univ.filter (fun i : Fin n => i.val < j.val)).card = (Finset.range j.val).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro m hm
        have hmj : m < j.val := Finset.mem_range.mp hm
        exact ⟨⟨m, lt_trans hmj j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmj⟩, rfl⟩
    rw [hbij, Finset.card_range]
  exact_mod_cast hcard

/-- Transfer target (`XFER.W14K4R.DIRICHLET`): for every threshold creation code
`code`, the `WeightedGraph` Laplacian is symmetric, annihilates constants,
matches `weightedDirichletN` via `WeightedGraph.dirichlet_quadratic_form`, and
has exact total degree volume `(codeVolume code : ℝ)`. -/
theorem threshold_graph_laplacian_dirichlet_and_volume (code : List Bool)
    (x : Fin code.length → ℝ) :
    let G := thresholdWeightedGraph code
    G.laplacian.IsSymm ∧
    G.laplacian *ᵥ (fun _ => (1 : ℝ)) = 0 ∧
    x ⬝ᵥ (G.laplacian *ᵥ x) = weightedDirichletN (codeConductance code) x ∧
    (∑ i : Fin code.length, G.deg i) = (codeVolume code : ℝ) := by
  dsimp only
  refine ⟨(thresholdWeightedGraph code).laplacian_isSymm,
    (thresholdWeightedGraph code).laplacian_mulVec_ones,
    (thresholdWeightedGraph code).dirichlet_quadratic_form x, ?_⟩
  simp only [WeightedGraph.deg, thresholdWeightedGraph, thresholdWeightedGraphOn]
  have hsplit : ∀ i j : Fin code.length,
      codeConductance code i j =
        (if i.val < j.val ∧ code[j.val]? = some true then (1 : ℝ) else 0) +
        (if j.val < i.val ∧ code[i.val]? = some true then (1 : ℝ) else 0) := by
    intro i j
    unfold codeConductance
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmax : max i.val j.val = j.val := max_eq_right hlt.le
        have hnot : ¬ j.val < i.val := by omega
        simp [hij, hmax, hlt, hnot]
      · have hmax : max i.val j.val = i.val := max_eq_left hgt.le
        have hnot : ¬ i.val < j.val := by omega
        simp [hij, hmax, hgt, hnot]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap :
      (∑ i : Fin code.length, ∑ j : Fin code.length,
        if j.val < i.val ∧ code[i.val]? = some true then (1 : ℝ) else 0) =
      ∑ i : Fin code.length, ∑ j : Fin code.length,
        if i.val < j.val ∧ code[j.val]? = some true then (1 : ℝ) else 0 :=
    Finset.sum_comm
  rw [hswap, ← two_mul, Finset.sum_comm]
  have hinner : ∀ j : Fin code.length,
      (∑ i : Fin code.length, if i.val < j.val ∧ code[j.val]? = some true then (1 : ℝ) else 0) =
        if code[j.val]? = some true then (j.val : ℝ) else 0 := by
    intro j
    by_cases hb : code[j.val]? = some true
    · simp only [hb, and_true, ↓reduceIte]
      exact fin_card_lt_val j
    · have hzero : ∀ i : Fin code.length,
          (if i.val < j.val ∧ code[j.val]? = some true then (1 : ℝ) else 0) = 0 :=
        fun i => ite_eq_right (fun h => hb h.2)
      simp_rw [hzero]
      rw [Finset.sum_const_zero, ite_eq_right hb]
  simp_rw [hinner]
  cases code with
  | nil => simp [codeVolume, codeVolumeFrom]
  | cons b rest =>
    rw [codeVolume, List.tail_cons, codeVolumeFrom_eq_double_fin_sum 1 rest]
    congr 1
    change (∑ j : Fin (rest.length + 1),
        if (b :: rest)[j.val]? = some true then (j.val : ℝ) else 0) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, ite_self, zero_add, Fin.val_succ,
      List.getElem?_cons_succ]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hidx : (j.val + 1 : ℕ) = 1 + j.val := by omega
    rw [hidx]

/-- Transfer target (`XFER.W14K4R.GAPMONO`): pointwise bit dominance between two
same-length creation codes weakly orders the combinatorial Rayleigh spectral
gap (`<=`). Note that edge addition can preserve the gap equally (for instance
`fourRunCode 2 1 2 1` to `fourRunCode 1 2 2 1` keeps combinatorial gap `1 = 1`),
and characterizing which edge additions increase `kemenyCode` remains subtle
(for instance adding edges from `S_4` to `K_4` raises combinatorial gap `1` to
`4` while lowering `kemenyCode` from `5/2` to `9/4`, whereas large-`s`
`p`-reduction weakly raises the gap while strictly raising `kemenyCode`). -/
theorem threshold_edge_dominance_spectral_gap_mono {n : ℕ} (c₁ c₂ : List Bool)
    (hdom : ∀ k < n, c₁[k]? = some true → c₂[k]? = some true) :
    weightedSpectralGapN (I := Fin n) (codeConductance c₁) ≤
      weightedSpectralGapN (I := Fin n) (codeConductance c₂) := by
  apply weightedSpectralGapN_mono
  · intro i j
    unfold codeConductance
    split_ifs <;> norm_num
  · intro i j
    unfold codeConductance
    by_cases h : i ≠ j ∧ c₁[max i.val j.val]? = some true
    · have hlt : max i.val j.val < n := max_lt i.isLt j.isLt
      have h2 : i ≠ j ∧ c₂[max i.val j.val]? = some true := ⟨h.1, hdom _ hlt h.2⟩
      simp [h, h2]
    · split_ifs <;> simp_all

/-- Explicit Walsh-Hadamard orthogonal modal coordinates on `Fin 4`. -/
noncomputable def whEntry (i j : Fin 4) : ℝ :=
  match i.val, j.val with
  | 0, _ => 1 / 2
  | 1, 0 | 1, 2 => 1 / 2
  | 1, 1 | 1, 3 => -1 / 2
  | 2, 0 | 2, 1 => 1 / 2
  | 2, 2 | 2, 3 => -1 / 2
  | 3, 0 | 3, 3 => 1 / 2
  | 3, 1 | 3, 2 => -1 / 2
  | _, _ => 0

/-- Orthogonal Walsh-Hadamard linear transform on `Fin 4 → ℝ`. -/
noncomputable def whTransform (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => ∑ j : Fin 4, whEntry i j * x j

private theorem whTransform_involutive (x : Fin 4 → ℝ) : whTransform (whTransform x) = x := by
  funext i
  fin_cases i <;> simp [whTransform, whEntry, Fin.sum_univ_four] <;> ring

/-- Public Walsh-Hadamard `OrthogonalModeBasis (Fin 4)` diagonalizing `K_4`. -/
noncomputable def whOrthogonalBasis : OrthogonalModeBasis (Fin 4) where
  coords :=
    { toFun := whTransform
      map_add' := fun x y => by
        funext i
        simp only [whTransform, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        funext i
        simp only [whTransform, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      invFun := whTransform
      left_inv := whTransform_involutive
      right_inv := whTransform_involutive }
  orthogonal := fun x y => by
    simp [dotProduct, whTransform, whEntry, Fin.sum_univ_four]
    ring

/-- Normalized-Laplacian eigenvalues of `K_4` in the Walsh-Hadamard basis:
`0` on the constant mode and `4/3` on all three modes orthogonal to constants. -/
noncomputable def k4NormalizedEigs (i : Fin 4) : ℝ :=
  if i = 0 then 0 else 4 / 3

private theorem whOrthogonalBasis_applyModes_apply (d x : Fin 4 → ℝ) (i : Fin 4) :
    whOrthogonalBasis.applyModes d x i = ∑ j : Fin 4, whEntry i j * (d j * whTransform x j) := rfl

/-- Transfer target (`XFER.W14K4R.RAYLEIGH`): in the Walsh-Hadamard
`OrthogonalModeBasis`, the normalized Laplacian `(1 / 3) • L_{K_4}` of `K_4`
(`twoRunCode 1 3`) acts diagonally with eigenvalues `(0, 4/3, 4/3, 4/3)`;
restricting to the subspace orthogonal to constants raises the exact Rayleigh
minimum to `4/3`, and the reciprocal eigenvalue sum matches
`kemenyCode (twoRunCode 1 3) = 9/4`. -/
theorem complete_graph_four_spectral_kemeny_exact :
    (∀ x : Fin 4 → ℝ,
      whOrthogonalBasis.applyModes k4NormalizedEigs x =
        (1 / 3 : ℝ) • ((thresholdWeightedGraphOn 4 (twoRunCode 1 3)).laplacian *ᵥ x) ∧
      x ⬝ᵥ whOrthogonalBasis.applyModes k4NormalizedEigs x =
        ∑ i : Fin 4, k4NormalizedEigs i * (whOrthogonalBasis.coords x i) ^ 2) ∧
    IsLeast {r | ∃ x : Fin 4 → ℝ, x ≠ 0 ∧
        (∀ i ∉ ({i : Fin 4 | i ≠ 0} : Set (Fin 4)), whOrthogonalBasis.coords x i = 0) ∧
        (x ⬝ᵥ whOrthogonalBasis.applyModes k4NormalizedEigs x) / l2Sq x = r} (4 / 3) ∧
    (∑ i ∈ Finset.univ.erase (0 : Fin 4), (1 / k4NormalizedEigs i)) =
      (kemenyCode (twoRunCode 1 3) : ℝ) := by
  have hact : ∀ x : Fin 4 → ℝ,
      whOrthogonalBasis.applyModes k4NormalizedEigs x =
        (1 / 3 : ℝ) • ((thresholdWeightedGraphOn 4 (twoRunCode 1 3)).laplacian *ᵥ x) := by
    intro x
    funext i
    rw [whOrthogonalBasis_applyModes_apply, Pi.smul_apply, smul_eq_mul,
      WeightedGraph.laplacian_mulVec_apply]
    fin_cases i <;>
      simp [whTransform, whEntry, k4NormalizedEigs, thresholdWeightedGraphOn, codeConductance,
        twoRunCode, Fin.sum_univ_four] <;> ring
  have hjump := (spectral_rayleigh_posDef_and_subspace_jump whOrthogonalBasis k4NormalizedEigs).2
    ({i : Fin 4 | i ≠ 0}) (1 : Fin 4) (by decide) (fun i hi => by
      simp only [Set.mem_ofPred_eq] at hi
      simp [k4NormalizedEigs, hi])
  have hsum : (∑ i ∈ Finset.univ.erase (0 : Fin 4), (1 / k4NormalizedEigs i)) =
      (kemenyCode (twoRunCode 1 3) : ℝ) := by
    have hk4 : kemenyCode (twoRunCode 1 3) = 9 / 4 := kemeny_order4_fundamental_matrix_crosscheck.1.2.2
    rw [hk4]
    have hcalc : (∑ i ∈ Finset.univ.erase (0 : Fin 4), (1 / k4NormalizedEigs i)) = 9 / 4 := by
      have hset : Finset.univ.erase (0 : Fin 4) = ({1, 2, 3} : Finset (Fin 4)) := by decide
      rw [hset]
      norm_num [k4NormalizedEigs]
    rw [hcalc]
    norm_num
  exact ⟨fun x => ⟨hact x, whOrthogonalBasis.quadratic k4NormalizedEigs x⟩,
    by simpa [k4NormalizedEigs] using hjump, hsum⟩

/-- Leaf-constant vector `(a, a, a, b)` on `S_4` (leaves `0, 1, 2`, hub `3`). -/
def leafConstVec (a b : ℚ) : Fin 4 → ℚ :=
  fun i => if i = 3 then b else a

/-- Nonzero eigenvalues `(1, 1, 2)` of the `S_4` random-walk Laplacian `I - P_(S_4)`. -/
def star4NonzeroWalkEigs (i : Fin 3) : ℚ :=
  if i = 2 then 2 else 1

/-- Explicit basis of nonzero-eigenvalue eigenvectors of `I - P_(S_4)`:
two leaf-difference modes `(1, -1, 0, 0)` and `(1, 1, -2, 0)` (eigenvalue `1`)
and the alternating leaf-vs-hub mode `(1, 1, 1, -1)` (eigenvalue `2`). -/
def star4ModeVec (i : Fin 3) : Fin 4 → ℚ :=
  match i.val with
  | 0 => fun j => match j.val with | 0 => 1 | 1 => -1 | _ => 0
  | 1 => fun j => match j.val with | 0 => 1 | 1 => 1 | 2 => -2 | _ => 0
  | _ => leafConstVec 1 (-1)

/-- Direct spectral derivation for the star `S_4 = twoRunCode 3 1`:
1. `I - P_(S_4)` acts on leaf-constant vectors `(a, a, a, b)` via the exact
   `2 x 2` block `[[1, -1], [-1, 1]]`.
2. `I - P_(S_4)` acts as the identity (eigenvalue `1`) on the 2-dimensional
   leaf-difference subspace `{v | v 3 = 0 ∧ v 0 + v 1 + v 2 = 0}`.
3. The three explicit vectors `star4ModeVec 0, 1, 2` are nonzero eigenvectors
   with eigenvalues `star4NonzeroWalkEigs = (1, 1, 2)`, and together with the
   constant vector `1` (eigenvalue `0`) form a linearly independent basis of `ℚ^4`.
4. `sym2x2_rayleigh_exact` certifies `lamMin2x2 1 (-1) 1 = 0`, and the sum of
   inverse nonzero eigenvalues matches `kemenyCode (twoRunCode 3 1) = 5/2`. -/
theorem star_four_quotient_block_rayleigh_exact :
    let L := kemenyWalkLaplacian (n := 4) (twoRunCode 3 1)
    (∀ a b : ℚ, L *ᵥ leafConstVec a b = leafConstVec (1 * a + (-1) * b) ((-1) * a + 1 * b)) ∧
    (∀ v : Fin 4 → ℚ, v 3 = 0 → v 0 + v 1 + v 2 = 0 → L *ᵥ v = v) ∧
    (∀ i : Fin 3, L *ᵥ star4ModeVec i = star4NonzeroWalkEigs i • star4ModeVec i ∧ star4ModeVec i ≠ 0) ∧
    (∀ c : Fin 4 → ℚ,
      c 0 • (fun _ => (1 : ℚ)) + c 1 • star4ModeVec 0 + c 2 • star4ModeVec 1 + c 3 • star4ModeVec 2 = 0 →
        c = 0) ∧
    lamMin2x2 1 (-1) 1 = 0 ∧
    (∀ x y : ℝ, 0 ≤ x ^ 2 - 2 * x * y + y ^ 2) ∧
    (∃ x y : ℝ, 0 < x ^ 2 + y ^ 2 ∧ 0 = x ^ 2 - 2 * x * y + y ^ 2) ∧
    (∑ i : Fin 3, (1 / (star4NonzeroWalkEigs i : ℝ))) = (kemenyCode (twoRunCode 3 1) : ℝ) := by
  dsimp only
  have hdegS4 : ∀ j : Fin 4, codeDegQ (n := 4) (twoRunCode 3 1) j = if j = 3 then 3 else 1 := by
    decide +kernel
  have hblock : ∀ a b : ℚ,
      kemenyWalkLaplacian (n := 4) (twoRunCode 3 1) *ᵥ leafConstVec a b =
        leafConstVec (1 * a + (-1) * b) ((-1) * a + 1 * b) := by
    intro a b
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, kemenyWalkLaplacian, Matrix.of_apply,
      hdegS4]
    fin_cases i <;> simp [codeAdjQ, twoRunCode, leafConstVec]
    ring
  have hleafDiff : ∀ v : Fin 4 → ℚ, v 3 = 0 → v 0 + v 1 + v 2 = 0 →
      kemenyWalkLaplacian (n := 4) (twoRunCode 3 1) *ᵥ v = v := by
    intro v hv3 hvsum
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, kemenyWalkLaplacian, Matrix.of_apply,
      hdegS4]
    fin_cases i <;> simp [codeAdjQ, twoRunCode, hv3]
    linarith
  have heigs : ∀ i : Fin 3,
      kemenyWalkLaplacian (n := 4) (twoRunCode 3 1) *ᵥ star4ModeVec i =
        star4NonzeroWalkEigs i • star4ModeVec i ∧ star4ModeVec i ≠ 0 := by
    intro i
    fin_cases i
    · refine ⟨?_, by intro h; have h0 := congrFun h 0; norm_num [star4ModeVec] at h0⟩
      have h1 := hleafDiff (star4ModeVec 0) (by decide) (by norm_num [star4ModeVec])
      simpa [star4NonzeroWalkEigs] using h1
    · refine ⟨?_, by intro h; have h0 := congrFun h 0; norm_num [star4ModeVec] at h0⟩
      have h1 := hleafDiff (star4ModeVec 1) (by decide) (by norm_num [star4ModeVec])
      simpa [star4NonzeroWalkEigs] using h1
    · refine ⟨?_, by intro h; have h0 := congrFun h 0; norm_num [star4ModeVec, leafConstVec] at h0⟩
      change kemenyWalkLaplacian (n := 4) (twoRunCode 3 1) *ᵥ leafConstVec 1 (-1) = _
      rw [hblock 1 (-1)]
      decide +kernel
  have hindep : ∀ c : Fin 4 → ℚ,
      c 0 • (fun _ => (1 : ℚ)) + c 1 • star4ModeVec 0 + c 2 • star4ModeVec 1 + c 3 • star4ModeVec 2 = 0 →
        c = 0 := by
    intro c hc
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    have h2 := congrFun hc 2
    have h3 := congrFun hc 3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, star4ModeVec, leafConstVec,
      Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    funext j
    fin_cases j <;> simp <;> linarith
  have hray := sym2x2_rayleigh_exact 1 (-1) 1
  have hlam : lamMin2x2 1 (-1) 1 = 0 := by
    unfold lamMin2x2
    have hsq : Real.sqrt ((1 - 1 : ℝ) ^ 2 + 4 * (-1 : ℝ) ^ 2) = 2 := by
      rw [show (1 - 1 : ℝ) ^ 2 + 4 * (-1 : ℝ) ^ 2 = (2 : ℝ) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [hsq]
    norm_num
  rw [hlam] at hray
  have hs4 : kemenyCode (twoRunCode 3 1) = 5 / 2 := kemeny_order4_fundamental_matrix_crosscheck.2.2.1.2.2
  refine ⟨hblock, hleafDiff, heigs, hindep, hlam, ?_, ?_, ?_⟩
  · intro x y
    have h := hray.1 x y
    linarith
  · obtain ⟨x, y, hpos, heq⟩ := hray.2
    exact ⟨x, y, hpos, by linarith⟩
  · rw [hs4]
    simp [Fin.sum_univ_three, star4NonzeroWalkEigs]
    norm_num

/-- Non-trivial spectral relaxation times derived directly from the nonzero
eigenvalues of `I - P_(S_4)` (`star4NonzeroWalkEigs`) and `(1 / 3) • L_(K_4)`
(`k4NormalizedEigs`). -/
noncomputable def star4RelaxationTime (i : Fin 3) : ℝ :=
  1 / (star4NonzeroWalkEigs i : ℝ)

noncomputable def k4RelaxationTime (i : Fin 3) : ℝ :=
  1 / k4NormalizedEigs i.succ

/-- Transfer target (`XFER.W14K4R.MODESBUDGET`): Kemeny's constant prices the
exact sum of non-trivial inverse-eigenvalue relaxation times derived from
`I - P_(S_4)` (`star_four_quotient_block_rayleigh_exact`) and
`(1 / 3) • L_(K_4)` (`complete_graph_four_spectral_kemeny_exact`). Any finite
nonnegative mode budget strictly below `K(S_4) = 5/2` (respectively
`K(K_4) = 9/4`) must underfund at least one non-trivial spectral mode. -/
theorem kemeny_spectral_relaxation_budget_exclusion (E : BudgetedEnvelope (Fin 3)) :
    (E.budget < (kemenyCode (twoRunCode 3 1) : ℝ) → ∃ i, E.allocation i < star4RelaxationTime i) ∧
    (E.budget < (kemenyCode (twoRunCode 1 3) : ℝ) → ∃ i, E.allocation i < k4RelaxationTime i) := by
  have hsumS4 : (∑ i : Fin 3, star4RelaxationTime i) = (kemenyCode (twoRunCode 3 1) : ℝ) :=
    star_four_quotient_block_rayleigh_exact.2.2.2.2.2.2.2
  have hsumK4 : (∑ i : Fin 3, k4RelaxationTime i) = (kemenyCode (twoRunCode 1 3) : ℝ) := by
    have hk4 := complete_graph_four_spectral_kemeny_exact.2.2
    rw [← hk4]
    have hset : Finset.univ.erase (0 : Fin 4) = ({1, 2, 3} : Finset (Fin 4)) := by decide
    rw [hset]
    simp [Fin.sum_univ_three, k4RelaxationTime]
    ring
  constructor
  · intro hshort
    apply no_universal_escape E star4RelaxationTime
    rwa [hsumS4]
  · intro hshort
    apply no_universal_escape E k4RelaxationTime
    rwa [hsumK4]

/-- Length together with the final two optional bits of a creation code, read
from the end via `c.reverse` so singleton `[b]` yields `(1, none, some b)`. -/
def codeOrderAndSuffix (c : List Bool) : ℕ × Option Bool × Option Bool :=
  (c.length, GetElem?.getElem? c.reverse 1, GetElem?.getElem? c.reverse 0)

/-- Transfer target (`XFER.W14K4R.FIBERORDER`):
1. Vertex order alone cannot read out whether `kemenyCode` exceeds `8213/190`
   (witnessed at `n = 42` by `pineappleCode 42 8` vs `fourRunCode 2 7 32 1`).
2. Even vertex order together with the final two bits `(false, true)` cannot
   read out the general rightmost-interior-zero local-ascent predicate
   `InteriorZeroAscent` (witnessed at `n = 34` by the 4-run code
   `fourRunCode 2 19 12 1`, where `lastInteriorZero = some 1` and sliding
   strictly ascends by our all-orders theorem, versus the 6-run counterexample
   `sixRunCounterexample34`, where `lastInteriorZero = some 30` and both
   `flipAt` and `slideBeforeLast` strictly decrease `kemenyCode`). -/
theorem order_and_suffix_cannot_readout_local_ascent_or_kemeny_gap :
    (¬ ∃ readout : ℕ → Prop, ∀ c : List Bool, readout c.length ↔ 8213 / 190 < kemenyCode c) ∧
    (¬ ∃ readout : (ℕ × Option Bool × Option Bool) → Prop,
      ∀ c : List Bool, readout (codeOrderAndSuffix c) ↔ InteriorZeroAscent c) := by
  obtain ⟨_, ⟨hp42, hc42, _⟩, ⟨_, _, _, _, _, hltFlip, hltSlide, _⟩,
      ⟨h6idx, h6fl, h6sl, h4idx, _, h4sl⟩, _⟩ :=
    kemeny_concrete_witnesses_n5_n42_and_sixRun_counterexample
  constructor
  · apply no_readout_of_fiber_split (observe := List.length)
      (P := fun c => 8213 / 190 < kemenyCode c)
      (x := pineappleCode 42 8) (y := fourRunCode 2 7 32 1)
    · simp [pineappleCode, fourRunCode]
    · rw [hp42]; norm_num
    · rw [hc42]; norm_num
  · have h4asc : kemenyCode (fourRunCode 2 19 12 1) < kemenyCode (fourRunCode 1 19 13 1) := by
      simpa using kemenyCode_fourRun_p_reduction_small_s 2 19 12 (by omega) (by omega) (by omega) (by omega)
    apply no_readout_of_fiber_split
      (observe := codeOrderAndSuffix)
      (P := InteriorZeroAscent)
      (x := fourRunCode 2 19 12 1) (y := sixRunCounterexample34)
    · decide +kernel
    · unfold InteriorZeroAscent
      rw [h4idx]
      dsimp only
      rw [h4sl]
      exact Or.inr h4asc
    · unfold InteriorZeroAscent
      rw [h6idx]
      dsimp only
      rw [h6fl, h6sl]
      rintro (h1 | h2)
      · exact (lt_asymm hltFlip) h1
      · exact (lt_asymm hltSlide) h2

/-- Unit-restriction incidence sheaf of the 4-vertex star `S_4`
(`twoRunCode 3 1 = pineappleCode 4 1`) connecting leaves `0, 1, 2` to hub `3`. -/
def star4IncidenceSheaf : CellularSheaf (Fin 4) (Fin 3) where
  src := Fin.castSucc
  dst _ := (3 : Fin 4)
  wSrc _ := 1
  wDst _ := 1

/-- Transfer target (`XFER.W14K4R.INCIDENCE`): the star incidence sheaf `S_4`
satisfies exact Hodge kernel identification (`ker L = H0`), tree acyclicity
(`finrank H1 = 0`, `finrank H0 = 1`), and exact quadratic Dirichlet energy;
alongside it, the 34-vertex 6-run witness certifies that both
rightmost-interior-zero moves strictly decrease `kemenyCode`, marking the open
`>= 6`-run frontier of Breen et al. (2025) Conjecture 3.13. -/
theorem star_incidence_sheaf_harmonic_kernel_and_open_six_run_scope (x : Fin 4 → ℚ) :
    LinearMap.ker star4IncidenceSheaf.laplacian = star4IncidenceSheaf.H0 ∧
    Module.finrank ℚ star4IncidenceSheaf.H1 = 0 ∧
    Module.finrank ℚ star4IncidenceSheaf.H0 = 1 ∧
    (∑ v : Fin 4, x v * star4IncidenceSheaf.laplacian x v) =
      ∑ e : Fin 3, (x 3 - x e.castSucc) ^ 2 ∧
    kemenyCode sixRunFlip34 < kemenyCode sixRunCounterexample34 ∧
    kemenyCode sixRunSlide34 < kemenyCode sixRunCounterexample34 := by
  obtain ⟨_, hEuler, hHodge, hH1iff, _⟩ := star4IncidenceSheaf.sheaf_rank_nullity_and_harmonic_ker
  have hsurj : Function.Surjective star4IncidenceSheaf.coboundary := by
    intro y
    refine ⟨fun i => if h : i.val < 3 then -y ⟨i.val, h⟩ else 0, funext fun e => ?_⟩
    change 1 * (if h : (3 : Fin 4).val < 3 then -y ⟨3, h⟩ else 0) -
        1 * (if h : e.castSucc.val < 3 then -y ⟨e.castSucc.val, h⟩ else 0) = y e
    have h3 : ¬ ((3 : Fin 4).val < 3) := by decide
    have he : e.castSucc.val < 3 := e.isLt
    rw [dite_eq_right h3, dite_eq_left he]
    have heq : (⟨e.castSucc.val, he⟩ : Fin 3) = e := Fin.ext rfl
    rw [heq]
    ring
  have hH1 : Module.finrank ℚ star4IncidenceSheaf.H1 = 0 := hH1iff.mpr hsurj
  have hH0 : Module.finrank ℚ star4IncidenceSheaf.H0 = 1 := by
    simp only [Fintype.card_fin] at hEuler
    omega
  have hquad : (∑ v : Fin 4, x v * star4IncidenceSheaf.laplacian x v) =
      ∑ e : Fin 3, (x 3 - x e.castSucc) ^ 2 := by
    rw [star4IncidenceSheaf.laplacian_quadratic_form x]
    refine Finset.sum_congr rfl fun e _ => ?_
    change (1 * x 3 - 1 * x e.castSucc) ^ 2 = _
    ring
  obtain ⟨_, _, ⟨_, _, _, _, _, hltFlip, hltSlide, _⟩, _, _⟩ :=
    kemeny_concrete_witnesses_n5_n42_and_sixRun_counterexample
  exact ⟨hHodge, hH1, hH0, hquad, hltFlip, hltSlide⟩

/-! ## Part V. Six direct pruned transfers, monomorphic master, `#ddf_witness`, and audit -/

/-- Six direct pruned cross-layer transfers (`XFER.W14K4R.*`) spanning all four
transfer kinds (`forbids`, `prices`, `shapes`, `leavesOpen`). -/
def wave14ThresholdKemenyFourRunTransfers : List ConstraintTransfer :=
  [ ConstraintTransfer.ofNames "XFER.W14K4R.GAPMONO"
      .r1_disposition .r2_causalRole
      ``weightedSpectralGapN_mono ``threshold_edge_dominance_spectral_gap_mono .shapes
      ["a smaller combinatorial Rayleigh spectral gap after adding threshold edges"]
      "Pointwise creation-code bit dominance weakly orders unit conductances and combinatorial spectral gaps (<=); edge addition can preserve equality (e.g. (2,1,2,1) -> (1,2,2,1) keeps gap 1 = 1)."
      "Characterizing which threshold edge additions increase Kemeny's constant (for instance S_4 -> K_4 raises combinatorial gap 1 to 4 while lowering K from 5/2 to 9/4)."
      "Same-order threshold graphs under unit conductances."
  , ConstraintTransfer.ofNames "XFER.W14K4R.RAYLEIGH"
      .informationalQuantumSubstrate .r1_disposition
      ``spectral_rayleigh_posDef_and_subspace_jump ``complete_graph_four_spectral_kemeny_exact .shapes
      ["a Rayleigh quotient below 4/3 for (1/3) * L_(K_4) on the subspace orthogonal to constants"]
      "The Walsh-Hadamard basis diagonalizes (1/3) * L_(K_4) with exact minimum 4/3 on the subspace orthogonal to constants and reciprocal sum 9/4."
      "Closed-form orthogonal modal diagonalizations for higher-order non-regular threshold graphs."
      "Complete graph K_4 = twoRunCode 1 3 in exact Walsh-Hadamard modal coordinates."
  , ConstraintTransfer.ofNames "XFER.W14K4R.DIRICHLET"
      .r1_disposition .informationalQuantumSubstrate
      ``WeightedGraph.dirichlet_quadratic_form ``threshold_graph_laplacian_dirichlet_and_volume .prices
      ["a discrepancy between creation-code volume and combinatorial graph degree volume"]
      "Every threshold graph Laplacian has exact Dirichlet energy weightedDirichletN and exact degree volume codeVolume."
      "Formalizing the general all-codes random-walk hitting-time equivalence of Breen et al. (2025) Theorem 3.8 inside Lean."
      "Arbitrary finite binary threshold creation codes with unit edge weights."
  , ConstraintTransfer.ofNames "XFER.W14K4R.MODESBUDGET"
      .r4_regulatoryTarget .informationalQuantumSubstrate
      ``no_universal_escape ``kemeny_spectral_relaxation_budget_exclusion .prices
      ["funding every non-trivial spectral relaxation mode below Kemeny's constant"]
      "Inverse eigenvalues derived directly from I - P_(S_4) (1, 1, 1/2) and (1/3) * L_(K_4) (3/4, 3/4, 3/4) sum to 5/2 and 9/4; any smaller budget underfunds at least one mode."
      "Which spectral mode absorbs the shortfall."
      "Nonnegative finite mode-budget envelopes on the three non-constant modes."
  , ConstraintTransfer.ofNames "XFER.W14K4R.FIBERORDER"
      .r2_causalRole .r1_disposition
      ``no_readout_of_fiber_split ``order_and_suffix_cannot_readout_local_ascent_or_kemeny_gap .forbids
      ["reading Kemeny threshold crossing from order alone or general InteriorZeroAscent from order plus final two bits"]
      "Same-order fibers split strictly at n = 42 for value and at n = 34 for the general rightmost-interior-zero ascent predicate InteriorZeroAscent."
      "Global optimality across threshold graphs with six or more alternating runs."
      "Exact creation-code comparisons at orders 42 and 34."
  , ConstraintTransfer.ofNames "XFER.W14K4R.INCIDENCE"
      .informationalQuantumSubstrate .r2_causalRole
      ``CellularSheaf.sheaf_rank_nullity_and_harmonic_ker ``star_incidence_sheaf_harmonic_kernel_and_open_six_run_scope .leavesOpen
      ["a nontrivial harmonic first cohomology class on the star incidence sheaf S_4"]
      "The S_4 incidence sheaf has ker L = H0 of dimension 1, H1 = 0, and exact Dirichlet energy; alongside it, the 34-vertex 6-run witness shows both rightmost-interior-zero moves strictly decrease kemenyCode."
      "All-orders resolution of Breen et al. (2025) Conjecture 3.13 for connected threshold graphs with >= 6 alternating runs (arXiv v1 Conjecture 3.16's literal exponents are already exceeded at n = 8 by 01010001 with 137/20 > 887/130, while pineappleCode 8 3 attains 139/20)."
      "Rational unit-restriction incidence sheaf on S_4 alongside the 34-vertex 6-run witness." ]

theorem wave14_threshold_kemeny_four_run_transfers_verified :
    ConstraintTransfer.CatalogOk "XFER.W14K4R." 6 wave14ThresholdKemenyFourRunTransfers :=
  ConstraintTransfer.catalogOk_of_bool (by decide +kernel)

/-- Exhaustive exact verification over all `2^6 = 64` canonical connected
order-8 threshold creation codes (`false :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: [true]`):
`pineappleCode 8 3` (`01100001`, attaining `139 / 20`) is the unique strict
global maximizer of `kemenyCode` across all 64 canonical order-8 codes. -/
theorem kemeny_order8_unique_maximizer_pineapple3 :
    kemenyCode (pineappleCode 8 3) = 139 / 20 ∧
    ∀ b1 b2 b3 b4 b5 b6 : Bool,
      let c := [false, b1, b2, b3, b4, b5, b6, true]
      c = pineappleCode 8 3 ∨ kemenyCode c < kemenyCode (pineappleCode 8 3) := by
  refine ⟨by decide +kernel, ?_⟩
  intro b1 b2 b3 b4 b5 b6
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide +kernel

/-- Monomorphic bundle of all public results in Threshold Kemeny 2-Run and 4-Run Elimination. -/
def Wave14ThresholdKemenyFourRunResults : Prop :=
  type_of% codeVolumeFrom_replicate_false ∧
  type_of% codeVolumeFrom_replicate_true ∧
  type_of% kemenyLoop_replicate_false ∧
  type_of% kemenyLoop_replicate_true ∧
  type_of% kemeny_prefix_double_bound_and_eq_iff ∧
  type_of% kemeny_one_bit_nonpositive_w ∧
  type_of% kemeny_bit_sign_separation ∧
  type_of% pineappleCode_eq_star ∧
  type_of% pineappleCode_eq_fourRun ∧
  type_of% kemenyCode_twoRun_exact ∧
  type_of% kemenyCode_star_exact ∧
  type_of% kemenyCode_fourRun_exact ∧
  type_of% kemenyCode_twoRun_q2_dominated_by_star ∧
  type_of% kemenyCode_twoRun_ge3_dominated_by_fourRun ∧
  type_of% kemenyCode_fourRun_t_reduction ∧
  type_of% kemenyCode_fourRun_p_reduction_large_s ∧
  type_of% kemenyCode_fourRun_p_reduction_small_s ∧
  type_of% all_two_run_and_four_run_threshold_graphs_dominated_by_pineapple ∧
  type_of% four_named_threshold_subfamilies_strictly_dominated_by_pineapple ∧
  type_of% kemeny_order4_fundamental_matrix_crosscheck ∧
  type_of% kemeny_concrete_witnesses_n5_n42_and_sixRun_counterexample ∧
  type_of% threshold_graph_laplacian_dirichlet_and_volume ∧
  type_of% (@threshold_edge_dominance_spectral_gap_mono) ∧
  type_of% complete_graph_four_spectral_kemeny_exact ∧
  type_of% star_four_quotient_block_rayleigh_exact ∧
  type_of% kemeny_spectral_relaxation_budget_exclusion ∧
  type_of% order_and_suffix_cannot_readout_local_ascent_or_kemeny_gap ∧
  type_of% star_incidence_sheaf_harmonic_kernel_and_open_six_run_scope ∧
  type_of% wave14_threshold_kemeny_four_run_transfers_verified ∧
  type_of% kemeny_order8_unique_maximizer_pineapple3

/-- Monomorphic master theorem covering every public theorem of this module. -/
theorem wave14_threshold_kemeny_four_run_elimination_master :
    Wave14ThresholdKemenyFourRunResults :=
  ⟨codeVolumeFrom_replicate_false, codeVolumeFrom_replicate_true,
   kemenyLoop_replicate_false, kemenyLoop_replicate_true,
   kemeny_prefix_double_bound_and_eq_iff, kemeny_one_bit_nonpositive_w,
   kemeny_bit_sign_separation, pineappleCode_eq_star, pineappleCode_eq_fourRun,
   kemenyCode_twoRun_exact, kemenyCode_star_exact, kemenyCode_fourRun_exact,
   kemenyCode_twoRun_q2_dominated_by_star, kemenyCode_twoRun_ge3_dominated_by_fourRun,
   kemenyCode_fourRun_t_reduction, kemenyCode_fourRun_p_reduction_large_s,
   kemenyCode_fourRun_p_reduction_small_s,
   all_two_run_and_four_run_threshold_graphs_dominated_by_pineapple,
   four_named_threshold_subfamilies_strictly_dominated_by_pineapple,
   kemeny_order4_fundamental_matrix_crosscheck,
   kemeny_concrete_witnesses_n5_n42_and_sixRun_counterexample,
   threshold_graph_laplacian_dirichlet_and_volume,
   @threshold_edge_dominance_spectral_gap_mono,
   complete_graph_four_spectral_kemeny_exact,
   star_four_quotient_block_rayleigh_exact,
   kemeny_spectral_relaxation_budget_exclusion,
   order_and_suffix_cannot_readout_local_ascent_or_kemeny_gap,
   star_incidence_sheaf_harmonic_kernel_and_open_six_run_scope,
   wave14_threshold_kemeny_four_run_transfers_verified,
   kemeny_order8_unique_maximizer_pineapple3⟩

#ddf_witness wave14_threshold_kemeny_four_run_elimination_master :
    (∃ r, 1 ≤ r ∧ r + 1 < 5 ∧
      kemenyCode (fourRunCode 2 1 1 1) < kemenyCode (pineappleCode 5 r)) ∧
    kemenyCode (pineappleCode 42 8) - kemenyCode (fourRunCode 2 7 32 1) = 917 / 19665 ∧
    kemenyCode sixRunFlip34 < kemenyCode sixRunCounterexample34 ∧
    kemenyCode sixRunSlide34 < kemenyCode sixRunCounterexample34 ∧
    kemenyCode (twoRunCode 1 3) = 9 / 4 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hgrand, _, hord4, hwit, _⟩ :=
    wave14_threshold_kemeny_four_run_elimination_master
  exact ⟨hgrand.2 2 1 1 1 (by omega) (by omega) (by omega) (by omega) (by omega),
    hwit.2.1.2.2, hwit.2.2.1.2.2.2.2.2.1, hwit.2.2.1.2.2.2.2.2.2.1, hord4.1.2.2⟩

private def kemenyFourRunExtraCouplings : List (Lean.Name × Lean.Name) :=
  [ (``sym2x2_rayleigh_exact, ``star_four_quotient_block_rayleigh_exact)
  , (``OrthogonalModeBasis.quadratic, ``complete_graph_four_spectral_kemeny_exact)
  , (``WeightedGraph.laplacian_isSymm, ``threshold_graph_laplacian_dirichlet_and_volume)
  , (``WeightedGraph.laplacian_mulVec_ones, ``threshold_graph_laplacian_dirichlet_and_volume)
  , (``CellularSheaf.laplacian_quadratic_form, ``star_incidence_sheaf_harmonic_kernel_and_open_six_run_scope) ]

end DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination in
open DDF.Meta.KernelHygieneAndVacuityAudit (ModuleAuditConfig) in
set_option maxHeartbeats 4000000 in
#ddf_audit_frontier_module
  ({ label := "Threshold Kemeny 2-Run and 4-Run All-Orders Elimination"
     master := some ``wave14_threshold_kemeny_four_run_elimination_master
     requireMasterWitness := true
     requireMasterCoversPublic := true
     masterCoverExempt := []
     nonVacuousExempt := []
     bridgeIdPrefix := "XFER.W14K4R."
     expectedTransferCount := some 6
     requireAllFourKinds := true
     requireUniqueTargets := true
     reachabilityMode := .directPruned
     auditNonVacuous := true
     auditPrivateTheorems := true
     checkAllLocalStructures := true
     extraCouplings := kemenyFourRunExtraCouplings } : ModuleAuditConfig).withTransfers
    wave14ThresholdKemenyFourRunTransfers
