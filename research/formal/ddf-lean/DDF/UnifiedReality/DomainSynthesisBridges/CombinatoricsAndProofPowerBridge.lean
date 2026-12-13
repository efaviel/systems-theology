import DDF.FrontierDiscovery.ErdosStrausAndEgyptianFractionObstructions
import DDF.FrontierDiscovery.CollatzSyracuseContractionAndParityVectors
import DDF.FrontierDiscovery.RamseyDiagonalAndSidonSetExtremalBounds
import DDF.FrontierDiscovery.GraphColoringChromaticPolynomialAndLovaszBounds
import DDF.DeepReality.UnifiedMathematicalFoundationsIndex
import DDF.DeepReality.FormalProofsOfNonRedundancyMaster
import DDF.Foundations.InformationAndCoding
import DDF.Foundations.DynamicalSystemsAndControl
import DDF.Epistemics.MeasurementTheoryScalesAndInvariance
import DDF.MathematicsAndInformation

/-!
# Finite observations, coding rates, and arithmetic obstructions

Distances can encode every edge of a Sidon ruler. A parity word determines the
slope on a Syracuse branch. Four local square tests select the remaining
Egyptian fraction cases. On the pentagon the same five distinguishable messages
determine both an attainable entropy and a calibration experiment.
-/

namespace DDF.UnifiedReality.DomainSynthesisBridges.CombinatoricsAndProofPowerBridge

open Finset Matrix
open DDF.Foundations
open DDF.DeepReality.UnifiedMathematicalFoundationsIndex
open DDF.DeepReality.FormalProofsOfNonRedundancyMaster
open DDF.Epistemics.MeasurementTheoryScalesAndInvariance
open DDF.FrontierDiscovery.ErdosStrausAndEgyptianFractionObstructions
open DDF.FrontierDiscovery.CollatzSyracuseContractionAndParityVectors
open DDF.FrontierDiscovery.RamseyDiagonalAndSidonSetExtremalBounds
open DDF.FrontierDiscovery.GraphColoringChromaticPolynomialAndLovaszBounds

noncomputable section

private theorem alphabet_nonempty {V : Type*} {s : Finset V} {p : V → ℝ}
    (hp : InformationAndCoding.IsProbabilityOn s p) : s.Nonempty := by
  by_contra! hempty
  have hsum := hp.2
  simp [hempty] at hsum

private theorem entropy_le_log_card {V : Type*} {s : Finset V} {p : V → ℝ}
    (hp : InformationAndCoding.IsProbabilityOn s p) :
    InformationAndCoding.entropy s p ≤ Real.logb 2 s.card := by
  have nonempty := alphabet_nonempty hp
  exact (InformationAndCoding.uniform_maximizes hp nonempty).trans_eq
    (InformationAndCoding.entropy_uniform nonempty)

/-- Any source supported on a one-use independent alphabet carries at most one bit. -/
theorem singleUse_entropy_le_one {s : Finset (Fin 5)} (hs : C5.IsIndepSet s)
    {p : Fin 5 → ℝ} (hp : InformationAndCoding.IsProbabilityOn s p) :
    InformationAndCoding.entropy s p ≤ 1 := by
  have hne := alphabet_nonempty hp
  have hcard := hs.card_le_indepNum
  change s.card ≤ alpha C5 at hcard
  rw [alpha_C5_eq_two] at hcard
  calc
    _ ≤ Real.logb 2 s.card := entropy_le_log_card hp
    _ ≤ Real.logb 2 2 := Real.logb_le_logb_of_le (by norm_num)
      (by exact_mod_cast hne.card_pos) (by exact_mod_cast hcard)
    _ = 1 := Real.logb_self_eq_one (by norm_num)

/-- The optimum square code carries strictly more entropy than the sum available
to any two separately chosen one-use alphabets, even with optimized weights. -/
theorem jointCode_entropy_gain {s t : Finset (Fin 5)} (hs : C5.IsIndepSet s)
    (ht : C5.IsIndepSet t) {p q : Fin 5 → ℝ}
    (hp : InformationAndCoding.IsProbabilityOn s p) (hq : InformationAndCoding.IsProbabilityOn t q) :
    InformationAndCoding.entropy s p + InformationAndCoding.entropy t q <
      InformationAndCoding.entropy pentagonCode (InformationAndCoding.uniformMass pentagonCode) := by
  have pos : pentagonCode.Nonempty := card_pos.mp (by rw [pentagonCode_card]; decide)
  rw [InformationAndCoding.entropy_uniform pos, pentagonCode_card]
  have four : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have gain := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 4)
    (by norm_num : (4 : ℝ) < 5)
  rw [four] at gain
  exact lt_of_le_of_lt (add_le_add (singleUse_entropy_le_one hs hp) (singleUse_entropy_le_one ht hq))
    (by norm_num at gain ⊢; exact gain)

/-- Entropies achievable by sources supported on independent length-`n` codes. -/
def blockEntropies (n : ℕ) : Set ℝ :=
  {h | ∃ (s : Finset (Fin n → Fin 5)) (p : (Fin n → Fin 5) → ℝ),
    (strongPower C5 n).IsIndepSet s ∧ InformationAndCoding.IsProbabilityOn s p ∧
      InformationAndCoding.entropy s p = h}

/-- The zero-error rate in bits bounds every finite source, and a source reaches
that bound exactly at even block lengths, including the empty word. -/
theorem block_entropy_capacity (n : ℕ) :
    (∀ h ∈ blockEntropies n, h ≤ n * Real.logb 2 (shannonCapacity C5)) ∧
    (↑n * Real.logb 2 (shannonCapacity C5) ∈ blockEntropies n ↔ Even n) := by
  rw [shannonCapacity_C5, ← Real.logb_pow]
  have upper := alpha_C5_power_le n
  constructor
  · rintro _ ⟨s, p, ind, prob, rfl⟩
    have hc : (s.card : ℝ) ≤ alpha (strongPower C5 n) := by exact_mod_cast ind.card_le_indepNum
    exact (entropy_le_log_card prob).trans (Real.logb_le_logb_of_le (by norm_num)
      (by exact_mod_cast (alphabet_nonempty prob).card_pos) (hc.trans upper))
  · constructor
    · rintro ⟨s, p, ind, prob, he⟩
      apply (alpha_C5_power_eq_bound_iff n).mp
      apply le_antisymm upper
      have hl := entropy_le_log_card prob
      rw [he] at hl
      have hc := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity)
        (show (0 : ℝ) < s.card by exact_mod_cast (alphabet_nonempty prob).card_pos)).mp hl
      exact hc.trans (by exact_mod_cast ind.card_le_indepNum)
    · intro even
      obtain ⟨s, hs⟩ := (strongPower C5 n).exists_isNIndepSet_indepNum
      have card : (s.card : ℝ) = (Real.sqrt 5) ^ n := by
        rw [hs.card_eq]
        exact (alpha_C5_power_eq_bound_iff n).mpr even
      have pos : (0 : ℝ) < s.card := card ▸ by positivity
      have nonempty : s.Nonempty := card_pos.mp (by exact_mod_cast pos)
      exact ⟨s, _, hs.isIndepSet, InformationAndCoding.uniformMass_isProbabilityOn nonempty,
        (InformationAndCoding.entropy_uniform nonempty).trans (congrArg (Real.logb 2) card)⟩

/-- Full mixing on the actual five codewords of the strong square. -/
def codeMix : Matrix (↥pentagonCode) (↥pentagonCode) ℝ := Matrix.of fun _ _ => 1 / 5

theorem codeMix_stochastic : codeMix ∈ doublyStochastic ℝ (↥pentagonCode) := by
  rw [mem_doublyStochastic_iff_sum]
  norm_num [codeMix, Fintype.card_coe, pentagonCode_card]

/-- A row forecast benefits from its input label exactly when the source has
an entropy deficit relative to two uses at the zero-error capacity. -/
theorem codeMix_brier_iff (p : MathematicsAndInformation.Source (↥pentagonCode)) :
    (∃ i, let X := Information.rowExperiment codeMix_stochastic p.isProbabilityOn i
          X.risk X.posterior < InformationAndCoding.brierLoss X.prior X.prior) ↔
      MathematicsAndInformation.entropy p < 2 * Real.logb 2 (shannonCapacity C5) := by
  have output : codeMix *ᵥ p.mass = InformationAndCoding.uniformMass univ := by
    funext i
    change ∑ j, (1 / 5 : ℝ) * p.mass j = _
    rw [← Finset.mul_sum, p.total]
    simp [InformationAndCoding.uniformMass, pentagonCode_card, one_div]
  have hne : (univ : Finset (↥pentagonCode)).Nonempty := by
    apply card_pos.mp
    simp [pentagonCode_card]
  rw [← Information.entropy_rises_iff_brier_improves, output,
    InformationAndCoding.entropy_uniform hne, card_univ, Fintype.card_coe,
    pentagonCode_card, shannonCapacity_C5]
  have hsqrt : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have bits := Real.logb_pow 2 (Real.sqrt 5) 2
  rw [hsqrt] at bits
  change MathematicsAndInformation.entropy p < Real.logb 2 5 ↔ _
  simp only [Nat.cast_ofNat, bits]

/-- Rational slope of the branch taken at time `i`, before the additive offset. -/
def branchSlope (n i : ℕ) : ℚ := if step^[i] n % 2 = 1 then 3 / 2 else 1 / 2

private theorem parityVector_snoc (k n : ℕ) :
    parityVector (k + 1) n = parityVector k n ++ [decide (step^[k] n % 2 = 1)] := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [parityVector, List.cons_append, Function.iterate_succ_apply]
    exact congrArg (List.cons _) (ih (step n))

/-- The product from discrete control is the exact slope of the parity branch. -/
theorem prefix_branchSlope (n k : ℕ) :
    DynamicalSystemsAndControl.«prefix» (branchSlope n) k =
      (3 : ℚ) ^ (parityVector k n).count true / 2 ^ k := by
  induction k with
  | zero => simp [parityVector]
  | succ k ih =>
    rw [DynamicalSystemsAndControl.prefix_succ, ih, parityVector_snoc, List.count_append]
    by_cases h : step^[k] n % 2 = 1 <;> simp [branchSlope, h, pow_succ] <;> ring

/-- On a common parity word, the offset cancels and the prefix product transports
the signed separation of any two starts exactly, including an expanding branch. -/
theorem sameParity_separation {x y k : ℕ} (h : parityVector k x = parityVector k y) :
    (step^[k] y : ℚ) - (step^[k] x : ℚ) =
      DynamicalSystemsAndControl.«prefix» (branchSlope x) k * ((y : ℚ) - x) := by
  have equation (n : ℕ) : (2 : ℚ) ^ k * (step^[k] n : ℕ) =
      3 ^ (parityVector k n).count true * n + offset (parityVector k n) := by
    exact_mod_cast collatz_parity_affine_identity k n
  have left := equation x
  have right := equation y
  rw [← h] at right
  rw [prefix_branchSlope, div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linarith only [left, right]

/-- Clearing the rational affine fixed-point equation recovers Steiner's
integer obstruction for all positive run lengths. -/
theorem oneBlock_fixed_iff {n m l : ℕ} (hm : 0 < m) (hl : 0 < l) :
    ((3 : ℚ) ^ m * n + (3 ^ m - 2 ^ m)) / 2 ^ (m + l) = n ↔
      n = 1 ∧ m = 1 ∧ l = 1 := by
  rw [div_eq_iff (by positivity), ← steiner_equation_iff hm hl]
  have castEq : (((2 : ℚ) ^ (m + l) - 3 ^ m) * n = 3 ^ m - 2 ^ m) ↔
      (((2 : ℤ) ^ (m + l) - 3 ^ m) * n = 3 ^ m - 2 ^ m) := by
    constructor <;> intro h <;> exact_mod_cast h
  rw [← castEq]
  constructor <;> intro he <;> linarith only [he]

/-- Position of the mark of rank `i` on a finite ruler. -/
abbrev mark (A : Finset ℕ) := A.orderEmbOfFin rfl

/-- An edge color can be read from the measured positive distance between its endpoints. -/
def ColoredByLengths (A : Finset ℕ) (f : ℝ → ℝ) (G : SimpleGraph (Fin A.card)) : Prop :=
  ∃ red : Set ℝ, ∀ i j, i < j → (G.Adj i j ↔ f (mark A j) - f (mark A i) ∈ red)

/-- A change of origin and unit keeps exactly the same collisions among distances. -/
private theorem equal_gaps_iff {f : Equiv.Perm ℝ} (hf : f ∈ intervalGroup) (a b c d : ℝ) :
    f b - f a = f d - f c ↔ b - a = d - c := by
  have forward := interval_difference_comparisons hf b a d c
  have backward := interval_difference_comparisons hf d c b a
  exact ⟨fun eq => le_antisymm (le_of_not_gt fun h => eq.not_gt (backward.mpr h))
      (le_of_not_gt fun h => eq.not_lt (forward.mpr h)),
    fun eq => le_antisymm (le_of_not_gt fun h => eq.not_gt (backward.mp h))
      (le_of_not_gt fun h => eq.not_lt (forward.mp h))⟩

/-- Every edge coloring of a Sidon ruler can be assigned by measured distance
alone, in any interval-scale coordinates. -/
theorem sidon_realizes_graph {A : Finset ℕ} (hA : IsSidon A) {f : Equiv.Perm ℝ}
    (hf : f ∈ intervalGroup) (G : SimpleGraph (Fin A.card)) : ColoredByLengths A f G := by
  have pair_mem {i j : Fin A.card} (h : i < j) :
      (mark A i, mark A j) ∈ strictPairs A := by
    exact mem_filter.mpr ⟨mem_product.mpr ⟨A.orderEmbOfFin_mem rfl i, A.orderEmbOfFin_mem rfl j⟩,
      (mark A).strictMono h⟩
  refine ⟨{d | ∃ u v : Fin A.card, u < v ∧ G.Adj u v ∧ f (mark A v) - f (mark A u) = d}, ?_⟩
  intro i j hij
  constructor
  · exact fun edge => ⟨i, j, hij, edge, rfl⟩
  · rintro ⟨u, v, huv, edge, same⟩
    have gap := (equal_gaps_iff hf _ _ _ _).mp same
    rw [← Nat.cast_sub ((mark A).strictMono huv).le,
      ← Nat.cast_sub ((mark A).strictMono hij).le] at gap
    have sameNat : mark A v - mark A u = mark A j - mark A i := by exact_mod_cast gap
    have pairEq := (sidon_iff_difference_injective A).mp hA (pair_mem huv) (pair_mem hij) sameNat
    have hu := (mark A).injective (congrArg Prod.fst pairEq)
    have hv := (mark A).injective (congrArg Prod.snd pairEq)
    simpa only [hu, hv] using edge

/-- The Ramsey property when the observer assigns a color only to a length. -/
def LengthRamsey (A : Finset ℕ) (f : ℝ → ℝ) (r s : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin A.card), ColoredByLengths A f G →
    (∃ t, G.IsNClique r t) ∨ (∃ t, Gᶜ.IsNClique s t)

theorem lengthRamsey_iff {A : Finset ℕ} (hA : IsSidon A) {f : Equiv.Perm ℝ}
    (hf : f ∈ intervalGroup) (r s : ℕ) : LengthRamsey A f r s ↔ RamseyOn A.card r s :=
  ⟨fun h G => h G (sidon_realizes_graph hA hf G), fun h G _ => h G⟩

/-- Sharp thresholds survive the distance readout. The number of available integer
lengths also bounds how many marks can support such a network. -/
theorem sidon_ramsey_bounds {A : Finset ℕ} {N : ℕ} (inside : A ⊆ Icc 1 N)
    (sidon : IsSidon A) {f : Equiv.Perm ℝ} (hf : f ∈ intervalGroup) :
    (LengthRamsey A f 3 3 ↔ 6 ≤ A.card) ∧
    (LengthRamsey A f 3 4 ↔ 9 ≤ A.card) ∧
    A.card * (A.card - 1) ≤ 2 * (N - 1) :=
  ⟨(lengthRamsey_iff sidon hf 3 3).trans (ramsey_three_three_iff A.card),
   (lengthRamsey_iff sidon hf 3 4).trans (ramsey_three_four_iff A.card),
   sidon_difference_bound inside sidon⟩

/-- The four local square tests on the domain of eligible denominators. -/
def localSquareTest (i : Fin 4) (n : {n : ℕ // 2 ≤ n}) : Prop :=
  ![decide (n.val % 8 = 1), decide (n.val % 3 = 1),
    decide (n.val % 5 = 1 ∨ n.val % 5 = 4),
    decide (n.val % 7 = 1 ∨ n.val % 7 = 2 ∨ n.val % 7 = 4)] i = true

/-- Each increment changes just one local verdict from its value at 841. -/
private def profileDenominator (a b c d : Bool) : {n : ℕ // 2 ≤ n} :=
  ⟨841 + (if a then 0 else 210) + (if b then 0 else 280) +
    (if c then 0 else 336) + (if d then 0 else 240), by omega⟩

/-- All sixteen truth profiles occur on eligible inputs. -/
theorem localTests_complete : CountermodelComplete localSquareTest := by
  apply complete_iff_matches.mpr
  intro bits
  have table : ∀ a b c d : Bool, ∀ i : Fin 4,
      localSquareTest i (profileDenominator a b c d) ↔ ![a, b, c, d] i = true := by
    unfold localSquareTest
    decide
  refine ⟨profileDenominator (bits 0) (bits 1) (bits 2) (bits 3), ?_⟩
  intro i
  have h := table (bits 0) (bits 1) (bits 2) (bits 3) i
  fin_cases i <;> exact h

theorem residual_iff_all_tests (n : {n : ℕ // 2 ≤ n}) :
    n.val % 840 ∈ exceptionalResidues ↔ n ∈ ModelsOf localSquareTest Set.univ := by
  rw [mem_exceptional_iff_local]
  change _ ↔ ∀ i : Fin 4, i ∈ Set.univ → localSquareTest i n
  constructor
  · rintro ⟨a, b, c, d⟩ i _
    fin_cases i <;> simp [localSquareTest, *]
  · intro h
    exact ⟨of_decide_eq_true (h 0 trivial), of_decide_eq_true (h 1 trivial),
      of_decide_eq_true (h 2 trivial), of_decide_eq_true (h 3 trivial)⟩

/-- Deleting any nonempty set of tests adds an eligible denominator with a
certified decomposition to the residual model class. -/
theorem omission_adds_soluble {omitted : Set (Fin 4)} (hne : omitted.Nonempty) :
    ∃ n : {n : ℕ // 2 ≤ n}, n ∈ ModelsOf localSquareTest omittedᶜ ∧
      n.val % 840 ∉ exceptionalResidues ∧ HasErdosStraus n.val := by
  obtain ⟨n, retained, outside⟩ := Set.exists_of_ssubset (localTests_complete.independent.strict_drop hne)
  have hex := fun h => outside ((residual_iff_all_tests n).mp h)
  exact ⟨n, retained, hex, has_of_not_mem_exceptional n.property hex⟩

/-- The original universal assertion reduces exactly to prime models of all four tests. -/
theorem prime_residual_reduction :
    (∀ n : ℕ, 2 ≤ n → HasErdosStraus n) ↔
      ∀ p : {p : ℕ // 2 ≤ p}, p.val.Prime → p ∈ ModelsOf localSquareTest Set.univ →
        HasErdosStraus p.val := by
  rw [conjecture_iff_exceptional_primes]
  exact ⟨fun h p hp hall => h p.val hp ((residual_iff_all_tests p).mpr hall),
    fun h p hp hr => h ⟨p, hp.two_le⟩ hp ((residual_iff_all_tests ⟨p, hp.two_le⟩).mp hr)⟩

open Classical in
/-- Joint conclusions on finite coding, orbit separation, length-colored graphs,
and independence of the congruence tests. -/
structure PureMathAndStructureFrontierBridge : Prop where
  pentagon :
    alpha C5 = 2 ∧ alpha (strongProduct C5 C5) = 5 ∧
    alpha C5 * alpha C5 < alpha (strongProduct C5 C5) ∧
    (strongProduct C5 C5).IsIndepSet pentagonCode ∧ shannonCapacity C5 = Real.sqrt 5
  blockRates (n : ℕ) :
    (∀ h ∈ blockEntropies n, h ≤ n * Real.logb 2 (shannonCapacity C5)) ∧
    (↑n * Real.logb 2 (shannonCapacity C5) ∈ blockEntropies n ↔ Even n)
  collectiveGain {s t : Finset (Fin 5)} (hs : C5.IsIndepSet s) (ht : C5.IsIndepSet t)
      {p q : Fin 5 → ℝ} (hp : InformationAndCoding.IsProbabilityOn s p)
      (hq : InformationAndCoding.IsProbabilityOn t q) :
    InformationAndCoding.entropy s p + InformationAndCoding.entropy t q <
      InformationAndCoding.entropy pentagonCode (InformationAndCoding.uniformMass pentagonCode)
  calibration (p : MathematicsAndInformation.Source (↥pentagonCode)) :
    (∃ i, let X := Information.rowExperiment codeMix_stochastic p.isProbabilityOn i
          X.risk X.posterior < InformationAndCoding.brierLoss X.prior X.prior) ↔
      MathematicsAndInformation.entropy p < 2 * Real.logb 2 (shannonCapacity C5)
  orbitSeparation {x y k : ℕ} (same : parityVector k x = parityVector k y) :
    (step^[k] y : ℚ) - (step^[k] x : ℚ) =
      DynamicalSystemsAndControl.«prefix» (branchSlope x) k * ((y : ℚ) - x)
  oneBlock {n m l : ℕ} (hm : 0 < m) (hl : 0 < l) :
    ((3 : ℚ) ^ m * n + (3 ^ m - 2 ^ m)) / 2 ^ (m + l) = n ↔ n = 1 ∧ m = 1 ∧ l = 1
  networks {A : Finset ℕ} {N : ℕ} (inside : A ⊆ Icc 1 N) (sidon : IsSidon A)
      {f : Equiv.Perm ℝ} (hf : f ∈ intervalGroup) :
    (LengthRamsey A f 3 3 ↔ 6 ≤ A.card) ∧ (LengthRamsey A f 3 4 ↔ 9 ≤ A.card) ∧
      A.card * (A.card - 1) ≤ 2 * (N - 1)
  coverage :
    exceptionalResidues.card = 6 ∧ ((range 840) \ exceptionalResidues).card = 834 ∧
    ∀ B : ℕ, 2 ≤ B → 834 ≤ ((Ico B (B + 840)).filter HasErdosStraus).card
  profiles : CountermodelComplete localSquareTest
  testOmission {omitted : Set (Fin 4)} (hne : omitted.Nonempty) :
    ∃ n : {n : ℕ // 2 ≤ n}, n ∈ ModelsOf localSquareTest omittedᶜ ∧
      n.val % 840 ∉ exceptionalResidues ∧ HasErdosStraus n.val
  residualPrimes :
    (∀ n : ℕ, 2 ≤ n → HasErdosStraus n) ↔
      ∀ p : {p : ℕ // 2 ≤ p}, p.val.Prime → p ∈ ModelsOf localSquareTest Set.univ →
        HasErdosStraus p.val

theorem PureMathAndStructureFrontierBridgeTheorem : PureMathAndStructureFrontierBridge where
  pentagon := ⟨alpha_C5_eq_two, alpha_C5_square_eq_five, strict_supermultiplicativity,
    pentagonCode_independent, shannonCapacity_C5⟩
  blockRates := block_entropy_capacity
  collectiveGain := jointCode_entropy_gain
  calibration := codeMix_brier_iff
  orbitSeparation := sameParity_separation
  oneBlock := oneBlock_fixed_iff
  networks := sidon_ramsey_bounds
  coverage := ⟨coverage_card.1, coverage_card.2, soluble_count_in_window⟩
  profiles := localTests_complete
  testOmission := omission_adds_soluble
  residualPrimes := prime_residual_reduction

#print axioms PureMathAndStructureFrontierBridgeTheorem

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in (← getEnv).constants.map₂ do
    if info.isTheorem then
      for dep in ← collectAxioms name do
        unless allowed.contains dep do
          throwError "Unexpected foundation {dep} in {name}"

end
end DDF.UnifiedReality.DomainSynthesisBridges.CombinatoricsAndProofPowerBridge
