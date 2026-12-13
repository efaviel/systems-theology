import DDF.Foundations.InformationAndCoding
import DDF.Reality.TimeCausationAndPersistence
import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Order.Fin.Basic

/-!
# Entropy production, erasure, and time reversal

Distributions are column vectors. The entry in row `i` and column `j` is the
probability of observing output `i` given input `j`. Shannon entropy is in
bits, including at atoms of zero probability.

Three physical assumptions enter at different places. Double stochasticity
controls the entropy of a Markov update. An isothermal heat reservoir gains
entropy `Q / temperature` when it absorbs heat `Q`. A microscopic reversal
maps each allowed path to an allowed path and preserves the entropy observable
at corresponding states. The latter two assumptions are explicit below.
-/

namespace DDF.Physics.ThermodynamicsEntropyAndArrowOfTime

open Finset Matrix
open DDF.Foundations.InformationAndCoding
open DDF.Reality.TimeCausationAndPersistence (CausalHistory)

noncomputable section

section Markov

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {T : Matrix ι ι ℝ} {p : ι → ℝ}

/-- Positive entries in one output row combine two unequal incoming masses. -/
def MixesDistinct (T : Matrix ι ι ℝ) (p : ι → ℝ) : Prop :=
  ∃ i j k, 0 < T i j ∧ 0 < T i k ∧ p j ≠ p k

/-- A doubly stochastic update acts on the finite probability simplex. -/
theorem probability_mulVec (hT : T ∈ doublyStochastic ℝ ι)
    (hp : IsProbabilityOn univ p) : IsProbabilityOn univ (T *ᵥ p) := by
  refine ⟨fun i _ ↦ ?_, (sum_mulVec_of_mem_doublyStochastic hT).trans hp.2⟩
  exact sum_nonneg fun j _ ↦ mul_nonneg (nonneg_of_mem_doublyStochastic hT) (hp.1 j (mem_univ j))

private theorem strictConcaveOn_entropyTerm :
    StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) entropyTerm := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have h := Real.strictConcaveOn_negMulLog.2 hx hy hxy ha hb hab
  simpa only [entropyTerm, smul_eq_mul, ← mul_div_assoc, ← add_div] using
    (div_lt_div_of_pos_right h (Real.log_pos (show (1 : ℝ) < 2 by norm_num)))

private theorem row_entropy_le (hT : T ∈ doublyStochastic ℝ ι)
    (hp : IsProbabilityOn univ p) (i : ι) :
    (T *ᵥ (entropyTerm ∘ p)) i ≤ entropyTerm ((T *ᵥ p) i) :=
  strictConcaveOn_entropyTerm.concaveOn.le_map_sum
    (fun _ _ ↦ nonneg_of_mem_doublyStochastic hT)
    (sum_row_of_mem_doublyStochastic hT i) hp.1

private theorem row_entropy_lt_iff (hT : T ∈ doublyStochastic ℝ ι)
    (hp : IsProbabilityOn univ p) (i : ι) :
    (T *ᵥ (entropyTerm ∘ p)) i < entropyTerm ((T *ᵥ p) i) ↔
      ∃ j k, 0 < T i j ∧ 0 < T i k ∧ p j ≠ p k := by
  have hrow := strictConcaveOn_entropyTerm.lt_map_sum_iff_of_nonneg
    (t := univ) (p := p) (w := T i) (fun _ _ ↦ nonneg_of_mem_doublyStochastic hT)
    (sum_row_of_mem_doublyStochastic hT i) hp.1
  simpa only [Matrix.mulVec, dotProduct, Function.comp_apply, smul_eq_mul, mem_univ, true_and, ne_eq,
    ← (nonneg_of_mem_doublyStochastic hT).lt_iff_ne'] using hrow

/-- The discrete second law. Row sums give Jensen's inequality at each output.
Column sums preserve the sum of the incoming entropy contributions. -/
theorem markov_h_theorem (hT : T ∈ doublyStochastic ℝ ι)
    (hp : IsProbabilityOn univ p) : entropy univ p ≤ entropy univ (T *ᵥ p) := by
  calc
    entropy univ p = ∑ i, (T *ᵥ (entropyTerm ∘ p)) i :=
      (sum_mulVec_of_mem_doublyStochastic hT).symm
    _ ≤ entropy univ (T *ᵥ p) := sum_le_sum fun i _ ↦ row_entropy_le hT hp i

/-- Exact strictness criterion for the finite Markov H-theorem. -/
theorem markov_entropy_lt_iff (hT : T ∈ doublyStochastic ℝ ι)
    (hp : IsProbabilityOn univ p) :
    entropy univ p < entropy univ (T *ᵥ p) ↔ MixesDistinct T p := by
  change (∑ i, (entropyTerm ∘ p) i) < (∑ i, entropyTerm ((T *ᵥ p) i)) ↔ _
  rw [← sum_mulVec_of_mem_doublyStochastic (x := entropyTerm ∘ p) hT]
  constructor
  · intro hlt
    by_contra h
    apply hlt.not_ge
    exact sum_le_sum fun i _ ↦ le_of_not_gt fun hi ↦ h ⟨i, (row_entropy_lt_iff hT hp i).mp hi⟩
  · rintro ⟨i, hi⟩
    exact sum_lt_sum (fun j _ ↦ row_entropy_le hT hp j)
      ⟨i, mem_univ i, (row_entropy_lt_iff hT hp i).mpr hi⟩

/-- At equality each output row sees a constant mass on its positive support.
Different rows may see different masses. -/
theorem markov_entropy_eq_iff (hT : T ∈ doublyStochastic ℝ ι)
    (hp : IsProbabilityOn univ p) :
    entropy univ (T *ᵥ p) = entropy univ p ↔
      ∀ i j k, 0 < T i j → 0 < T i k → p j = p k := by
  constructor
  · intro heq i j k hj hk
    by_contra hne
    exact ((markov_entropy_lt_iff hT hp).mpr ⟨i, j, k, hj, hk, hne⟩).ne' heq
  · intro hrow
    apply le_antisymm _ (markov_h_theorem hT hp)
    apply le_of_not_gt
    intro hlt
    obtain ⟨i, j, k, hj, hk, hne⟩ := (markov_entropy_lt_iff hT hp).mp hlt
    exact hne (hrow i j k hj hk)

/-- Iteration of a fixed kernel gives a monotone entropy profile. -/
theorem markov_entropy_monotone (hT : T ∈ doublyStochastic ℝ ι)
    (hp : IsProbabilityOn univ p) :
    Monotone (fun n : ℕ ↦ entropy univ ((T ^ n) *ᵥ p)) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [pow_succ', ← Matrix.mulVec_mulVec]
  exact markov_h_theorem hT (probability_mulVec ((doublyStochastic ℝ ι).pow_mem hT n) hp)

/-- A permutation may move a distribution while preserving its entropy exactly. -/
theorem permutation_preserves_entropy (σ : Equiv.Perm ι) (p : ι → ℝ) :
    entropy univ (σ.permMatrix ℝ *ᵥ p) = entropy univ p := by
  rw [Matrix.permMatrix_mulVec]
  exact entropy_relabel σ.symm p

end Markov

section BinaryChannels

/-- A bit with a definite value of zero. -/
def zeroBit (b : Bool) : ℝ := if b = false then 1 else 0

/-- The deterministic reset sends both input symbols to zero. -/
def resetChannel : Matrix Bool Bool ℝ := Matrix.of fun i _ ↦ zeroBit i

/-- Every normalized input has the same image under reset. -/
theorem reset_forgets_input {p : Bool → ℝ} (hp : IsProbabilityOn univ p) :
    resetChannel *ᵥ p = zeroBit := by
  funext i
  change ∑ j, zeroBit i * p j = zeroBit i
  rw [← mul_sum, hp.2, mul_one]

/-- Complete randomization of a bit, with half of each column in each row. -/
def randomizeBit : Matrix Bool Bool ℝ := Matrix.of fun _ _ ↦ 1 / 2

/-- Randomizing a definite bit exhibits strict increase from zero to one bit.
The same kernel leaves the fair input fixed. -/
theorem binary_mixing_witness :
    randomizeBit ∈ doublyStochastic ℝ Bool ∧
    IsProbabilityOn univ zeroBit ∧
    entropy univ zeroBit = 0 ∧
    entropy univ (randomizeBit *ᵥ zeroBit) = 1 ∧ randomizeBit *ᵥ fairBit = fairBit := by
  have hT : randomizeBit ∈ doublyStochastic ℝ Bool := by
    rw [mem_doublyStochastic_iff_sum]
    norm_num [randomizeBit, Fintype.sum_bool]
  have hz := (pointMass_isProbabilityOn_iff univ false).mpr (mem_univ false)
  have output (p : Bool → ℝ) (hp : IsProbabilityOn univ p) : randomizeBit *ᵥ p = fairBit := by
    funext i
    change ∑ j, (1 / 2 : ℝ) * p j = 1 / 2
    rw [← mul_sum, hp.2, mul_one]
  refine ⟨hT, hz, entropy_pointMass univ false, ?_, output fairBit fairBit_isProbabilityOn⟩
  rw [output zeroBit hz, entropy_fairBit]

/-- Reset is a stochastic channel on column distributions. It lowers the
entropy of a fair input, so its row normalization must fail. -/
theorem reset_stochastic_counterexample :
    (∀ j, IsProbabilityOn univ (fun i ↦ resetChannel i j)) ∧
    resetChannel ∉ doublyStochastic ℝ Bool ∧
    entropy univ (resetChannel *ᵥ fairBit) < entropy univ fairBit := by
  have loss : entropy univ (resetChannel *ᵥ fairBit) < entropy univ fairBit := by
    rw [reset_forgets_input fairBit_isProbabilityOn, entropy_fairBit]
    exact (entropy_pointMass univ false).trans_lt zero_lt_one
  exact ⟨fun _ ↦ (pointMass_isProbabilityOn_iff univ false).mpr (mem_univ false),
    fun hT ↦ loss.not_ge (markov_h_theorem hT fairBit_isProbabilityOn), loss⟩

end BinaryChannels

section Landauer

/-- Total entropy change in bits for additive memory and bath entropies.
Positive bath gain denotes entropy delivered to the surroundings. -/
def totalChangeBits (before after : Bool → ℝ) (bathGain : ℝ) : ℝ :=
  entropy univ after - entropy univ before + bathGain

/-- For a known input law, the exact threshold in the entropy balance is
the Shannon entropy discarded by complete erasure. -/
theorem erasure_balance_iff {p : Bool → ℝ} (hp : IsProbabilityOn univ p) (bathGain : ℝ) :
    0 ≤ totalChangeBits p (resetChannel *ᵥ p) bathGain ↔ entropy univ p ≤ bathGain := by
  rw [totalChangeBits, reset_forgets_input hp, show entropy univ zeroBit = 0 from
    entropy_pointMass univ false]
  constructor <;> intro h <;> linarith

/-- Landauer's entropy bound for a fair bit, with equality allowed. -/
theorem landauer_one_bit (bathGain : ℝ) :
    0 ≤ totalChangeBits fairBit (resetChannel *ᵥ fairBit) bathGain ↔ 1 ≤ bathGain := by
  rw [erasure_balance_iff fairBit_isProbabilityOn, entropy_fairBit]

/-- Physical entropy balance for an ideal isothermal bath. Here `kB` has
units of energy per temperature, and heat is positive into the bath. -/
def isothermalEntropyChange (kB temperature heat : ℝ) (before after : Bool → ℝ) : ℝ :=
  (kB * Real.log 2) * (entropy univ after - entropy univ before) + heat / temperature

/-- The heat inequality is equivalent to nonnegative total entropy change
under the isothermal bath law. A biased source scales the cost by its entropy. -/
theorem erasure_heat_iff {p : Bool → ℝ} (hp : IsProbabilityOn univ p)
    {temperature : ℝ} (hT : 0 < temperature) (kB heat : ℝ) :
    0 ≤ isothermalEntropyChange kB temperature heat p (resetChannel *ᵥ p) ↔
      kB * temperature * Real.log 2 * entropy univ p ≤ heat := by
  rw [isothermalEntropyChange, reset_forgets_input hp,
    show entropy univ zeroBit = 0 from entropy_pointMass univ false]
  calc
    _ ↔ kB * Real.log 2 * entropy univ p ≤ heat / temperature := by
      constructor <;> intro h <;> linarith
    _ ↔ _ := by rw [le_div_iff₀ hT]; ring_nf

/-- Erasing a fair bit costs at least `kB * temperature * log 2` in heat.
With positive temperature and Boltzmann constant this threshold is positive. -/
theorem landauer_heat_bound {kB temperature : ℝ} (hk : 0 < kB) (hT : 0 < temperature)
    (heat : ℝ) :
    (0 ≤ isothermalEntropyChange kB temperature heat fairBit (resetChannel *ᵥ fairBit) ↔
      kB * temperature * Real.log 2 ≤ heat) ∧ 0 < kB * temperature * Real.log 2 := by
  refine ⟨?_, mul_pos (mul_pos hk hT) (Real.log_pos (by norm_num))⟩
  rw [erasure_heat_iff fairBit_isProbabilityOn hT, entropy_fairBit, mul_one]

/-- At the Landauer heat threshold the total entropy change vanishes.
This equality is a statement about the ideal bath balance. -/
theorem erasure_heat_saturates {p : Bool → ℝ} (hp : IsProbabilityOn univ p)
    (kB : ℝ) {temperature : ℝ} (hT : 0 < temperature) :
    isothermalEntropyChange kB temperature
      (kB * temperature * Real.log 2 * entropy univ p) p (resetChannel *ᵥ p) = 0 := by
  rw [isothermalEntropyChange, reset_forgets_input hp,
    show entropy univ zeroBit = 0 from entropy_pointMass univ false]
  field_simp [hT.ne']
  ring

/-- A fair memory with an independent, initially definite environment bit. -/
def preparedPair (z : Bool × Bool) : ℝ := fairBit z.1 * zeroBit z.2

/-- Swapping the memory with a prepared bit realizes equality in the
information balance. The swap is a permutation of four joint states and
conserves their Shannon entropy. This is a witness for entropy transfer. -/
theorem swap_realizes_one_bit_transfer :
    IsProbabilityOn univ preparedPair ∧
    firstMarginal preparedPair = fairBit ∧ secondMarginal preparedPair = zeroBit ∧
    firstMarginal (preparedPair ∘ Prod.swap) = resetChannel *ᵥ fairBit ∧
    secondMarginal (preparedPair ∘ Prod.swap) = fairBit ∧
    entropy univ (preparedPair ∘ Prod.swap) = entropy univ preparedPair ∧
    totalChangeBits fairBit (resetChannel *ᵥ fairBit)
      (entropy univ (secondMarginal (preparedPair ∘ Prod.swap)) -
        entropy univ (secondMarginal preparedPair)) = 0 := by
  have hz : IsProbabilityOn univ zeroBit :=
    (pointMass_isProbabilityOn_iff univ false).mpr (mem_univ false)
  have hmem : firstMarginal preparedPair = fairBit := by
    funext i
    change ∑ j, fairBit i * zeroBit j = fairBit i
    rw [← mul_sum, hz.2, mul_one]
  have henv : secondMarginal preparedPair = zeroBit := by
    funext j
    change ∑ i, fairBit i * zeroBit j = zeroBit j
    rw [← sum_mul, fairBit_isProbabilityOn.2, one_mul]
  have hswap : secondMarginal (preparedPair ∘ Prod.swap) = fairBit := hmem
  rw [reset_forgets_input fairBit_isProbabilityOn]
  refine ⟨product_isProbabilityOn fairBit_isProbabilityOn hz, hmem, henv, henv, hswap,
    entropy_relabel (Equiv.prodComm Bool Bool) preparedPair, ?_⟩
  rw [totalChangeBits, henv, hswap]
  ring

end Landauer

section TimeReversal

variable {Ω : Type*}

/-- Microscopic reversal may change the state, as with momentum reversal.
Reversing an allowed transition exchanges its endpoints. -/
structure ReversibleDynamics (Ω : Type*) where
  step : Ω → Ω → Prop
  reverse : Ω → Ω
  involutive : Function.Involutive reverse
  reverse_step : ∀ {x y}, step x y → step (reverse y) (reverse x)

namespace ReversibleDynamics

variable (D : ReversibleDynamics Ω) {n : ℕ}

/-- A trajectory with exactly `n` transitions and both endpoints included. -/
def IsTrajectory (x : Fin (n + 1) → Ω) : Prop :=
  ∀ i : Fin n, D.step (x i.castSucc) (x i.succ)

/-- Reverse the order of the clock and apply microscopic reversal. -/
def reversePath {m : ℕ} (x : Fin m → Ω) (i : Fin m) : Ω := D.reverse (x i.rev)

private theorem trajectory_reverse {x : Fin (n + 1) → Ω} (h : D.IsTrajectory x) :
    D.IsTrajectory (D.reversePath x) := by
  intro i
  simpa only [reversePath, Fin.rev_castSucc, Fin.rev_succ] using D.reverse_step (h i.rev)

/-- Admissibility of a complete trajectory is invariant under time reversal. -/
theorem reverse_trajectory_iff (x : Fin (n + 1) → Ω) :
    D.IsTrajectory (D.reversePath x) ↔ D.IsTrajectory x := by
  refine ⟨fun h ↦ ?_, D.trajectory_reverse⟩
  have twice : D.reversePath (D.reversePath x) = x := by
    funext i
    simp only [reversePath, Fin.rev_rev]
    exact D.involutive (x i)
  exact twice ▸ D.trajectory_reverse h

/-- An even observable which never decreases on any allowed microscopic
step must be conserved on every step. The reversed step gives the other
inequality. -/
theorem nondecreasing_iff_conserved {S : Ω → ℝ} (evenS : ∀ x, S (D.reverse x) = S x) :
    (∀ x y, D.step x y → S x ≤ S y) ↔ ∀ x y, D.step x y → S x = S y := by
  constructor
  · intro grows x y edge
    have back := grows _ _ (D.reverse_step edge)
    rw [evenS, evenS] at back
    exact le_antisymm (grows _ _ edge) back
  · exact fun conserved x y edge ↦ (conserved x y edge).le

/-- Retaining just the entropy-increasing microscopic steps yields a causal
history ranked by the observable entropy. -/
def risingHistory (S : Ω → ℝ) : CausalHistory Ω ℝ where
  step x y := D.step x y ∧ S x < S y
  date := S
  advances := fun h ↦ h.2

/-- Every nonempty chain of strictly rising steps begins below any global
entropy ceiling, even when the underlying state space is infinite. -/
theorem below_ceiling_of_rising_chain {S : Ω → ℝ} {ceiling : ℝ}
    (bounded : ∀ x, S x ≤ ceiling) {x y : Ω}
    (path : Relation.TransGen (D.risingHistory S).step x y) : S x < ceiling :=
  ((D.risingHistory S).earlier_of_ancestry path).trans_le (bounded y)

/-- Past Hypothesis necessity for a path with at least one transition.
Every strict forward arrow begins below the maximum. For an entropy observable
invariant under reversal, the reverse path is allowed and strictly decreasing. -/
theorem past_hypothesis_necessity {S : Ω → ℝ} {Smax : ℝ}
    (bounded : ∀ x, S x ≤ Smax) (evenS : ∀ x, S (D.reverse x) = S x)
    (x : Fin (n + 2) → Ω) (valid : D.IsTrajectory x)
    (rises : ∀ i : Fin (n + 1), S (x i.castSucc) < S (x i.succ)) :
    S (x 0) < Smax ∧ D.IsTrajectory (D.reversePath x) ∧
      StrictAnti (S ∘ D.reversePath x) := by
  let first : Fin (n + 1) := 0
  have edge : (D.risingHistory S).step (x first.castSucc) (x first.succ) :=
    ⟨valid first, rises first⟩
  have increasing : StrictMono (S ∘ x) := Fin.strictMono_iff_lt_succ.mpr rises
  refine ⟨D.below_ceiling_of_rising_chain bounded (.single edge),
    (D.reverse_trajectory_iff x).mpr valid, ?_⟩
  intro i j hij
  simp only [Function.comp_apply, reversePath, evenS]
  exact increasing (Fin.rev_lt_rev.mpr hij)

end ReversibleDynamics

/-- On a finite alphabet the ceiling is attained by the uniform law. Any
strictly rising Shannon history has an initially nonuniform distribution. -/
theorem shannon_past_boundary {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}
    (p : Fin (n + 2) → ι → ℝ) (hp : ∀ t, IsProbabilityOn univ (p t))
    (rises : StrictMono (fun t ↦ entropy univ (p t))) :
    entropy univ (p 0) < Real.logb 2 (Fintype.card ι) ∧ p 0 ≠ uniformMass univ := by
  let next : Fin (n + 2) := (0 : Fin (n + 1)).succ
  have hlt : entropy univ (p 0) < entropy univ (p next) :=
    rises (show (0 : Fin (n + 2)) < next from Nat.zero_lt_succ _)
  have gap := hlt.trans_le (uniform_maximizes (hp next) univ_nonempty)
  refine ⟨?_, fun heq ↦ gap.ne (congrArg (entropy univ) heq)⟩
  simpa only [entropy_uniform univ_nonempty, card_univ] using gap

end TimeReversal

section Boltzmann

/-- Boltzmann entropy in bits is the logarithm of the number of microstates
with the observed macrostate. The observed microstate belongs to its own cell. -/
def boltzmannBits {Ω M : Type*} [Fintype Ω] [DecidableEq M] (observe : Ω → M) (x : Ω) : ℝ :=
  Real.logb 2 ((univ.filter (fun y ↦ observe y = observe x)).card : ℝ)

/-- A permutation exchanges the singleton-cell state with one member of the
two-state cell. The remaining microstate is fixed. -/
def threeStateDynamics : ReversibleDynamics (Option Bool) where
  step x y := y = Equiv.swap none (some false) x
  reverse := id
  involutive := fun _ ↦ rfl
  reverse_step := by
    rintro x y rfl
    exact (Equiv.swap_apply_self none (some false) x).symm

/-- The partition has multiplicities one and two, giving zero and one bit. -/
theorem threeState_entropy (x : Option Bool) :
    boltzmannBits Option.isSome x = if x.isSome then 1 else 0 := by
  cases x with
  | none =>
    have hc : (univ.filter (fun y : Option Bool ↦ y.isSome = (none : Option Bool).isSome)).card = 1 :=
      by decide
    unfold boltzmannBits
    rw [hc]
    norm_num
  | some b =>
    have hc : (univ.filter (fun y : Option Bool ↦ y.isSome = (some b).isSome)).card = 2 := by
      cases b <;> decide
    unfold boltzmannBits
    rw [hc]
    norm_num

/-- An explicit reversible orbit goes from zero bits to the attained
maximum of one bit and back. A low boundary permits a rise and is
compatible with subsequent recurrence. -/
theorem three_state_reversible_excursion :
    ∃ x : Fin 3 → Option Bool, threeStateDynamics.IsTrajectory x ∧
      boltzmannBits Option.isSome (x 0) = 0 ∧ boltzmannBits Option.isSome (x 1) = 1 ∧
      x 2 = x 0 ∧ IsGreatest (Set.range (boltzmannBits (Ω := Option Bool) Option.isSome)) 1 := by
  let x (t : Fin 3) : Option Bool := if t = 1 then some false else none
  refine ⟨x, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    change x i.succ = Equiv.swap none (some false) (x i.castSucc)
    fin_cases i <;> decide
  · simp [x, threeState_entropy]
  · simp [x, threeState_entropy]
  · decide
  · refine ⟨⟨some true, by simp [threeState_entropy]⟩, ?_⟩
    rintro _ ⟨state, rfl⟩
    rw [threeState_entropy]
    split <;> norm_num

end Boltzmann

end

end DDF.Physics.ThermodynamicsEntropyAndArrowOfTime
