import DDF.DeepReality.ShannonSourceChannelSeparation
import DDF.DeepReality.OptimalControlAndBellmanOptimality
import DDF.DeepReality.EvolutionaryGameTheoryReplicatorESS
import DDF.DeepReality.CategoryTheoryMonadsAndEffects
import DDF.FrontierDiscovery.AlgorithmicInformationKolmogorovIncompressibility
import DDF.FrontierDiscovery.UniversalDiagonalCantorTarskiRiceGodel
import DDF.FrontierDiscovery.TopologicalFixedPointBrouwerAndBanachContraction
import DDF.FrontierDiscovery.NonLinearDynamicsBifurcationChaosAndSharkovsky
import DDF.FrontierDiscovery.StatisticalLearningPACAndVCBounds
import DDF.FrontierDiscovery.StochasticDominanceAndRiskAverseWelfare
import DDF.FrontierDiscovery.GridPhaseSynchronizationAndFaultCurrent
import DDF.FrontierDiscovery.InformationGeometryFisherMetricAndCramerRao
import DDF.FrontierDiscovery.MisspecifiedBayesianKLMinimizerConcentration
import DDF.FrontierDiscovery.MartingaleOptionalStoppingAndDoobMaximal
import DDF.FrontierDiscovery.QuantumSteinLemmaFiniteBlocklength
import DDF.Reality.TypedBridgeConstitution

/-!
# Information, Control, Evolution, and Learning Frontier

Unites fifteen formal modules across information geometry, hypothesis testing,
misspecified Bayesian concentration, martingale optional stopping, source and
channel coding, algorithmic incompressibility, diagonal undefinability, monadic
effects, Bellman optimal control, fixed-point contractions, nonlinear chaos,
coupled AC grid synchronization, evolutionary game theory, PAC/VC learning, and
stochastic dominance through four shared-variable cross-layer theorems:

1. **Unified Information-Geometric Statistical Resolution Ceiling**
   (`unified_statistical_resolution_ceiling`):
   Shares a single regular parametric finite law `p θ` (`P`), candidate pool
   `M : Family m k`, sample size `n`, and `n`-sample product law across Fisher
   information and Cramér-Rao variance floors, finite-blocklength Stein Type-II
   error exponents and asymptotic KL limits, almost-sure misspecified Bayesian
   concentration onto KL minimizers with exact Stein-difference log-odds rates,
   and Ville's anytime optional-stopping Bayes-factor ceiling.
2. **Communication, Compression, Monadic Effects, and Self-Reference Limits**
   (`shannon_kolmogorov_diagonal_monad_limits`):
   Connects prefix-free Kraft bounds and Shannon source/channel converses on
   binary words `List Bool` with Kolmogorov incompressibility counting, Rice
   undecidability applied directly to high-complexity program outputs, monadic
   Kleisli representation of memoryless channels (`Source β -> FDist β`), the
   shared `Bool.not` fixed-point obstruction across Lawvere's theorem and
   monadic belief evaluation, and Tarski/Gödel arithmetic incompleteness.
3. **Control, Contraction, Chaos, and Physical Grid Synchronization**
   (`bellman_banach_chaos_grid_dynamics_frontier`):
   Proves that finite-state Bellman backup operators and discrete Kuramoto
   half-angle tangent steps are Banach contractions (`ContractingWith`), applies
   `banach_fixedPoint_perturbation` directly to price endogenous AC fault-power
   control value loss by `(4 * g * V₀ * V₀) / (1 - β)`, proves that no Banach
   contraction can host any minimal period `>= 2`, and contrasts contractive
   synchronization and Bellman control against the logistic period-doubling
   bifurcation (`r = 3`) and chaotic all-periods regime (`r = 4`, where Brouwer
   still guarantees a fixed point).
4. **Evolutionary Stability, PAC Learning, and Risk-Averse Welfare**
   (`replicator_pac_stochastic_dominance_frontier`):
   Maps `Dilemma` payoffs onto a four-point `PayoffGrid 3` where the elementary
   mean-preserving spread weight `(T - R) / (T - P)` around deterministic
   cooperation equals the exact Tit-for-Tat ESS continuation threshold, pairs
   one-shot FSD defection dominance with risk-averse mean-preserving spread
   welfare loss, and links finite-VC PAC learning on the three-rule strategy
   class (`ruleClass`, `vcDim <= 1`) with FSD accuracy dominance, No-Free-Lunch
   lower bounds, neutral-invader ESS failure, and replicator stationarity.

## Scope

Every theorem below composes proved declarations over shared variables, types,
and operators with complete kernel-checked proofs and zero added postulates. A
compile-time `collectAxioms` check at the end of this file confirms that every
declaration depends solely on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace DDF.UnifiedReality.MindBioAndFormation.InformationControlEvolutionAndLearning

open scoped BigOperators NNReal ENNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory
open DDF.Reality.TypedBridgeConstitution
open DDF.Reality.CanonicalPurposeTower (CanonicalNode)

noncomputable section

/-! ## 1. Unified Information-Geometric Statistical Resolution Ceiling -/

section StatisticalResolution

open DDF.Foundations.InformationAndCoding (IsProbabilityOn SupportIncluded)
open DDF.Interop.MathlibKLDataProcessing
  (discreteMeasure discreteMeasure_ac_iff rnDeriv_toReal_at)
open DDF.FrontierDiscovery.InformationGeometryFisherMetricAndCramerRao
open DDF.FrontierDiscovery.QuantumSteinLemmaFiniteBlocklength
open DDF.FrontierDiscovery.MisspecifiedBayesianKLMinimizerConcentration
open DDF.FrontierDiscovery.MartingaleOptionalStoppingAndDoobMaximal

/-- Extract a normalized finite data law `Law k` from a regular parametric model
`p : ℝ → Fin k → ℝ` evaluated at an interior parameter `θ`. -/
def lawOfRegular {k : ℕ} {p : ℝ → Fin k → ℝ} {θ : ℝ} (hreg : RegularAt p θ) : Law k :=
  ⟨p θ, ⟨fun x _ ↦ (hreg.positive x).le, hreg.normalized.self_of_nhds⟩⟩

/-- Extract the finite probability proof for candidate `j` in a misspecified pool `M`. -/
theorem familyMember_isProbabilityOn {m k : ℕ} (M : Family m k) (j : Fin m) :
    IsProbabilityOn univ (M.Q j) :=
  ⟨fun x _ ↦ (M.positive j x).le, M.normalized j⟩

private theorem trim_rnDeriv_toReal_of_eq {Ω : Type*} {m₀ m : MeasurableSpace Ω}
    (hm : m₀ ≤ m) (heq : m₀ = m) (μ₁ μ₀ : Measure[m] Ω) (w : Ω) :
    ((μ₁.trim hm).rnDeriv (μ₀.trim hm) w).toReal = (μ₁.rnDeriv μ₀ w).toReal := by
  subst heq
  have h1 : μ₁.trim hm = μ₁ := Measure.ext fun s hs ↦ trim_measurableSet_eq hm hs
  have h0 : μ₀.trim hm = μ₀ := Measure.ext fun s hs ↦ trim_measurableSet_eq hm hs
  rw [h1, h0]

/-- **Composition 1 (Unified Information-Geometric Statistical Resolution Ceiling):**
For any regular parametric finite model `p` at interior parameter `θ` (defining
data law `P := lawOfRegular hreg`), any finite Bayesian candidate pool `M`, any
candidate `j`, any positive sample size `n`, any estimator `T`, any interior
Type-I error tolerance `ε ∈ (0, 1)`, any sequential significance level `α > 0`,
and any filtration `ℱ` on the `n`-sample space `Fin n → Fin k`:
1. **Exact cross-module identifications:** the `n`-sample product mass of `p` at
   `θ` equals `iid P.val n`, `kl P (M.Q j) = klNats P.val (M.Q j)`, and the
   measure-theoretic KL divergence equals `ENNReal.ofReal (klNats P.val (M.Q j))`.
2. **Fisher-metric Cramér-Rao floor:** the `n`-sample Fisher information equals
   `n * fisherInformation p θ`, and every estimator `T` obeys the finite-sample
   Cramér-Rao variance inequality evaluated directly on `iid P.val n`.
3. **Finite-blocklength Stein ceiling and sharp asymptotic limit:** the optimal
   Type-II error exponent at block length `n` is capped above by
   `kl P (M.Q j) / (1 - ε) + Real.binEntropy ε / (n * (1 - ε))`, and converges
   as `N → ∞` to `kl P (M.Q j)`.
4. **Almost-sure misspecified Bayesian concentration:** under `iidLaw P`, the
   posterior concentrates on `minimizers P M` with exact negative exponential
   decay rate outside it, and for every pair `(i, j)` the per-observation log
   posterior odds converge to the exact Stein-exponent difference
   `klNats P.val (M.Q j) - klNats P.val (M.Q i)`.
5. **Optional-stopping and Ville anytime Bayes-factor ceiling:** on the exact
   `n`-sample product measures `μ₀` (under `P`) and `μ₁` (under `M.Q j`),
   `μ₁ ≪ μ₀` holds automatically, `likelihoodRatio μ₀ μ₁ ℱ` is a `μ₀`-martingale
   preserving expectation `1` at every finite `ℱ`-stopping time `τ`, obeys
   Ville's anytime crossing bound `μ₀.real {w | ∃ t, 1 / α ≤ likelihoodRatio μ₀ μ₁ ℱ t w} ≤ α`,
   and whenever `ℱ t` resolves the full sample sigma-algebra, equals the exact
   pointwise ratio `iid (M.Q j) n w / independentMass (fun _ : Fin n ↦ p) θ w`. -/
theorem unified_statistical_resolution_ceiling
    {m k n : ℕ} [NeZero m] (hn : 0 < n)
    {p : ℝ → Fin k → ℝ} {θ : ℝ} (hreg : RegularAt p θ)
    (M : Family m k) (j : Fin m)
    (T : (Fin n → Fin k) → ℝ)
    {ε α : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hα : 0 < α)
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin n → Fin k))) :
    let P := lawOfRegular hreg
    let pSample := independentMass (fun _ : Fin n ↦ p)
    let μ₀ := discreteMeasure (iid_prob P.property n)
    let μ₁ := discreteMeasure (iid_prob (familyMember_isProbabilityOn M j) n)
    (pSample θ = iid P.val n ∧
     kl P (M.Q j) = klNats P.val (M.Q j) ∧
     InformationTheory.klDiv (discreteMeasure P.property)
       (discreteMeasure (familyMember_isProbabilityOn M j)) =
         ENNReal.ofReal (klNats P.val (M.Q j))) ∧
    (fisherInformation pSample θ = (n : ℝ) * fisherInformation p θ ∧
     (deriv (fun t ↦ expectation (pSample t) T) θ) ^ 2 ≤
       variance (iid P.val n) T * ((n : ℝ) * fisherInformation p θ)) ∧
    (-Real.log (optimalBeta (iid P.val n) (iid (M.Q j) n) ε) / n ≤
       kl P (M.Q j) / (1 - ε) + Real.binEntropy ε / (n * (1 - ε)) ∧
     Tendsto (fun N : ℕ ↦ -Real.log (optimalBeta (iid P.val N) (iid (M.Q j) N) ε) / N)
       atTop (𝓝 (kl P (M.Q j)))) ∧
    (∀ᵐ obs ∂iidLaw P,
      Tendsto (fun N ↦ posterior M (frequency obs N) N (minimizers P M)) atTop (𝓝 1) ∧
      (∀ hs : (minimizers P M)ᶜ.Nonempty,
        let rate := -(minKL P M (minimizers P M)ᶜ hs - minKL P M univ univ_nonempty)
        rate < 0 ∧ Tendsto (fun N ↦ Real.log (posterior M (frequency obs N) N
          (minimizers P M)ᶜ) / N) atTop (𝓝 rate)) ∧
      (∀ i : Fin m,
        Tendsto (fun N ↦ Real.log (posterior M (frequency obs N) N {i} /
          posterior M (frequency obs N) N {j}) / N) atTop
          (𝓝 (klNats P.val (M.Q j) - klNats P.val (M.Q i))))) ∧
    (μ₁ ≪ μ₀ ∧
     Martingale (likelihoodRatio μ₀ μ₁ ℱ) ℱ μ₀ ∧
     (∀ (τ : (Fin n → Fin k) → ℕ),
       IsStoppingTime ℱ (fun w ↦ (τ w : WithTop ℕ)) →
       ∫ w, likelihoodRatio μ₀ μ₁ ℱ (τ w) w ∂μ₀ = 1) ∧
     μ₀.real {w | ∃ t, 1 / α ≤ likelihoodRatio μ₀ μ₁ ℱ t w} ≤ α ∧
     (∀ t : ℕ, ℱ t = (inferInstance : MeasurableSpace (Fin n → Fin k)) →
       ∀ w : Fin n → Fin k,
         likelihoodRatio μ₀ μ₁ ℱ t w = iid (M.Q j) n w / pSample θ w)) := by
  dsimp only
  set P := lawOfRegular hreg
  set pSample := independentMass (fun _ : Fin n ↦ p)
  set qProb := familyMember_isProbabilityOn M j
  set μ₀ := discreteMeasure (iid_prob P.property n)
  set μ₁ := discreteMeasure (iid_prob qProb n)
  have hSampleEq : pSample θ = iid P.val n := rfl
  have hKlEq : kl P (M.Q j) = klNats P.val (M.Q j) := rfl
  have hKlEqAll (a : Fin m) : kl P (M.Q a) = klNats P.val (M.Q a) := rfl
  have hSupPQ : SupportIncluded univ P.val (M.Q j) := fun x _ _ ↦ M.positive j x
  have hSupQP : SupportIncluded univ (M.Q j) P.val := fun x _ _ ↦ hreg.positive x
  have hSupIid : SupportIncluded univ (iid (M.Q j) n) (iid P.val n) :=
    iid_support qProb hSupQP n
  have hIidPos : ∀ w : Fin n → Fin k, 0 < iid P.val n w := fun w ↦
    Finset.prod_pos fun i _ ↦ hreg.positive (w i)
  have hac : μ₁ ≪ μ₀ :=
    (discreteMeasure_ac_iff (iid_prob qProb n) (iid_prob P.property n)).2 hSupIid
  refine ⟨⟨hSampleEq, hKlEq, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨hac, ?_, ?_, ?_, ?_⟩⟩
  · simpa [hKlEq] using kl_as_measure_divergence P M j
  · have hF := fisherInformation_independent (ι := Fin n) (q := fun _ ↦ p) (fun _ ↦ hreg)
    simpa [pSample, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hF
  · have hCR := cramer_rao_inequality (regularAt_independent (ι := Fin n) (q := fun _ ↦ p)
      (fun _ ↦ hreg)) T
    have hF : fisherInformation pSample θ = (n : ℝ) * fisherInformation p θ := by
      have h := fisherInformation_independent (ι := Fin n) (q := fun _ ↦ p) (fun _ ↦ hreg)
      simpa [pSample, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
    change (deriv (fun t ↦ expectation (pSample t) T) θ) ^ 2 ≤
      variance (pSample θ) T * fisherInformation pSample θ at hCR
    rw [hF, hSampleEq] at hCR
    exact hCR
  · simpa only [hKlEq] using stein_exponent_upper P.property qProb hSupPQ hn hε₀.le hε₁
  · simpa only [hKlEq] using stein_limit P.property qProb hSupPQ hε₀ hε₁
  · filter_upwards [frequency_iid P] with obs hobs
    obtain ⟨hconc, hrate⟩ := posterior_mass_on_kl_minimizers P M (frequency obs) hobs
    refine ⟨hconc, hrate, fun i ↦ ?_⟩
    simpa only [hKlEqAll] using posterior_log_odds_rate P M (frequency obs) hobs i j
  · exact likelihoodRatio_martingale (ℱ := ℱ) hac
  · intro τ hτ
    have hopt := finite_optional_stopping (μ := μ₀) (ℱ := ℱ)
      (likelihoodRatio_martingale (ℱ := ℱ) hac) τ hτ
    have hzero : ∫ w, likelihoodRatio μ₀ μ₁ ℱ 0 w ∂μ₀ = 1 := by
      simpa using setIntegral_likelihoodRatio (ℱ := ℱ) hac 0 MeasurableSet.univ
    exact hopt.trans hzero
  · exact ville_bayesFactor_anytime (ℱ := ℱ) hac hα
  · intro t ht w
    unfold likelihoodRatio
    rw [trim_rnDeriv_toReal_of_eq (ℱ.le t) ht μ₁ μ₀ w]
    rw [rnDeriv_toReal_at (iid_prob qProb n) (iid_prob P.property n) hSupIid (hIidPos w)]
    rfl

end StatisticalResolution

/-! ## 2. Communication, Compression, Monadic Effects, and Self-Reference Limits -/

section CommunicationCompressionDiagonalMonad

open CategoryTheory
open DDF.Foundations.InformationAndCoding
  (IsProbabilityOn entropy entropy_uniform uniformMass fairBit fairBit_isProbabilityOn
   secondMarginal channelJoint Source bscRow bscRow_isProbabilityOn binaryEntropy binaryEntropy_half)
open DDF.Interop.AlgorithmicInformationAndMDL (codingPrior)
open DDF.Interop.FanoAndChannelCapacity (bscCapacity bscCapacity_eq)
open DDF.Interop.FixedPointSelfReferenceAndLimits (PointSurjective)
open DDF.DeepReality.ShannonSourceChannelSeparation
open DDF.DeepReality.CategoryTheoryMonadsAndEffects
open DDF.FrontierDiscovery.AlgorithmicInformationKolmogorovIncompressibility
open DDF.FrontierDiscovery.UniversalDiagonalCantorTarskiRiceGodel
open DDF.Groundings.FoundationGodelIncompletenessBridge (StandardTruth)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment

/-- Uniform probability distribution over all binary words of length `n`. -/
def uniformWordLaw (n : ℕ) : Word → ℝ := fun _ ↦ 1 / (2 : ℝ) ^ n

theorem uniformWordLaw_isProbabilityOn (n : ℕ) :
    IsProbabilityOn (wordsOfLength n) (uniformWordLaw n) := by
  refine ⟨fun _ _ ↦ by unfold uniformWordLaw; positivity, ?_⟩
  simp [uniformWordLaw, card_wordsOfLength]

theorem entropy_uniformWordLaw (n : ℕ) :
    entropy (wordsOfLength n) (uniformWordLaw n) = (n : ℝ) := by
  have hne : (wordsOfLength n).Nonempty :=
    Finset.card_pos.mp (by rw [card_wordsOfLength]; exact Nat.two_pow_pos n)
  have hcard : ((wordsOfLength n).card : ℝ) = (2 : ℝ) ^ n := by
    rw [card_wordsOfLength]; norm_cast
  have hfun : uniformWordLaw n = uniformMass (wordsOfLength n) := by
    funext _; simp [uniformWordLaw, uniformMass, card_wordsOfLength]
  rw [hfun, entropy_uniform hne, hcard, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
    mul_one]

/-- Lift any finite `Source β` to an object of `CategoryTheoryMonadsAndEffects.FDist β`. -/
def sourceToFDist {β : Type} [Fintype β] (s : Source β) : FDist β where
  pmf := PMF.ofFintype (fun b ↦ ENNReal.ofReal (s.mass b)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ s.isProbabilityOn.1 b (mem_univ b)),
      s.isProbabilityOn.2, ENNReal.ofReal_one])
  finite_support := Set.toFinite _

/-- Interpret any memoryless channel `W : ι → Source β` as a Kleisli arrow
`ι → FDist β` in `beliefMonad`. -/
def channelKernel {ι β : Type} [Fintype β] (W : ι → Source β) : ι → FDist β :=
  fun a ↦ sourceToFDist (W a)

/-- Pushing an input source through the monadic Kleisli bind of `channelKernel W`
recovers the exact Shannon output marginal `secondMarginal (channelJoint ...)`. -/
theorem channelKernel_bind_pmf {ι β : Type} [Fintype ι] [Fintype β]
    (W : ι → Source β) (q : Source ι) (y : β) :
    ((sourceToFDist q).bind (channelKernel W)).pmf y =
      ENNReal.ofReal (secondMarginal (channelJoint q.mass (fun a ↦ (W a).mass)) y) := by
  have hsum :
      ((sourceToFDist q).bind (channelKernel W)).pmf y =
        ∑ x : ι, (sourceToFDist q).pmf x * (channelKernel W x).pmf y := by
    rw [FDist.bind_mass]
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
    have hx' : x ∉ (sourceToFDist q).pmf.support := fun h ↦
      hx ((sourceToFDist q).finite_support.mem_toFinset.mpr h)
    rw [((sourceToFDist q).pmf.apply_eq_zero_iff x).mpr hx', zero_mul]
  rw [hsum]
  simp only [sourceToFDist, channelKernel, PMF.ofFintype_apply, secondMarginal, channelJoint]
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦
    mul_nonneg (q.isProbabilityOn.1 x (mem_univ x)) ((W x).isProbabilityOn.1 y (mem_univ y))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ENNReal.ofReal_mul (q.isProbabilityOn.1 x (mem_univ x))]

/-- Fair-flip binary symmetric channel (`ε = 1 / 2`) in the `ShannonSourceChannelSeparation`
channel representation. -/
def fairNoiseChannel : Bool → Source Bool :=
  fun a ↦ Source.ofMass (bscRow (1 / 2) a)
    (bscRow_isProbabilityOn ⟨by norm_num, by norm_num⟩ a)

/-- The monadic Kleisli kernel of `fairNoiseChannel` maps every input bit to
`FDist.fairCoin`. -/
theorem channelKernel_fairNoiseChannel (a : Bool) :
    channelKernel fairNoiseChannel a = FDist.fairCoin := by
  apply FDist.ext
  apply PMF.ext
  intro b
  simp only [channelKernel, sourceToFDist, fairNoiseChannel, Source.mass_ofMass,
    PMF.ofFintype_apply, FDist.fairCoin, FDist.coin_mass, bscRow]
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]; norm_num
  cases a <;> cases b <;> norm_num [hhalf]

/-- Semantic program property: on input `0`, a partial recursive code outputs
the encoding of a binary word with Kolmogorov complexity at least `n` under `U`. -/
def highComplexityOutput (U : Machine) (n : ℕ) : Set (ℕ →. ℕ) :=
  {f | ∃ x : Word, f 0 = Part.some (Encodable.encode x) ∧ (n : ℕ∞) ≤ K U x}

/-- Direct Rice-Kolmogorov bridge: for every universal machine `U` and every
threshold `n` above `K U []`, deciding whether a program outputs an
`n`-incompressible word on input `0` is undecidable. -/
theorem highComplexityOutput_undecidable {U : Machine} (hU : IsUniversal U)
    {n : ℕ} (hn : (K U []).toNat < n) :
    ¬ ComputablePred (fun c : Nat.Partrec.Code ↦
      Nat.Partrec.Code.eval c ∈ highComplexityOutput U n) := by
  obtain ⟨xInc, _, hxInc⟩ := exists_incompressible_of_length U n
  apply rice (highComplexityOutput U n)
    (yes := Nat.Partrec.Code.const (Encodable.encode xInc))
    (no := Nat.Partrec.Code.const (Encodable.encode ([] : Word)))
  · exact ⟨xInc, Nat.Partrec.Code.eval_const _ _, hxInc⟩
  · rintro ⟨x, hEq, hxK⟩
    rw [Nat.Partrec.Code.eval_const] at hEq
    have hEnc : Encodable.encode ([] : Word) = Encodable.encode x :=
      Part.some_inj.mp hEq
    have hxNil : x = [] := (Encodable.encode_injective hEnc).symm
    subst hxNil
    have hKfin : K U [] = ((K U []).toNat : ℕ∞) := (ENat.natCast_toNat (hU.K_ne_top [])).symm
    rw [hKfin] at hxK
    exact (Nat.not_le_of_gt hn) (ENat.natCast_le_natCast.mp hxK)

/-- **Composition 2 (Communication, Compression, Monadic Effects, and Self-Reference Limits):**
1. **Prefix-free Shannon + Kolmogorov incompressibility on `wordsOfLength n`:**
   For every block length `n`, saving `c`, description machine `U`, and
   prefix-free injective encoder `code` on `wordsOfLength n`, average codeword
   length is bounded below by `entropy (wordsOfLength n) (uniformWordLaw n) = n`,
   at least `2^n - (2^(n - c) - 1)` strings of length `n` (fraction `>= 1 - 2^(-c)`)
   have `K U x >= n - c`, and some string of length `n` has `K U x >= n`.
2. **Monadic channel semantics and fair-coin symmetry barrier:**
   Every memoryless channel `W : ι → Source β` acts as a `beliefMonad` Kleisli
   arrow `channelKernel W` reproducing the exact Shannon output marginal via
   `FDist.bind`. For `fairNoiseChannel`, every input maps to `FDist.fairCoin`,
   which is `Bool.not`-invariant (`map_not_fair`), lies outside deterministic
   `lawToBelief`, has zero Shannon capacity forbidding reliable transmission of
   `fairBit`, and obstructs every natural deterministic evaluator
   `beliefMonad ⟶ lawMonad` by the exact same fixed-point-free `Bool.not`
   involution that forbids every point-surjective Boolean Lawvere table.
3. **Berry-Rice-Tarski-Gödel self-reference and complexity undefinability:**
   For every universal machine `U`, every computable lower bound on `K U` is
   globally bounded, `K U` is uncomputable, deciding whether a `Code` outputs a
   word with `K U x >= n` (for `n > (K U []).toNat`) is undecidable by `rice`,
   truth in standard arithmetic is undefinable (`arithmetic_tarski`), and every
   consistent r.e. extension of `𝗣𝗔⁻` (in particular `𝗣𝗔`) is incomplete. -/
theorem shannon_kolmogorov_diagonal_monad_limits :
    (∀ (n c : ℕ) (U : Machine) (code : Word → Word),
      Set.InjOn code (wordsOfLength n : Set Word) →
      DDF.FrontierDiscovery.AlgorithmicInformationKolmogorovIncompressibility.IsPrefixFree
        ((wordsOfLength n).image code) →
      entropy (wordsOfLength n) (uniformWordLaw n) = (n : ℝ) ∧
      (n : ℝ) ≤ averageLength (wordsOfLength n) (uniformWordLaw n) (fun x ↦ (code x).length) ∧
      2 ^ n - (2 ^ (n - c) - 1) ≤ (incompressibleWords U n (n - c)).card ∧
      1 - (2 : ℝ) ^ (-(c : ℤ)) ≤ (incompressibleWords U n (n - c)).card / (2 : ℝ) ^ n ∧
      ∃ x, x.length = n ∧ (n : ℕ∞) ≤ K U x) ∧
    (∀ {ι β : Type} [Fintype ι] [Nonempty ι] [Fintype β]
        (W : ι → Source β) (q : Source ι) (y : β),
      ((sourceToFDist q).bind (channelKernel W)).pmf y =
        ENNReal.ofReal (secondMarginal (channelJoint q.mass (fun a ↦ (W a).mass)) y)) ∧
    ((∀ a : Bool, channelKernel fairNoiseChannel a = FDist.fairCoin) ∧
     FDist.fairCoin.map Bool.not = FDist.fairCoin ∧
     FDist.fairCoin ∉ Set.range (lawToBelief.app Bool) ∧
     channelCapacity fairNoiseChannel = 0 ∧
     (∀ (enc : ∀ n, Block Bool (n + 1) → Fin (n + 1) → Bool)
        (dec : ∀ n, Block Bool (n + 1) → Block Bool (n + 1)),
       ¬ Tendsto (fun n ↦ blockError fairNoiseChannel fairBit (n + 1) (enc n) (dec n))
         atTop (𝓝 0)) ∧
     IsEmpty (beliefMonad.{0}.toFunctor ⟶ 𝟭 (Type 0)) ∧
     IsEmpty (beliefMonad.{0} ⟶ lawMonad) ∧
     (∀ (A : Type) (table : A → A → Bool), ¬ PointSurjective table)) ∧
    ((∀ {U : Machine}, IsUniversal U →
        (∀ {f : Word → ℕ}, Computable f → (∀ x, (f x : ℕ∞) ≤ K U x) → ∃ b, ∀ x, f x ≤ b) ∧
        (¬ ∃ f : Word → ℕ, Computable f ∧ ∀ x, (f x : ℕ∞) = K U x) ∧
        (∀ n : ℕ, (K U []).toNat < n →
          ¬ ComputablePred (fun c : Nat.Partrec.Code ↦
            Nat.Partrec.Code.eval c ∈ highComplexityOutput U n))) ∧
     IsUniversal universalMachine ∧
     ¬ Computable (fun x ↦ (K universalMachine x).toNat) ∧
     (¬ ∃ p : ArithmeticSemisentence 1,
       ∀ s : ArithmeticSentence, StandardTruth (p/[⌜s⌝]) ↔ StandardTruth s) ∧
     (∃ s : ArithmeticSentence, StandardTruth s ∧ Independent 𝗣𝗔 s)) := by
  refine ⟨?_, ?_, ⟨channelKernel_fairNoiseChannel, FDist.map_not_fair, fair_outside_law,
    ?_, ?_, no_belief_evaluation, no_reverse_monad_morphisms.1, ?_⟩,
    ⟨?_, universalMachine_isUniversal, universal_complexity_not_computable,
      arithmetic_tarski, peano_godel⟩⟩
  · intro n c U code hInj hPF
    have hH := entropy_uniformWordLaw n
    have hK : kraftMass (wordsOfLength n) (fun x ↦ (code x).length) ≤ 1 := by
      unfold kraftMass
      have hPrior (k : ℕ) : codingPrior k = (2 : ℝ) ^ (-(k : ℤ)) := by
        simp [codingPrior, zpow_neg, inv_pow]
      simp_rw [hPrior]
      rw [← Finset.sum_image (f := fun w : Word ↦ (2 : ℝ) ^ (-(w.length : ℤ))) hInj]
      exact kraft_inequality_prefix_free _ hPF
    have hLB := source_coding_lower_bound (uniformWordLaw_isProbabilityOn n) hK
    rw [hH] at hLB
    exact ⟨hH, hLB, exists_incompressible_string U n c, incompressible_fraction U n c,
      exists_incompressible_of_length U n⟩
  · intro _ _ _ _ _ W q y
    exact channelKernel_bind_pmf W q y
  · have hε : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
    unfold fairNoiseChannel
    rw [channelCapacity_bsc hε, bscCapacity_eq hε, binaryEntropy_half]
    norm_num
  · intro enc dec
    exact fair_noise_precludes_reliability enc dec
  · intro A table hSurj
    obtain ⟨b, hb⟩ := lawvere table hSurj Bool.not
    exact (Bool.not_eq_self b).mp hb
  · intro U hU
    exact ⟨fun hf hl ↦ computable_lower_bound_bounded hU hf hl,
      kolmogorov_not_computable hU,
      fun _ hn ↦ highComplexityOutput_undecidable hU hn⟩

end CommunicationCompressionDiagonalMonad

/-! ## 3. Control, Contraction, Chaos, and Physical Grid Synchronization -/

section ControlContractionChaosGrid

open DDF.DeepReality.OptimalControlAndBellmanOptimality
open DDF.FrontierDiscovery.TopologicalFixedPointBrouwerAndBanachContraction
open DDF.FrontierDiscovery.NonLinearDynamicsBifurcationChaosAndSharkovsky
open DDF.FrontierDiscovery.GridPhaseSynchronizationAndFaultCurrent
open DDF.Foundations.DynamicalSystemsAndControl (decay)

private theorem abs_sup'_sub_sup'_le {A : Type*} {t : Finset A} (ht : t.Nonempty)
    {f g : A → ℝ} {c : ℝ} (hfg : ∀ a ∈ t, |f a - g a| ≤ c) :
    |t.sup' ht f - t.sup' ht g| ≤ c := by
  have h1 : t.sup' ht f ≤ t.sup' ht g + c := by
    apply Finset.sup'_le
    intro a ha
    have hab := (abs_le.mp (hfg a ha)).2
    have hle := Finset.le_sup' g ha
    linarith
  have h2 : t.sup' ht g ≤ t.sup' ht f + c := by
    apply Finset.sup'_le
    intro a ha
    have hab := (abs_le.mp (hfg a ha)).1
    have hle := Finset.le_sup' f ha
    linarith
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Every finite-state discounted Bellman backup operator with `β < 1` is a
global Banach contraction on the complete normed space `S → ℝ`. -/
theorem bellman_backup_contracting {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : ControlSystem S A) {β : ℝ≥0} (hβ : β < 1) :
    ContractingWith β (M.backup (β : ℝ)) := by
  refine ⟨hβ, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
  rw [dist_pi_le_iff (mul_nonneg β.coe_nonneg dist_nonneg)]
  intro s
  rw [Real.dist_eq]
  unfold ControlSystem.backup
  apply abs_sup'_sub_sup'_le Finset.univ_nonempty
  intro a _
  unfold ControlSystem.score
  have hdiff : M.reward s a + (β : ℝ) * w₁ (M.step s a) -
      (M.reward s a + (β : ℝ) * w₂ (M.step s a)) =
      (β : ℝ) * (w₁ (M.step s a) - w₂ (M.step s a)) := by ring
  rw [hdiff, abs_mul, abs_of_nonneg β.coe_nonneg]
  exact mul_le_mul_of_nonneg_left
    ((Real.dist_eq _ _).symm.trans_le (dist_le_pi_dist w₁ w₂ (M.step s a))) β.coe_nonneg

/-- Finite-horizon backward induction `M.value β k` is exact `k`-step iteration
of the Bellman contraction `M.backup β` starting from `M.terminal`. -/
theorem bellman_value_eq_iterate {S A : Type*} [Fintype A] [Nonempty A]
    (M : ControlSystem S A) (β : ℝ) (k : ℕ) :
    M.value β k = (M.backup β)^[k] M.terminal := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

/-- Perturb a control system by charging endogenous AC grid fault-power loss
`faultPower g V₀ (φ s) V₀ φ₀` at each state `s` relative to invariant bus `(V₀, φ₀)`. -/
def faultPenalizedControl {S A : Type*} (M : ControlSystem S A)
    (g V₀ φ₀ : ℝ) (φ : S → ℝ) : ControlSystem S A where
  step := M.step
  reward s a := M.reward s a - faultPower g V₀ (φ s) V₀ φ₀
  terminal := M.terminal

/-- **Banach Perturbation Pricing of Endogenous AC Fault Power:**
Charging matched-voltage AC fault-power dissipation on a finite-state discounted
control system shifts the unique infinite-horizon Bellman fixed point by at most
`(4 * g * V₀ * V₀) / (1 - β)`, and vanishes identically when every state is
phase-aligned with the bus. -/
theorem bellman_faultPower_fixedPoint_bound {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : ControlSystem S A) {β : ℝ≥0} (hβ : β < 1)
    {g V₀ φ₀ : ℝ} (hg : 0 < g) (hV₀ : 0 < V₀) (φ : S → ℝ) :
    let Mf := faultPenalizedControl M g V₀ φ₀ φ
    let hM := bellman_backup_contracting M hβ
    let hMf := bellman_backup_contracting Mf hβ
    ‖hM.fixedPoint (M.backup β) - hMf.fixedPoint (Mf.backup β)‖ ≤
      (4 * g * V₀ * V₀) / (1 - (β : ℝ)) ∧
    ((∀ s, Real.cos (φ s - φ₀) = 1) →
      hMf.fixedPoint (Mf.backup β) = hM.fixedPoint (M.backup β)) := by
  dsimp only
  set Mf := faultPenalizedControl M g V₀ φ₀ φ
  have hM := bellman_backup_contracting M hβ
  have hMf := bellman_backup_contracting Mf hβ
  have hmax := (synchronizing_torque_sign_and_stability hg hV₀ hV₀).2.2.2.2.2.2 φ₀
  have hstepBound : ∀ w : S → ℝ, ‖M.backup β w - Mf.backup β w‖ ≤ 4 * g * V₀ * V₀ := by
    intro w
    rw [← dist_eq_norm, dist_pi_le_iff (by positivity)]
    intro s
    rw [Real.dist_eq]
    unfold ControlSystem.backup
    apply abs_sup'_sub_sup'_le Finset.univ_nonempty
    intro a _
    unfold ControlSystem.score
    have hdiff :
        (M.reward s a + (β : ℝ) * w (M.step s a)) -
          (Mf.reward s a + (β : ℝ) * w (Mf.step s a)) =
        faultPower g V₀ (φ s) V₀ φ₀ := by
      simp [Mf, faultPenalizedControl]
    rw [hdiff, abs_of_nonneg (faultPower_nonneg hg.le V₀ (φ s) V₀ φ₀)]
    exact hmax.2 (φ s)
  have hbdd : BddAbove (Set.range fun w : S → ℝ ↦ ‖M.backup β w - Mf.backup β w‖) :=
    ⟨4 * g * V₀ * V₀, by rintro _ ⟨w, rfl⟩; exact hstepBound w⟩
  have hpert := banach_fixedPoint_perturbation hM hMf hbdd
  have hsup : (⨆ w : S → ℝ, ‖M.backup β w - Mf.backup β w‖) ≤ 4 * g * V₀ * V₀ :=
    ciSup_le hstepBound
  have hden : 0 < 1 - (β : ℝ) := sub_pos.mpr hβ
  refine ⟨hpert.trans (div_le_div_of_nonneg_right hsup hden.le), fun hsync ↦ ?_⟩
  have hzero : ∀ s, faultPower g V₀ (φ s) V₀ φ₀ = 0 := fun s ↦
    (fault_power_eq_zero_iff hg hV₀ hV₀ (φ s) φ₀).mpr ⟨rfl, hsync s⟩
  have hEqOp : Mf.backup β = M.backup β := by
    funext w s
    unfold ControlSystem.backup ControlSystem.score
    congr 1
    funext a
    simp [Mf, faultPenalizedControl, hzero s]
  have hFixMf' : Function.IsFixedPt (M.backup β) (hMf.fixedPoint (Mf.backup β)) := by
    change M.backup β (hMf.fixedPoint (Mf.backup β)) = hMf.fixedPoint (Mf.backup β)
    rw [← hEqOp]
    exact hMf.fixedPoint_isFixedPt
  exact hM.fixedPoint_unique hFixMf'

/-- No Banach contraction on any metric space can possess a point of minimal
period `n >= 2`. -/
theorem contracting_no_minimalPeriod_ge_two {E : Type*} [MetricSpace E]
    {L : ℝ≥0} {f : E → E} (hf : ContractingWith L f) {x : E} {n : ℕ} (hn : 2 ≤ n) :
    Function.minimalPeriod f x ≠ n := by
  intro hper
  have hret : f^[n] x = x := hper ▸ Function.isPeriodicPt_minimalPeriod f x
  have hiter : dist (f^[n] (f x)) (f^[n] x) ≤ ((L ^ n : ℝ≥0) : ℝ) * dist (f x) x :=
    (hf.2.iterate n).dist_le_mul (f x) x
  have hcomm : f^[n] (f x) = f x := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hret]
  rw [hcomm, hret] at hiter
  have hpowLt : ((L ^ n : ℝ≥0) : ℝ) < 1 := by
    simpa using pow_lt_one₀ L.coe_nonneg (show (L : ℝ) < 1 from hf.1) (by omega)
  have hdist0 : dist (f x) x = 0 := by
    by_contra hne
    have hpos : 0 < dist (f x) x := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
    have hlt : ((L ^ n : ℝ≥0) : ℝ) * dist (f x) x < 1 * dist (f x) x :=
      mul_lt_mul_of_pos_right hpowLt hpos
    linarith
  have hfix : f x = x := dist_eq_zero.mp hdist0
  have hone : Function.minimalPeriod f x = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
  omega

/-- Discrete time-`Δt` stroboscopic step of the overdamped Kuramoto half-angle
tangent coordinate `y = tan(Δφ / 2)`. -/
def kuramotoHalfStep (g V V₀ Δt : ℝ) (y : ℝ) : ℝ :=
  Real.exp (-(g * V * V₀) * Δt) * y

/-- Constant-bias perturbation of the discrete Kuramoto half-angle step. -/
def kuramotoHalfStepBiased (g V V₀ Δt u : ℝ) (y : ℝ) : ℝ :=
  kuramotoHalfStep g V V₀ Δt y + u

theorem kuramotoHalfStep_contracting {g V V₀ Δt : ℝ}
    (hg : 0 < g) (hV : 0 < V) (hV₀ : 0 < V₀) (hΔt : 0 < Δt) :
    let L : ℝ≥0 := ⟨Real.exp (-(g * V * V₀) * Δt), (Real.exp_pos _).le⟩
    ContractingWith L (kuramotoHalfStep g V V₀ Δt) ∧
    (∀ u : ℝ, ContractingWith L (kuramotoHalfStepBiased g V V₀ Δt u)) := by
  dsimp only
  set L : ℝ≥0 := ⟨Real.exp (-(g * V * V₀) * Δt), (Real.exp_pos _).le⟩
  have hLt : L < 1 := by
    change Real.exp (-(g * V * V₀) * Δt) < 1
    rw [Real.exp_lt_one_iff]
    have hk : 0 < g * V * V₀ := mul_pos (mul_pos hg hV) hV₀
    nlinarith
  have hLip : LipschitzWith L (kuramotoHalfStep g V V₀ Δt) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, kuramotoHalfStep, kuramotoHalfStep, ← mul_sub,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    rfl
  refine ⟨⟨hLt, hLip⟩, fun u ↦ ⟨hLt, ?_⟩⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Real.dist_eq, kuramotoHalfStepBiased, kuramotoHalfStepBiased,
    add_sub_add_right_eq_sub, kuramotoHalfStep, kuramotoHalfStep, ← mul_sub,
    abs_mul, abs_of_pos (Real.exp_pos _)]
  rfl

theorem kuramotoHalfStep_iterate_eq_decay (g V V₀ Δt y₀ : ℝ) (n : ℕ) :
    (kuramotoHalfStep g V V₀ Δt)^[n] y₀ = decay y₀ (g * V * V₀) ((n : ℝ) * Δt) := by
  induction n with
  | zero => simp [decay]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold kuramotoHalfStep decay
    rw [Nat.cast_succ, add_mul, one_mul, mul_add, Real.exp_add]
    ring

/-- Self-map of `[0, 1]` induced by `logistic r` for `r ∈ [0, 4]`. -/
def logisticOnUnit {r : ℝ} (hr0 : 0 ≤ r) (hr4 : r ≤ 4) (x : Set.Icc (0 : ℝ) 1) :
    Set.Icc (0 : ℝ) 1 :=
  ⟨logistic r x.val,
    mul_nonneg (mul_nonneg hr0 x.2.1) (sub_nonneg.mpr x.2.2),
    by
      unfold logistic
      have hq : x.val * (1 - x.val) ≤ 1 / 4 := by nlinarith [sq_nonneg (x.val - 1 / 2)]
      have hnn : 0 ≤ x.val * (1 - x.val) := mul_nonneg x.2.1 (sub_nonneg.mpr x.2.2)
      nlinarith⟩

/-- **Composition 3 (Control, Contraction, Chaos, and Physical Synchronization Frontier):**
1. **Contractive Bellman control priced by endogenous AC fault power:**
   For every finite-state control system `M`, discount `β < 1`, positive tie
   conductance `g > 0`, voltage `V₀ > 0`, and state phases `φ : S → ℝ`:
   `M.backup β` is a Banach contraction whose iterates `M.value β k` attain the
   finite-horizon `IsGreatest` optimum and converge to the unique infinite-horizon
   fixed point; charging endogenous AC fault power `faultPower g V₀ (φ s) V₀ φ₀`
   shifts that fixed point by at most `(4 * g * V₀ * V₀) / (1 - β)` (and by `0`
   at bus synchronization), while the renewable fishery exhibits the exact
   patience regime split (`β > 1/2` permanent stewardship dominates greedy
   liquidation; `β >= 1/3` patient policy is finite-horizon optimal).
2. **Contractive Kuramoto synchronization vs. zero-conductance freeze and antiphase cliff:**
   At `g, V, V₀, Δt > 0`, `kuramotoHalfStep g V V₀ Δt` is a global Banach
   contraction on `ℝ` matching `kuramotoTrajectory` at every sample time `n * Δt`,
   its perturbed fixed point under constant bias `u` is bounded by
   `|u| / (1 - exp(-(g * V * V₀) * Δt))`, every nonzero trajectory descends
   `syncPotential` strictly to `0` (while `g = 0` freezes phase forever), and
   `Δφ = π` is an unstable negative-curvature antiphase saddle attaining peak
   matched-voltage fault power `4 * g * V₀ * V₀`.
3. **Sharp contraction-vs-chaos boundary:**
   No Banach contraction on any metric space can possess a minimal period `n >= 2`.
   In the logistic family: for `1 < r < 3`, the nonzero fixed point `1 - 1/r` is
   locally attracting with no period-2 orbit; at `r = 3`, its multiplier hits
   `|deriv| = 1`; for `3 < r`, it becomes repelling and spawns a period-2 orbit
   blocking global contractivity; and at `r = 4`, `brouwer_interval` still
   guarantees a fixed point in `[0, 1]` while `logistic 4` fails contractivity
   for every `L < 1` and realizes every positive minimal period `n >= 1`. -/
theorem bellman_banach_chaos_grid_dynamics_frontier :
    (∀ {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
        (M : ControlSystem S A) {β : ℝ≥0} (hβ : β < 1)
        {g V₀ φ₀ : ℝ} (hg : 0 < g) (hV₀ : 0 < V₀) (φ : S → ℝ),
      let Mf := faultPenalizedControl M g V₀ φ₀ φ
      let hM := bellman_backup_contracting M hβ
      let hMf := bellman_backup_contracting Mf hβ
      (∀ k s, IsGreatest {v : ℝ | ∃ xs : List A, xs.length = k ∧ M.payoff β s xs = v}
        (M.value β k s)) ∧
      Tendsto (fun k ↦ M.value β k) atTop (𝓝 (hM.fixedPoint (M.backup β))) ∧
      ‖hM.fixedPoint (M.backup β) - hMf.fixedPoint (Mf.backup β)‖ ≤
        (4 * g * V₀ * V₀) / (1 - (β : ℝ)) ∧
      ((∀ s, Real.cos (φ s - φ₀) = 1) →
        hMf.fixedPoint (Mf.backup β) = hM.fixedPoint (M.backup β))) ∧
    (∀ {β : ℝ}, 1 / 2 < β → ∀ k : ℕ,
      RenewableStock.fishery.payoff β .productive
        (RenewableStock.fishery.rollout RenewableStock.greedy (k + 2) .productive) <
      RenewableStock.fishery.payoff β .productive
        (RenewableStock.fishery.rollout RenewableStock.steward (k + 2) .productive)) ∧
    (∀ {g V V₀ Δt y₀ u : ℝ}, 0 < g → 0 < V → 0 < V₀ → 0 < Δt → y₀ ≠ 0 →
      let L : ℝ≥0 := ⟨Real.exp (-(g * V * V₀) * Δt), (Real.exp_pos _).le⟩
      ∃ (hf : ContractingWith L (kuramotoHalfStep g V V₀ Δt))
        (hgBias : ContractingWith L (kuramotoHalfStepBiased g V V₀ Δt u)),
        hf.fixedPoint (kuramotoHalfStep g V V₀ Δt) = 0 ∧
        |hgBias.fixedPoint (kuramotoHalfStepBiased g V V₀ Δt u)| ≤
          |u| / (1 - Real.exp (-(g * V * V₀) * Δt)) ∧
        (∀ n : ℕ, 2 * Real.arctan ((kuramotoHalfStep g V V₀ Δt)^[n] y₀) =
          kuramotoTrajectory y₀ g V V₀ ((n : ℝ) * Δt)) ∧
        Tendsto (kuramotoTrajectory y₀ g V V₀) atTop (𝓝 0) ∧
        (∀ t, kuramotoTrajectory y₀ 0 V V₀ t = 2 * Real.arctan y₀) ∧
        (0 < deriv (deriv (syncPotential g V V₀)) 0 ∧
         deriv (deriv (syncPotential g V V₀)) Real.pi < 0)) ∧
    ((∀ {E : Type} [MetricSpace E] {L : ℝ≥0} {f : E → E},
        ContractingWith L f → ∀ {x : E} {n : ℕ}, 2 ≤ n → Function.minimalPeriod f x ≠ n) ∧
     (∀ {r : ℝ}, 1 < r → r < 3 →
        |deriv (logistic r) (1 - 1 / r)| < 1 ∧
        ¬ ∃ x : ℝ, Function.minimalPeriod (logistic r) x = 2) ∧
     (∀ {r : ℝ}, 3 < r →
        1 < |deriv (logistic r) (1 - 1 / r)| ∧
        (∃ x : ℝ, Function.minimalPeriod (logistic r) x = 2) ∧
        ∀ (L : ℝ≥0), ¬ ContractingWith L (logistic r)) ∧
     ((∃ x : Set.Icc (0 : ℝ) 1,
        logisticOnUnit (r := 4) (by norm_num) (by norm_num) x = x) ∧
      (∀ (L : ℝ≥0), ¬ ContractingWith L (logisticOnUnit (r := 4) (by norm_num) (by norm_num))) ∧
      (∀ n : ℕ, 0 < n → ∃ x ∈ Set.Icc (0 : ℝ) 1, Function.minimalPeriod (logistic 4) x = n))) := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro _ _ _ _ _ M β hβ g V₀ φ₀ hg hV₀ φ
    dsimp only
    obtain ⟨hbound, hsync⟩ := bellman_faultPower_fixedPoint_bound M hβ hg hV₀ φ
    refine ⟨fun k s ↦ M.value_isGreatest β.coe_nonneg k s, ?_, hbound, hsync⟩
    have htend := (bellman_backup_contracting M hβ).tendsto_iterate_fixedPoint M.terminal
    simpa only [bellman_value_eq_iterate] using htend
  · intro β hβ k
    exact (RenewableStock.stewardship_divergence hβ k).2.2.2
  · intro g V V₀ Δt y₀ u hg hV hV₀ hΔt hy₀
    dsimp only
    obtain ⟨hf, hgb⟩ := kuramotoHalfStep_contracting hg hV hV₀ hΔt
    have hfix0 : hf.fixedPoint (kuramotoHalfStep g V V₀ Δt) = 0 :=
      (hf.fixedPoint_unique (x := 0) (by simp [Function.IsFixedPt, kuramotoHalfStep])).symm
    have hdiffEq : ∀ y : ℝ,
        ‖kuramotoHalfStep g V V₀ Δt y - kuramotoHalfStepBiased g V V₀ Δt u y‖ = |u| := by
      intro y
      simp [kuramotoHalfStepBiased, Real.norm_eq_abs]
    have hbdd : BddAbove (Set.range fun y : ℝ ↦
        ‖kuramotoHalfStep g V V₀ Δt y - kuramotoHalfStepBiased g V V₀ Δt u y‖) :=
      ⟨|u|, by rintro _ ⟨y, rfl⟩; exact (hdiffEq y).le⟩
    have hpert := banach_fixedPoint_perturbation hf (hgb u) hbdd
    have hsup :
        (⨆ y : ℝ, ‖kuramotoHalfStep g V V₀ Δt y - kuramotoHalfStepBiased g V V₀ Δt u y‖) = |u| := by
      simp [hdiffEq]
    rw [hfix0, zero_sub, norm_neg, Real.norm_eq_abs, hsup] at hpert
    have hkur := kuramotoTrajectory_strict_lyapunov_descent_and_sync hy₀ hg hV hV₀
    have hstab := synchronizing_torque_sign_and_stability hg hV hV₀
    refine ⟨hf, hgb u, hfix0, hpert, fun n ↦ ?_, hkur.2.2.1, hkur.2.2.2.2,
      hstab.2.2.2.2.1.2.2, hstab.2.2.2.2.2.1.2.2⟩
    rw [kuramotoHalfStep_iterate_eq_decay]
    rfl
  · intro _ _ L f hf x n hn
    exact contracting_no_minimalPeriod_ge_two hf hn
  · intro r hlo hhi
    refine ⟨((logistic_fixed_point_stability hlo).1).mpr hhi, ?_⟩
    rw [logistic_period_two_iff (by linarith)]
    linarith
  · intro r hr
    have hper2 : ∃ x : ℝ, Function.minimalPeriod (logistic r) x = 2 :=
      (logistic_period_two_iff (by linarith)).mpr hr
    refine ⟨((logistic_fixed_point_stability (by linarith)).2.2).mpr hr, hper2, fun L hC ↦ ?_⟩
    obtain ⟨x, hx⟩ := hper2
    exact contracting_no_minimalPeriod_ge_two hC (le_refl 2) hx
  · have hcont : Continuous (logisticOnUnit (r := 4) (by norm_num) (by norm_num)) :=
      ((continuous_logistic 4).comp continuous_subtype_val).subtype_mk _
    refine ⟨brouwer_interval (by norm_num) _ hcont, fun L hC ↦ ?_, logistic_four_all_periods⟩
    obtain ⟨x, hxMem, hxPer⟩ := logistic_four_all_periods 2 (by decide)
    let x' : Set.Icc (0 : ℝ) 1 := ⟨x, hxMem⟩
    have hIter (k : ℕ) :
        ((logisticOnUnit (r := 4) (by norm_num) (by norm_num))^[k] x').val =
          (logistic 4)^[k] x := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        simpa [logisticOnUnit] using congrArg (logistic 4) ih
    have hPerSub :
        Function.minimalPeriod (logisticOnUnit (r := 4) (by norm_num) (by norm_num)) x' = 2 := by
      apply Function.minimalPeriod_eq_prime
      · apply Subtype.ext
        rw [hIter 2]
        have hret := Function.isPeriodicPt_minimalPeriod (logistic 4) x
        rw [hxPer] at hret
        exact hret
      · intro hfix
        have hfx : logistic 4 x = x := congrArg Subtype.val hfix
        have h1 : Function.minimalPeriod (logistic 4) x = 1 :=
          Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfx
        omega
    exact contracting_no_minimalPeriod_ge_two hC (le_refl 2) hPerSub

end ControlContractionChaosGrid

/-! ## 4. Evolutionary Stability, PAC Learning, and Risk-Averse Welfare -/

section EvolutionPACStochasticDominance

open DDF.DeepReality.EvolutionaryGameTheoryReplicatorESS
open DDF.FrontierDiscovery.StatisticalLearningPACAndVCBounds
open DDF.FrontierDiscovery.StochasticDominanceAndRiskAverseWelfare

/-- Strictly ordered four-point payoff grid `S < P < R < T` for a Prisoner's
Dilemma `g`. -/
def dilemmaGrid (g : Dilemma) : PayoffGrid 3 where
  x := ![g.S, g.P, g.R, g.T]
  ordered := by
    intro i j hij
    have hSR : g.S < g.R := g.punishment.trans g.reward
    have hST : g.S < g.T := hSR.trans g.temptation
    have hPT : g.P < g.T := g.reward.trans g.temptation
    fin_cases i <;> fin_cases j <;> simp_all [g.punishment, g.reward, g.temptation]

/-- Payoff lottery induced by playing Cooperate against opponent cooperation
frequency `r : Mix`: mass `1 - r` on `S` (`0`) and mass `r` on `R` (`2`). -/
def cooperateLottery (r : Mix) : Lottery 3 where
  mass := ![1 - (r : ℝ), 0, (r : ℝ), 0]
  nonneg i := by fin_cases i <;> simp [r.2.1, sub_nonneg.mpr r.2.2]
  total := by simp [Fin.sum_univ_four]

/-- Payoff lottery induced by playing Defect against opponent cooperation
frequency `r : Mix`: mass `1 - r` on `P` (`1`) and mass `r` on `T` (`3`). -/
def defectLottery (r : Mix) : Lottery 3 where
  mass := ![0, 1 - (r : ℝ), 0, (r : ℝ)]
  nonneg i := by fin_cases i <;> simp [r.2.1, sub_nonneg.mpr r.2.2]
  total := by simp [Fin.sum_univ_four]

/-- Elementary mean-preserving spread moving all unit mass from deterministic
mutual cooperation `R` (`2`) onto punishment `P` (`1`) and temptation `T` (`3`). -/
def cooperationSpread : ElementarySpread (cooperateLottery 1) where
  left := 1
  center := 2
  right := 3
  left_lt := by decide
  right_lt := by decide
  amount := 1
  positive := zero_lt_one
  available := by simp [cooperateLottery]

/-- **Exact Cross-Domain Threshold Identity:**
The Rothschild-Stiglitz lower-tail weight `leftShare` of the mean-preserving
spread around deterministic cooperation `R` equals `(g.T - g.R) / (g.T - g.P)`,
the exact continuation-probability threshold for Tit-for-Tat ESS stability. -/
theorem cooperationSpread_leftShare_eq_tft_threshold (g : Dilemma) :
    cooperationSpread.leftShare (dilemmaGrid g) = (g.T - g.R) / (g.T - g.P) := by
  rfl

theorem cooperateLottery_mean_eq_payoff (g : Dilemma) (r : Mix) :
    mean (dilemmaGrid g) (cooperateLottery r) = binaryPayoff g.oneShot 1 r := by
  simp [mean, expectedUtility, dilemmaGrid, cooperateLottery, binaryPayoff,
    matrixPayoff, fitness, weights, Dilemma.oneShot, Dilemma.toShared,
    DDF.Foundations.CoalitionRigidity.Dilemma.payoff, Fin.sum_univ_succ]
  ring

theorem defectLottery_mean_eq_payoff (g : Dilemma) (r : Mix) :
    mean (dilemmaGrid g) (defectLottery r) = binaryPayoff g.oneShot 0 r := by
  simp [mean, expectedUtility, dilemmaGrid, defectLottery, binaryPayoff,
    matrixPayoff, fitness, weights, Dilemma.oneShot, Dilemma.toShared,
    DDF.Foundations.CoalitionRigidity.Dilemma.payoff, Fin.sum_univ_succ]
  ring

/-- Binary accuracy payoff grid (`0` for misclassification, `1` for correct label). -/
def unitBinaryGrid : PayoffGrid 1 where
  x := ![0, 1]
  ordered := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

/-- Accuracy lottery induced by a binary classifier `h` against `target` under
instance probability measure `μ`. -/
def classifierLottery {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (target h : X → Bool) : Lottery 1 where
  mass := ![trueError μ target h, 1 - trueError μ target h]
  nonneg i := by
    fin_cases i
    · exact measureReal_nonneg
    · exact sub_nonneg.mpr (by
        simpa [trueError, measureReal_def] using
          ENNReal.toReal_le_of_le_ofReal zero_le_one (prob_le_one (μ := μ)))
  total := by simp [Fin.sum_univ_two]

/-- Benchmark binary accuracy lottery with error rate `ε ∈ [0, 1]`. -/
def epsBenchmarkLottery {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : Lottery 1 where
  mass := ![ε, 1 - ε]
  nonneg i := by fin_cases i <;> simp [hε0, sub_nonneg.mpr hε1]
  total := by simp [Fin.sum_univ_two]

theorem classifierLottery_fsd_iff {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (target h : X → Bool)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    FSD (classifierLottery μ target h) (epsBenchmarkLottery hε0 hε1) ↔
      trueError μ target h ≤ ε := by
  constructor
  · intro hfsd
    have h0 := hfsd 0
    simpa [DDF.FrontierDiscovery.StochasticDominanceAndRiskAverseWelfare.cdf, prefixSum,
      classifierLottery, epsBenchmarkLottery, Fin.sum_univ_two] using h0
  · intro hle k
    fin_cases k
    · simpa [DDF.FrontierDiscovery.StochasticDominanceAndRiskAverseWelfare.cdf, prefixSum,
        classifierLottery, epsBenchmarkLottery, Fin.sum_univ_two] using hle
    · simp [DDF.FrontierDiscovery.StochasticDominanceAndRiskAverseWelfare.cdf, prefixSum,
        classifierLottery, epsBenchmarkLottery, Fin.sum_univ_two]

/-- Finite hypothesis class consisting of the three repeated-game strategies
`{titForTat.play, alwaysDefect.play, alwaysCooperate.play}`. -/
def ruleClass : Finset (Option Bool → Bool) := by
  classical
  exact {Rule.play .titForTat, Rule.play .alwaysDefect, Rule.play .alwaysCooperate}

theorem ruleClass_card : ruleClass.card = 3 := by
  classical
  have h12 : Rule.play .titForTat ≠ Rule.play .alwaysDefect := fun h ↦ by
    have := congrFun h none
    simp [Rule.play] at this
  have h13 : Rule.play .titForTat ≠ Rule.play .alwaysCooperate := fun h ↦ by
    have := congrFun h (some false)
    simp [Rule.play] at this
  have h23 : Rule.play .alwaysDefect ≠ Rule.play .alwaysCooperate := fun h ↦ by
    have := congrFun h none
    simp [Rule.play] at this
  unfold ruleClass
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h23]
  · simp [h12, h13]

theorem vcDim_ruleClass_le_one : vcDim (ruleClass : HypothesisClass (Option Bool)) ≤ 1 := by
  classical
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, vcDim_le_iff]
  intro s hs
  by_contra hgt
  have h2 : 2 ≤ s.card := by omega
  have hchoice : ∀ f : s → Bool, ∃ h ∈ ruleClass, ∀ x : s, h x.val = f x := by
    intro f
    obtain ⟨h, hh, hagree⟩ := hs (fun z ↦ if hz : z ∈ s then f ⟨z, hz⟩ else false)
    exact ⟨h, hh, fun x ↦ by simpa [x.property] using hagree x.val x.property⟩
  choose φ hφMem hφEq using hchoice
  have hInj : Function.Injective (fun f : s → Bool ↦ (⟨φ f, hφMem f⟩ : ruleClass)) := by
    intro f₁ f₂ hEq
    funext x
    have hval := congrArg (fun g : ruleClass ↦ g.val x.val) hEq
    exact (hφEq f₁ x).symm.trans (hval.trans (hφEq f₂ x))
  have hcardLe : Fintype.card (s → Bool) ≤ Fintype.card ruleClass :=
    Fintype.card_le_of_injective _ hInj
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_coe,
    ruleClass_card] at hcardLe
  have hpow : 4 ≤ 2 ^ s.card := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ s.card := Nat.pow_le_pow_right (by decide) h2
  omega

/-- **Composition 4 (Evolutionary Stability, PAC Learning, and Risk-Averse Welfare Frontier):**
1. **Prisoner's Dilemma FSD vs. ESS and Exact Threshold Equivalence:**
   For every `g : Dilemma` and every opponent cooperation frequency `r : Mix`:
   - `defectLottery r` first-order stochastically dominates `cooperateLottery r`
     (so every monotone utility prefers defection) and matches `binaryPayoff g.oneShot 0 r`,
     making all-defect `p = 0` the unique one-shot ESS;
   - yet deterministic mutual cooperation `cooperateLottery 1` (`R`) strictly
     beats and FSD-dominates the unique one-shot ESS `defectLottery 0` (`P`);
   - the Rothschild-Stiglitz mean-preserving spread `cooperationSpread` around
     `R` onto `{P, T}` preserves mean payoff `R`, is SSD-dominated and strictly
     worse for every strictly risk-averse utility, and its exact lower-tail
     weight `leftShare = (g.T - g.R) / (g.T - g.P)` equals the exact
     continuation-probability threshold `δ` above which Tit-for-Tat becomes an
     ESS against Always-Defect (`tft_ess_iff`).
2. **Neutral-invader ESS fragility vs. replicator stationarity:**
   Adding `alwaysCooperate` destroys `titForTat`'s ESS status in the full
   three-rule simplex (`tft_not_mixed_ess_with_cooperator`), even while every
   symmetric Nash population of positive mean fitness remains stationary under
   the discrete replicator map (`nash_replicator_fixed`).
3. **VC-bounded PAC strategy learning and FSD welfare guarantee vs. No-Free-Lunch:**
   The three-rule class `ruleClass` has cardinality `3`, `vcDim <= 1`, and
   Sauer-Shelah growth bound `growthFunction <= n + 1`. For any probability
   measure `μ` on `Option Bool`, any target rule `r* : Rule`, and any
   `ε ∈ (0, 1)`, `δ > 0`, once sample size `m` satisfies
   `(1 / ε) * (Real.log 3 + Real.log (1 / δ)) ≤ m`, with product-measure
   probability at least `1 - δ` every ERM hypothesis `h` produces an accuracy
   lottery `classifierLottery μ r*.play h` that first-order stochastically
   dominates `epsBenchmarkLottery ε` for every monotone utility; conversely,
   unrestricted deterministic learners on `Fin (2 * m)` hit the `1 / 2`
   No-Free-Lunch unseen-error floor. -/
theorem replicator_pac_stochastic_dominance_frontier :
    (∀ (g : Dilemma) (r : Mix),
      mean (dilemmaGrid g) (cooperateLottery r) = binaryPayoff g.oneShot 1 r ∧
      mean (dilemmaGrid g) (defectLottery r) = binaryPayoff g.oneShot 0 r ∧
      FSD (defectLottery r) (cooperateLottery r) ∧
      (∀ u : ℝ → ℝ, Monotone u →
        expectedUtility (dilemmaGrid g) (cooperateLottery r) u ≤
          expectedUtility (dilemmaGrid g) (defectLottery r) u) ∧
      (∀ p : Mix, ESS (binaryPayoff g.oneShot) p ↔ p = 0) ∧
      FSD (cooperateLottery 1) (defectLottery 0)) ∧
    (∀ (g : Dilemma),
      let q := cooperationSpread.lottery (dilemmaGrid g)
      let δStar := cooperationSpread.leftShare (dilemmaGrid g)
      δStar = (g.T - g.R) / (g.T - g.P) ∧
      mean (dilemmaGrid g) q = mean (dilemmaGrid g) (cooperateLottery 1) ∧
      SSD (dilemmaGrid g) (cooperateLottery 1) q ∧
      (∀ u : ℝ → ℝ, StrictConcaveOn ℝ Set.univ u →
        expectedUtility (dilemmaGrid g) q u <
          expectedUtility (dilemmaGrid g) (cooperateLottery 1) u) ∧
      (∀ {δ : ℝ}, δ < 1 →
        (ESS (binaryPayoff (g.tftDefect δ)) 1 ↔ δStar < δ)) ∧
      (∀ δ : ℝ, ¬ ESS (mixedPayoff (g.repeated δ)) (pureStrategy Rule.titForTat))) ∧
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
        (x : {x : ι → ℝ // InSimplex x}),
      IsNash (mixedPayoff A) x → 0 < matrixPayoff A x.val x.val →
      replicator A x.val = x.val) ∧
    (ruleClass.card = 3 ∧
     vcDim (ruleClass : HypothesisClass (Option Bool)) ≤ 1 ∧
     (∀ n : ℕ, growthFunction (ruleClass : HypothesisClass (Option Bool)) n ≤ n + 1) ∧
     (∀ [MeasurableSpace (Option Bool)] [DiscreteMeasurableSpace (Option Bool)]
        (μ : Measure (Option Bool)) [IsProbabilityMeasure μ] (rStar : Rule)
        {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1), 0 < δ → ∀ (m : ℕ),
        (1 / ε) * (Real.log (3 : ℕ) + Real.log (1 / δ)) ≤ m →
        1 - δ ≤ (Measure.pi fun _ : Fin m ↦ μ).real
          {x | ∀ h, IsERM ruleClass rStar.play h x →
            FSD (classifierLottery μ rStar.play h) (epsBenchmarkLottery hε0.le hε1.le) ∧
            ∀ u : ℝ → ℝ, Monotone u →
              expectedUtility unitBinaryGrid (epsBenchmarkLottery hε0.le hε1.le) u ≤
                expectedUtility unitBinaryGrid (classifierLottery μ rStar.play h) u}) ∧
     (∀ {m : ℕ}, 0 < m → ∀ L : Learner (Fin (2 * m)) m,
       ∃ t, 1 / 2 ≤ expectedUnseenError L t)) := by
  refine ⟨?_, ?_, ?_, ruleClass_card, vcDim_ruleClass_le_one, ?_, ?_, ?_⟩
  · intro g r
    have hFsdDef : FSD (defectLottery r) (cooperateLottery r) := by
      intro k
      fin_cases k <;>
        simp [DDF.FrontierDiscovery.StochasticDominanceAndRiskAverseWelfare.cdf, prefixSum,
          defectLottery, cooperateLottery, Fin.sum_univ_succ]
    have hFsdCoop : FSD (cooperateLottery 1) (defectLottery 0) := by
      intro k
      fin_cases k <;>
        simp [DDF.FrontierDiscovery.StochasticDominanceAndRiskAverseWelfare.cdf, prefixSum,
          defectLottery, cooperateLottery, Fin.sum_univ_succ]
    exact ⟨cooperateLottery_mean_eq_payoff g r, defectLottery_mean_eq_payoff g r, hFsdDef,
      (fsd_iff_all_increasing (dilemmaGrid g) _ _).mp hFsdDef,
      g.oneShot_ess_iff, hFsdCoop⟩
  · intro g
    dsimp only
    obtain ⟨hmean, hstrict⟩ :=
      mean_preserving_spread_strictly_worse_for_risk_averse (dilemmaGrid g)
        (cooperateLottery 1) cooperationSpread
    refine ⟨cooperationSpread_leftShare_eq_tft_threshold g, hmean,
      cooperationSpread.ssd_lottery (dilemmaGrid g), hstrict, fun hδ1 ↦ ?_,
      fun δ ↦ tft_not_mixed_ess_with_cooperator g δ⟩
    rw [cooperationSpread_leftShare_eq_tft_threshold]
    exact g.tft_ess_iff hδ1
  · intro _ _ _ A x hN hPos
    exact nash_replicator_fixed hN hPos
  · intro n
    have hg := growthFunction_le (ruleClass : HypothesisClass (Option Bool))
      vcDim_ruleClass_le_one n
    simpa [Finset.sum_range_succ, Nat.choose_zero_right, Nat.choose_one_right, add_comm] using hg
  · intro _ _ μ _ rStar ε δ hε0 hε1 hδ m hsamples
    have hrMem : rStar.play ∈ ruleClass := by
      cases rStar <;> simp [ruleClass]
    have hmeas : ∀ h ∈ ruleClass, MeasurableSet {z : Option Bool | h z = rStar.play z} :=
      fun _ _ ↦ MeasurableSet.of_discrete
    have hpac := finite_pac_bound μ ruleClass rStar.play hrMem hmeas hε0 hδ m
      (by simpa only [ruleClass_card] using hsamples)
    refine hpac.trans (measureReal_mono ?_)
    intro x hx h herm
    have herr : trueError μ rStar.play h < ε := hx h herm
    have hfsd : FSD (classifierLottery μ rStar.play h) (epsBenchmarkLottery hε0.le hε1.le) :=
      (classifierLottery_fsd_iff μ rStar.play h hε0.le hε1.le).mpr herr.le
    exact ⟨hfsd, (fsd_iff_all_increasing unitBinaryGrid _ _).mp hfsd⟩
  · intro m hm L
    exact no_free_lunch_finite hm L

end EvolutionPACStochasticDominance

/-! ## 5. Typed Transfer Catalog and Master Audit -/

/-- Eight theorem-bound cross-layer constraint transfers covering all four
`TransferKind` constructors (`forbids`, `prices`, `shapes`, `leavesOpen`) across
all fifteen connected modules. -/
def infoControlEvolutionTransfers : List ConstraintTransfer :=
  [ { bridgeId := "XFER.INFCTRL.STATRES"
      sourceNode := .informationalQuantumSubstrate
      targetNode := .r6_organismicGoal
      sourceLawName := (``DDF.FrontierDiscovery.InformationGeometryFisherMetricAndCramerRao.cramer_rao_inequality).toString
      targetConsequenceName := (``unified_statistical_resolution_ceiling).toString
      kind := .prices
      eliminates := ["sub-Cramer-Rao unbiased estimation variance", "asymptotic Type-II error decay faster than single-letter KL"]
      pricesOrShapes := "Prices finite-sample estimation variance by 1 / (n * I(theta)), caps Stein Type-II error exponents by kl(P, Q) / (1 - eps) + h(eps) / (n * (1 - eps)), and sets Bayesian log-odds drift to the exact Stein-exponent difference."
      leavesOpen := "Efficient estimators attaining the Cramer-Rao floor and tied KL minimizers inside a misspecified candidate pool."
      regime := "Regular finite parametric families, positive finite candidate pools, and i.i.d. sampling." }
  , { bridgeId := "XFER.INFCTRL.VILLE"
      sourceNode := .informationalQuantumSubstrate
      targetNode := .r4_regulatoryTarget
      sourceLawName := (``DDF.FrontierDiscovery.MartingaleOptionalStoppingAndDoobMaximal.ville_bayesFactor_anytime).toString
      targetConsequenceName := (``unified_statistical_resolution_ceiling).toString
      kind := .forbids
      eliminates := ["optional-peeking null Bayes-factor exceedance above alpha", "martingale expectation drift under finite stopping rules"]
      pricesOrShapes := "Forbids arbitrary adapted stopping rules from shifting expected likelihood ratio away from 1 or pushing anytime crossing probability of 1 / alpha above alpha."
      leavesOpen := "Sequential monitoring protocols whose stopping thresholds respect Ville's anytime calibration."
      regime := "Adapted filtrations over finite-horizon product measures with positive reference support." }
  , { bridgeId := "XFER.INFCTRL.SHANKOL"
      sourceNode := .informationalQuantumSubstrate
      targetNode := .r1_disposition
      sourceLawName := (``DDF.DeepReality.ShannonSourceChannelSeparation.source_coding_lower_bound).toString
      targetConsequenceName := (``shannon_kolmogorov_diagonal_monad_limits).toString
      kind := .forbids
      eliminates := ["prefix-free lossless compression below uniform entropy n", "total computable Kolmogorov complexity or high-complexity program classifiers"]
      pricesOrShapes := "Forbids prefix codes from averaging below n bits on length-n words, leaves at least fraction 1 - 2^(-c) of length-n words (n - c)-incompressible, and makes high-complexity code outputs undecidable by Rice's theorem."
      leavesOpen := "Bounded computable lower bounds and non-universal domain-specific compressors."
      regime := "Binary words List Bool, prefix-free Kraft codebooks, and universal partial recursive machines." }
  , { bridgeId := "XFER.INFCTRL.MONAD"
      sourceNode := .informationalQuantumSubstrate
      targetNode := .layer0Ground
      sourceLawName := (``DDF.DeepReality.CategoryTheoryMonadsAndEffects.no_belief_evaluation).toString
      targetConsequenceName := (``shannon_kolmogorov_diagonal_monad_limits).toString
      kind := .shapes
      eliminates := ["natural deterministic retraction of probabilistic belief monads", "point-surjective Boolean Lawvere tables", "arithmetic truth definability"]
      pricesOrShapes := "Shapes memoryless channels as beliefMonad Kleisli kernels whose Bool.not-invariant fair-coin law enforces zero channel capacity and blocks natural deterministic collapse by the same fixed-point obstruction as Lawvere diagonalization."
      leavesOpen := "Non-natural context-dependent sampling choices and consistent incomplete extensions of arithmetic."
      regime := "Finite discrete channels in beliefMonad, Lawvere evaluation tables, and Peano arithmetic." }
  , { bridgeId := "XFER.INFCTRL.BELLGRID"
      sourceNode := .r1_disposition
      targetNode := .r4_regulatoryTarget
      sourceLawName := (``DDF.FrontierDiscovery.TopologicalFixedPointBrouwerAndBanachContraction.banach_fixedPoint_perturbation).toString
      targetConsequenceName := (``bellman_banach_chaos_grid_dynamics_frontier).toString
      kind := .prices
      eliminates := ["unpriced endogenous AC fault power in discounted control", "isolated zero-conductance synchronization"]
      pricesOrShapes := "Prices infinite-horizon Bellman fixed-point loss under matched-voltage AC fault power at most (4 * g * V0 * V0) / (1 - beta), while positive tie conductance makes discrete Kuramoto half-angle dynamics a global Banach contraction."
      leavesOpen := "Controller policies achieving bus phase synchronization or trading patience above the discount threshold."
      regime := "Finite-state discounted control systems (0 <= beta < 1) coupled to invariant-bus AC oscillators." }
  , { bridgeId := "XFER.INFCTRL.CHAOS"
      sourceNode := .r1_disposition
      targetNode := .r5_developmentalEndpoint
      sourceLawName := (``DDF.FrontierDiscovery.NonLinearDynamicsBifurcationChaosAndSharkovsky.logistic_four_all_periods).toString
      targetConsequenceName := (``bellman_banach_chaos_grid_dynamics_frontier).toString
      kind := .forbids
      eliminates := ["period-2 or higher periodic orbits inside any Banach contraction", "global contractivity of the logistic map above r = 3"]
      pricesOrShapes := "Forbids every ContractingWith map from exhibiting any minimal period >= 2, separating contractive control and Kuramoto descent from the period-doubling bifurcation at r = 3 and all-periods chaos at r = 4 where Brouwer fixed points still persist."
      leavesOpen := "Non-contractive topological fixed points and sub-threshold contractive parameter bands (1 < r < 3)."
      regime := "Metric contractions versus one-dimensional continuous unimodal maps on [0, 1]." }
  , { bridgeId := "XFER.INFCTRL.ESSSD"
      sourceNode := .r3_selectedEffect
      targetNode := .r7_consciousWelfare
      sourceLawName := (``DDF.FrontierDiscovery.StochasticDominanceAndRiskAverseWelfare.mean_preserving_spread_strictly_worse_for_risk_averse).toString
      targetConsequenceName := (``replicator_pac_stochastic_dominance_frontier).toString
      kind := .shapes
      eliminates := ["risk-averse preference for mean-preserving payoff spreads", "one-shot Prisoner's Dilemma cooperative ESS"]
      pricesOrShapes := "Identifies the Rothschild-Stiglitz lower-tail weight (T - R) / (T - P) around deterministic cooperation with the exact repeated-play Tit-for-Tat ESS continuation threshold, contrasting one-shot FSD defection dominance against mutual-cooperation welfare superiority."
      leavesOpen := "Repeated-interaction conventions above continuation threshold (T - R) / (T - P) that sustain mutual cooperation."
      regime := "Symmetric two-action evolutionary games and strictly ordered four-point payoff grids." }
  , { bridgeId := "XFER.INFCTRL.PACNFL"
      sourceNode := .r6_organismicGoal
      targetNode := .r8_moralObligation
      sourceLawName := (``DDF.FrontierDiscovery.StatisticalLearningPACAndVCBounds.finite_pac_bound).toString
      targetConsequenceName := (``replicator_pac_stochastic_dominance_frontier).toString
      kind := .leavesOpen
      eliminates := ["universal distribution-free learning below error 1 / 2 without inductive bias", "three-rule Tit-for-Tat ESS stability under neutral cooperators"]
      pricesOrShapes := "Finite VC dimension (vcDim ruleClass <= 1) yields PAC sample bounds guaranteeing FSD accuracy dominance over benchmark error eps, whereas unrestricted learners hit the 1 / 2 No-Free-Lunch floor and neutral cooperators defeat ESS in the three-rule simplex."
      leavesOpen := "Realizable low-VC strategy learners achieving FSD welfare dominance and neutral-drift trajectories among replicator-stationary Nash mixtures."
      regime := "Finite binary hypothesis classes, product sampling measures, and finite-simplex replicator dynamics." }
  ]

theorem infoControlEvolutionTransfers_verified :
    (infoControlEvolutionTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    6 ≤ infoControlEvolutionTransfers.length ∧
    infoControlEvolutionTransfers.length = 8 ∧
    (∀ t ∈ infoControlEvolutionTransfers, t.bridgeId.toList.take 13 = "XFER.INFCTRL.".toList) ∧
    ∀ k : TransferKind, (infoControlEvolutionTransfers.map ConstraintTransfer.kind).contains k := by
  refine ⟨by decide, by decide, rfl, by decide, ?_⟩
  intro k
  cases k <;> decide

/-- Master audit bundling all four cross-layer frontier theorems and the
verified typed constraint-transfer catalog. -/
structure InformationControlEvolutionAudit : Prop where
  statisticalResolution : type_of% (@unified_statistical_resolution_ceiling)
  communicationDiagonalMonad : type_of% (@shannon_kolmogorov_diagonal_monad_limits.{0, 0})
  controlChaosGrid : type_of% bellman_banach_chaos_grid_dynamics_frontier
  evolutionPACWelfare : type_of% replicator_pac_stochastic_dominance_frontier
  transfersVerified : type_of% infoControlEvolutionTransfers_verified

/-- Master theorem certifying all four shared-variable cross-layer compositions
uniting fifteen formal modules and eight typed constraint transfers. -/
theorem information_control_evolution_and_learning_master :
    InformationControlEvolutionAudit where
  statisticalResolution := @unified_statistical_resolution_ceiling
  communicationDiagonalMonad := @shannon_kolmogorov_diagonal_monad_limits.{0, 0}
  controlChaosGrid := bellman_banach_chaos_grid_dynamics_frontier
  evolutionPACWelfare := replicator_pac_stochastic_dominance_frontier
  transfersVerified := infoControlEvolutionTransfers_verified

/-! Compile-time check: every declaration added by this file and its transitive
proof dependencies may use only the three standard Lean 4 axioms. -/

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"

end

end DDF.UnifiedReality.MindBioAndFormation.InformationControlEvolutionAndLearning
