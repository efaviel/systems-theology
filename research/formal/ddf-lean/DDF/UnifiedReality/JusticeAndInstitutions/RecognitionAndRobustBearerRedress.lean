/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.Foundations.NonFungibleMatchingAndPhase
import DDF.Foundations.BinaryChannelAndBayesDecision
import DDF.Foundations.InformationAndCoding
import DDF.Foundations.FiniteProbabilityAndTilting
import DDF.Foundations.ModalAndOntology
import DDF.FrontierDiscovery.TypedMoralRepairHallBoundary
import DDF.UnifiedReality.MetaphysicsAndTheology.MoralPerfectionNonCoerciveLoveAndTheodicy
import DDF.Reality.TypedBridgeConstitution
import DDF.Meta.KernelHygieneAndVacuityAudit

/-!
# Voluntary Recognition, Self-Defeating Tyranny, and Fiber-Uniform Bearer Redress

This module establishes two structural
frontiers on a shared finite public report interface:

## For Mathematical & Formal-Methods Researchers

- **Linear TV Attenuation & Mutual-Information Collapse Under Partial Coercion:** Models
  coercive override as a convex mixture `coercedKernel K ν lam` replacing each row of a free
  binary channel `K : Bool → Y → ℝ` by an override law `ν` with probability `λ ∈ [0, 1]`.
  Proves exact linear total-variation decay `TV(K_λ^1, K_λ^0) = (1 - λ) * TV(K^1, K^0)`,
  characterizes vanishing mutual information identically by `TV = 0`, proves exact Bayes
  accuracy loss `λ * a * d / 2` under a fair prior (yielding the self-defeating tyranny wall
  `c < λ * a * d / 2` alongside explicit non-smuggling countermodels for indifference and
  sadistic utility), and couples directly to `covenantPolicy` vs. `tyrantPolicy`.
- **Fiber-Uniform Hall Matching & Exact Common-Spare Deficiency:** Introduces `RepairArena W O B R`
  over candidate worlds `W`, public archive observations `O`, named injured bearers `B`, and
  single-use slots `R`. Proves that a deterministic public repair policy exists iff every
  reachable fiber's *intersected* eligibility `commonEligible A o b` satisfies Hall's marriage
  condition (`robust_public_repair_iff_fiber_hall`), prices universally cleared spares exactly
  at `worstFiberDeficiency A` (`common_spares_suffice_iff_worst_fiber_deficiency`), refutes the
  pooling-before-intersecting fallacy and uncleared-spare loopholes by explicit countermodels,
  and constructs the sharp 3-world, 2-bearer witness attaining exact randomized failure floor
  `1 / 3`.

## For Systems Theologians & Biblical Scholars

- **Systems-Theology Architecture:** Enforces Rules 7, 8, and 9 of systems theology together:
  coerced testimony mathematically destroys the very signal of voluntary love or recognition a
  covenantal ruler seeks, and justice for named injured bearers cannot be faked by pooling
  incompatible hypotheses before checking whether each individual person actually receives a
  safe, non-fungible restoration slot.
- **Scriptural Resonances (Structural & Theological):** Framed strictly as structural and
  theological resonance rather than deductive exegesis, the necessity of uncoerced response
  paired with concrete bearer-indexed restitution resonates with Exodus 22:1-15 and Luke 19:8
  (named, specific restitution), Proverbs 11:1 and Isaiah 61:8 (honest balances and rejection
  of fraudulent offsets), and Micah 6:8 alongside Amos 5:24 (justice, steadfast love, and
  humility).
- **Epistemic Boundary:** The Lean kernel certifies exact channel-attenuation identities,
  Hall deficiency characterizations, and finite countermodels; it explicitly notes via
  non-smuggling countermodels that an extractive ruler valuing compliance over genuine
  recognition can still choose coercion, proving that non-coercion requires genuine love of
  truth rather than bare arithmetic alone.

## Detailed Technical Inventory

1. **Part I: Self-Defeating Tyranny and Partial Coercion Pricing.**
   For any finite observable report space `Y`, free recognition channel `K : Bool → Y → ℝ`,
   coercive override law `ν : Y → ℝ`, override probability `λ ∈ [0, 1]`, and nondegenerate
   prior `p ∈ (0, 1)` on the bearer's voluntary recognition bit:
   - Total variation attenuates linearly: `TV(K_λ^1, K_λ^0) = (1 - λ) * TV(K^1, K^0)`.
   - Mutual information vanishes iff the two channel rows agree everywhere iff `TV = 0`.
   - Full override (`λ = 1`) collapses both TV and mutual information to zero.
   - Under a fair prior, a ruler valuing accurate voluntary recognition at `a > 0` earns
     Bayes accuracy advantage `d / 2`, loses `λ * a * d / 2` under partial coercion `λ` and
     `a * d / 2` under full override, making coercion strictly self-defeating whenever any
     non-recognition compliance payoff satisfies `c < λ * a * d / 2`.
   - Explicit non-smuggling countermodels verify that informative channels lose under partial
     and full override, pure indifference (`a = 0, c = 0`) permits a tie, and sadistic or
     extractive utility (`c > a * d / 2`) still favors coercion.
   - The `MoralPerfectionNonCoerciveLoveAndTheodicy` `covenantPolicy` versus `tyrantPolicy`
     confession channel realizes the exact `λ = 0` versus `λ = 1` endpoints of this recognition
     channel.

2. **Part II: Fiber-Uniform Hall Matching and Exact Reserve Cost Under Unresolved Hinges.**
   For a finite `RepairArena` with at least one candidate world (`[Nonempty W]`), public
   archive observations `O`, named injured bearers `B`, and single-use repair slots `R`:
   - Intersecting each bearer's eligibility across indistinguishable worlds before pooling
     (`commonEligible A o b`) yields the exact characterization: an observation-based public
     repair policy exists iff every reachable archive fiber satisfies Hall's marriage condition.
   - Adding `k` genuinely common spare slots restores robust public repair iff
     `worstFiberDeficiency A ≤ k`, and no `k`-slot spare policy (even restricted) can succeed
     below `worstFiberDeficiency A`.
   - Explicit countermodels expose both the pooling-before-intersecting trap (including
     `competeTwoWorldArena`, where every subset passes the pooled-first Hall inequality and
     every single bearer has a safe slot, yet the bearers compete for that slot) and the
     failure of an uncleared spare slot at `k = worstFiberDeficiency A = 1`.
   - A sharp 3-world, 2-bearer witness proves all six structural properties simultaneously:
     every single world and every pair of worlds admits repair, all three together admit none
     (`worstFiberDeficiency = 1`), every randomized assignment fails in at least one world with
     probability at least `1 / 3` (attained uniformly at `1 / 3`), one genuinely common spare
     restores certain repair, and one truthfully answered binary question restores certain
     repair while leaving two worlds indistinguishable to every archive readout (whereas
     voluntary consent requires an explicit refusal option, and if refusal collapses all three
     worlds into one fiber, the 3-world obstruction returns).
-/

namespace DDF.UnifiedReality.JusticeAndInstitutions.RecognitionAndRobustBearerRedress

open scoped BigOperators
open DDF.Foundations.NonFungibleMatchingAndPhase
  (HallFeasible HallCondition hallFeasible_iff_hall subsetDeficiency hallDeficiency
   subsetDeficiency_le_hallDeficiency hallDeficiency_le_iff hallDeficiency_eq_zero_iff_hall
   not_hallFeasible_of_empty_subset disjointUnionEligible disjoint_union_eligible
   hallDeficiency_le_external_card)
open DDF.Foundations.InformationAndCoding
  (IsProbabilityOn channelJoint channelJoint_isProbabilityOn firstMarginal secondMarginal
   mutualInformation mutualInformation_nonneg mutualInformation_eq_zero_iff)
open DDF.Foundations.FiniteProbabilityAndTilting
  (FiniteLaw eventProb eventProb_nonneg tvDist tvDist_nonneg tvDist_eq_zero_iff)
open DDF.Foundations.BinaryChannelAndBayesDecision
  (channelBayesRisk optimalChannelBayesRisk bayesOptimalRule optimalChannelBayesRisk_le
   channelBayesRisk_bayesOptimalRule optimalChannelBayesRisk_eq_tv_floor_of_balanced
   binaryChannelKernel binaryChannelKernel_nonneg binaryChannelKernel_sum
   half_l1_binaryChannelKernel ThresholdMimicPool)
open DDF.Foundations.ModalAndOntology (no_readout_of_fiber_split)
open DDF.FrontierDiscovery.TypedMoralRepairHallBoundary
  (combinedElig combined_repair_feasible_iff_hall_sum)
open DDF.UnifiedReality.MetaphysicsAndTheology.MoralPerfectionNonCoerciveLoveAndTheodicy
  (fixedArena tyrantPolicy covenantPolicy confessionRegime confessionPool tv
   tyrannical_creator_destroys_truth_consent_and_endorsement
   covenant_love_creator_uniquely_satisfies_five_structural_invariants)
open DDF.Reality.TypedBridgeConstitution

noncomputable section

/-! ## Part I: Voluntary Recognition, Partial Coercion Pricing, and Self-Defeating Tyranny -/

/-- Total variation distance between two finite output distributions on `Y`. -/
def channelTV {Y : Type} [Fintype Y] (p q : Y → ℝ) : ℝ :=
  tvDist p q

/-- Binary prior law placing mass `p` on `true` and `1 - p` on `false`. -/
def priorLaw (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

/-- Coerced mixture channel replacing each row of free channel `K` by override law `ν` with
probability `lam`. -/
def coercedKernel {Y : Type} (K : Bool → Y → ℝ) (ν : Y → ℝ) (lam : ℝ) (b : Bool) (y : Y) : ℝ :=
  (1 - lam) * K b y + lam * ν y

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- A finite voluntary recognition channel over observable report alphabet `Y`, equipped with
free channel rows, coercive override law, override intensity `lam ∈ [0, 1]`, and nondegenerate
prior `prior ∈ (0, 1)` on voluntary recognition. -/
structure RecognitionChannel (Y : Type) [Fintype Y] where
  free : Bool → Y → ℝ
  free_nonneg : ∀ b y, 0 ≤ free b y
  free_sum_one : ∀ b, ∑ y, free b y = 1
  overrideLaw : Y → ℝ
  override_nonneg : ∀ y, 0 ≤ overrideLaw y
  override_sum_one : ∑ y, overrideLaw y = 1
  lam : ℝ
  lam_nonneg : 0 ≤ lam
  lam_le_one : lam ≤ 1
  prior : ℝ
  prior_pos : 0 < prior
  prior_lt_one : prior < 1

/-- The deployed coerced kernel of a `RecognitionChannel`. -/
def RecognitionChannel.kernel {Y : Type} [Fintype Y] (C : RecognitionChannel Y) :
    Bool → Y → ℝ :=
  coercedKernel C.free C.overrideLaw C.lam

/-- Replace the override intensity `lam` of a `RecognitionChannel` while preserving its free
channel, override law, and prior. -/
def RecognitionChannel.withLam {Y : Type} [Fintype Y] (C : RecognitionChannel Y)
    (lam' : ℝ) (h0 : 0 ≤ lam') (h1 : lam' ≤ 1) : RecognitionChannel Y :=
  { C with lam := lam', lam_nonneg := h0, lam_le_one := h1 }

/-- Expected recognition accuracy of a randomized classifier `rule : Y → ℝ` under a fair prior
and symmetric 0-1 recognition scoring. -/
def recognitionAccuracy {Y : Type} [Fintype Y] (W : Bool → Y → ℝ) (rule : Y → ℝ) : ℝ :=
  1 - channelBayesRisk (1 / 2) 1 1 W rule

/-- Optimal Bayes recognition accuracy achievable over a binary-input channel `W` under a fair
prior. -/
def optimalRecognitionAccuracy {Y : Type} [Fintype Y] (W : Bool → Y → ℝ) : ℝ :=
  1 - optimalChannelBayesRisk (1 / 2) 1 1 W

/-- Ruler objective valuing optimal recognition accuracy at weight `a` plus any additional
non-recognition compliance payoff `extra`. -/
def rulerPayoff {Y : Type} [Fintype Y] (a extra : ℝ) (W : Bool → Y → ℝ) : ℝ :=
  a * optimalRecognitionAccuracy W + extra

private theorem priorLaw_isProbabilityOn {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityOn Finset.univ (priorLaw p) := by
  refine ⟨fun b _ => ?_, ?_⟩
  · cases b <;> simp only [priorLaw]
    · exact sub_nonneg.mpr hp1
    · exact hp0
  · rw [Fintype.sum_bool]
    simp [priorLaw]

private theorem coercedKernel_nonneg {Y : Type} {K : Bool → Y → ℝ} {ν : Y → ℝ} {lam : ℝ}
    (hK : ∀ b y, 0 ≤ K b y) (hν : ∀ y, 0 ≤ ν y) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (b : Bool) (y : Y) :
    0 ≤ coercedKernel K ν lam b y :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hlam1) (hK b y)) (mul_nonneg hlam0 (hν y))

private theorem coercedKernel_sum_one {Y : Type} [Fintype Y] {K : Bool → Y → ℝ} {ν : Y → ℝ}
    (lam : ℝ) (hK : ∀ b, ∑ y, K b y = 1) (hν : ∑ y, ν y = 1) (b : Bool) :
    ∑ y, coercedKernel K ν lam b y = 1 := by
  unfold coercedKernel
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hK b, hν]
  ring

private theorem coercedKernel_isProbabilityOn {Y : Type} [Fintype Y] {K : Bool → Y → ℝ}
    {ν : Y → ℝ} {lam : ℝ} (hK0 : ∀ b y, 0 ≤ K b y) (hK1 : ∀ b, ∑ y, K b y = 1)
    (hν0 : ∀ y, 0 ≤ ν y) (hν1 : ∑ y, ν y = 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (b : Bool) :
    IsProbabilityOn Finset.univ (coercedKernel K ν lam b) :=
  ⟨fun y _ => coercedKernel_nonneg hK0 hν0 hlam0 hlam1 b y, coercedKernel_sum_one lam hK1 hν1 b⟩

/-- **Exact Linear Coercion Attenuation Law:** mixing both rows of a finite binary-input
channel `K` with any override law `ν` at rate `lam ≤ 1` scales total variation distance
linearly by `1 - lam`. -/
theorem coercedKernel_tv_exact {Y : Type} [Fintype Y] (K : Bool → Y → ℝ) (ν : Y → ℝ)
    {lam : ℝ} (hlam1 : lam ≤ 1) :
    channelTV (coercedKernel K ν lam true) (coercedKernel K ν lam false) =
      (1 - lam) * channelTV (K true) (K false) := by
  unfold channelTV tvDist coercedKernel
  have hsub : ∀ y : Y,
      |((1 - lam) * K true y + lam * ν y) - ((1 - lam) * K false y + lam * ν y)| =
        (1 - lam) * |K true y - K false y| := by
    intro y
    have hdiff : ((1 - lam) * K true y + lam * ν y) - ((1 - lam) * K false y + lam * ν y) =
        (1 - lam) * (K true y - K false y) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr hlam1)]
  simp_rw [hsub, ← Finset.mul_sum]
  ring

/-- **Full Coercion Information Collapse:** at `lam = 1`, override replaces both rows with the
same law `ν`, collapsing both total variation distance and mutual information to zero. -/
theorem full_coercion_collapses_tv_and_mi {Y : Type} [Fintype Y] (C : RecognitionChannel Y) :
    channelTV (coercedKernel C.free C.overrideLaw 1 true)
      (coercedKernel C.free C.overrideLaw 1 false) = 0 ∧
    mutualInformation
      (channelJoint (priorLaw C.prior) (coercedKernel C.free C.overrideLaw 1)) = 0 := by
  have hrow : coercedKernel C.free C.overrideLaw 1 true =
      coercedKernel C.free C.overrideLaw 1 false := by
    funext y
    simp [coercedKernel]
  have htv : channelTV (coercedKernel C.free C.overrideLaw 1 true)
      (coercedKernel C.free C.overrideLaw 1 false) = 0 :=
    (tvDist_eq_zero_iff _ _).mpr hrow
  have hp : IsProbabilityOn Finset.univ (priorLaw C.prior) :=
    priorLaw_isProbabilityOn C.prior_pos.le C.prior_lt_one.le
  have hK : ∀ b, IsProbabilityOn Finset.univ (coercedKernel C.free C.overrideLaw 1 b) :=
    coercedKernel_isProbabilityOn C.free_nonneg C.free_sum_one
      C.override_nonneg C.override_sum_one zero_le_one le_rfl
  have hj : IsProbabilityOn Finset.univ
      (channelJoint (priorLaw C.prior) (coercedKernel C.free C.overrideLaw 1)) :=
    channelJoint_isProbabilityOn hp hK
  refine ⟨htv, (mutualInformation_eq_zero_iff hj).mpr ?_⟩
  rintro ⟨b, y⟩
  have hfm : firstMarginal (channelJoint (priorLaw C.prior) (coercedKernel C.free C.overrideLaw 1)) b =
      priorLaw C.prior b := by
    unfold firstMarginal channelJoint
    dsimp only
    rw [← Finset.mul_sum, (hK b).2, mul_one]
  have hsm : secondMarginal (channelJoint (priorLaw C.prior) (coercedKernel C.free C.overrideLaw 1)) y =
      C.overrideLaw y := by
    unfold secondMarginal channelJoint coercedKernel
    rw [Fintype.sum_bool]
    simp only [priorLaw, ite_true, Bool.false_eq_true, ite_false]
    ring
  rw [hfm, hsm]
  simp [channelJoint, coercedKernel]

/-- **Exact Zero-Information Characterization:** for any finite binary-input channel `K` with
nondegenerate prior `0 < p < 1`, mutual information vanishes iff the two channel rows agree
pointwise iff their total variation distance vanishes; equivalently, mutual information is
strictly positive iff total variation distance is strictly positive. -/
theorem recognition_zero_info_iff {Y : Type} [Fintype Y] (K : Bool → Y → ℝ) {p : ℝ}
    (hK : ∀ b, IsProbabilityOn Finset.univ (K b)) (hp0 : 0 < p) (hp1 : p < 1) :
    (mutualInformation (channelJoint (priorLaw p) K) = 0 ↔ ∀ y, K true y = K false y) ∧
    (mutualInformation (channelJoint (priorLaw p) K) = 0 ↔ channelTV (K true) (K false) = 0) ∧
    (0 < mutualInformation (channelJoint (priorLaw p) K) ↔ 0 < channelTV (K true) (K false)) := by
  have hp : IsProbabilityOn Finset.univ (priorLaw p) :=
    priorLaw_isProbabilityOn hp0.le hp1.le
  have hj : IsProbabilityOn Finset.univ (channelJoint (priorLaw p) K) :=
    channelJoint_isProbabilityOn hp hK
  have hfm (b : Bool) : firstMarginal (channelJoint (priorLaw p) K) b = priorLaw p b := by
    unfold firstMarginal channelJoint
    dsimp only
    rw [← Finset.mul_sum, (hK b).2, mul_one]
  have hsm (y : Y) : secondMarginal (channelJoint (priorLaw p) K) y =
      p * K true y + (1 - p) * K false y := by
    unfold secondMarginal channelJoint
    rw [Fintype.sum_bool]
    simp [priorLaw]
  have hmi_eq : mutualInformation (channelJoint (priorLaw p) K) = 0 ↔
      ∀ y, K true y = K false y := by
    rw [mutualInformation_eq_zero_iff hj]
    constructor
    · intro hind y
      have htrue := hind (true, y)
      rw [hfm true, hsm y] at htrue
      simp only [channelJoint, priorLaw, ite_true] at htrue
      have h1 : K true y = p * K true y + (1 - p) * K false y :=
        mul_left_cancel₀ hp0.ne' htrue
      have h2 : (1 - p) * K true y = (1 - p) * K false y := by linarith
      exact mul_left_cancel₀ (sub_pos.mpr hp1).ne' h2
    · intro hrow ⟨b, y⟩
      rw [hfm b, hsm y]
      have hmix : p * K true y + (1 - p) * K false y = K b y := by
        cases b
        · rw [hrow y]; ring
        · rw [← hrow y]; ring
      rw [hmix]
      rfl
  have htv_eq : channelTV (K true) (K false) = 0 ↔ ∀ y, K true y = K false y := by
    unfold channelTV
    rw [tvDist_eq_zero_iff, funext_iff]
  have hmi_tv : mutualInformation (channelJoint (priorLaw p) K) = 0 ↔
      channelTV (K true) (K false) = 0 :=
    hmi_eq.trans htv_eq.symm
  have hmi_nn : 0 ≤ mutualInformation (channelJoint (priorLaw p) K) :=
    mutualInformation_nonneg hj
  have htv_nn : 0 ≤ channelTV (K true) (K false) := tvDist_nonneg (K true) (K false)
  refine ⟨hmi_eq, hmi_tv, ?_⟩
  constructor
  · intro hpos
    exact lt_of_le_of_ne htv_nn (fun h0 => hpos.ne' (hmi_tv.mpr h0.symm))
  · intro hpos
    exact lt_of_le_of_ne hmi_nn (fun h0 => hpos.ne' (hmi_tv.mp h0.symm))

/-- **Exact Bayes Recognition Advantage and Self-Defeating Tyranny:**
under a fair prior and unit recognition scoring, a free channel of TV `d` yields optimal
recognition accuracy `1 / 2 + d / 2`. Coercion at rate `C.lam` lowers optimal recognition
accuracy by exactly `C.lam * d / 2` (and full override by `d / 2`), making coercion strictly
self-defeating for a ruler valuing recognition at `a` whenever non-recognition compliance
payoff `c` falls strictly below `C.lam * a * d / 2`. -/
theorem recognition_bayes_advantage_and_self_defeating_tyranny {Y : Type} [Fintype Y]
    (C : RecognitionChannel Y) (a c : ℝ) :
    let K := C.free
    let Klam := C.kernel
    let Kfull := coercedKernel C.free C.overrideLaw 1
    let d := channelTV (K true) (K false)
    (∀ rule : Y → ℝ, (∀ y, 0 ≤ rule y ∧ rule y ≤ 1) →
      recognitionAccuracy Klam rule ≤ optimalRecognitionAccuracy Klam) ∧
    recognitionAccuracy Klam (bayesOptimalRule (1 / 2) 1 1 Klam) =
      optimalRecognitionAccuracy Klam ∧
    optimalRecognitionAccuracy K = 1 / 2 + d / 2 ∧
    optimalRecognitionAccuracy Klam = 1 / 2 + (1 - C.lam) * d / 2 ∧
    optimalRecognitionAccuracy K - optimalRecognitionAccuracy Klam = C.lam * d / 2 ∧
    optimalRecognitionAccuracy K - optimalRecognitionAccuracy Kfull = d / 2 ∧
    (rulerPayoff a c Klam < rulerPayoff a 0 K ↔ c < C.lam * a * d / 2) ∧
    (rulerPayoff a c Kfull < rulerPayoff a 0 K ↔ c < a * d / 2) := by
  dsimp only
  have hKlam_sum : ∀ b, ∑ y, C.kernel b y = 1 :=
    coercedKernel_sum_one C.lam C.free_sum_one C.override_sum_one
  have hKfull_sum : ∀ b, ∑ y, coercedKernel C.free C.overrideLaw 1 b y = 1 :=
    coercedKernel_sum_one 1 C.free_sum_one C.override_sum_one
  have hbal : (1 / 2 : ℝ) * 1 = (1 - 1 / 2) * 1 := by norm_num
  have hopt_K : optimalRecognitionAccuracy C.free = 1 / 2 + channelTV (C.free true) (C.free false) / 2 := by
    unfold optimalRecognitionAccuracy channelTV tvDist
    rw [optimalChannelBayesRisk_eq_tv_floor_of_balanced (by norm_num) (by norm_num) hbal C.free_sum_one]
    ring
  have hopt_Klam : optimalRecognitionAccuracy C.kernel =
      1 / 2 + (1 - C.lam) * channelTV (C.free true) (C.free false) / 2 := by
    unfold optimalRecognitionAccuracy
    rw [optimalChannelBayesRisk_eq_tv_floor_of_balanced (by norm_num) (by norm_num) hbal hKlam_sum]
    have htv := coercedKernel_tv_exact C.free C.overrideLaw C.lam_le_one
    unfold RecognitionChannel.kernel
    change 1 - 1 / 2 * 1 * (1 - channelTV (coercedKernel C.free C.overrideLaw C.lam true)
      (coercedKernel C.free C.overrideLaw C.lam false)) = _
    rw [htv]
    ring
  have hopt_Kfull : optimalRecognitionAccuracy (coercedKernel C.free C.overrideLaw 1) = 1 / 2 := by
    unfold optimalRecognitionAccuracy
    rw [optimalChannelBayesRisk_eq_tv_floor_of_balanced (by norm_num) (by norm_num) hbal hKfull_sum]
    have htv := coercedKernel_tv_exact C.free C.overrideLaw (lam := 1) le_rfl
    change 1 - 1 / 2 * 1 * (1 - channelTV (coercedKernel C.free C.overrideLaw 1 true)
      (coercedKernel C.free C.overrideLaw 1 false)) = 1 / 2
    rw [htv]
    ring
  refine ⟨?_, ?_, hopt_K, hopt_Klam, ?_, ?_, ?_, ?_⟩
  · intro rule hrule
    unfold recognitionAccuracy optimalRecognitionAccuracy
    linarith [optimalChannelBayesRisk_le (1 / 2) 1 1 C.kernel hrule]
  · unfold recognitionAccuracy optimalRecognitionAccuracy
    rw [channelBayesRisk_bayesOptimalRule]
  · rw [hopt_K, hopt_Klam]
    ring
  · rw [hopt_K, hopt_Kfull]
    ring
  · unfold rulerPayoff
    rw [hopt_K, hopt_Klam]
    constructor <;> intro h <;> linarith
  · unfold rulerPayoff
    rw [hopt_K, hopt_Kfull]
    constructor <;> intro h <;> linarith

/-- Concrete informative binary recognition channel with sensitivity `3 / 4`, false-positive
rate `1 / 4` (`TV = 1 / 2`), forced-"yes" override law, half-rate partial coercion
`lam = 1 / 2`, and fair prior `1 / 2`. -/
def informativeChannel : RecognitionChannel Bool where
  free := binaryChannelKernel (3 / 4) (1 / 4)
  free_nonneg := binaryChannelKernel_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  free_sum_one := binaryChannelKernel_sum (3 / 4) (1 / 4)
  overrideLaw := fun y => if y then 1 else 0
  override_nonneg := fun y => by cases y <;> norm_num
  override_sum_one := by rw [Fintype.sum_bool]; norm_num
  lam := 1 / 2
  lam_nonneg := by norm_num
  lam_le_one := by norm_num
  prior := 1 / 2
  prior_pos := by norm_num
  prior_lt_one := by norm_num

/-- Deterministic noiseless binary report channel (`K b y = 1` iff `y = b`) paired with a
forced-`true` override law (`ν y = 1` iff `y = true`), bridging Part I's recognition channel
to Part II's deterministic public report arenas (`lam = 0` truthful, `lam = 1` coerced). -/
def idReportChannel : RecognitionChannel Bool where
  free b y := if y = b then 1 else 0
  free_nonneg b y := by by_cases h : y = b <;> simp [h]
  free_sum_one b := by rw [Fintype.sum_bool]; cases b <;> norm_num
  overrideLaw y := if y = true then 1 else 0
  override_nonneg y := by cases y <;> norm_num
  override_sum_one := by rw [Fintype.sum_bool]; norm_num
  lam := 1
  lam_nonneg := zero_le_one
  lam_le_one := le_rfl
  prior := 1 / 2
  prior_pos := by norm_num
  prior_lt_one := by norm_num

/-- **Explicit Non-Smuggling Counterexamples and Boundary Witnesses:**
1. On `informativeChannel` (`d = 1 / 2 > 0`), the free channel carries strictly positive
   mutual information; partial override (`lam = 1 / 2`) cuts TV to `1 / 4` and incurs strict
   recognition-payoff loss `1 / 8` at `(a = 1, c = 0)`; full override (`lam = 1`) collapses TV
   and mutual information to `0` and incurs full loss `1 / 4`.
2. Positive-value break-even boundary: at `(a = 1, lam = 1 / 2, c = 1 / 8)`, partial coercion
   ties the free channel exactly.
3. Pure indifference (`a = 0, c = 0`) permits an exact tie for every override rate
   `lam ∈ [0, 1]`.
4. A sadistic or extractive utility (`a = 1, c = 1 > 1 / 4`) strictly favors full coercion,
   showing honestly that the information theorem refutes recognition-seeking tyranny without
   smuggling benevolence against indifference or sadism.
5. Degenerate-prior boundary: on the noiseless identity channel `idReportChannel.free`
   (`channelTV = 1`), both degenerate priors `p = 0` and `p = 1` yield `mutualInformation = 0`,
   showing why `recognition_zero_info_iff` requires `0 < p < 1`. -/
theorem recognition_non_smuggling_counterexamples :
    let K := informativeChannel.free
    let ν := informativeChannel.overrideLaw
    let Khalf := informativeChannel.kernel
    let Kfull := coercedKernel K ν 1
    channelTV (K true) (K false) = 1 / 2 ∧
    0 < mutualInformation (channelJoint (priorLaw informativeChannel.prior) K) ∧
    channelTV (Khalf true) (Khalf false) = 1 / 4 ∧
    rulerPayoff 1 0 Khalf < rulerPayoff 1 0 K ∧
    rulerPayoff 1 0 K - rulerPayoff 1 0 Khalf = 1 / 8 ∧
    rulerPayoff 1 (1 / 8) Khalf = rulerPayoff 1 0 K ∧
    channelTV (Kfull true) (Kfull false) = 0 ∧
    mutualInformation (channelJoint (priorLaw informativeChannel.prior) Kfull) = 0 ∧
    rulerPayoff 1 0 Kfull < rulerPayoff 1 0 K ∧
    rulerPayoff 1 0 K - rulerPayoff 1 0 Kfull = 1 / 4 ∧
    (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
      rulerPayoff 0 0 (coercedKernel K ν lam) = rulerPayoff 0 0 K) ∧
    rulerPayoff 1 0 K < rulerPayoff 1 1 Kfull ∧
    channelTV (idReportChannel.free true) (idReportChannel.free false) = 1 ∧
    mutualInformation (channelJoint (priorLaw 0) idReportChannel.free) = 0 ∧
    mutualInformation (channelJoint (priorLaw 1) idReportChannel.free) = 0 := by
  dsimp only
  have htv_free : channelTV (informativeChannel.free true) (informativeChannel.free false) = 1 / 2 := by
    unfold channelTV tvDist informativeChannel
    rw [half_l1_binaryChannelKernel]
    norm_num
  have hKprob : ∀ b, IsProbabilityOn Finset.univ (informativeChannel.free b) := fun b =>
    ⟨fun y _ => informativeChannel.free_nonneg b y, informativeChannel.free_sum_one b⟩
  have hmi_pos : 0 < mutualInformation
      (channelJoint (priorLaw informativeChannel.prior) informativeChannel.free) := by
    obtain ⟨_, _, hmi_tv_pos⟩ := recognition_zero_info_iff informativeChannel.free hKprob
      informativeChannel.prior_pos informativeChannel.prior_lt_one
    rw [hmi_tv_pos, htv_free]
    norm_num
  have htv_half : channelTV (informativeChannel.kernel true) (informativeChannel.kernel false) = 1 / 4 := by
    unfold RecognitionChannel.kernel
    rw [coercedKernel_tv_exact informativeChannel.free informativeChannel.overrideLaw
      informativeChannel.lam_le_one, htv_free]
    change (1 - 1 / 2) * (1 / 2) = 1 / 4
    norm_num
  obtain ⟨htv_full, hmi_full⟩ := full_coercion_collapses_tv_and_mi informativeChannel
  obtain ⟨_, _, hoptK, _, hdiffHalf, hdiffFull, hltHalf_iff, hltFull_iff⟩ :=
    recognition_bayes_advantage_and_self_defeating_tyranny informativeChannel 1 0
  have hlam : informativeChannel.lam = 1 / 2 := rfl
  have hloss_half : rulerPayoff 1 0 informativeChannel.free -
      rulerPayoff 1 0 informativeChannel.kernel = 1 / 8 := by
    unfold rulerPayoff
    rw [htv_free, hlam] at hdiffHalf
    linarith
  have hbreakeven : rulerPayoff 1 (1 / 8) informativeChannel.kernel =
      rulerPayoff 1 0 informativeChannel.free := by
    unfold rulerPayoff at hloss_half ⊢
    linarith
  have hloss_full : rulerPayoff 1 0 informativeChannel.free -
      rulerPayoff 1 0 (coercedKernel informativeChannel.free informativeChannel.overrideLaw 1) = 1 / 4 := by
    unfold rulerPayoff
    rw [htv_free] at hdiffFull
    linarith
  have hsadistic : rulerPayoff 1 0 informativeChannel.free <
      rulerPayoff 1 1 (coercedKernel informativeChannel.free informativeChannel.overrideLaw 1) := by
    unfold rulerPayoff at hloss_full ⊢
    linarith
  have htv_id : channelTV (idReportChannel.free true) (idReportChannel.free false) = 1 := by
    unfold channelTV tvDist idReportChannel
    rw [Fintype.sum_bool]
    norm_num
  have hIdProb : ∀ b, IsProbabilityOn Finset.univ (idReportChannel.free b) := fun b =>
    ⟨fun y _ => idReportChannel.free_nonneg b y, idReportChannel.free_sum_one b⟩
  have hmi_p0 : mutualInformation (channelJoint (priorLaw 0) idReportChannel.free) = 0 := by
    have hj := channelJoint_isProbabilityOn (priorLaw_isProbabilityOn le_rfl zero_le_one) hIdProb
    refine (mutualInformation_eq_zero_iff hj).mpr ?_
    rintro ⟨b, y⟩
    have hfm : firstMarginal (channelJoint (priorLaw 0) idReportChannel.free) b = priorLaw 0 b := by
      unfold firstMarginal channelJoint
      dsimp only
      rw [← Finset.mul_sum, (hIdProb b).2, mul_one]
    have hsm : secondMarginal (channelJoint (priorLaw 0) idReportChannel.free) y =
        idReportChannel.free false y := by
      unfold secondMarginal channelJoint
      rw [Fintype.sum_bool]
      simp [priorLaw]
    rw [hfm, hsm]
    cases b <;> simp [channelJoint, priorLaw]
  have hmi_p1 : mutualInformation (channelJoint (priorLaw 1) idReportChannel.free) = 0 := by
    have hj := channelJoint_isProbabilityOn (priorLaw_isProbabilityOn zero_le_one le_rfl) hIdProb
    refine (mutualInformation_eq_zero_iff hj).mpr ?_
    rintro ⟨b, y⟩
    have hfm : firstMarginal (channelJoint (priorLaw 1) idReportChannel.free) b = priorLaw 1 b := by
      unfold firstMarginal channelJoint
      dsimp only
      rw [← Finset.mul_sum, (hIdProb b).2, mul_one]
    have hsm : secondMarginal (channelJoint (priorLaw 1) idReportChannel.free) y =
        idReportChannel.free true y := by
      unfold secondMarginal channelJoint
      rw [Fintype.sum_bool]
      simp [priorLaw]
    rw [hfm, hsm]
    cases b <;> simp [channelJoint, priorLaw]
  refine ⟨htv_free, hmi_pos, htv_half, ?_, hloss_half, hbreakeven, htv_full, hmi_full, ?_,
    hloss_full, ?_, hsadistic, htv_id, hmi_p0, hmi_p1⟩
  · exact hltHalf_iff.mpr (by rw [htv_free, hlam]; norm_num)
  · exact hltFull_iff.mpr (by rw [htv_free]; norm_num)
  · intro lam _ _
    unfold rulerPayoff
    ring

/-- The confession channel from `MoralPerfectionNonCoerciveLoveAndTheodicy` viewed as a
`RecognitionChannel Bool`, with free channel equal to `covenantPolicy`'s voluntary confession
channel and override law equal to compulsory confession (`true` with probability `1`). -/
def wave13ConfessionChannel : RecognitionChannel Bool where
  free := confessionPool.channel confessionRegime.voluntaryBenefit
  free_nonneg := binaryChannelKernel_nonneg zero_le_one le_rfl
    (confessionPool.mimicRate_mem _).1 (confessionPool.mimicRate_mem _).2
  free_sum_one := binaryChannelKernel_sum 1 _
  overrideLaw := fun y => if y then 1 else 0
  override_nonneg := fun y => by cases y <;> norm_num
  override_sum_one := by rw [Fintype.sum_bool]; norm_num
  lam := 1
  lam_nonneg := zero_le_one
  lam_le_one := le_rfl
  prior := 1 / 2
  prior_pos := by norm_num
  prior_lt_one := by norm_num

/-- **Direct Coupling to `MoralPerfectionNonCoerciveLoveAndTheodicy` (`covenantPolicy` vs.
`tyrantPolicy`):** the voluntary confession channel under `covenantPolicy` equals the free
channel (`lam = 0`), while the coerced confession channel under `tyrantPolicy` equals the
full-override mixture (`lam = 1`). Consequently `covenantPolicy` preserves strictly positive
TV, strictly positive mutual information, and strict Bayes recognition advantage over
`tyrantPolicy` for every ruler valuing voluntary recognition (`a > 0`). -/
theorem wave13_covenant_vs_tyrant_recognition_channel_coupling :
    let Kcov := wave13ConfessionChannel.free
    let Ktyr := coercedKernel wave13ConfessionChannel.free wave13ConfessionChannel.overrideLaw 1
    Kcov = confessionPool.channel confessionRegime.voluntaryBenefit ∧
    Ktyr = confessionPool.channel confessionRegime.activeMimicPayoff ∧
    channelTV (Kcov true) (Kcov false) = tv covenantPolicy ∧
    0 < tv covenantPolicy ∧
    channelTV (Ktyr true) (Ktyr false) = tv tyrantPolicy ∧
    tv tyrantPolicy = 0 ∧
    0 < mutualInformation (channelJoint (priorLaw (1 / 2)) Kcov) ∧
    mutualInformation (channelJoint (priorLaw (1 / 2)) Ktyr) = 0 ∧
    ∀ a : ℝ, 0 < a → rulerPayoff a 0 Ktyr < rulerPayoff a 0 Kcov := by
  dsimp only
  have htyr := tyrannical_creator_destroys_truth_consent_and_endorsement (fixedArena tyrantPolicy) rfl
  have htv_tyr : tv tyrantPolicy = 0 := htyr.2.1
  have hcov_inv := (covenant_love_creator_uniquely_satisfies_five_structural_invariants
    (fixedArena covenantPolicy)).1.mpr rfl
  have htv_cov_pos : 0 < tv covenantPolicy := hcov_inv.2.1.2.1
  have hm_eq_one : confessionPool.mimicRate confessionRegime.activeMimicPayoff = 1 := by
    have htv_eq : tv tyrantPolicy = |1 - confessionPool.mimicRate confessionRegime.activeMimicPayoff| := by
      change (1 / 2 : ℝ) * ∑ y : Bool,
        |confessionPool.channel confessionRegime.activeMimicPayoff true y -
          confessionPool.channel confessionRegime.activeMimicPayoff false y| = _
      rw [ThresholdMimicPool.channel, half_l1_binaryChannelKernel]
    rw [htv_tyr] at htv_eq
    have hsub : 1 - confessionPool.mimicRate confessionRegime.activeMimicPayoff = 0 :=
      abs_eq_zero.mp htv_eq.symm
    linarith
  have hKtyr_eq : coercedKernel wave13ConfessionChannel.free wave13ConfessionChannel.overrideLaw 1 =
      confessionPool.channel confessionRegime.activeMimicPayoff := by
    funext b y
    unfold coercedKernel wave13ConfessionChannel ThresholdMimicPool.channel
    rw [hm_eq_one]
    cases b <;> cases y <;> simp [binaryChannelKernel]
  have htv_cov_eq : channelTV (wave13ConfessionChannel.free true) (wave13ConfessionChannel.free false) =
      tv covenantPolicy := rfl
  have hfull := full_coercion_collapses_tv_and_mi wave13ConfessionChannel
  have hKprob : ∀ b, IsProbabilityOn Finset.univ (wave13ConfessionChannel.free b) := fun b =>
    ⟨fun y _ => wave13ConfessionChannel.free_nonneg b y, wave13ConfessionChannel.free_sum_one b⟩
  have hmi_cov_pos : 0 < mutualInformation
      (channelJoint (priorLaw (1 / 2)) wave13ConfessionChannel.free) := by
    have hiff := (recognition_zero_info_iff wave13ConfessionChannel.free hKprob
      (p := 1 / 2) (by norm_num) (by norm_num)).2.2
    rw [hiff, htv_cov_eq]
    exact htv_cov_pos
  refine ⟨rfl, hKtyr_eq, htv_cov_eq, htv_cov_pos, hfull.1.trans htv_tyr.symm, htv_tyr,
    hmi_cov_pos, hfull.2, ?_⟩
  intro a ha
  obtain ⟨_, _, _, _, _, _, _, hltFull_iff⟩ :=
    recognition_bayes_advantage_and_self_defeating_tyranny wave13ConfessionChannel a 0
  rw [htv_cov_eq] at hltFull_iff
  exact hltFull_iff.mpr (by positivity)

/-! ## Part II: Fiber-Uniform Hall Matching and Exact Reserve Cost Under Unresolved Hinges -/

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- A finite bearer-redress arena over candidate worlds `W`, public archive observations `O`,
named injured bearers `B`, and single-use repair slots `R`. -/
structure RepairArena (W O B R : Type) where
  obs : W → O
  eligible : W → B → Finset R

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- A deterministic observation-based public repair policy assigning distinct single-use slots
to every named bearer so that every candidate world `w` receives a valid repair. -/
structure PublicRepairPolicy {W O B R : Type} (A : RepairArena W O B R) where
  assign : O → B → R
  injective : ∀ o, Function.Injective (assign o)
  valid : ∀ w b, assign (A.obs w) b ∈ A.eligible w b

/-- Existence of a deterministic observation-based robust public repair policy. -/
def PublicRepairPolicyExists {W O B R : Type} (A : RepairArena W O B R) : Prop :=
  Nonempty (PublicRepairPolicy A)

/-- Reachable public archive observations in a finite `RepairArena`. -/
def reachableObs {W O B R : Type} [Fintype W] [DecidableEq O]
    (A : RepairArena W O B R) : Finset O :=
  Finset.univ.image A.obs

/-- Fiber-common safe eligibility for bearer `b` at public archive `o`: the slots eligible for
`b` across EVERY world `w` producing observation `o` (intersected before pooling). -/
def commonEligible {W O B R : Type} [Fintype W] [Fintype R] [DecidableEq O] [DecidableEq R]
    (A : RepairArena W O B R) (o : O) (b : B) : Finset R :=
  Finset.univ.filter fun r => ∀ w, A.obs w = o → r ∈ A.eligible w b

/-- Hall deficiency of a single archive fiber `o` on `commonEligible A o`. -/
def fiberDeficiency {W O B R : Type} [Fintype W] [Fintype B] [Fintype R]
    [DecidableEq O] [DecidableEq R] (A : RepairArena W O B R) (o : O) : ℕ :=
  hallDeficiency (commonEligible A o)

/-- Worst-case Hall deficiency across all reachable archive fibers of `A`. -/
def worstFiberDeficiency {W O B R : Type} [Fintype W] [Fintype B] [Fintype R]
    [DecidableEq O] [DecidableEq R] (A : RepairArena W O B R) : ℕ :=
  (reachableObs A).sup (fiberDeficiency A)

/-- Augment a `RepairArena` with `k` spare slots governed by arbitrary world- and
bearer-indexed spare eligibility `ext`. -/
def RepairArena.withSpares {W O B R : Type} (A : RepairArena W O B R)
    {k : ℕ} (ext : W → B → Finset (Fin k)) : RepairArena W O B (R ⊕ Fin k) where
  obs := A.obs
  eligible w := disjointUnionEligible (A.eligible w) (ext w)

/-- Augment a `RepairArena` with `k` genuinely common spare slots cleared for every bearer in
every candidate world. -/
def RepairArena.withCommonSpares {W O B R : Type} (A : RepairArena W O B R) (k : ℕ) :
    RepairArena W O B (R ⊕ Fin k) :=
  A.withSpares (fun _ _ => (Finset.univ : Finset (Fin k)))

/-- Restrict a `RepairArena` to a pair of candidate worlds `(w₁, w₂)`. -/
def RepairArena.onPair {W O B R : Type} (A : RepairArena W O B R) (w₁ w₂ : W) :
    RepairArena Bool O B R where
  obs b := A.obs (if b then w₁ else w₂)
  eligible b := A.eligible (if b then w₁ else w₂)

/-- Refine a `RepairArena`'s public archive by an additional observation or binary question
`q : W → Q`. -/
def RepairArena.refineObs {W O B R Q : Type} (A : RepairArena W O B R) (q : W → Q) :
    RepairArena W (O × Q) B R where
  obs w := (A.obs w, q w)
  eligible := A.eligible

private theorem mem_commonEligible_iff {W O B R : Type} [Fintype W] [Fintype R]
    [DecidableEq O] [DecidableEq R] (A : RepairArena W O B R) (o : O) (b : B) (r : R) :
    r ∈ commonEligible A o b ↔ ∀ w, A.obs w = o → r ∈ A.eligible w b := by
  unfold commonEligible
  simp

private theorem mem_reachableObs_iff {W O B R : Type} [Fintype W] [DecidableEq O]
    (A : RepairArena W O B R) (o : O) :
    o ∈ reachableObs A ↔ ∃ w, A.obs w = o := by
  unfold reachableObs
  simp

private theorem worstFiberDeficiency_le_iff {W O B R : Type} [Fintype W] [Fintype B] [Fintype R]
    [DecidableEq O] [DecidableEq R] (A : RepairArena W O B R) (k : ℕ) :
    worstFiberDeficiency A ≤ k ↔ ∀ o, (∃ w, A.obs w = o) → fiberDeficiency A o ≤ k := by
  unfold worstFiberDeficiency
  rw [Finset.sup_le_iff]
  exact forall_congr' fun o => imp_congr_left (mem_reachableObs_iff A o)

private theorem commonEligible_withSpares {W O B R : Type} [Fintype W] [Fintype R]
    [DecidableEq O] [DecidableEq R] (A : RepairArena W O B R) {k : ℕ}
    (ext : W → B → Finset (Fin k)) (o : O) :
    commonEligible (A.withSpares ext) o =
      disjointUnionEligible (commonEligible A o)
        (fun b => Finset.univ.filter fun j : Fin k => ∀ w, A.obs w = o → j ∈ ext w b) := by
  funext b
  ext x
  rw [mem_commonEligible_iff]
  unfold disjointUnionEligible
  cases x with
  | inl r =>
    rw [Finset.inl_mem_disjSum, mem_commonEligible_iff]
    refine forall_congr' fun w => imp_congr_right fun _ => ?_
    exact Finset.inl_mem_disjSum
  | inr j =>
    rw [Finset.inr_mem_disjSum, Finset.mem_filter]
    rw [and_iff_right (Finset.mem_univ j)]
    refine forall_congr' fun w => imp_congr_right fun _ => ?_
    exact Finset.inr_mem_disjSum

private theorem commonEligible_withCommonSpares {W O B R : Type} [Fintype W] [Fintype R]
    [DecidableEq O] [DecidableEq R] (A : RepairArena W O B R) (k : ℕ) (o : O) :
    commonEligible (A.withCommonSpares k) o =
      disjointUnionEligible (commonEligible A o) (fun _ => (Finset.univ : Finset (Fin k))) := by
  unfold RepairArena.withCommonSpares
  rw [commonEligible_withSpares]
  funext b
  ext x
  unfold disjointUnionEligible
  cases x with
  | inl r =>
    rw [Finset.inl_mem_disjSum, Finset.inl_mem_disjSum]
  | inr j =>
    rw [Finset.inr_mem_disjSum, Finset.inr_mem_disjSum, Finset.mem_filter]
    simp

/-- **Fiber-Uniform Hall Characterization of Robust Public Repair:**
for any finite `RepairArena` with at least one candidate world (`[Nonempty W]`), an
observation-based public repair policy delivering valid single-use redress to every named
bearer in every candidate world exists iff every reachable archive fiber satisfies Hall's
marriage condition on the per-bearer intersected safe eligibility `commonEligible A o`
(equivalently, iff `worstFiberDeficiency A = 0`). -/
theorem robust_public_repair_iff_fiber_hall {W O B R : Type}
    [Fintype W] [Nonempty W] [Fintype B] [Fintype R] [DecidableEq O] [DecidableEq R]
    (A : RepairArena W O B R) :
    (PublicRepairPolicyExists A ↔
      ∀ o, (∃ w, A.obs w = o) → HallCondition (commonEligible A o)) ∧
    (PublicRepairPolicyExists A ↔
      ∀ o : Set.range A.obs, HallCondition (commonEligible A o.1)) ∧
    (PublicRepairPolicyExists A ↔ worstFiberDeficiency A = 0) := by
  have hmain : PublicRepairPolicyExists A ↔
      ∀ o, (∃ w, A.obs w = o) → HallCondition (commonEligible A o) := by
    constructor
    · rintro ⟨π⟩ o _
      apply (hallFeasible_iff_hall (commonEligible A o)).mp
      refine ⟨π.assign o, π.injective o, fun b => ?_⟩
      exact (mem_commonEligible_iff A o b _).mpr fun w hw => hw ▸ π.valid w b
    · intro hHall
      have hFeas (o : O) (ho : ∃ w, A.obs w = o) : HallFeasible (commonEligible A o) :=
        (hallFeasible_iff_hall (commonEligible A o)).mpr (hHall o ho)
      obtain ⟨w₀⟩ := ‹Nonempty W›
      have h0 : ∃ w, A.obs w = A.obs w₀ := ⟨w₀, rfl⟩
      let f₀ : B → R := Classical.choose (hFeas (A.obs w₀) h0)
      have hf₀_inj : Function.Injective f₀ := (Classical.choose_spec (hFeas (A.obs w₀) h0)).1
      let assign : O → B → R := fun o =>
        if ho : ∃ w, A.obs w = o then Classical.choose (hFeas o ho) else f₀
      refine ⟨⟨assign, ?_, ?_⟩⟩
      · intro o
        change Function.Injective (if ho : ∃ w, A.obs w = o then Classical.choose (hFeas o ho) else f₀)
        by_cases ho : ∃ w, A.obs w = o
        · rw [dite_eq_left ho]
          exact (Classical.choose_spec (hFeas o ho)).1
        · rw [dite_eq_right ho]
          exact hf₀_inj
      · intro w b
        have ho : ∃ w', A.obs w' = A.obs w := ⟨w, rfl⟩
        have hmem : assign (A.obs w) b ∈ commonEligible A (A.obs w) b := by
          change (if ho' : ∃ w', A.obs w' = A.obs w then Classical.choose (hFeas (A.obs w) ho') else f₀) b ∈
            commonEligible A (A.obs w) b
          rw [dite_eq_left ho]
          exact (Classical.choose_spec (hFeas (A.obs w) ho)).2 b
        exact (mem_commonEligible_iff A (A.obs w) b _).mp hmem w rfl
  have hrange : (∀ o, (∃ w, A.obs w = o) → HallCondition (commonEligible A o)) ↔
      ∀ o : Set.range A.obs, HallCondition (commonEligible A o.1) := by
    constructor
    · intro h ⟨o, ho⟩
      exact h o ho
    · intro h o ho
      exact h ⟨o, ho⟩
  have hzero : (∀ o, (∃ w, A.obs w = o) → HallCondition (commonEligible A o)) ↔
      worstFiberDeficiency A = 0 := by
    rw [← Nat.le_zero, worstFiberDeficiency_le_iff]
    refine forall_congr' fun o => imp_congr_right fun _ => ?_
    rw [Nat.le_zero]
    exact (hallDeficiency_eq_zero_iff_hall (commonEligible A o)).symm
  exact ⟨hmain, hmain.trans hrange, hmain.trans hzero⟩

/-- **Exact Reserve Capacity Rescue Theorem Under Unresolved Hinges:**
for any finite `RepairArena` with at least one candidate world (`[Nonempty W]`):
1. Adding `k` genuinely common spare slots restores robust deterministic public repair iff
   `worstFiberDeficiency A ≤ k`.
2. No `k`-slot spare policy with arbitrary world- and bearer-restricted clearances can succeed
   below `worstFiberDeficiency A`. -/
theorem common_spares_suffice_iff_worst_fiber_deficiency {W O B R : Type}
    [Fintype W] [Nonempty W] [Fintype B] [Fintype R] [DecidableEq O] [DecidableEq R]
    (A : RepairArena W O B R) (k : ℕ) :
    (PublicRepairPolicyExists (A.withCommonSpares k) ↔ worstFiberDeficiency A ≤ k) ∧
    (∀ ext : W → B → Finset (Fin k),
      PublicRepairPolicyExists (A.withSpares ext) → worstFiberDeficiency A ≤ k) := by
  have hlower : ∀ ext : W → B → Finset (Fin k),
      PublicRepairPolicyExists (A.withSpares ext) → worstFiberDeficiency A ≤ k := by
    intro ext hpol
    rw [worstFiberDeficiency_le_iff]
    intro o ho
    have hHall := (robust_public_repair_iff_fiber_hall (A.withSpares ext)).1.mp hpol o ho
    have hFeas : HallFeasible (commonEligible (A.withSpares ext) o) :=
      (hallFeasible_iff_hall _).mpr hHall
    rw [commonEligible_withSpares] at hFeas
    unfold fiberDeficiency
    have hcard := hallDeficiency_le_external_card (commonEligible A o) _ hFeas
    rw [Fintype.card_fin] at hcard
    exact hcard
  refine ⟨⟨hlower _, ?_⟩, hlower⟩
  intro hdef
  rw [worstFiberDeficiency_le_iff] at hdef
  apply (robust_public_repair_iff_fiber_hall (A.withCommonSpares k)).1.mpr
  intro o ho
  apply (hallFeasible_iff_hall _).mp
  rw [commonEligible_withCommonSpares]
  apply (disjoint_union_eligible (commonEligible A o) (fun _ => (Finset.univ : Finset (Fin k)))).mpr
  intro S
  rcases S.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · exact Nat.zero_le _
  · have huniv : S.biUnion (fun _ : B => (Finset.univ : Finset (Fin k))) = Finset.univ := by
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_univ, and_true, iff_true]
      exact ⟨b₀, hb₀⟩
    rw [huniv, Finset.card_univ, Fintype.card_fin]
    have hs := (hallDeficiency_le_iff (commonEligible A o) k).mp (hdef o ho) S
    unfold subsetDeficiency at hs
    omega

/-! ### Sharp Witnesses, Order-of-Operations Trap, and Randomized Failure Floor -/

/-- Two-world swap arena exposing the order-of-operations trap: in world `false` bearer `0`
uses slot `0` and bearer `1` uses slot `1`; in world `true` their eligible slots swap. Every
world satisfies Hall and the intersection of the pooled neighborhoods of `{0, 1}` still has
size `2`, yet intersecting per bearer before pooling yields `∅`. -/
def swapTwoWorldArena : RepairArena Bool Unit (Fin 2) (Fin 2) where
  obs _ := ()
  eligible w b :=
    match w, b with
    | false, ⟨0, _⟩ => {0}
    | false, ⟨1, _⟩ => {1}
    | true, ⟨0, _⟩ => {1}
    | true, ⟨1, _⟩ => {0}

/-- Stronger all-subset order-of-operations competition arena: in world `false`, bearer `0`
can use `{0, 1}` and bearer `1` only `{0}`; in world `true`, bearer `0` can use only `{0}`
and bearer `1` can use `{0, 1}`. Every subset `S : Finset (Fin 2)` satisfies the pooled-first
Hall inequality and every single bearer has a world-invariant safe slot (`{0}`), yet the two
bearers compete for that single common slot (`worstFiberDeficiency = 1`), so no robust public
repair policy exists. -/
def competeTwoWorldArena : RepairArena Bool Unit (Fin 2) (Fin 2) where
  obs _ := ()
  eligible w b :=
    match w, b with
    | false, ⟨0, _⟩ => {0, 1}
    | false, ⟨1, _⟩ => {0}
    | true, ⟨0, _⟩ => {0}
    | true, ⟨1, _⟩ => {0, 1}

/-- Sharp 3-world, 2-bearer repair arena under one public archive `()`:
bearer `0` holds fixed reserved slot `3` in every world; bearer `1` can use any of slots
`{0, 1, 2}` except slot `w` in hidden world `w : Fin 3`. -/
def threeWorldRepairArena : RepairArena (Fin 3) Unit (Fin 2) (Fin 4) where
  obs _ := ()
  eligible w b :=
    if b = 0 then {3}
    else ({0, 1, 2} : Finset (Fin 4)).filter fun r => r.val ≠ w.val

/-- Uncleared single-spare extension of `threeWorldRepairArena`: adds `1` spare slot (`Fin 1`)
that is cleared for both bearers in worlds `0` and `1` (and for bearer `0` in world `2`), but
lacks clearance for bearer `1` in world `2`. -/
def threeWorldUnclearedSpare : RepairArena (Fin 3) Unit (Fin 2) (Fin 4 ⊕ Fin 1) :=
  threeWorldRepairArena.withSpares fun w b =>
    if w = 2 ∧ b = 1 then ∅ else Finset.univ

/-- Truthfully answered binary question on `Fin 3` separating world `0` from `{1, 2}` while
leaving worlds `1` and `2` indistinguishable. A voluntary-consent protocol requires an explicit
refusal option; if refusal collapses all three worlds into one fiber, the 3-world obstruction
returns. -/
def threeWorldQuestion (w : Fin 3) : Bool :=
  decide (w = 0)

/-- Shared-report `Bool`-observed version of `threeWorldRepairArena` using the truthfully
answered binary question `threeWorldQuestion` (induced by `idReportChannel` at `lam = 0`). -/
def threeWorldReportArena : RepairArena (Fin 3) Bool (Fin 2) (Fin 4) where
  obs := threeWorldQuestion
  eligible := threeWorldRepairArena.eligible

/-- Coerced-report collapse of `threeWorldReportArena`, forcing every world onto the constant
public report `true` (induced by `idReportChannel` at `lam = 1`, and identical in fiber
structure to a refusal collapse pooling all three worlds into one archive symbol). -/
def threeWorldCoercedReportArena : RepairArena (Fin 3) Bool (Fin 2) (Fin 4) where
  obs _ := true
  eligible := threeWorldRepairArena.eligible

/-- Validity of a single-use deterministic slot assignment `f : B → R` in candidate world `w`. -/
def ValidAssignmentIn {W O B R : Type} (A : RepairArena W O B R) (w : W) (f : B → R) : Prop :=
  Function.Injective f ∧ ∀ b, f b ∈ A.eligible w b

instance instDecidableValidAssignmentIn {W O B R : Type} [Fintype B] [DecidableEq B] [DecidableEq R]
    (A : RepairArena W O B R) (w : W) (f : B → R) : Decidable (ValidAssignmentIn A w f) := by
  unfold ValidAssignmentIn Function.Injective
  infer_instance

/-- Failure probability in candidate world `w` of a randomized assignment law `μ` over
`Fin 2 → Fin 4` on `threeWorldRepairArena`. -/
def failProb (μ : FiniteLaw ℝ (Fin 2 → Fin 4)) (w : Fin 3) : ℝ :=
  eventProb μ (fun f => ¬ ValidAssignmentIn threeWorldRepairArena w f)

/-- Canonical assignment placing bearer `0` on reserved slot `3` and bearer `1` on slot `r`. -/
def slotAssign (r : Fin 4) : Fin 2 → Fin 4 :=
  fun b => if b = 0 then 3 else r

private theorem slotAssign_injective : Function.Injective slotAssign := by
  intro r₁ r₂ h
  have h1 := congrFun h 1
  simpa [slotAssign] using h1

private theorem slotAssign_injective_of_ne_three {r : Fin 4} (hr : r ≠ 3) :
    Function.Injective (slotAssign r) := by
  intro a b hab
  fin_cases a <;> fin_cases b
  · rfl
  · exact (hr.symm (by simpa [slotAssign] using hab)).elim
  · exact (hr (by simpa [slotAssign] using hab)).elim
  · rfl

/-- The three-element support `{slotAssign 0, slotAssign 1, slotAssign 2}` of the minimax
uniform randomized policy on `threeWorldRepairArena`. -/
def threeSlotSupport : Finset (Fin 2 → Fin 4) :=
  ({0, 1, 2} : Finset (Fin 4)).map ⟨slotAssign, slotAssign_injective⟩

/-- Uniform randomized policy assigning mass `1 / 3` to each of the three candidate slots
`0, 1, 2` for bearer `1` (with reserved slot `3` for bearer `0`). -/
def uniformThreeSlotLaw : FiniteLaw ℝ (Fin 2 → Fin 4) where
  prob f := if f ∈ threeSlotSupport then (1 / 3 : ℝ) else 0
  nonneg f := by
    by_cases h : f ∈ threeSlotSupport
    · simp only [ite_eq_left h]; norm_num
    · simp only [ite_eq_right h]; exact le_rfl
  sum_one := by
    have hcard : threeSlotSupport.card = 3 := by
      unfold threeSlotSupport
      rw [Finset.card_map]
      decide
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hcard, nsmul_eq_mul]
    norm_num

private theorem commonEligible_threeWorld (b : Fin 2) :
    commonEligible threeWorldRepairArena () b = if b = 0 then {3} else ∅ :=
  (by decide : ∀ x : Fin 2,
    commonEligible threeWorldRepairArena () x = if x = 0 then {3} else ∅) b

private theorem worstFiberDeficiency_threeWorld :
    worstFiberDeficiency threeWorldRepairArena = 1 := by
  have hreach : reachableObs threeWorldRepairArena = {()} := by
    ext o
    cases o
    unfold reachableObs
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, iff_true]
    exact ⟨0, trivial⟩
  have hdef_le : fiberDeficiency threeWorldRepairArena () ≤ 1 := by
    unfold fiberDeficiency
    rw [hallDeficiency_le_iff]
    intro S
    unfold subsetDeficiency
    by_cases h0 : (0 : Fin 2) ∈ S
    · have h3 : (3 : Fin 4) ∈ S.biUnion (commonEligible threeWorldRepairArena ()) :=
        Finset.mem_biUnion.mpr ⟨0, h0, by rw [commonEligible_threeWorld]; simp⟩
      have hpos : 1 ≤ (S.biUnion (commonEligible threeWorldRepairArena ())).card :=
        Finset.one_le_card.mpr ⟨3, h3⟩
      have hle2 : S.card ≤ 2 := (Finset.card_le_univ S).trans_eq (by decide)
      omega
    · have hsub : S ⊆ {1} := by
        intro b hb
        fin_cases b
        · exact (h0 hb).elim
        · exact Finset.mem_singleton_self 1
      have hle1 : S.card ≤ 1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 1)
      omega
  have hdef_ge : 1 ≤ fiberDeficiency threeWorldRepairArena () := by
    have h1 := subsetDeficiency_le_hallDeficiency (commonEligible threeWorldRepairArena ()) {1}
    have hempty : ({1} : Finset (Fin 2)).biUnion (commonEligible threeWorldRepairArena ()) = ∅ := by
      rw [Finset.singleton_biUnion, commonEligible_threeWorld]
      decide
    have hval : subsetDeficiency (commonEligible threeWorldRepairArena ()) {1} = 1 := by
      unfold subsetDeficiency
      rw [hempty, Finset.card_singleton, Finset.card_empty]
    unfold fiberDeficiency
    rw [← hval]
    exact h1
  unfold worstFiberDeficiency
  rw [hreach, Finset.sup_singleton]
  exact le_antisymm hdef_le hdef_ge

private theorem commonEligible_competeTwoWorld (b : Fin 2) :
    commonEligible competeTwoWorldArena () b = {0} :=
  (by decide : ∀ x : Fin 2, commonEligible competeTwoWorldArena () x = {0}) b

private theorem worstFiberDeficiency_competeTwoWorld :
    worstFiberDeficiency competeTwoWorldArena = 1 := by
  have hreach : reachableObs competeTwoWorldArena = {()} := by
    ext o
    cases o
    unfold reachableObs
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, iff_true]
    exact ⟨false, trivial⟩
  have hdef_le : fiberDeficiency competeTwoWorldArena () ≤ 1 := by
    unfold fiberDeficiency
    rw [hallDeficiency_le_iff]
    intro S
    unfold subsetDeficiency
    rcases S.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
    · exact Nat.zero_le _
    · have h0 : (0 : Fin 2) ∈ S.biUnion (commonEligible competeTwoWorldArena ()) :=
        Finset.mem_biUnion.mpr ⟨b₀, hb₀, by rw [commonEligible_competeTwoWorld]; exact Finset.mem_singleton_self 0⟩
      have hpos : 1 ≤ (S.biUnion (commonEligible competeTwoWorldArena ())).card :=
        Finset.one_le_card.mpr ⟨0, h0⟩
      have hle2 : S.card ≤ 2 := (Finset.card_le_univ S).trans_eq (by decide)
      omega
  have hdef_ge : 1 ≤ fiberDeficiency competeTwoWorldArena () := by
    have h1 := subsetDeficiency_le_hallDeficiency (commonEligible competeTwoWorldArena ()) Finset.univ
    have hbi : (Finset.univ : Finset (Fin 2)).biUnion (commonEligible competeTwoWorldArena ()) = {0} := by
      ext r
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨b, _, hb⟩
        rw [commonEligible_competeTwoWorld b] at hb
        exact hb
      · intro hr
        refine ⟨0, Finset.mem_univ 0, ?_⟩
        rw [commonEligible_competeTwoWorld]
        exact hr
    have hval : subsetDeficiency (commonEligible competeTwoWorldArena ()) Finset.univ = 1 := by
      unfold subsetDeficiency
      rw [hbi, Finset.card_singleton]
      decide
    unfold fiberDeficiency
    rw [hval] at h1
    exact h1
  unfold worstFiberDeficiency
  rw [hreach, Finset.sup_singleton]
  exact le_antisymm hdef_le hdef_ge

/-- **Order-of-Operations Trap and Uncleared-Spare Counterexamples:**
1. On `swapTwoWorldArena`, every individual world admits a valid repair and the intersection
   of pooled world neighborhoods for `S = Finset.univ` has cardinality `2 = S.card`, yet
   intersecting per bearer before pooling yields `S.biUnion (commonEligible) = ∅`, forcing
   `¬ PublicRepairPolicyExists swapTwoWorldArena` and `worstFiberDeficiency = 2`.
2. On `competeTwoWorldArena`, the pooled-first Hall inequality holds for EVERY subset
   `S : Finset (Fin 2)` (including singletons) and every individual bearer has a safe
   world-invariant slot (`{0}`), yet the two bearers compete for that single common slot
   (`S.biUnion (commonEligible) = {0}` of size `1 < 2`), forcing `worstFiberDeficiency = 1`
   and `¬ PublicRepairPolicyExists competeTwoWorldArena`.
3. On `threeWorldUnclearedSpare`, `worstFiberDeficiency threeWorldRepairArena = 1` and the
   added single spare is cleared iff `¬ (w = 2 ∧ b = 1)`, yet that single missing clearance
   prevents robust repair, whereas `1` genuinely common spare restores feasibility via
   `combined_repair_feasible_iff_hall_sum`. -/
theorem order_of_operations_and_uncleared_spare_counterexamples :
    (∀ w : Bool, HallFeasible (swapTwoWorldArena.eligible w)) ∧
    (Finset.univ.filter fun r : Fin 2 =>
      ∀ w : Bool, r ∈ (Finset.univ : Finset (Fin 2)).biUnion (swapTwoWorldArena.eligible w)).card = 2 ∧
    ((Finset.univ : Finset (Fin 2)).biUnion (commonEligible swapTwoWorldArena ())).card = 0 ∧
    ¬ PublicRepairPolicyExists swapTwoWorldArena ∧
    worstFiberDeficiency swapTwoWorldArena = 2 ∧
    (∀ S : Finset (Fin 2),
      S.card ≤ (Finset.univ.filter fun r : Fin 2 =>
        ∀ w : Bool, r ∈ S.biUnion (competeTwoWorldArena.eligible w)).card) ∧
    (∀ b : Fin 2, commonEligible competeTwoWorldArena () b = {0}) ∧
    ((Finset.univ : Finset (Fin 2)).biUnion (commonEligible competeTwoWorldArena ())).card = 1 ∧
    ¬ PublicRepairPolicyExists competeTwoWorldArena ∧
    worstFiberDeficiency competeTwoWorldArena = 1 ∧
    worstFiberDeficiency threeWorldRepairArena = 1 ∧
    (∀ w : Fin 3, ∀ b : Fin 2,
      Sum.inr (0 : Fin 1) ∈ threeWorldUnclearedSpare.eligible w b ↔ ¬ (w = 2 ∧ b = 1)) ∧
    ¬ PublicRepairPolicyExists threeWorldUnclearedSpare ∧
    PublicRepairPolicyExists (threeWorldRepairArena.withCommonSpares 1) := by
  have hswap_world : ∀ w : Bool, HallFeasible (swapTwoWorldArena.eligible w) := by
    intro w
    cases w with
    | false =>
      refine ⟨id, Function.injective_id, fun b => ?_⟩
      fin_cases b <;> simp [swapTwoWorldArena]
    | true =>
      refine ⟨fun b => if b = 0 then 1 else 0, ?_, fun b => ?_⟩
      · intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all
      · fin_cases b <;> simp [swapTwoWorldArena]
  have hswap_common_empty : ∀ b : Fin 2, commonEligible swapTwoWorldArena () b = ∅ := by
    intro b
    ext r
    unfold commonEligible
    fin_cases b <;> fin_cases r <;> simp [swapTwoWorldArena]
  have hswap_pool_inter : (Finset.univ.filter fun r : Fin 2 =>
      ∀ w : Bool, r ∈ (Finset.univ : Finset (Fin 2)).biUnion (swapTwoWorldArena.eligible w)).card = 2 := by
    have heq : (Finset.univ.filter fun r : Fin 2 =>
        ∀ w : Bool, r ∈ (Finset.univ : Finset (Fin 2)).biUnion (swapTwoWorldArena.eligible w)) =
        Finset.univ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Finset.mem_biUnion]
      intro w
      cases w with
      | false =>
        fin_cases r
        · exact ⟨0, by simp [swapTwoWorldArena]⟩
        · exact ⟨1, by simp [swapTwoWorldArena]⟩
      | true =>
        fin_cases r
        · exact ⟨1, by simp [swapTwoWorldArena]⟩
        · exact ⟨0, by simp [swapTwoWorldArena]⟩
    rw [heq]
    decide
  have hswap_biUnion : ((Finset.univ : Finset (Fin 2)).biUnion (commonEligible swapTwoWorldArena ())).card = 0 := by
    have hemp : (Finset.univ : Finset (Fin 2)).biUnion (commonEligible swapTwoWorldArena ()) = ∅ := by
      ext r
      rw [Finset.mem_biUnion]
      refine ⟨fun ⟨b, _, hb⟩ => ?_, fun h => (Finset.notMem_empty r h).elim⟩
      rw [hswap_common_empty b] at hb
      exact hb
    rw [hemp, Finset.card_empty]
  have hswap_not_feas : ¬ HallFeasible (commonEligible swapTwoWorldArena ()) :=
    not_hallFeasible_of_empty_subset (s := Finset.univ) ⟨0, Finset.mem_univ 0⟩
      (fun b _ => hswap_common_empty b)
  have hswap_not_pol : ¬ PublicRepairPolicyExists swapTwoWorldArena := by
    intro hpol
    have hHall := (robust_public_repair_iff_fiber_hall swapTwoWorldArena).1.mp hpol () ⟨false, rfl⟩
    exact hswap_not_feas ((hallFeasible_iff_hall _).mpr hHall)
  have hswap_def : worstFiberDeficiency swapTwoWorldArena = 2 := by
    have hreach : reachableObs swapTwoWorldArena = {()} := by
      ext o
      cases o
      unfold reachableObs
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, iff_true]
      exact ⟨false, trivial⟩
    have hle : fiberDeficiency swapTwoWorldArena () ≤ 2 := by
      unfold fiberDeficiency
      rw [hallDeficiency_le_iff]
      intro S
      unfold subsetDeficiency
      have hcard : S.card ≤ 2 := (Finset.card_le_univ S).trans_eq (by decide)
      omega
    have hge : 2 ≤ fiberDeficiency swapTwoWorldArena () := by
      have h := subsetDeficiency_le_hallDeficiency (commonEligible swapTwoWorldArena ()) Finset.univ
      have hval : subsetDeficiency (commonEligible swapTwoWorldArena ()) Finset.univ = 2 := by
        unfold subsetDeficiency
        rw [hswap_biUnion]
        decide
      unfold fiberDeficiency
      rw [hval] at h
      exact h
    unfold worstFiberDeficiency
    rw [hreach, Finset.sup_singleton]
    exact le_antisymm hle hge
  have hcomp_pooled_all : ∀ S : Finset (Fin 2),
      S.card ≤ (Finset.univ.filter fun r : Fin 2 =>
        ∀ w : Bool, r ∈ S.biUnion (competeTwoWorldArena.eligible w)).card := by
    decide
  have hcomp_biUnion : ((Finset.univ : Finset (Fin 2)).biUnion (commonEligible competeTwoWorldArena ())).card = 1 := by
    have hbi : (Finset.univ : Finset (Fin 2)).biUnion (commonEligible competeTwoWorldArena ()) = {0} := by
      ext r
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨b, _, hb⟩
        rw [commonEligible_competeTwoWorld b] at hb
        exact hb
      · intro hr
        refine ⟨0, Finset.mem_univ 0, ?_⟩
        rw [commonEligible_competeTwoWorld]
        exact hr
    rw [hbi, Finset.card_singleton]
  have hcomp_not_pol : ¬ PublicRepairPolicyExists competeTwoWorldArena := by
    intro hpol
    have h0 := (robust_public_repair_iff_fiber_hall competeTwoWorldArena).2.2.mp hpol
    rw [worstFiberDeficiency_competeTwoWorld] at h0
    exact Nat.one_ne_zero h0
  have huncleared_iff : ∀ w : Fin 3, ∀ b : Fin 2,
      Sum.inr (0 : Fin 1) ∈ threeWorldUnclearedSpare.eligible w b ↔ ¬ (w = 2 ∧ b = 1) := by
    intro w b
    unfold threeWorldUnclearedSpare RepairArena.withSpares disjointUnionEligible
    rw [Finset.inr_mem_disjSum]
    change (0 : Fin 1) ∈ (if w = 2 ∧ b = 1 then ∅ else Finset.univ) ↔ ¬ (w = 2 ∧ b = 1)
    by_cases h : w = 2 ∧ b = 1
    · rw [ite_eq_left h]
      simp [h]
    · rw [ite_eq_right h]
      simp [h]
  have huncleared_not_pol : ¬ PublicRepairPolicyExists threeWorldUnclearedSpare := by
    intro hpol
    have hHall := (robust_public_repair_iff_fiber_hall threeWorldUnclearedSpare).1.mp hpol () ⟨0, rfl⟩
    have hFeas : HallFeasible (commonEligible threeWorldUnclearedSpare ()) :=
      (hallFeasible_iff_hall _).mpr hHall
    have hemp1 : commonEligible threeWorldUnclearedSpare () 1 = ∅ := by
      unfold threeWorldUnclearedSpare
      rw [commonEligible_withSpares]
      ext x
      unfold disjointUnionEligible
      cases x with
      | inl r =>
        rw [Finset.inl_mem_disjSum, commonEligible_threeWorld]
        simp
      | inr j =>
        rw [Finset.inr_mem_disjSum]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_forall]
        exact ⟨2, trivial, by simp⟩
    exact not_hallFeasible_of_empty_subset (s := {1}) (Finset.singleton_nonempty 1)
      (fun b hb => by rw [Finset.mem_singleton.mp hb]; exact hemp1) hFeas
  have hcommon_ok : PublicRepairPolicyExists (threeWorldRepairArena.withCommonSpares 1) := by
    have hcomb : HallFeasible (combinedElig (commonEligible threeWorldRepairArena ())
        (fun _ : Fin 2 => (Finset.univ : Finset (Fin 1)))) := by
      apply (combined_repair_feasible_iff_hall_sum _ _).mpr
      intro S
      rcases S.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
      · exact Nat.zero_le _
      · have huniv : S.biUnion (fun _ : Fin 2 => (Finset.univ : Finset (Fin 1))) = Finset.univ := by
          ext j
          simp only [Finset.mem_biUnion, Finset.mem_univ, and_true, iff_true]
          exact ⟨b₀, hb₀⟩
        rw [huniv, Finset.card_univ, Fintype.card_fin]
        have hs : subsetDeficiency (commonEligible threeWorldRepairArena ()) S ≤ 1 := by
          have h1 := subsetDeficiency_le_hallDeficiency (commonEligible threeWorldRepairArena ()) S
          have hw := worstFiberDeficiency_threeWorld
          have hle : fiberDeficiency threeWorldRepairArena () ≤ 1 := by
            rw [← hw]
            exact Finset.le_sup (f := fiberDeficiency threeWorldRepairArena)
              ((mem_reachableObs_iff threeWorldRepairArena ()).mpr ⟨0, rfl⟩)
          exact h1.trans hle
        unfold subsetDeficiency at hs
        omega
    obtain ⟨f, hf_inj, hf_mem⟩ := hcomb
    refine ⟨⟨fun _ => f, fun _ => hf_inj, fun w b => ?_⟩⟩
    have hm := hf_mem b
    unfold combinedElig at hm
    rcases Finset.mem_union.mp hm with hL | hR
    · obtain ⟨r, hr, hfr⟩ := Finset.mem_map.mp hL
      rw [← hfr]
      exact Finset.inl_mem_disjSum.mpr
        ((mem_commonEligible_iff threeWorldRepairArena () b r).mp hr w rfl)
    · obtain ⟨j, hj, hfj⟩ := Finset.mem_map.mp hR
      rw [← hfj]
      exact Finset.inr_mem_disjSum.mpr hj
  exact ⟨hswap_world, hswap_pool_inter, hswap_biUnion, hswap_not_pol, hswap_def,
    hcomp_pooled_all, commonEligible_competeTwoWorld, hcomp_biUnion, hcomp_not_pol,
    worstFiberDeficiency_competeTwoWorld, worstFiberDeficiency_threeWorld,
    huncleared_iff, huncleared_not_pol, hcommon_ok⟩

/-- **Sharp 3-World, 2-Bearer Witness and Unresolved-Hinge Redress Theorem:**
on `threeWorldRepairArena`:
1. Every individual world satisfies Hall feasibility and Hall's condition.
2. Every pair of worlds admits a deterministic common repair policy.
3. All three worlds together admit zero deterministic public repair policy, with
   `worstFiberDeficiency = 1`.
4. Every randomized public assignment `μ : FiniteLaw ℝ (Fin 2 → Fin 4)` fails in at least one
   world with probability at least `1 / 3`, and `uniformThreeSlotLaw` attains exact failure
   probability `1 / 3` in every world.
5. Adding `1` genuinely common spare slot restores certain deterministic repair.
6. Refining the archive by `1` truthfully answered binary question `threeWorldQuestion`
   restores certain deterministic repair (`threeWorldRepairArena.refineObs threeWorldQuestion`
   and `threeWorldReportArena`, induced by the deterministic identity report channel
   `idReportChannel` at `lam = 0`) while leaving worlds `1` and `2` indistinguishable to every
   archive readout (`no_readout_of_fiber_split`). Coercing the report to a constant
   (`threeWorldCoercedReportArena`, induced by `idReportChannel` at `lam = 1`, or a refusal
   collapse pooling all three worlds into one fiber) restores the Hall obstruction. By contrast,
   on channels with positive `true` probability in both rows (such as `informativeChannel`,
   proved below, or the `1 / 4` false-positive confession channel from
   `MoralPerfectionNonCoerciveLoveAndTheodicy`), report `true` has
   strictly positive probability under every input bit. -/
theorem three_world_sharp_witness_and_unresolved_hinge_redress :
    (∀ w : Fin 3, HallFeasible (threeWorldRepairArena.eligible w) ∧
      HallCondition (threeWorldRepairArena.eligible w)) ∧
    (∀ w₁ w₂ : Fin 3, PublicRepairPolicyExists (threeWorldRepairArena.onPair w₁ w₂)) ∧
    (¬ PublicRepairPolicyExists threeWorldRepairArena ∧
      worstFiberDeficiency threeWorldRepairArena = 1) ∧
    (∀ μ : FiniteLaw ℝ (Fin 2 → Fin 4),
      (∀ w : Fin 3, 0 ≤ failProb μ w) ∧ ∃ w : Fin 3, (1 / 3 : ℝ) ≤ failProb μ w) ∧
    (∀ w : Fin 3, failProb uniformThreeSlotLaw w = 1 / 3) ∧
    PublicRepairPolicyExists (threeWorldRepairArena.withCommonSpares 1) ∧
    (PublicRepairPolicyExists (threeWorldRepairArena.refineObs threeWorldQuestion) ∧
      PublicRepairPolicyExists threeWorldReportArena ∧
      (∀ w : Fin 3, ∀ y : Bool,
        coercedKernel idReportChannel.free idReportChannel.overrideLaw 0
          (threeWorldQuestion w) y = 1 ↔ y = threeWorldReportArena.obs w) ∧
      (∀ w : Fin 3, ∀ y : Bool,
        coercedKernel idReportChannel.free idReportChannel.overrideLaw 1
          (threeWorldQuestion w) y = 1 ↔ y = threeWorldCoercedReportArena.obs w) ∧
      (∀ b : Bool, 0 < informativeChannel.free b true) ∧
      (threeWorldRepairArena.refineObs threeWorldQuestion).obs 1 =
        (threeWorldRepairArena.refineObs threeWorldQuestion).obs 2 ∧
      (¬ ∃ read : Unit × Bool → Prop,
        ∀ w : Fin 3, read ((threeWorldRepairArena.refineObs threeWorldQuestion).obs w) ↔ w = 1) ∧
      ¬ PublicRepairPolicyExists threeWorldCoercedReportArena) := by
  have h1 : ∀ w : Fin 3, HallFeasible (threeWorldRepairArena.eligible w) ∧
      HallCondition (threeWorldRepairArena.eligible w) := by
    intro w
    have hfeas : HallFeasible (threeWorldRepairArena.eligible w) := by
      fin_cases w
      · exact ⟨slotAssign 1, slotAssign_injective_of_ne_three (by decide),
          fun b => by fin_cases b <;> decide⟩
      · exact ⟨slotAssign 0, slotAssign_injective_of_ne_three (by decide),
          fun b => by fin_cases b <;> decide⟩
      · exact ⟨slotAssign 0, slotAssign_injective_of_ne_three (by decide),
          fun b => by fin_cases b <;> decide⟩
    exact ⟨hfeas, (hallFeasible_iff_hall _).mp hfeas⟩
  have h2 : ∀ w₁ w₂ : Fin 3, PublicRepairPolicyExists (threeWorldRepairArena.onPair w₁ w₂) := by
    intro w₁ w₂
    have hex : ∃ r : Fin 4, r ≠ 3 ∧ r.val ≠ w₁.val ∧ r.val ≠ w₂.val ∧
        r ∈ ({0, 1, 2} : Finset (Fin 4)) := by
      fin_cases w₁ <;> fin_cases w₂
      · exact ⟨1, by decide, by decide, by decide, by decide⟩
      · exact ⟨2, by decide, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide, by decide⟩
      · exact ⟨2, by decide, by decide, by decide, by decide⟩
      · exact ⟨0, by decide, by decide, by decide, by decide⟩
      · exact ⟨0, by decide, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide, by decide⟩
      · exact ⟨0, by decide, by decide, by decide, by decide⟩
      · exact ⟨0, by decide, by decide, by decide, by decide⟩
    obtain ⟨r, hr3, hr1, hr2, hrmem⟩ := hex
    refine ⟨⟨fun _ => slotAssign r, fun _ => slotAssign_injective_of_ne_three hr3,
      fun bWho bearer => ?_⟩⟩
    cases bWho <;> fin_cases bearer
    · simp [RepairArena.onPair, threeWorldRepairArena, slotAssign]
    · simp [RepairArena.onPair, threeWorldRepairArena, slotAssign, hrmem, hr2]
    · simp [RepairArena.onPair, threeWorldRepairArena, slotAssign]
    · simp [RepairArena.onPair, threeWorldRepairArena, slotAssign, hrmem, hr1]
  have h4 : ∀ μ : FiniteLaw ℝ (Fin 2 → Fin 4),
      (∀ w : Fin 3, 0 ≤ failProb μ w) ∧ ∃ w : Fin 3, (1 / 3 : ℝ) ≤ failProb μ w := by
    intro μ
    refine ⟨fun w => eventProb_nonneg μ _, ?_⟩
    have hfail_ge_one : ∀ f : Fin 2 → Fin 4,
        (1 : ℝ) ≤ ∑ w : Fin 3, if ¬ ValidAssignmentIn threeWorldRepairArena w f then (1 : ℝ) else 0 := by
      intro f
      have hbad : ∃ w : Fin 3, ¬ ValidAssignmentIn threeWorldRepairArena w f := by
        have hcases : f 1 = 0 ∨ f 1 = 1 ∨ f 1 = 2 ∨ f 1 = 3 := by
          generalize f 1 = r
          fin_cases r <;> simp
        rcases hcases with h | h | h | h
        · exact ⟨0, fun hv => by
            have hm := hv.2 1
            simp [threeWorldRepairArena, h] at hm⟩
        · exact ⟨1, fun hv => by
            have hm := hv.2 1
            simp [threeWorldRepairArena, h] at hm⟩
        · exact ⟨2, fun hv => by
            have hm := hv.2 1
            simp [threeWorldRepairArena, h] at hm⟩
        · exact ⟨0, fun hv => by
            have hm := hv.2 1
            simp [threeWorldRepairArena, h] at hm⟩
      obtain ⟨w₀, hw₀⟩ := hbad
      have hle := Finset.single_le_sum
        (f := fun w : Fin 3 => if ¬ ValidAssignmentIn threeWorldRepairArena w f then (1 : ℝ) else 0)
        (fun w _ => by
          by_cases h : ¬ ValidAssignmentIn threeWorldRepairArena w f
          · rw [ite_eq_left h]; norm_num
          · rw [ite_eq_right h])
        (Finset.mem_univ w₀)
      simpa [hw₀] using hle
    have hsum_ge_one : (1 : ℝ) ≤ ∑ w : Fin 3, failProb μ w := by
      calc
        (1 : ℝ) = ∑ f : Fin 2 → Fin 4, μ.prob f * 1 := by simp [μ.sum_one]
        _ ≤ ∑ f : Fin 2 → Fin 4, μ.prob f *
            (∑ w : Fin 3, if ¬ ValidAssignmentIn threeWorldRepairArena w f then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro f _
          exact mul_le_mul_of_nonneg_left (hfail_ge_one f) (μ.nonneg f)
        _ = ∑ f : Fin 2 → Fin 4, ∑ w : Fin 3,
            if ¬ ValidAssignmentIn threeWorldRepairArena w f then μ.prob f else 0 := by
          apply Finset.sum_congr rfl
          intro f _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro w _
          by_cases h : ¬ ValidAssignmentIn threeWorldRepairArena w f
          · rw [ite_eq_left h, ite_eq_left h]; ring
          · rw [ite_eq_right h, ite_eq_right h]; ring
        _ = ∑ w : Fin 3, failProb μ w := by
          rw [Finset.sum_comm]
          rfl
    by_contra hlt
    push Not at hlt
    have hsum_lt : ∑ w : Fin 3, failProb μ w < 1 := by
      rw [Fin.sum_univ_three]
      linarith [hlt 0, hlt 1, hlt 2]
    linarith
  have h5 : ∀ w : Fin 3, failProb uniformThreeSlotLaw w = 1 / 3 := by
    intro w
    unfold failProb eventProb
    have hrewrite :
        (∑ f : Fin 2 → Fin 4,
          if ¬ ValidAssignmentIn threeWorldRepairArena w f then uniformThreeSlotLaw.prob f else 0) =
        ∑ f ∈ threeSlotSupport,
          if ¬ ValidAssignmentIn threeWorldRepairArena w f then (1 / 3 : ℝ) else 0 := by
      rw [← Finset.sum_filter]
      have h1 : ∑ f : Fin 2 → Fin 4,
          (if ¬ ValidAssignmentIn threeWorldRepairArena w f then uniformThreeSlotLaw.prob f else 0) =
          ∑ f ∈ threeSlotSupport,
            if ¬ ValidAssignmentIn threeWorldRepairArena w f then (1 / 3 : ℝ) else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ threeSlotSupport)]
        · apply Finset.sum_congr rfl
          intro f hf
          simp [uniformThreeSlotLaw, hf]
        · intro f _ hf
          simp [uniformThreeSlotLaw, hf]
      rw [Finset.sum_filter]
      exact h1
    rw [hrewrite, threeSlotSupport, Finset.sum_map]
    have hvalid_iff : ∀ r : Fin 4, r ∈ ({0, 1, 2} : Finset (Fin 4)) →
        (ValidAssignmentIn threeWorldRepairArena w (slotAssign r) ↔ r.val ≠ w.val) := by
      intro r hr
      have hr3 : r ≠ 3 := by
        fin_cases r <;> simp at hr ⊢
      constructor
      · intro hv
        have hm := hv.2 1
        simp only [threeWorldRepairArena, slotAssign, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
          ite_false, Finset.mem_filter] at hm
        exact hm.2
      · intro hne
        refine ⟨slotAssign_injective_of_ne_three hr3, fun b => ?_⟩
        fin_cases b
        · simp [threeWorldRepairArena, slotAssign]
        · simp [threeWorldRepairArena, slotAssign, hr, hne]
    have hsum3 : (∑ r ∈ ({0, 1, 2} : Finset (Fin 4)),
        if ¬ ValidAssignmentIn threeWorldRepairArena w (slotAssign r) then (1 / 3 : ℝ) else 0) =
        ∑ r ∈ ({0, 1, 2} : Finset (Fin 4)), if r.val = w.val then (1 / 3 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      have hiff := hvalid_iff r hr
      by_cases heq : r.val = w.val
      · have hnv : ¬ ValidAssignmentIn threeWorldRepairArena w (slotAssign r) :=
          fun hv => (hiff.mp hv) heq
        simp [heq, hnv]
      · have hv : ValidAssignmentIn threeWorldRepairArena w (slotAssign r) :=
          hiff.mpr heq
        simp [heq, hv]
    change (∑ r ∈ ({0, 1, 2} : Finset (Fin 4)),
        if ¬ ValidAssignmentIn threeWorldRepairArena w (slotAssign r) then (1 / 3 : ℝ) else 0) = 1 / 3
    rw [hsum3]
    fin_cases w <;> simp
  have href_pol : PublicRepairPolicyExists (threeWorldRepairArena.refineObs threeWorldQuestion) := by
    refine ⟨⟨fun o => if o.2 then slotAssign 1 else slotAssign 0, ?_, ?_⟩⟩
    · intro o
      cases hq : o.2
      · simpa only [hq, Bool.false_eq_true, ite_false] using slotAssign_injective_of_ne_three (r := 0) (by decide)
      · simpa only [hq, ite_true] using slotAssign_injective_of_ne_three (r := 1) (by decide)
    · intro w b
      fin_cases w <;> fin_cases b <;> decide
  have hrep_pol : PublicRepairPolicyExists threeWorldReportArena := by
    refine ⟨⟨fun o => if o then slotAssign 1 else slotAssign 0, ?_, ?_⟩⟩
    · intro o
      cases o
      · exact slotAssign_injective_of_ne_three (r := 0) (by decide)
      · exact slotAssign_injective_of_ne_three (r := 1) (by decide)
    · intro w b
      fin_cases w <;> fin_cases b <;> decide
  have hid_free : ∀ w : Fin 3, ∀ y : Bool,
      coercedKernel idReportChannel.free idReportChannel.overrideLaw 0
        (threeWorldQuestion w) y = 1 ↔ y = threeWorldReportArena.obs w := by
    intro w y
    change (1 - 0 : ℝ) * (if y = threeWorldQuestion w then 1 else 0) +
      0 * (if y = true then 1 else 0) = 1 ↔ y = threeWorldQuestion w
    by_cases h : y = threeWorldQuestion w
    · rw [ite_eq_left h]; norm_num [h]
    · rw [ite_eq_right h]; norm_num [h]
  have hid_coerced : ∀ w : Fin 3, ∀ y : Bool,
      coercedKernel idReportChannel.free idReportChannel.overrideLaw 1
        (threeWorldQuestion w) y = 1 ↔ y = threeWorldCoercedReportArena.obs w := by
    intro w y
    change (1 - 1 : ℝ) * (if y = threeWorldQuestion w then 1 else 0) +
      1 * (if y = true then 1 else 0) = 1 ↔ y = true
    cases y <;> norm_num
  have hnoisy_true : ∀ b : Bool, 0 < informativeChannel.free b true := by
    intro b
    cases b
    · change (0 : ℝ) < 1 / 4; norm_num
    · change (0 : ℝ) < 3 / 4; norm_num
  have hindist : (threeWorldRepairArena.refineObs threeWorldQuestion).obs 1 =
      (threeWorldRepairArena.refineObs threeWorldQuestion).obs 2 := rfl
  have hno_read : ¬ ∃ read : Unit × Bool → Prop,
      ∀ w : Fin 3, read ((threeWorldRepairArena.refineObs threeWorldQuestion).obs w) ↔ w = 1 :=
    no_readout_of_fiber_split
      (observe := (threeWorldRepairArena.refineObs threeWorldQuestion).obs)
      (P := fun w : Fin 3 => w = 1) hindist rfl (by decide)
  have h3 : ¬ PublicRepairPolicyExists threeWorldRepairArena ∧
      worstFiberDeficiency threeWorldRepairArena = 1 := by
    refine ⟨?_, worstFiberDeficiency_threeWorld⟩
    intro hpol
    have h0 := (robust_public_repair_iff_fiber_hall threeWorldRepairArena).2.2.mp hpol
    rw [worstFiberDeficiency_threeWorld] at h0
    exact Nat.one_ne_zero h0
  have h6 : PublicRepairPolicyExists (threeWorldRepairArena.withCommonSpares 1) :=
    (common_spares_suffice_iff_worst_fiber_deficiency threeWorldRepairArena 1).1.mpr
      (by rw [worstFiberDeficiency_threeWorld])
  have hcoerced_fail : ¬ PublicRepairPolicyExists threeWorldCoercedReportArena := by
    rintro ⟨π⟩
    exact h3.1 ⟨⟨fun _ => π.assign true, fun _ => π.injective true, fun w b => π.valid w b⟩⟩
  exact ⟨h1, h2, h3, h4, h5, h6, href_pol, hrep_pol, hid_free, hid_coerced, hnoisy_true,
    hindist, hno_read, hcoerced_fail⟩

/-! ## Part III: Transfer Atlas, Monomorphic Master, Constructive Witness, and Audit Gate -/

/-- Six verified direct-pruned cross-layer transfers spanning all four `TransferKind` modes. -/
def wave14RecognitionRedressTransfers : List ConstraintTransfer :=
  [ ConstraintTransfer.ofNames "XFER.W14RBR.INFO" .informationalQuantumSubstrate .r8_moralObligation
      ``mutualInformation_eq_zero_iff ``recognition_zero_info_iff .forbids
      ["Extracting voluntary recognition information from identical or fully coerced rows"]
      "Zero mutual information holds iff both channel rows agree everywhere iff TV = 0."
      "The bearer's uncoerced internal motive beyond the observable report channel."
      "Any finite binary-input channel under a nondegenerate prior p in (0, 1)."
  , ConstraintTransfer.ofNames "XFER.W14RBR.PRICE" .informationalQuantumSubstrate .r6_organismicGoal
      ``optimalChannelBayesRisk_eq_tv_floor_of_balanced
      ``recognition_bayes_advantage_and_self_defeating_tyranny .prices
      ["Zero gross recognition loss under positive coercive override (lam > 0) when a > 0 and d > 0"]
      "Partial override rate lam incurs gross Bayes recognition loss lam * a * d / 2 (vanishing if d = 0); net total payoff strictly drops iff c < lam * a * d / 2, ties at break-even c = lam * a * d / 2, and rises when c > lam * a * d / 2."
      "Whether the ruler values recognition (a > 0 vs. a = 0) and whether non-recognition payoff c offsets or exceeds the gross recognition loss lam * a * d / 2."
      "Fair-prior finite recognition channel with linear recognition weight a and extra payoff c."
  , ConstraintTransfer.ofNames "XFER.W14RBR.TYRANT" .r6_organismicGoal .r8_moralObligation
      ``tyrannical_creator_destroys_truth_consent_and_endorsement
      ``wave13_covenant_vs_tyrant_recognition_channel_coupling .forbids
      ["Preserving mutual information or fair-prior recognition payoff (a > 0, c = 0) under Wave 13 tyrantPolicy"]
      "Under a fair prior (1 / 2, 1 / 2) and recognition-only stakes (a > 0, c = 0), Wave 13 covenantPolicy and tyrantPolicy match the exact lam = 0 and lam = 1 channel endpoints (distinct from Wave 13's raw pool prior 5 / 7)."
      "Which concrete uncoerced response each individual bearer selects."
      "The Wave 13 synthetic confession pool evaluated under fair prior (1 / 2, 1 / 2) and a > 0, c = 0 for covenantPolicy vs. tyrantPolicy."
  , ConstraintTransfer.ofNames "XFER.W14RBR.HALL" .r4_regulatoryTarget .r8_moralObligation
      ``hallFeasible_iff_hall ``robust_public_repair_iff_fiber_hall .shapes
      ["Inferring robust public repair feasibility from world-by-world Hall checks alone"]
      "Robust observation-based repair exists iff every reachable fiber satisfies Hall on intersected eligibility."
      "Which hidden candidate world inside a reachable archive fiber is actual."
      "Finite repair arenas with single-use slots and at least one candidate world ([Nonempty W])."
  , ConstraintTransfer.ofNames "XFER.W14RBR.RESERVE" .r4_regulatoryTarget .r8_moralObligation
      ``disjoint_union_eligible ``common_spares_suffice_iff_worst_fiber_deficiency .prices
      ["Restoring certain redress with fewer than worstFiberDeficiency total spare slots"]
      "D = worstFiberDeficiency A is the minimum size of a universally cleared spare pool, and every successful extension (even restricted, such as a single spare cleared solely for bearer 1 in threeWorldRepairArena) must add at least D slots in total."
      "How the institution provisions or verifies clearance for those spare slots."
      "Finite repair arenas with at least one candidate world ([Nonempty W]) augmented with disjoint single-use spare pools."
  , ConstraintTransfer.ofNames "XFER.W14RBR.HINGE" .layer0Ground .r9_ultimateTelos
      ``no_readout_of_fiber_split ``three_world_sharp_witness_and_unresolved_hinge_redress .leavesOpen
      ["Claiming a valid deterministic public slot assignment requires every hidden world predicate to be readable from the archive"]
      "One truthfully answered binary question restores deterministic repair while leaving the world predicate w = 1 unreadable from the archive; voluntary consent adds a refusal option, and a refusal collapse of all three worlds restores the 3-world obstruction."
      "Which of worlds 1 and 2 is actual, and whether a bearer answers rather than refuses."
      "Sharp 3-world, 2-bearer arena with randomized failure floor 1 / 3 and deterministic report channel idReportChannel." ]

/-- Catalog certification for the six cross-layer recognition and redress transfers. -/
theorem wave14_recognition_and_redress_catalog_verified :
    ConstraintTransfer.CatalogOk "XFER.W14RBR." 6 wave14RecognitionRedressTransfers :=
  ConstraintTransfer.catalogOk_of_bool (by decide +kernel)

/-- Bundled proposition covering every public theorem of this voluntary recognition and
robust bearer redress module. -/
def Wave14RecognitionAndRedressResults : Prop :=
  (∀ {Y : Type} [Fintype Y] (C : RecognitionChannel Y),
    (∀ b y, 0 ≤ C.free b y) ∧ (∀ b, ∑ y, C.free b y = 1) ∧
    (∀ y, 0 ≤ C.overrideLaw y) ∧ (∑ y, C.overrideLaw y = 1) ∧
    0 ≤ C.lam ∧ C.lam ≤ 1 ∧ 0 < C.prior ∧ C.prior < 1) ∧
  (∀ {W O B R : Type} (A : RepairArena W O B R) (π : PublicRepairPolicy A),
    (∀ o, Function.Injective (π.assign o)) ∧
    ∀ w b, π.assign (A.obs w) b ∈ A.eligible w b) ∧
  type_of% @coercedKernel_tv_exact ∧
  type_of% @full_coercion_collapses_tv_and_mi ∧
  type_of% @recognition_zero_info_iff ∧
  type_of% @recognition_bayes_advantage_and_self_defeating_tyranny ∧
  type_of% recognition_non_smuggling_counterexamples ∧
  type_of% wave13_covenant_vs_tyrant_recognition_channel_coupling ∧
  type_of% @robust_public_repair_iff_fiber_hall ∧
  type_of% @common_spares_suffice_iff_worst_fiber_deficiency ∧
  type_of% order_of_operations_and_uncleared_spare_counterexamples ∧
  type_of% three_world_sharp_witness_and_unresolved_hinge_redress ∧
  type_of% wave14_recognition_and_redress_catalog_verified

/-- Universe-monomorphic master theorem uniting all voluntary recognition, partial coercion
pricing, covenant-vs-tyrant confession coupling, fiber-uniform Hall redress, reserve capacity
pricing, and unresolved-hinge witness results in this module. -/
theorem wave14_recognition_and_robust_bearer_redress_master :
    Wave14RecognitionAndRedressResults :=
  ⟨fun C => ⟨C.free_nonneg, C.free_sum_one, C.override_nonneg, C.override_sum_one,
     C.lam_nonneg, C.lam_le_one, C.prior_pos, C.prior_lt_one⟩,
   fun _ π => ⟨π.injective, π.valid⟩,
   @coercedKernel_tv_exact,
   @full_coercion_collapses_tv_and_mi,
   @recognition_zero_info_iff,
   @recognition_bayes_advantage_and_self_defeating_tyranny,
   recognition_non_smuggling_counterexamples,
   wave13_covenant_vs_tyrant_recognition_channel_coupling,
   @robust_public_repair_iff_fiber_hall,
   @common_spares_suffice_iff_worst_fiber_deficiency,
   order_of_operations_and_uncleared_spare_counterexamples,
   three_world_sharp_witness_and_unresolved_hinge_redress,
   wave14_recognition_and_redress_catalog_verified⟩

#ddf_witness wave14_recognition_and_robust_bearer_redress_master :
    channelTV (informativeChannel.free true) (informativeChannel.free false) = 1 / 2 ∧
    channelTV (informativeChannel.kernel true) (informativeChannel.kernel false) = 1 / 4 ∧
    rulerPayoff 1 0 informativeChannel.kernel < rulerPayoff 1 0 informativeChannel.free ∧
    rulerPayoff 1 (1 / 8) informativeChannel.kernel = rulerPayoff 1 0 informativeChannel.free ∧
    rulerPayoff 1 0 informativeChannel.free <
      rulerPayoff 1 1 (coercedKernel informativeChannel.free informativeChannel.overrideLaw 1) ∧
    mutualInformation (channelJoint (priorLaw 1) idReportChannel.free) = 0 ∧
    0 < tv covenantPolicy ∧
    tv tyrantPolicy = 0 ∧
    worstFiberDeficiency swapTwoWorldArena = 2 ∧
    worstFiberDeficiency competeTwoWorldArena = 1 ∧
    ¬ PublicRepairPolicyExists competeTwoWorldArena ∧
    ¬ PublicRepairPolicyExists threeWorldUnclearedSpare ∧
    worstFiberDeficiency threeWorldRepairArena = 1 ∧
    (∀ w : Fin 3, failProb uniformThreeSlotLaw w = 1 / 3) ∧
    PublicRepairPolicyExists (threeWorldRepairArena.withCommonSpares 1) ∧
    PublicRepairPolicyExists (threeWorldRepairArena.refineObs threeWorldQuestion) ∧
    (threeWorldRepairArena.refineObs threeWorldQuestion).obs 1 =
      (threeWorldRepairArena.refineObs threeWorldQuestion).obs 2 := by
  obtain ⟨_, _, _, _, _, _, hcounter, hw13, _, _, htrap, hthree, _⟩ :=
    wave14_recognition_and_robust_bearer_redress_master
  obtain ⟨htv_free, _, htv_half, hlt_half, _, hbreakeven, _, _, _, _, _, hsadistic, _, _, hmi_p1⟩ :=
    hcounter
  obtain ⟨_, _, _, hcov_pos, _, htyr_zero, _, _, _⟩ := hw13
  obtain ⟨_, _, _, _, hswap_def, _, _, _, hcomp_not_pol, hcomp_def, _, _, huncleared_not_pol, _⟩ :=
    htrap
  obtain ⟨_, _, ⟨_, hthree_def⟩, _, huniform, hspare1,
      ⟨href_pol, _, _, _, _, hindist, _, _⟩⟩ := hthree
  exact ⟨htv_free, htv_half, hlt_half, hbreakeven, hsadistic, hmi_p1, hcov_pos, htyr_zero,
    hswap_def, hcomp_def, hcomp_not_pol, huncleared_not_pol, hthree_def, huniform, hspare1,
    href_pol, hindist⟩

private def wave14RecognitionRedressCouplings : List (Lean.Name × Lean.Name) :=
  [ (``tvDist_eq_zero_iff, ``full_coercion_collapses_tv_and_mi)
  , (``mutualInformation_eq_zero_iff, ``full_coercion_collapses_tv_and_mi)
  , (``channelJoint_isProbabilityOn, ``recognition_zero_info_iff)
  , (``mutualInformation_nonneg, ``recognition_zero_info_iff)
  , (``optimalChannelBayesRisk_le, ``recognition_bayes_advantage_and_self_defeating_tyranny)
  , (``channelBayesRisk_bayesOptimalRule, ``recognition_bayes_advantage_and_self_defeating_tyranny)
  , (``half_l1_binaryChannelKernel, ``recognition_non_smuggling_counterexamples)
  , (``covenant_love_creator_uniquely_satisfies_five_structural_invariants,
     ``wave13_covenant_vs_tyrant_recognition_channel_coupling)
  , (``hallDeficiency_eq_zero_iff_hall, ``robust_public_repair_iff_fiber_hall)
  , (``hallDeficiency_le_external_card, ``common_spares_suffice_iff_worst_fiber_deficiency)
  , (``hallDeficiency_le_iff, ``common_spares_suffice_iff_worst_fiber_deficiency)
  , (``not_hallFeasible_of_empty_subset, ``order_of_operations_and_uncleared_spare_counterexamples)
  , (``combined_repair_feasible_iff_hall_sum,
     ``order_of_operations_and_uncleared_spare_counterexamples)
  , (``eventProb_nonneg, ``three_world_sharp_witness_and_unresolved_hinge_redress) ]

end

end DDF.UnifiedReality.JusticeAndInstitutions.RecognitionAndRobustBearerRedress

open DDF.UnifiedReality.JusticeAndInstitutions.RecognitionAndRobustBearerRedress in
open DDF.Meta.KernelHygieneAndVacuityAudit (ModuleAuditConfig) in
#ddf_audit_frontier_module
  ({ label := "Voluntary Recognition and Robust Bearer Redress Frontier"
     master := some ``wave14_recognition_and_robust_bearer_redress_master
     bridgeIdPrefix := "XFER.W14RBR."
     expectedTransferCount := some 6
     requireAllFourKinds := true
     requireUniqueTargets := true
     reachabilityMode := .directPruned
     auditNonVacuous := true
     auditPrivateTheorems := true
     checkAllLocalStructures := true
     requireMasterWitness := true
     requireMasterCoversPublic := true
     extraCouplings := wave14RecognitionRedressCouplings } : ModuleAuditConfig).withTransfers
       wave14RecognitionRedressTransfers
