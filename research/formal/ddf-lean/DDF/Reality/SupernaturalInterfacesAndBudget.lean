import DDF.Reality.SilhouetteIdentifiability
import DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness
import Mathlib.Tactic

/-!
# Typed supernatural interfaces and the joint-record branch budget

## What this file is for

A hypothesis that includes supernatural action can stand in three different
relations to the observable record, and each relation has its own bookkeeping.
This file gives each one a type and proves what the type commits its holder to.

1. **Conservative interface (`ConservativeInterface`).** A model class in which
   the hypothesis and its rival assign the same probability to every physical
   observable, so the likelihood ratio is `1` throughout. It is the fitting type
   for a sustaining ground, or for enabling aid that works through the lawful
   order. Membership in the class is an assumption about a hypothesis. A
   hypothesis inside it neither gains nor loses on physical data.
2. **Promissory extension (`PromissoryExtension`).** A mortal forecast paired
   with kernels over a later coordinate that has not been observed.
   Marginalizing the unobserved coordinate returns the mortal likelihood ratio
   unchanged, for finite distributions
   (`promissory_extension_preserves_mortal_ratio`) and for general measures
   (`measure_theoretic_promissory_preserves_ratio`). A promise of later
   restoration leaves adverse mortal evidence exactly where it was: a mortal
   ratio of `1/5` is still `1/5`.
3. **Risk-bearing sign (`RiskBearingSignInterface`).** A public sign claimed to
   favor the hypothesis on some outcome. The type asks for two normalized
   forecasts and a prior budget stated in advance. Normalization then sets a
   price. `riskBearing_must_have_adverse_miss` derives from `no_free_gain` an
   outcome on which the ratio falls below `1`, and
   `constant_bf_cannot_inhabit_riskBearing` shows that no constant ratio fits
   the type.

The second section scores a mixture of a lawful-order branch `P_L` (weight
`πL`) and a sign branch `P_S` (weight `1 - πL`) against one rival `Q` on one
complete record. The ratio is the affine combination `πL * a + (1 - πL) * b`
(`unified_joint_mixture_ratio_eq_affine`). It moves from the lawful value `a`
by exactly `(1 - πL) * |b - a|` (`unified_branch_detectability_squeeze`), and
clearing a threshold above `a` requires the sign's own ratio to exceed
`threshold + (πL / (1 - πL)) * (threshold - a)`
(`unified_branch_requires_sign_lift`). A small sign budget limits exposure to
misses and limits detectability by the same factor.

The third section is a finite illustration (`OpenGateState`) of the difference
between closed interior dynamics and a step applied at the boundary.

## Scope

- `ConservativeInterface` is a model class. The file proves nothing about
  which hypotheses belong to it.
- `canonicalRiskBearingSign` is a worked fixture with hit ratio `4` and miss
  ratio `1/2`. Its numbers are chosen for exact arithmetic. They measure no
  historical report.
- The promissory theorems concern later coordinates that are not observed. An
  observed later encounter is a different case
  (`MortalStudy.observed_postmortem_encounter`).
- `OpenGateState` is a two-coordinate toy. It shows that a stated invariant can
  survive a boundary step. It is not a physical model of restoration.
- The file takes `FinDist` from the purpose tower and `no_free_gain` from the
  silhouette module. It uses no forecast table or duel constant from the
  inverse solver, and it no longer imports that module.
-/

namespace DDF.Reality.SupernaturalInterfacesAndBudget

open DDF.Reality.CanonicalPurposeTower
open DDF.Reality.SilhouetteIdentifiability
open DDF.Hinges.EvidentialHorrorAndHiddennessHinge
open DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness
open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

/-! ## 1. Three Typed Interfaces on One Shared Record -/

/-- The three relations a hypothesis with supernatural action can have to the
observable record. Each constructor names the bookkeeping that applies to it. -/
inductive SupernaturalInterfaceKind where
  /-- Sustaining ground or enabling aid with the same physical forecast as the rival (ratio `1` on physical data). -/
  | conservativeGroundOrAid
  /-- Publicly testable marked sign carrying normalized hit/miss forecasts and a pre-stated prior budget. -/
  | riskBearingMarkedSign
  /-- Unobserved post-mortem restoration promise (coherence constraint preserving exact mortal likelihood ratios). -/
  | promissoryCoherenceConstraint
  deriving DecidableEq, Repr, Inhabited

/-- **Conservative interface: an explicit model class.**
A hypothesis belongs to this class when its likelihood ratio against the rival
is `1` on every physical observable `o`. The class is the fitting type for a
sustaining ground or for enabling aid that works through the lawful order. The
field `nonCompeting` is the defining assumption of the class. It is a premise a
user supplies, and nothing here derives it for any particular hypothesis. -/
structure ConservativeInterface (Obs : Type) where
  /-- Likelihood ratio on each physical observable `o`. -/
  bf : Obs → Rat
  /-- Defining assumption of the class: the ratio is `1` on every physical observable. -/
  nonCompeting : ∀ o, bf o = 1

/-- **Finite Promissory Extension (`PromissoryExtension`).**
Pairs a mortal-world forecast pair (`mortalProposed`, `mortalRival`) with
post-mortem transition kernels (`postMortemProposed`, `postMortemRival`) over an
unobserved future coordinate `Bool`. Because the post-mortem coordinate is not
yet observed, marginalizing over it leaves mortal likelihood ratios untouched. -/
structure PromissoryExtension (MortalObs : Type) [Fintype MortalObs] [DecidableEq MortalObs] where
  /-- Proposed model's normalized probability distribution over observable mortal history. -/
  mortalProposed : FinDist MortalObs
  /-- Rival model's normalized probability distribution over observable mortal history. -/
  mortalRival : FinDist MortalObs
  /-- Proposed model's unobserved post-mortem restoration kernel given mortal history. -/
  postMortemProposed : MortalObs → FinDist Bool
  /-- Rival model's unobserved post-mortem kernel given mortal history. -/
  postMortemRival : MortalObs → FinDist Bool

/-- Marginalized probability of mortal outcome `m` under the proposed model
(summing out the unobserved post-mortem outcome `b : Bool`). -/
def PromissoryExtension.jointMarginalProposed {M : Type} [Fintype M] [DecidableEq M]
    (E : PromissoryExtension M) (m : M) : Rat :=
  ∑ b : Bool, E.mortalProposed.prob m * (E.postMortemProposed m).prob b

/-- Marginalized probability of mortal outcome `m` under the rival model. -/
def PromissoryExtension.jointMarginalRival {M : Type} [Fintype M] [DecidableEq M]
    (E : PromissoryExtension M) (m : M) : Rat :=
  ∑ b : Bool, E.mortalRival.prob m * (E.postMortemRival m).prob b

/-- **Mortal Ratio Preservation Under Unobserved Promises
(`promissory_extension_preserves_mortal_ratio`).**
Plain English: Attaching an unobserved post-mortem restoration promise does not
change the observable mortal likelihood ratio. Every probability kernel over
unseen post-mortem outcomes sums to `1`, so whatever evidence holds in mortal
life, favorable or adverse, is carried through unchanged. -/
theorem promissory_extension_preserves_mortal_ratio {M : Type} [Fintype M] [DecidableEq M]
    (E : PromissoryExtension M) (m : M) :
    E.jointMarginalProposed m / E.jointMarginalRival m =
      E.mortalProposed.prob m / E.mortalRival.prob m := by
  have hP : E.jointMarginalProposed m = E.mortalProposed.prob m := by
    unfold PromissoryExtension.jointMarginalProposed
    rw [← Finset.mul_sum, (E.postMortemProposed m).sum_one, mul_one]
  have hR : E.jointMarginalRival m = E.mortalRival.prob m := by
    unfold PromissoryExtension.jointMarginalRival
    rw [← Finset.mul_sum, (E.postMortemRival m).sum_one, mul_one]
  rw [hP, hR]

/-- Concrete check: if mortal evidence currently puts an adverse `1/5` Bayes
factor against the proposed model (`(1/10) / (1/2) = 1/5`), adding a guaranteed
post-mortem restoration promise leaves the observable likelihood ratio at
exactly `1/5`. The promise does not erase the adverse mortal evidence. -/
theorem adverse_mortal_bf_preserved_under_promise :
    let E : PromissoryExtension Bool :=
      { mortalProposed := { prob := fun b => if b then 1 / 10 else 9 / 10
                            nonneg := fun b => by cases b <;> norm_num
                            sum_one := by simp <;> norm_num }
        mortalRival := { prob := fun b => if b then 1 / 2 else 1 / 2
                         nonneg := fun b => by cases b <;> norm_num
                         sum_one := by simp }
        postMortemProposed := fun _ => diracBool true
        postMortemRival := fun _ => diracBool false }
    E.jointMarginalProposed true / E.jointMarginalRival true = 1 / 5 := by
  intro E
  rw [promissory_extension_preserves_mortal_ratio]
  simp [E] <;> norm_num

/-- **Continuous Measure-Theoretic Promissory Bridge.**
Plain English: Carries the finite theorem over to general measure spaces
through `MortalStudy.postmortem_preserves_likelihood_ratio`:
for any `MortalStudy` and Markov post-mortem kernels `laterμ, laterν`,
marginalizing the unseen post-mortem coordinate preserves the exact continuous
mortal likelihood ratio. -/
theorem measure_theoretic_promissory_preserves_ratio {Ω : Type*} [MeasurableSpace Ω]
    (study : MortalStudy Ω) (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (laterμ laterν : ProbabilityTheory.Kernel Ω Bool)
    [ProbabilityTheory.IsMarkovKernel laterμ] [ProbabilityTheory.IsMarkovKernel laterν]
    (select : ℕ → BeliefSlot → Prop) (n : ℕ)
    (support : 0 < ν.real (study.completed select n)) :
    let archived := Prod.fst ⁻¹' study.completed select n
    (μ ⊗ₘ laterμ).real archived / (ν ⊗ₘ laterν).real archived =
      DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness.likelihoodRatio μ ν (study.completed select n) support :=
  study.postmortem_preserves_likelihood_ratio μ ν laterμ laterν select n support

/-- **Risk-bearing marked-sign interface: an explicit model class.**
Plain English: A sign hypothesis in this class claims evidential support on
some outcome (`1 < P(hitObs) / Q(hitObs)`). To state that claim it supplies two
normalized probability distributions (`proposed`, `rival : FinDist Obs`) and a
positive prior budget `priorBudget ∈ (0, 1]` fixed before the outcome is seen.
The structure has no field for an adverse miss. The existence of one
(`bf miss < 1`) is proved below from normalization. -/
structure RiskBearingSignInterface (Obs : Type) [Fintype Obs] [DecidableEq Obs] where
  /-- Normalized forecast of the marked-sign branch over `Obs`. -/
  proposed : FinDist Obs
  /-- Normalized forecast of the competing rival over `Obs`. -/
  rival : FinDist Obs
  /-- Positivity of rival probabilities across all outcomes (safe division). -/
  rivalPos : ∀ o, 0 < rival.prob o
  /-- Pre-declared supernatural prior budget (`0 < priorBudget ≤ 1`) allocated to the sign branch. -/
  priorBudget : Rat
  /-- Strictly positive sign budget (`0 < priorBudget`). -/
  budgetPos : 0 < priorBudget
  /-- Budget cannot exceed total probability mass `1`. -/
  budgetLeOne : priorBudget ≤ 1
  /-- Concrete hit outcome predicted more strongly by the sign branch than by the rival. -/
  hitObs : Obs
  /-- Observing `hitObs` favors the sign branch: its ratio against the rival exceeds `1`. -/
  hitFavors : 1 < proposed.prob hitObs / rival.prob hitObs

/-- Pointwise Bayes factor `P(o) / Q(o)` of sign interface `I` on outcome `o`. -/
def RiskBearingSignInterface.bf {Obs : Type} [Fintype Obs] [DecidableEq Obs]
    (I : RiskBearingSignInterface Obs) (o : Obs) : Rat :=
  I.proposed.prob o / I.rival.prob o

/-- **Adverse-miss price (`riskBearing_must_have_adverse_miss`).**
Plain English: Derived from `SilhouetteIdentifiability.no_free_gain`. Every
normalized `RiskBearingSignInterface` whose ratio exceeds `1` on `hitObs` has
some other outcome `miss` on which its ratio is below `1`. A sign that can gain
on a hit can lose on a miss, because both forecasts sum to `1`. -/
theorem riskBearing_must_have_adverse_miss {Obs : Type} [Fintype Obs] [DecidableEq Obs]
    (I : RiskBearingSignInterface Obs) :
    ∃ miss : Obs, I.bf miss < 1 :=
  (no_free_gain I.proposed I.rival I.rivalPos).2 ⟨I.hitObs, I.hitFavors⟩

/-- **No constant ratio fits the class (`constant_bf_cannot_inhabit_riskBearing`).**
Plain English: A hypothesis whose ratio is one constant `c` on every outcome,
whatever the value of `c`, cannot inhabit `RiskBearingSignInterface`. The class
needs a gain (`1 < c`) on the hit and yields a loss (`c < 1`) on a miss, and no
single `c` satisfies both. A conservative interface and a risk-bearing sign are
therefore different types of claim. -/
theorem constant_bf_cannot_inhabit_riskBearing (Obs : Type) [Fintype Obs] [DecidableEq Obs]
    (c : Rat) :
    ¬ ∃ I : RiskBearingSignInterface Obs, ∀ o, I.bf o = c := by
  rintro ⟨I, hConst⟩
  obtain ⟨miss, hMiss⟩ := riskBearing_must_have_adverse_miss I
  have h1 : 1 < c := hConst I.hitObs ▸ I.hitFavors
  have h2 : c < 1 := hConst miss ▸ hMiss
  linarith

/-- A worked fixture for the class, on a binary outcome:
`proposed = (4/7, 3/7)` against `rival = (1/7, 6/7)` with pre-stated sign budget
`1/4`. Its ratios are `bf true = 4` on the hit and `bf false = 1/2` on the miss.
The numbers are chosen so the arithmetic is exact. They are an example of the
class and measure nothing empirical. -/
def canonicalRiskBearingSign : RiskBearingSignInterface Bool where
  proposed :=
    { prob := fun b => if b then 4 / 7 else 3 / 7
      nonneg := fun b => by cases b <;> norm_num
      sum_one := by simp <;> norm_num }
  rival :=
    { prob := fun b => if b then 1 / 7 else 6 / 7
      nonneg := fun b => by cases b <;> norm_num
      sum_one := by simp <;> norm_num }
  rivalPos b := by cases b <;> norm_num
  priorBudget := 1 / 4
  budgetPos := by norm_num
  budgetLeOne := by norm_num
  hitObs := true
  hitFavors := by norm_num

/-- Verifies the exact hit (`4`) and miss (`1/2`) ratios of `canonicalRiskBearingSign`. -/
theorem canonicalRiskBearingSign_exact_ratios :
    canonicalRiskBearingSign.bf true = 4 ∧
    canonicalRiskBearingSign.bf false = 1 / 2 := by
  refine ⟨?_, ?_⟩
  · simp [RiskBearingSignInterface.bf, canonicalRiskBearingSign]
  · simp [RiskBearingSignInterface.bf, canonicalRiskBearingSign] <;> norm_num

/-! ## 2. Joint-Record Branch Mixture & Detectability Squeeze Trade-Off -/

/-- Exact affine mixture Bayes factor on one shared complete observation:
combines the lawful-order regime ratio `a = P_L(o)/Q(o)` (weight `πL`) and the
marked-sign regime ratio `b = P_S(o)/Q(o)` (weight `1 - πL`, the supernatural
budget). Both branches are scored on the same complete observation `o` against
the same rival `Q`, so the sign branch still pays for observed suffering and
the lawful branch pays whenever signs occur. -/
def unifiedBranchBF (πL a b : Rat) : Rat :=
  πL * a + (1 - πL) * b

/-- Normalized mixture probability distribution `πL * P_L + (1 - πL) * P_S`
combining lawful-order and marked-sign forecasts on one shared observation space. -/
def branchMixtureDist {JointObs : Type} [Fintype JointObs] [DecidableEq JointObs]
    (πL : Rat) (hπ0 : 0 ≤ πL) (hπ1 : πL ≤ 1)
    (P_L P_S : FinDist JointObs) : FinDist JointObs where
  prob o := πL * P_L.prob o + (1 - πL) * P_S.prob o
  nonneg o := add_nonneg (mul_nonneg hπ0 (P_L.nonneg o))
    (mul_nonneg (sub_nonneg.mpr hπ1) (P_S.nonneg o))
  sum_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P_L.sum_one, P_S.sum_one]
    ring

/-- **Joint-Record Affine Mixture Ratio Theorem
(`unified_joint_mixture_ratio_eq_affine`).**
Plain English: Proves that the true likelihood ratio of the mixture model
`(πL * P_L(o) + (1 - πL) * P_S(o)) / Q(o)` against rival `Q` on complete
observation `o` equals strictly `unifiedBranchBF πL (P_L(o)/Q(o)) (P_S(o)/Q(o))`. -/
theorem unified_joint_mixture_ratio_eq_affine {JointObs : Type}
    [Fintype JointObs] [DecidableEq JointObs]
    (πL : Rat) (hπ0 : 0 ≤ πL) (hπ1 : πL ≤ 1)
    (P_L P_S Q : FinDist JointObs) (o : JointObs) (hQ : 0 < Q.prob o) :
    (branchMixtureDist πL hπ0 hπ1 P_L P_S).prob o / Q.prob o =
      unifiedBranchBF πL (P_L.prob o / Q.prob o) (P_S.prob o / Q.prob o) := by
  unfold branchMixtureDist unifiedBranchBF
  have hq : Q.prob o ≠ 0 := hQ.ne'
  field_simp [hq]

/-- Wires `RiskBearingSignInterface.priorBudget` directly into the joint mixture:
giving `I.priorBudget` to the sign branch automatically sets the lawful-order
reserve weight to `1 - I.priorBudget`. -/
def RiskBearingSignInterface.mixtureWithLawful {Obs : Type} [Fintype Obs] [DecidableEq Obs]
    (I : RiskBearingSignInterface Obs) (P_L : FinDist Obs) : FinDist Obs :=
  branchMixtureDist (1 - I.priorBudget) (sub_nonneg.mpr I.budgetLeOne)
    (by linarith [I.budgetPos]) P_L I.proposed

/-- Certifies that the combined likelihood ratio of `I.mixtureWithLawful P_L`
equals `unifiedBranchBF (1 - I.priorBudget) (P_L(o)/rival(o)) (I.bf o)`. -/
theorem RiskBearingSignInterface.mixtureWithLawful_ratio {Obs : Type}
    [Fintype Obs] [DecidableEq Obs]
    (I : RiskBearingSignInterface Obs) (P_L : FinDist Obs) (o : Obs) :
    (I.mixtureWithLawful P_L).prob o / I.rival.prob o =
      unifiedBranchBF (1 - I.priorBudget) (P_L.prob o / I.rival.prob o) (I.bf o) :=
  unified_joint_mixture_ratio_eq_affine (1 - I.priorBudget)
    (sub_nonneg.mpr I.budgetLeOne) (by linarith [I.budgetPos])
    P_L I.proposed I.rival o (I.rivalPos o)

/-- Exact rational power of two (`2 ^ k`), helper for bit-scale thresholds. -/
def twoPowNat (k : Nat) : Rat := (2 : Rat) ^ k

/-- **Sign lift required by the budget (`unified_branch_requires_sign_lift`).**
Plain English: If the overall mixture clears `threshold`
(`threshold < unifiedBranchBF πL a b`) with a sign budget `1 - πL > 0`, then
the sign branch's own Bayes factor `b` exceeds
`threshold + (πL / (1 - πL)) * (threshold - a)`. When the lawful baseline `a`
sits below the threshold, the second term is positive, and it grows without
bound as the sign budget `1 - πL` shrinks toward `0`. A rarely invoked sign has
to be a correspondingly strong one to move the total. -/
theorem unified_branch_requires_sign_lift {πL a b threshold : Rat}
    (hπ1 : πL < 1) (hClear : threshold < unifiedBranchBF πL a b) :
    threshold + (πL / (1 - πL)) * (threshold - a) < b := by
  have hPos : 0 < 1 - πL := sub_pos.mpr hπ1
  unfold unifiedBranchBF at hClear
  have hStep : (1 - πL) * threshold + πL * (threshold - a) < b * (1 - πL) := by linarith
  have hDiv : ((1 - πL) * threshold + πL * (threshold - a)) / (1 - πL) < b :=
    (div_lt_iff₀ hPos).mpr hStep
  calc threshold + (πL / (1 - πL)) * (threshold - a)
      = ((1 - πL) * threshold + πL * (threshold - a)) / (1 - πL) := by
          field_simp [hPos.ne']
    _ < b := hDiv

/-- **Detectability Squeeze Trade-Off (`unified_branch_detectability_squeeze`).**
Plain English: The total shift `|unifiedBranchBF πL a b - a|` away from the
lawful baseline `a` is exactly `(1 - πL) * |b - a|`. Setting `πL = 1` (no sign
budget, so no exposure to a miss) fixes the combined ratio at
`unifiedBranchBF 1 a b = a`, with no contribution from `b`. Exposure to misses
and detectability of the sign branch scale by the same factor `1 - πL`. -/
theorem unified_branch_detectability_squeeze (πL a b : Rat)
    (_hπ0 : 0 ≤ πL) (hπ1 : πL ≤ 1) :
    |unifiedBranchBF πL a b - a| = (1 - πL) * |b - a| ∧
    unifiedBranchBF 1 a b = a := by
  refine ⟨?_, by unfold unifiedBranchBF; ring⟩
  have hDiff : unifiedBranchBF πL a b - a = (1 - πL) * (b - a) := by
    unfold unifiedBranchBF; ring
  rw [hDiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr hπ1)]

/-! ## 3. Toy Open-Dynamics Boundary Gate (Scalar Invariant Preservation) -/

/-- Minimal toy state carrying one conserved scalar `charge` and a trap-basin
`health` coordinate.
Boundary: A toy open-dynamics illustration of how a boundary step can preserve
a stated invariant. It is not offered as a physical mechanism. -/
structure OpenGateState where
  /-- Conserved scalar invariant preserved by both interior and exogenous steps. -/
  charge : Int
  /-- Basin coordinate (`≤ 0` is permanently trapped under closed interior dynamics). -/
  health : Int
  deriving DecidableEq, Repr

/-- Closed interior dynamics: any trapped state (`health ≤ 0`) remains fixed
forever, while healthy states (`health > 0`) increment by `+1`, always keeping
`charge` unchanged. -/
def closedInteriorStep (s : OpenGateState) : OpenGateState :=
  if s.health ≤ 0 then s else { s with health := s.health + 1 }

/-- Exogenous open-boundary step: lifts a trapped state (`health ≤ 0`) up to
`health = 1` while strictly conserving `s.charge`. -/
def exogenousGateStep (s : OpenGateState) : OpenGateState :=
  { s with health := if s.health ≤ 0 then 1 else s.health + 1 }

/-- **Closed-Basin Trapping Theorem (`closedInteriorStep_traps_basin`).**
Plain English: Starting from any trapped state (`health ≤ 0`), running the
closed interior dynamics for any number of steps `n` never escapes (`health ≤ 0`)
while conserving `charge`. -/
theorem closedInteriorStep_traps_basin (s : OpenGateState) (hTrap : s.health ≤ 0) (n : Nat) :
    (closedInteriorStep^[n] s).health ≤ 0 ∧ (closedInteriorStep^[n] s).charge = s.charge := by
  induction n with
  | zero => exact ⟨hTrap, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hStep : ∀ t : OpenGateState, t.health ≤ 0 → closedInteriorStep t = t := fun t ht => by
      simp [closedInteriorStep, ht]
    rw [hStep _ ih.1]
    exact ih

/-- **Charge-Conserving Exogenous Escape Theorem.**
Plain English: Applying one exogenous open-boundary step lifts any trapped state
to `health ≥ 1` while conserving `charge`, after which closed interior dynamics
keep `health ≥ 1` forever.
Boundary: Pure finite-state toy illustration of open-boundary invariance; makes
no physical or biological claims. -/
theorem exogenousGateStep_escapes_while_conserving_charge (s : OpenGateState) (hTrap : s.health ≤ 0) :
    1 ≤ (exogenousGateStep s).health ∧
    (exogenousGateStep s).charge = s.charge ∧
    ∀ n, 1 ≤ (closedInteriorStep^[n] (exogenousGateStep s)).health := by
  have hH : (exogenousGateStep s).health = 1 := by simp [exogenousGateStep, hTrap]
  have hC : (exogenousGateStep s).charge = s.charge := rfl
  refine ⟨by omega, hC, fun n => ?_⟩
  induction n with
  | zero =>
    change 1 ≤ (exogenousGateStep s).health
    omega
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hStep : ∀ t : OpenGateState, 1 ≤ t.health → 1 ≤ (closedInteriorStep t).health := fun t ht => by
      have hNotLe : ¬ (t.health ≤ 0) := by omega
      simp [closedInteriorStep, hNotLe] <;> omega
    exact hStep _ ih

/-- Master verification theorem collecting the results of this file: promissory
preservation of exact mortal likelihood ratios, the fact that no constant ratio
inhabits the risk-bearing class, the fixture's hit (`4`) and miss (`1/2`)
ratios with the adverse miss derived from `no_free_gain`, the affine joint
mixture decomposition under a stated budget, the detectability squeeze
(`πL = 1` gives zero lift), and the charge-conserving toy open-gate escape. -/
theorem supernaturalInterfacesAndBudget_master_verified :
    (∀ (E : PromissoryExtension Bool) (m : Bool),
      E.jointMarginalProposed m / E.jointMarginalRival m =
        E.mortalProposed.prob m / E.mortalRival.prob m) ∧
    (∀ c : Rat, ¬ ∃ I : RiskBearingSignInterface Bool, ∀ o, I.bf o = c) ∧
    (canonicalRiskBearingSign.bf true = 4 ∧ canonicalRiskBearingSign.bf false = 1 / 2) ∧
    (∃ miss : Bool, canonicalRiskBearingSign.bf miss < 1) ∧
    (∀ (I : RiskBearingSignInterface Bool) (P_L : FinDist Bool) (o : Bool),
      (I.mixtureWithLawful P_L).prob o / I.rival.prob o =
        unifiedBranchBF (1 - I.priorBudget) (P_L.prob o / I.rival.prob o) (I.bf o)) ∧
    (unifiedBranchBF (1 / 2) (1 / 2) 4 = 9 / 4 ∧ 1 < unifiedBranchBF (1 / 2) (1 / 2) 4) ∧
    unifiedBranchBF 1 (1 / 2) 4 = 1 / 2 ∧
    (∀ n, (closedInteriorStep^[n] ⟨7, 0⟩).health ≤ 0) ∧
    (1 ≤ (exogenousGateStep ⟨7, 0⟩).health ∧ (exogenousGateStep ⟨7, 0⟩).charge = 7) :=
  ⟨fun E m => promissory_extension_preserves_mortal_ratio E m,
   fun c => constant_bf_cannot_inhabit_riskBearing Bool c,
   canonicalRiskBearingSign_exact_ratios,
   riskBearing_must_have_adverse_miss canonicalRiskBearingSign,
   fun I P_L o => I.mixtureWithLawful_ratio P_L o,
   ⟨by unfold unifiedBranchBF; norm_num, by unfold unifiedBranchBF; norm_num⟩,
   (unified_branch_detectability_squeeze 1 (1 / 2) 4 (by norm_num) le_rfl).2,
   fun n => (closedInteriorStep_traps_basin ⟨7, 0⟩ le_rfl n).1,
   ⟨(exogenousGateStep_escapes_while_conserving_charge ⟨7, 0⟩ le_rfl).1,
    (exogenousGateStep_escapes_while_conserving_charge ⟨7, 0⟩ le_rfl).2.1⟩⟩

end DDF.Reality.SupernaturalInterfacesAndBudget
