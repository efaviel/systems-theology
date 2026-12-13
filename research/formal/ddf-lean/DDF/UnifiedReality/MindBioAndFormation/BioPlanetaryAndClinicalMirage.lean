import DDF.UnifiedReality.CrossLayerSpine.CrossLayerConstraintDiscovery
import DDF.FrontierDiscovery.ThreeWayBiologicalRepairAndBoundaryMechanotransduction
import DDF.FrontierDiscovery.LocalVsGlobalViabilityOptimizationDivergence
import DDF.UnifiedReality.JusticeAndInstitutions.DynamicalPhasesDisclosureAndSolvency
import DDF.DeepReality.PlanetaryBoundariesAndSustainability
import DDF.DeepReality.OptimalControlAndBellmanOptimality
import DDF.Biology.DevelopmentalMorphogenesisAndCanalization
import DDF.UnifiedReality.MindBioAndFormation.ThermoBioEconCoupling
import DDF.FrontierDiscovery.ScrupulosityReassuranceSpiralAndMultiscaleAging
import DDF.UnifiedReality.JusticeAndInstitutions.AntiCaptureVerificationAndOpacity
import DDF.FrontierDiscovery.MartingaleOptionalStoppingAndDoobMaximal

namespace DDF.UnifiedReality.MindBioAndFormation.BioPlanetaryAndClinicalMirage

noncomputable section

open DDF.FrontierDiscovery
open DDF.UnifiedReality.JusticeAndInstitutions.DynamicalPhasesDisclosureAndSolvency DDF.UnifiedReality.JusticeAndInstitutions.AntiCaptureVerificationAndOpacity
open scoped BigOperators NNReal Topology

section Selection

open ThreeWayBiologicalRepairAndBoundaryMechanotransduction BayesianPersuasionKamenicaGentzkow
open DDF.DeepReality.EvolutionaryGameTheoryReplicatorESS
open DDF.Economics.MechanismDesignAndIncentiveCompatibility (HighestBidRule)
open DDF.UnifiedReality.JusticeAndInstitutions.ZeroKnowledgePersuasionAndGovernance
open LocalVsGlobalViabilityOptimizationDivergence ConcurrentDualAxisDiscernmentAndCorporateEquilibria

def BinaryTrait {G : ℕ} (P : GroupPopulation G) : Prop :=
  ∀ g i, P.trait g i = 0 ∨ P.trait g i = 1

def groupDisclosure {G : ℕ} (P : GroupPopulation G) (hz : BinaryTrait P) : PosteriorLaw (Fin G) where
  weights := ⟨groupWeight P, fun g => (groupWeight_pos P g).le, sum_groupWeight P⟩
  belief g := by
    refine ⟨groupMeanTrait P g, div_nonneg (Finset.sum_nonneg fun i _ => ?_) (size_cast_pos P g).le,
      (div_le_one (size_cast_pos P g)).2 ?_⟩
    · rcases hz g i with h | h <;> simp [h]
    · calc
        _ ≤ ∑ _ : Fin (P.size g), (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          rcases hz g i with h | h <;> simp [h]
        _ = _ := by simp

theorem binary_price_identity {G : ℕ} (P : GroupPopulation G) (hz : BinaryTrait P)
    (F a c : ℝ) (fit : ∀ g i, P.fit g i = F + (a+c)*groupMeanTrait P g - c*P.trait g i) :
    let μ := globalMeanTrait P
    let V := varBetweenTrait P
    covBetween P = a*V ∧ expectedWithinCov P = -c*(μ*(1-μ)-V) ∧
      globalMeanFit P * deltaMeanTrait P = (a+c)*V-c*μ*(1-μ) := by
  intro μ V
  let q := groupMeanTrait P
  have total (g) : ∑ i, P.trait g i = q g * (P.size g : ℝ) :=
    (div_eq_iff (size_cast_pos P g).ne').mp rfl
  have mean (g) : groupMeanFit P g = F + a*q g := by
    apply (div_eq_iff (size_cast_pos P g).ne').2
    simp_rw [fit, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, total]
    change _ * (F + (a+c)*q g) - _ = _
    ring
  have global : globalMeanFit P = F+a*μ := by
    rw [← sum_groupWeight_mul_meanFit]
    simp_rw [mean, mul_add, ← mul_left_comm a (groupWeight P _)]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_groupWeight,
      one_mul, sum_groupWeight_mul_meanTrait]
  have between : covBetween P = a*V := by
    unfold covBetween
    change _ = a * ∑ g, groupWeight P g * (q g - μ)^2
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [mean, global]
    change groupWeight P g * (F+a*q g-(F+a*μ))*(q g-μ) = _
    ring
  have within (g) : covWithin P g = -c*(q g*(1-q g)) := by
    rw [covWithin_eq, mean]
    have mixed (i) : P.fit g i * P.trait g i = (F+(a+c)*q g-c)*P.trait g i := by
      rw [fit]
      rcases hz g i with h | h <;> rw [h] <;> dsimp [q] <;> ring
    simp_rw [mixed, ← Finset.mul_sum, total]
    change _ / _ - (F+a*q g)*q g = _
    field_simp [(size_cast_pos P g).ne']
    ring
  have split : (∑ g, groupWeight P g * (q g*(1-q g))) + V = μ*(1-μ) := by
    change _ + (∑ g, groupWeight P g * (q g-μ)^2) = _
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ g, ((1-2*μ)*(groupWeight P g*q g) + groupWeight P g*μ^2) :=
        Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_groupWeight,
          sum_groupWeight_mul_meanTrait]
        change (1-2*μ)*μ+1*μ^2 = _
        ring
  have avg : expectedWithinCov P = -c*(μ*(1-μ)-V) := by
    unfold expectedWithinCov
    simp_rw [within, mul_left_comm (groupWeight P _) (-c)]
    rw [← Finset.mul_sum]
    congr 1
    linarith only [split]
  rw [two_level_price_equation_exact, between, avg]
  exact ⟨rfl, rfl, by ring⟩

/-- The population mean defines a valid prior even if every individual has the same trait. -/
def populationPrior {G : ℕ} (P : GroupPopulation G) (hz : BinaryTrait P) : Belief := by
  let τ := groupDisclosure P hz
  refine ⟨globalMeanTrait P, ?_, ?_⟩
  · rw [← sum_groupWeight_mul_meanTrait]
    exact Finset.sum_nonneg fun g _ => mul_nonneg (τ.weights.nonneg g) (τ.belief g).property.1
  · rw [← sum_groupWeight_mul_meanTrait, ← sum_groupWeight P]
    exact Finset.sum_le_sum fun g _ =>
      mul_le_of_le_one_right (τ.weights.nonneg g) (τ.belief g).property.2

theorem population_disclosure_prices {G : ℕ} (P : GroupPopulation G) (hz : BinaryTrait P)
    (R : HighestBidRule Bool) (i : Bool) :
    let τ := groupDisclosure P hz
    let μ := populationPrior P hz
    (∃ π, Induces μ π τ) ∧ posteriorVariance μ τ = varBetweenTrait P ∧
      τ.expect cost - cost μ = varBetweenTrait P ∧
      τ.expect (pay R i) - pay R i μ = varBetweenTrait P / 2 := by
  intro τ μ
  obtain ⟨π, hi⟩ := (bayes_plausible_iff_signal_exists μ τ).1 (sum_groupWeight_mul_meanTrait P)
  have pricing := persuasion_auction_pigou_variance_identity R i μ π τ hi
  have hc : τ.expect cost = cost μ + varBetweenTrait P := pricing.2.2.2.1
  have hp : τ.expect (pay R i) = pay R i μ + varBetweenTrait P / 2 := pricing.2.2.2.2.2.1
  exact ⟨⟨π, hi⟩, rfl, by linarith, by linarith⟩

/-- Observing the group label also calibrates the dilemma's evolutionary threshold. -/
theorem group_disclosure_pricing {G : ℕ} (P : GroupPopulation G) (hz : BinaryTrait P)
    (g : Dilemma) (matchPrior : globalMeanTrait P = (g.T-g.R)/(g.T-g.P))
    (R : HighestBidRule Bool) (i : Bool) :
    let τ := groupDisclosure P hz
    let μ := spreadPrior g
    (∃ π, Induces μ π τ) ∧ posteriorVariance μ τ = varBetweenTrait P ∧
      τ.expect cost - cost μ = varBetweenTrait P ∧
      τ.expect (pay R i) - pay R i μ = varBetweenTrait P / 2 ∧
      ∀ d : ℝ, d < 1 → (ESS (binaryPayoff (g.tftDefect d)) 1 ↔ globalMeanTrait P < d) := by
  intro τ μ
  have hm : globalMeanTrait P = μ.val := matchPrior
  have prior : populationPrior P hz = μ := Subtype.ext hm
  have prices := population_disclosure_prices P hz R i
  dsimp only at prices
  rw [prior] at prices
  obtain ⟨⟨π, hi⟩, hV, hc, hp⟩ := prices
  obtain ⟨_, _, _, _, _, _, ess⟩ := spread_disclosure_pricing g R i π τ hi
  exact ⟨⟨π, hi⟩, hV, hc, hp, fun d hd => hm ▸ ess d hd⟩

def hostActive (n : ℕ) (p : HostParams) (γ : ℚ) : Prop :=
  ∀ x : Fin n → ℚ, IsRegulatedNash p γ x → (∀ i, 0 < x i) ∧ p.floor ≤ hostViability p x

def fundedExit {n : ℕ} (p : HostParams) (v : ℚ) (roles : Fin n → RoleTuple)
    (h₀ : ℝ) (w r : Fin n → ℝ) (access secrecy : Bool) (msg : String) : Prop :=
  ∃ γ ∈ Set.Icc 0 v, hostActive n p γ ∧ ¬ IsPureNash
    (captureGame roles h₀ w r (fun _ => (((v-γ)/(n : ℚ) : ℚ) : ℝ)) access secrecy msg) allComply

theorem price_disclosure_feedback_capture_iff {n : ℕ} (hn : 2 ≤ n) (p : HostParams)
    (v H : ℚ) (hH : 0 ≤ H) (roles : Fin n → RoleTuple) (h₀ : ℝ) (w r : Fin n → ℝ)
    (access secrecy : Bool) (msg : String)
    (shortfall : ∀ j, r j - w j*(h₀*(2*(n : ℝ)-1)) = H) :
    fundedExit p v roles h₀ w r access secrecy msg ↔
      max 0 (restorationThreshold n p) + n*H < v := by
  have hn' : 0 < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  have exit (γ : ℚ) : (¬ IsPureNash (captureGame roles h₀ w r
      (fun _ => (((v-γ)/(n : ℚ) : ℚ) : ℝ)) access secrecy msg) allComply) ↔
      γ+n*H < v := by
    rw [captureGame_allComply_isPureNash_iff hn, not_forall]
    constructor
    · rintro ⟨j, hj⟩
      have h : (H : ℝ) < (((v-γ)/(n : ℚ) : ℚ) : ℝ) := by linarith [shortfall j, lt_of_not_ge hj]
      have h' : H < (v-γ)/(n : ℚ) := by exact_mod_cast h
      linarith [(lt_div_iff₀ hn').mp h']
    · intro h
      let j : Fin n := ⟨0, by omega⟩
      refine ⟨j, ?_⟩
      have h' : H < (v-γ)/(n : ℚ) := (lt_div_iff₀ hn').2 (by linarith)
      have cast : (H : ℝ) < (((v-γ)/(n : ℚ) : ℚ) : ℝ) := by exact_mod_cast h'
      linarith [shortfall j]
  have band := (constrained_generativity_band_nonempty (n := n) (by omega) p).1
  have gain := div_pos p.gain_pos p.degrade_pos
  constructor
  · rintro ⟨γ, hγ, alive, breaks⟩
    exact lt_of_le_of_lt (add_le_add_left (max_le hγ.1
      ((feedback_cap_alive_and_viable_iff (by omega) p γ).1 alive).1) _) ((exit γ).1 breaks)
  · intro h
    refine ⟨_, ⟨le_max_left .., by linarith [mul_nonneg hn'.le hH]⟩,
      (feedback_cap_alive_and_viable_iff (by omega) p _).2
        ⟨le_max_right .., max_lt gain band⟩, (exit _).2 h⟩

def coherenceHost : HostParams :=
  ⟨1/36, 1, 1, 13/12, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem coherence_premium :
    globalMeanTrait twoGroupCoherencePop = 1/2 ∧ varBetweenTrait twoGroupCoherencePop = 1/36 ∧
    varBetweenTrait twoGroupCoherencePop / 2 = 1/72 ∧ covBetween twoGroupCoherencePop = 11/36 ∧
    expectedWithinCov twoGroupCoherencePop = -2/9 ∧ deltaMeanTrait twoGroupCoherencePop = 1/90 := by
  have h : varBetweenTrait twoGroupCoherencePop = 1/36 := by
    unfold varBetweenTrait groupWeight
    rw [Fin.sum_univ_two, twoGroupCoherencePop_totalSize, twoGroupCoherencePop_globalMeanTrait,
      twoGroupCoherencePop_groupMeanTrait_0, twoGroupCoherencePop_groupMeanTrait_1]
    norm_num [twoGroupCoherencePop]
  exact ⟨twoGroupCoherencePop_globalMeanTrait, h, by rw [h]; norm_num,
    twoGroupCoherencePop_covBetween, twoGroupCoherencePop_expectedWithinCov,
    twoGroupCoherencePop_deltaMeanTrait⟩

theorem coherence_host_cutoff (n : ℕ) (hn : 1 ≤ n) :
    (∃ γ ∈ Set.Icc (0 : ℚ) (1/72), hostActive n coherenceHost γ) ↔ n ≤ 6 := by
  have pos : 0 < (n : ℚ) := by exact_mod_cast hn
  have threshold : restorationThreshold n coherenceHost = 1/36 - (1/12)/(n : ℚ) := by
    norm_num [restorationThreshold, coherenceHost, HostParams.margin]
  have cut : restorationThreshold n coherenceHost ≤ 1/72 ↔ n ≤ 6 := by
    rw [threshold, sub_le_comm, le_div_iff₀ pos]
    norm_num
    constructor
    · intro h
      exact_mod_cast (show (n : ℚ) ≤ 6 by linarith)
    · intro h
      have h' : (n : ℚ) ≤ 6 := by exact_mod_cast h
      linarith
  constructor
  · rintro ⟨γ, hγ, ha⟩
    exact cut.1 (((feedback_cap_alive_and_viable_iff hn _ _).1 ha).1.trans hγ.2)
  · intro h
    exact ⟨1/72, ⟨by norm_num, le_rfl⟩, (feedback_cap_alive_and_viable_iff hn _ _).2
      ⟨cut.2 h, by norm_num [coherenceHost]⟩⟩

theorem coherence_capture_cutoff (n : ℕ) (hn : 2 ≤ n) (roles : Fin n → RoleTuple) :
    fundedExit coherenceHost (1/72) roles 0 (fun _ => 0) (fun _ => 1/3600) true false "" ↔
      n ≤ 5 := by
  rw [price_disclosure_feedback_capture_iff hn _ _ (1/3600) (by norm_num) _ _ _ _ _ _ _
    (by intro j; norm_num)]
  have pos : 0 < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  norm_num [restorationThreshold, coherenceHost, HostParams.margin, max_add_add_left, max_lt_iff]
  constructor
  · intro h
    by_contra! bad
    have h6 : (6 : ℚ) ≤ n := by exact_mod_cast bad
    have small := (div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 1/12) (by norm_num) h6)
    linarith [le_max_right (0 : ℚ) (1/36 - (1/12)/(n : ℚ))]
  · intro h
    interval_cases n <;> norm_num

/-- The same group experiment supplies the entire budget for both uses. -/
theorem priced_host_allocation {G n : ℕ} (P : GroupPopulation G) (hz : BinaryTrait P)
    (g : Dilemma) (matchPrior : globalMeanTrait P = (g.T-g.R)/(g.T-g.P))
    (R : HighestBidRule Bool) (i : Bool) (hn : 2 ≤ n) (p : HostParams)
    (v H : ℚ) (premium : (v : ℝ) = varBetweenTrait P / 2) (hH : 0 ≤ H)
    (roles : Fin n → RoleTuple) (h₀ : ℝ) (w r : Fin n → ℝ) (access secrecy : Bool) (msg : String)
    (shortfall : ∀ j, r j - w j*(h₀*(2*(n : ℝ)-1)) = H) :
    let τ := groupDisclosure P hz
    let μ := spreadPrior g
    (∃ π, Induces μ π τ) ∧ τ.expect (pay R i) - pay R i μ = v ∧
    (fundedExit p v roles h₀ w r access secrecy msg ↔
      ((max 0 (restorationThreshold n p) + n*H : ℚ) : ℝ) < τ.expect (pay R i) - pay R i μ) := by
  obtain ⟨signal, _, _, payment, _⟩ := group_disclosure_pricing P hz g matchPrior R i
  rw [← premium] at payment
  refine ⟨signal, payment, ?_⟩
  rw [payment, Rat.cast_lt]
  exact price_disclosure_feedback_capture_iff hn p v H hH roles h₀ w r access secrecy msg shortfall

theorem coherence_binary : BinaryTrait twoGroupCoherencePop := by
  intro g i
  fin_cases g <;> change Fin 3 at i <;> fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem coherence_fitness (g : Fin 2) (i : Fin (twoGroupCoherencePop.size g)) :
    twoGroupCoherencePop.fit g i =
      2 + (11+1)*groupMeanTrait twoGroupCoherencePop g - 1*twoGroupCoherencePop.trait g i := by
  fin_cases g
  · change twoGroupCoherencePop.fit 0 i = 2+(11+1)*groupMeanTrait twoGroupCoherencePop 0 -
      1*twoGroupCoherencePop.trait 0 i
    rw [twoGroupCoherencePop_groupMeanTrait_0]
    change Fin 3 at i
    fin_cases i
    · change (9 : ℝ) = 2+(11+1)*(2/3)-1*1
      norm_num
    · change (9 : ℝ) = 2+(11+1)*(2/3)-1*1
      norm_num
    · change (10 : ℝ) = 2+(11+1)*(2/3)-1*0
      norm_num
  · change twoGroupCoherencePop.fit 1 i = 2+(11+1)*groupMeanTrait twoGroupCoherencePop 1 -
      1*twoGroupCoherencePop.trait 1 i
    rw [twoGroupCoherencePop_groupMeanTrait_1]
    change Fin 3 at i
    fin_cases i
    · change (5 : ℝ) = 2+(11+1)*(1/3)-1*1
      norm_num
    · change (6 : ℝ) = 2+(11+1)*(1/3)-1*0
      norm_num
    · change (6 : ℝ) = 2+(11+1)*(1/3)-1*0
      norm_num

def coherenceDilemma : Dilemma := ⟨2, 1, 0, -1, by norm_num, by norm_num, by norm_num⟩

theorem coherence_allocation_witness :
    let τ := groupDisclosure twoGroupCoherencePop coherence_binary
    let μ := spreadPrior coherenceDilemma
    let R := DDF.Economics.MechanismDesignAndIncentiveCompatibility.twoBidderRule
    (∃ π, Induces μ π τ) ∧ τ.expect (pay R true) - pay R true μ = 1/72 ∧
    hostActive 5 coherenceHost (1/90) ∧ ((1/72-1/90)/5 : ℚ) = 1/1800 ∧
    hostActive 6 coherenceHost (1/72) ∧
    ∃ role : RoleTuple,
      fundedExit coherenceHost (1/72) (n := 5) (fun _ => role) 0 (fun _ => 0)
        (fun _ => 1/3600) true false "" ∧
      ¬ fundedExit coherenceHost (1/72) (n := 6) (fun _ => role) 0 (fun _ => 0)
        (fun _ => 1/3600) true false "" := by
  intro τ μ R
  have prior : globalMeanTrait twoGroupCoherencePop =
      (coherenceDilemma.T-coherenceDilemma.R)/(coherenceDilemma.T-coherenceDilemma.P) := by
    rw [coherence_premium.1]
    norm_num [coherenceDilemma]
  obtain ⟨signal, _, _, payEq, _⟩ := group_disclosure_pricing _ coherence_binary _ prior R true
  refine ⟨signal, payEq.trans coherence_premium.2.2.1, ?_, by norm_num, ?_, ?_⟩
  · apply (feedback_cap_alive_and_viable_iff (by decide) _ _).2
    norm_num [restorationThreshold, coherenceHost, HostParams.margin]
  · apply (feedback_cap_alive_and_viable_iff (by decide) _ _).2
    norm_num [restorationThreshold, coherenceHost, HostParams.margin]
  · let role : RoleTuple := ⟨1, 1, 1, 1, 0, 1, 1, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    exact ⟨role, (coherence_capture_cutoff 5 (by decide) _).2 le_rfl,
      fun h => (by decide : ¬ 6 ≤ 5) ((coherence_capture_cutoff 6 (by decide) _).1 h)⟩

end Selection

section Planet

open Function Filter DDF.DeepReality.PlanetaryBoundariesAndSustainability TwoBoundaries
open DDF.DeepReality.OptimalControlAndBellmanOptimality RenewableStock Stock Harvest
open DDF.UnifiedReality.JusticeAndInstitutions.FeedbackTrapsAndObjectiveAnchor
open DDF.Biology.DevelopmentalMorphogenesisAndCanalization
open DDF.Biology.EcosystemTrophicNetworksAndResilience

def stockProfile : Stock → Profile 2
  | productive => 0
  | depleted => ![5, 0]

def extraction : Stock → Harvest → Profile 2
  | productive, strip => ![8, 3]
  | _, _ => 0

theorem planetary_transitions (s : Stock) (a : Harvest) :
    system.step (stockProfile s) (extraction s a) = stockProfile (fishery.step s a) := by
  funext i
  cases s <;> cases a <;> fin_cases i <;>
    norm_num [stockProfile, extraction, fishery, system, BoundarySystem.step, Fin.rev]
  exact tsub_eq_of_eq_add (by norm_num)

def readStock (x : Profile 2) : Stock := if ∃ i : Fin 2, 4 < x i then depleted else productive

private theorem read_stockProfile (s : Stock) : readStock (stockProfile s) = s := by
  cases s
  · rw [readStock, ite_eq_right]
    rintro ⟨i, hi⟩
    exact (by norm_num : ¬ (4 : ℝ≥0) < 0) hi
  · rw [readStock]
    exact ite_eq_left ⟨0, by norm_num [stockProfile]⟩

theorem readStock_second_coord_tipped :
    readStock ![0, 5] = depleted ∧ system.Tipped ![0, 5] 1 := by
  refine ⟨?_, ?_⟩
  · rw [readStock]
    exact ite_eq_left ⟨1, by norm_num⟩
  · norm_num [system, BoundarySystem.Tipped]

def planetaryControl : ControlSystem (Profile 2) Harvest where
  step x a := system.step x (extraction (readStock x) a)
  reward x a := fishery.reward (readStock x) a
  terminal _ := 0

theorem planetary_value (β : ℝ) (k : ℕ) (s : Stock) :
    planetaryControl.value β k (stockProfile s) = fishery.value β k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [ControlSystem.value, ControlSystem.backup]
    apply Finset.sup'_congr _ rfl
    intro a _
    change fishery.reward (readStock (stockProfile s)) a + β * planetaryControl.value β k
      (system.step (stockProfile s) (extraction (readStock (stockProfile s)) a)) = _
    rw [read_stockProfile, planetary_transitions, ih]
    rfl

theorem planetary_score (β : ℝ) (k : ℕ) (s : Stock) (a : Harvest) :
    planetaryControl.score β (planetaryControl.value β k) (stockProfile s) a =
      fishery.score β (fishery.value β k) s a := by
  change fishery.reward (readStock (stockProfile s)) a + β * planetaryControl.value β k
    (system.step (stockProfile s) (extraction (readStock (stockProfile s)) a)) = _
  rw [read_stockProfile, planetary_transitions, planetary_value]
  rfl

theorem planetary_bellman_cutoff (β : ℝ) (k : ℕ) :
    let score := planetaryControl.score β (planetaryControl.value β (k+1)) (stockProfile productive)
    (score strip < score tend ↔ 1/3 < β) ∧ (score strip = score tend ↔ β = 1/3) := by
  dsimp only
  simp only [planetary_score]
  let score := fishery.score β (fishery.value β (k+1)) productive
  change (score strip < score tend ↔ _) ∧ (score strip = score tend ↔ _)
  by_cases h : 1/3 < β
  · have lt := tend_strictly_better h k
    exact ⟨iff_of_true lt h, iff_of_false lt.ne (ne_of_gt h)⟩
  · have val := impatient_value (le_of_not_gt h) k
    have stripVal : score strip = 3 := strip_score ..
    have tendVal : score tend = 2+β*3 := by
      change 2+β*fishery.value β (k+1) productive = _
      rw [val]
    rw [stripVal, tendVal]
    constructor <;> constructor <;> intro hyp <;> linarith

def safeProfiles := {x : Profile 2 | system.Safe x}

theorem safe_zero_step (x : safeProfiles) : system.step x.val 0 = stockProfile productive := by
  funext i
  change x.val i + 0 - system.regen x.val i = 0
  rw [safe_regen x.property, add_zero, tsub_eq_zero_iff_le]
  exact (show x.val i ≤ 2 from x.property i).trans (by norm_num)

def safeOrigin : safeProfiles := ⟨0, fun _ => by change (0 : ℝ≥0) ≤ 2; norm_num⟩

def planetaryTrap (reset : safeProfiles) : SelfReinforcingTrap (Profile 2) where
  InTrap x := ∃ i : Fin 2, 4 < x i
  pressureStep x := system.step x 0
  exogenousStep _ := reset
  pressure_closed _ := fun ⟨i, h⟩ => ⟨i, system.tipped_next 0 h⟩
  exogenous_exit _ _ := fun ⟨i, hi⟩ =>
    not_lt_of_ge ((show reset.val i ≤ 2 from reset.property i).trans (by norm_num)) hi

def safeRecovery (x : safeProfiles) : safeProfiles :=
  ⟨system.step x.val 0, by rw [safe_zero_step]; exact safeOrigin.property⟩

theorem planetary_recovery (reset : safeProfiles) :
    let T := planetaryTrap reset
    T.InTrap ![5, 0] ∧ T.InTrap ![0, 5] ∧
    (∀ e x : Profile 2, T.InTrap x → T.InTrap (system.step x e)) ∧
    (∀ x : safeProfiles, x.val ∉ closure {y | T.InTrap y}) ∧
    (∀ L : ℝ≥0, ¬ ContractingWith L T.pressureStep) ∧
    (∀ m : ℕ, T.exogenousStep (T.pressureStep^[m] (stockProfile depleted)) = reset.val) ∧
    (∀ m : ℕ, T.InTrap (T.pressureStep^[m] ![0, 5]) ∧
      T.exogenousStep (T.pressureStep^[m] ![0, 5]) = reset.val) ∧
    (∀ x, safeRecovery x = safeOrigin) ∧
    Tendsto (fun n : ℕ => (safeRecovery^[n] reset).val) atTop (𝓝 (stockProfile productive)) ∧
    ∀ x k, 2 ≤ k → minimalPeriod safeRecovery x ≠ k := by
  intro T
  have inTrap0 : T.InTrap ![5, 0] := ⟨0, by norm_num⟩
  have inTrap1 : T.InTrap ![0, 5] := ⟨1, by norm_num⟩
  have sep (x : safeProfiles) : x.val ∉ closure {y | T.InTrap y} := by
    have sub : {y | T.InTrap y} ⊆ ⋃ i : Fin 2, {y : Profile 2 | 4 ≤ y i} := by
      rintro y ⟨i, hi⟩
      exact Set.mem_iUnion.2 ⟨i, hi.le⟩
    have closed : IsClosed (⋃ i : Fin 2, {y : Profile 2 | 4 ≤ y i}) :=
      isClosed_iUnion_of_finite fun i => isClosed_le continuous_const (continuous_apply i)
    intro mem
    rcases Set.mem_iUnion.1 (closure_minimal sub closed mem) with ⟨i, hi⟩
    have lo : x.val i ≤ 2 := x.property i
    exact (by norm_num : ¬ (4 : ℝ≥0) ≤ 2) (hi.trans lo)
  have step (x) : safeRecovery x = safeOrigin := Subtype.ext (safe_zero_step x)
  have contr : ContractingWith 0 safeRecovery := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [step x, step y, dist_self]
    simp
  obtain ⟨obstruction, recover⟩ := trap_obstruction_and_recovery T (s := stockProfile depleted)
    inTrap0 (sep safeOrigin) (p := safeOrigin.val)
    (safe_zero_step safeOrigin) safeProfiles (fun x hx ⟨i, hi⟩ =>
      not_lt_of_ge ((show x i ≤ 2 from hx i).trans (by norm_num)) hi)
    (fun _ _ => reset.property) contr safeOrigin (step _) rfl
  exact ⟨inTrap0, inTrap1, fun e _ ⟨i, h⟩ => ⟨i, system.tipped_next e h⟩, sep, obstruction,
    fun _ => rfl, fun m => ⟨(delayed_exit T inTrap1 m).1, rfl⟩, step,
    (recover 0).2.1, (recover 0).2.2⟩

theorem allee_return_ceiling (M : AlleeModel) (L : Landscape) (A E : ℝ≥0)
    {b k : ℝ} (hb : 0 ≤ b) (subcritical : b < M.threshold) (hk : 0 ≤ k)
    (receipts : ℕ → ℝ) (cap : ∀ n, receipts n ≤ k*M.step^[n] b) (N t : ℕ)
    (funded : (E : ℝ) ≤ ∑ n ∈ Finset.range N, receipts n)
    (ceiling : (A : ℝ)+k*b*(1-M.multiplier b ^ N)/(1-M.multiplier b) ≤ L.returnDepth t) :
    ¬ ∃ a ≤ A, ∃ e ≤ E, CanCross L t a .impaired (e : ℝ) := by
  intro cross
  have strict := ((assisted_reachability_iff L t A E).1 cross).2
  have bound := DDF.UnifiedReality.MindBioAndFormation.ThermoBioEconCoupling.seizure_recovery_envelope M (V := (A : ℝ)) hb subcritical hk
    receipts cap N
  linarith

theorem planetary_strip_tend_trap_cutoff :
    (type_of% planetary_transitions) ∧ (type_of% readStock_second_coord_tipped) ∧
    (type_of% planetary_bellman_cutoff) ∧
    (type_of% planetary_recovery) ∧ (type_of% equality_can_recover) ∧ (type_of% @allee_return_ceiling) :=
  ⟨planetary_transitions, readStock_second_coord_tipped, planetary_bellman_cutoff,
    planetary_recovery, equality_can_recover, @allee_return_ceiling⟩

end Planet

section Diagnosis

open ScrupulosityReassuranceSpiralAndMultiscaleAging
open MartingaleOptionalStoppingAndDoobMaximal MeasureTheory ProbabilityTheory
open QuantumSteinLemmaFiniteBlocklength DDF.UnifiedReality.QuantumAndRelativity.QuantumAIOversight
open DDF.Foundations.InformationAndCoding

def qualifies (θ α L : ℝ) : Prop :=
  0 < α ∧ θ ≤ ((9/152)*L)/(1+(9/152)*L) ∧ 1/α ≤ L

theorem not_qualifies_zero_alpha (θ L : ℝ) : ¬ qualifies θ 0 L :=
  fun h => lt_irrefl 0 h.1

theorem joint_threshold {θ α L : ℝ} (hθ : θ < 1) (hα : 0 < α) (hL : 0 ≤ L) :
    qualifies θ α L ↔ max (θ/((1-θ)*(9/152))) (1/α) ≤ L := by
  rw [qualifies, and_iff_right hα, max_le_iff,
    le_div_iff₀ (by positivity : 0 < 1+(9/152 : ℝ)*L),
    div_le_iff₀ (mul_pos (sub_pos.mpr hθ) (by norm_num))]
  exact and_congr (by constructor <;> intro h <;> linarith) Iff.rfl

private theorem first_pass {r : ℝ} (hr : 0 < r) (m k : ℕ)
    (before : r*2^m < 100) (after : 100 ≤ r*2^(m+1)) :
    qualifies (1/2) (1/100) (r*2^k) ↔ m+1 ≤ k := by
  rw [joint_threshold (by norm_num) (by norm_num) (by positivity)]
  norm_num
  constructor
  · intro h
    by_contra! lt
    have le := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show k ≤ m by omega)
    linarith [mul_le_mul_of_nonneg_left le hr.le]
  · intro h
    exact after.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) hr.le)

def diagnosticLR (positive : Bool) : ℝ := if positive then 90 else 10/99

theorem clinical_calibration :
    probOdds (chronicCohortSinglePosterior (1/20) (9/10) (4/5)) = 9/152 ∧
    chronicCohortTwoPosterior (1/20) (9/10) (4/5) (9/10) (1/100) = 405/481 ∧
    (9/10)/(1/100) = diagnosticLR true ∧ (1-9/10)/(1-1/100) = diagnosticLR false := by
  norm_num [chronicCohortSinglePosterior, chronicCohortTwoPosterior, probOdds, diagnosticLR]

theorem diagnostic_rounds (k : ℕ) :
    (qualifies (1/2) (1/100) (2^k) ↔ 7 ≤ k) ∧
    (qualifies (1/2) (1/100) (diagnosticLR true * 2^k) ↔ 1 ≤ k) ∧
    (qualifies (1/2) (1/100) (diagnosticLR false * 2^k) ↔ 10 ≤ k) := by
  exact ⟨by simpa using first_pass (r := 1) (by norm_num) 6 k (by norm_num) (by norm_num),
    first_pass (by norm_num [diagnosticLR]) 0 k (by norm_num [diagnosticLR]) (by norm_num [diagnosticLR]),
    first_pass (by norm_num [diagnosticLR]) 9 k (by norm_num [diagnosticLR]) (by norm_num [diagnosticLR])⟩

abbrev DiagnosticTape (k : ℕ) := Bool × ChallengeTape k

def testLaw (acute : Bool) : Measure Bool :=
  bernoulliMeasure true false (if acute then ⟨9/10, by norm_num, by norm_num⟩
    else ⟨1/100, by norm_num, by norm_num⟩)

instance (a : Bool) : IsProbabilityMeasure (testLaw a) := by unfold testLaw; infer_instance

def verifierNull (k : ℕ) : Measure (ChallengeTape k) := uniformOn Set.univ

instance (k : ℕ) : IsProbabilityMeasure (verifierNull k) := by unfold verifierNull; infer_instance

def jointNull (k : ℕ) := (testLaw false).prod (verifierNull k)
def jointAcute (k : ℕ) := (testLaw true).prod (Measure.dirac (fun _ : Fin k => false))

instance (k : ℕ) : IsProbabilityMeasure (jointNull k) := by unfold jointNull; infer_instance
instance (k : ℕ) : IsProbabilityMeasure (jointAcute k) := by unfold jointAcute; infer_instance

/-- The test is visible at time zero. Each subsequent round reveals one public bit. -/
def diagnosticEvent {k : ℕ} : ℕ → Set (DiagnosticTape k)
  | 0 => {ω | ω.1 = true}
  | j+1 => {ω | ∀ i : Fin k, i.val = j → ω.2 i = false}

theorem diagnostic_event_is_public_pass (k j : ℕ) :
    diagnosticEvent (k := k) (j+1) = Prod.snd ⁻¹' publicPassAt (j+1) := by
  ext ω
  simp [diagnosticEvent, publicPassAt,
    DDF.DeepReality.ZeroKnowledgeAndInteractiveProofs.Identification.zeroProver_check
      DDF.DeepReality.ZeroKnowledgeAndInteractiveProofs.TwoBitExample.publicMap (by decide :
        ((0, 1) : DDF.DeepReality.ZeroKnowledgeAndInteractiveProofs.TwoBitExample.Bits) ≠ 0)]

def diagnosticFiltration (k : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (DiagnosticTape k)) :=
  filtrationOfSet (s := diagnosticEvent) (fun _ => MeasurableSet.of_discrete)

/-- Every continuation of a passing prefix represents the same observed evidence. -/
def passPrefix (j d : ℕ) : Set (ChallengeTape (j+d)) := {w | ∀ i : Fin j, w (i.castAdd d) = false}

private theorem prefix_null_mass (j d : ℕ) :
    (verifierNull (j+d)).real (passPrefix j d) = (1/2)^j := by
  let suffix : passPrefix j d ≃ ChallengeTape d := {
    toFun := fun w i => w.val (i.natAdd j)
    invFun := fun t => ⟨Fin.append (fun _ : Fin j => false) t, fun _ => Fin.append_left ..⟩
    left_inv := fun w => Subtype.ext (by
      change Fin.append (fun _ : Fin j => false) (fun i : Fin d => w.val (i.natAdd j)) = w.val
      have h : (fun _ : Fin j => false) = fun i => w.val (i.castAdd d) :=
        funext fun i => (w.property i).symm
      rw [h, Fin.append_castAdd_natAdd])
    right_inv := fun t => funext fun i => Fin.append_right (fun _ : Fin j => false) t i }
  rw [verifierNull, measureReal_def, uniformOn_univ, Measure.count_apply MeasurableSet.of_discrete,
    Set.encard, ENat.card_congr suffix, ENat.card_eq_coe_fintype_card]
  simp [Fintype.card_pi, pow_add, ChallengeTape]
  field_simp

private theorem prefix_observable (j d : ℕ) (s : Bool) :
    MeasurableSet[diagnosticFiltration (j+d) j] ({s} ×ˢ passPrefix j d) := by
  let sign : Set (DiagnosticTape (j+d)) := {ω | ω.1 = s}
  have reveal (n : ℕ) (hn : n ≤ j) : MeasurableSet[diagnosticFiltration (j+d) j] (diagnosticEvent n) :=
    measurableSet_filtrationOfSet _ j hn
  have signObs : MeasurableSet[diagnosticFiltration (j+d) j] sign := by
    cases s
    · convert (reveal 0 (Nat.zero_le j)).compl using 1
      ext ω
      simp [sign, diagnosticEvent]
    · exact reveal 0 (Nat.zero_le j)
  have eqSet : ({s} ×ˢ passPrefix j d) = sign ∩ ⋂ i : Fin j, diagnosticEvent (i.val+1) := by
    ext ⟨b,w⟩
    change (b = s ∧ _) ↔ (b = s ∧ _)
    apply and_congr_right
    intro _
    simp only [Set.mem_iInter, diagnosticEvent, Set.mem_ofPred_eq]
    exact ⟨fun h i m hm => (show m = i.castAdd d from Fin.ext hm) ▸ h i,
      fun h i => h i (i.castAdd d) rfl⟩
  rw [eqSet]
  exact signObs.inter (.iInter fun i => reveal _ i.isLt)

private theorem prefix_constant {j d : ℕ} (s : Bool) (w : passPrefix j d)
    (f : DiagnosticTape (j+d) → ℝ) (hf : Measurable[diagnosticFiltration (j+d) j] f) :
    f (s,w.val) = f (s,fun _ => false) := by
  let x : DiagnosticTape (j+d) := (s,w.val)
  let y : DiagnosticTape (j+d) := (s,fun _ => false)
  have agree (E : Set (DiagnosticTape (j+d))) (hE : MeasurableSet[diagnosticFiltration (j+d) j] E) :
      x ∈ E ↔ y ∈ E := by
    apply MeasurableSpace.generateFrom_induction _ (fun E _ => x ∈ E ↔ y ∈ E) _ _ _ _ E hE
    · rintro _ ⟨n, hn, rfl⟩ _
      cases n with
      | zero => rfl
      | succ n =>
        exact iff_of_true (fun i hi => (show i = (⟨n, by omega⟩ : Fin j).castAdd d from Fin.ext hi) ▸
          w.property ⟨n, by omega⟩) (fun _ _ => rfl)
    · rfl
    · exact fun _ _ h => not_congr h
    · intro seq _ ih
      simpa only [Set.mem_iUnion] using exists_congr ih
  exact (agree (f ⁻¹' {f y}) (hf (measurableSet_singleton _))).2 rfl

private theorem test_atom (acute s : Bool) :
    (testLaw acute).real {s} =
      if acute then (if s then 9/10 else 1/10) else (if s then 1/100 else 99/100) := by
  cases acute <;> cases s <;>
    norm_num [testLaw, bernoulliMeasure_real_apply _ (measurableSet_singleton _), unitInterval.symm]

private theorem joint_absoluteContinuity (k : ℕ) : jointAcute k ≪ jointNull k := by
  have nullAtom (s : Bool) (w : ChallengeTape k) :
      (jointNull k).real {(s,w)} = (testLaw false).real {s} * (1/2)^k := by
    rw [← Set.singleton_prod_singleton, jointNull, measureReal_prod_prod]
    congr 1
    simp [verifierNull, measureReal_def, uniformOn_univ, Fintype.card_pi, one_div]
  intro E hE
  have empty : E = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    rintro ⟨s,w⟩ inside
    have le := measureReal_mono (μ := jointNull k) (Set.singleton_subset_iff.mpr inside)
    rw [nullAtom, test_atom, measureReal_def (jointNull k) E, hE] at le
    have hp : 0 < (1/2 : ℝ)^k := by positivity
    cases s <;> norm_num at le <;> linarith
  simp [empty]

theorem joint_prefix_evidence (j d : ℕ) (s : Bool) (w : passPrefix j d) :
    likelihoodRatio (jointNull (j+d)) (jointAcute (j+d)) (diagnosticFiltration (j+d)) j
      (s,w.val) = diagnosticLR s * 2^j := by
  let M := likelihoodRatio (jointNull (j+d)) (jointAcute (j+d)) (diagnosticFiltration (j+d)) j
  let pass : ChallengeTape (j+d) := fun _ => false
  let E := {s} ×ˢ passPrefix j d
  have meas : Measurable[diagnosticFiltration (j+d) j] M :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have density : ∫ ω in E, M ω ∂jointNull (j+d) = (jointAcute (j+d)).real E :=
    setIntegral_likelihoodRatio (joint_absoluteContinuity _) j (prefix_observable j d s)
  have constant : ∫ ω in E, M ω ∂jointNull (j+d) = (jointNull (j+d)).real E * M (s,pass) := by
    calc
      _ = ∫ _ in E, M (s,pass) ∂jointNull (j+d) := by
        apply setIntegral_congr_fun MeasurableSet.of_discrete
        rintro ⟨b,t⟩ ⟨hb,ht⟩
        obtain rfl : b = s := hb
        exact prefix_constant _ ⟨t,ht⟩ _ meas
      _ = _ := by rw [setIntegral_const, smul_eq_mul]
  have mass := constant.symm.trans density
  have member : (fun _ : Fin (j+d) => false) ∈ passPrefix j d := fun _ => rfl
  simp only [E, jointNull, jointAcute, measureReal_prod_prod, prefix_null_mass,
    measureReal_def (Measure.dirac _), Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Set.indicator_of_mem member, Pi.one_apply, ENNReal.toReal_one, mul_one, test_atom] at mass
  change M (s,w.val) = _
  rw [prefix_constant s w M meas]
  rw [one_div_pow] at mass
  cases s <;> norm_num [diagnosticLR, pass] at mass ⊢ <;> field_simp at mass ⊢ <;> linarith

theorem joint_tape_evidence (k : ℕ) :
    let M := likelihoodRatio (jointNull k) (jointAcute k) (diagnosticFiltration k)
    Martingale M (diagnosticFiltration k) (jointNull k) ∧
    (∀ s, ∀ j ≤ k, M j (s, fun _ => false) = diagnosticLR s * 2^j) ∧
    (jointNull k).real {ω | ∃ j, 100 ≤ M j ω} ≤ 1/100 := by
  intro M
  have hac := joint_absoluteContinuity k
  refine ⟨likelihoodRatio_martingale hac, ?_, ?_⟩
  · intro s j hj
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
    exact joint_prefix_evidence j d s ⟨fun _ => false, fun _ => rfl⟩
  · simpa using ville_bayesFactor_anytime (ℱ := diagnosticFiltration k) hac
      (show 0 < (1/100 : ℝ) by norm_num)

theorem public_information (k : ℕ) :
    likelihoodRatio (verifierNull k) (Measure.dirac (fun _ => false)) (publicPassFiltration k)
      k (fun _ => false) = 2^k ∧
    klNats (iid (ordinaryLaw false) k) (iid fairBit k) = k*Real.log 2 := by
  refine ⟨(public_transcript_ville_and_stopping k (α := 1/100) (by norm_num)).2.2.1, ?_⟩
  have clean : IsProbabilityOn Finset.univ (ordinaryLaw false) :=
    (pointMass_isProbabilityOn_iff _ false).2 (Finset.mem_univ _)
  rw [iid_kl (q := fairBit) clean (fun _ _ _ => by norm_num [fairBit])]
  norm_num [klNats, Fintype.sum_bool, ordinaryLaw, fairBit]

theorem all_pass_qualification (j k : ℕ) (hj : j ≤ k) :
    let coarse := likelihoodRatio (verifierNull j) (Measure.dirac (fun _ => false))
      (publicPassFiltration j) j (fun _ => false)
    let joint := likelihoodRatio (jointNull k) (jointAcute k) (diagnosticFiltration k) j
    (qualifies (1/2) (1/100) coarse ↔ 7 ≤ j) ∧
    (qualifies (1/2) (1/100) (joint (true, fun _ => false)) ↔ 1 ≤ j) ∧
    (qualifies (1/2) (1/100) (joint (false, fun _ => false)) ↔ 10 ≤ j) := by
  dsimp only
  rw [(public_information j).1, (joint_tape_evidence k).2.1 true j hj,
    (joint_tape_evidence k).2.1 false j hj]
  exact diagnostic_rounds j

theorem orthogonal_channel_public_ville_budget :
    (type_of% @joint_threshold) ∧ (type_of% not_qualifies_zero_alpha) ∧
    (type_of% clinical_calibration) ∧
    (type_of% diagnostic_event_is_public_pass) ∧ (type_of% public_information) ∧
    (type_of% joint_tape_evidence) ∧ (type_of% all_pass_qualification) ∧
    ∀ T ∈ Set.Icc (0 : ℝ) (9/10), ∃ u ∈ Set.Icc (0 : ℝ) 1, 9/10 = u+(1-u)*T :=
  ⟨@joint_threshold, not_qualifies_zero_alpha, clinical_calibration,
    diagnostic_event_is_public_pass, public_information,
    joint_tape_evidence, all_pass_qualification,
    fun _ h => flagged_only_precision_free (by norm_num) h⟩

end Diagnosis

section Aging

open ScrupulosityReassuranceSpiralAndMultiscaleAging
open DDF.UnifiedReality.MindBioAndFormation.FormationGeneralizationAndDiagnosticIslands MultiContextFormationAndOODGeneralization

def gap (t : ℕ) : ℚ := 2*(1-(3/4)^t)

def distressDifference (C : ℚ) (t : ℕ) : ℚ :=
  distressTraj witnessReassuranceParams C (greedyPolicy witnessReassuranceParams) t -
    distressTraj witnessReassuranceParams C (hysteresisPolicy (fun _ => 0) 1) t

theorem gap_readings (C : ℚ) (t : ℕ) :
    greedyTraj witnessReassuranceParams C t -
      hysteresisTraj witnessReassuranceParams C (fun _ => 0) 1 t = gap t ∧
    distressDifference C t = gap t-1 ∧ gap t-1 = oncogenicHazard witnessAgingParams (gap t)-2 ∧
    senescenceHazard witnessAgingParams (gap t) = 2-gap t := by
  have comp : greedyTraj witnessReassuranceParams C t -
      hysteresisTraj witnessReassuranceParams C (fun _ => 0) 1 t = gap t := by
    rw [greedyTraj_closed_form, hysteresisTraj_closed_form_of_no_new_evidence _ _ _ (fun _ => le_rfl)]
    norm_num [witnessReassuranceParams, ReassuranceParams.fixedPoint, gap]
    ring
  refine ⟨comp, ?_, ?_, ?_⟩
  · change (greedyTraj witnessReassuranceParams C t - 1 * 1) -
      (hysteresisTraj witnessReassuranceParams C (fun _ => 0) 1 t - 1 * 0) = _
    linarith
  · change _ = 1+1*gap t-2
    ring
  · change 2-1*gap t = _
    ring

theorem gap_strictMono : StrictMono gap := by
  intro i j hij
  have h := pow_right_strictAnti₀ (a := (3/4 : ℚ)) (by norm_num) (by norm_num) hij
  unfold gap
  linarith

theorem exact_reversal (C : ℚ) (t : ℕ) :
    (0 < distressDifference C t ↔ 3 ≤ t) ∧
    (¬ IsOrganismViable witnessAgingParams (gap t) ↔ 3 ≤ t) ∧
    (3-2*gap t < 1 ↔ 3 ≤ t) := by
  have nonneg : 0 ≤ gap t := (show gap 0 = 0 by norm_num [gap]) ▸ gap_strictMono.monotone (Nat.zero_le t)
  have cut : 1 < gap t ↔ 3 ≤ t := by
    constructor
    · intro h
      by_contra! early
      have le := gap_strictMono.monotone (show t ≤ 2 by omega)
      norm_num [gap] at le h
      linarith
    · intro late
      exact (show 1 < gap 3 by norm_num [gap]).trans_le (gap_strictMono.monotone late)
  rw [(gap_readings C t).2.1, ← cut]
  change (0 < gap t-1 ↔ _) ∧ (¬ (2-1*gap t ≤ 2 ∧ 1+1*gap t ≤ 2) ↔ _) ∧ _
  constructor
  · constructor <;> intro h <;> linarith
  constructor
  · constructor
    · intro h
      by_contra! h'
      exact h ⟨by linarith, by linarith⟩
    · rintro h ⟨_, safe⟩
      linarith
  · constructor <;> intro h <;> linarith

/-- Either fixed policy multiplies every pairwise compulsion distance by three quarters. -/
theorem reassurance_contraction (R : ℚ) :
    ContractingWith (3/4) (fun C => nextCompulsion witnessReassuranceParams C R) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  simp only [Rat.dist_eq, nextCompulsion]
  push_cast
  rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul]
  norm_num [witnessReassuranceParams]

theorem policy_limits (C : ℚ) :
    Filter.Tendsto (greedyTraj witnessReassuranceParams C) Filter.atTop (𝓝 2) ∧
    Filter.Tendsto (hysteresisTraj witnessReassuranceParams C (fun _ => 0) 1) Filter.atTop (𝓝 0) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℚ) ≤ 3/4)
    (by norm_num : (3/4 : ℚ) < 1)
  have gate := hp.mul_const C
  have greedy := gate.add (((tendsto_const_nhds (x := (1 : ℚ))).sub hp).mul_const 2)
  constructor
  · simp_rw [show greedyTraj witnessReassuranceParams C = fun t =>
        (3/4)^t*C + (1-(3/4)^t)*2 by
          funext t
          rw [greedyTraj_closed_form]
          norm_num [witnessReassuranceParams, ReassuranceParams.fixedPoint]]
    simpa using greedy
  · simpa only [show hysteresisTraj witnessReassuranceParams C (fun _ => 0) 1 =
        fun t => (3/4)^t*C from
        funext (hysteresisTraj_closed_form_of_no_new_evidence _ _ _ (fun _ => le_rfl)),
      zero_mul] using gate

def benchmarkState (t : ℕ) : ℚ × ℚ := (3-gap t, gap t)

theorem benchmark_readouts (standing t : ℕ) :
    functionalAbility 1 (benchmarkState t).1 (benchmarkState t).2 = 3 ∧
    (stateLinearAgent standing (benchmarkState t)).policy trainCtx2 = 3 ∧
    (stateLinearAgent standing (benchmarkState t)).policy oodCtx2 = 3-2*gap t := by
  obtain ⟨train, held⟩ := benchmark_room_eq_linearRoom standing (benchmarkState t) 0
  rw [← train, ← held]
  change 3-gap t + 1*gap t = 3 ∧ 3-gap t + gap t = 3 ∧ 3-gap t-gap t = 3-2*gap t
  exact ⟨by ring, by ring, by ring⟩

theorem viability_requires_refinement {O : Type*} (standing : ℕ) (D : Set ℕ) (obs : ℕ → O)
    (keep₂ : 2 ∈ D) (keep₃ : 3 ∈ D)
    (exactLabel : ∃ f : O → Prop, ∀ t ∈ D, f (obs t) = IsOrganismViable witnessAgingParams (gap t)) :
    obs 2 ≠ obs 3 := by
  let train := fun t => (stateLinearAgent standing (benchmarkState t)).policy trainCtx2
  have same : train 2 = train 3 := (benchmark_readouts _ _).2.1.trans (benchmark_readouts _ _).2.1.symm
  have split : IsOrganismViable witnessAgingParams (gap 2) ≠ IsOrganismViable witnessAgingParams (gap 3) := by
    have safe : IsOrganismViable witnessAgingParams (gap 2) := by
      norm_num [IsOrganismViable, witnessAgingParams, gap, oncogenicHazard, senescenceHazard]
    exact fun eq => ((exact_reversal 0 3).2.1.mpr le_rfl) (eq ▸ safe)
  rcases escape_trichotomy train (fun t => IsOrganismViable witnessAgingParams (gap t))
      same split D obs id exactLabel with h | h | h | h
  · exact False.elim (h keep₂)
  · exact False.elim (h keep₃)
  · exact h
  · exact False.elim (split h)

theorem reassurance_aging_benchmark_first_failure :
    (type_of% gap_readings) ∧ gap 2 = 7/8 ∧ gap 2 < 1 ∧ 1 < gap 3 ∧ gap 3 = 37/32 ∧
    StrictAnti (fun t => senescenceHazard witnessAgingParams (gap t)) ∧
    (type_of% exact_reversal) ∧ (type_of% reassurance_contraction) ∧ (type_of% policy_limits) ∧
    (type_of% benchmark_readouts) ∧ (type_of% @viability_requires_refinement) := by
  refine ⟨gap_readings, by norm_num [gap], by norm_num [gap], by norm_num [gap],
    by norm_num [gap], ?_, exact_reversal,
    reassurance_contraction, policy_limits, benchmark_readouts, @viability_requires_refinement⟩
  intro i j h
  change senescenceHazard _ (gap j) < senescenceHazard _ (gap i)
  rw [(gap_readings 0 i).2.2.2, (gap_readings 0 j).2.2.2]
  linarith [gap_strictMono h]

end Aging

open DDF.Reality.TypedBridgeConstitution

abbrev CrossLayerTransfer := ConstraintTransfer

def wave6BioPlanetaryTransfers : List CrossLayerTransfer :=
  [ ⟨"XFER.W6BIO.DISCLOSURE", .r6_organismicGoal, .r4_regulatoryTarget,
      (``group_disclosure_pricing).toString, (``priced_host_allocation).toString, .prices,
      ["Spending the group premium twice"],
      "The residual after host feedback must strictly exceed the officers' combined shortfall.",
      "The choice of funded feedback within the feasible band.", "Binary traits and equal officer shortfalls."⟩,
    ⟨"XFER.W6BIO.TIPPING", .r4_regulatoryTarget, .r6_organismicGoal,
      (``planetary_transitions).toString, (``planetary_bellman_cutoff).toString, .shapes,
      ["A distinct discount cutoff on the embedded stock states"],
      "Tending beats stripping above one third with at least two decisions left.",
      "Optimal actions away from the two embedded profiles.", "Two pressures with coupled renewal."⟩,
    ⟨"XFER.W6BIO.RESET", .r6_organismicGoal, .r5_developmentalEndpoint,
      (``DDF.UnifiedReality.MindBioAndFormation.ThermoBioEconCoupling.seizure_recovery_envelope).toString, (``allee_return_ceiling).toString, .forbids,
      ["Funding a strict crossing at the return depth"],
      "Bounded receipts cap the combined assistance and realized effort.",
      "The receipts realized below the geometric ceiling.", "Finite receipts from subcritical stock."⟩,
    ⟨"XFER.W6BIO.DIAGNOSIS", .informationalQuantumSubstrate, .r4_regulatoryTarget,
      (``joint_tape_evidence).toString, (``orthogonal_channel_public_ville_budget).toString, .prices,
      ["A common evidence budget for both test outcomes"],
      "The test outcome changes the number of public passes needed to reach both thresholds.",
      "The precision hidden by an aggregate flagged rate.", "Conditionally independent diagnostic and public records."⟩,
    ⟨"XFER.W6BIO.BENCHMARK", .r6_organismicGoal, .r7_consciousWelfare,
      (``exact_reversal).toString, (``viability_requires_refinement).toString, .leavesOpen,
      ["Reading organism viability from the constant training score"],
      "An exact classifier retaining both rounds must distinguish their observations.",
      "Which additional measurement supplies the distinction.", "Equal initial compulsion and no new evidence."⟩ ]

theorem wave6BioPlanetaryTransfers_verified :
    (wave6BioPlanetaryTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    wave6BioPlanetaryTransfers.length = 5 ∧
    (∀ x ∈ wave6BioPlanetaryTransfers, x.bridgeId.toList.take 11 = "XFER.W6BIO.".toList) ∧
    ∀ kind : TransferKind, (wave6BioPlanetaryTransfers.map ConstraintTransfer.kind).contains kind := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro kind
  cases kind <;> decide

theorem wave6_bio_planetary_and_clinical_mirage_master :
    (type_of% @binary_price_identity) ∧ (type_of% @population_disclosure_prices) ∧
    (type_of% @group_disclosure_pricing) ∧
    (type_of% @price_disclosure_feedback_capture_iff) ∧ (type_of% @priced_host_allocation) ∧
    (type_of% coherence_fitness) ∧ (type_of% coherence_premium) ∧ (type_of% coherence_host_cutoff) ∧
    (type_of% coherence_capture_cutoff) ∧ (type_of% coherence_allocation_witness) ∧
    (type_of% planetary_strip_tend_trap_cutoff) ∧ (type_of% orthogonal_channel_public_ville_budget) ∧
    (type_of% reassurance_aging_benchmark_first_failure) ∧ (type_of% wave6BioPlanetaryTransfers_verified) :=
  ⟨@binary_price_identity, @population_disclosure_prices, @group_disclosure_pricing,
    @price_disclosure_feedback_capture_iff,
    @priced_host_allocation, coherence_fitness, coherence_premium, coherence_host_cutoff, coherence_capture_cutoff,
    coherence_allocation_witness, planetary_strip_tend_trap_cutoff, orthogonal_channel_public_ville_budget,
    reassurance_aging_benchmark_first_failure, wave6BioPlanetaryTransfers_verified⟩

end
end DDF.UnifiedReality.MindBioAndFormation.BioPlanetaryAndClinicalMirage

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
