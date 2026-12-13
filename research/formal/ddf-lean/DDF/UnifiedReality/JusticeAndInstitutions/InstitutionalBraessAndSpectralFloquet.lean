/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.Foundations.WeightedSpectralAndBlockRayleigh
import DDF.Foundations.FiniteIncidenceComplex
import DDF.Foundations.DiscreteAffineDynamics
import DDF.UnifiedReality.JusticeAndInstitutions.FederatedCovenantNetworksVsExtractiveEmpires
import DDF.UnifiedReality.CombinatoricsAndGraphs.ElectricalStemmaticsAppealsSiloAndPinning
import DDF.UnifiedReality.CombinatoricsAndGraphs.SheafCohomologyBraessBorelCantelliAndSpeedLimit
import DDF.UnifiedReality.JusticeAndInstitutions.JubileeHodgeAndExtraNos
import DDF.UnifiedReality.MetaphysicsAndTheology.NonCoerciveSpiritIndwellingAndSanctification
import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDimensionHomologyAndGroundingGL
import DDF.Reality.TypedBridgeConstitution
import DDF.Meta.KernelHygieneAndVacuityAudit

/-! Institutional disclosure, pinning, and finite incidence in systems theology. -/

namespace DDF.UnifiedReality.JusticeAndInstitutions.InstitutionalBraessAndSpectralFloquet

open Matrix Filter
open scoped BigOperators Matrix Topology
open DDF.Foundations.WeightedSpectralAndBlockRayleigh
open DDF.Foundations.DiscreteAffineDynamics
open DDF.Foundations.FiniteIncidenceComplex
open DDF.FrontierDiscovery.GraphColoringChromaticPolynomialAndLovaszBounds
open DDF.FrontierDiscovery.SpectralGraphExpanderMixingAndCheegerBounds
open DDF.FrontierDiscovery.InteriorBosonicEPNIAndDirichletToNeumannInversion (dtnMap)
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness (Wiring)
open DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDimensionHomologyAndGroundingGL
open DDF.UnifiedReality.CombinatoricsAndGraphs.RamanujanHalfCutExpanderRoutingAndHallLenses
open DDF.UnifiedReality.JusticeAndInstitutions.ContingentKImplementationAndStochasticRuin
open DDF.UnifiedReality.JusticeAndInstitutions.MultiGenerationalInstitutionalAntiDecay
open DDF.UnifiedReality.JusticeAndInstitutions.FederatedCovenantNetworksVsExtractiveEmpires
open DDF.UnifiedReality.CombinatoricsAndGraphs.ElectricalStemmaticsAppealsSiloAndPinning
open DDF.UnifiedReality.CombinatoricsAndGraphs.SheafCohomologyBraessBorelCantelliAndSpeedLimit (stemmaCrossingSheaf)
open DDF.UnifiedReality.JusticeAndInstitutions.JubileeHodgeAndExtraNos
open DDF.UnifiedReality.MetaphysicsAndTheology.NonCoerciveSpiritIndwellingAndSanctification
open DDF.Reality.TypedBridgeConstitution
open DDF.Meta.KernelHygieneAndVacuityAudit

noncomputable section

/-! ## Disclosure to a concealing hub -/

/-- Office vertices are successors. Vertex zero is the concealing hub. -/
abbrev detachedFederation := ramanujan28.map (Fin.succEmb 28)
abbrev linkedFederation : SimpleGraph (Fin 29) :=
  detachedFederation ⊔ SimpleGraph.fromRel (fun i j => i = 0 ∧ j = 1)

noncomputable local instance : DecidableRel detachedFederation.Adj := Classical.decRel _

private theorem detached_no_hub (i : Office) : ¬ detachedFederation.Adj 0 i.succ := by
  rw [SimpleGraph.map_adj]
  rintro ⟨u, _, _, h, _⟩
  exact Fin.succ_ne_zero u h

private theorem hub_link (i : Office) : linkedFederation.Adj 0 i.succ ↔ i = 0 := by
  change detachedFederation.Adj 0 i.succ ∨ _ ↔ _
  simp only [detached_no_hub, false_or, SimpleGraph.fromRel_adj, true_and, Fin.succ_ne_zero,
    false_and, or_false]
  exact ⟨fun h => Fin.succ_inj.mp h.2, fun h => ⟨Ne.symm (Fin.succ_ne_zero i), congrArg Fin.succ h⟩⟩

private theorem gap_nonnegative {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) : 0 ≤ spectralGap G := by
  obtain ⟨x, _, nx, eig⟩ := spectralGap_has_eigenvector G hn
  have energy := quadratic_form_nonneg G x
  rw [eig, dotProduct_smul, smul_eq_mul] at energy
  have pos : 0 < x ⬝ᵥ x := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    (fun h => nx (dotProduct_self_eq_zero.mp h.symm))
  exact nonneg_of_mul_nonneg_left energy pos

private theorem federation_gaps :
    spectralGap detachedFederation = 0 ∧ 0 < spectralGap linkedFederation := by
  let v : Fin 29 → ℝ := Fin.cases (-28) (fun _ => 1)
  have zeroSum : ∑ i, v i = 0 := by rw [Fin.sum_univ_succ]; norm_num [v]
  have nz : v ≠ 0 := fun h => by have := congrFun h 0; norm_num [v] at this
  have flat : detachedFederation.lapMatrix ℝ *ᵥ v = 0 := by
    apply detachedFederation.lapMatrix_mulVec_eq_zero_iff_forall_adj.mpr
    intro i j adj
    obtain ⟨a,b,_,rfl,rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp adj
    rfl
  have base : spectralGap detachedFederation ≤ 0 :=
    (spectralGap_isLeast_eigenvalue detachedFederation (by decide)).2 ⟨v,zeroSum,nz,by simpa using flat⟩
  refine ⟨le_antisymm base (gap_nonnegative _ (by decide)),
    lt_of_le_of_ne (gap_nonnegative _ (by decide)) ?_⟩
  intro zero
  obtain ⟨x, centered, nx, eig⟩ := spectralGap_has_eigenvector linkedFederation (by decide)
  rw [← zero, zero_smul] at eig
  have constant := linkedFederation.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp eig
  let inc : ramanujan28 →g linkedFederation :=
    ⟨Fin.succ, fun h => Or.inl (SimpleGraph.map_adj_apply.mpr h)⟩
  have entry := ((hub_link 0).mpr rfl).reachable
  have all (i : Fin 29) : x i = x 0 := by
    refine Fin.cases rfl (fun j => ?_) i
    exact (constant _ _ (entry.trans ((EH.W_connected.preconnected 0 j).map inc))).symm
  have hsum : (29:ℝ) * x 0 = 0 := by simpa [all] using centered
  exact nx (funext fun i => (all i).trans (by simpa using hsum))

/-- The hub always conceals. Honest offices exposed to it receive the same
exposure charge as in the federation game. All office sanctions are retained. -/
def hubPayoff (G : SimpleGraph (Fin 29)) [DecidableRel G.Adj] (g : ℕ) (i : Office)
    (σ : Profile) : ℝ :=
  if G.Adj 0 i.succ ∧ σ i = true then -((concreteFederation.memberState g i).gain + 1)
  else concreteFederation.crossBasePayoff ⊥ g i σ

def hubTemptation (g : ℕ) := (concreteFederation.memberState g 0).gain

/-- Least nonnegative payment for a prescribed advantage over concealment.
Margin zero restores weak Nash equilibrium. Margin one prices strict deterrence. -/
def hubIndemnity (margin : ℝ) (g : ℕ) := max 0 (hubTemptation g + 1 - 9 + margin)

private theorem hub_payoffs (g : ℕ) :
    hubPayoff linkedFederation g 0 honest = -(hubTemptation g + 1) ∧
    hubPayoff linkedFederation g 0 (Function.update honest 0 false) = -9 := by
  have neighbors : CovenantFederation.survivingNeighbors ⊥ 0 = ramanujan28.neighborFinset 0 := by
    ext i
    simp [CovenantFederation.survivingNeighbors]
  have card : (ramanujan28.neighborFinset 0).card = 9 :=
    (SimpleGraph.card_neighborFinset_eq_degree ..).trans (ramanujan_regular 0)
  have discloses : ∀ i ∈ ramanujan28.neighborFinset 0, Function.update honest 0 false i = true := by
    intro i hi
    have ne : i ≠ 0 := fun eq => ramanujan28.notMem_neighborFinset_self 0 (eq ▸ hi)
    simp [Function.update_of_ne ne, honest]
  refine ⟨by simp -congrConsts [hubPayoff, honest, hubTemptation], ?_⟩
  simp -congrConsts [hubPayoff, CovenantFederation.crossBasePayoff, CovenantFederation.disclosingNeighborCount,
    neighbors, Finset.filter_true_of_mem discloses, card]

private theorem optimal_hub_payment (g : ℕ) :
    (optimalSingletonTransfer (hubPayoff linkedFederation g) honest honest 0 : ℝ) =
      hubIndemnity 0 g := by
  rw [optimalSingletonTransfer_apply_self]
  obtain ⟨stay, dev⟩ := hub_payoffs g
  conv_rhs => simp only [hubIndemnity, add_zero]
  apply le_antisymm
  · unfold playerRegret
    apply Finset.sup'_le
    intro a _
    cases a
    · rw [dev,stay]
      linarith [le_max_right 0 (hubTemptation g+1-9)]
    · rw [show Function.update honest 0 true = honest from Function.update_eq_self 0 honest, sub_self]
      exact le_max_left ..
  · apply max_le (playerRegret_nonneg ..)
    have lower := deviation_gain_le_playerRegret (hubPayoff linkedFederation g) 0 honest false
    rw [dev,stay] at lower
    linarith only [lower]

private theorem hub_gains :
    hubTemptation 0 = 5 ∧ hubTemptation 1 = 17/2 ∧ hubTemptation 2 = 51/4 := by
  have formula (g : ℕ) : hubTemptation g =
      1 + |1 + (3/2:ℝ)^(g%3)*3| + |(g%3:ℕ) * (2:ℝ)| := by
    change max 0 exampleInstitution.capacity + |exampleInstitution.debtWithJubilee 3 g| +
      |exampleInstitution.driftWithJubilee 3 g| = _
    rw [exampleInstitution.jubilee_ledger_by_age (by decide), exampleInstitution.jubilee_pressure_by_age
      (by decide), exampleInstitution.unchecked_debt_formula, exampleInstitution.unchecked_drift_formula,
      exampleInstitution_delta_eq]
    norm_num [exampleInstitution]
  norm_num [formula]

theorem institutional_disclosure_braess_paradox :
    (∀ i, ramanujan28.degree i = 9) ∧
    spectralGap detachedFederation = 0 ∧ spectralGap detachedFederation < spectralGap linkedFederation ∧
    (∀ (G : SimpleGraph (Fin 29)) [DecidableRel G.Adj], linkedFederation ≤ G →
      spectralGap detachedFederation < spectralGap G) ∧
    (∀ g, IsNormalFormNash (hubPayoff detachedFederation g) honest) ∧
    (∀ g, ¬ IsNormalFormNash (hubPayoff linkedFederation g) honest ↔ 9 < hubTemptation g + 1) ∧
    IsNormalFormNash (hubPayoff linkedFederation 0) honest ∧
    ¬ IsNormalFormNash (hubPayoff linkedFederation 1) honest ∧
    ¬ IsNormalFormNash (hubPayoff linkedFederation 2) honest ∧
    (∀ g, (optimalSingletonTransfer (hubPayoff linkedFederation g) honest honest 0 : ℝ) =
      hubIndemnity 0 g) ∧
    (∀ margin g, IsLeast {p : ℝ | 0 ≤ p ∧
      hubPayoff linkedFederation g 0 (Function.update honest 0 false) + margin ≤
        hubPayoff linkedFederation g 0 honest + p} (hubIndemnity margin g)) ∧
    (hubIndemnity 0 0 = 0 ∧ hubIndemnity 0 1 = 1/2 ∧ hubIndemnity 0 2 = 19/4) ∧
    (hubIndemnity 1 0 = 0 ∧ hubIndemnity 1 1 = 3/2 ∧ hubIndemnity 1 2 = 23/4) := by
  have base := concreteFederation.crossBasePayoff_honest_nash ⊥
  have iffN (g : ℕ) : IsNormalFormNash (hubPayoff linkedFederation g) honest ↔ hubTemptation g + 1 ≤ 9 := by
    obtain ⟨stay, dev⟩ := hub_payoffs g
    constructor
    · intro nash
      have best := nash 0 false
      rw [dev, stay] at best
      linarith
    · intro bound i a
      by_cases atHub : i = 0
      · subst i
        cases a
        · rw [dev, stay]; linarith
        · rw [show Function.update honest 0 true = honest from Function.update_eq_self 0 honest]
      · simpa -congrConsts only [hubPayoff, hub_link, atHub, false_and, ite_false] using base g i a
  have collapse (g : ℕ) := not_congr (iffN g)
  obtain ⟨g0,g1,g2⟩ := hub_gains
  refine ⟨ramanujan_regular, federation_gaps.1, federation_gaps.1.trans_lt federation_gaps.2,
    fun G _ hG => (federation_gaps.1.trans_lt federation_gaps.2).trans_le
      (DDF.UnifiedReality.CombinatoricsAndGraphs.SheafCohomologyBraessBorelCantelliAndSpeedLimit.adding_edge_monotone_spectralGap
        (by decide) linkedFederation G hG),
    fun g i a => ?_, fun g => (collapse g).trans not_le, (iffN 0).2 (by rw [g0]; norm_num),
    (collapse 1).2 (by rw [g1]; norm_num), (collapse 2).2 (by rw [g2]; norm_num),
    optimal_hub_payment, fun margin g => ?_, by norm_num [hubIndemnity,g0,g1,g2],
    by norm_num [hubIndemnity,g0,g1,g2]⟩
  · simpa -congrConsts only [hubPayoff, detached_no_hub, false_and, ite_false] using base g i a
  · obtain ⟨stay, dev⟩ := hub_payoffs g
    rw [dev, stay]
    refine ⟨⟨le_max_left .., ?_⟩, fun p hp => max_le hp.1 (by linarith [hp.2])⟩
    unfold hubIndemnity
    linarith [le_max_right 0 (hubTemptation g + 1 - 9 + margin)]

/-! ## Two silos coupled across an antiphase edge -/

/-- The two within-silo edges have weight two. The middle edge has weight c. -/
def siloWeight (c : ℝ) (i j : Fin 4) : ℝ :=
  if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then c else pathWeight i j

private theorem silo_energy (c : ℝ) (v : Fin 4 → ℝ) :
    weightedDirichletN (siloWeight c) v =
      2*(v 0-v 1)^2 + c*(v 1-v 2)^2 + 2*(v 2-v 3)^2 := by
  norm_num [weightedDirichletN, siloWeight, pathWeight, Fin.sum_univ_four]
  ring

/-- Reflection splits the zero-mean energy into one eigenvalue 4 and an odd block. -/
private theorem silo_gap (c : ℝ) :
    weightedSpectralGapN (siloWeight c) = lamMin2x2 2 (-2) (2+2*c) := by
  let m := lamMin2x2 2 (-2) (2+2*c)
  obtain ⟨bound, a,b,nonzero,sharp⟩ := sym2x2_rayleigh_exact 2 (-2) (2+2*c)
  change ∀ x y : ℝ, m*(x^2+y^2) ≤ _ at bound
  change m*(a^2+b^2) = _ at sharp
  have m2 : m ≤ 2 := by simpa using bound 1 0
  let ratios := {r : ℝ | ∃ x : Fin 4 → ℝ, (∑ i, x i) = 0 ∧ x ≠ 0 ∧
    weightedDirichletN (siloWeight c) x / l2Sq x = r}
  have least : ∀ r ∈ ratios, m ≤ r := by
    rintro r ⟨x, hx, nx, rfl⟩
    have normPos : 0 < l2Sq x := by
      apply lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg (x j))
      exact fun h => nx (dotProduct_self_eq_zero.mp (by simpa only [dotProduct,sq,l2Sq] using h.symm))
    rw [le_div_iff₀ normPos, silo_energy]
    rw [Fin.sum_univ_four] at hx
    rw [l2Sq, Fin.sum_univ_four]
    have block := bound (x 0-x 3) (x 1-x 2)
    have even := mul_nonneg (show 0 ≤ 4-m by linarith) (sq_nonneg (x 0+x 3))
    rw [show x 0 = -x 1-x 2-x 3 by linarith] at block even ⊢
    linear_combination block / 2 + even
  let x : Fin 4 → ℝ := ![a,b,-b,-a]
  have member : m ∈ ratios := by
    refine ⟨x, by simp [x, Fin.sum_univ_four], ?_, ?_⟩
    · intro h
      have ha := congrFun h 0
      have hb := congrFun h 1
      simp [x] at ha hb
      simp [ha,hb] at nonzero
    · rw [silo_energy]
      apply (div_eq_iff ?_).mpr
      · norm_num [l2Sq, x, Fin.sum_univ_four]
        linear_combination -2*sharp
      · norm_num [l2Sq, x, Fin.sum_univ_four]
        nlinarith
  exact le_antisymm (csInf_le ⟨m,fun _ hr => least _ hr⟩ member) (le_csInf ⟨m,member⟩ least)

private def seam (i : Fin 4) : ℝ := if i = 1 then 1 else if i = 2 then -1 else 0

def siloHessian (c h : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  pathHessian h + (1-c) • vecMulVec seam seam

private theorem silo_form (c h : ℝ) (v : Fin 4 → ℝ) :
    v ⬝ᵥ (siloHessian c h *ᵥ v) =
      2*(v 0-v 1)^2 - c*(v 1-v 2)^2 + 2*(v 2-v 3)^2 + 4*h*normSq4 v := by
  norm_num [siloHessian, pathHessian, bareHessian, stiffness, pathWeight, spin, memory,
    Matrix.one_apply, vecMulVec, seam, mulVec, dotProduct, normSq4, Fin.sum_univ_four]
  ring

private theorem silo_posdef (c : ℝ) : (siloHessian c (1/4)).PosDef ↔ c < 5/6 := by
  constructor
  · intro pos
    let x : Fin 4 → ℝ := ![2,3,-3,-2]
    have nx : x ≠ 0 := fun h => by have := congrFun h 0; norm_num [x] at this
    have q := pos.dotProduct_mulVec_pos nx
    simp only [star_trivial, silo_form] at q
    norm_num [x, normSq4, Fin.sum_univ_four] at q
    linarith
  · intro threshold
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [siloHessian, pathHessian, bareHessian, stiffness, pathWeight, spin, memory,
          Matrix.one_apply, vecMulVec, seam, Matrix.conjTranspose_apply]
    · intro v nv
      rw [star_trivial, silo_form]
      let p := v 0 + v 3
      let q := v 1 + v 2
      let a := v 0 - v 3
      let b := v 1 - v 2
      have coeff : 0 < 5/3-2*c := by linarith
      have factor : 2*(2*(v 0-v 1)^2-c*(v 1-v 2)^2+2*(v 2-v 3)^2+4*(1/4)*normSq4 v) =
          p^2+q^2+2*(p-q)^2+3*(a-2/3*b)^2+(5/3-2*c)*b^2 := by
        simp only [p,q,a,b,normSq4,Fin.sum_univ_four]; ring
      by_contra! bad
      have z : p^2+q^2+2*(p-q)^2+3*(a-2/3*b)^2+(5/3-2*c)*b^2 ≤ 0 := by linarith
      have term := mul_nonneg coeff.le (sq_nonneg b)
      have zeros : p = 0 ∧ q = 0 ∧ a-2/3*b = 0 ∧ b = 0 := by
        have zlast : (5/3-2*c)*b^2 = 0 := by
          nlinarith only [z,term,sq_nonneg p,sq_nonneg q,sq_nonneg (p-q),sq_nonneg (a-2/3*b)]
        have bz := sq_eq_zero_iff.mp ((mul_eq_zero.mp zlast).resolve_left coeff.ne')
        exact ⟨by nlinarith [sq_nonneg q,sq_nonneg (p-q),sq_nonneg (a-2/3*b)],
          by nlinarith [sq_nonneg p,sq_nonneg (p-q),sq_nonneg (a-2/3*b)],
          by nlinarith [sq_nonneg p,sq_nonneg q,sq_nonneg (p-q)], bz⟩
      obtain ⟨hp,hq,ha,hb⟩ := zeros
      dsimp [p,q,a,b] at hp hq ha hb
      apply nv
      funext i
      fin_cases i
      · change v 0 = 0; linarith only [hp,ha,hb]
      · change v 1 = 0; linarith only [hq,hb]
      · change v 2 = 0; linarith only [hq,hb]
      · change v 3 = 0; linarith only [hp,ha,hb]

/-- Phase displacement at the binary memory. A cross-silo edge contributes
`c*(1+cos(difference))`, since its terminals differ by pi at the memory. -/
def siloPotential (c h : ℝ) (u : Fin 4 → ℝ) :=
  2*(1-Real.cos (u 0-u 1)) + c*(1+Real.cos (u 1-u 2)) +
  2*(1-Real.cos (u 2-u 3)) + h*∑ i, (1-Real.cos (2*u i))

private theorem silo_physical (c h : ℝ) (θ : Fin 4 → ℝ) :
    siloPotential c h (θ-phase memory) =
      pinnedPath h θ + (c-1)*(1-Real.cos (θ 1-θ 2)) := by
  have path : gridEnergy memoryPath θ = 2*(1-Real.cos (θ 0-θ 1)) +
      (1-Real.cos (θ 1-θ 2)) + 2*(1-Real.cos (θ 2-θ 3)) := by
    norm_num [gridEnergy, DDF.FrontierDiscovery.GridPhaseSynchronizationAndFaultCurrent.networkPotential,
      DDF.FrontierDiscovery.GridPhaseSynchronizationAndFaultCurrent.syncPotential,
      memoryPath,pathWeight,Fin.sum_univ_four]
    have swap (a b : ℝ) : Real.cos (a-b) = Real.cos (b-a) := by rw [← Real.cos_neg,neg_sub]
    rw [swap (θ 1) (θ 0),swap (θ 2) (θ 1),swap (θ 3) (θ 2)]
    ring
  have pin (i : Fin 4) : Real.cos (2*(θ i-phase memory i)) = Real.cos (2*θ i) := by
    cases e : memory i <;> simp [phase,e,mul_sub,Real.cos_sub_two_pi]
  simp only [siloPotential, Pi.sub_apply, pin, pinnedPath, path, pinEnergy]
  norm_num [phase,memory,show θ 1-(θ 2-Real.pi) = θ 1-θ 2+Real.pi by ring,Real.cos_add_pi]
  ring

private theorem silo_curvature (c h : ℝ) (v : Fin 4 → ℝ) :
    deriv (fun t : ℝ => siloPotential c h (t • v)) 0 = 0 ∧
    deriv (deriv fun t : ℝ => siloPotential c h (t • v)) 0 = v ⬝ᵥ (siloHessian c h *ᵥ v) := by
  let w (k : Fin 3 ⊕ Fin 4) : ℝ := Sum.elim (fun i => if i = 1 then -c else 2) (fun _ => h) k
  let d (k : Fin 3 ⊕ Fin 4) : ℝ := Sum.elim (fun i : Fin 3 => v i.castSucc - v i.succ)
    (fun i => 2*v i) k
  have profile : (fun t : ℝ => siloPotential c h (t • v)) =
      fun t => 2*c + ∑ k, w k*(1-Real.cos (t*d k)) := by
    funext t
    norm_num [siloPotential,w,d,Fintype.sum_sum_type,Fin.sum_univ_three,Fin.sum_univ_four,
      mul_sub, mul_left_comm, mul_assoc]
    ring
  have deriv1 : deriv (fun t : ℝ => siloPotential c h (t • v)) =
      fun t => ∑ k, w k*(Real.sin (t*d k)*d k) := by
    rw [profile]
    funext t
    apply HasDerivAt.deriv
    apply HasDerivAt.const_add
    apply HasDerivAt.fun_sum
    intro i _
    have angle : HasDerivAt (fun x : ℝ => x*d i) (d i) t := by
      simpa using (hasDerivAt_id t).mul_const (d i)
    simpa using (angle.cos.const_sub 1).const_mul (w i)
  rw [deriv1, silo_form]
  refine ⟨by simp, ?_⟩
  have h2 : HasDerivAt (fun t : ℝ => ∑ k, w k*(Real.sin (t*d k)*d k))
      (∑ k, w k*(d k)^2) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    have angle : HasDerivAt (fun x : ℝ => x*d i) (d i) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).mul_const (d i)
    simpa [sq] using (angle.sin.mul_const (d i)).const_mul (w i)
  rw [h2.deriv]
  norm_num [w,d,Fintype.sum_sum_type,Fin.sum_univ_three,Fin.sum_univ_four,normSq4]
  ring

theorem cross_silo_antiphase_braess_paradox :
    (∀ c : ℝ, 0 ≤ c → weightedSpectralGapN (siloWeight 0) ≤ weightedSpectralGapN (siloWeight c) ∧
      weightedSpectralGapN (siloWeight c) = lamMin2x2 2 (-2) (2+2*c) ∧
      ((siloHessian c (1/4)).PosDef ↔ c < 5/6)) ∧
    weightedSpectralGapN (siloWeight 0) = 0 ∧
    weightedSpectralGapN (siloWeight 1) = 3-Real.sqrt 5 ∧
    weightedSpectralGapN (siloWeight 0) < weightedSpectralGapN (siloWeight 1) ∧
    (siloHessian 0 (1/4)).PosDef ∧ ¬ (siloHessian 1 (1/4)).PosDef ∧
    (∀ c v, deriv (fun t : ℝ => siloPotential c (1/4) (t • v)) 0 = 0 ∧
      deriv (deriv fun t : ℝ => siloPotential c (1/4) (t • v)) 0 =
        v ⬝ᵥ (siloHessian c (1/4) *ᵥ v)) ∧
    (∀ c h : ℝ, siloPotential c h 0 = 2*c) ∧ Fintype.card (Fin 4 → Bool) = 16 ∧
    (∀ c h : ℝ, ∀ b : Fin 4 → Bool,
      siloPotential c h (phase b-phase memory) = siloPotential c 0 (phase b-phase memory)) ∧
    (siloHessian 1 1).PosDef ∧
    weightedSpectralGapN (siloWeight 2) = 2 *
      DDF.UnifiedReality.CombinatoricsAndGraphs.SheafCohomologyBraessBorelCantelliAndSpeedLimit.weightedSpectralGap
        (DDF.UnifiedReality.CombinatoricsAndGraphs.SheafCohomologyBraessBorelCantelliAndSpeedLimit.braessShortcutK 0) := by
  have z : weightedSpectralGapN (siloWeight 0) = 0 := by norm_num [silo_gap,lamMin2x2]
  have one : weightedSpectralGapN (siloWeight 1) = 3-Real.sqrt 5 := by
    rw [silo_gap,lamMin2x2]
    norm_num
    rw [show (20:ℝ) = 4*5 by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num; ring
  have sq5 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  refine ⟨fun c hc => ⟨?_,silo_gap c,silo_posdef c⟩, z, one, by rw [z,one]; nlinarith,
    (silo_posdef 0).2 (by norm_num), fun h => (by norm_num : ¬(1:ℝ)<5/6) ((silo_posdef 1).1 h),
    fun c v => silo_curvature c _ v, fun c h => by norm_num [siloPotential,mul_comm],
    by decide, fun c h b => ?_, ?_, ?_⟩
  · apply weightedSpectralGapN_mono
    · intro i j; unfold siloWeight pathWeight; split_ifs <;> norm_num
    · intro i j; unfold siloWeight; split_ifs <;> first | exact hc | exact le_rfl
  · simp only [silo_physical, pinnedPath, pin_vanishes_on_every_binary_state]
  · simpa [siloHessian] using (pinning_positive_definite_iff_gt_golden_threshold 1).2
      (by nlinarith : (Real.sqrt 5-1)/4 < 1)
  · rw [silo_gap,lamMin2x2,
      (DDF.UnifiedReality.CombinatoricsAndGraphs.SheafCohomologyBraessBorelCantelliAndSpeedLimit.braess_weighted_spectralGap_exact
        0 le_rfl).1]
    norm_num
    rw [show (32:ℝ) = 16*2 by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num; ring

/-! ## One confusion chord -/

abbrev chordedPentagon : SimpleGraph (Fin 5) :=
  C5 ⊔ SimpleGraph.fromRel (fun i j => i = 0 ∧ j = 2)

private def cycleAction (x : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  2*x i - x (i-1) - x (i+1)

private theorem cycle_lap (x : Fin 5 → ℝ) : C5.lapMatrix ℝ *ᵥ x = cycleAction x := by
  funext i
  rw [SimpleGraph.lapMatrix_mulVec_apply, SimpleGraph.cycleGraph_degree_three_le,
    SimpleGraph.cycleGraph_neighborFinset]
  have distinct : ∀ j : Fin 5, j-1 ≠ j+1 := by decide
  simp [distinct, cycleAction]
  ring

/-- The Fiedler space of the pentagon contains a vector constant across the chord. -/
private theorem chord_gap :
    spectralGap C5 = (5 - Real.sqrt 5)/2 ∧ spectralGap chordedPentagon = spectralGap C5 := by
  let g := spectralGap C5
  obtain ⟨x, centered, nx, hx⟩ := spectralGap_has_eigenvector C5 (by decide)
  have he : cycleAction x = g • x := (cycle_lap x).symm.trans hx
  have poly (i : Fin 5) :
      cycleAction (cycleAction x) i - 5*cycleAction x i + 5*x i = ∑ j, x j := by
    fin_cases i <;> norm_num [cycleAction, Fin.sum_univ_succ] <;>
      (try simp only [show (-1 : Fin 5) = 4 by decide, show (4 : Fin 5)-1 = 3 by decide]) <;> ring
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by simpa [funext_iff] using nx
  have p := poly i
  rw [he, centered] at p
  have scale : cycleAction (g • x) i = g * cycleAction x i := by
    simp [cycleAction]; ring
  rw [scale, he] at p
  change g*(g*x i) - 5*(g*x i) + 5*x i = 0 at p
  have root : g^2 - 5*g + 5 = 0 := (mul_eq_zero.mp
    (show (g^2 - 5*g + 5)*x i = 0 by linarith only [p])).resolve_right hi
  have sq5 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have lower : (5 - Real.sqrt 5)/2 ≤ g := by
    by_contra! h
    nlinarith [mul_pos (show 0 < 5 - 2*g - Real.sqrt 5 by linarith)
      (show 0 < 5 - 2*g + Real.sqrt 5 by linarith [Real.sqrt_nonneg 5])]
  let v (j : Fin 5) : ℝ :=
    if j = 1 then 4 else if j = 0 ∨ j = 2 then Real.sqrt 5 - 1 else -(Real.sqrt 5 + 1)
  have hv : ∑ j, v j = 0 := by norm_num [v, Fin.sum_univ_succ]; ring
  have nv : v ≠ 0 := fun h => by have := congrFun h 1; norm_num [v] at this
  let nbr : Fin 5 → Finset (Fin 5) := ![{1,2,4}, {0,2}, {0,1,3}, {2,4}, {0,3}]
  have tab : ∀ j, chordedPentagon.neighborFinset j = nbr j := by decide
  have eig : chordedPentagon.lapMatrix ℝ *ᵥ v = ((5 - Real.sqrt 5)/2) • v := by
    funext j
    rw [SimpleGraph.lapMatrix_mulVec_apply, ← SimpleGraph.card_neighborFinset_eq_degree, tab]
    fin_cases j <;> norm_num [v, nbr, Finset.sum_insert] <;> nlinarith only [sq5]
  have upper := (spectralGap_isLeast_eigenvalue chordedPentagon (by decide)).2 ⟨v,hv,nv,eig⟩
  have mono := DDF.UnifiedReality.CombinatoricsAndGraphs.SheafCohomologyBraessBorelCantelliAndSpeedLimit.adding_edge_monotone_spectralGap
    (by decide) C5 chordedPentagon le_sup_left
  exact ⟨le_antisymm (mono.trans upper) lower, le_antisymm (upper.trans lower) mono⟩

private def triangleTip (i : Fin 3) : Fin 5 := i.castLE (by decide)

private def chordColor (i : Fin 5) : Fin 3 :=
  if i = 0 ∨ i = 3 then 0 else if i = 1 ∨ i = 4 then 1 else 2

/-- The product triangle requires nine messages at every level of review. -/
theorem single_chord_collapses_appeals_silo_hierarchy :
    ReviewPrices (Confusable C5) ∧
    spectralGap C5 = (5 - Real.sqrt 5)/2 ∧ spectralGap chordedPentagon = spectralGap C5 ∧
    (∃ s, (strongProduct chordedPentagon chordedPentagon).IsNClique 9 s) ∧
    IsLeast {n | ∃ f : DocketPair → Fin n, PooledWith (Confusable chordedPentagon) f} 9 ∧
    IsLeast {n | ∃ f : DocketPair → Fin n, SiloWith (Confusable chordedPentagon) f} 9 ∧
    IsLeast {k | ∃ n m, n*m = k ∧ (∃ f : Docket → Fin n, DeskWith (Confusable chordedPentagon) f) ∧
      ∃ f : Docket → Fin m, DeskWith (Confusable chordedPentagon) f} 9 := by
  let near := Confusable chordedPentagon
  have tri : ∀ i j, near (triangleTip i) (triangleTip j) := by unfold near Confusable; decide
  have inj : Function.Injective triangleTip := fun _ _ h => Fin.ext (congrArg (Fin.val (n := 5)) h)
  let pair (p : Fin 3 × Fin 3) : DocketPair := (triangleTip p.1, triangleTip p.2)
  have pinj : Function.Injective pair := fun _ _ h =>
    Prod.ext (inj (congrArg Prod.fst h)) (inj (congrArg Prod.snd h))
  let clf : Finset DocketPair := Finset.univ.map ⟨pair, pinj⟩
  have clique : (strongProduct chordedPentagon chordedPentagon).IsNClique 9 clf := by
    refine ⟨?_, by simp [clf]⟩
    intro p hp q hq ne
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hq
    exact ⟨ne, tri _ _, tri _ _⟩
  have desk : DeskWith near chordColor := by unfold DeskWith near Confusable; decide
  let enc (p : DocketPair) := finProdFinEquiv (chordColor p.1, chordColor p.2)
  have silo : SiloWith near enc := by
    intro p q eq
    have h := finProdFinEquiv.injective eq
    exact ⟨desk _ _ (congrArg Prod.fst h), desk _ _ (congrArg Prod.snd h)⟩
  have pool {n} {f : DocketPair → Fin n} (h : SiloWith near f) : PooledWith near f :=
    fun p q eq h₁ h₂ => Prod.ext ((h p q eq).1 h₁) ((h p q eq).2 h₂)
  have cost {n} {f : DocketPair → Fin n} (h : PooledWith near f) : 9 ≤ n := by
    have inj' : Function.Injective (f ∘ pair) := fun _ _ eq => pinj (h _ _ eq (tri _ _) (tri _ _))
    simpa using Fintype.card_le_of_injective _ inj'
  have deskCost {n} {f : Docket → Fin n} (h : DeskWith near f) : 3 ≤ n := by
    have inj' : Function.Injective (f ∘ triangleTip) := fun _ _ eq => inj (h _ _ eq (tri _ _))
    simpa using Fintype.card_le_of_injective _ inj'
  refine ⟨appeals_silo_exact_hierarchy, chord_gap.1, chord_gap.2, ⟨clf, clique⟩,
    ⟨⟨enc, pool silo⟩, fun _ ⟨_, h⟩ => cost h⟩,
    ⟨⟨enc, silo⟩, fun _ ⟨_, h⟩ => cost (pool h)⟩,
    ⟨⟨3,3,rfl,⟨_,desk⟩,_,desk⟩, ?_⟩⟩
  rintro _ ⟨n,m,rfl,⟨_,hf⟩,_,hg⟩
  exact Nat.mul_le_mul (deskCost hf) (deskCost hg)

/-! ## Intermittent pinning and modal relaxation -/

def coordinateBasis (I : Type) [Fintype I] : OrthogonalModeBasis I where
  coords := LinearEquiv.refl ℝ _
  orthogonal _ _ := rfl

/-- Scalar coordinates of a switched orbit, including both phase centers. -/
private theorem affine_phases (a b d e x : ℝ) (hne : d*a ≠ 1) (n : ℕ) :
    let u := altEvenFixedPoint a b d e
    let w := altEvenFixedPoint d e a b
    altAffineIter a b d e x (2*n) = u+(d*a)^n*(x-u) ∧
    altAffineIter a b d e x (2*n+1) = w+a*(d*a)^n*(x-u) := by
  let A (j : Bool) (_ : Unit) := if j then d else a
  let B (j : Bool) (_ : Unit) := if j then e else b
  let run := switchedModeOrbit (coordinateBasis Unit) A B (fun t => decide (t%2 = 1)) (fun _ => x)
  have readout (t : ℕ) : run t () = altAffineIter a b d e x t := rfl
  have law := switched_spectral_floquet_two_cycle_law (coordinateBasis Unit) A B
    (fun _ => x) (fun _ => hne) () n
  exact ⟨(readout _).symm.trans law.1,(readout _).symm.trans law.2.1⟩

/-- If k is the magnitude of the negative bare curvature, the critical mode
has two-step multiplier (1+η*k)*(1+η*k-4*η*h). This is its unit-multiplier pin. -/
def intermittentGoldenPin (η : ℝ) :=
  goldenPin * (2+η*(Real.sqrt 5-1))/(1+η*(Real.sqrt 5-1))

def pinAxis (i : Fin 4) : Fin 4 → ℝ :=
  if i = 0 then criticalMode else if i = 1 then fun _ => 1
  else if i = 2 then ![1+Real.sqrt 5,-2,2,-(1+Real.sqrt 5)] else ![1,-1,-1,1]

def curvatureMode (i : Fin 4) : ℝ :=
  if i = 0 then 1-Real.sqrt 5 else if i = 1 then 0 else if i = 2 then 1+Real.sqrt 5 else 4

private def pinAxisLength (i : Fin 4) : ℝ :=
  if i = 0 ∨ i = 2 then Real.sqrt (20 + 4 * Real.sqrt 5) else 2

private theorem pinAxisLength_pos (i : Fin 4) : 0 < pinAxisLength i := by
  unfold pinAxisLength
  split <;> positivity

private def pinModeMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i => (1 / pinAxisLength i) • pinAxis i

private theorem pinModeMatrix_mul_transpose : pinModeMatrix * pinModeMatrixᵀ = 1 := by
  have gram (i j : Fin 4) : pinAxis i ⬝ᵥ pinAxis j =
      if i = j then (pinAxisLength i)^2 else 0 := by
    have lengthSq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 20 + 4 * Real.sqrt 5)
    fin_cases i <;> fin_cases j <;>
      norm_num [pinAxis, criticalMode, pinAxisLength, dotProduct, Fin.sum_univ_four, lengthSq] <;>
      nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  ext i j
  change ((1 / pinAxisLength i) • pinAxis i) ⬝ᵥ ((1 / pinAxisLength j) • pinAxis j) = _
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, gram, Matrix.one_apply]
  split_ifs with same
  · subst j
    field_simp [(pinAxisLength_pos i).ne']
  · simp

/-- The coordinates are the projections onto the four normalized physical pinning axes. -/
def pinModeBasis : OrthogonalModeBasis (Fin 4) where
  coords := { pinModeMatrix.mulVecLin with
    invFun := pinModeMatrixᵀ.mulVec
    left_inv v := by
      change pinModeMatrixᵀ *ᵥ (pinModeMatrix *ᵥ v) = v
      rw [mulVec_mulVec, mul_eq_one_comm.mp pinModeMatrix_mul_transpose, one_mulVec]
    right_inv v := by
      change pinModeMatrix *ᵥ (pinModeMatrixᵀ *ᵥ v) = v
      rw [mulVec_mulVec, pinModeMatrix_mul_transpose, one_mulVec] }
  orthogonal x y := by
    change (pinModeMatrix *ᵥ x) ⬝ᵥ (pinModeMatrix *ᵥ y) = x ⬝ᵥ y
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
      mul_eq_one_comm.mp pinModeMatrix_mul_transpose, one_mulVec]

private theorem pinModeBasis_coords (v : Fin 4 → ℝ) (i : Fin 4) :
    pinModeBasis.coords v i = (v ⬝ᵥ pinAxis i) / pinAxisLength i := by
  change ((1 / pinAxisLength i) • pinAxis i) ⬝ᵥ v = _
  rw [smul_dotProduct, smul_eq_mul, dotProduct_comm (pinAxis i) v]
  ring

theorem pinModeBasis_coords_zero_iff (v : Fin 4 → ℝ) :
    pinModeBasis.coords v 0 = 0 ↔ v ⬝ᵥ criticalMode = 0 := by
  rw [pinModeBasis_coords, div_eq_zero_iff]
  simp [pinAxis, (pinAxisLength_pos 0).ne']

def pinMultiplier (η h : ℝ) (i : Fin 4) :=
  (1-η*(curvatureMode i+4*h))*(1-η*curvatureMode i)

/-- Explicit Euler steps alternate the bare and pinned physical Hessians. -/
def pinRun (η h : ℝ) (v : Fin 4 → ℝ) : ℕ → Fin 4 → ℝ
  | 0 => v
  | n+1 => let x := pinRun η h v n
           x - η • (pathHessian (if n%2 = 1 then h else 0) *ᵥ x)

private theorem pin_hessian_projection (h : ℝ) (v : Fin 4 → ℝ) (i : Fin 4) :
    (pathHessian h *ᵥ v) ⬝ᵥ pinAxis i = (curvatureMode i + 4*h) * (v ⬝ᵥ pinAxis i) := by
  fin_cases i <;> norm_num [pinAxis, curvatureMode, criticalMode, dotProduct, mulVec, pathHessian,
    bareHessian, stiffness, pathWeight, spin, memory, Matrix.one_apply] <;>
    simp only [Fin.sum_univ_four] <;>
    norm_num [Matrix.one_apply, bareHessian, stiffness, pathWeight, spin, memory, criticalMode] <;>
    ring_nf <;> norm_num [Real.sq_sqrt] <;> ring

theorem pinModeBasis_applyModes (h : ℝ) (v : Fin 4 → ℝ) :
    pinModeBasis.applyModes (fun i => curvatureMode i + 4*h) v = pathHessian h *ᵥ v := by
  apply pinModeBasis.coords.injective
  rw [OrthogonalModeBasis.applyModes, LinearEquiv.apply_symm_apply]
  funext i
  simp only [pinModeBasis_coords, pin_hessian_projection]
  ring

private theorem mode_step (η h : ℝ) (v : Fin 4 → ℝ) (i : Fin 4) :
    (v - η • (pathHessian h *ᵥ v)) ⬝ᵥ pinAxis i =
      (1-η*(curvatureMode i+4*h))*(v ⬝ᵥ pinAxis i) := by
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, pin_hessian_projection]
  ring

private theorem pin_mode_run (η h : ℝ) (v : Fin 4 → ℝ) (i : Fin 4) (n : ℕ) :
    pinRun η h v n ⬝ᵥ pinAxis i =
      altAffineIter (1-η*curvatureMode i) 0 (1-η*(curvatureMode i+4*h)) 0
        (v ⬝ᵥ pinAxis i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pinRun, mode_step, ih]
    simp only [altAffineIter, switchedAffineIter]
    split_ifs with switch <;> simp_all

private theorem pin_mode_pair (η h : ℝ) (v : Fin 4 → ℝ) (i : Fin 4)
    (hne : pinMultiplier η h i ≠ 1) (n : ℕ) :
    pinRun η h v (2*n) ⬝ᵥ pinAxis i = (pinMultiplier η h i)^n*(v ⬝ᵥ pinAxis i) ∧
    pinRun η h v (2*n+1) ⬝ᵥ pinAxis i =
      (1-η*curvatureMode i)*(pinMultiplier η h i)^n*(v ⬝ᵥ pinAxis i) := by
  simp only [pin_mode_run]
  simpa [altEvenFixedPoint,affineFixedPoint,pinMultiplier] using
    affine_phases (1-η*curvatureMode i) 0 (1-η*(curvatureMode i+4*h)) 0 _ hne n

private theorem critical_growth {η : ℝ} (hη : 0 < η) (h : ℝ) :
    1 < pinMultiplier η h 0 ↔ h < intermittentGoldenPin η := by
  let k := Real.sqrt 5-1
  have kp : 0 < k := by
    dsimp [k]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]
  have den : 0 < 1+η*k := by positivity
  have factor : pinMultiplier η h 0 - 1 = 4*η*(k/4*(2+η*k)-h*(1+η*k)) := by
    simp [pinMultiplier,curvatureMode,k]; ring
  change 1 < pinMultiplier η h 0 ↔ h < k/4*(2+η*k)/(1+η*k)
  rw [← sub_pos, factor, mul_pos_iff_of_pos_left (by positivity : 0 < 4*η), sub_pos, lt_div_iff₀ den]

/-- The four projections determine each terminal continuously. -/
private theorem decode_pin (v : Fin 4 → ℝ) :
    let t := 1+Real.sqrt 5
    let m := fun i => v ⬝ᵥ pinAxis i
    let a := (2*m 0+t*m 2)/(4+t^2)
    let b := (t*m 0-2*m 2)/(4+t^2)
    let p := (m 1+m 3)/2
    let q := (m 1-m 3)/2
    v = ![(p+a)/2,(q+b)/2,(q-b)/2,(p-a)/2] := by
  dsimp only
  have den : (4:ℝ)+(1+Real.sqrt 5)^2 ≠ 0 := by positivity
  funext i
  fin_cases i <;> norm_num [pinAxis,criticalMode,dotProduct,Fin.sum_univ_four] <;>
    field_simp <;> ring

private theorem stable_modes {η h : ℝ} (hη : 0 < η) (hh : 0 < h) (step : η*(4+4*h) < 1)
    (v : Fin 4 → ℝ) (killed : v ⬝ᵥ criticalMode = 0) :
    Tendsto (fun n => pinRun η h v (2*n)) atTop (𝓝 0) ∧
    Tendsto (fun n => pinRun η h v (2*n+1)) atTop (𝓝 0) := by
  have bounded (i : Fin 4) (hi : i ≠ 0) : 0 ≤ curvatureMode i ∧ curvatureMode i ≤ 4 := by
    fin_cases i
    · exact (hi rfl).elim
    · norm_num [curvatureMode]
    · change 0 ≤ 1+Real.sqrt 5 ∧ 1+Real.sqrt 5 ≤ 4
      constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]
    · norm_num [curvatureMode]
  have phases (i : Fin 4) :
      Tendsto (fun n => pinRun η h v (2*n) ⬝ᵥ pinAxis i) atTop (𝓝 0) ∧
      Tendsto (fun n => pinRun η h v (2*n+1) ⬝ᵥ pinAxis i) atTop (𝓝 0) := by
    by_cases hi : i = 0
    · subst i
      have zero (n : ℕ) : pinRun η h v n ⬝ᵥ pinAxis 0 = 0 := by
        induction n with
        | zero => exact killed
        | succ n ih => rw [pinRun, mode_step, ih, mul_zero]
      simp [zero]
    · obtain ⟨lo,up⟩ := bounded i hi
      have a : 0 < 1-η*(curvatureMode i+4*h) := by nlinarith [mul_nonneg hη.le (sub_nonneg.mpr up)]
      have b : 0 < 1-η*curvatureMode i := by nlinarith [mul_pos hη hh]
      have small : pinMultiplier η h i < 1 := by
        calc
          _ ≤ (1-η*(curvatureMode i+4*h))*1 := mul_le_mul_of_nonneg_left
            (by nlinarith [mul_nonneg hη.le lo]) a.le
          _ < 1 := by nlinarith [mul_nonneg hη.le lo, mul_pos hη hh]
      have geometric := tendsto_pow_atTop_nhds_zero_of_lt_one (r := pinMultiplier η h i) (mul_pos a b).le small
      have terms := pin_mode_pair η h v i small.ne
      constructor
      · simpa only [fun n => (terms n).1, zero_mul] using geometric.mul_const (v ⬝ᵥ pinAxis i)
      · simpa only [fun n => (terms n).2, mul_zero, zero_mul] using
          (geometric.const_mul (1-η*curvatureMode i)).mul_const (v ⬝ᵥ pinAxis i)
  have reconstruct (f : ℕ → Fin 4 → ℝ)
      (hf : ∀ i, Tendsto (fun n => f n ⬝ᵥ pinAxis i) atTop (𝓝 0)) :
      Tendsto f atTop (𝓝 0) := by
    let t := 1+Real.sqrt 5
    have a := (((hf 0).const_mul 2).add ((hf 2).const_mul t)).div_const (4+t^2)
    have b := (((hf 0).const_mul t).sub ((hf 2).const_mul 2)).div_const (4+t^2)
    have p := ((hf 1).add (hf 3)).div_const 2
    have q := ((hf 1).sub (hf 3)).div_const 2
    apply tendsto_pi_nhds.mpr
    intro i
    conv => arg 1; ext n; rw [decode_pin (f n)]
    fin_cases i
    · simpa using ((p.add a).div_const 2)
    · simpa using ((q.add b).div_const 2)
    · simpa using ((q.sub b).div_const 2)
    · simpa using ((p.sub a).div_const 2)
  exact ⟨reconstruct _ (fun i => (phases i).1), reconstruct _ (fun i => (phases i).2)⟩

/-- Rayleigh quotients on the three surviving eigendirections. Mode 1 is
the constant displacement. Its curvature is exactly the pin contribution. -/
def survivingRayleigh (h : ℝ) : Set ℝ :=
  {r | ∃ v : Fin 4 → ℝ, v ≠ 0 ∧ v ⬝ᵥ criticalMode = 0 ∧
    (v ⬝ᵥ (pathHessian h *ᵥ v)) / l2Sq v = r}

theorem intermittent_pinning_floquet_vs_mpemba_zero_threshold :
    (∀ h : ℝ, IsLeast {r | ∃ v : Fin 4 → ℝ, v ≠ 0 ∧ v ⬝ᵥ criticalMode = 0 ∧
      (v ⬝ᵥ (pathHessian h *ᵥ v)) / l2Sq v = r} (4*h)) ∧
    (∀ η : ℝ, 0 < η → goldenPin < intermittentGoldenPin η ∧
      ∀ h, 1 < pinMultiplier η h 0 ↔ h < intermittentGoldenPin η) ∧
    (∀ η h : ℝ, 0 < η → goldenPin < h → h < intermittentGoldenPin η →
      (pathHessian h).PosDef ∧ 1 < pinMultiplier η h 0 ∧
      Tendsto (fun n => pinRun η h criticalMode (2*n) ⬝ᵥ criticalMode) atTop atTop) ∧
    (∀ η h : ℝ, 0 < η → 0 ≤ h → η*(4+4*h) < 1 →
      ((∀ v : Fin 4 → ℝ, v ⬝ᵥ criticalMode = 0 →
        Tendsto (fun n => pinRun η h v (2*n)) atTop (𝓝 0) ∧
        Tendsto (fun n => pinRun η h v (2*n+1)) atTop (𝓝 0)) ↔ 0 < h)) := by
  have kp : 0 < Real.sqrt 5-1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]
  refine ⟨fun h => ?_, fun η hη => ?_, fun η h hη stat band => ?_, fun η h hη hh step => ⟨?_, ?_⟩⟩
  · change IsLeast (survivingRayleigh h) (4*h)
    have least := (spectral_rayleigh_posDef_and_subspace_jump pinModeBasis
      (fun i => curvatureMode i+4*h)).2 ({0}ᶜ) 1 (by decide)
    have minMode : ∀ i ∈ ({0}ᶜ : Set (Fin 4)), curvatureMode 1+4*h ≤ curvatureMode i+4*h := by
      intro i hi
      fin_cases i
      · exact (hi (Set.mem_singleton 0)).elim
      · exact le_rfl
      · change 0+4*h ≤ 1+Real.sqrt 5+4*h
        linarith [Real.sqrt_nonneg 5]
      · change 0+4*h ≤ 4+4*h; linarith
    have support (v : Fin 4 → ℝ) :
        (∀ i ∉ ({0}ᶜ : Set (Fin 4)), pinModeBasis.coords v i = 0) ↔ v ⬝ᵥ criticalMode = 0 := by
      simpa using pinModeBasis_coords_zero_iff v
    simpa only [survivingRayleigh, support, pinModeBasis_applyModes,
      show curvatureMode 1 = 0 by rfl, zero_add] using least minMode
  · refine ⟨?_,critical_growth hη⟩
    unfold intermittentGoldenPin
    apply (lt_div_iff₀ (by positivity)).mpr
    unfold goldenPin
    linarith only [kp]
  · have growth := (critical_growth hη h).2 band
    refine ⟨(pinning_positive_definite_iff_gt_golden_threshold h).2 stat, growth, ?_⟩
    have pos : 0 < criticalMode ⬝ᵥ criticalMode := by
      exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (criticalMode i))
        (fun hz => threshold_has_explicit_zero_mode.1 (dotProduct_self_eq_zero.mp hz.symm))
    have even (n : ℕ) := (pin_mode_pair η h criticalMode 0 growth.ne' n).1
    change ∀ n, pinRun η h criticalMode (2*n) ⬝ᵥ criticalMode =
      (pinMultiplier η h 0)^n*(criticalMode ⬝ᵥ criticalMode) at even
    simp_rw [even]
    exact (tendsto_pow_atTop_atTop_of_one_lt growth).atTop_mul_const pos
  · intro stable
    by_contra! nh
    have zero : h = 0 := le_antisymm nh hh
    subst h
    let unit : Fin 4 → ℝ := fun _ => 1
    have perp : unit ⬝ᵥ criticalMode = 0 := by simp [unit,criticalMode,dotProduct,Fin.sum_univ_four]; ring
    have fixed (n : ℕ) : pinRun η 0 unit n = unit := by
      induction n with
      | zero => rfl
      | succ n ih =>
        have ker : pathHessian 0 *ᵥ unit = 0 := by
          funext i
          fin_cases i <;> norm_num [unit,pathHessian,bareHessian,stiffness,spin,memory,pathWeight,
            mulVec,dotProduct,Fin.sum_univ_four]
        simp [pinRun, ih, ker]
    have conv := (stable unit perp).1
    simp_rw [fixed] at conv
    have eq := tendsto_nhds_unique conv (tendsto_const_nhds (x := unit))
    have := congrFun eq 0
    norm_num [unit] at this
  · exact fun pos v hv => stable_modes hη pos step v hv

/-! ## Lament and the two relaxation rates -/

open DDF.UnifiedReality.MetaphysicsAndTheology.RespiteLamentAndHorrorCorridor
  (freeLamentTerms appraisalDecision noncoerced_validly_endorsed_defeat_realizable)
open DDF.Hinges.EvidentialHorrorAndHiddennessHinge (HorrorEpisode delayedEpisode)

private def lamentTestimony (_ : Unit) (t : ℕ) (act : Bool) (_ : Unit) :
    HorrorEpisode.InjuryAppraisal :=
  if t = (delayedEpisode false true 1).reviewAt ∧ act = (delayedEpisode false true 1).act then
    .endorses else .silent

def lamentRun (punished : Bool) (t : ℕ) : ℝ :=
  appraisalCoupledDistortion witnessSanctificationParams (delayedEpisode false true 1)
    lamentTestimony (if punished then punishLament freeLamentTerms else freeLamentTerms) 4 t

def nearRun (t : ℕ) : ℝ :=
  sanctificationDistortion witnessSanctificationParams (fun _ => true) 1 t

def lamentRates (i : Fin 2) : ℝ :=
  if i = 0 then witnessSanctificationParams.α_g
  else witnessSanctificationParams.μ_lament*witnessSanctificationParams.α_g

def lamentStart (i : Fin 2) : ℝ := if i = 0 then 0 else 4

theorem lament_activated_strong_mpemba_inversion :
    (∀ t, lamentRun false t = 3*(l1Gap (relaxed farStart t) uniformLaw : ℝ) ∧
      nearRun t = 3*(l1Gap (relaxed closeStart t) uniformLaw : ℝ) ∧
      ((coordinateBasis (Fin 2)).orbit lamentRates ![1,0] t) 0 = nearRun t ∧
      ((coordinateBasis (Fin 2)).orbit lamentRates lamentStart t) 1 = lamentRun false t) ∧
    nearRun 0 < lamentRun false 0 ∧ lamentRun false 2 = nearRun 2 ∧
    IsLeast {s : ℕ | ∀ t ≥ s, lamentRun false t < nearRun t} 3 ∧
    (∀ t, nearRun t < lamentRun true t) ∧
    (∀ y : Fin 2 → ℝ, y 0 ≠ 0 → ∃ N, ∀ t ≥ N,
      l2Sq ((coordinateBasis _).orbit lamentRates lamentStart t) <
        l2Sq ((coordinateBasis _).orbit lamentRates y t) ∧
      l1Norm ((coordinateBasis _).orbit lamentRates lamentStart t) <
        l1Norm ((coordinateBasis _).orbit lamentRates y t)) := by
  have valid := noncoerced_validly_endorsed_defeat_realizable.1
  have law := unpunished_lament_preserves_indwelling_alignment witnessSanctificationParams
    (D₀ := 4) (by norm_num) (delayedEpisode false true 1) lamentTestimony freeLamentTerms valid
    (appraisalDecision {.repudiates}) (Set.mem_singleton _) (Set.mem_singleton _)
  have free (t : ℕ) : lamentRun false t = (1/4:ℝ)^t*4 := by
    have eq := (law.2.2.1.1 t).1
    change lamentRun false t = ((1/2:ℝ)*(1/2))^t*4 at eq
    rwa [show (1/2:ℝ)*(1/2) = 1/4 by norm_num] at eq
  have punished (t : ℕ) : lamentRun true t = (3/4:ℝ)^t*4 := law.1.2.1 t
  have near (t : ℕ) : nearRun t = (1/2:ℝ)^t := by
    induction t with
    | zero => norm_num [nearRun,sanctificationDistortion]
    | succ t ih =>
      change (1/2:ℝ)*nearRun t = _
      rw [ih,pow_succ,mul_comm]
  obtain ⟨_,_,_,_,_,_,_,_,_,gaps,first,_⟩ := strong_mpemba_farther_state_relaxes_strictly_faster
  have traces (t : ℕ) : lamentRun false t = 3*(l1Gap (relaxed farStart t) uniformLaw : ℝ) ∧
      nearRun t = 3*(l1Gap (relaxed closeStart t) uniformLaw : ℝ) := by
    rw [free,near,(gaps t).1,(gaps t).2.1]
    push_cast
    constructor <;> ring
  have order (t : ℕ) : lamentRun false t < nearRun t ↔
      l1Gap (relaxed farStart t) uniformLaw < l1Gap (relaxed closeStart t) uniformLaw := by
    rw [(traces t).1,(traces t).2, mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ)<3)]
    exact_mod_cast Iff.rfl
  refine ⟨fun t => ⟨(traces t).1,(traces t).2,?_,?_⟩, by norm_num [free,near],
    by norm_num [free,near], ⟨fun t ht => (order t).2 (first.1 t ht),
      fun s hs => first.2 (fun t ht => (order t).1 (hs t ht))⟩, fun t => ?_, fun y loaded => ?_⟩
  · change (1/2:ℝ)^t * 1 = nearRun t
    rw [mul_one, near]
  · rw [free]
    change ((1/2:ℝ)*(1/2))^t*4 = (1/4)^t*4
    rw [show (1/2:ℝ)*(1/2) = 1/4 by norm_num]
  · rw [near,punished]
    have cmp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 3/4) t
    linarith [pow_pos (by norm_num : (0:ℝ) < 3/4) t]
  · apply spectral_mode_killing_overtakes_l2_and_l1 _ _ _ _ 0 loaded (1/4) (by norm_num)
    · norm_num [lamentRates,witnessSanctificationParams]
    · intro i hi
      fin_cases i
      · exact (hi rfl).elim
      · norm_num [lamentRates, witnessSanctificationParams]

/-! ## Alternating Markov kernels on the three-party simplex -/

/-- The odd center shifts along the fast, zero-mass direction. -/
def phaseBias (t : ℕ) : ℚ := if t%2 = 1 then 1/16 else 0

def cycleCenter (t : ℕ) (i : Fin 3) : ℚ := uniformLaw i + phaseBias t * fastMode i

def forcedRelaxation (μ : Fin 3 → ℚ) (t : ℕ) (i : Fin 3) : ℚ :=
  relaxed μ t i + phaseBias t * fastMode i

def forcingMap (active : Bool) : AffineContraction ℚ where
  slope := 1/4
  offset := if active then -(1/64) else 1/16
  slope_pos := by norm_num
  slope_lt_one := by norm_num

def alternatingKernel (t : ℕ) (i j : Fin 3) : ℚ :=
  relaxKernel i j + (forcingMap (decide (t%2 = 1))).offset * fastMode j

private theorem bias_step (n : ℕ) :
    (forcingMap (decide (n%2 = 1))).step (phaseBias n) = phaseBias (n+1) := by
  have next : (n+1)%2 = 1-n%2 := by omega
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
    norm_num [forcingMap,AffineContraction.step,phaseBias,next,h]

private theorem relaxation_shape (μ : Fin 3 → ℚ) (mass : ∑ i, μ i = 1) (t : ℕ) :
    relaxed μ t = modeMix (((μ 0-μ 2)/2)*(1/2)^t) (((1/3-μ 1)/2)*(1/4)^t) := by
  rw [Fin.sum_univ_three] at mass
  induction t with
  | zero =>
    funext i
    fin_cases i <;> norm_num [relaxed,modeMix,slowMode,fastMode] <;> linarith
  | succ t ih =>
    rw [relaxed,Function.iterate_succ_apply']
    change relaxStep (relaxed μ t) = _
    rw [ih]
    funext i
    fin_cases i <;> norm_num [relaxStep,modeMix,relaxKernel,slowMode,fastMode,Fin.sum_univ_three,
      pow_succ] <;> ring

private theorem relaxation_attracts (μ : Fin 3 → ℚ) (mass : ∑ i, μ i = 1) :
    Tendsto (relaxed μ) atTop (𝓝 uniformLaw) := by
  have slow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℚ) ≤ 1/2)
    (by norm_num : (1/2:ℚ)<1)
  have fast := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℚ) ≤ 1/4)
    (by norm_num : (1/4:ℚ)<1)
  apply tendsto_pi_nhds.mpr
  intro i
  simp_rw [relaxation_shape μ mass,modeMix]
  simpa only [uniformLaw,mul_zero,zero_mul,add_zero] using
    (((slow.const_mul ((μ 0-μ 2)/2)).mul_const (slowMode i)).const_add (1/3:ℚ)).add
      ((fast.const_mul ((1/3-μ 1)/2)).mul_const (fastMode i))

theorem floquet_strong_mpemba_overtaking_onto_two_cycle :
    (∀ t i, (∑ j, alternatingKernel t i j) = 1 ∧ ∀ j, 0 < alternatingKernel t i j) ∧
    (∀ μ : Fin 3 → ℚ, forcedRelaxation μ 0 = μ) ∧
    (∀ μ : Fin 3 → ℚ, (∑ i, μ i) = 1 → ∀ t j,
      forcedRelaxation μ (t+1) j = ∑ i, forcedRelaxation μ t i * alternatingKernel t i j) ∧
    (∀ t i, 0 < cycleCenter t i ∧ (∑ j, cycleCenter t j) = 1) ∧
    cycleCenter 0 ≠ cycleCenter 1 ∧ (∀ t, forcedRelaxation uniformLaw t = cycleCenter t) ∧
    (∀ t, altAffineIter (1/4) (1/16) (1/4) (-(1/64)) (0:ℝ) t = (phaseBias t : ℝ)) ∧
    (∀ x : ℝ, ∀ n : ℕ,
      altAffineIter (1/4) (1/16) (1/4) (-(1/64)) x (2*n) = (1/16)^n*x ∧
      altAffineIter (1/4) (1/16) (1/4) (-(1/64)) x (2*n+1) = 1/16+(1/4)*(1/16)^n*x) ∧
    (∀ μ : Fin 3 → ℚ, (∑ i, μ i) = 1 →
      Tendsto (fun n => forcedRelaxation μ (2*n)) atTop (𝓝 (cycleCenter 0)) ∧
      Tendsto (fun n => forcedRelaxation μ (2*n+1)) atTop (𝓝 (cycleCenter 1)) ∧
      ¬ ∃ u, Tendsto (forcedRelaxation μ) atTop (𝓝 u)) ∧
    (∀ μ : Fin 3 → ℚ, (∑ i, μ i) = 1 → (∑ i, (μ i-uniformLaw i)*slowMode i) ≠ 0 →
      ∃ N, ∀ t ≥ N,
        l1Gap (forcedRelaxation farStart t) (cycleCenter t) <
          l1Gap (forcedRelaxation μ t) (cycleCenter t) ∧
        l2GapSq (forcedRelaxation farStart t) (cycleCenter t) <
          l2GapSq (forcedRelaxation μ t) (cycleCenter t)) := by
  have distinct : cycleCenter 0 ≠ cycleCenter 1 := by
    intro h
    have := congrFun h 1
    norm_num [cycleCenter,phaseBias,fastMode,uniformLaw] at this
  have phases (x : ℝ) (n : ℕ) := affine_phases (1/4) (1/16) (1/4) (-(1/64)) x (by norm_num) n
  norm_num [altEvenFixedPoint,affineFixedPoint] at phases
  refine ⟨fun t i => ?_, fun μ => ?_, fun μ mass t j => ?_, fun t i => ?_, distinct, fun t => ?_, fun t => ?_,
    phases, fun μ mass => ?_, fun μ mass loaded => ?_⟩
  · by_cases h : t%2 = 1 <;> fin_cases i <;> constructor
    all_goals try (intro j; fin_cases j)
    all_goals norm_num [alternatingKernel,forcingMap,relaxKernel,fastMode,h,Fin.sum_univ_three]
  · funext i
    simp [forcedRelaxation, relaxed, phaseBias]
  · have total : ∑ i, relaxed μ t i = 1 := by
      rw [relaxation_shape μ mass, Fin.sum_univ_three]
      simp [modeMix,slowMode,fastMode]; ring
    have fast := strong_mpemba_farther_state_relaxes_strictly_faster.2.2.2.2.2.1
    have ef := congrFun fast j
    change ∑ i, fastMode i*relaxKernel i j = _ at ef
    have noMass : ∑ i, fastMode i = 0 := by norm_num [fastMode,Fin.sum_univ_three]
    have bias := bias_step t
    change 1/4*phaseBias t + (forcingMap _).offset = _ at bias
    unfold alternatingKernel forcedRelaxation
    rw [relaxed,Function.iterate_succ_apply',← bias]
    change relaxStep (relaxed μ t) j + _ = _
    simp only [relaxStep, add_mul, mul_add, Finset.sum_add_distrib, mul_assoc,
      ← Finset.sum_mul, ← Finset.mul_sum, total, ef, noMass]
    ring
  · by_cases phase : t%2 = 1 <;> fin_cases i <;>
      norm_num [cycleCenter, phaseBias, phase, uniformLaw, fastMode, Fin.sum_univ_three]
  · have fixed := Function.iterate_fixed strong_mpemba_farther_state_relaxes_strictly_faster.2.2.2.1 t
    funext i
    simp only [forcedRelaxation,cycleCenter,relaxed,fixed]
  · rcases Nat.mod_two_eq_zero_or_one t with he | ho
    · calc
        _ = altAffineIter _ _ _ _ (0:ℝ) (2*(t/2)) := by congr 1; omega
        _ = _ := by rw [(phases 0 _).1]; norm_num [phaseBias,he]
    · calc
        _ = altAffineIter _ _ _ _ (0:ℝ) (2*(t/2)+1) := by congr 1; omega
        _ = _ := by rw [(phases 0 _).2]; norm_num [phaseBias,ho]
  · have conv := relaxation_attracts μ mass
    have even : Tendsto (fun n : ℕ => 2*n) atTop atTop := tendsto_atTop_mono
      (fun n => show n ≤ 2*n by omega) tendsto_id
    have odd : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := tendsto_atTop_mono
      (fun n => show n ≤ 2*n+1 by omega) tendsto_id
    have ev : Tendsto (fun n => forcedRelaxation μ (2*n)) atTop (𝓝 (cycleCenter 0)) := by
      apply tendsto_pi_nhds.mpr
      intro i
      simpa [forcedRelaxation,cycleCenter,phaseBias,Function.comp_def] using
        ((tendsto_pi_nhds.mp conv i).comp even)
    have od : Tendsto (fun n => forcedRelaxation μ (2*n+1)) atTop (𝓝 (cycleCenter 1)) := by
      apply tendsto_pi_nhds.mpr
      intro i
      simpa [forcedRelaxation,cycleCenter,phaseBias,Function.comp_def,Nat.add_mod] using
        (((tendsto_pi_nhds.mp conv i).comp odd).add_const ((1/16:ℚ)*fastMode i))
    refine ⟨ev,od,?_⟩
    rintro ⟨u,lim⟩
    exact distinct ((tendsto_nhds_unique ev (lim.comp even)).trans (tendsto_nhds_unique (lim.comp odd) od))
  · simpa [l1Gap,l2GapSq,forcedRelaxation,cycleCenter] using
      reset_to_fast_state_overtakes_every_slow_loaded_start μ mass loaded

/-! ## Electrical boundary measurements and incidence cohomology -/

/-- Both boundary networks return the centered Jubilee potential on every input. -/
theorem boundary_eq_jubilee_potential (x : Fin 4 → ℚ) :
    let xr := fun i => (x i : ℝ)
    let u := fun i => (hodgePotential (grad x) i : ℝ)
    dtnMap starNetwork4 *ᵥ xr = u ∧ dtnMap cubeNetwork *ᵥ xr = u := by
  dsimp only
  rw [star_dtn_eq_projection, cube_dtn_eq_projection, and_self, boundaryProjection,
    sub_mulVec, one_mulVec]
  funext i
  simp [mulVec, dotProduct, hodgePotential, netBalance, grad, Fin.sum_univ_four]
  ring

/-- Integral restrictions in the same orientation as the rational crossing sheaf. -/
def crossingIntegral (x : Fin 3 → ℤ) : Fin 4 → ℤ :=
  ![x 0 + x 1, x 0 + x 2, x 1 + x 2, x 1 - x 0]

theorem crossing_obstructions (z : Fin 4 → ℤ) (y : Fin 4 → ℚ) :
    ((∃ x, crossingIntegral x = z) ↔
      Even (z 0 + z 1 + z 2) ∧ z 1 - z 2 + z 3 = 0) ∧
    (stemmaCrossingSheaf.cohomClass y = 0 ↔ y 1 - y 2 + y 3 = 0) := by
  constructor
  · constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨x 0 + x 1 + x 2, by change _ + _ + (x 1 + x 2) = _; dsimp [crossingIntegral]; ring⟩,
        by dsimp [crossingIntegral]; ring⟩
    · rintro ⟨⟨k, hk⟩, period⟩
      refine ⟨![k - z 2, k - z 1, k - z 0], funext fun i => ?_⟩
      fin_cases i <;> dsimp [crossingIntegral] <;> omega
  · rw [DDF.UnifiedReality.CombinatoricsAndGraphs.SheafCohomologyBraessBorelCantelliAndSpeedLimit.CellularSheaf.cohomClass_eq_zero_iff]
    constructor
    · rintro ⟨x, rfl⟩
      simp [stemmaCrossingSheaf,
        DDF.UnifiedReality.CombinatoricsAndGraphs.SheafCohomologyBraessBorelCantelliAndSpeedLimit.CellularSheaf.coboundary]
    · intro period
      -- Gauge the first and third rows to path differences. The remaining sum
      -- fixes the common offset through the loop with restriction factor -1.
      obtain ⟨p, hp⟩ := pathTreeSheaf_surjective 2 ![-y 0, y 2]
      obtain ⟨k, hk⟩ := ((twistedCycleLoopSheaf_surjective_iff (-1)).2 (by norm_num))
        (fun _ => y 1-p 0-p 2)
      have e0 := congrFun hp 0
      have e1 := congrFun hp 1
      have loop := congrFun hk ()
      change 1*p 1-1*p 0 = -y 0 at e0
      change 1*p 2-1*p 1 = y 2 at e1
      change 1*k ()-(-1)*k () = _ at loop
      refine ⟨![p 0+k (), -(p 1+k ()), p 2+k ()], funext fun i => ?_⟩
      fin_cases i <;> simp [stemmaCrossingSheaf,
        DDF.UnifiedReality.CombinatoricsAndGraphs.SheafCohomologyBraessBorelCantelliAndSpeedLimit.CellularSheaf.coboundary] <;>
        linarith only [e0,e1,loop,period]

abbrev MiddleEdge (s : Wiring) :=
  {p : OpenMiddle × OpenMiddle // s.precedes p.1.val p.2.val}

/-- Each strict comparable pair contributes one oriented edge. -/
def middleSheaf (s : Wiring) : CellularSheaf OpenMiddle (MiddleEdge s) where
  src e := e.val.1
  dst e := e.val.2
  wSrc _ := 1
  wDst _ := 1

private theorem section_constant (s : Wiring) (x : (middleSheaf s).H0)
    {u v : OpenMiddle} (w : (openMiddleGraph s).Walk u v) : x.val u = x.val v := by
  have edge {a b : OpenMiddle} (h : s.precedes a.val b.val) : x.val a = x.val b := by
    have hz := congrFun (LinearMap.mem_ker.mp x.property) (⟨(a,b), h⟩ : MiddleEdge s)
    change 1 * x.val b - 1 * x.val a = 0 at hz
    linarith
  induction w with
  | nil => rfl
  | cons h _ ih => exact (h.elim edge (fun hr => (edge hr).symm)).trans ih

/-- Pullback from the component quotient identifies its scalar functions
with the zero-coboundary sections. Every component has a vertex representative. -/
private theorem component_sections_rank (s : Wiring) :
    Module.finrank ℚ (middleSheaf s).H0 = openMiddleBeta0 s := by
  classical
  let G := openMiddleGraph s
  let pull := LinearMap.funLeft ℚ ℚ G.connectedComponentMk
  have inj : Function.Injective pull := by
    intro f g eq
    funext c
    exact SimpleGraph.ConnectedComponent.ind (fun v => congrFun eq v) c
  have image : LinearMap.range pull = (middleSheaf s).H0 := by
    ext x
    constructor
    · rintro ⟨f,rfl⟩
      apply LinearMap.mem_ker.mpr
      funext e
      have adj : G.Adj e.val.1 e.val.2 := Or.inl e.property
      change 1 * f (G.connectedComponentMk e.val.2) - 1 * f (G.connectedComponentMk e.val.1) = 0
      rw [SimpleGraph.ConnectedComponent.sound adj.reachable]
      ring
    · intro hx
      let f : G.ConnectedComponent → ℚ :=
        Quot.lift x fun _ _ reachable => reachable.elim (section_constant s ⟨x,hx⟩)
      exact ⟨f,rfl⟩
  rw [← image,LinearMap.finrank_range_of_inj inj,Module.finrank_pi,← Nat.card_eq_fintype_card]
  rfl

theorem middle_betti (s : Wiring) :
    Module.finrank ℚ (middleSheaf s).H0 = openMiddleBeta0 s ∧
    Module.finrank ℚ (middleSheaf s).H1 = openMiddleBeta1 s ∧
    Module.finrank ℚ (LinearMap.ker (middleSheaf s).coboundaryAdj) = openMiddleBeta1 s := by
  classical
  have h0 := component_sections_rank s
  have euler := (middleSheaf s).sheaf_rank_nullity_and_harmonic_ker.2.1
  have edges : Fintype.card (MiddleEdge s) = openMiddleEdgeCount s := by
    rw [Fintype.card_subtype]
    rfl
  rw [h0, edges] at euler
  have h1 : Module.finrank ℚ (middleSheaf s).H1 = openMiddleBeta1 s := by
    unfold openMiddleBeta1
    omega
  exact ⟨h0, h1, (middleSheaf s).h1Harmonic.finrank_eq.trans h1⟩

/-- The two causal wirings have different spaces of harmonic edge fields.
In either wiring every rational edge field splits into exact and harmonic parts. -/
theorem causal_harmonic_split :
    (∀ s, IsCompl (LinearMap.range (middleSheaf s).coboundary)
      (LinearMap.ker (middleSheaf s).coboundaryAdj)) ∧
    Module.finrank ℚ (LinearMap.ker (middleSheaf .squares).coboundaryAdj) = 2 ∧
    Module.finrank ℚ (LinearMap.ker (middleSheaf .cycle).coboundaryAdj) = 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,squares,cycle⟩ := tri_invariant_causal_set_blindness
  exact ⟨fun s => (middleSheaf s).incidence_hodge.1,
    (middle_betti .squares).2.2.trans squares, (middle_betti .cycle).2.2.trans cycle⟩

/-! ## Transfer atlas -/

def wave12InstitutionalBraessTransfers : List ConstraintTransfer :=
  [ConstraintTransfer.ofNames "XFER.W12IBS.HubEscrow" .r4_regulatoryTarget .r8_moralObligation
    ``CovenantFederation.crossBasePayoff_honest_nash ``institutional_disclosure_braess_paradox .prices
    ["Unconditional honest equilibrium after exposure"]
    "Least payment for a specified disclosure margin." "Other payoff schedules." "One concealing hub.",
   ConstraintTransfer.ofNames "XFER.W12IBS.BinaryPanel" .r1_disposition .r4_regulatoryTarget
    ``pin_vanishes_on_every_binary_state ``cross_silo_antiphase_braess_paradox .leavesOpen
    ["Identification of curvature from binary energies"]
    "The continuous threshold is five sixths." "The pin strength seen by binary probes." "Four terminals.",
   ConstraintTransfer.ofNames "XFER.W12IBS.FloquetBand" .r1_disposition .r5_developmentalEndpoint
    ``spectral_rayleigh_posDef_and_subspace_jump ``intermittent_pinning_floquet_vs_mpemba_zero_threshold .forbids
    ["A positive pinning threshold on displacements orthogonal to the critical mode"]
    "The constant mode attains the restricted Hessian minimum of 4h." "Other schedules." "Alternating pinning.",
   ConstraintTransfer.ofNames "XFER.W12IBS.LamentInversion" .r7_consciousWelfare .r5_developmentalEndpoint
    ``unpunished_lament_preserves_indwelling_alignment ``lament_activated_strong_mpemba_inversion .shapes
    ["The same distortion order under both appraisal rules"]
    "The first strict inversion occurs at step three." "Other initial distortions." "Witness parameters.",
   ConstraintTransfer.ofNames "XFER.W12IBS.TwoCycle" .r4_regulatoryTarget .r5_developmentalEndpoint
    ``reset_to_fast_state_overtakes_every_slow_loaded_start ``floquet_strong_mpemba_overtaking_onto_two_cycle .shapes
    ["A single stationary limit for both phases"]
    "Both phase-relative distances eventually invert." "Other stochastic kernels." "Positive alternating kernels.",
   ConstraintTransfer.ofNames "XFER.W12IBS.MiddleBetti" .r2_causalRole .informationalQuantumSubstrate
    ``tri_invariant_causal_set_blindness ``causal_harmonic_split .shapes
    ["Equal harmonic edge dimensions for both wirings"]
    "The dimensions are two and one." "Higher-dimensional complexes." "Open-middle incidence."]

theorem wave12InstitutionalBraessTransfers_verified :
    ConstraintTransfer.CatalogOk "XFER.W12IBS." 6 wave12InstitutionalBraessTransfers := by
  refine ⟨by decide,rfl,?_,fun k => by cases k <;> decide⟩
  have ids : wave12InstitutionalBraessTransfers.map ConstraintTransfer.bridgeId =
      ["HubEscrow","BinaryPanel","FloquetBand","LamentInversion","TwoCycle","MiddleBetti"].map
        ("XFER.W12IBS." ++ ·) := by decide
  intro t ht
  have mem := List.mem_map_of_mem (f := ConstraintTransfer.bridgeId) ht
  rw [ids] at mem
  obtain ⟨suffix,_,idEq⟩ := List.mem_map.mp mem
  rw [← idEq,String.startsWith_string_iff,String.toList_append]
  exact List.prefix_append _ _

theorem wave12_institutional_braess_and_spectral_floquet_master :
    (type_of% institutional_disclosure_braess_paradox) ∧
    (type_of% cross_silo_antiphase_braess_paradox) ∧
    (type_of% single_chord_collapses_appeals_silo_hierarchy) ∧
    (type_of% intermittent_pinning_floquet_vs_mpemba_zero_threshold) ∧
    (type_of% lament_activated_strong_mpemba_inversion) ∧
    (type_of% floquet_strong_mpemba_overtaking_onto_two_cycle) ∧
    (type_of% boundary_eq_jubilee_potential) ∧ (type_of% crossing_obstructions) ∧
    (type_of% middle_betti) ∧ (type_of% causal_harmonic_split) ∧
    (type_of% pinModeBasis_applyModes) ∧ (type_of% pinModeBasis_coords_zero_iff) ∧
    (type_of% wave12InstitutionalBraessTransfers_verified) :=
  ⟨institutional_disclosure_braess_paradox, cross_silo_antiphase_braess_paradox,
    single_chord_collapses_appeals_silo_hierarchy, intermittent_pinning_floquet_vs_mpemba_zero_threshold,
    lament_activated_strong_mpemba_inversion, floquet_strong_mpemba_overtaking_onto_two_cycle,
    boundary_eq_jubilee_potential, crossing_obstructions, middle_betti, causal_harmonic_split,
    pinModeBasis_applyModes, pinModeBasis_coords_zero_iff, wave12InstitutionalBraessTransfers_verified⟩

theorem wave12_institutional_braess_and_spectral_floquet_master_witness_nonvacuous :
    ∃ η h : ℝ, 0 < η ∧ goldenPin < h ∧ h < intermittentGoldenPin η ∧ η*(4+4*h) < 1 ∧
      (pathHessian h).PosDef ∧ 1 < pinMultiplier η h 0 ∧
      lamentRun false 3 < nearRun 3 ∧ nearRun 3 < lamentRun true 3 ∧
      (¬ ∃ x, crossingIntegral x = ![1,0,0,0]) ∧
      stemmaCrossingSheaf.cohomClass ![1,0,0,0] = 0 := by
  have sq5 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have gt : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have stat : goldenPin < 2/5 := by unfold goldenPin; nlinarith
  have band : 2/5 < intermittentGoldenPin (1/16) := by
    unfold intermittentGoldenPin goldenPin
    apply (lt_div_iff₀ (by nlinarith : 0 < 1+(1/16:ℝ)*(Real.sqrt 5-1))).mpr
    nlinarith
  have dynamics := intermittent_pinning_floquet_vs_mpemba_zero_threshold.2.2.1 (1/16) (2/5)
    (by norm_num) stat band
  have crosses := crossing_obstructions ![1,0,0,0] ![1,0,0,0]
  obtain ⟨_,_,_,first,punished,_⟩ := lament_activated_strong_mpemba_inversion
  refine ⟨1/16,2/5,by norm_num,stat,band,by norm_num,dynamics.1,dynamics.2.1,
    first.1 3 le_rfl,punished 3,?_,crosses.2.mpr (by norm_num)⟩
  intro x
  have parity := (crosses.1.mp x).1
  norm_num at parity

end

end DDF.UnifiedReality.JusticeAndInstitutions.InstitutionalBraessAndSpectralFloquet

open DDF.UnifiedReality DDF.Foundations DDF.Meta.KernelHygieneAndVacuityAudit
open DDF.UnifiedReality.JusticeAndInstitutions.InstitutionalBraessAndSpectralFloquet in
run_cmd do
  let info ← Lean.getConstInfo ``wave12_institutional_braess_and_spectral_floquet_master
  Lean.logInfo m!"Wave 12B-1 master levelParams = {info.levelParams}"

open DDF.UnifiedReality.JusticeAndInstitutions.InstitutionalBraessAndSpectralFloquet in
#ddf_audit_frontier_module (ModuleAuditConfig.withTransfers {
  label := "Institutional Braess Paradox and Spectral Floquet Dynamics"
  master := some ``wave12_institutional_braess_and_spectral_floquet_master
  bridgeIdPrefix := "XFER.W12IBS."
  expectedTransferCount := some 6
  requireAllFourKinds := true
  requireUniqueTargets := true
  reachabilityMode := .directPruned
  auditNonVacuous := true
  auditPrivateTheorems := true
  checkAllLocalStructures := true
  requireMasterWitness := true
  requireMasterCoversPublic := true
  requireImportedSources := true
  requireLocalTargets := true
  extraCouplings := [
    (``DDF.UnifiedReality.CombinatoricsAndGraphs.SheafCohomologyBraessBorelCantelliAndSpeedLimit.adding_edge_monotone_spectralGap,
      ``institutional_disclosure_braess_paradox),
    (``DDF.UnifiedReality.CombinatoricsAndGraphs.SheafCohomologyBraessBorelCantelliAndSpeedLimit.braess_weighted_spectralGap_exact,
      ``cross_silo_antiphase_braess_paradox),
    (``DDF.UnifiedReality.CombinatoricsAndGraphs.ElectricalStemmaticsAppealsSiloAndPinning.appeals_silo_exact_hierarchy,
      ``single_chord_collapses_appeals_silo_hierarchy),
    (``DDF.UnifiedReality.CombinatoricsAndGraphs.ElectricalStemmaticsAppealsSiloAndPinning.pinning_positive_definite_iff_gt_golden_threshold,
      ``intermittent_pinning_floquet_vs_mpemba_zero_threshold),
    (``WeightedSpectralAndBlockRayleigh.spectral_mode_killing_overtakes_l2_and_l1,
      ``lament_activated_strong_mpemba_inversion),
    (``DDF.UnifiedReality.CombinatoricsAndGraphs.ElectricalStemmaticsAppealsSiloAndPinning.cube_dtn_eq_projection,
      ``boundary_eq_jubilee_potential)]
} wave12InstitutionalBraessTransfers)
