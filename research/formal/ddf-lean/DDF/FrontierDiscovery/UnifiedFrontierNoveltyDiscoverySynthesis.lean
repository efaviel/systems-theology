import DDF.FrontierDiscovery.QuantumNoCloningAndNoBroadcasting
import DDF.FrontierDiscovery.SubstructuralDeonticLinearLogicOfMoralDebt
import DDF.FrontierDiscovery.EpistemicLogicCommonKnowledgeAumannAgreement
import DDF.FrontierDiscovery.EpistemicLockInAndPolarizationPhaseTransition
import DDF.FrontierDiscovery.UniversalCalibrationAndOmnipredictionBounds
import DDF.FrontierDiscovery.FormalEthicsDeonticParadoxesChisholmResolution
import DDF.FrontierDiscovery.QuantumChannelRedressAndPetzRecovery
import DDF.FrontierDiscovery.GoodhartPhaseTransitionsAndDistributionalShift
import DDF.FrontierDiscovery.BayesianPersuasionKamenicaGentzkow
import DDF.FrontierDiscovery.ScalableOversightDebateAndVerificationGames
import DDF.FrontierDiscovery.DistributedConsensusFLPImpossibility
import DDF.FrontierDiscovery.OptimalMechanismDesignForTruthfulWhistleblowing
import DDF.FrontierDiscovery.EmergentDownwardCausationInformationMeasure
import DDF.FrontierDiscovery.CategoryTheoreticUniversalPropertiesOfUnifiedReality
import DDF.FrontierDiscovery.QuantifiedModalOntologyAndHigherOrderCollapse

/-!
# Finite resources, information and institutional decisions

The results use explicit interfaces between the underlying models. A receipt finances
a second specimen, an absorbing vote is a statistical observation, and a consensus
decision releases independent collateral. Each interface specifies which quantity
is carried from one model into the next.
-/

namespace DDF.FrontierDiscovery.UnifiedFrontierNoveltyDiscoverySynthesis

noncomputable section

open scoped BigOperators InnerProductSpace Classical
open Finset

section Specimens

open QuantumNoCloningAndNoBroadcasting SubstructuralDeonticLinearLogicOfMoralDebt

/-- A named receipt pays for a separate specimen. One public permission licenses all
copies of the dispatch notice. The physical device handles the remaining names. -/
def dispatch {I : Type*} (paid : List I) (notices : ℕ) : List (Entry I Unit) :=
  paid.map Entry.receipt ++ List.replicate notices (.truth ())

private theorem dispatch_deliveries {I : Type*} (paid : List I) (k : ℕ) :
    deliveries (dispatch paid k) = (paid : Multiset I) := by
  induction paid with
  | nil =>
    induction k with
    | zero => rfl
    | succ k ih => simpa [dispatch, List.replicate_succ, deliveries] using ih
  | cons i paid ih => simpa [dispatch, deliveries] using congrArg (Multiset.cons i) ih

/-- For distinct pairwise nonorthogonal preparations, the least budget of second
specimens is the alphabet size less one, for every requested number of public notices.
The single blank is prepared in a designated reference state before the input arrives. -/
theorem finite_specimen_budget {I J : Type*} [Fintype I] [Fintype J]
    (ket : I → Ket J) (reference : I) (unit : ∀ i, ‖ket i‖ = 1)
    (distinct : Function.Injective ket)
    (overlap : ∀ i j, i ≠ j → ⟪ket i, ket j⟫_ℂ ≠ 0) (notices budget : ℕ) :
    (∃ (paid : Finset I) (payments : Multiset I)
        (U : Ket (J × J) →ₗᵢ[ℂ] Ket (J × J)),
      Ledger (paid.val.map Sum.inl) {Sum.inr ()} payments (dispatch paid.toList notices) ∧
      payments.card ≤ budget ∧ ∀ i ∉ paid,
        U (tensor (ket i) (ket reference)) = tensor (ket i) (ket i)) ↔
      Fintype.card I - 1 ≤ budget := by
  classical
  constructor
  · rintro ⟨paid, payments, U, ledger, cost, free⟩
    have hp := ((ledger_iff ..).mp ledger).1
    rw [dispatch_deliveries, Finset.coe_toList] at hp
    have small : (univ \ paid).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      by_contra ne
      obtain ⟨_, alt⟩ := quantum_no_cloning U (unit i) (unit j) (unit reference)
        (free i (mem_sdiff.mp hi).2) (free j (mem_sdiff.mp hj).2)
      exact ne (distinct ((alt.resolve_left (overlap i j ne)).2))
    rw [Finset.card_sdiff_of_subset (subset_univ paid), card_univ] at small
    rw [hp] at cost
    change paid.card ≤ budget at cost
    have bound := card_le_univ paid
    omega
  · intro cost
    let paid := univ.erase reference
    let draws : Multiset (Source I Unit) := Multiset.replicate notices (.inr ())
    have ledger := ledger_of_draws (stock := paid.val.map Sum.inl)
      (offers := {Sum.inr ()}) (plan := dispatch paid.toList notices) draws (by
        intro tag h
        exact Multiset.mem_singleton.mpr (Multiset.eq_of_mem_replicate h)) (by
        simp [dispatch, demand, need, draws, Function.comp_def]
        rw [← Multiset.coe_add, ← Multiset.map_coe, Finset.coe_toList, Multiset.coe_replicate])
    refine ⟨paid, deliveries _, LinearIsometry.id, ledger, ?_, ?_⟩
    · simpa [dispatch_deliveries, paid, Finset.card_erase_of_mem] using cost
    · intro i hi
      have eq : i = reference := by simpa [paid] using hi
      subst i
      rfl

end Specimens

section Signals

open EpistemicLogicCommonKnowledgeAumannAgreement
open EpistemicLockInAndPolarizationPhaseTransition
open UniversalCalibrationAndOmnipredictionBounds

/-- The observation is the eventual absorbing vote, with an even prior on the hidden bit. -/
def lockLikelihood (a : Accuracy) (θ v : Bool) : ℝ :=
  (law a θ).real (hits v State.neutral)

private theorem lock_rows (a : Accuracy) (θ : Bool) :
    lockLikelihood a θ false + lockLikelihood a θ true = 1 := by
  have den : 0 < a.p ^ 2 + a.q ^ 2 := by positivity [a.p_pos, a.q_pos]
  cases θ <;> simp [lockLikelihood, exact_cascade_probability,
    EpistemicLockInAndPolarizationPhaseTransition.mass, ← add_div, add_comm, den.ne']

private theorem lock_columns (a : Accuracy) (v : Bool) :
    lockLikelihood a false v + lockLikelihood a true v = 1 := by
  have symm (b c : Bool) : lockLikelihood a b c = lockLikelihood a c b := by
    simp [lockLikelihood, exact_cascade_probability,
      EpistemicLockInAndPolarizationPhaseTransition.mass, eq_comm]
  rw [symm false v, symm true v, lock_rows]

private theorem lock_pos (a : Accuracy) (θ v : Bool) : 0 < lockLikelihood a θ v := by
  rw [lockLikelihood, exact_cascade_probability]
  have h : 0 < EpistemicLockInAndPolarizationPhaseTransition.mass a θ v := by
    unfold EpistemicLockInAndPolarizationPhaseTransition.mass
    split <;> first | exact a.p_pos | exact a.q_pos
  positivity [a.p_pos, a.q_pos]

def lockPrior (a : Accuracy) : Prior (Bool × Bool) where
  weight x := lockLikelihood a x.1 x.2 / 2
  positive x := half_pos (lock_pos a x.1 x.2)
  normalized := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, ← add_div]
    linarith [lock_rows a true, lock_rows a false]

def lockInfo : Setoid (Bool × Bool) := Setoid.ker Prod.snd

def highState : Finset (Bool × Bool) := {(true, false), (true, true)}

private theorem lock_posterior (a : Accuracy) (v : Bool) :
    posterior (lockPrior a) lockInfo highState (true, v) = lockLikelihood a true v := by
  have hc : cell lockInfo (true, v) = {(false, v), (true, v)} := by
    ext ⟨b, c⟩
    rw [mem_cell]
    change (v = c) ↔ _
    cases b <;> simp [eq_comm]
  rw [posterior, hc]
  conv_lhs =>
    arg 1
    arg 2
    equals {(true, v)} =>
      ext ⟨b, c⟩
      cases b <;> cases c <;> cases v <;> simp [highState]
  simp [EpistemicLogicCommonKnowledgeAumannAgreement.mass, lockPrior,
    ← add_div, lock_columns]

/-- This joint binary experiment records the actual mass of high-state locks. -/
def lockExperiment (a : Accuracy) : DDF.Interop.StochasticMartingaleEpistemics.Experiment Bool where
  mass _ := 1 / 2
  hit v := lockLikelihood a true v / 2
  hit_nonneg v := (half_pos (lock_pos a true v)).le
  hit_le_mass v := by linarith [lock_columns a v, lock_pos a false v]
  mass_sum := by norm_num [Fintype.sum_bool]

/-- A privately informed agent's publicly agreed forecast is an exact omnipredictor
from the absorbing vote. A specialist may observe the vote and the forecast. -/
theorem agreed_lock_omniprediction {A : Type*} (a : Accuracy) (P : Setoid (Bool × Bool))
    (f : Bool → Score) (announced : Bool → ℝ)
    (known : ∀ v, CommonKnowledge P lockInfo
      (reports (lockPrior a) (lockPrior a) P lockInfo highState (f v) (announced v)) (true, v))
    (g : Finset Bool) (L : Loss A) {act : Score → A} (optimal : IsBayes L act)
    (specialist : Bool → Score → A) :
    riskOn (lockExperiment a) L g (act ∘ f) ≤
      riskOn (lockExperiment a) L g (fun v => specialist v (f v)) := by
  have same : f = truth (lockExperiment a) := by
    funext v
    apply Subtype.ext
    have agree := aumann_agreement_theorem _ _ _ _ _ _ _ (known v)
    have report := (known v (true, v) ((meet P lockInfo).refl _)).2
    rw [← report, lock_posterior] at agree
    change (f v : ℝ) = (lockLikelihood a true v / 2) / (1 / 2)
    linarith
  subst f
  exact exact_omniprediction (truth_multicalibrated _ Set.univ) g id
    (fun _ _ => Set.mem_univ _) L optimal specialist

end Signals


section Restitution

open FormalEthicsDeonticParadoxesChisholmResolution QuantumChannelRedressAndPetzRecovery
open DDF.Foundations.InformationAndCoding DDF.Interop.MathlibKLDataProcessing

/-- Concentrate redress on the best outcomes conditional on breach. In this ranking
the optimum is unique, so its indicator is already a probability law. -/
def repairTarget (w : Outcome) : ℝ :=
  if complianceRanking.Best (fun u => ¬ primary u) w then 1 else 0

private theorem repair_atom (w : Outcome) :
    repairTarget w = if w = (false, false) then 1 else 0 := by
  simp [repairTarget, best_breach_iff]

/-- Exact recovery of ranked redress holds precisely when every record reachable
from the best breach identifies it among all outcomes. -/
theorem ranked_repair_recovery {Y : Type*} [Fintype Y] (p : Outcome → ℝ)
    (hp : IsProbabilityOn univ p) (positive : ∀ w, 0 < p w)
    (W : Outcome → Y → ℝ) (channel : IsChannel W) :
    recover p W repairTarget = repairTarget ↔
      ∀ u v y, complianceRanking.Best (fun w => ¬ primary w) u →
        0 < W u y → 0 < W v y → complianceRanking.Best (fun w => ¬ primary w) v := by
  classical
  let ideal : Outcome := (false, false)
  have law : IsProbabilityOn univ repairTarget :=
    ⟨fun w _ => by simp [repair_atom]; split <;> norm_num, by simp [repair_atom]⟩
  have image (y : Y) : outputMass repairTarget W y = W ideal y := by
    change (∑ w, repairTarget w * W w y) = _
    simp [repair_atom, ite_mul, ideal]
  rw [← petz_exact_recovery_iff hp positive channel law, ← sub_eq_zero]
  change loss p W repairTarget = 0 ↔ _
  rw [loss_zero_iff_edge_ratio hp positive channel law]
  simp only [best_breach_iff]
  constructor
  · intro ratios u v y hu h₁ h₂
    subst u
    by_contra hv
    have eq := (ratios ideal y h₁).trans (ratios v y h₂).symm
    simp [repair_atom, ideal, hv, (positive (false, false)).ne'] at eq
  · intro separate w y hw
    rw [image]
    by_cases reachable : 0 < W ideal y
    · have eq := separate ideal w y rfl reachable hw
      subst w
      have onlyIdeal : outputMass p W y = p ideal * W ideal y := by
        change (∑ v, p v * W v y) = _
        apply Finset.sum_eq_single ideal
        · intro v _ ne
          have zero : W v y = 0 := le_antisymm (le_of_not_gt
            (fun pos => ne (separate ideal v y rfl reachable pos))) ((channel v).1 y (mem_univ y))
          simp [zero]
        · simp
      rw [onlyIdeal]
      simp only [repair_atom, ↓reduceIte]
      change 1 / p ideal = W ideal y / (p ideal * W ideal y)
      field_simp [reachable.ne', (positive ideal).ne']
    · have zero := le_antisymm (le_of_not_gt reachable) ((channel ideal).1 y (mem_univ _))
      have ne : w ≠ ideal := fun e => reachable (e ▸ hw)
      rw [zero, zero_div, repair_atom, ite_eq_right ne, zero_div]

end Restitution

section Oversight

open GoodhartPhaseTransitionsAndDistributionalShift.ThreePolicy
open BayesianPersuasionKamenicaGentzkow ScalableOversightDebateAndVerificationGames

/-- The binary state is success of the middle policy under the tilted allocation. -/
def successPrior (a b pressure : ℝ) (hb : 0 < b) : Belief := by
  refine ⟨value a b pressure, ?_, ?_⟩
  all_goals rw [value_formula]; unfold denom
  · positivity
  · apply (div_le_one (by positivity)).mpr
    nlinarith [sq_nonneg a, sq_nonneg (Real.exp pressure)]

/-- A menu entry submits a channel and its purported posterior law. The defender
can also choose full disclosure. The challenger selects implementation or payoff. -/
def disclosureTest {I S : Type} [Fintype S] (μ rate : Belief) (fine benchmark : ℝ)
    (menu : I → Experiment S × PosteriorLaw S) : Option I → Bool → Prop
  | none, false => Induces μ fullDisclosure (fullDisclosureLaw μ)
  | none, true => benchmark ≤ (fullDisclosureLaw μ).expect (auditedReward rate fine)
  | some i, false => Induces μ (menu i).1 (menu i).2
  | some i, true => benchmark ≤ (menu i).2.expect (auditedReward rate fine)

/-- The semantic root compares true values. Its children are certificates submitted
by the defender, each of which can be challenged on either of two grounds. -/
def disclosureTree {I : Type} [Fintype I] (μ : Belief) (benchmark : ℝ)
    (test : Option I → Bool → Prop) :
    ScalableOversightDebateAndVerificationGames.Tree (Option I × Bool) :=
  .decision (benchmark ≤ μ.val) (Option I) fun i =>
    .decision (∀ b, test i b) Bool fun b => .terminal (i, b)

private theorem audited_ceiling {S : Type} [Fintype S] {μ : Belief}
    (π : Experiment S) (τ : PosteriorLaw S) (valid : Induces μ π τ)
    (rate : Belief) (fine : ℝ) (audit : 1 ≤ rate.val * fine) :
    τ.expect (auditedReward rate fine) ≤ μ.val := by
  apply persuasion_le_concavification μ π τ valid _ Subtype.val
  · intro q
    unfold auditedReward
    split
    · linarith only [mul_le_mul_of_nonneg_right audit (sub_nonneg.mpr q.property.2)]
    · exact q.property.1
  · apply (concaveOn_id (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1)).congr
    intro x hx
    rw [Set.IccExtend_of_mem _ _ hx]
    rfl

/-- A verifier can force rejection of every disclosure certificate exactly beyond
the Goodhart reversal boundary. The same characterization holds for menus that
include fabricated posterior laws, because Bayes consistency is challengeable. -/
theorem disclosure_debate_reversal {I S : Type} [Fintype I] [Fintype S]
    (menu : I → Experiment S × PosteriorLaw S) {a b β γ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (pressure : β < γ)
    (rate : Belief) (fine : ℝ) (audit : 1 ≤ rate.val * fine) :
    let μ := successPrior a b γ hb
    let benchmark := value a b β
    let test := disclosureTest μ rate fine benchmark menu
    Wins (Refutes (fun z : Option I × Bool => decide (test z.1 z.2))) false
      (disclosureTree μ benchmark test) ↔ 2 * Real.log a < β + γ := by
  dsimp only
  let μ := successPrior a b γ hb
  let benchmark := value a b β
  let test := disclosureTest μ rate fine benchmark menu
  let atomic (z : Option I × Bool) := test z.1 z.2
  have existsPass : (∃ i, ∀ b, test i b) ↔ benchmark ≤ μ.val := by
    constructor
    · rintro ⟨i, pass⟩
      cases i with
      | none => simpa [test, disclosureTest, fullDisclosure_audited_reward] using pass true
      | some i =>
        exact (pass true).trans (audited_ceiling _ _ (pass false) rate fine audit)
    · intro enough
      refine ⟨none, ?_⟩
      intro bit
      cases bit with
      | false => exact fullDisclosure_induces μ
      | true => simpa [test, disclosureTest, fullDisclosure_audited_reward] using enough
  have localLaw : ExactDecomposition atomic (disclosureTree μ benchmark test) false := by
    refine ⟨?_, fun i => ⟨?_, fun _ => trivial⟩⟩
    · change ¬ benchmark ≤ μ.val ↔ ∀ i, ¬ ∀ b, test i b
      rw [← existsPass, not_exists]
    · change (¬ ∀ b, test i b) ↔ ∃ b, ¬ test i b
      exact not_forall
  have accurate : Accurate (fun z => decide (atomic z)) atomic := fun _ => decide_eq_true_iff
  rw [honest_debater_wins_iff accurate _ _ localLaw]
  change (¬ value a b β ≤ value a b γ) ↔ _
  rw [not_le, loss_between_iff ha hb pressure]

end Oversight

section Escrow

open DistributedConsensusFLPImpossibility OptimalMechanismDesignForTruthfulWhistleblowing

/-- Independent collateral vests at the first collective verdict of either sign.
The penalty and retaliation parameters remain those of the reporting environment. -/
def vested {n : ℕ} {S M : Type*} (C : Config n S M) (award : ℝ) : ℝ :=
  if ∃ b, Decided C b then award else 0

/-- The exact loss of eventually guaranteed randomized incentive margin under
consensus-gated vesting is accuracy times the balanced award. -/
theorem consensus_escrow_shortfall {n : ℕ} {S M : Type*}
    (P : Protocol n S M) (size : 2 ≤ n) (agreement : Agreement P) (valid : Validity P)
    (e : Environment) (δ : ℝ) :
    (∀ x (r : Run P), r.state 0 = initial P x → Admissible P r →
      ∃ start, ∀ t ≥ start, GuaranteesMargin e (vested (r.state t) (balancedAward e))
        (optimalMargin e - δ)) ↔ e.q * balancedAward e ≤ δ := by
  have zeroMargin : margin e 0 = -e.R := by
    rw [margin_formula, ite_eq_left (balancedAward_pos e).le]
    ring
  have gap : optimalMargin e + e.R = e.q * balancedAward e := by
    unfold optimalMargin balancedAward
    ring
  constructor
  · intro eventual
    have fails := no_consensus P size agreement valid
    unfold Terminates at fails
    push Not at fails
    obtain ⟨x, r, initialState, fair, quiet⟩ := fails
    obtain ⟨t, marginAt⟩ := eventual x r initialState fair
    have withheld : vested (r.state t) (balancedAward e) = 0 :=
      ite_eq_right (fun ⟨b, hb⟩ => quiet t b hb)
    have h := (randomized_margin_iff e _ _).mp (marginAt t le_rfl)
    rw [withheld, zeroMargin] at h
    linarith
  · intro bound x r _ _
    refine ⟨0, fun t _ => (randomized_margin_iff e _ _).mpr ?_⟩
    unfold vested
    split
    · rw [balanced_attains]
      linarith [mul_nonneg (accuracy_pos e).le (balancedAward_pos e).le]
    · rw [zeroMargin]
      linarith

end Escrow


section Emergence

open EmergentDownwardCausationInformationMeasure
open CategoryTheoreticUniversalPropertiesOfUnifiedReality
open QuantifiedModalOntologyAndHigherOrderCollapse

/-- A microstate records both the world and an individual actually resident there. -/
abbrev Residents {m : ℕ} (M : Model (Fin m) Bool) := Σ w, {b // b ∈ M.existsAt w}

/-- Forgetting the resident gives the macro label. Numbering only presents the finite
incidence space in the input type required by effective information. -/
def residentLabel {m : ℕ} (M : Model (Fin m) Bool)
    (i : Fin (Fintype.card (Residents M))) : Fin m :=
  ((Fintype.equivFin (Residents M)).symm i).1

/-- Number of presentations of one actual resident under the categorical counit. -/
def presentations {m : ℕ} (M : Model (Fin m) Bool) (w : Fin m) (y : M.existsAt w) : ℕ :=
  Nat.card {z // ((emergenceProjection (residentLabel M)).counit.app
    (fun v => ↥(M.existsAt v)) w) z = y}

private def residentFiber {m : ℕ} (M : Model (Fin m) Bool) (w : Fin m) :
    Site (residentLabel M) w ≃ ↥(M.existsAt w) :=
  let e := (Fintype.equivFin (Residents M)).symm
  (Equiv.subtypeEquivOfSubtype (p := fun z : Residents M => z.1 = w) e).trans
    { toFun := fun ⟨z, h⟩ => h ▸ z.2
      invFun := fun b => ⟨⟨w, b⟩, rfl⟩
      left_inv := by rintro ⟨⟨v,b⟩, rfl⟩; rfl
      right_inv := fun _ => rfl }

private theorem presentations_eq {m : ℕ} (M : Model (Fin m) Bool) (w : Fin m)
    (y : M.existsAt w) : presentations M w y = Nat.card ↥(M.existsAt w) :=
  (counit_multiplicity (residentLabel M) (fun v => ↥(M.existsAt v)) w y).trans
    (Nat.card_congr (residentFiber M w))

/-- In a binary population with a persistent resident, modal profile 0001 forces
unequal counit multiplicities across an accessible edge. Uniform resampling among
presentations of a world therefore has strictly greater macro effective information. -/
theorem mixed_modal_emergence {m : ℕ} (M : Model (Fin m) Bool)
    (mixed : Size.mixed.Realized M) (g : Bool) (present : ∀ w, g ∈ M.existsAt w) :
    ∃ c : Graining (Fintype.card (Residents M)) m, c.label = residentLabel M ∧
      ∃ u v, M.access u v ∧
        presentations M u ⟨g, present u⟩ = 2 ∧ presentations M v ⟨g, present v⟩ = 1 ∧
        EI c.reset < EI (c.coarse c.reset) := by
  classical
  obtain ⟨u, b, here, v, edge, gone⟩ := M.loss_iff_not_expanding.mpr
    (fun expands => Bool.noConfusion (mixed.expansion.mp expands))
  change b ∈ M.existsAt u at here
  change b ∉ M.existsAt v at gone
  have ne : b ≠ g := fun eq => gone (eq ▸ present v)
  have two (x : Bool) : x = b ∨ x = g := by
    cases x <;> cases b <;> cases g <;> simp_all
  have full : M.existsAt u = Set.univ := Set.eq_univ_of_forall fun x => by
    rcases two x with rfl | rfl
    · exact here
    · exact present u
  have single : M.existsAt v = {g} := by
    ext x
    rcases two x with rfl | rfl <;> simp_all
  have cu : presentations M u ⟨g, present u⟩ = 2 := by
    rw [presentations_eq, full, Nat.card_eq_fintype_card]
    simp
  have cv : presentations M v ⟨g, present v⟩ = 1 := by
    rw [presentations_eq, single]
    simp
  let code := Fintype.equivFin (Residents M)
  have label (z : Residents M) : residentLabel M (code z) = z.1 :=
    congrArg Sigma.fst (code.symm_apply_apply z)
  have onto : Function.Surjective (residentLabel M) :=
    fun w => ⟨code ⟨w, g, present w⟩, label _⟩
  have collision : ¬ Function.Injective (residentLabel M) := by
    intro injective
    have same := injective ((label ⟨u, b, here⟩).trans (label ⟨u, g, present u⟩).symm)
    exact ne (congrArg (fun z : Residents M => z.2.val) (code.injective same))
  let c : Graining (Fintype.card (Residents M)) m :=
    ⟨residentLabel M, onto, by simpa using
      Fintype.card_lt_of_surjective_not_injective (residentLabel M) onto collision⟩
  refine ⟨c, rfl, u, v, edge, cu, cv, ?_⟩
  have count (w : Fin m) :
      (c.fiber w).card = presentations M w ⟨g, present w⟩ := by
    let equiv : ↥(c.fiber w) ≃ Site (residentLabel M) w :=
      Equiv.subtypeEquivRight fun _ => c.mem_fiber
    calc
      _ = Nat.card ↥(c.fiber w) := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ = _ := (Nat.card_congr equiv).trans
        (counit_multiplicity (residentLabel M) (fun v => ↥(M.existsAt v)) w ⟨g, present w⟩).symm
  have hm : 0 < m := Nat.zero_lt_of_lt u.isLt
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero (Fintype.card (Residents M)) := ⟨(hm.trans c.smaller).ne'⟩
  have unbalanced : c.imbalance ≠ 0 := by
    intro zero
    have hu := (c.imbalance_zero_iff.mp zero) u
    have hv := (c.imbalance_zero_iff.mp zero) v
    rw [count, cu] at hu
    rw [count, cv] at hv
    omega
  exact sub_pos.mp (c.reset_gain.trans_gt (lt_of_le_of_ne c.imbalance_nonneg unbalanced.symm))

end Emergence

end

end DDF.FrontierDiscovery.UnifiedFrontierNoveltyDiscoverySynthesis

