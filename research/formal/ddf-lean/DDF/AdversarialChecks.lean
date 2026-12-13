import Duper
import DDF.Meta.KernelHygieneAndVacuityAudit
import DDF.Foundations.CausalGraphsAndProvenance
import DDF.MathematicsAndInformation
import DDF.Metaphysics
import DDF.WholeAccount
import DDF.Reality.DisputeResolutionEngine
import DDF.Reality.InstitutionsPowerAndAccountability
import DDF.Rivals.TotalUtilitarianismAndLongtermism
import DDF.Extensions.EschatologicalConvergenceModels
import DDF.Extensions.IntergenerationalObligationsAndEcology

/-! Consequences at the boundaries between the formal models. -/
namespace DDF.AdversarialChecks

open Foundations AgencyChoiceAndIncentives
open Reality.GoodPrivationAndSuffering Reality.InstitutionsPowerAndAccountability
open Rivals.TotalUtilitarianismAndLongtermism

section Creation
open Metaphysics ModalAndOntology

/-- An accessible world without this creation defeats necessity of the corresponding will. -/
theorem modal_alternative_refutes_necessary_will (M : CreationModel) (w : M.World)
    (alternative : w ∈ M.frame.dia {v | ¬ M.thisCreationActual v}) :
    w ∉ M.frame.box {v | M.willsThisCreation v} :=
  show ¬ (∀ v, M.frame.access w v → M.willsThisCreation v) from by
    duper [show ∃ v, M.frame.access w v ∧ ¬ M.thisCreationActual v from alternative,
      CreationModel.efficacious M]

/-- With an actual creation and an accessible alternative, collapse already fails for
the language containing just the creative will. -/
theorem alternate_creation_refutes_global_collapse (M : CreationModel) (w : M.World)
    (actual : M.thisCreationActual w) (alternative : w ∈ M.frame.dia {v | ¬ M.thisCreationActual v}) :
    ¬ (∀ p : Set M.World, p ⊆ M.frame.box p) := by
  duper [M.dependent w actual, modal_alternative_refutes_necessary_will M w alternative,
    fun (collapse : ∀ p : Set M.World, p ⊆ M.frame.box p) =>
      @collapse {v | M.willsThisCreation v} w]
end Creation

section Odds
open WholeAccount ProbabilityAndBayesianInference

theorem historical_threshold_iff_positive_log (w : OddsWeights) (shared : w.BF_sci = 1) :
    1 / (w.priorOdds * w.BF_suff) < w.BF_res * w.BF_cid ↔
      0 < Real.log w.priorOdds + ([w.BF_sci, w.BF_suff, w.BF_res, w.BF_cid].map Real.log).sum := by
  duper [(posterior_odds_exact_threshold w shared).1,
    show w.posteriorOdds = PosteriorOdds w.priorOdds [w.BF_sci, w.BF_suff, w.BF_res, w.BF_cid] from rfl,
    one_lt_posteriorOdds_iff (xs := [w.BF_sci, w.BF_suff, w.BF_res, w.BF_cid]) w.prior_pos
      (List.forall_mem_cons.mpr ⟨w.sci_pos, List.forall_mem_cons.mpr ⟨w.suff_pos,
        List.forall_mem_cons.mpr ⟨w.res_pos, List.forall_mem_singleton.mpr w.cid_pos⟩⟩⟩)]
end Odds

/-- The scalar binary-entropy formula on a normalized chapter source has the
same nonnegative one-bit range as the finite-alphabet Shannon definition. -/
theorem binary_source_entropy_bounds (p : MathematicsAndInformation.Source Bool) :
    0 ≤ InformationAndCoding.binaryEntropy (p.mass true) ∧
      InformationAndCoding.binaryEntropy (p.mass true) ≤ 1 := by
  duper [show MathematicsAndInformation.entropy p = InformationAndCoding.binaryEntropy (p.mass true)
      from InformationAndCoding.entropy_bool_eq p.total,
    MathematicsAndInformation.entropy_nonneg p, MathematicsAndInformation.uniform_maximizes p,
    MathematicsAndInformation.fair_bit_entropy]

section Review

/-- For a commissioned, eligible, recused investigator the game's three operational
vetoes are sufficient to decide the case whenever that investigator is the only route. -/
theorem single_route_robust_iff_independent {A B : Type*} (g : EntrustedInstitution A B)
    (p i : A) (b : B) (apart : p ≠ i) (eligible : g.eligible p b i)
    (onlyRoute : ∀ j, j ∈ g.commissioned p b ↔ j = i) :
    (g.reviewGame p b i apart).RobustTruthful ↔ g.IndependentAccountability p b := by
  duper [onlyRoute, eligible, apart, g.independent_iff_protected_route p b,
    show (g.reviewGame p b i apart).RobustTruthful ↔ g.exposure p b i = ∅ from
      (g.reviewGame p b i apart).robustTruthful_iff_controls_empty] {preprocessing := no_preprocessing}

/-- A common retaliation channel defeats every recused game, even if nobody intervenes. -/
theorem retaliation_veto_precludes_robust_game {A B : Type*} (g : EntrustedInstitution A B)
    (p i : A) (b : B) (apart : p ≠ i) (member : i ∈ g.commissioned p b)
    (control : g.RetaliationChannel p b) : ¬ (g.reviewGame p b i apart).RobustTruthful := by
  duper [control.2 i member, fun h : (g.reviewGame p b i apart).RobustTruthful =>
    show Lever.retaliation ∉ g.exposure p b i from
      ((g.reviewGame p b i apart).robustTruthful_iff.mp h).2.2] {preprocessing := no_preprocessing}
end Review

section Distribution

theorem unredressed_member_precludes_floor_after_other_gain {B : Type*} [DecidableEq B]
    (h : WelfareHistory B) (s : Finset B) (i j : B) (member : i ∈ s) (apart : i ≠ j)
    (short : ¬ IndividualRedress h i) (gain : ℝ) :
    ¬ FloorOn s 0 (fun b => Function.update h.review j (h.review j + gain) b - h.baseline b) := by
  let paid := Function.update h.review j (h.review j + gain)
  duper [short, show h.baseline i ≤ paid i ↔ IndividualRedress h i from
    giving_to_another_preserves_redress h apart gain,
    show 0 ≤ paid i - h.baseline i ↔ h.baseline i ≤ paid i from sub_nonneg,
    fun (hf : FloorOn s 0 (fun b => paid b - h.baseline b)) => hf i member]

/-- Among injured bearers, the rival's redress judgment has the recovery threshold
measured on the original history, even when other bearers improve. -/
theorem utilitarian_redress_iff_loss_covered {B : Type*} (h : WelfareHistory B) (i : B)
    (injury : h.acute i < h.baseline i) :
    Redressed i h.baseline h.acute h.review ↔ h.loss i ≤ h.review i - h.acute i := by
  duper [show Redressed i h.baseline h.acute h.review ↔
    h.acute i < h.baseline i ∧ IndividualRedress h i from Iff.rfl,
    injury, individualRedress_iff_recovery_covers_loss injury]

/-- The rival's optimal binary choice can strictly prefer the outcome that
violates the identified bearer's floor. Ties are excluded by the strict comparison. -/
theorem sacrifice_wins_but_fails_floor {B : Type*} [Fintype B] [DecidableEq B]
    (i : B) (before after : B → ℝ) (floor : ℝ) (short : after i < floor)
    (gain : before i - after i < ∑ j ∈ Finset.univ.erase i, (after j - before j)) :
    ¬ BinaryChoice (total before) (total after) false ∧
      ¬ FloorOn Finset.univ floor after := by
  have keepLoses : ¬ BinaryChoice (total before) (total after) false := fun keep => by
    duper [((sacrifice_threshold i before after).mpr gain false).mp keep, Bool.false_ne_true]
  have veto : ¬ FloorOn Finset.univ floor after := fun safe => by
    duper [safe i (Finset.mem_univ i), not_le_of_gt short]
  duper [keepLoses, veto] {preprocessing := no_preprocessing}

/-- A cohort saving plan fits the rival's universal bearer floor precisely when
both the remaining current endowment and the matured saving clear the requirement. -/
theorem saving_meets_bearer_floor_iff (floor endowment gross saving : ℝ) :
    MeetsFloor floor (fun future : Bool => if future then gross * saving else endowment - saving) ↔
      floor ≤ endowment - saving ∧ floor ≤ gross * saving := by
  let receipts (future : Bool) := if future then gross * saving else endowment - saving
  duper [Extensions.IntergenerationalObligationsAndEcology.cohortFloor_iff floor endowment gross saving,
    show Extensions.IntergenerationalObligationsAndEcology.CohortFloor floor endowment gross saving ↔
      MeetsFloor floor receipts from floorOn_univ]

/-- Some pipeline reaches every bearer within the fee-inclusive budget. -/
private def FullServiceWithin {B : Type*} (s : Finset B) (claim fee : B → ℝ) (budget : ℝ) : Prop :=
  ∃ q : ProvisionPipeline B, q.entitled = claim ∧ (∀ i ∈ s, q.FullyReached i) ∧
    ∑ i ∈ s, (q.allocated i + fee i) ≤ budget

/-- Paying all claims at the exact minimum also funds an actual full-service pipeline. -/
theorem minimum_budget_delivers_every_claim {B : Type*} (s : Finset B) (claim fee : B → ℝ)
    (hc : ∀ i, 0 ≤ claim i) (hf : ResourceAllocationAndFairness.FloorOn s 0 fee) :
    ∃ q : ProvisionPipeline B, q.entitled = claim ∧ (∀ i ∈ s, q.FullyReached i) ∧
      ∑ i ∈ s, (q.allocated i + fee i) ≤ (∑ i ∈ s, claim i) + ∑ i ∈ s, fee i :=
  let minimum := (∑ i ∈ s, claim i) + ∑ i ∈ s, fee i
  have funds : ResourceAllocationAndFairness.BudgetFeasible s claim fee minimum :=
    ResourceAllocationAndFairness.budgetFeasible_at_minimum (fun i _ => hc i) hf
  show FullServiceWithin s claim fee minimum from by
    duper [funds, show ResourceAllocationAndFairness.BudgetFeasible s claim fee minimum ↔
      FullServiceWithin s claim fee minimum from
      ProvisionPipeline.full_service_with_friction_iff claim fee hc s minimum hf]
      {preprocessing := no_preprocessing}
end Distribution

section Destiny
open Reality.JusticeRedressAndFinality Extensions.EschatologicalConvergenceModels

/-- Reading both sustenance premises on a decision record identifies the unique
branch on which an invitation was effectively accepted. -/
theorem good_end_and_sustenance_iff_persuasion (s : PersonalState) (d : ℕ) :
    SustenanceRequiresGoodEnd (decisionRecord s d) ∧
      UnendingOntologicalSustenance (decisionRecord s d) ↔ EffectivePersuasion (decisionRecord s d) := by
  duper [good_end_iff_no_perpetual_exclusion (decisionRecord s d),
    unending_sustenance_iff_no_cessation (decisionRecord s d),
    destiny_trilemma (decisionRecord s d),
    show PerpetualConsciousExclusion (decisionRecord s d) ↔ s = .excluded from record_lasts_iff ..,
    show TerminalCessation (decisionRecord s d) ↔ s = .ceased from record_lasts_iff ..,
    show EventualReconciliation (decisionRecord s d) ↔ s = .communion from record_lasts_iff ..,
    record_persuasion_iff s d, of_decide_eq_true (rfl : decide (PersonalState.communion ≠ .ceased) = true),
    of_decide_eq_true (rfl : decide (PersonalState.communion ≠ .excluded) = true)]

theorem good_end_and_sustenance_imply_population_UR {P : Type*} (lives : P → MoralHistory)
    (good : ∀ p, SustenanceRequiresGoodEnd (lives p))
    (endures : ∀ p, UnendingOntologicalSustenance (lives p)) :
    UR (toHistory lives) := fun p => by
  duper [good p, endures p, good_end_iff_no_perpetual_exclusion (lives p),
    unending_sustenance_iff_no_cessation (lives p), destiny_trilemma (lives p),
    show Settles (toHistory lives) p .communion ↔ EventualReconciliation (lives p)
      from settles_toHistory_iff lives p .communion]
end Destiny

section Graph
open Foundations.CausalGraphsAndProvenance

/-- Updating a single node's rule in any finite ranked causal DAG leaves every
node outside that node's forward blast radius completely invariant. -/
theorem ranked_dag_revision_preserves_outside {Node : Type*} [Fintype Node] [DecidableEq Node]
    (G : RankedDAG Node) [DecidableRel G.edges] {V : Type*}
    (before after : ∀ n, G.Rule V n) (root : Node)
    (same : ∀ n, n ≠ root → before n = after n) (v : Node)
    (outside : G.inConeB root v = false) :
    G.evaluate before v = G.evaluate after v := by
  duper [outside, (G.inConeB_eq_true root v).mpr, G.blastRadius_sound before after root same v,
    Bool.false_ne_true] {preprocessing := no_preprocessing}
end Graph

section Energy
open DynamicalSystemsAndControl Reality.DisputeResolutionEngine.Landau

/-- A bias observed at the two named wells fixes the ordering of every reflected
positive probe, even when the probe is away from a stationary point. -/
theorem well_bias_iff_reflected_probe (h x : ℝ) (positive : 0 < x) :
    RightLower h ↔ V h x < V h (-x) := by
  duper [signed_bias_iff h, field_bias_iff positive h]
end Energy

open DDF.Meta.KernelHygieneAndVacuityAudit in
#ddf_audit_frontier_module {
  label := "AdversarialChecks"
  auditNonVacuous := true
  expectedPublicTheoremCount := some 15
}

end DDF.AdversarialChecks
