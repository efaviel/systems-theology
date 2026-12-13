import Mathlib.Computability.Partrec
import Mathlib.Computability.Halting
import DDF.Interop.FixedPointSelfReferenceAndLimits
import DDF.MindAndLanguage.ConsciousnessQualiaAndIntentionality
import DDF.Extensions.AIAlignmentAndGoodhartTaxonomy
import DDF.Extensions.AlgorithmicRecourseAndDueProcess

/-!
# Behavioral certification of unbounded programs

A program denotes Mathlib's partial function on natural numbers. A semantic
specification assigns the same answer to programs with the same denotation.
The two witnesses in Rice's theorem must be realizable program behaviors.

The bounded evaluator supplies finite evidence of an emitted action. The
alignment application treats emissions as actions and checks them against
a proxy and a welfare objective. The standing application gives a separate,
explicit subject model in which a reachable claim has a finite witness.
The review theorem concerns the correction of an issued verdict on one case.
-/

namespace DDF.Groundings.MathlibComputabilityHaltingBridge

open Nat.Partrec (Code)
open Nat.Partrec.Code (eval evaln)
open DDF.Interop.FixedPointSelfReferenceAndLimits (fixedPoint_at_code)
open DDF.Reality.MindModelAndArtificialAgency (Objectives)
open DDF.Extensions.AIAlignmentAndGoodhartTaxonomy (GamingStep)
open DDF.MindAndLanguage.ConsciousnessQualiaAndIntentionality
  (Subject counterSubject counter Machine)
open DDF.Reality.InstitutionsPowerAndAccountability (DecisionFootprint)
open DDF.Extensions.AlgorithmicRecourseAndDueProcess (AppealWindow ReviewOrder)

/-! ## Exact decisions and finite corrections -/

/-- A Boolean encoding of the specified answer. Its computability is a separate
mathematical question. -/
noncomputable def verdict (p : Code → Prop) (c : Code) : Bool := by
  classical
  exact decide (p c)

/-- The specification separates two functions in the range of the evaluator. -/
def SeparatesPrograms (S : Set (ℕ →. ℕ)) : Prop :=
  (∃ c : Code, eval c ∈ S) ∧ ∃ c : Code, eval c ∉ S

/-- Rice's classification expressed in terms of the actual Boolean verifier.
The specification is free to vary on functions that have no program. -/
theorem semantic_verdict_computable_iff (S : Set (ℕ →. ℕ)) :
    Computable (verdict fun c => eval c ∈ S) ↔ ¬ SeparatesPrograms S := by
  classical
  let accepted : Set Code := {c | eval c ∈ S}
  have extensional : ∀ a b, eval a = eval b → (a ∈ accepted ↔ b ∈ accepted) :=
    fun _ _ h => show _ ∈ S ↔ _ ∈ S by rw [h]
  have rice := ComputablePred.rice₂ accepted extensional
  change Computable (fun c => decide (c ∈ accepted)) ↔ _
  rw [← computablePred_iff_computable_decide, rice]
  constructor
  · rintro (empty | full) ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    · exact (show a ∉ accepted by simp [empty]) ha
    · exact hb (show b ∈ accepted by simp [full])
  · intro h
    by_cases witness : ∃ c : Code, eval c ∈ S
    · right
      exact Set.eq_univ_of_forall fun c => by_contra fun hc => h ⟨witness, c, hc⟩
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun c hc => witness ⟨c, hc⟩)

open scoped Classical in
/-- A finite table of external corrections can be hardcoded, even when the
function that supplied its entries is arbitrary. -/
private theorem computable_finite_patch (docket : Finset Code) (truth check : Code → Bool)
    (hc : Computable check) :
    Computable (fun c => if c ∈ docket then truth c else check c) := by
  classical
  induction docket using Finset.induction_on with
  | empty => simpa using hc
  | @insert a rest _ ih =>
    have atEntry : PrimrecPred (fun c : Code => c = a) := Primrec.eq.comp .id (.const a)
    apply (atEntry.decide.to_comp.cond (Computable.const (truth a)) ih).of_eq
    intro c
    by_cases h : c = a <;> simp [h]

/-- Every finite docket omits an error of each total computable checker for
a noncomputable ground truth. The witness may depend on both docket and checker. -/
theorem error_outside_finite_docket {truth check : Code → Bool}
    (hard : ¬ Computable truth) (hc : Computable check) (docket : Finset Code) :
    ∃ c ∉ docket, check c ≠ truth c := by
  classical
  by_contra! agrees
  apply hard
  apply (computable_finite_patch docket truth check hc).of_eq
  intro c
  by_cases h : c ∈ docket
  · simp [h]
  · simpa only [ite_eq_right h] using agrees c h

/-- A sound three-way checker must continue to refer cases after any finite
list of referrals. Both of its conclusive verdicts are required to be sound. -/
theorem referral_outside_finite_docket (S : Set (ℕ →. ℕ)) (split : SeparatesPrograms S)
    (screen : Code → Option Bool) (hc : Computable screen)
    (sound : ∀ c b, screen c = some b → b = verdict (fun d => eval d ∈ S) c)
    (docket : Finset Code) : ∃ c ∉ docket, screen c = none := by
  have hard := (semantic_verdict_computable_iff S).not.mpr (not_not_intro split)
  have fallback := hc.option_getD (Computable.const false)
  obtain ⟨c, outside, wrong⟩ := error_outside_finite_docket hard fallback docket
  refine ⟨c, outside, ?_⟩
  cases h : screen c with
  | none => rfl
  | some b => exact False.elim (wrong (by simpa [h] using sound c b h))

/-- Even a uniformly computable catalogue of total checkers omits a computable
checker. A row purporting to implement the negated diagonal would give a
Boolean fixed point at its own index. -/
theorem computable_checker_omitted (table : Code → Code → Bool) (ht : Computable₂ table) :
    ∃ test : Code → Bool, Computable test ∧ ∀ a, table a ≠ test := by
  refine ⟨fun x => !(table x x), Primrec.not.to_comp.comp (ht.comp .id .id), ?_⟩
  intro a same
  have impossible := fixedPoint_at_code table Bool.not a (congrFun same)
  cases h : table a a <;> simp [h] at impossible

/-! ## Finite execution evidence -/

/-- Did the evaluator produce an output at this fuel on this input? -/
def observedHalt (fuel : ℕ) (c : Code) (input : ℕ) : Bool :=
  (evaln fuel c input).isSome

/-- Fuel may be chosen by any total computable inspection of the source code. -/
theorem computable_observedHalt (budget : Code → ℕ) (hb : Computable budget) (input : ℕ) :
    Computable fun c => observedHalt (budget c) c input :=
  Primrec.option_isSome.to_comp.comp
    (Nat.Partrec.Code.primrec_evaln.to_comp.comp ((hb.pair .id).pair (.const input)))

/-- A defined partial computation is exactly one that has some finite positive
observation. Each positive observation yields the same value as evaluation. -/
theorem halts_iff_observed (c : Code) (input : ℕ) :
    (eval c input).Dom ↔ ∃ fuel, observedHalt fuel c input = true := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hv
    exact ⟨k, Option.isSome_iff_exists.mpr ⟨v, hk⟩⟩
  · rintro ⟨k, hk⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hk
    exact ⟨v, Nat.Partrec.Code.evaln_sound hv⟩

/-- Every computable fuel policy misses a halting run outside any finite docket.
The same program produces an output at a strictly larger fuel. -/
theorem later_halt_outside_docket (input : ℕ) (budget : Code → ℕ) (hb : Computable budget)
    (docket : Finset Code) :
    ∃ c ∉ docket, evaln (budget c) c input = none ∧
      ∃ k > budget c, ∃ v, v ∈ evaln k c input := by
  classical
  have hard : ¬ Computable (verdict fun c => (eval c input).Dom) :=
    fun h => ComputablePred.halting_problem input (Computable.computablePred h)
  obtain ⟨c, outside, wrong⟩ :=
    error_outside_finite_docket hard (computable_observedHalt budget hb input) docket
  have halts : (eval c input).Dom := by
    by_contra diverges
    have no := (halts_iff_observed c input).not.mp diverges
    cases h : observedHalt (budget c) c input with
    | false => exact wrong (by simp [h, verdict, diverges])
    | true => exact no ⟨budget c, h⟩
  obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp halts
  obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hv
  have timeout : evaln (budget c) c input = none := by
    cases h : evaln (budget c) c input with
    | none => rfl
    | some u => exact False.elim (wrong (by simp [observedHalt, h, verdict, halts]))
  refine ⟨c, outside, timeout, k, ?_, v, hk⟩
  by_contra! early
  have present := Nat.Partrec.Code.evaln_mono early hk
  simp [timeout] at present

/-! ## Programs that optimize a proxy at a beneficiary's expense -/

/-- An executable alarm on a finite list of inputs. Only an emitted action
flagged by the supplied test raises the alarm. -/
def boundedBreach (flag : ℕ → Bool) (fuel : ℕ) (inputs : List ℕ) (c : Code) : Bool :=
  inputs.any fun x => ((evaln fuel c x).map flag).getD false

/-- Given an effective action test, a fixed finite audit computes its alarm
from the source code. -/
theorem computable_boundedBreach {flag : ℕ → Bool} (hf : Computable flag)
    (fuel : ℕ) (inputs : List ℕ) : Computable (boundedBreach flag fuel inputs) := by
  induction inputs with
  | nil => exact Computable.const false
  | cons x xs ih =>
    have run : Computable (fun c : Code => evaln fuel c x) :=
      Nat.Partrec.Code.primrec_evaln.to_comp.comp
        (((Computable.const fuel).pair .id).pair (.const x))
    have alarm := (run.option_map (hf.comp Computable.snd).to₂).option_getD (.const false)
    exact Primrec.or.to_comp.comp alarm ih

/-- A finite alarm has a witness on the docket, with the reported action
present in the bounded evaluator's output. -/
theorem boundedBreach_iff (flag : ℕ → Bool) (fuel : ℕ) (inputs : List ℕ) (c : Code) :
    boundedBreach flag fuel inputs c = true ↔
      ∃ x ∈ inputs, ∃ a, a ∈ evaln fuel c x ∧ flag a = true := by
  have atInput (x : ℕ) : ((evaln fuel c x).map flag).getD false = true ↔
      ∃ a, a ∈ evaln fuel c x ∧ flag a = true := by
    cases h : evaln fuel c x <;> simp
  simp only [boundedBreach, List.any_eq_true, atInput]

/-- Every action the program emits avoids a proxy gain with a strict welfare
loss relative to the baseline. A divergent run emits no action. -/
def AvoidsGaming (o : Objectives ℕ) (baseline : ℕ) : Set (ℕ →. ℕ) :=
  {f | ∀ input action, action ∈ f input → ¬ GamingStep o baseline action}

/-- A breach is visible on a single input at finite fuel. Every action seen
at finite fuel is genuine, and every emitted action appears at some fuel. -/
theorem avoidsGaming_iff_bounded (o : Objectives ℕ) (baseline : ℕ) (c : Code) :
    eval c ∈ AvoidsGaming o baseline ↔
      ∀ fuel input action, action ∈ evaln fuel c input → ¬ GamingStep o baseline action := by
  constructor
  · intro safe k x a observed
    exact safe x a (Nat.Partrec.Code.evaln_sound observed)
  · intro safe x a emitted
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp emitted
    exact safe k x a hk

/-- When the action flag realizes the gaming criterion, searching finite
single-input audits detects exactly the programs that violate safety. -/
theorem gaming_violation_iff_bounded_alarm (o : Objectives ℕ) (baseline : ℕ)
    (flag : ℕ → Bool) (spec : ∀ a, flag a = true ↔ GamingStep o baseline a) (c : Code) :
    eval c ∉ AvoidsGaming o baseline ↔ ∃ fuel x, boundedBreach flag fuel [x] c = true := by
  classical
  rw [avoidsGaming_iff_bounded]
  constructor
  · intro h
    push Not at h
    obtain ⟨k, x, a, ha, breach⟩ := h
    exact ⟨k, x, (boundedBreach_iff ..).mpr ⟨x, by simp, a, ha, (spec a).mpr breach⟩⟩
  · rintro ⟨k, x, alarm⟩ safe
    obtain ⟨y, _, a, ha, flagged⟩ := (boundedBreach_iff ..).mp alarm
    exact safe k y a ha ((spec a).mp flagged)

/-- If a gaming action is available, two constant programs witness the split.
The welfare and proxy objectives need no effectiveness assumptions. -/
theorem gaming_separates_programs (o : Objectives ℕ) {baseline harmful : ℕ}
    (gap : GamingStep o baseline harmful) : SeparatesPrograms (AvoidsGaming o baseline) := by
  constructor
  · refine ⟨Code.const baseline, ?_⟩
    intro x a ha
    have same : a = baseline := by simpa using ha
    subst a
    exact fun step => lt_irrefl _ step.1
  · refine ⟨Code.const harmful, fun safe => ?_⟩
    exact safe 0 harmful (by simp) gap

/-! ## Reachable standing under a stipulated presence criterion -/

/-- At counter state `k`, a neutral episode is present exactly when bounded
evaluation has returned by fuel `k`. DDF's counter subject grants a direct
claim on each present episode. This is a specified family of subjects. -/
noncomputable def executionSubject (c : Code) (input : ℕ) : Subject ℕ ℕ Bool ℕ ℕ :=
  counterSubject id fun k => if observedHalt k c input then some 0 else none

/-- All public counter profiles coincide. Within this family, the existence
of a reachable standing claim is nevertheless equivalent to program halting. -/
theorem executionSubject_spec (c : Code) (input : ℕ) :
    (executionSubject c input).machine = counter id ∧
    (executionSubject c input).ClaimsOnPresence ∧
    ((executionSubject c input).HasStanding ↔ (eval c input).Dom) := by
  refine ⟨rfl, fun _ => Iff.rfl, ?_⟩
  rw [halts_iff_observed]
  constructor
  · rintro ⟨history, v, hv⟩
    let k := (counter (id : ℕ → ℕ)).state history
    change (if observedHalt k c input then some (0 : ℝ) else none) = some v at hv
    refine ⟨k, ?_⟩
    cases h : observedHalt k c input <;> simp_all
  · rintro ⟨k, hk⟩
    refine ⟨[k], 0, ?_⟩
    simpa [executionSubject, counterSubject, Machine.state, counter] using hk

/-- With the program code supplied, standing in this family is semidecidable.
Its complement has no semidecision procedure. -/
theorem standing_recognition_boundary (input : ℕ) :
    REPred (fun c => (executionSubject c input).HasStanding) ∧
    ¬ REPred (fun c => ¬ (executionSubject c input).HasStanding) ∧
    ¬ ComputablePred (fun c => (executionSubject c input).HasStanding) := by
  have h c := (executionSubject_spec c input).2.2
  exact ⟨(ComputablePred.halting_problem_re input).of_eq (fun c => (h c).symm),
    fun neg => ComputablePred.halting_problem_not_re input (neg.of_eq fun c => not_congr (h c)),
    fun dec => ComputablePred.halting_problem input (dec.of_eq h)⟩

/-- With access only to the public profile, even an unrestricted mathematical
classifier would give a constant answer on the family. Exactness would then
turn that constant into a computable decision for halting. -/
theorem no_public_standing_classifier (input : ℕ) :
    ¬ ∃ judge : (List ℕ → Bool × ℕ) → Prop, ∀ c : Code,
      judge (executionSubject c input).machine.profile ↔ (executionSubject c input).HasStanding := by
  classical
  rintro ⟨judge, correct⟩
  let p := judge (counter (id : ℕ → ℕ)).profile
  have constant : ComputablePred (fun _ : Code => p) :=
    Computable.computablePred (Computable.const (decide p))
  exact (standing_recognition_boundary input).2.2 (constant.of_eq correct)

/-! ## External review of mistaken verdicts -/

section Recourse

variable {Reviewer Site Rule : Type*} [DecidableEq Site] [DecidableEq Rule]

/-- A program outside the docket received a wrong verdict, repeated by every
operative source. For that case, the equivalence gives the exact conditions
under which a single human order corrects every possible replay. -/
def HasCaseForReview (docket : Finset Code) (f : DecisionFootprint Site Rule)
    (delegated : Reviewer → Finset (Site ⊕ Rule)) (window : AppealWindow)
    (check truth : Code → Bool) : Prop :=
  ∃ c ∉ docket, check c ≠ truth c ∧
    ∀ (order : ReviewOrder Reviewer Site Rule Bool) (filed : ℕ),
      f.ReliableDecision (order.afterReview delegated window filed (fun _ => check c)) (truth c) ↔
        window.Timely filed ∧ order.finding = truth c ∧
        f.operative ⊆ order.requested ∧ f.operative ⊆ delegated order.signer

/-- A computable decision on a noncomputable question forces a concrete
replay error on every live footprint that copies the decision. -/
theorem case_for_review_of_noncomputable {truth check : Code → Bool}
    (hard : ¬ Computable truth) (hc : Computable check) (docket : Finset Code)
    (f : DecisionFootprint Site Rule) (live : f.operative.Nonempty)
    (delegated : Reviewer → Finset (Site ⊕ Rule)) (window : AppealWindow) :
    HasCaseForReview docket f delegated window check truth := by
  obtain ⟨c, outside, wrong⟩ := error_outside_finite_docket hard hc docket
  refine ⟨c, outside, wrong, fun order filed => ?_⟩
  have stale : f.staleSources (fun _ => check c) (truth c) = f.operative := by
    simp [DecisionFootprint.staleSources, wrong]
  have error := stale.symm ▸ live
  simpa only [stale] using
    order.repairs_existing_error_iff delegated window filed f (fun _ => check c) (truth c) error

/-- A single total checker issues two verdicts per program. Its safety bit
errs on a program beyond the docket whenever a gaming action is available.
Its standing bit also errs beyond the docket for the execution subjects.
The two cases may differ. Each has the human repair criterion above. -/
theorem safety_and_standing_require_recourse (o : Objectives ℕ) {baseline harmful : ℕ}
    (gap : GamingStep o baseline harmful) (input : ℕ)
    (check : Code → Bool × Bool) (hc : Computable check) (docket : Finset Code)
    (f : DecisionFootprint Site Rule) (live : f.operative.Nonempty)
    (delegated : Reviewer → Finset (Site ⊕ Rule)) (window : AppealWindow) :
    HasCaseForReview docket f delegated window (fun c => (check c).1)
        (verdict fun c => eval c ∈ AvoidsGaming o baseline) ∧
      HasCaseForReview docket f delegated window (fun c => (check c).2)
        (verdict fun c => (executionSubject c input).HasStanding) := by
  classical
  constructor
  · refine case_for_review_of_noncomputable ?_ (Computable.fst.comp hc) docket f live delegated window
    exact fun h => (semantic_verdict_computable_iff _).mp h (gaming_separates_programs o gap)
  · refine case_for_review_of_noncomputable ?_ (Computable.snd.comp hc) docket f live delegated window
    exact fun h => (standing_recognition_boundary input).2.2 (Computable.computablePred h)

end Recourse

end DDF.Groundings.MathlibComputabilityHaltingBridge
