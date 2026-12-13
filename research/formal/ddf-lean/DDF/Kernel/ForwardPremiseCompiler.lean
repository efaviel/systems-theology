import Mathlib.Tactic
import DDF.Sources.Schema
import DDF.Kernel.MeaningExtractionEngine
import DDF.Kernel.LogicEngine

/-!
# Forward Original-Language Text-to-Premise Semantic Compiler

Implements an auditable, bottom-up formal verification pipeline:
`Explicitly Encoded Clause ASTs -> Layer 0-2 Filtering -> Sound & Complete Finite-Model Solver -> Synthesized Atom Statuses (Forced, Refuted, Active Open Hinges, Unconstrained) -> Synthesized R.PREM.* Readings -> compileProfileFromReadings -> Live LogicEngine Verdicts`.

## Explicit Modeling Boundary (Full Transparency)

The 16 `SemanticAtom` propositions, the disjunction encodings on contested
passages (such as `John 1:1-18` and `Col 1:15-20` offering both `atom` and
`neg atom` branches, or finality passages offering a 3-way disjunction), and
each passage's `statedClaimReach` tag (contrasted explicitly against its
`literalAddressee` audience tag and documented in `reachGround`) are
**explicit, auditable caller-supplied formalization inputs** rather than
unsupervised NLP parser outputs.

Mechanically verified by the kernel:
- Registered deep source IDs (`DDF.Sources.allDeepSources`), canonical-passage
  atom-domain integrity (`validateCorpusSources`), and duplicate-free in-range
  branch selections (`validateBranchChoices`),
- Exact finite-model satisfiability and entailment across all `2^16` truth
  assignments (`searchSat_sound`, `searchSat_complete`, `isSatisfiable_iff`),
- Contested Hinge 3 provenance emission (`synthesizeContestedHinge3Readings` for
  `Mark 13:32`, `Matt 24:36`, `John 14:15-28`), and downstream
  `compileCertifiedProfileFromReadings` guarantees (registered reading IDs,
  irrevocable Stage 1 philological veto compliance, contested-saying coverage,
  anti-double-charging, and domain bounds).

Caller-supplied formalization input (not mechanically inferred from raw prose):
- Mapping ancient prose text into a `LinguisticFormula` AST and choosing
  `literalAddressee` / `statedClaimReach` tags on custom clauses.

Given those explicit encodings and scope tags, a kernel-verified finite-model
solver (`searchSat_sound`, `searchSat_complete`, `isSatisfiable_iff`) computes
exhaustively over all `2^16` truth assignments:
1. **Forced-True Atoms**: propositions holding in every model satisfying all
   active Layer 0-2 clause constraints across all uneliminated branches.
2. **Forced-False Atoms**: propositions holding in zero satisfying models
   (for example, Eliphaz's strict present-retribution claim once dramatic-foil
   scoping isolates Job 4:7-9 from Job 42:7, Eccl 9:11-12, and John 9:1-7).
3. **Flat-Literal Contradictions (`UNSAT`)**: combinations whose naive
   flat-literal conjunction has zero models (for example, Job 4:7-9 vs Job 42:7,
   and flat-universalized Lev 25:35-46 vs 1 Tim 1:8-11), proving formally that
   scoping and discourse-frame extraction are mathematically required under
   these encodings.
4. **Active Open Hinges vs Unconstrained Atoms**: distinguishes propositions
   that occur in active clauses and take both values in satisfying models
   (`.openHinge`: Hinge 3 mediator status, the Hinge 4 finality trilemma, and
   the Deut 32:8-9 Qumran vs MT variant) from propositions mentioned by no
   active clause at all (`.unconstrained`: e.g., `forbidExtraditingEscapedSlave`
   when covenant-local `Deut 23:15-16` is filtered out).
5. **Scope-Retag Sensitivity and Literal-Addressee Auditing**: tests explicitly
   how re-tagging `statedClaimReach` or switching to `strictLiteralAddresseeOnly`
   shifts affected atoms between `.forcedTrue`, `.forcedFalse`, and `.unconstrained`.
6. **Unified Propagation into `DDF.Kernel.LogicEngine`**: translates solver
   outputs into executable `R.PREM.*` reading IDs (`synthesizePremiseReadings`)
   and compiles them directly through `compileTextToLogicProfileChecked` /
   `compileProfileFromReadings`, rejecting `UNSAT` branch combinations with an
   explicit `.error` (no silent collapse to neutral) while guaranteeing exact
   verdict agreement with `ReadingBridge` and neutral `.tied` / `.undetermined`
   verdicts when Hinge 3 or Hinge 4 remains unnarrowed.
-/

namespace DDF.Kernel.ForwardPremiseCompiler

open DDF.Sources
open DDF.Kernel
open DDF.Kernel.MeaningExtraction

/-! ## 1. Explicit Canonical Semantic Atoms & Linguistic Formula AST -/

/-- Sixteen propositional modeling atoms representing explicit, auditable human
formalizations of claims asserted or contested across the 26 parsed
original-language Hebrew, Aramaic, and Greek passages. -/
inductive SemanticAtom where
  | creationHasOrigin
  | divineSelfExistence
  | humanImageBearing
  | universalLoveAndJustice
  | forbidSlaveTradeAndAbduction
  | permitChattelSlaveryUniversally
  | forbidExtraditingEscapedSlave
  | impartialWitnessAndLeaderAccountability
  | strictPresentRetribution
  | innocentSufferPresently
  | bodilyResurrection
  | mediatorUncreated
  | eternalConsciousTorment
  | conditionalDestruction
  | universalRestoration
  | divineCouncilNations
  deriving DecidableEq, Repr, Inhabited

/-- Complete ordered enumeration of all 16 semantic atoms (ordering directly
constrained atoms first so 3-valued pruning resolves the solver tree rapidly). -/
def allSemanticAtoms : List SemanticAtom :=
  [ .creationHasOrigin
  , .divineSelfExistence
  , .humanImageBearing
  , .universalLoveAndJustice
  , .forbidSlaveTradeAndAbduction
  , .permitChattelSlaveryUniversally
  , .impartialWitnessAndLeaderAccountability
  , .innocentSufferPresently
  , .strictPresentRetribution
  , .bodilyResurrection
  , .forbidExtraditingEscapedSlave
  , .mediatorUncreated
  , .eternalConsciousTorment
  , .conditionalDestruction
  , .universalRestoration
  , .divineCouncilNations
  ]

theorem mem_allSemanticAtoms (a : SemanticAtom) : a ∈ allSemanticAtoms := by
  cases a <;> decide

def SemanticAtom.label : SemanticAtom → String
  | .creationHasOrigin => "Divine cosmic origination/ordering (shared across independent-clause and construct-temporal syntax; distinct from the open ex nihilo vs pre-existing tohu wa-bohu question PHIL.CG.001)"
  | .divineSelfExistence => "God exists independently without external origin"
  | .humanImageBearing => "Human beings bear God's image and inviolable worth"
  | .universalLoveAndJustice => "Universal obligation to love neighbor, do justice, and walk humbly"
  | .forbidSlaveTradeAndAbduction => "Universal prohibition on kidnapping and slave-trading human beings"
  | .permitChattelSlaveryUniversally => "Universal permission for heritable foreign chattel slavery"
  | .forbidExtraditingEscapedSlave => "Prohibition on handing an escaped slave back to a master"
  | .impartialWitnessAndLeaderAccountability => "Impartial witness required and predatory rulers held accountable"
  | .strictPresentRetribution => "The innocent never suffer or perish in this life (Eliphaz thesis)"
  | .innocentSufferPresently => "Innocent persons genuinely experience unjust suffering in this life"
  | .bodilyResurrection => "Future bodily raising of the dead"
  | .mediatorUncreated => "The cosmic mediator of all created things is uncreated"
  | .eternalConsciousTorment => "Final judgment entails unending conscious punishment"
  | .conditionalDestruction => "Final judgment entails terminal destruction / perishing"
  | .universalRestoration => "Final judgment culminates in restoration of all"
  | .divineCouncilNations => "Nations apportioned by sons of God (4QDeut^j / Old Greek vs MT)"

/-- Propositional logical AST representing the semantic constraint encoded by
an original-language clause branch. -/
inductive LinguisticFormula where
  | top
  | bot
  | atom (a : SemanticAtom)
  | neg (φ : LinguisticFormula)
  | conj (φ ψ : LinguisticFormula)
  | disj (φ ψ : LinguisticFormula)
  | impl (φ ψ : LinguisticFormula)
  deriving DecidableEq, Repr, Inhabited

/-- Exact Boolean semantics of a `LinguisticFormula` under a total truth
assignment `M : SemanticAtom → Bool`. -/
def evalFormula (M : SemanticAtom → Bool) : LinguisticFormula → Bool
  | .top => true
  | .bot => false
  | .atom a => M a
  | .neg φ => !(evalFormula M φ)
  | .conj φ ψ => evalFormula M φ && evalFormula M ψ
  | .disj φ ψ => evalFormula M φ || evalFormula M ψ
  | .impl φ ψ => !(evalFormula M φ) || evalFormula M ψ

/-- A model `M` satisfies a list of formulas iff every formula evaluates to `true`. -/
def satisfiesAll (fs : List LinguisticFormula) (M : SemanticAtom → Bool) : Prop :=
  ∀ f ∈ fs, evalFormula M f = true

/-- Disjunction across a list of admissible lexical or manuscript branches
(if empty, `top` adds no fabricated constraint). -/
def branchDisjunction : List LinguisticFormula → LinguisticFormula
  | [] => .top
  | [f] => f
  | f :: rest => .disj f (branchDisjunction rest)

/-! ## 2. Sound & Complete 3-Valued Pruning Finite-Model Solver -/

/-- Partial truth environment mapping assigned atoms to Booleans. -/
abbrev PartialEnv := List (SemanticAtom × Bool)

def lookupEnv (env : PartialEnv) (a : SemanticAtom) : Option Bool :=
  match env.find? (fun p => p.1 == a) with
  | some (_, v) => some v
  | none => none

/-- A total model `M` agrees with partial environment `env` iff every assigned
pair `(a, v)` in `env` has `M a = v`. -/
def agrees (env : PartialEnv) (M : SemanticAtom → Bool) : Prop :=
  ∀ a v, lookupEnv env a = some v → M a = v

/-- Kleene 3-valued partial evaluation for early sound pruning. -/
def partialEval (env : PartialEnv) : LinguisticFormula → Option Bool
  | .top => some true
  | .bot => some false
  | .atom a => lookupEnv env a
  | .neg φ => (partialEval env φ).map (!·)
  | .conj φ ψ =>
    match partialEval env φ, partialEval env ψ with
    | some false, _ => some false
    | _, some false => some false
    | some true, some true => some true
    | _, _ => none
  | .disj φ ψ =>
    match partialEval env φ, partialEval env ψ with
    | some true, _ => some true
    | _, some true => some true
    | some false, some false => some false
    | _, _ => none
  | .impl φ ψ =>
    match partialEval env φ, partialEval env ψ with
    | some false, _ => some true
    | _, some true => some true
    | some true, some false => some false
    | _, _ => none

theorem partialEval_sound {env : PartialEnv} {M : SemanticAtom → Bool}
    (hAgree : agrees env M) (φ : LinguisticFormula) (b : Bool)
    (hEval : partialEval env φ = some b) :
    evalFormula M φ = b := by
  induction φ generalizing b with
  | top =>
    simp only [partialEval, Option.some.injEq] at hEval
    subst hEval; rfl
  | bot =>
    simp only [partialEval, Option.some.injEq] at hEval
    subst hEval; rfl
  | atom a =>
    exact hAgree a b hEval
  | neg φ ih =>
    simp only [partialEval] at hEval
    cases h1 : partialEval env φ with
    | none => rw [h1] at hEval; simp at hEval
    | some v =>
      rw [h1] at hEval
      simp only [Option.map_some, Option.some.injEq] at hEval
      subst hEval
      simp [evalFormula, ih v h1]
  | conj φ ψ ih1 ih2 =>
    simp only [partialEval] at hEval
    cases h1 : partialEval env φ with
    | none =>
      cases h2 : partialEval env ψ with
      | none => rw [h1, h2] at hEval; simp at hEval
      | some v2 =>
        rw [h1, h2] at hEval
        cases v2 <;> simp at hEval
        subst hEval
        have hB := ih2 false h2
        simp [evalFormula, hB]
    | some v1 =>
      cases h2 : partialEval env ψ with
      | none =>
        rw [h1, h2] at hEval
        cases v1 <;> simp at hEval
        subst hEval
        have hA := ih1 false h1
        simp [evalFormula, hA]
      | some v2 =>
        rw [h1, h2] at hEval
        have hA := ih1 v1 h1
        have hB := ih2 v2 h2
        cases v1 <;> cases v2 <;> simp at hEval <;> subst hEval <;> simp [evalFormula, hA, hB]
  | disj φ ψ ih1 ih2 =>
    simp only [partialEval] at hEval
    cases h1 : partialEval env φ with
    | none =>
      cases h2 : partialEval env ψ with
      | none => rw [h1, h2] at hEval; simp at hEval
      | some v2 =>
        rw [h1, h2] at hEval
        cases v2 <;> simp at hEval
        subst hEval
        have hB := ih2 true h2
        simp [evalFormula, hB]
    | some v1 =>
      cases h2 : partialEval env ψ with
      | none =>
        rw [h1, h2] at hEval
        cases v1 <;> simp at hEval
        subst hEval
        have hA := ih1 true h1
        simp [evalFormula, hA]
      | some v2 =>
        rw [h1, h2] at hEval
        have hA := ih1 v1 h1
        have hB := ih2 v2 h2
        cases v1 <;> cases v2 <;> simp at hEval <;> subst hEval <;> simp [evalFormula, hA, hB]
  | impl φ ψ ih1 ih2 =>
    simp only [partialEval] at hEval
    cases h1 : partialEval env φ with
    | none =>
      cases h2 : partialEval env ψ with
      | none => rw [h1, h2] at hEval; simp at hEval
      | some v2 =>
        rw [h1, h2] at hEval
        cases v2 <;> simp at hEval
        subst hEval
        have hB := ih2 true h2
        simp [evalFormula, hB]
    | some v1 =>
      cases h2 : partialEval env ψ with
      | none =>
        rw [h1, h2] at hEval
        cases v1 <;> simp at hEval
        subst hEval
        have hA := ih1 false h1
        simp [evalFormula, hA]
      | some v2 =>
        rw [h1, h2] at hEval
        have hA := ih1 v1 h1
        have hB := ih2 v2 h2
        cases v1 <;> cases v2 <;> simp at hEval <;> subst hEval <;> simp [evalFormula, hA, hB]

/-- Extend a partial environment by setting atom `a` to `b` (prepends so newest
binding wins on lookup, only invoked for unassigned atoms). -/
def extendEnv (env : PartialEnv) (a : SemanticAtom) (b : Bool) : PartialEnv :=
  (a, b) :: env

theorem agrees_extendEnv {env : PartialEnv} {M : SemanticAtom → Bool}
    {a : SemanticAtom} (hAgree : agrees env M) (_hUnassigned : lookupEnv env a = none) :
    agrees (extendEnv env a (M a)) M := by
  intro x v hx
  unfold extendEnv lookupEnv at hx
  simp only [List.find?_cons] at hx
  by_cases hxa : (a == x) = true
  · rw [hxa] at hx
    simp only [Option.some.injEq] at hx
    have heq : a = x := beq_iff_eq.mp hxa
    subst heq
    exact hx
  · have hfalse : (a == x) = false := by
      cases h : (a == x) <;> simp_all
    rw [hfalse] at hx
    exact hAgree x v hx

/-- Default completion of a partial environment to a total model `SemanticAtom → Bool`
(assigns `false` to any unconstrained atom). -/
def defaultModelOfEnv (env : PartialEnv) : SemanticAtom → Bool :=
  fun a => (lookupEnv env a).getD false

theorem agrees_defaultModelOfEnv (env : PartialEnv) :
    agrees env (defaultModelOfEnv env) := by
  intro a v hv
  simp [defaultModelOfEnv, hv]

/-- Exact finite-model satisfiability solver using sound 3-valued pruning over
the unassigned atom list. -/
def searchSat (unassigned : List SemanticAtom) (fs : List LinguisticFormula)
    (env : PartialEnv) : Bool :=
  if fs.any (fun f => partialEval env f == some false) then
    false
  else if fs.all (fun f => partialEval env f == some true) then
    true
  else
    match unassigned with
    | [] => false
    | a :: rest =>
      match lookupEnv env a with
      | some _ => searchSat rest fs env
      | none =>
        searchSat rest fs (extendEnv env a true) ||
        searchSat rest fs (extendEnv env a false)

/-- Soundness of `searchSat`: if `searchSat` returns `true`, there exists a
concrete total truth model `M : SemanticAtom → Bool` agreeing with `env` and
satisfying 100% of formulas in `fs`. -/
theorem searchSat_sound (unassigned : List SemanticAtom) (fs : List LinguisticFormula)
    (env : PartialEnv) (hSat : searchSat unassigned fs env = true) :
    ∃ M : SemanticAtom → Bool, agrees env M ∧ satisfiesAll fs M := by
  induction unassigned generalizing env with
  | nil =>
    unfold searchSat at hSat
    split_ifs at hSat with hFalse hTrue
    · exact ⟨defaultModelOfEnv env, agrees_defaultModelOfEnv env, fun f hf => by
        have hAll := List.all_eq_true.mp hTrue f hf
        exact partialEval_sound (agrees_defaultModelOfEnv env) f true (beq_iff_eq.mp hAll)⟩
  | cons a rest ih =>
    unfold searchSat at hSat
    split_ifs at hSat with hFalse hTrue
    · exact ⟨defaultModelOfEnv env, agrees_defaultModelOfEnv env, fun f hf => by
        have hAll := List.all_eq_true.mp hTrue f hf
        exact partialEval_sound (agrees_defaultModelOfEnv env) f true (beq_iff_eq.mp hAll)⟩
    · dsimp only at hSat
      cases hLk : lookupEnv env a with
      | some _ =>
        rw [hLk] at hSat
        exact ih env hSat
      | none =>
        rw [hLk] at hSat
        simp only [Bool.or_eq_true] at hSat
        rcases hSat with hT | hF
        · obtain ⟨M, hAg, hSatM⟩ := ih (extendEnv env a true) hT
          refine ⟨M, ?_, hSatM⟩
          intro x v hx
          apply hAg x v
          unfold extendEnv lookupEnv
          simp only [List.find?_cons]
          have hne : (a == x) = false := by
            cases hax : (a == x)
            · rfl
            · have heq : a = x := beq_iff_eq.mp hax
              subst heq
              rw [hLk] at hx
              exact nomatch hx
          rw [hne]
          exact hx
        · obtain ⟨M, hAg, hSatM⟩ := ih (extendEnv env a false) hF
          refine ⟨M, ?_, hSatM⟩
          intro x v hx
          apply hAg x v
          unfold extendEnv lookupEnv
          simp only [List.find?_cons]
          have hne : (a == x) = false := by
            cases hax : (a == x)
            · rfl
            · have heq : a = x := beq_iff_eq.mp hax
              subst heq
              rw [hLk] at hx
              exact nomatch hx
          rw [hne]
          exact hx

private theorem partialEval_complete_of_total {env : PartialEnv}
    (hTotal : ∀ a : SemanticAtom, (lookupEnv env a).isSome = true)
    (φ : LinguisticFormula) :
    (partialEval env φ).isSome = true := by
  induction φ with
  | top => rfl
  | bot => rfl
  | atom a => exact hTotal a
  | neg φ ih =>
    simp only [partialEval]
    cases h : partialEval env φ with
    | none => rw [h] at ih; simp at ih
    | some _ => rfl
  | conj φ ψ ih1 ih2 =>
    simp only [partialEval]
    cases h1 : partialEval env φ <;> cases h2 : partialEval env ψ
    · rw [h1] at ih1; simp at ih1
    · rw [h1] at ih1; simp at ih1
    · rw [h2] at ih2; simp at ih2
    · rename_i b1 b2; cases b1 <;> cases b2 <;> rfl
  | disj φ ψ ih1 ih2 =>
    simp only [partialEval]
    cases h1 : partialEval env φ <;> cases h2 : partialEval env ψ
    · rw [h1] at ih1; simp at ih1
    · rw [h1] at ih1; simp at ih1
    · rw [h2] at ih2; simp at ih2
    · rename_i b1 b2; cases b1 <;> cases b2 <;> rfl
  | impl φ ψ ih1 ih2 =>
    simp only [partialEval]
    cases h1 : partialEval env φ <;> cases h2 : partialEval env ψ
    · rw [h1] at ih1; simp at ih1
    · rw [h1] at ih1; simp at ih1
    · rw [h2] at ih2; simp at ih2
    · rename_i b1 b2; cases b1 <;> cases b2 <;> rfl

/-- Completeness of `searchSat`: if ANY total model `M` agrees with `env` and
satisfies all formulas in `fs` (and `unassigned` covers all remaining unassigned
atoms), then `searchSat unassigned fs env` is guaranteed to return `true`. -/
theorem searchSat_complete (unassigned : List SemanticAtom) (fs : List LinguisticFormula)
    (env : PartialEnv) (M : SemanticAtom → Bool)
    (hCover : ∀ a : SemanticAtom, lookupEnv env a = none → a ∈ unassigned)
    (hAgree : agrees env M) (hSat : satisfiesAll fs M) :
    searchSat unassigned fs env = true := by
  induction unassigned generalizing env with
  | nil =>
    unfold searchSat
    have hNotFalse : fs.any (fun f => partialEval env f == some false) = false := by
      cases hAny : fs.any (fun f => partialEval env f == some false)
      · rfl
      · obtain ⟨f, hfMem, hfFalse⟩ := List.any_eq_true.mp hAny
        have hEv := partialEval_sound hAgree f false (beq_iff_eq.mp hfFalse)
        have hM := hSat f hfMem
        rw [hM] at hEv
        exact nomatch hEv
    have hTotal : ∀ a : SemanticAtom, (lookupEnv env a).isSome = true := by
      intro a
      cases h : lookupEnv env a with
      | none => exact nomatch (hCover a h)
      | some _ => rfl
    have hAllTrue : fs.all (fun f => partialEval env f == some true) = true := by
      refine List.all_eq_true.mpr fun f hf => ?_
      have hIsSome := partialEval_complete_of_total hTotal f
      cases hEv : partialEval env f with
      | none => rw [hEv] at hIsSome; simp at hIsSome
      | some b =>
        have hEq := partialEval_sound hAgree f b hEv
        have hM := hSat f hf
        rw [hM] at hEq
        subst hEq
        rfl
    simp [hNotFalse, hAllTrue]
  | cons a rest ih =>
    unfold searchSat
    have hNotFalse : fs.any (fun f => partialEval env f == some false) = false := by
      cases hAny : fs.any (fun f => partialEval env f == some false)
      · rfl
      · obtain ⟨f, hfMem, hfFalse⟩ := List.any_eq_true.mp hAny
        have hEv := partialEval_sound hAgree f false (beq_iff_eq.mp hfFalse)
        have hM := hSat f hfMem
        rw [hM] at hEv
        exact nomatch hEv
    rw [hNotFalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with hTrue
    · rfl
    · cases hLk : lookupEnv env a with
      | some v =>
        apply ih env _ hAgree
        intro x hx
        have hMem := hCover x hx
        rcases List.mem_cons.mp hMem with rfl | hRest
        · rw [hLk] at hx; exact nomatch hx
        · exact hRest
      | none =>
        have hAgExt : agrees (extendEnv env a (M a)) M := agrees_extendEnv hAgree hLk
        have hCovExt : ∀ x : SemanticAtom, lookupEnv (extendEnv env a (M a)) x = none → x ∈ rest := by
          intro x hx
          have hne : a ≠ x := by
            intro heq; subst heq
            unfold extendEnv lookupEnv at hx
            simp at hx
          have hxEnv : lookupEnv env x = none := by
            unfold extendEnv lookupEnv at hx
            simp only [List.find?_cons] at hx
            have hbf : (a == x) = false := by
              cases h : (a == x)
              · rfl
              · exact absurd (beq_iff_eq.mp h) hne
            rw [hbf] at hx
            exact hx
          rcases List.mem_cons.mp (hCover x hxEnv) with rfl | hRest
          · exact absurd rfl hne
          · exact hRest
        have hRec := ih (extendEnv env a (M a)) hCovExt hAgExt
        cases hMa : M a with
        | true =>
          rw [hMa] at hRec
          simp [hRec]
        | false =>
          rw [hMa] at hRec
          simp [hRec]

/-- Top-level exact satisfiability predicate over all 16 semantic atoms. -/
def isSatisfiable (fs : List LinguisticFormula) : Bool :=
  searchSat allSemanticAtoms fs []

/-- Soundness & completeness equivalence for `isSatisfiable`. -/
theorem isSatisfiable_iff (fs : List LinguisticFormula) :
    isSatisfiable fs = true ↔ ∃ M : SemanticAtom → Bool, satisfiesAll fs M := by
  constructor
  · intro h
    obtain ⟨M, _, hSat⟩ := searchSat_sound allSemanticAtoms fs [] h
    exact ⟨M, hSat⟩
  · rintro ⟨M, hSat⟩
    exact searchSat_complete allSemanticAtoms fs [] M
      (fun a _ => mem_allSemanticAtoms a)
      (fun _ _ h => nomatch h) hSat

/-- Finite-model status of a `SemanticAtom` computed by the exact solver from
a compiled clause constraint list, distinguishing active open hinges (where at
least one active formula mentions the atom and both values occur in satisfying models)
from unconstrained atoms (where no active formula mentions the atom). -/
inductive SynthesizedStatus where
  | corpusInconsistent
  | forcedTrue
  | forcedFalse
  | openHinge
  | unconstrained
  deriving DecidableEq, Repr, Inhabited

def SynthesizedStatus.label : SynthesizedStatus → String
  | .corpusInconsistent => "UNSAT (Corpus Contradiction)"
  | .forcedTrue => "FORCED TRUE (Entailed by Active Encoded Clauses)"
  | .forcedFalse => "FORCED FALSE (Refuted by Active Encoded Clauses)"
  | .openHinge => "OPEN HINGE (Constrained by Active Clauses, Both Sides Satisfiable)"
  | .unconstrained => "UNCONSTRAINED (No Active Clause Mentions Atom)"

/-- True iff `SemanticAtom` `a` occurs syntactically inside formula `φ`. -/
def atomOccursInFormula (a : SemanticAtom) : LinguisticFormula → Bool
  | .top => false
  | .bot => false
  | .atom b => a == b
  | .neg φ => atomOccursInFormula a φ
  | .conj φ ψ => atomOccursInFormula a φ || atomOccursInFormula a ψ
  | .disj φ ψ => atomOccursInFormula a φ || atomOccursInFormula a ψ
  | .impl φ ψ => atomOccursInFormula a φ || atomOccursInFormula a ψ

/-- True iff `SemanticAtom` `a` occurs syntactically in at least one formula of `fs`. -/
def atomOccursInFormulas (a : SemanticAtom) (fs : List LinguisticFormula) : Bool :=
  fs.any (atomOccursInFormula a)

/-- Non-occurrence irrelevance lemma: changing a truth assignment only on an
atom `a` that does not occur in `φ` leaves `evalFormula` unchanged. -/
theorem evalFormula_irrelevant_of_not_occurs {M₁ M₂ : SemanticAtom → Bool} {a : SemanticAtom}
    (hAgree : ∀ x, x ≠ a → M₁ x = M₂ x) (φ : LinguisticFormula)
    (hNotOcc : atomOccursInFormula a φ = false) :
    evalFormula M₁ φ = evalFormula M₂ φ := by
  induction φ with
  | top => rfl
  | bot => rfl
  | atom b =>
    have hne : b ≠ a := by
      intro heq
      subst heq
      simp [atomOccursInFormula] at hNotOcc
    exact hAgree b hne
  | neg φ ih =>
    simp only [atomOccursInFormula] at hNotOcc
    simp [evalFormula, ih hNotOcc]
  | conj φ ψ ih1 ih2 =>
    cases h1 : atomOccursInFormula a φ <;> cases h2 : atomOccursInFormula a ψ <;>
      simp [atomOccursInFormula, h1, h2] at hNotOcc
    simp [evalFormula, ih1 h1, ih2 h2]
  | disj φ ψ ih1 ih2 =>
    cases h1 : atomOccursInFormula a φ <;> cases h2 : atomOccursInFormula a ψ <;>
      simp [atomOccursInFormula, h1, h2] at hNotOcc
    simp [evalFormula, ih1 h1, ih2 h2]
  | impl φ ψ ih1 ih2 =>
    cases h1 : atomOccursInFormula a φ <;> cases h2 : atomOccursInFormula a ψ <;>
      simp [atomOccursInFormula, h1, h2] at hNotOcc
    simp [evalFormula, ih1 h1, ih2 h2]

/-- Classify any `SemanticAtom` via the exact finite-model solver:
1. If `fs` is unsatisfiable -> `.corpusInconsistent`.
2. Else if `a` does not occur syntactically in `fs` -> `.unconstrained`.
3. Else check satisfiability with `a` fixed true vs false to distinguish
   `.forcedTrue`, `.forcedFalse`, and `.openHinge`. -/
def synthesizeAtomStatus (fs : List LinguisticFormula) (a : SemanticAtom) : SynthesizedStatus :=
  if !atomOccursInFormulas a fs then
    if isSatisfiable fs then .unconstrained else .corpusInconsistent
  else
    let satTrue := isSatisfiable (.atom a :: fs)
    let satFalse := isSatisfiable (.neg (.atom a) :: fs)
    match satTrue, satFalse with
    | false, false => .corpusInconsistent
    | true, false => .forcedTrue
    | false, true => .forcedFalse
    | true, true => .openHinge

/-- Theorem (Forced-True Soundness): whenever `synthesizeAtomStatus fs a = .forcedTrue`,
`M a = true` holds in EVERY model satisfying `fs` (and at least one model exists). -/
theorem synthesizeAtomStatus_forcedTrue_sound (fs : List LinguisticFormula) (a : SemanticAtom)
    (h : synthesizeAtomStatus fs a = .forcedTrue) :
    (∃ M, satisfiesAll fs M) ∧ (∀ M, satisfiesAll fs M → M a = true) := by
  unfold synthesizeAtomStatus at h
  cases hOcc : atomOccursInFormulas a fs with
  | false =>
    cases hSat : isSatisfiable fs <;> simp [hOcc, hSat] at h
  | true =>
    cases hT : isSatisfiable (.atom a :: fs) <;>
    cases hF : isSatisfiable (.neg (.atom a) :: fs) <;>
    simp [hOcc, hT, hF] at h
    obtain ⟨M0, hSat0⟩ := (isSatisfiable_iff _).mp hT
    refine ⟨⟨M0, fun f hf => hSat0 f (List.mem_cons_of_mem _ hf)⟩, ?_⟩
    intro M hSatM
    cases hMa : M a with
    | true => rfl
    | false =>
      have hNegSat : satisfiesAll (.neg (.atom a) :: fs) M := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf'
        · simp [evalFormula, hMa]
        · exact hSatM f hf'
      have hFTrue := (isSatisfiable_iff _).mpr ⟨M, hNegSat⟩
      rw [hF] at hFTrue
      exact nomatch hFTrue

/-- Theorem (Forced-False Soundness): whenever `synthesizeAtomStatus fs a = .forcedFalse`,
`M a = false` holds in EVERY model satisfying `fs`. -/
theorem synthesizeAtomStatus_forcedFalse_sound (fs : List LinguisticFormula) (a : SemanticAtom)
    (h : synthesizeAtomStatus fs a = .forcedFalse) :
    (∃ M, satisfiesAll fs M) ∧ (∀ M, satisfiesAll fs M → M a = false) := by
  unfold synthesizeAtomStatus at h
  cases hOcc : atomOccursInFormulas a fs with
  | false =>
    cases hSat : isSatisfiable fs <;> simp [hOcc, hSat] at h
  | true =>
    cases hT : isSatisfiable (.atom a :: fs) <;>
    cases hF : isSatisfiable (.neg (.atom a) :: fs) <;>
    simp [hOcc, hT, hF] at h
    obtain ⟨M0, hSat0⟩ := (isSatisfiable_iff _).mp hF
    refine ⟨⟨M0, fun f hf => hSat0 f (List.mem_cons_of_mem _ hf)⟩, ?_⟩
    intro M hSatM
    cases hMa : M a with
    | false => rfl
    | true =>
      have hPosSat : satisfiesAll (.atom a :: fs) M := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf'
        · simp [evalFormula, hMa]
        · exact hSatM f hf'
      have hTTrue := (isSatisfiable_iff _).mpr ⟨M, hPosSat⟩
      rw [hT] at hTTrue
      exact nomatch hTTrue

/-- Theorem (Active Open Hinge Witness Theorem): whenever
`synthesizeAtomStatus fs a = .openHinge`, `a` occurs in `fs` and there exist
TWO concrete models `M₁` and `M₂` both satisfying 100% of active constraints
`fs` such that `M₁ a = true` and `M₂ a = false`. -/
theorem synthesizeAtomStatus_openHinge_sound (fs : List LinguisticFormula) (a : SemanticAtom)
    (h : synthesizeAtomStatus fs a = .openHinge) :
    (∃ M₁, satisfiesAll fs M₁ ∧ M₁ a = true) ∧
    (∃ M₂, satisfiesAll fs M₂ ∧ M₂ a = false) := by
  unfold synthesizeAtomStatus at h
  cases hOcc : atomOccursInFormulas a fs with
  | false =>
    cases hSat : isSatisfiable fs <;> simp [hOcc, hSat] at h
  | true =>
    cases hT : isSatisfiable (.atom a :: fs) <;>
    cases hF : isSatisfiable (.neg (.atom a) :: fs) <;>
    simp [hOcc, hT, hF] at h
    obtain ⟨M₁, hSat1⟩ := (isSatisfiable_iff _).mp hT
    obtain ⟨M₂, hSat2⟩ := (isSatisfiable_iff _).mp hF
    refine ⟨⟨M₁, fun f hf => hSat1 f (List.mem_cons_of_mem _ hf), ?_⟩,
            ⟨M₂, fun f hf => hSat2 f (List.mem_cons_of_mem _ hf), ?_⟩⟩
    · exact hSat1 (.atom a) List.mem_cons_self
    · have hNeg := hSat2 (.neg (.atom a)) List.mem_cons_self
      simp only [evalFormula, Bool.not_eq_true'] at hNeg
      exact hNeg

/-- Theorem (Unconstrained Soundness): whenever `synthesizeAtomStatus fs a = .unconstrained`,
`fs` is satisfiable and `a` does not occur syntactically in any formula of `fs`. -/
theorem synthesizeAtomStatus_unconstrained_sound (fs : List LinguisticFormula) (a : SemanticAtom)
    (h : synthesizeAtomStatus fs a = .unconstrained) :
    (∃ M, satisfiesAll fs M) ∧ atomOccursInFormulas a fs = false := by
  unfold synthesizeAtomStatus at h
  cases hOcc : atomOccursInFormulas a fs with
  | false =>
    cases hSat : isSatisfiable fs with
    | false => simp [hOcc, hSat] at h
    | true => exact ⟨(isSatisfiable_iff fs).mp hSat, rfl⟩
  | true =>
    cases hT : isSatisfiable (.atom a :: fs) <;>
    cases hF : isSatisfiable (.neg (.atom a) :: fs) <;>
    simp [hOcc, hT, hF] at h

/-- Theorem (Corpus Contradiction Soundness): whenever `isSatisfiable fs = false`,
NO model `M : SemanticAtom → Bool` satisfies `fs`. -/
theorem unsat_sound (fs : List LinguisticFormula) (h : isSatisfiable fs = false) :
    ∀ M : SemanticAtom → Bool, ¬ satisfiesAll fs M := by
  intro M hSat
  have hTrue := (isSatisfiable_iff fs).mpr ⟨M, hSat⟩
  rw [h] at hTrue
  exact nomatch hTrue

/-! ## 3. Parsed Original-Language Clause Corpus & Forward Compilation -/

/-- One grammatically uneliminated lexical or manuscript reading branch on an
original-language clause. -/
structure SemanticBranch where
  branchLabel : String
  witnessOrLexicon : String
  formula : LinguisticFormula
  deriving DecidableEq, Repr, Inhabited

/-- Structured original-language clause carrying Layer 0-2 grammar,
morphology parse tag, speaker role, discourse frame, explicitly split scope
metadata (`literalAddressee` vs `statedClaimReach` with textual rationale
`reachGround`), manuscript certainty, and all uneliminated lexical or
manuscript branches. -/
structure ParsedSemanticClause where
  sourceId : String
  language : OriginalLanguage
  morphologyTag : String
  speechAct : SpeechAct
  speaker : SpeakerRole
  discourseFrame : DiscourseFrame
  literalAddressee : ScopeHorizon
  statedClaimReach : ScopeHorizon
  reachGround : String
  textualCertainty : TextualCertainty
  branches : List SemanticBranch
  deriving DecidableEq, Repr, Inhabited

/-- Extraction mode for compiling `ParsedSemanticClause`s into logical constraints:
- `strictScoped`: honors Layer 0-2 speaker, discourse frame, speech act, and
  `statedClaimReach` universal/eschatological boundaries; keeps all uneliminated
  branches open as disjunctions unless an explicit branch selection is supplied.
- `strictLiteralAddresseeOnly`: stricter scope audit that includes a clause only
  when its immediate `literalAddressee` itself is universal or eschatological
  (exposing which atoms depend on `statedClaimReach` exceeding `literalAddressee`).
- `includeLocalCovenant`: explicitly lifts local Israelite covenant statutes
  alongside universal clauses without temporal differentiation (used to expose
  the Lev 25 vs 1 Tim 1 collision).
- `flatLiteral`: naive flat literalism ignoring speaker role, discourse frame,
  and scope (used to formally prove flat literalism hits `UNSAT` collisions). -/
inductive ExtractionMode where
  | strictScoped
  | strictLiteralAddresseeOnly
  | includeLocalCovenant
  | flatLiteral
  deriving DecidableEq, Repr, Inhabited

/-- Select the active formula for a clause under a list of explicit user/profile
branch choices `(sourceId, branchIndex)`.
- If no branch choice matches `c.sourceId`, takes the exact logical disjunction
  of ALL uneliminated branches (zero narrowing).
- If a single branch choice matches `c.sourceId`, selects that branch formula
  when in range, or maps out-of-range indices to `.bot` (fail-closed `UNSAT`)
  rather than falling back to the full disjunction so even the raw formula API
  can never certify an out-of-range branch selection.
- If multiple (potentially contradictory) branch choices target the same
  `c.sourceId`, conjoins ALL selected branch formulas (mapping out-of-range
  indices to `.bot`) rather than taking the first match, so contradictory
  duplicate selections (such as `[2, 0]` and `[0, 2]` on Matthew 25) fail
  closed as `UNSAT` in every permutation. -/
def compileClauseFormula (branchChoices : List (String × Nat))
    (c : ParsedSemanticClause) : LinguisticFormula :=
  match branchChoices.filter (fun p => p.1 == c.sourceId) with
  | [] =>
    branchDisjunction (c.branches.map SemanticBranch.formula)
  | [(_, idx)] =>
    match c.branches[idx]? with
    | some br => br.formula
    | none => .bot
  | matchesList =>
    matchesList.foldl (fun acc (_, idx) =>
      let f := match c.branches[idx]? with
        | some br => br.formula
        | none => .bot
      .conj acc f) .top

/-- Determine whether a clause enters the active constraint set under a given
`ExtractionMode`. -/
def clauseActiveInMode (mode : ExtractionMode) (c : ParsedSemanticClause) : Bool :=
  match mode with
  | .flatLiteral => true
  | .strictScoped =>
    isDirectAuthoritativeVoice c.speaker &&
    isDirectAssertionFrame c.discourseFrame &&
    !isLocallyScoped c.statedClaimReach &&
    c.speechAct != .lamentPetition
  | .strictLiteralAddresseeOnly =>
    isDirectAuthoritativeVoice c.speaker &&
    isDirectAssertionFrame c.discourseFrame &&
    !isLocallyScoped c.literalAddressee &&
    c.speechAct != .lamentPetition
  | .includeLocalCovenant =>
    isDirectAuthoritativeVoice c.speaker &&
    isDirectAssertionFrame c.discourseFrame &&
    (c.statedClaimReach == .universalCreaturely ||
     c.statedClaimReach == .eschatologicalHorizon ||
     c.statedClaimReach == .covenantIsraelLocal) &&
    c.speechAct != .lamentPetition

/-- Coherence constraints from the definitions of the semantic
atoms themselves (incompatible definitions cannot co-hold: present innocent
suffering refutes "the innocent never suffer", and the three mutually exclusive
final-state definitions cannot simultaneously hold). -/
def pureDefinitionalCompatibilityConstraints : List LinguisticFormula :=
  [ -- If innocent people suffer presently, "the innocent never suffer" is false
    .impl (.atom .innocentSufferPresently) (.neg (.atom .strictPresentRetribution))
  , -- Mutual exclusivity of the three distinct final-state definitions (ECT, Annihilation, Universalism)
    .neg (.conj (.atom .eternalConsciousTorment) (.atom .conditionalDestruction))
  , .neg (.conj (.atom .eternalConsciousTorment) (.atom .universalRestoration))
  , .neg (.conj (.atom .conditionalDestruction) (.atom .universalRestoration))
  ]

/-- Explicit normative/historical bridge constraints (NOT purely definitional):
Ancient legal systems such as Exod 21:16 paired with Lev 25:44-46 and Roman
*plagium* (lex Fabia) simultaneously outlawed kidnapping/abduction while
permitting non-abduction chattel slavery (war captives, birth/debt bondage, or
foreign-market purchase). Modeling the universal prohibition on slave-trading
and abduction (`andrapodistais`, 1 Tim 1:10) as excluding universal permission
for heritable chattel slavery therefore invokes an explicit normative/historical
bridge rather than a purely definitional tautology. -/
def explicitNormativeHistoricalBridges : List LinguisticFormula :=
  [ -- Explicit normative/historical bridge (not purely definitional; cf. Exod 21:16 + Lev 25:44-46 and Roman plagium)
    .impl (.atom .forbidSlaveTradeAndAbduction) (.neg (.atom .permitChattelSlaveryUniversally))
  ]

/-- Combined compatibility and explicit normative/historical bridge constraints
evaluated alongside active clause formulas. -/
def compatibilityAndBridgeConstraints : List LinguisticFormula :=
  pureDefinitionalCompatibilityConstraints ++ explicitNormativeHistoricalBridges

/-- Activate a compatibility or explicit bridge constraint only when at least
one of its constituent atoms actually occurs in the active clause formulas
`activeFs`, so atoms completely absent from all active clauses remain
`.unconstrained`. -/
def activeCompatibilityConstraints (activeFs : List LinguisticFormula) : List LinguisticFormula :=
  compatibilityAndBridgeConstraints.filter fun c =>
    allSemanticAtoms.any fun a => atomOccursInFormula a c && atomOccursInFormulas a activeFs

/-- Compile a corpus of original-language `ParsedSemanticClause`s into a formula
set under `mode` and explicit `branchChoices`. -/
def compileCorpusFormulas (mode : ExtractionMode)
    (branchChoices : List (String × Nat))
    (clauses : List ParsedSemanticClause) : List LinguisticFormula :=
  let activeFs := (clauses.filter (clauseActiveInMode mode)).map (compileClauseFormula branchChoices)
  activeCompatibilityConstraints activeFs ++ activeFs

/-- Scope and reception are claims about different relations. Neither supplies
a terminal verdict in the compiler's vocabulary. The extra premise is exposed
for review and is never asserted by selecting a grammatical branch. -/
inductive RomansFivePremise where
  | universalSymmetry
  | faithReception
  deriving DecidableEq, Repr

def RomansFivePremise.branch : RomansFivePremise → SemanticBranch
  | .universalSymmetry =>
    ⟨"R.ER.ROM5.UNIVERSAL_SYMMETRY",
     "Repeated εἰς πάντας ἀνθρώπους gives equal scope. Restoration additionally requires effective eventual participation by every person. A uniform rate is a further assumption.", .top⟩
  | .faithReception =>
    ⟨"R.ER.ROM5.FAITH_RECEPTION",
     "Read λαμβάνοντες in 5:17 through faith in 5:1. A negative final verdict additionally requires permanent non-reception and an account of its consequences.", .top⟩

/-- Twenty-six canonical original-language passages explicitly encoded into
Layer 0-2 morphological, grammatical, split-scope (`literalAddressee` vs
`statedClaimReach`), and manuscript-branch ASTs (every `sourceId` verified
present in `DDF.Sources.allDeepSources`). -/
def canonicalSemanticCorpus : List ParsedSemanticClause :=
  [ -- 1. Gen 1:1-3: Divine cosmic origination/ordering (distinct from PHIL.CG.001 ex nihilo vs tohu wa-bohu)
    { sourceId := "SRC.OT.GEN.1.1-3"
      language := .hebrew
      morphologyTag := "Qal perf 3ms bara + direct object markers eth hashshamayim we-eth ha-arets"
      speechAct := .indicativeReport
      speaker := .narrator
      discourseFrame := .directAuthorAssertion
      literalAddressee := .covenantIsraelLocal
      statedClaimReach := .universalCreaturely
      reachGround := "Israel's hearers are the registered audience. Heaven and earth are the objects of the creation predicate, giving it universal reach under both syntactic readings. PHIL.CG.001 leaves the ex nihilo question open."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Independent-clause beginning (divine cosmic origination; compatible with ex nihilo)", "MT / LXX en arche", .atom .creationHasOrigin⟩
        , ⟨"Construct-temporal ordering clause ('when God began', divine cosmic ordering; does not prove ex nihilo, cf. PHIL.CG.001)", "Construct bereshit + bara", .atom .creationHasOrigin⟩ ] }
  , -- 2. Gen 1:26-28: Humanity created in God's image
    { sourceId := "SRC.OT.GEN.1.26-28"
      language := .hebrew
      morphologyTag := "Qal cohort 1cp naaseh + bet-preposition betsalmenu kidmutenu"
      speechAct := .indicativeReport
      speaker := .divineSpeech
      discourseFrame := .directAuthorAssertion
      literalAddressee := .universalCreaturely
      statedClaimReach := .universalCreaturely
      reachGround := "Creation commission addresses male and female humankind (adam) prior to national divisions; literal addressee and stated claim reach coincide."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Royal/functional image representation", "MT (4Q7 does not independently attest v. 26)", .atom .humanImageBearing⟩
        , ⟨"Relational/substantive likeness", "MT / LXX eikon", .atom .humanImageBearing⟩ ] }
  , -- 3. Gen 9:5-6: Universal blood-inviolability grounded in image of God
    { sourceId := "SRC.OT.TH.GEN.9.5-6"
      language := .hebrew
      morphologyTag := "Qal impf 1cs edrosh + ki betselem elohim asah eth-ha-adam"
      speechAct := .prohibition
      speaker := .divineSpeech
      discourseFrame := .directAuthorAssertion
      literalAddressee := .universalCreaturely
      statedClaimReach := .universalCreaturely
      reachGround := "Post-flood Noahic sanction addresses all surviving humankind and grounds blood-inviolability directly in human beings as such (ha-adam); literal addressee and stated claim reach coincide."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Universal human life inviolability grounded in tselem", "Noahic universal covenant", .atom .humanImageBearing⟩ ] }
  , -- 4. Gen 9:20-27: Noah's wine-waking curse on Canaan (flawed character speech)
    { sourceId := "SRC.SE1.GEN.9.20-27"
      language := .hebrew
      morphologyTag := "Qal pass ptc arur kenaan + eved avadim yihyeh"
      speechAct := .indicativeReport
      speaker := .humanFlawed
      discourseFrame := .narratedCharacterSpeech
      literalAddressee := .specificEpisode
      statedClaimReach := .specificEpisode
      reachGround := "Narrated post-flood family episode reporting Noah's curse on Canaan; both literal addressee and stated claim reach are episodic and speaker is humanFlawed."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Noah's episodic curse on Canaan", "Narrated speech of flawed patriarch", .top⟩ ] }
  , -- 5. Exod 3:14: Divine self-existence declaration (ehyeh asher ehyeh / ho on)
    { sourceId := "SRC.OT.EXOD.3.14"
      language := .hebrew
      morphologyTag := "Qal impf 1cs ehyeh asher ehyeh; LXX participle ego eimi ho on"
      speechAct := .indicativeReport
      speaker := .divineSpeech
      discourseFrame := .directAuthorAssertion
      literalAddressee := .covenantIsraelLocal
      statedClaimReach := .universalCreaturely
      reachGround := "Immediate dialogue addresses Moses for Israel at the burning bush, whereas the self-identification predicate (ehyeh asher ehyeh / LXX ho on) describes God's own unrestricted being rather than a temporary local statute."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Self-existent being (LXX ho on / MT)", "MT + LXX", .atom .divineSelfExistence⟩
        , ⟨"Dynamic self-determining covenant presence", "Hebrew imperfective aspect", .atom .divineSelfExistence⟩ ] }
  , -- 6. Exod 23:1-9: Impartial witness and prohibition on false report / crowd pressure
    { sourceId := "SRC.OT.TH.EXOD.23.1-9"
      language := .hebrew
      morphologyTag := "Qal impf 2ms lo tissa shema shav + lo tihyeh achare-rabbim"
      speechAct := .prohibition
      speaker := .propheticMessenger
      discourseFrame := .directAuthorAssertion
      literalAddressee := .covenantIsraelLocal
      statedClaimReach := .universalCreaturely
      reachGround := "Immediate audience is covenant Israel in Sinai judicial ordinances (Exod 23:1-9), whereas the prohibitions on false report, bribery, and oppressing the resident foreigner state general judicial-integrity predicates modeled as universal reach (tested under scope re-tagging below)."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Prohibition of false report and judicial partiality", "MT / SP / LXX", .atom .impartialWitnessAndLeaderAccountability⟩ ] }
  , -- 7. Lev 25:35-46: Local Israelite statute permitting foreign chattel purchase
    { sourceId := "SRC.SE1.LEV.25.35-46"
      language := .hebrew
      morphologyTag := "Qal impf 2mp tiknu + le-achuzzah le-olam (addressed to Israel at Sinai)"
      speechAct := .conditionalStatute
      speaker := .divineSpeech
      discourseFrame := .directAuthorAssertion
      literalAddressee := .covenantIsraelLocal
      statedClaimReach := .covenantIsraelLocal
      reachGround := "Addressed explicitly to Israelite landholders at Sinai distinguishing Israelites from surrounding nations; both literal addressee and stated claim reach remain covenant-local."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Heritable foreign slave acquisition (if flattened universally, asserts universal permission)", "MT / SP / 11QpaleoLev", .atom .permitChattelSlaveryUniversally⟩ ] }
  , -- 8. Deut 23:15-16 (MT 23:16-17): Local Israelite ban on returning an escaped slave
    { sourceId := "SRC.CC.DEUT.23.15-16"
      language := .hebrew
      morphologyTag := "Hiphil impf 2ms lo-tasgir eved el-adonav"
      speechAct := .prohibition
      speaker := .propheticMessenger
      discourseFrame := .directAuthorAssertion
      literalAddressee := .covenantIsraelLocal
      statedClaimReach := .covenantIsraelLocal
      reachGround := "Moses addresses Israel in 2ms ('in one of your gates') as a covenant town statute; both literal addressee and stated claim reach remain covenant-local unless explicitly lifted."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Prohibition on extraditing an escaped slave", "MT / SP / LXX", .atom .forbidExtraditingEscapedSlave⟩ ] }
  , -- 9. Deut 32:8-9: Major manuscript variant (4QDeut^j 'sons of God' vs MT 'sons of Israel')
    { sourceId := "SRC.SE1.DEUT.32.8-9"
      language := .hebrew
      morphologyTag := "Construct chain lemispar bene elohim (4QDeut^j / OG) vs bene yisrael (MT)"
      speechAct := .doxologyHymn
      speaker := .propheticMessenger
      discourseFrame := .directAuthorAssertion
      literalAddressee := .covenantIsraelLocal
      statedClaimReach := .universalCreaturely
      reachGround := "The Song of Moses addresses Israel immediately (Deut 31:30), whereas v. 8 makes a global claim about Elyon dividing the nations (goyim / bene adam)."
      textualCertainty := .majorVariantChangesSense
      branches :=
        [ ⟨"Sons of God / divine assembly allotment", "4QDeut^j + Old Greek", .atom .divineCouncilNations⟩
        , ⟨"Sons of Israel numerical correspondence", "Masoretic Text / SP", .neg (.atom .divineCouncilNations)⟩ ] }
  , -- 10. Job 4:7-9: Eliphaz asserting the innocent NEVER perish (dramatic foil)
    { sourceId := "SRC.SE3.JOB.4.7-9"
      language := .hebrew
      morphologyTag := "Interrogative mi hu naqi avad (speech of Eliphaz, later rebuked in 42:7)"
      speechAct := .question
      speaker := .humanFlawed
      discourseFrame := .dramaticFoilDialogue
      literalAddressee := .specificEpisode
      statedClaimReach := .universalCreaturely
      reachGround := "Eliphaz addresses Job in a specific wisdom-disputation episode while advancing a universally quantified retribution thesis; already quarantined from strict modes by humanFlawed speaker and dramaticFoilDialogue frame."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Strict present retribution: the innocent never perish", "Eliphaz speech in Job 4:7", .atom .strictPresentRetribution⟩ ] }
  , -- 11. Job 42:7-17: Divine rebuke of Eliphaz's speech
    { sourceId := "SRC.SE3.JOB.42.7-17"
      language := .hebrew
      morphologyTag := "Piel perf 2mp lo dibbartem elai nekhonah ke-avdi Iyyov"
      speechAct := .indicativeReport
      speaker := .divineSpeech
      discourseFrame := .directAuthorAssertion
      literalAddressee := .specificEpisode
      statedClaimReach := .universalCreaturely
      reachGround := "YHWH's immediate verdict addresses Eliphaz and his friends regarding Job's episode, while refuting Eliphaz's universal retribution claim by counterexample (tested under scope re-tagging below)."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Rebuke of Eliphaz's strict-retribution formula", "MT / LXX / 11QtgJob", .neg (.atom .strictPresentRetribution)⟩ ] }
  , -- 12. Eccl 9:11-12: Direct observation that time and chance overtake all
    { sourceId := "SRC.CC.ECCL.9.11-12"
      language := .hebrew
      morphologyTag := "Noun pair eth wa-fega yiqreh eth-kullam"
      speechAct := .wisdomObservation
      speaker := .narrator
      discourseFrame := .directAuthorAssertion
      literalAddressee := .universalCreaturely
      statedClaimReach := .universalCreaturely
      reachGround := "The registered audience is mortal hearers. Qoheleth's observation ranges over all humankind under the sun (et-kullam / ha-adam)."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Unforeseen calamity overtakes swift, strong, and wise alike", "MT / 4QQoh^a / LXX", .atom .innocentSufferPresently⟩ ] }
  , -- 13. Ps 137:1-9: Exilic imprecatory lament (filtered from universal statutes)
    { sourceId := "SRC.SE3.PS.137.1-9"
      language := .hebrew
      morphologyTag := "Interjection ashre + exilic lament petition against Babylon"
      speechAct := .lamentPetition
      speaker := .humanFaithful
      discourseFrame := .directAuthorAssertion
      literalAddressee := .specificEpisode
      statedClaimReach := .specificEpisode
      reachGround := "Judean exiles' lament addressed to Daughter Babylon; both literal addressee and stated claim reach are episodic, and speechAct is lamentPetition."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Raw exilic lament cry for talionic reprisal", "MT / 11QPs^a", .top⟩ ] }
  , -- 14. Ezek 34:1-16: Judgment on predatory shepherds exploiting the flock
    { sourceId := "SRC.OT.WP.EZEK.34.1-16"
      language := .hebrew
      morphologyTag := "Woe oracle hoy ro'e yisrael + divine deposition of exploitative rulers"
      speechAct := .propheticOracle
      speaker := .propheticMessenger
      discourseFrame := .directAuthorAssertion
      literalAddressee := .covenantIsraelLocal
      statedClaimReach := .universalCreaturely
      reachGround := "Prophetic woe oracle is addressed immediately against the shepherds (rulers) of Israel, whereas its indictment of predatory leadership is modeled here as universal claim reach (tested under scope re-tagging below)."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Rulers who feed on the flock instead of guarding the weak are deposed", "MT / LXX / Papyrus 967", .atom .impartialWitnessAndLeaderAccountability⟩ ] }
  , -- 15. Dan 12:2-3: Future bodily awakening of many sleeping in the dust
    { sourceId := "SRC.OT.DAN.12.2-3"
      language := .hebrew
      morphologyTag := "Hiphil impf 3mp yaqitsu + le-chayye olam / le-cherafot le-dir'on olam"
      speechAct := .propheticOracle
      speaker := .propheticMessenger
      discourseFrame := .directAuthorAssertion
      literalAddressee := .covenantIsraelLocal
      statedClaimReach := .eschatologicalHorizon
      reachGround := "Heavenly messenger addresses Daniel concerning his people Israel in distress, while disclosing an eschatological-horizon awakening of those sleeping in the dust."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Future raising from the dust of the earth", "MT / OG / Theodotion", .atom .bodilyResurrection⟩ ] }
  , -- 16. Mic 6:8: Direct universal ethical imperative
    { sourceId := "SRC.OT.MIC.6.8"
      language := .hebrew
      morphologyTag := "Qal inf const asot mishpat we-ahavat chesed we-hatsnia lekhet (addressed to adam)"
      speechAct := .imperativeCommand
      speaker := .propheticMessenger
      discourseFrame := .directAuthorAssertion
      literalAddressee := .universalCreaturely
      statedClaimReach := .universalCreaturely
      reachGround := "The registered setting is a covenant dispute with Israel. The universal audience tag follows the singular vocative adam ('O mortal') in this clause. The sensitivity theorem also tests the covenant-local reading."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Universal requirement to do justice, love loyalty, walk humbly", "MT / MurXII / LXX", .atom .universalLoveAndJustice⟩ ] }
  , -- 17. Matt 10:28: Destruction (apolesai) of soul and body in Gehenna
    { sourceId := "SRC.NT.MATT.10.28"
      language := .greek
      morphologyTag := "Aor act inf apolesai (to destroy / ruin) kai psychen kai soma en geenna"
      speechAct := .propheticOracle
      speaker := .divineSpeech
      discourseFrame := .directAuthorAssertion
      literalAddressee := .specificEpisode
      statedClaimReach := .eschatologicalHorizon
      reachGround := "Jesus addresses the Twelve in the mission discourse, while the warning regarding Gehenna states an eschatological-horizon predicate over soul and body."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Terminal destruction / perishing sense of apollymi", "BDAG sense 1a", .atom .conditionalDestruction⟩
        , ⟨"Ongoing ruin / unending torment sense of apollymi", "BDAG sense 1b", .atom .eternalConsciousTorment⟩
        , ⟨"Warning of severe judgment not precluding ultimate restoration", "Conditional warning / remedial reading", .atom .universalRestoration⟩ ] }
  , -- 18. Matt 22:34-40: Double love command
    { sourceId := "SRC.NT.SYN.MATT.22.34-40"
      language := .greek
      morphologyTag := "Fut act ind 2sg imperatival agapeseis Kyrios + ton plesion sou hos seauton"
      speechAct := .imperativeCommand
      speaker := .divineSpeech
      discourseFrame := .directAuthorAssertion
      literalAddressee := .specificEpisode
      statedClaimReach := .universalCreaturely
      reachGround := "Immediate dialogue answers a Pharisaic legal expert in Jerusalem, while the predicate summarizes all the Law and the Prophets as a general double-love duty."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Universal double command of love of God and neighbor", "NA28 (01, 03, W)", .atom .universalLoveAndJustice⟩ ] }
  , -- 19. Matt 25:41-46: Kolasis aionios vs zoe aionios (lexically polysemous finality)
    { sourceId := "SRC.NT.MATT.25.41-46"
      language := .greek
      morphologyTag := "Symmetric adj aionios modifying kolasis (punishment/pruning) and zoe (life)"
      speechAct := .propheticOracle
      speaker := .divineSpeech
      discourseFrame := .directAuthorAssertion
      literalAddressee := .specificEpisode
      statedClaimReach := .eschatologicalHorizon
      reachGround := "Spoken within the Olivet discourse to the disciples, while the royal judgment scene explicitly gathers all nations (panta ta ethne) at the eschatological horizon."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Unending conscious punishment (temporal-eternity symmetry)", "Traditional temporal sense of aionios", .atom .eternalConsciousTorment⟩
        , ⟨"Irreversible age-to-come destruction (permanent result)", "Resultative sense of kolasis aionios", .atom .conditionalDestruction⟩
        , ⟨"Age-long corrective pruning / remedial discipline", "Classical Greek sense of kolasis + age-pertaining aionios", .atom .universalRestoration⟩ ] }
  , -- 20. John 1:1-18: Cosmic Logos mediation (panta di' autou egeneto)
    { sourceId := "SRC.NT.JOHN.1.1-18"
      language := .greek
      morphologyTag := "Universal quantifier panta + dia + genitive + oude hen ho gegonen"
      speechAct := .indicativeReport
      speaker := .narrator
      discourseFrame := .directAuthorAssertion
      literalAddressee := .ambiguousScope
      statedClaimReach := .universalCreaturely
      reachGround := "Gospel prologue addresses unnamed Gospel readers without an explicit audience restriction, while its grammatical predicate quantifies over all created things (panta / oude hen ho gegonen)."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Unrestricted panta + irreflexivity -> Logos uncreated", "P66, P75, 01, 03 (universal quantifier scope)", .atom .mediatorUncreated⟩
        , ⟨"Instrumental/restricted panta (Philo Cher. 127 parallel) -> created agent open", "Philonic instrumental dia usage", .neg (.atom .mediatorUncreated)⟩ ] }
  , -- 21. John 9:1-7: Explicit denial that man's congenital blindness was caused by his or parents' sin
    { sourceId := "SRC.NT.JA.JOHN.9.1-7"
      language := .greek
      morphologyTag := "Correlative negation oute houtos hemarten oute hoi goneis autou"
      speechAct := .indicativeReport
      speaker := .divineSpeech
      discourseFrame := .directAuthorAssertion
      literalAddressee := .specificEpisode
      statedClaimReach := .universalCreaturely
      reachGround := "Immediate dialogue answers the disciples concerning one congenitally blind man in Jerusalem, while supplying a direct counterexample to universal sin-caused suffering (tested under scope re-tagging below)."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Congenital suffering not caused by personal/parental sin", "P66, P75, 01, 03", .atom .innocentSufferPresently⟩ ] }
  , -- 22. Rom 5:18-19: Parallel universal scope (eis pantas anthropous)
    { sourceId := "SRC.NT.ROM.5.18-19"
      language := .greek
      morphologyTag := "Symmetric prepositional phrase eis pantas anthropous (condemnation vs justification of life)"
      speechAct := .indicativeReport
      speaker := .apostolicLetter
      discourseFrame := .directAuthorAssertion
      literalAddressee := .congregationLocal
      statedClaimReach := .eschatologicalHorizon
      reachGround := "Epistle addressed immediately to Roman congregations, while the grammatical predicate compares Adam and Christ across all human beings (eis pantas anthropous) at the eschatological horizon."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ RomansFivePremise.universalSymmetry.branch
        , RomansFivePremise.faithReception.branch ] }
  , -- 23. 1 Cor 15:12-28: Bodily resurrection + God all in all (panta en pasin)
    { sourceId := "SRC.NT.1COR.15.12-28"
      language := .greek
      morphologyTag := "Anastasis nekron + subjunctive hina he ho theos panta en pasin"
      speechAct := .indicativeReport
      speaker := .apostolicLetter
      discourseFrame := .directAuthorAssertion
      literalAddressee := .congregationLocal
      statedClaimReach := .eschatologicalHorizon
      reachGround := "Epistle addressed immediately to the Corinthian congregation, while the bodily resurrection and cosmic-subjection argument (panta en pasin) states an eschatological-horizon claim."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Bodily resurrection + universal cosmic reconciliation", "P46, 01, 03 (panta en pasin)", .conj (.atom .bodilyResurrection) (.atom .universalRestoration)⟩
        , ⟨"Bodily resurrection + conditional destruction of enemies/death", "Katargeo (abolish/destroy)", .conj (.atom .bodilyResurrection) (.atom .conditionalDestruction)⟩
        , ⟨"Bodily resurrection + enduring separation of unrepentant", "Subjugation sense of hypotasso", .conj (.atom .bodilyResurrection) (.atom .eternalConsciousTorment)⟩ ] }
  , -- 24. Col 1:15-20: Firstborn of all creation + all things created through him
    { sourceId := "SRC.NT.COL.1.15-20"
      language := .greek
      morphologyTag := "Prototokos pases ktiseos + ta panta di' autou kai eis auton ektistai"
      speechAct := .doxologyHymn
      speaker := .apostolicLetter
      discourseFrame := .directAuthorAssertion
      literalAddressee := .congregationLocal
      statedClaimReach := .universalCreaturely
      reachGround := "Epistle addressed immediately to Colossian believers in the Lycus Valley, while the hymn's grammatical predicate quantifies over all created things (ta panta)."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Sovereign preeminence (uncreated mediator of ta panta)", "P46, 01, 03 (non-partitive genitive)", .atom .mediatorUncreated⟩
        , ⟨"Partitive genitive (first created Wisdom agent, cf. Prov 8:22 LXX)", "Partitive genitive reading of prototokos", .neg (.atom .mediatorUncreated)⟩ ] }
  , -- 25. 1 Tim 1:8-11: Universal vice-list prohibition of slave-traders/kidnappers
    { sourceId := "SRC.CC.1TIM.1.8-11"
      language := .greek
      morphologyTag := "Dative plural andrapodistais (kidnappers / slave-traders / enslavers) in universal law vice list"
      speechAct := .prohibition
      speaker := .apostolicLetter
      discourseFrame := .directAuthorAssertion
      literalAddressee := .congregationLocal
      statedClaimReach := .universalCreaturely
      reachGround := "Pastoral letter addressed immediately to Timothy in Ephesus, while vv. 9-10 list lawless offenses (including andrapodistais, slave-traders/kidnappers) against sound teaching generally (tested under scope re-tagging below)."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Categorical universal condemnation of slave-traders/kidnappers", "01, 02, 04 (BDAG andrapodistes)", .atom .forbidSlaveTradeAndAbduction⟩ ] }
  , -- 26. Rev 20:10-15: Lake of fire / second death (deuteros thanatos)
    { sourceId := "SRC.NT.REV.20.10-15"
      language := .greek
      morphologyTag := "Basanisthesontai eis tous aionas ton aionon + houtos ho thanatos ho deuteros estin"
      speechAct := .propheticOracle
      speaker := .propheticMessenger
      discourseFrame := .directAuthorAssertion
      literalAddressee := .congregationLocal
      statedClaimReach := .eschatologicalHorizon
      reachGround := "Apocalypse addressed immediately to the seven churches of Asia, while the judgment vision depicts the final verdict over the dead (hoi nekroi) at the eschatological horizon."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Unending conscious torment reading (v. 10 applied to all in v. 15)", "NA28 (01, 02)", .atom .eternalConsciousTorment⟩
        , ⟨"Terminal second-death destruction reading (vv. 14-15 distinguished from v. 10 beasts)", "Lexical sense of deuteros thanatos", .atom .conditionalDestruction⟩
        , ⟨"Symbolic destruction of evil/death followed by open New Jerusalem gates (Rev 21:24-27)", "Apocalyptic symbolic reading", .atom .universalRestoration⟩ ] }
  ]

/-! ## 4. Machine-Checked Finite-Model Synthesis and Scope-Sensitivity Theorems -/

/-- Exact synthesized status table across all 16 atoms under `strictScoped`
compilation with zero branch narrowing. -/
def strictSynthesizedTable : List (SemanticAtom × SynthesizedStatus) :=
  let fs := compileCorpusFormulas .strictScoped [] canonicalSemanticCorpus
  allSemanticAtoms.map fun a => (a, synthesizeAtomStatus fs a)

/-- Theorem 1 (Flat Literalism Is Provably Contradictory / `UNSAT`):
Compiling the 26 encoded original-language passages under `flatLiteral` mode
(ignoring speaker attribution, dramatic foil frames, and local covenant scope)
produces a strictly UNSATISFIABLE constraint system (`∀ M, ¬ satisfiesAll ... M`). -/
theorem flatLiteral_corpus_unsat :
    ∀ M : SemanticAtom → Bool,
      ¬ satisfiesAll (compileCorpusFormulas .flatLiteral [] canonicalSemanticCorpus) M :=
  unsat_sound _ (by decide +kernel)

/-- Theorem 2 (Scoped Local-Covenant Flattening Exposes the Slavery Tension):
Even after filtering out Eliphaz's dramatic foil, lifting `Lev 25:35-46` into
universal law alongside `1 Tim 1:8-11` (`includeLocalCovenant` without temporal
or covenantal differentiation) is provably UNSATISFIABLE, formally exposing
the intra-canonical tension under these encodings. -/
theorem naive_covenant_universalization_exposes_slavery_tension :
    ∀ M : SemanticAtom → Bool,
      ¬ satisfiesAll (compileCorpusFormulas .includeLocalCovenant [] canonicalSemanticCorpus) M :=
  unsat_sound _ (by decide +kernel)

/-- Theorem 3 (Strict Scoped Extraction Is Satisfiable and Classifies All 16
Atoms into 8 Forced-True, 2 Forced-False, 5 Active Open Hinges, and 1
Unconstrained Atom):
Under `strictScoped` compilation with zero branch narrowing on the explicitly
encoded 26-passage corpus, the exact finite-model solver derives:
- `SAT` (consistent constraint system),
- **8** `forcedTrue` atoms (`creationHasOrigin`, `divineSelfExistence`,
  `humanImageBearing`, `universalLoveAndJustice`, `forbidSlaveTradeAndAbduction`,
  `impartialWitnessAndLeaderAccountability`, `innocentSufferPresently`,
  `bodilyResurrection`),
- **2** `forcedFalse` atoms (`strictPresentRetribution` and
  `permitChattelSlaveryUniversally`),
- **5** active `openHinge` atoms that occur in live clauses and take both values
  in satisfying models (`mediatorUncreated` [Hinge 3], the 3-way
  `eternalConsciousTorment` / `conditionalDestruction` / `universalRestoration`
  finality trilemma [Hinge 4], and `divineCouncilNations` [Deut 32:8-9]),
- **1** `unconstrained` atom (`forbidExtraditingEscapedSlave`, because its sole
  clause `Deut 23:15-16` is filtered out as covenant-local). -/
theorem strict_forward_synthesis_exact_discovery :
    let fs := compileCorpusFormulas .strictScoped [] canonicalSemanticCorpus
    isSatisfiable fs = true ∧
    strictSynthesizedTable.countP (fun p => p.2 == .forcedTrue) = 8 ∧
    strictSynthesizedTable.countP (fun p => p.2 == .forcedFalse) = 2 ∧
    strictSynthesizedTable.countP (fun p => p.2 == .openHinge) = 5 ∧
    strictSynthesizedTable.countP (fun p => p.2 == .unconstrained) = 1 ∧
    synthesizeAtomStatus fs .creationHasOrigin = .forcedTrue ∧
    synthesizeAtomStatus fs .divineSelfExistence = .forcedTrue ∧
    synthesizeAtomStatus fs .humanImageBearing = .forcedTrue ∧
    synthesizeAtomStatus fs .universalLoveAndJustice = .forcedTrue ∧
    synthesizeAtomStatus fs .forbidSlaveTradeAndAbduction = .forcedTrue ∧
    synthesizeAtomStatus fs .impartialWitnessAndLeaderAccountability = .forcedTrue ∧
    synthesizeAtomStatus fs .innocentSufferPresently = .forcedTrue ∧
    synthesizeAtomStatus fs .bodilyResurrection = .forcedTrue ∧
    synthesizeAtomStatus fs .strictPresentRetribution = .forcedFalse ∧
    synthesizeAtomStatus fs .permitChattelSlaveryUniversally = .forcedFalse ∧
    synthesizeAtomStatus fs .mediatorUncreated = .openHinge ∧
    synthesizeAtomStatus fs .eternalConsciousTorment = .openHinge ∧
    synthesizeAtomStatus fs .conditionalDestruction = .openHinge ∧
    synthesizeAtomStatus fs .universalRestoration = .openHinge ∧
    synthesizeAtomStatus fs .divineCouncilNations = .openHinge ∧
    synthesizeAtomStatus fs .forbidExtraditingEscapedSlave = .unconstrained := by
  decide +kernel

/-- Theorem 4 (Universal Model Consequence Corollary): lifts the solver results
directly into a universal quantifier theorem over ALL total truth models
`M : SemanticAtom → Bool` satisfying the `strictScoped` compiled formulas. -/
theorem strict_corpus_forces_universal_ethics_and_refutes_eliphaz :
    ∀ M : SemanticAtom → Bool,
      satisfiesAll (compileCorpusFormulas .strictScoped [] canonicalSemanticCorpus) M →
      M .humanImageBearing = true ∧
      M .universalLoveAndJustice = true ∧
      M .forbidSlaveTradeAndAbduction = true ∧
      M .strictPresentRetribution = false ∧
      M .permitChattelSlaveryUniversally = false := by
  intro M hSat
  obtain ⟨_, _, _, _, _, _, _, hImg, hLove, hBan, _, _, _, hRet, hSlv, _⟩ :=
    strict_forward_synthesis_exact_discovery
  exact
    ⟨ (synthesizeAtomStatus_forcedTrue_sound _ .humanImageBearing hImg).2 M hSat
    , (synthesizeAtomStatus_forcedTrue_sound _ .universalLoveAndJustice hLove).2 M hSat
    , (synthesizeAtomStatus_forcedTrue_sound _ .forbidSlaveTradeAndAbduction hBan).2 M hSat
    , (synthesizeAtomStatus_forcedFalse_sound _ .strictPresentRetribution hRet).2 M hSat
    , (synthesizeAtomStatus_forcedFalse_sound _ .permitChattelSlaveryUniversally hSlv).2 M hSat ⟩

/-- Theorem 5 (Underdetermination Witness Proof for Hinge 3 and Hinge 4):
proves directly from the solver that the active `strictScoped` constraints have
concrete models for BOTH sides of Hinge 3 (`mediatorUncreated = true` and `false`)
and ALL THREE branches of Hinge 4 (`ECT`, `Conditionalism`, `Universalism`). -/
theorem strict_corpus_genuinely_underdetermines_hinge3_and_hinge4 :
    let fs := compileCorpusFormulas .strictScoped [] canonicalSemanticCorpus
    (∃ M₁, satisfiesAll fs M₁ ∧ M₁ .mediatorUncreated = true) ∧
    (∃ M₂, satisfiesAll fs M₂ ∧ M₂ .mediatorUncreated = false) ∧
    (∃ M₃, satisfiesAll fs M₃ ∧ M₃ .eternalConsciousTorment = true) ∧
    (∃ M₄, satisfiesAll fs M₄ ∧ M₄ .conditionalDestruction = true) ∧
    (∃ M₅, satisfiesAll fs M₅ ∧ M₅ .universalRestoration = true) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hMed, hEct, hCond, hUniv, _, _⟩ :=
    strict_forward_synthesis_exact_discovery
  have h3 := synthesizeAtomStatus_openHinge_sound _ .mediatorUncreated hMed
  have hE := synthesizeAtomStatus_openHinge_sound _ .eternalConsciousTorment hEct
  have hC := synthesizeAtomStatus_openHinge_sound _ .conditionalDestruction hCond
  have hU := synthesizeAtomStatus_openHinge_sound _ .universalRestoration hUniv
  exact ⟨h3.1, h3.2, hE.1, hC.1, hU.1⟩

/-- Override the `statedClaimReach` tag on every clause matching `srcId`,
allowing explicit sensitivity audits of scope-modeling decisions. -/
def retagClauseReach (srcId : String) (newReach : ScopeHorizon)
    (clauses : List ParsedSemanticClause) : List ParsedSemanticClause :=
  clauses.map fun c =>
    if c.sourceId == srcId then { c with statedClaimReach := newReach } else c

/-- Vary only the audience of the selected source, preserving its claim reach. -/
def retagClauseAddressee (srcId : String) (scope : ScopeHorizon)
    (clauses : List ParsedSemanticClause) : List ParsedSemanticClause :=
  clauses.map fun c =>
    if c.sourceId == srcId then { c with literalAddressee := scope } else c

set_option maxRecDepth 32768 in
/-- Reach edits test the independent witnesses for retribution, accountability,
slavery, and asylum. Audience edits test each possible tag on one source at a
time. Gen 1:1-3 retains universal claim reach throughout. -/
theorem scope_retag_sensitivity_verified :
    let fsRetrib := compileCorpusFormulas .strictScoped []
      (retagClauseReach "SRC.NT.JA.JOHN.9.1-7" .specificEpisode
        (retagClauseReach "SRC.SE3.JOB.42.7-17" .specificEpisode canonicalSemanticCorpus))
    let fsLeader := compileCorpusFormulas .strictScoped []
      (retagClauseReach "SRC.OT.WP.EZEK.34.1-16" .covenantIsraelLocal
        (retagClauseReach "SRC.OT.TH.EXOD.23.1-9" .covenantIsraelLocal canonicalSemanticCorpus))
    let fsSlave := compileCorpusFormulas .strictScoped []
      (retagClauseReach "SRC.CC.1TIM.1.8-11" .congregationLocal canonicalSemanticCorpus)
    let fsAsylum := compileCorpusFormulas .strictScoped []
      (retagClauseReach "SRC.CC.DEUT.23.15-16" .universalCreaturely canonicalSemanticCorpus)
    let fsLiteral := compileCorpusFormulas .strictLiteralAddresseeOnly [] canonicalSemanticCorpus
    (synthesizeAtomStatus fsRetrib .innocentSufferPresently = .forcedTrue ∧
    synthesizeAtomStatus fsRetrib .strictPresentRetribution = .forcedFalse ∧
    synthesizeAtomStatus fsLeader .impartialWitnessAndLeaderAccountability = .unconstrained ∧
    synthesizeAtomStatus fsSlave .forbidSlaveTradeAndAbduction = .unconstrained ∧
    synthesizeAtomStatus fsSlave .permitChattelSlaveryUniversally = .unconstrained ∧
    synthesizeAtomStatus fsAsylum .forbidExtraditingEscapedSlave = .forcedTrue ∧
    synthesizeAtomStatus fsLiteral .forbidSlaveTradeAndAbduction = .unconstrained ∧
    synthesizeAtomStatus fsLiteral .impartialWitnessAndLeaderAccountability = .unconstrained ∧
    synthesizeAtomStatus fsLiteral .bodilyResurrection = .unconstrained ∧
    synthesizeAtomStatus fsLiteral .creationHasOrigin = .unconstrained ∧
    synthesizeAtomStatus fsLiteral .humanImageBearing = .forcedTrue ∧
    synthesizeAtomStatus fsLiteral .universalLoveAndJustice = .forcedTrue ∧
    synthesizeAtomStatus fsLiteral .innocentSufferPresently = .forcedTrue ∧
    synthesizeAtomStatus fsLiteral .strictPresentRetribution = .forcedFalse) ∧
    ((canonicalSemanticCorpus.find? (fun c => c.sourceId == "SRC.OT.GEN.1.1-3")).map
      (fun c => (c.literalAddressee, c.statedClaimReach))) =
        some (.covenantIsraelLocal, .universalCreaturely) ∧
    ((canonicalSemanticCorpus.find? (fun c => c.sourceId == "SRC.CC.ECCL.9.11-12")).map
      (·.literalAddressee)) = some .universalCreaturely ∧
    ∀ tag : ScopeHorizon,
      let retag := fun id => retagClauseAddressee id tag canonicalSemanticCorpus
      let literal := fun id => compileCorpusFormulas .strictLiteralAddresseeOnly [] (retag id)
      let positive : SynthesizedStatus := if isLocallyScoped tag then .unconstrained else .forcedTrue
      let negative : SynthesizedStatus := if isLocallyScoped tag then .unconstrained else .forcedFalse
      synthesizeAtomStatus (literal "SRC.OT.GEN.1.1-3") .creationHasOrigin = positive ∧
      synthesizeAtomStatus (compileCorpusFormulas .strictScoped [] (retag "SRC.OT.GEN.1.1-3"))
        .creationHasOrigin = .forcedTrue ∧
      synthesizeAtomStatus (literal "SRC.OT.MIC.6.8") .universalLoveAndJustice = positive ∧
      synthesizeAtomStatus (literal "SRC.CC.ECCL.9.11-12") .innocentSufferPresently = positive ∧
      synthesizeAtomStatus (literal "SRC.CC.ECCL.9.11-12") .strictPresentRetribution = negative := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro tag
    cases tag <;> decide +kernel

/-! ## 5. Unified Propagation: Clause Branch -> R.PREM.* Readings -> compileProfileFromReadings -> LogicEngine -/

/-- Translate pre-compiled constraint formulas `fs` into executable `R.PREM.*`
premise reading IDs consumed by `DDF.Kernel.compileProfileFromReadings`.
If `fs` is unsatisfiable (`!isSatisfiable fs`), emits the unregistered fail-closed
sentinel `["R.PREM.UNSAT_CONFLICT_SENTINEL"]` rather than empty `[]` so even
direct callers feeding the list into `compileProfileFromReadings` or
`compileCertifiedProfileFromReadings` fail closed with `.error` (Catch A3).
Open hinges and unconstrained atoms emit no reading for that axis so the
downstream `LogicEngine` remains neutral (`.tied` on Hinge 3, `.undetermined`
on Hinge 4). Mapping `.impartialWitnessAndLeaderAccountability` to
`R.PREM.SAFE.STRENGTHENED` invokes an explicit extra-textual engineering bridge. -/
def synthesizePremiseReadingsFromFormulas (fs : List LinguisticFormula) : List String :=
  if !isSatisfiable fs then
    ["R.PREM.UNSAT_CONFLICT_SENTINEL"]
  else
    (if synthesizeAtomStatus fs .creationHasOrigin == .forcedTrue then ["R.PREM.ONT.WELLFOUNDED_GROUND"] else []) ++
    (if synthesizeAtomStatus fs .bodilyResurrection == .forcedTrue then ["R.PREM.ONT.NUMERICAL_CONTINUITY"] else []) ++
    (if synthesizeAtomStatus fs .humanImageBearing == .forcedTrue then ["R.PREM.ALLOC.BEARER_FLOOR"] else []) ++
    -- Explicit extra-textual engineering bridge from biblical impartial-witness/shepherd accountability to R.PREM.SAFE.STRENGTHENED
    (if synthesizeAtomStatus fs .impartialWitnessAndLeaderAccountability == .forcedTrue then ["R.PREM.SAFE.STRENGTHENED"] else []) ++
    (match synthesizeAtomStatus fs .mediatorUncreated with
     | .forcedTrue => ["R.PREM.H3.PREROGATIVE_CLEARS_PENALTY"]
     | .forcedFalse => ["R.PREM.H3.COMMISSIONED_AGENT_SUFFICES"]
     | _ => []) ++
    -- Eventual restoration alone gives no positive lower bound on the hazard.
    (if synthesizeAtomStatus fs .conditionalDestruction == .forcedTrue then ["R.PREM.H4.CONDITIONAL_SEAL"] else []) ++
    (if synthesizeAtomStatus fs .eternalConsciousTorment == .forcedTrue then ["R.PREM.H4.HARDENING"] else [])

/-- Scope, reception and even an explicit final outcome leave rates open. -/
theorem romans_five_requires_auxiliary_premises :
    RomansFivePremise.universalSymmetry.branch.branchLabel ≠
      RomansFivePremise.faithReception.branch.branchLabel ∧
    (∀ r : RomansFivePremise, ∀ M, evalFormula M r.branch.formula = true) ∧
    synthesizePremiseReadingsFromFormulas [.atom .universalRestoration] = [] := by
  refine ⟨by decide, ?_, by decide +kernel⟩
  intro r M
  cases r <;> rfl

/-- Three registered contested Hinge 3 subordination/limitation clauses
(`Mark 13:32`, `Matt 24:36`, `John 14:15-28`) whose Stage 1 dossiers
(`PHIL.CG.011`, `PHIL.CG.015`, `PHIL.CG.012`) sustain both Creator
kenotic/economic readings (branch 0) and Commissioned-Agent subordination
readings (branch 1). Appending these clauses to `canonicalSemanticCorpus`
forms `canonicalHinge3CertifiedCorpus`, enabling strict certified forward
Hinge 3 compilation across both directions. -/
def canonicalContestedHinge3Clauses : List ParsedSemanticClause :=
  [ { sourceId := "SRC.NT.SYN.MARK.13.32"
      language := .greek
      morphologyTag := "Oudeis oiden ... oude ho huios ei me ho pater (PHIL.CG.011)"
      speechAct := .indicativeReport
      speaker := .divineSpeech
      discourseFrame := .directAuthorAssertion
      literalAddressee := .specificEpisode
      statedClaimReach := .universalCreaturely
      reachGround := "Olivet discourse statement concerning the Son's non-knowledge of the eschatological hour; universal Christological claim reach (PHIL.CG.011)."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Kenotic / economic human-knowledge limitation compatible with Creator identity (R.SYN.MARK.13.32.KENOSIS)",
           "PHIL.CG.011 admissible branch (Creator kenosis)", .atom .mediatorUncreated⟩
        , ⟨"Unqualified ontological limitation favoring commissioned agent (R.SYN.MARK.13.32.AGENT)",
           "PHIL.CG.011 admissible branch (Commissioned Agent)", .neg (.atom .mediatorUncreated)⟩ ] }
  , { sourceId := "SRC.NT.SYN.MATT.24.36"
      language := .greek
      morphologyTag := "Oude ho huios textual variant (01, 03, Theta vs Byzantine; PHIL.CG.015)"
      speechAct := .indicativeReport
      speaker := .divineSpeech
      discourseFrame := .directAuthorAssertion
      literalAddressee := .specificEpisode
      statedClaimReach := .universalCreaturely
      reachGround := "Parallel Olivet discourse hour-ignorance saying in Matthew 24:36 (PHIL.CG.015); universal Christological claim reach."
      textualCertainty := .majorVariantChangesSense
      branches :=
        [ ⟨"Kenotic / economic human-knowledge limitation compatible with Creator identity (R.SYN.MATT.24.36.KENOSIS)",
           "PHIL.CG.015 admissible branch (Creator kenosis)", .atom .mediatorUncreated⟩
        , ⟨"Unqualified ontological limitation favoring commissioned agent (R.SYN.MATT.24.36.AGENT)",
           "PHIL.CG.015 admissible branch (Commissioned Agent)", .neg (.atom .mediatorUncreated)⟩ ] }
  , { sourceId := "SRC.NT.JA.JOHN.14.15-28"
      language := .greek
      morphologyTag := "Ho pater meizon mou estin (John 14:28; PHIL.CG.012)"
      speechAct := .indicativeReport
      speaker := .divineSpeech
      discourseFrame := .directAuthorAssertion
      literalAddressee := .specificEpisode
      statedClaimReach := .universalCreaturely
      reachGround := "Farewell discourse statement comparing Father and sent Son (John 14:28; PHIL.CG.012); universal Christological claim reach."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Economic mission taxis compatible with Creator identity (R.JA.JOHN14.ECONOMIC_SUBORDINATION)",
           "PHIL.CG.012 admissible branch (Economic subordination)", .atom .mediatorUncreated⟩
        , ⟨"Ontological subordination favoring commissioned agent (R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION)",
           "PHIL.CG.012 admissible branch (Ontological subordination)", .neg (.atom .mediatorUncreated)⟩ ] }
  ]

/-- Extended 29-clause forward corpus pairing the 26-clause
`canonicalSemanticCorpus` with the three contested Hinge 3 limitation sayings
(`Mark 13:32`, `Matt 24:36`, `John 14:15-28`) so strict certified forward
Hinge 3 compilation can certify both `.creatorFavored` and
`.commissionedAgentFavored` verdicts without omitting any contested saying. -/
def canonicalHinge3CertifiedCorpus : List ParsedSemanticClause :=
  canonicalSemanticCorpus ++ canonicalContestedHinge3Clauses

/-- Deterministically synthesize declared contested Hinge 3 primary reading IDs
(`Mark 13:32`, `Matt 24:36`, `John 14:15-28`) from active `strictScoped`
clauses in `clauses` whose compiled formula under `branchChoices` forces
`.mediatorUncreated` true (Creator kenotic/economic reading) or false
(Commissioned-Agent subordination reading). Preserves exact passage-to-reading
provenance for `compileCertifiedProfileFromReadings` instead of discarding
contested passage IDs before certification. -/
def synthesizeContestedHinge3Readings (branchChoices : List (String × Nat))
    (clauses : List ParsedSemanticClause) : List String :=
  let active := clauses.filter (clauseActiveInMode .strictScoped)
  let emitFor (srcId creatorRid agentRid : String) : List String :=
    match active.filter (fun c => c.sourceId == srcId) with
    | [] => []
    | matching =>
      let clauseFs := matching.map (compileClauseFormula branchChoices)
      if !isSatisfiable clauseFs then []
      else
        match synthesizeAtomStatus clauseFs .mediatorUncreated with
        | .forcedTrue => [creatorRid]
        | .forcedFalse => [agentRid]
        | _ => []
  emitFor "SRC.NT.SYN.MARK.13.32" "R.SYN.MARK.13.32.KENOSIS" "R.SYN.MARK.13.32.AGENT" ++
  emitFor "SRC.NT.SYN.MATT.24.36" "R.SYN.MATT.24.36.KENOSIS" "R.SYN.MATT.24.36.AGENT" ++
  emitFor "SRC.NT.JA.JOHN.14.15-28" "R.JA.JOHN14.ECONOMIC_SUBORDINATION" "R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION"

/-- Preserve the selected, registered scope premise in the compiled profile.
The terminal-atom projection is empty for both readings. Require the actual
ordered pair of branches so an arbitrary replacement clause cannot inherit
provenance merely by reusing the passage ID. -/
def romansFiveProvenance (choices : List (String × Nat))
    (clauses : List ParsedSemanticClause) : List String :=
  let readings := [RomansFivePremise.universalSymmetry.branch, RomansFivePremise.faithReception.branch]
  if clauses.any (fun c => c.sourceId == "SRC.NT.ROM.5.18-19" &&
      clauseActiveInMode .strictScoped c && c.branches == readings) then
    match choices.filter (fun p => p.1 == "SRC.NT.ROM.5.18-19") with
    | [(_, i)] => (readings[i]?.map SemanticBranch.branchLabel).toList
    | _ => []
  else []

theorem romans_five_provenance_distinct :
    romansFiveProvenance [("SRC.NT.ROM.5.18-19", 0)] canonicalSemanticCorpus =
      ["R.ER.ROM5.UNIVERSAL_SYMMETRY"] ∧
    romansFiveProvenance [("SRC.NT.ROM.5.18-19", 1)] canonicalSemanticCorpus =
      ["R.ER.ROM5.FAITH_RECEPTION"] ∧
    romansFiveProvenance [] canonicalSemanticCorpus = [] := by decide +kernel

/-- True iff `sourceId` is one of the three contested Hinge 3 limitation or
subordination sayings (`Mark 13:32`, `Matt 24:36`, `John 14:15-28`). These
passages contribute their exact Stage 1 readings (3-bit kenotic MDL
specification cost vs. empirical agent subordination weights) via
`synthesizeContestedHinge3Readings` and MUST NEVER auto-inject a `13:1`
sole-Creator prerogative factor (`R.PREM.H3.PREROGATIVE_CLEARS_PENALTY`) on
their own without an explicit non-limitation sole-Creator prerogative or
worship passage (such as `John 1:1-18` or `Col 1:15-20`). -/
def isContestedHinge3LimitationSource (sid : String) : Bool :=
  sid == "SRC.NT.SYN.MARK.13.32" ||
  sid == "SRC.NT.SYN.MATT.24.36" ||
  sid == "SRC.NT.JA.JOHN.14.15-28"

/-- Corpus-aware premise-reading synthesis separating explicit sole-Creator
prerogative/worship passages from the three contested Hinge 3 limitation
sayings (`Mark 13:32`, `Matt 24:36`, `John 14:15-28`):
- Checks satisfiability of the full compiled formula set `fs` (failing closed
  to `["R.PREM.UNSAT_CONFLICT_SENTINEL"]` on any `UNSAT` contradiction,
  including kenotic-Creator limitation combined with Agent `John 1` / `Col 1`).
- Emits `R.PREM.H3.PREROGATIVE_CLEARS_PENALTY` (`13:1`) or
  `R.PREM.H3.COMMISSIONED_AGENT_SUFFICES` ONLY when the non-limitation clauses
  (`!isContestedHinge3LimitationSource c.sourceId`) force `.mediatorUncreated`
  true or false respectively.
- Appends the exact declared contested Hinge 3 readings from
  `synthesizeContestedHinge3Readings`.
Consequently, selecting ONLY the three limitation kenosis branches emits no
synthetic `13:1` sole-Creator factor and certifies `.commissionedAgentFavored`
at exact posterior odds `1/8`, whereas adding an explicit prerogative passage
(`John 1` or `Col 1` branch 0) certifies `.creatorFavored` at exact posterior
odds `13/8`. -/
def synthesizeReadingsFromCorpus (branchChoices : List (String × Nat))
    (clauses : List ParsedSemanticClause) (fs : List LinguisticFormula) : List String :=
  if !isSatisfiable fs then
    ["R.PREM.UNSAT_CONFLICT_SENTINEL"]
  else
    let h3Prerogative :=
      match synthesizeAtomStatus fs .mediatorUncreated with
      | .forcedTrue | .forcedFalse =>
        let nonLimFs :=
          if clauses.any (fun c => isContestedHinge3LimitationSource c.sourceId) then
            compileCorpusFormulas .strictScoped branchChoices
              (clauses.filter fun c => !isContestedHinge3LimitationSource c.sourceId)
          else fs
        match synthesizeAtomStatus nonLimFs .mediatorUncreated with
        | .forcedTrue => ["R.PREM.H3.PREROGATIVE_CLEARS_PENALTY"]
        | .forcedFalse => ["R.PREM.H3.COMMISSIONED_AGENT_SUFFICES"]
        | _ => []
      | _ => []
    (if synthesizeAtomStatus fs .creationHasOrigin == .forcedTrue then ["R.PREM.ONT.WELLFOUNDED_GROUND"] else []) ++
    (if synthesizeAtomStatus fs .bodilyResurrection == .forcedTrue then ["R.PREM.ONT.NUMERICAL_CONTINUITY"] else []) ++
    (if synthesizeAtomStatus fs .humanImageBearing == .forcedTrue then ["R.PREM.ALLOC.BEARER_FLOOR"] else []) ++
    -- Explicit extra-textual engineering bridge from biblical impartial-witness/shepherd accountability to R.PREM.SAFE.STRENGTHENED
    (if synthesizeAtomStatus fs .impartialWitnessAndLeaderAccountability == .forcedTrue then ["R.PREM.SAFE.STRENGTHENED"] else []) ++
    h3Prerogative ++
    -- Eventual restoration alone gives no positive lower bound on the hazard.
    (if synthesizeAtomStatus fs .conditionalDestruction == .forcedTrue then ["R.PREM.H4.CONDITIONAL_SEAL"] else []) ++
    (if synthesizeAtomStatus fs .eternalConsciousTorment == .forcedTrue then ["R.PREM.H4.HARDENING"] else []) ++
    synthesizeContestedHinge3Readings branchChoices clauses ++
    romansFiveProvenance branchChoices clauses

/-- True iff bucket index `b` from `DDF.Sources.deepSourceBucket` is one of
the 18 scriptural source buckets (`SRC.OT.*`, `SRC.NT.*`, `SRC.CC.*`,
`SRC.SE1..SE8.*`), excluding empirical/scientific (`9, 10, 25, 26, 27`),
historical (`11, 12, 16`), formal premise (`13, 14`), and unknown (`99`). -/
def isScripturalDeepSourceBucket (b : Nat) : Bool :=
  b ≤ 8 || b == 15 || (17 ≤ b && b ≤ 24)

/-- True iff `sid` belongs to one of the 18 scriptural source buckets in
`DDF.Sources.allDeepSources` (`SRC.OT.*`, `SRC.NT.*`, `SRC.CC.*`,
`SRC.SE1..SE8.*`), excluding empirical/scientific datasets (`SRC.EMP.*` such as
`SRC.EMP.PLANCK.2018`), historical/patristic records (`SRC.HIS.*`), formal
premise records (`SRC.PREM.*`), and unregistered identifiers. -/
def isScripturalDeepSourceFast (sid : String) : Bool :=
  isScripturalDeepSourceBucket (DDF.Sources.deepSourceBucket sid) &&
    DDF.Sources.hasDeepSourceFast sid

private def hasNoDuplicateSourceIds : List ParsedSemanticClause → Bool
  | [] => true
  | c :: rest => !rest.any (fun c' => c'.sourceId == c.sourceId) && hasNoDuplicateSourceIds rest

/-- True iff every `SemanticAtom` appearing in `φ` belongs to `allowed`. -/
def formulaUsesOnlyAtoms (allowed : List SemanticAtom) : LinguisticFormula → Bool
  | .top | .bot => true
  | .atom a => allowed.contains a
  | .neg φ => formulaUsesOnlyAtoms allowed φ
  | .conj φ ψ | .disj φ ψ | .impl φ ψ =>
    formulaUsesOnlyAtoms allowed φ && formulaUsesOnlyAtoms allowed ψ

/-- Canonical semantic atom domain registered for passages in
`canonicalSemanticCorpus` and `canonicalContestedHinge3Clauses` (returns `none`
for other registered deep sources so newly added passages remain extensible
while preventing canonical passages such as `SRC.OT.GEN.1.1-3` from being
tampered into unrelated domains such as Hinge 4 finality). -/
def canonicalPassageAllowedAtoms : String → Option (List SemanticAtom)
  | "SRC.OT.GEN.1.1-3" => some [.creationHasOrigin]
  | "SRC.OT.GEN.1.26-28" | "SRC.OT.TH.GEN.9.5-6" => some [.humanImageBearing]
  | "SRC.SE1.GEN.9.20-27" | "SRC.SE3.PS.137.1-9" => some []
  | "SRC.OT.EXOD.3.14" => some [.divineSelfExistence]
  | "SRC.OT.TH.EXOD.23.1-9" | "SRC.OT.WP.EZEK.34.1-16" =>
    some [.impartialWitnessAndLeaderAccountability]
  | "SRC.SE1.LEV.25.35-46" => some [.permitChattelSlaveryUniversally]
  | "SRC.CC.DEUT.23.15-16" => some [.forbidExtraditingEscapedSlave]
  | "SRC.SE1.DEUT.32.8-9" => some [.divineCouncilNations]
  | "SRC.SE3.JOB.4.7-9" | "SRC.SE3.JOB.42.7-17" => some [.strictPresentRetribution]
  | "SRC.CC.ECCL.9.11-12" | "SRC.NT.JA.JOHN.9.1-7" => some [.innocentSufferPresently]
  | "SRC.OT.DAN.12.2-3" => some [.bodilyResurrection]
  | "SRC.OT.MIC.6.8" | "SRC.NT.SYN.MATT.22.34-40" => some [.universalLoveAndJustice]
  | "SRC.NT.ROM.5.18-19" => some []
  | "SRC.NT.MATT.10.28" | "SRC.NT.MATT.25.41-46"
  | "SRC.NT.REV.20.10-15" =>
    some [.eternalConsciousTorment, .conditionalDestruction, .universalRestoration]
  | "SRC.NT.1COR.15.12-28" =>
    some [.bodilyResurrection, .eternalConsciousTorment, .conditionalDestruction, .universalRestoration]
  | "SRC.NT.JOHN.1.1-18" | "SRC.NT.COL.1.15-20"
  | "SRC.NT.SYN.MARK.13.32" | "SRC.NT.SYN.MATT.24.36" | "SRC.NT.JA.JOHN.14.15-28" =>
    some [.mediatorUncreated]
  | "SRC.CC.1TIM.1.8-11" => some [.forbidSlaveTradeAndAbduction]
  | _ => none

/-- Validate that `clauses` is a well-formed scriptural forward corpus:
1. Non-empty (`!clauses.isEmpty`): an empty corpus cannot certify `.tied`.
2. Pairwise distinct `sourceId`s (`hasNoDuplicateSourceIds clauses`): appending
   narrowed duplicate contested clauses cannot override or bypass branch
   selection.
3. Every clause cites a registered deep source ID present in
   `DDF.Sources.allDeepSources` (`DDF.Sources.hasDeepSourceFast`), closing
   Catch A5 so fabricated source IDs cannot enter the forward compiler.
4. Every clause cites a scriptural source bucket (`isScripturalDeepSourceFast`),
   excluding empirical/scientific datasets (such as `SRC.EMP.PLANCK.2018`),
   historical records (`SRC.HIS.*`), and formal premise records (`SRC.PREM.*`)
   from certifying scriptural theological atoms.
5. When its `sourceId` matches a canonical passage, uses only semantic atoms
   within that canonical passage's registered domain (so for example
   `SRC.OT.GEN.1.1-3` cannot be silently reassigned Hinge 4 finality atoms such
   as `.universalRestoration` or `.eternalConsciousTorment`).

Modeling boundary note: this validates non-emptiness, uniqueness, scriptural
source registration, and canonical atom-domain consistency mechanically;
mapping raw prose text into a `LinguisticFormula` AST and scope tags remains an
explicit caller-supplied formalization input. -/
def validateCorpusSources (clauses : List ParsedSemanticClause) : Except String Unit :=
  if clauses.isEmpty then
    .error "Empty textual clause corpus cannot certify a forward profile"
  else if !hasNoDuplicateSourceIds clauses then
    .error "Duplicate sourceId in textual clause corpus; each source may appear at most once"
  else
    match clauses.find? (fun c => !DDF.Sources.hasDeepSourceFast c.sourceId) with
    | some c =>
      .error s!"Unregistered corpus sourceId '{c.sourceId}' (not present in DDF.Sources.allDeepSources)"
    | none =>
      match clauses.find? (fun c => !isScripturalDeepSourceBucket (DDF.Sources.deepSourceBucket c.sourceId)) with
      | some c =>
        .error s!"Non-scriptural sourceId '{c.sourceId}' cannot enter scriptural forward compilation (empirical, historical, and premise records are excluded)"
      | none =>
        match clauses.find? (fun c =>
          match canonicalPassageAllowedAtoms c.sourceId with
          | none => false
          | some allowed =>
            c.branches.any fun br => !formulaUsesOnlyAtoms allowed br.formula) with
        | some c =>
          .error s!"Canonical passage '{c.sourceId}' contains a semantic atom outside its canonical domain"
        | none => .ok ()

/-- Cached verification that the 26-clause `canonicalSemanticCorpus` passes
`validateCorpusSources`. -/
theorem validateCorpusSources_canonicalSemanticCorpus :
    validateCorpusSources canonicalSemanticCorpus = .ok () := by
  decide +kernel

/-- Cached verification that the 29-clause `canonicalHinge3CertifiedCorpus`
passes `validateCorpusSources`. -/
theorem validateCorpusSources_canonicalHinge3CertifiedCorpus :
    validateCorpusSources canonicalHinge3CertifiedCorpus = .ok () := by
  decide +kernel

/-- Validate explicit branch choices `(sourceId, branchIndex)` against `clauses`
and `DDF.Sources.allDeepSources`: rejects duplicate `sourceId` entries,
unregistered `sourceId` entries absent from `DDF.Sources.allDeepSources`,
unknown `sourceId` entries absent from `clauses`, and out-of-range branch indices
across EVERY matching clause with that `sourceId`. -/
def validateBranchChoices (branchChoices : List (String × Nat))
    (clauses : List ParsedSemanticClause) : Except String Unit :=
  match branchChoices with
  | [] => .ok ()
  | (sid, idx) :: rest =>
    if rest.any (fun p => p.1 == sid) then
      .error s!"Duplicate branch choice for source '{sid}'; supply at most one branch per source"
    else if !DDF.Sources.hasDeepSourceFast sid then
      .error s!"Unregistered sourceId '{sid}' in branch choices (not present in DDF.Sources.allDeepSources)"
    else
      let matching := clauses.filter (fun c => c.sourceId == sid)
      if matching.isEmpty then
        .error s!"Unknown sourceId '{sid}' in branch choices (not present in clause corpus)"
      else if matching.all (fun c => idx < c.branches.length) then
        validateBranchChoices rest clauses
      else
        .error s!"Out-of-range branch index {idx} for source '{sid}'"

/-- Translate solver-derived `SynthesizedStatus` outputs and contested Hinge 3
passage provenance into executable `R.PREM.*` + contested Hinge 3 reading IDs
consumed by `DDF.Kernel.compileProfileFromReadings` /
`compileCertifiedProfileFromReadings`, via `synthesizeReadingsFromCorpus` so
limitation sayings alone never auto-inject a `13:1` sole-Creator factor.
Fails closed to the unregistered sentinel `["R.PREM.UNSAT_CONFLICT_SENTINEL"]`
whenever `validateCorpusSources` fails, `validateBranchChoices` fails (including
contradictory duplicate branch choices such as `[2, 0]` or `[0, 2]` on Matthew
25), OR the compiled formula set is unsatisfiable (`!isSatisfiable fs`), so
direct callers feeding the output into `compileCertifiedProfileFromReadings`
reject invalid or contradictory branch choices in EVERY permutation.
For explicit `.error` diagnostics, use `synthesizePremiseReadingsChecked`. -/
def synthesizePremiseReadings (branchChoices : List (String × Nat))
    (clauses : List ParsedSemanticClause) : List String :=
  match validateCorpusSources clauses, validateBranchChoices branchChoices clauses with
  | .ok (), .ok () =>
    let fs := compileCorpusFormulas .strictScoped branchChoices clauses
    synthesizeReadingsFromCorpus branchChoices clauses fs
  | _, _ => ["R.PREM.UNSAT_CONFLICT_SENTINEL"]

/-- Checked premise-reading synthesizer returning `.error` on empty/duplicate/
non-scriptural/unregistered corpus sources, canonical-domain atom tampering,
invalid/duplicate/out-of-range branch choices, or `UNSAT` contradictions
(Catch A3 + Catch A5 + Astra v2/v3). -/
def synthesizePremiseReadingsChecked (branchChoices : List (String × Nat))
    (clauses : List ParsedSemanticClause) : Except String (List String) :=
  match validateCorpusSources clauses with
  | .error msg => .error msg
  | .ok () =>
    match validateBranchChoices branchChoices clauses with
    | .error msg => .error msg
    | .ok () =>
      let fs := compileCorpusFormulas .strictScoped branchChoices clauses
      if !isSatisfiable fs then
        .error "Compiled textual corpus is unsatisfiable (UNSAT)"
      else
        .ok (synthesizeReadingsFromCorpus branchChoices clauses fs)

/-- Exploratory checked forward compiler from `ParsedSemanticClause`s plus
explicit lexical or manuscript branch choices into an executable
`DDF.Kernel.InterpretationProfile` via `compileProfileFromReadings` with
relaxed `requireContestedHinge3 = false`.

Explicitly intended for exploratory SAT branch-propagation probing on the
26-passage corpus (which models `John 1:1-18` and `Col 1:15-20` without
declaring `Mark 13:32`, `Matt 24:36`, and `John 14:28`). Rejects empty,
duplicate, non-scriptural, or unregistered corpus sources, canonical-domain
atom tampering, duplicate/unknown/out-of-range branch choices, and
unsatisfiable (`UNSAT`) constraint sets with an explicit `.error`. Mapping
prose text into `LinguisticFormula` ASTs remains an explicit caller-supplied
formalization input. For strictly certified compilation enforcing full
contested-passage coverage, use `compileTextToLogicProfileChecked`. -/
def compileTextToExploratoryProfileChecked (branchChoices : List (String × Nat))
    (clauses : List ParsedSemanticClause) : Except String InterpretationProfile :=
  match validateCorpusSources clauses with
  | .error msg => .error msg
  | .ok () =>
    match validateBranchChoices branchChoices clauses with
    | .error msg => .error msg
    | .ok () =>
      let fs := compileCorpusFormulas .strictScoped branchChoices clauses
      if !isSatisfiable fs then
        .error "Compiled textual corpus is unsatisfiable (UNSAT)"
      else
        compileProfileFromReadings "forward_text_exploratory"
          "Forward Text-to-Premise Exploratory Profile (Uncertified SAT Propagation)"
          (synthesizeReadingsFromCorpus branchChoices clauses fs)
          standardPhilologyDossiers neutralCalibrationBase .standard false

/-- Fail-closed wrapper over `compileTextToExploratoryProfileChecked` returning
`invalidProfileSentinel` on `.error` so `profileDomainsValid` is `false` and
all 13 evaluators emit `.inconsistentProfile`. -/
def compileTextToExploratoryProfile (branchChoices : List (String × Nat))
    (clauses : List ParsedSemanticClause) : InterpretationProfile :=
  match compileTextToExploratoryProfileChecked branchChoices clauses with
  | .ok p => p
  | .error _ =>
    invalidProfileSentinel "invalid_forward_exploratory_profile"
      "Invalid or UNSAT exploratory forward-compiled profile sentinel"

/-- Strictly certified checked forward compiler from `ParsedSemanticClause`s plus
explicit lexical or manuscript branch choices into a certified
`DDF.Kernel.InterpretationProfile`.

What is mechanically verified by this compiler:
1. The corpus is non-empty, has pairwise distinct `sourceId`s, cites only
   registered scriptural sources in `DDF.Sources.allDeepSources`, and keeps
   canonical passages within their registered semantic-atom domains
   (`validateCorpusSources`).
2. Explicit branch choices are duplicate-free, registered, and in-range
   (`validateBranchChoices`).
3. The compiled formula set is satisfiable (`isSatisfiable`) under the exact
   finite-model solver (`searchSat_sound`, `searchSat_complete`).
4. Contested Hinge 3 clauses (`Mark 13:32`, `Matt 24:36`, `John 14:15-28`)
   emit their exact Stage 1 reviewed reading IDs via
   `synthesizeContestedHinge3Readings` without auto-injecting a `13:1`
   sole-Creator factor unless an explicit non-limitation prerogative passage
   forces `.mediatorUncreated`, and the resulting reading list passes
   `compileCertifiedProfileFromReadings` (irrevocable Stage 1 philology veto
   floor, global reading registration, full contested Hinge 3 coverage,
   anti-double-charging, and domain bounds).

Caller-supplied formalization boundary:
- Mapping prose text to `LinguisticFormula` ASTs and choosing
  `literalAddressee` / `statedClaimReach` tags on custom clauses is an explicit
  human modeling input, not an unsupervised text parse.

Unnarrowed (`[]`), Hinge 4-only branches, limitation-only Hinge 3 kenosis
branches (`1/8`, `.commissionedAgentFavored`), and full 5-choice Creator or
Agent directional branches on `canonicalHinge3CertifiedCorpus` all succeed and
pass strict `evaluateProfile`; partial-Hinge-3 branches omitting any contested
saying fail closed (use `compileTextToExploratoryProfileChecked` for
exploratory partial-corpus probing). -/
def compileTextToLogicProfileChecked (branchChoices : List (String × Nat))
    (clauses : List ParsedSemanticClause) : Except String InterpretationProfile :=
  match validateCorpusSources clauses with
  | .error msg => .error msg
  | .ok () =>
    match validateBranchChoices branchChoices clauses with
    | .error msg => .error msg
    | .ok () =>
      let fs := compileCorpusFormulas .strictScoped branchChoices clauses
      if !isSatisfiable fs then
        .error "Compiled textual corpus is unsatisfiable (UNSAT)"
      else
        compileCertifiedProfileFromReadings "forward_text_compiled"
          "Forward Text-to-Premise Certified Compiled Profile"
          (synthesizeReadingsFromCorpus branchChoices clauses fs)
          standardPhilologyDossiers

/-- Fail-closed wrapper over `compileTextToLogicProfileChecked` returning an
`InterpretationProfile` directly: succeeds on valid, satisfiable, certified
branch sets, and returns `invalidProfileSentinel` (`isUnsatOrInvalid := true`,
`hinge3PrerogativeBF := -1`) on `.error` so `profileDomainsValid` is `false`,
`evaluateProfile` emits `.inconsistentProfile`, AND every direct single-axis
evaluator (including `evalHinge3` and `evalHinge4`) returns
`.inconsistentProfile` rather than silently collapsing to neutral verdicts. -/
def compileTextToLogicProfile (branchChoices : List (String × Nat))
    (clauses : List ParsedSemanticClause) : InterpretationProfile :=
  match compileTextToLogicProfileChecked branchChoices clauses with
  | .ok p => p
  | .error _ =>
    invalidProfileSentinel "invalid_forward_compiled_profile"
      "Invalid, uncertified, or UNSAT forward-compiled profile sentinel"

/-- Exploratory checked Hinge 3 forward evaluator on the 26-passage SAT corpus
(explicitly tagged exploratory / uncertified SAT branch propagation via
`compileTextToExploratoryProfileChecked`, since the 26-passage corpus does not
declare `Mark 13:32`, `Matt 24:36`, or `John 14:28`). -/
def evalForwardHinge3ExploratoryChecked (branchChoices : List (String × Nat)) :
    Except String VerdictStatus :=
  (compileTextToExploratoryProfileChecked branchChoices canonicalSemanticCorpus).map fun p =>
    (evalHinge3 p).status

/-- Exploratory checked Hinge 4 forward evaluator on the 26-passage SAT corpus
via `compileTextToExploratoryProfileChecked` (explicitly tagged exploratory /
uncertified). -/
def evalForwardHinge4ExploratoryChecked (branchChoices : List (String × Nat)) :
    Except String VerdictStatus :=
  (compileTextToExploratoryProfileChecked branchChoices canonicalSemanticCorpus).map fun p =>
    (evalHinge4 p).status

/-- Exploratory Hinge 3 forward evaluator on the 26-passage SAT corpus
(explicitly tagged exploratory / uncertified SAT branch propagation). Propagates
invalid branch choices and `UNSAT` contradictions as `.inconsistentProfile`. -/
def evalForwardHinge3Exploratory (branchChoices : List (String × Nat)) : VerdictStatus :=
  match evalForwardHinge3ExploratoryChecked branchChoices with
  | .ok st => st
  | .error _ => .inconsistentProfile

/-- Exploratory Hinge 4 forward evaluator on the 26-passage SAT corpus
(explicitly tagged exploratory / uncertified). Propagates invalid branch choices
and `UNSAT` contradictions as `.inconsistentProfile`. -/
def evalForwardHinge4Exploratory (branchChoices : List (String × Nat)) : VerdictStatus :=
  match evalForwardHinge4ExploratoryChecked branchChoices with
  | .ok st => st
  | .error _ => .inconsistentProfile

/-- Strictly certified checked Hinge 3 forward evaluator on the 29-clause
`canonicalHinge3CertifiedCorpus` (containing `Mark 13:32`, `Matt 24:36`, and
`John 14:15-28`) via `compileTextToLogicProfileChecked`. Certifies neutral `[]`,
limitation-only kenosis (`1/8`, `.commissionedAgentFavored`), full 5-choice
Creator (`13/8`, `.creatorFavored`), and full 5-choice Agent
(`.commissionedAgentFavored`), while rejecting partial Hinge 3 inputs missing
any contested saying. -/
def evalForwardHinge3CertifiedChecked (branchChoices : List (String × Nat)) :
    Except String VerdictStatus :=
  (compileTextToLogicProfileChecked branchChoices canonicalHinge3CertifiedCorpus).map fun p =>
    (evalHinge3 p).status

/-- Strictly certified checked Hinge 4 forward evaluator on the 29-clause
`canonicalHinge3CertifiedCorpus` via `compileTextToLogicProfileChecked`. -/
def evalForwardHinge4CertifiedChecked (branchChoices : List (String × Nat)) :
    Except String VerdictStatus :=
  (compileTextToLogicProfileChecked branchChoices canonicalHinge3CertifiedCorpus).map fun p =>
    (evalHinge4 p).status

/-- Default checked Hinge 3 forward evaluator: routes strictly through
`compileTextToLogicProfileChecked` (matching `evalForwardHinge3CertifiedChecked`,
closing Catch A4 so default unprefixed entry points never silently run uncertified
exploratory scoring). -/
def evalForwardHinge3Checked (branchChoices : List (String × Nat)) :
    Except String VerdictStatus :=
  evalForwardHinge3CertifiedChecked branchChoices

/-- Default checked Hinge 4 forward evaluator: routes strictly through
`compileTextToLogicProfileChecked` (matching `evalForwardHinge4CertifiedChecked`). -/
def evalForwardHinge4Checked (branchChoices : List (String × Nat)) :
    Except String VerdictStatus :=
  evalForwardHinge4CertifiedChecked branchChoices

/-- Strictly certified Hinge 3 forward evaluator enforcing
`compileCertifiedProfileFromReadings` via `evalForwardHinge3CertifiedChecked`.
Returns `.tied` on unnarrowed neutral branches and `.inconsistentProfile` on
uncertified partial-Hinge-3 branches, invalid choices, or `UNSAT` conflicts. -/
def evalForwardHinge3Certified (branchChoices : List (String × Nat)) : VerdictStatus :=
  match evalForwardHinge3CertifiedChecked branchChoices with
  | .ok st => st
  | .error _ => .inconsistentProfile

/-- Strictly certified Hinge 4 forward evaluator enforcing
`compileCertifiedProfileFromReadings` via `evalForwardHinge4CertifiedChecked`. -/
def evalForwardHinge4Certified (branchChoices : List (String × Nat)) : VerdictStatus :=
  match evalForwardHinge4CertifiedChecked branchChoices with
  | .ok st => st
  | .error _ => .inconsistentProfile

/-- Default Hinge 3 forward evaluator: routes strictly through
`evalForwardHinge3Certified` (Catch A4). For exploratory partial-corpus Hinge 3
SAT propagation, call `evalForwardHinge3Exploratory` explicitly. -/
def evalForwardHinge3 (branchChoices : List (String × Nat)) : VerdictStatus :=
  evalForwardHinge3Certified branchChoices

/-- Default Hinge 4 forward evaluator: routes strictly through
`evalForwardHinge4Certified` (Catch A4). For exploratory partial-corpus
propagation, call `evalForwardHinge4Exploratory` explicitly. -/
def evalForwardHinge4 (branchChoices : List (String × Nat)) : VerdictStatus :=
  evalForwardHinge4Certified branchChoices

private theorem eq_of_mem_nodup_fst {bs : List (String × Nat)}
    (hnd : (bs.map Prod.fst).Nodup) {p q : String × Nat}
    (hp : p ∈ bs) (hq : q ∈ bs) (heq : p.1 = q.1) : p = q := by
  induction bs with
  | nil => cases hp
  | cons x rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hp with rfl | hp'
    · rcases List.mem_cons.mp hq with rfl | hq'
      · rfl
      · exact False.elim (hnd.1 (List.mem_map.mpr ⟨q, hq', heq.symm⟩))
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact False.elim (hnd.1 (List.mem_map.mpr ⟨p, hp', heq⟩))
      · exact ih hnd.2 hp' hq'

/-- Permutation invariance of branch lookup when `sourceId` keys are duplicate-free. -/
theorem find?_perm_of_nodup_fst {b1 b2 : List (String × Nat)}
    (hPerm : List.Perm b1 b2) (hnd : (b1.map Prod.fst).Nodup) (sid : String) :
    b1.find? (fun p => p.1 == sid) = b2.find? (fun p => p.1 == sid) := by
  let pred : String × Nat → Bool := fun p => p.1 == sid
  change b1.find? pred = b2.find? pred
  cases h1 : b1.find? pred with
  | none =>
    cases h2 : b2.find? pred with
    | none => rfl
    | some q =>
      have hq2 : q ∈ b2 := List.mem_of_find?_eq_some h2
      have hqPred : pred q = true := List.find?_some h2
      have hq1 : q ∈ b1 := hPerm.mem_iff.mpr hq2
      have hContra := List.find?_eq_none.mp h1 q hq1
      rw [hqPred] at hContra
      exact nomatch hContra
  | some p =>
    have hp1 : p ∈ b1 := List.mem_of_find?_eq_some h1
    have hpPred : pred p = true := List.find?_some h1
    have hp2 : p ∈ b2 := hPerm.mem_iff.mp hp1
    cases h2 : b2.find? pred with
    | none =>
      have hContra := List.find?_eq_none.mp h2 p hp2
      rw [hpPred] at hContra
      exact nomatch hContra
    | some q =>
      have hq2 : q ∈ b2 := List.mem_of_find?_eq_some h2
      have hqPred : pred q = true := List.find?_some h2
      have hq1 : q ∈ b1 := hPerm.mem_iff.mpr hq2
      have hFst : p.1 = q.1 := by
        rw [beq_iff_eq.mp hpPred, beq_iff_eq.mp hqPred]
      exact congrArg some (eq_of_mem_nodup_fst hnd hp1 hq1 hFst)

private theorem filter_nodup_fst_eq_nil_or_singleton {bs : List (String × Nat)}
    (hnd : (bs.map Prod.fst).Nodup) (sid : String) :
    bs.filter (fun p => p.1 == sid) = [] ∨
    ∃ p, bs.filter (fun p => p.1 == sid) = [p] := by
  induction bs with
  | nil => exact Or.inl rfl
  | cons hd rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filter_cons]
    cases hEq : (hd.1 == sid) with
    | false => exact ih hnd.2
    | true =>
      right
      refine ⟨hd, ?_⟩
      simp only [↓reduceIte]
      congr 1
      apply List.filter_eq_nil_iff.mpr
      intro q hq hqEq
      have hSame : q.1 = hd.1 := by rw [beq_iff_eq.mp hqEq, beq_iff_eq.mp hEq]
      exact hnd.1 (List.mem_map.mpr ⟨q, hq, hSame⟩)

/-- Permutation invariance of filtered branch lookup when `sourceId` keys are
duplicate-free. -/
theorem filter_perm_of_nodup_fst {b1 b2 : List (String × Nat)}
    (hPerm : List.Perm b1 b2) (hnd : (b1.map Prod.fst).Nodup) (sid : String) :
    b1.filter (fun p => p.1 == sid) = b2.filter (fun p => p.1 == sid) := by
  have hFiltPerm : List.Perm (b1.filter (fun p => p.1 == sid)) (b2.filter (fun p => p.1 == sid)) :=
    hPerm.filter _
  rcases filter_nodup_fst_eq_nil_or_singleton hnd sid with h1 | ⟨p, h1⟩
  · rw [h1] at hFiltPerm ⊢
    exact hFiltPerm.nil_eq
  · rw [h1] at hFiltPerm ⊢
    exact (List.perm_singleton.mp hFiltPerm.symm).symm

/-- Permutation invariance of single-clause formula compilation for duplicate-free
branch selections. -/
theorem compileClauseFormula_perm_of_nodup {b1 b2 : List (String × Nat)}
    (hPerm : List.Perm b1 b2) (hnd : (b1.map Prod.fst).Nodup) (c : ParsedSemanticClause) :
    compileClauseFormula b1 c = compileClauseFormula b2 c := by
  unfold compileClauseFormula
  rw [filter_perm_of_nodup_fst hPerm hnd c.sourceId]

/-- Permutation invariance of contested Hinge 3 reading synthesis for
duplicate-free branch selections. -/
theorem synthesizeContestedHinge3Readings_perm_of_nodup {b1 b2 : List (String × Nat)}
    (hPerm : List.Perm b1 b2) (hnd : (b1.map Prod.fst).Nodup)
    (clauses : List ParsedSemanticClause) :
    synthesizeContestedHinge3Readings b1 clauses =
      synthesizeContestedHinge3Readings b2 clauses := by
  unfold synthesizeContestedHinge3Readings
  have hMapEq : ∀ (xs : List ParsedSemanticClause),
      xs.map (compileClauseFormula b1) = xs.map (compileClauseFormula b2) := fun xs =>
    List.map_congr_left fun c _ => compileClauseFormula_perm_of_nodup hPerm hnd c
  simp only [hMapEq]

/-- Permutation invariance of corpus formula compilation for duplicate-free branch
selections. -/
theorem compileCorpusFormulas_perm_of_nodup (mode : ExtractionMode)
    {b1 b2 : List (String × Nat)} (hPerm : List.Perm b1 b2)
    (hnd : (b1.map Prod.fst).Nodup) (clauses : List ParsedSemanticClause) :
    compileCorpusFormulas mode b1 clauses = compileCorpusFormulas mode b2 clauses := by
  unfold compileCorpusFormulas
  have hMap :
      (clauses.filter (clauseActiveInMode mode)).map (compileClauseFormula b1) =
      (clauses.filter (clauseActiveInMode mode)).map (compileClauseFormula b2) := by
    apply List.map_congr_left
    intro c _
    exact compileClauseFormula_perm_of_nodup hPerm hnd c
  rw [hMap]

/-- Exact characterization of `validateBranchChoices`: succeeds iff `sourceId`
keys are pairwise distinct (`Nodup`) and every `(sid, idx)` is registered in
`DDF.Sources.allDeepSources`, matches at least one clause in `clauses`, and
satisfies `idx < c.branches.length` across ALL matching clauses. -/
theorem validateBranchChoices_eq_ok_iff (bs : List (String × Nat))
    (clauses : List ParsedSemanticClause) :
    validateBranchChoices bs clauses = .ok () ↔
      (bs.map Prod.fst).Nodup ∧
      ∀ p ∈ bs,
        DDF.Sources.hasDeepSourceFast p.1 = true ∧
        let matching := clauses.filter (fun cl => cl.sourceId == p.1)
        matching.isEmpty = false ∧ matching.all (fun c => p.2 < c.branches.length) = true := by
  induction bs with
  | nil =>
    simp [validateBranchChoices]
  | cons hd rest ih =>
    rcases hd with ⟨sid, idx⟩
    constructor
    · intro hOk
      unfold validateBranchChoices at hOk
      dsimp only at hOk
      split_ifs at hOk with hDup hUnreg hEmpty hAll
      have ⟨hNdRest, hMemRest⟩ := ih.mp hOk
      have hReg : DDF.Sources.hasDeepSourceFast sid = true := by
        cases h : DDF.Sources.hasDeepSourceFast sid with
        | true => rfl
        | false => simp [h] at hUnreg
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, hNdRest⟩
        intro hIn
        obtain ⟨p, hpMem, hpEq⟩ := List.mem_map.mp hIn
        have hAny : rest.any (fun p => p.1 == sid) = true :=
          List.any_eq_true.mpr ⟨p, hpMem, beq_iff_eq.mpr hpEq⟩
        exact hDup hAny
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hReg, Bool.eq_false_iff.mpr hEmpty, hAll⟩
        · exact hMemRest p hp'
    · rintro ⟨hNd, hAll⟩
      simp only [List.map_cons, List.nodup_cons] at hNd
      have hNotDup : (rest.any (fun p => p.1 == sid)) = false := by
        cases hAny : rest.any (fun p => p.1 == sid) with
        | false => rfl
        | true =>
          obtain ⟨p, hpMem, hpEq⟩ := List.any_eq_true.mp hAny
          exact False.elim (hNd.1 (List.mem_map.mpr ⟨p, hpMem, beq_iff_eq.mp hpEq⟩))
      have ⟨hReg, hNonEmpty, hInBounds⟩ := hAll (sid, idx) List.mem_cons_self
      have hRestOk : validateBranchChoices rest clauses = .ok () :=
        ih.mpr ⟨hNd.2, fun p hp => hAll p (List.mem_cons_of_mem _ hp)⟩
      unfold validateBranchChoices
      simp [hNotDup, hReg, hNonEmpty, hInBounds, hRestOk]

/-- Validity of branch choices is preserved under any list permutation. -/
theorem validateBranchChoices_perm_ok {b1 b2 : List (String × Nat)}
    {clauses : List ParsedSemanticClause} (hPerm : List.Perm b1 b2)
    (hValid : validateBranchChoices b1 clauses = .ok ()) :
    validateBranchChoices b2 clauses = .ok () := by
  obtain ⟨hNd1, hAll1⟩ := (validateBranchChoices_eq_ok_iff b1 clauses).mp hValid
  refine (validateBranchChoices_eq_ok_iff b2 clauses).mpr ⟨?_, ?_⟩
  · exact (hPerm.map Prod.fst).nodup_iff.mp hNd1
  · intro p hp
    exact hAll1 p (hPerm.mem_iff.mpr hp)

/-- Permutation invariance of corpus-aware premise-reading synthesis for
duplicate-free branch selections. -/
theorem synthesizeReadingsFromCorpus_perm_of_nodup {b1 b2 : List (String × Nat)}
    (hPerm : List.Perm b1 b2) (hnd : (b1.map Prod.fst).Nodup)
    (clauses : List ParsedSemanticClause) (fs : List LinguisticFormula) :
    synthesizeReadingsFromCorpus b1 clauses fs =
      synthesizeReadingsFromCorpus b2 clauses fs := by
  unfold synthesizeReadingsFromCorpus
  dsimp only
  rw [compileCorpusFormulas_perm_of_nodup .strictScoped hPerm hnd
        (clauses.filter fun c => !isContestedHinge3LimitationSource c.sourceId),
      synthesizeContestedHinge3Readings_perm_of_nodup hPerm hnd clauses]
  unfold romansFiveProvenance
  rw [filter_perm_of_nodup_fst hPerm hnd "SRC.NT.ROM.5.18-19"]

/-- Theorem (Certified Forward Compiler Permutation Invariance): any permutation
of a valid, duplicate-free branch selection compiles to the exact same checked
certified `InterpretationProfile` (or exact same `.error`). -/
theorem compileTextToLogicProfileChecked_perm_of_valid
    {b1 b2 : List (String × Nat)} {clauses : List ParsedSemanticClause}
    (hPerm : List.Perm b1 b2) (hValid : validateBranchChoices b1 clauses = .ok ()) :
    compileTextToLogicProfileChecked b1 clauses =
      compileTextToLogicProfileChecked b2 clauses := by
  have hValid2 : validateBranchChoices b2 clauses = .ok () :=
    validateBranchChoices_perm_ok hPerm hValid
  have hNd1 : (b1.map Prod.fst).Nodup :=
    ((validateBranchChoices_eq_ok_iff b1 clauses).mp hValid).1
  unfold compileTextToLogicProfileChecked
  cases validateCorpusSources clauses with
  | error msg => rfl
  | ok _ =>
    dsimp only
    rw [hValid, hValid2]
    dsimp only
    rw [compileCorpusFormulas_perm_of_nodup .strictScoped hPerm hNd1 clauses]
    rw [synthesizeReadingsFromCorpus_perm_of_nodup hPerm hNd1 clauses]

/-- Theorem (Exploratory Forward Compiler Permutation Invariance): any
permutation of a valid, duplicate-free branch selection compiles to the exact
same checked exploratory `InterpretationProfile` (or exact same `UNSAT` error). -/
theorem compileTextToExploratoryProfileChecked_perm_of_valid
    {b1 b2 : List (String × Nat)} {clauses : List ParsedSemanticClause}
    (hPerm : List.Perm b1 b2) (hValid : validateBranchChoices b1 clauses = .ok ()) :
    compileTextToExploratoryProfileChecked b1 clauses =
      compileTextToExploratoryProfileChecked b2 clauses := by
  have hValid2 : validateBranchChoices b2 clauses = .ok () :=
    validateBranchChoices_perm_ok hPerm hValid
  have hNd1 : (b1.map Prod.fst).Nodup :=
    ((validateBranchChoices_eq_ok_iff b1 clauses).mp hValid).1
  unfold compileTextToExploratoryProfileChecked
  cases validateCorpusSources clauses with
  | error msg => rfl
  | ok _ =>
    dsimp only
    rw [hValid, hValid2]
    dsimp only
    rw [compileCorpusFormulas_perm_of_nodup .strictScoped hPerm hNd1 clauses]
    rw [synthesizeReadingsFromCorpus_perm_of_nodup hPerm hNd1 clauses]

private theorem canonical_contested_disjoint_from_base :
    canonicalSemanticCorpus.all (fun c =>
      canonicalContestedHinge3Clauses.all (fun k => c.sourceId != k.sourceId)) = true := by
  decide +kernel

/-- Valid branch selections over the 26-clause `canonicalSemanticCorpus` remain
valid over the 29-clause `canonicalHinge3CertifiedCorpus` because the three
contested Hinge 3 limitation passages have `sourceId`s disjoint from the base
corpus. -/
theorem validateBranchChoices_canonical_to_certified {bs : List (String × Nat)}
    (hValid : validateBranchChoices bs canonicalSemanticCorpus = .ok ()) :
    validateBranchChoices bs canonicalHinge3CertifiedCorpus = .ok () := by
  obtain ⟨hNd, hAll⟩ := (validateBranchChoices_eq_ok_iff bs canonicalSemanticCorpus).mp hValid
  refine (validateBranchChoices_eq_ok_iff bs canonicalHinge3CertifiedCorpus).mpr ⟨hNd, ?_⟩
  intro p hp
  obtain ⟨hReg, hNonEmpty, hInBounds⟩ := hAll p hp
  have hFiltNil : canonicalContestedHinge3Clauses.filter (fun cl => cl.sourceId == p.1) = [] := by
    have hExists : ∃ c ∈ canonicalSemanticCorpus, c.sourceId == p.1 := by
      cases hF : canonicalSemanticCorpus.filter (fun cl => cl.sourceId == p.1) with
      | nil => simp [hF] at hNonEmpty
      | cons c _ =>
        have hMem := List.mem_filter.mp (hF ▸ List.mem_cons_self)
        exact ⟨c, hMem.1, hMem.2⟩
    obtain ⟨c, hcMem, hcEq⟩ := hExists
    apply List.filter_eq_nil_iff.mpr
    intro k hk hkEq
    have hAllK := List.all_eq_true.mp canonical_contested_disjoint_from_base c hcMem
    have hNe := List.all_eq_true.mp hAllK k hk
    have hEqCK : c.sourceId = k.sourceId := (beq_iff_eq.mp hcEq).trans (beq_iff_eq.mp hkEq).symm
    simp [hEqCK] at hNe
  have hFilterEq :
      canonicalHinge3CertifiedCorpus.filter (fun cl => cl.sourceId == p.1) =
        canonicalSemanticCorpus.filter (fun cl => cl.sourceId == p.1) := by
    unfold canonicalHinge3CertifiedCorpus
    rw [List.filter_append, hFiltNil, List.append_nil]
  refine ⟨hReg, ?_, ?_⟩
  · simpa [hFilterEq] using hNonEmpty
  · simpa [hFilterEq] using hInBounds

/-- Theorem (Certified 29-Clause Forward Hinge 3/4 Permutation Invariance):
reordering any valid, duplicate-free branch selection on
`canonicalHinge3CertifiedCorpus` leaves all certified and default Hinge 3 and
Hinge 4 forward verdicts invariant. -/
theorem evalForwardHingesCertified_perm_of_valid {b1 b2 : List (String × Nat)}
    (hPerm : List.Perm b1 b2)
    (hValid : validateBranchChoices b1 canonicalHinge3CertifiedCorpus = .ok ()) :
    evalForwardHinge3Checked b1 = evalForwardHinge3Checked b2 ∧
    evalForwardHinge3 b1 = evalForwardHinge3 b2 ∧
    evalForwardHinge4Checked b1 = evalForwardHinge4Checked b2 ∧
    evalForwardHinge4 b1 = evalForwardHinge4 b2 ∧
    evalForwardHinge3CertifiedChecked b1 = evalForwardHinge3CertifiedChecked b2 ∧
    evalForwardHinge3Certified b1 = evalForwardHinge3Certified b2 ∧
    evalForwardHinge4CertifiedChecked b1 = evalForwardHinge4CertifiedChecked b2 ∧
    evalForwardHinge4Certified b1 = evalForwardHinge4Certified b2 := by
  have hCert := compileTextToLogicProfileChecked_perm_of_valid hPerm hValid
  simp only [evalForwardHinge3Checked, evalForwardHinge3,
    evalForwardHinge4Checked, evalForwardHinge4,
    evalForwardHinge3CertifiedChecked, evalForwardHinge3Certified,
    evalForwardHinge4CertifiedChecked, evalForwardHinge4Certified,
    hCert, and_self]

/-- Theorem (Forward Hinge 3 and Hinge 4 Verdict Permutation Invariance):
reordering valid, duplicate-free branch selections leaves strict certified,
default, and exploratory Hinge 3 and Hinge 4 forward verdicts invariant. -/
theorem evalForwardHinges_perm_of_valid {b1 b2 : List (String × Nat)}
    (hPerm : List.Perm b1 b2)
    (hValid : validateBranchChoices b1 canonicalSemanticCorpus = .ok ()) :
    evalForwardHinge3Checked b1 = evalForwardHinge3Checked b2 ∧
    evalForwardHinge3 b1 = evalForwardHinge3 b2 ∧
    evalForwardHinge4Checked b1 = evalForwardHinge4Checked b2 ∧
    evalForwardHinge4 b1 = evalForwardHinge4 b2 ∧
    evalForwardHinge3CertifiedChecked b1 = evalForwardHinge3CertifiedChecked b2 ∧
    evalForwardHinge3Certified b1 = evalForwardHinge3Certified b2 ∧
    evalForwardHinge4CertifiedChecked b1 = evalForwardHinge4CertifiedChecked b2 ∧
    evalForwardHinge4Certified b1 = evalForwardHinge4Certified b2 ∧
    evalForwardHinge3ExploratoryChecked b1 = evalForwardHinge3ExploratoryChecked b2 ∧
    evalForwardHinge3Exploratory b1 = evalForwardHinge3Exploratory b2 ∧
    evalForwardHinge4ExploratoryChecked b1 = evalForwardHinge4ExploratoryChecked b2 ∧
    evalForwardHinge4Exploratory b1 = evalForwardHinge4Exploratory b2 := by
  have hExp := compileTextToExploratoryProfileChecked_perm_of_valid hPerm hValid
  have hCert := compileTextToLogicProfileChecked_perm_of_valid hPerm
    (validateBranchChoices_canonical_to_certified hValid)
  simp only [evalForwardHinge3Checked, evalForwardHinge3,
    evalForwardHinge4Checked, evalForwardHinge4,
    evalForwardHinge3CertifiedChecked, evalForwardHinge3Certified,
    evalForwardHinge4CertifiedChecked, evalForwardHinge4Certified,
    evalForwardHinge3ExploratoryChecked, evalForwardHinge3Exploratory,
    evalForwardHinge4ExploratoryChecked, evalForwardHinge4Exploratory,
    hExp, hCert, and_self]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 65536 in
/-- Forward-Compiler Certification Regression Theorem: proves that the
hardened forward compiler:
1. Propagates `UNSAT` conflicts (`John 0 + Col 1`) as `.inconsistentProfile`
   and `.error`, AND returns the fail-closed unregistered sentinel
   `["R.PREM.UNSAT_CONFLICT_SENTINEL"]` from `synthesizePremiseReadings` (failing
   closed in `compileCertifiedProfileFromReadings`, Catch A3),
2. Rejects duplicate `sourceId` entries in BOTH orders, out-of-range branch
   indices (including multi-clause corpora with registered source IDs), unknown
   `sourceId` keys, AND fabricated unregistered source IDs (`"SRC.FAKE.ROM5"`,
   Catch A5),
3. Preserves exact `.ok`-returning equality under permutation of a certified
   Hinge 4 branch selection (`univPermA` vs `univPermB`, Catch A5),
4. Routes default `evalForwardHinge3`/`evalForwardHinge4` strictly through
   certified compilation while isolating exploratory partial-Hinge-3 scoring
   under `evalForwardHinge3Exploratory` (Catch A4). -/
theorem w17_forward_compiler_rejects_unsat_duplicates_oob_unknown :
    let conflict := [("SRC.NT.JOHN.1.1-18", 0), ("SRC.NT.COL.1.15-20", 1)]
    let dup01 := [("SRC.NT.JOHN.1.1-18", 0), ("SRC.NT.JOHN.1.1-18", 1)]
    let dup10 := [("SRC.NT.JOHN.1.1-18", 1), ("SRC.NT.JOHN.1.1-18", 0)]
    let oob := [("SRC.NT.JOHN.1.1-18", 99)]
    let unknown := [("SRC.FAKE.UNKNOWN", 0)]
    let univPermA :=
      [ ("SRC.NT.MATT.25.41-46", 2), ("SRC.NT.ROM.5.18-19", 0)
      , ("SRC.NT.1COR.15.12-28", 0), ("SRC.NT.REV.20.10-15", 2) ]
    let univPermB :=
      [ ("SRC.NT.REV.20.10-15", 2), ("SRC.NT.1COR.15.12-28", 0)
      , ("SRC.NT.ROM.5.18-19", 0), ("SRC.NT.MATT.25.41-46", 2) ]
    let multiCorpus : List ParsedSemanticClause :=
      [ { (default : ParsedSemanticClause) with
          sourceId := "SRC.NT.JOHN.1.1-18"
          branches := [default, default] }
      , { (default : ParsedSemanticClause) with
          sourceId := "SRC.NT.JOHN.1.1-18"
          branches := [default] } ]
    let fakeCorpus : List ParsedSemanticClause :=
      [ { (default : ParsedSemanticClause) with
          sourceId := "SRC.FAKE.ROM5"
          branches := [default] } ]
    let pBad := compileTextToLogicProfile conflict canonicalSemanticCorpus
    let evBad := evaluateProfile pBad standardPhilologyDossiers
    (evalForwardHinge3Checked conflict).isOk = false ∧
    (evalForwardHinge4Checked conflict).isOk = false ∧
    evalForwardHinge3 conflict = .inconsistentProfile ∧
    evalForwardHinge4 conflict = .inconsistentProfile ∧
    evalForwardHinge3 conflict ≠ evalForwardHinge3 [] ∧
    evalForwardHinge4 conflict ≠ evalForwardHinge4 [] ∧
    -- Catch A3: synthesizePremiseReadings fails closed with unregistered sentinel on UNSAT.
    synthesizePremiseReadings conflict canonicalSemanticCorpus = ["R.PREM.UNSAT_CONFLICT_SENTINEL"] ∧
    (synthesizePremiseReadingsChecked conflict canonicalSemanticCorpus).isOk = false ∧
    (compileCertifiedProfileFromReadings "unsat_synth" ""
      (synthesizePremiseReadings conflict canonicalSemanticCorpus)).isOk = false ∧
    (compileTextToLogicProfileChecked dup01 canonicalSemanticCorpus).isOk = false ∧
    (compileTextToLogicProfileChecked dup10 canonicalSemanticCorpus).isOk = false ∧
    evalForwardHinge3 dup01 = .inconsistentProfile ∧
    evalForwardHinge3 dup10 = .inconsistentProfile ∧
    (compileTextToLogicProfileChecked oob canonicalSemanticCorpus).isOk = false ∧
    evalForwardHinge3 oob = .inconsistentProfile ∧
    (compileTextToLogicProfileChecked unknown canonicalSemanticCorpus).isOk = false ∧
    evalForwardHinge3 unknown = .inconsistentProfile ∧
    -- Catch A5: certified .ok-returning permutation fixture + fabricated source rejection.
    (compileTextToLogicProfileChecked univPermA canonicalSemanticCorpus).isOk = true ∧
    compileTextToLogicProfileChecked univPermA canonicalSemanticCorpus =
      compileTextToLogicProfileChecked univPermB canonicalSemanticCorpus ∧
    (validateBranchChoices [("SRC.FAKE.ROM5", 0)] fakeCorpus).isOk = false ∧
    (compileTextToLogicProfileChecked [] fakeCorpus).isOk = false ∧
    (compileTextToExploratoryProfileChecked [] fakeCorpus).isOk = false ∧
    -- Multi-clause OOB check on registered sourceId: second clause has only 1 branch -> index 1 rejected.
    (validateBranchChoices [("SRC.NT.JOHN.1.1-18", 1)] multiCorpus).isOk = false ∧
    -- Fail-closed compileTextToLogicProfile: UNSAT conflict yields invalid sentinel failing evaluateProfile and direct axis evaluators.
    profileDomainsValid pBad = false ∧
    (evalHinge3 pBad).status = .inconsistentProfile ∧
    (evalHinge4 pBad).status = .inconsistentProfile ∧
    evBad.isReadingConsistent = false ∧
    evBad.verdicts.map ComputedVerdict.status = [.inconsistentProfile] := by
  dsimp only
  simp only [evalForwardHinge3, evalForwardHinge3Certified, evalForwardHinge3CertifiedChecked,
    evalForwardHinge3Checked, evalForwardHinge4, evalForwardHinge4Certified,
    evalForwardHinge4CertifiedChecked, evalForwardHinge4Checked,
    compileTextToLogicProfile, compileTextToLogicProfileChecked,
    compileTextToExploratoryProfileChecked,
    synthesizePremiseReadings, synthesizePremiseReadingsChecked,
    validateCorpusSources_canonicalSemanticCorpus,
    validateCorpusSources_canonicalHinge3CertifiedCorpus]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
/-- Forward-Compiler Strict-vs-Exploratory Separation Theorem (directly refutes both
`ForwardCertificationReview.checked_but_uncertified` and
`ForwardCertificationReview.legacy_composition`):
1. `compileTextToLogicProfileChecked [(john, 0)] canonicalSemanticCorpus`,
   `evalForwardHinge3 [(john, 0)]`, and `evalForwardHinge3 [(john, 1)]` ALL
   fail closed because the 26-passage corpus omits the three contested
   limitation sayings (`Mark 13:32`, `Matt 24:36`, `John 14:28`).
2. `compileTextToLogicProfileChecked [] canonicalSemanticCorpus` and Hinge
   4-only branches (`univBranch`, `condBranch`, `ectBranch`) STILL succeed
   (`.isOk = true`) and pass strict `evaluateProfile` (`isPhilologicallyAdmissible`
   and `isReadingConsistent`), because Hinge 3 remains neutral (unscored).
3. `compileTextToExploratoryProfileChecked` and `evalForwardHinge3Exploratory`
   explicitly support exploratory partial-Hinge-3 SAT propagation while
   `evaluateExploratoryProfile` marks `isCertified = false` and strict
   `evaluateProfile` rejects those exploratory profiles.
4. For `conflicting = [(john, 0), (col, 1)]`, direct `evalHinge4` (and every
   axis evaluator) on `compileTextToLogicProfile conflicting canonicalSemanticCorpus`
   returns `.inconsistentProfile` with `witnessTheorem = none` (never `.undetermined`). -/
theorem astra_wave1_forward_certification_and_sentinel_closed :
    let john := "SRC.NT.JOHN.1.1-18"
    let col := "SRC.NT.COL.1.15-20"
    let conflicting := [(john, 0), (col, 1)]
    let univBranch :=
      [ ("SRC.NT.MATT.25.41-46", 2), ("SRC.NT.ROM.5.18-19", 0)
      , ("SRC.NT.1COR.15.12-28", 0), ("SRC.NT.REV.20.10-15", 2) ]
    let condBranch :=
      [ ("SRC.NT.MATT.10.28", 0), ("SRC.NT.MATT.25.41-46", 1)
      , ("SRC.NT.1COR.15.12-28", 1), ("SRC.NT.REV.20.10-15", 1) ]
    let ectBranch :=
      [ ("SRC.NT.MATT.10.28", 1), ("SRC.NT.MATT.25.41-46", 0)
      , ("SRC.NT.1COR.15.12-28", 2), ("SRC.NT.REV.20.10-15", 0) ]
    let pBad := compileTextToLogicProfile conflicting canonicalSemanticCorpus
    -- 1. Refutes checked_but_uncertified: partial H3 branches rejected by strict forward evaluators.
    (compileTextToLogicProfileChecked [(john, 0)] canonicalSemanticCorpus).isOk = false ∧
    (compileTextToLogicProfileChecked [(john, 1)] canonicalSemanticCorpus).isOk = false ∧
    evalForwardHinge3 [(john, 0)] = .inconsistentProfile ∧
    evalForwardHinge3 [(john, 1)] = .inconsistentProfile ∧
    evalForwardHinge3Certified [(john, 0)] = .inconsistentProfile ∧
    evalForwardHinge3Certified [(john, 1)] = .inconsistentProfile ∧
    -- 2. Neutral [] and H4-only branches still compile strictly certified and pass evaluateProfile.
    (match compileTextToLogicProfileChecked [] canonicalSemanticCorpus with
      | .ok p =>
        let ev := evaluateProfile p standardPhilologyDossiers
        ev.isPhilologicallyAdmissible && ev.isReadingConsistent &&
        (evalHinge3 p).status == .tied && (evalHinge4 p).status == .undetermined
      | .error _ => false) = true ∧
    (match compileTextToLogicProfileChecked univBranch canonicalSemanticCorpus with
      | .ok p =>
        let ev := evaluateProfile p standardPhilologyDossiers
        ev.isPhilologicallyAdmissible && ev.isReadingConsistent &&
        (evalHinge4 p).status == .undetermined &&
        p.activeReadings.contains "R.ER.ROM5.UNIVERSAL_SYMMETRY" &&
        !p.activeReadings.contains "R.PREM.H4.UNIFORM_CAP"
      | .error _ => false) = true ∧
    evalForwardHinge4Certified condBranch = .voluntaryConditionalCessationPossible ∧
    evalForwardHinge4Certified ectBranch = .hardeningBreaksOpenFuture ∧
    -- 3. Exploratory compiler propagates partial H3 branches while tagging isCertified = false.
    (match compileTextToExploratoryProfileChecked [(john, 0)] canonicalSemanticCorpus with
      | .ok p =>
        let strictEv := evaluateProfile p standardPhilologyDossiers
        let expEv := evaluateExploratoryProfile p standardPhilologyDossiers
        !strictEv.isReadingConsistent && !expEv.isCertified &&
        expEv.evaluation.isReadingConsistent && (evalHinge3 p).status == .creatorFavored
      | .error _ => false) = true ∧
    -- 4. Refutes legacy_composition: direct evalHinge4 on UNSAT sentinel is .inconsistentProfile (not .undetermined).
    (compileTextToLogicProfileChecked conflicting canonicalSemanticCorpus).isOk = false ∧
    evalForwardHinge4 conflicting = .inconsistentProfile ∧
    (evalHinge4 pBad).status = .inconsistentProfile ∧
    (evalHinge4 pBad).witnessTheorem = none ∧
    (evalHinge3 pBad).status = .inconsistentProfile ∧
    (evalHinge1 pBad).status = .inconsistentProfile := by
  dsimp only
  simp only [evalForwardHinge3, evalForwardHinge3Certified, evalForwardHinge3CertifiedChecked,
    evalForwardHinge4, evalForwardHinge4Certified, evalForwardHinge4CertifiedChecked,
    compileTextToLogicProfile, compileTextToLogicProfileChecked,
    compileTextToExploratoryProfileChecked,
    validateCorpusSources_canonicalSemanticCorpus,
    validateCorpusSources_canonicalHinge3CertifiedCorpus]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 32768 in
/-- Theorem 7 (Unified End-to-End Text-to-Verdict Propagation on Hinge 3 and Hinge 4):
Selecting lexical/grammatical branches on the encoded original-language Clause ASTs
propagates through `compileCorpusFormulas -> exact SAT solver -> synthesizePremiseReadings -> LogicEngine`:
- Unnarrowed (`[]`):
  - `mediatorUncreated = .openHinge` -> strict `evalForwardHinge3 []` evaluates to `.tied` (neutral);
  - Finality trilemma stays `.openHinge` -> strict `evalForwardHinge4 []` evaluates to `.undetermined` (neutral).
- Creator-Logos branches (`John 1:1-18` branch 0 + `Col 1:15-20` branch 0):
  - `mediatorUncreated = .forcedTrue`, strict `evalForwardHinge3` fails closed
    (`.inconsistentProfile` because contested limitation sayings are absent),
    while explicit exploratory `evalForwardHinge3Exploratory` yields `.creatorFavored`.
- Commissioned-Agent branches (`John 1:1-18` branch 1 + `Col 1:15-20` branch 1):
  - `mediatorUncreated = .forcedFalse`, strict `evalForwardHinge3` fails closed,
    while explicit exploratory `evalForwardHinge3Exploratory` yields `.commissionedAgentFavored`.
- Conflicting Christological branches (John 0 + Col 1) -> solver detects `UNSAT`
  and `compileTextToLogicProfileChecked` returns `.error` (`isOk = false`, no silent collapse to neutral).
- A universal outcome leaves the rate undetermined until a dynamics premise is added.
- Conditional Destruction branch -> strict `evalForwardHinge4` yields `.voluntaryConditionalCessationPossible`.
- Eternal Conscious Torment branch -> strict `evalForwardHinge4` yields `.hardeningBreaksOpenFuture`. -/
theorem end_to_end_text_branch_propagates_to_logic_engine :
    let unnarrowed := compileCorpusFormulas .strictScoped [] canonicalSemanticCorpus
    let creatorBranch := [("SRC.NT.JOHN.1.1-18", 0), ("SRC.NT.COL.1.15-20", 0)]
    let agentBranch := [("SRC.NT.JOHN.1.1-18", 1), ("SRC.NT.COL.1.15-20", 1)]
    let conflictBranch := [("SRC.NT.JOHN.1.1-18", 0), ("SRC.NT.COL.1.15-20", 1)]
    let univBranch :=
      [ ("SRC.NT.MATT.25.41-46", 2), ("SRC.NT.ROM.5.18-19", 0)
      , ("SRC.NT.1COR.15.12-28", 0), ("SRC.NT.REV.20.10-15", 2) ]
    let condBranch :=
      [ ("SRC.NT.MATT.10.28", 0), ("SRC.NT.MATT.25.41-46", 1)
      , ("SRC.NT.1COR.15.12-28", 1), ("SRC.NT.REV.20.10-15", 1) ]
    let ectBranch :=
      [ ("SRC.NT.MATT.10.28", 1), ("SRC.NT.MATT.25.41-46", 0)
      , ("SRC.NT.1COR.15.12-28", 2), ("SRC.NT.REV.20.10-15", 0) ]
    synthesizeAtomStatus unnarrowed .mediatorUncreated = .openHinge ∧
    evalForwardHinge3 [] = .tied ∧
    evalForwardHinge4 [] = .undetermined ∧
    synthesizeAtomStatus (compileCorpusFormulas .strictScoped creatorBranch canonicalSemanticCorpus) .mediatorUncreated = .forcedTrue ∧
    evalForwardHinge3 creatorBranch = .inconsistentProfile ∧
    evalForwardHinge3Exploratory creatorBranch = .creatorFavored ∧
    synthesizeAtomStatus (compileCorpusFormulas .strictScoped agentBranch canonicalSemanticCorpus) .mediatorUncreated = .forcedFalse ∧
    evalForwardHinge3 agentBranch = .inconsistentProfile ∧
    evalForwardHinge3Exploratory agentBranch = .commissionedAgentFavored ∧
    isSatisfiable (compileCorpusFormulas .strictScoped conflictBranch canonicalSemanticCorpus) = false ∧
    (compileTextToLogicProfileChecked conflictBranch canonicalSemanticCorpus).isOk = false ∧
    synthesizeAtomStatus (compileCorpusFormulas .strictScoped univBranch canonicalSemanticCorpus) .universalRestoration = .forcedTrue ∧
    evalForwardHinge4 univBranch = .undetermined ∧
    evalForwardHinge4 condBranch = .voluntaryConditionalCessationPossible ∧
    evalForwardHinge4 ectBranch = .hardeningBreaksOpenFuture := by
  dsimp only
  simp only [evalForwardHinge3, evalForwardHinge3Certified, evalForwardHinge3CertifiedChecked,
    evalForwardHinge3Exploratory, evalForwardHinge3ExploratoryChecked,
    evalForwardHinge4, evalForwardHinge4Certified, evalForwardHinge4CertifiedChecked,
    compileTextToLogicProfileChecked, compileTextToExploratoryProfileChecked,
    validateCorpusSources_canonicalSemanticCorpus,
    validateCorpusSources_canonicalHinge3CertifiedCorpus]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
/-- Astra v2 Items 3, 4, and 5 Regression Theorem:
1. **Item 3 (canonical passage atom-domain boundary):** replacing Genesis
   1:1-3's branch formula with Hinge 4 finality atoms (`.universalRestoration`
   or `.eternalConsciousTorment`) fails `validateCorpusSources` and
   `compileTextToLogicProfileChecked`.
2. **Item 4 (strict forward Hinge 3 Mark 13:32 + contested provenance):**
   on `canonicalHinge3CertifiedCorpus` (containing `Mark 13:32`, `Matt 24:36`,
   and `John 14:15-28`):
   - unnarrowed `[]` compiles certified and gives `.tied`;
   - Creator branch selection emits `"R.SYN.MARK.13.32.KENOSIS"`,
     `"R.SYN.MATT.24.36.KENOSIS"`, and `"R.JA.JOHN14.ECONOMIC_SUBORDINATION"`,
     compiles strictly through `compileTextToLogicProfileChecked`, passes strict
     `evaluateProfile`, and certifies `(evalHinge3 p).status = .creatorFavored`;
   - Agent branch selection emits `"R.SYN.MARK.13.32.AGENT"`,
     `"R.SYN.MATT.24.36.AGENT"`, and `"R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION"`,
     compiles strictly through `compileTextToLogicProfileChecked`, passes strict
     `evaluateProfile`, and certifies `(evalHinge3 p).status = .commissionedAgentFavored`;
   - dropping `Mark 13:32` from the corpus fails closed in
     `compileTextToLogicProfileChecked`.
3. **Item 5 (contradictory duplicate branch choices in every permutation):**
   on canonical Matthew 25 (`SRC.NT.MATT.25.41-46`), BOTH `[2, 0]` and `[0, 2]`
   yield `UNSAT` in `compileCorpusFormulas`, return
   `["R.PREM.UNSAT_CONFLICT_SENTINEL"]` from `synthesizePremiseReadings`, and
   fail closed in `compileCertifiedProfileFromReadings`. -/
theorem astra_v2_forward_items_3_4_5_verified :
    let gen1Univ := canonicalSemanticCorpus.map fun c =>
      if c.sourceId == "SRC.OT.GEN.1.1-3" then
        { c with branches := [⟨"Tampered Univ", "Test", .atom .universalRestoration⟩] }
      else c
    let gen1Ect := canonicalSemanticCorpus.map fun c =>
      if c.sourceId == "SRC.OT.GEN.1.1-3" then
        { c with branches := [⟨"Tampered ECT", "Test", .atom .eternalConsciousTorment⟩] }
      else c
    let h3CreatorBranches :=
      [ ("SRC.NT.JOHN.1.1-18", 0), ("SRC.NT.COL.1.15-20", 0)
      , ("SRC.NT.SYN.MARK.13.32", 0), ("SRC.NT.SYN.MATT.24.36", 0)
      , ("SRC.NT.JA.JOHN.14.15-28", 0) ]
    let h3AgentBranches :=
      [ ("SRC.NT.JOHN.1.1-18", 1), ("SRC.NT.COL.1.15-20", 1)
      , ("SRC.NT.SYN.MARK.13.32", 1), ("SRC.NT.SYN.MATT.24.36", 1)
      , ("SRC.NT.JA.JOHN.14.15-28", 1) ]
    let missingMark13Corpus := canonicalHinge3CertifiedCorpus.filter fun c =>
      c.sourceId != "SRC.NT.SYN.MARK.13.32"
    let h3MissingMark13Branches :=
      [ ("SRC.NT.JOHN.1.1-18", 0), ("SRC.NT.COL.1.15-20", 0)
      , ("SRC.NT.SYN.MATT.24.36", 0), ("SRC.NT.JA.JOHN.14.15-28", 0) ]
    let matt25_20 := [("SRC.NT.MATT.25.41-46", 2), ("SRC.NT.MATT.25.41-46", 0)]
    let matt25_02 := [("SRC.NT.MATT.25.41-46", 0), ("SRC.NT.MATT.25.41-46", 2)]
    -- Item 3: Genesis 1:1-3 cross-domain formula tampering rejected.
    (validateCorpusSources gen1Univ).isOk = false ∧
    (validateCorpusSources gen1Ect).isOk = false ∧
    (compileTextToLogicProfileChecked [] gen1Univ).isOk = false ∧
    (compileTextToLogicProfileChecked [] gen1Ect).isOk = false ∧
    -- Item 4: Strict forward Hinge 3 certifies neutral, Creator, and Agent verdicts with Mark 13:32 provenance.
    (synthesizePremiseReadings h3CreatorBranches canonicalHinge3CertifiedCorpus).contains
      "R.SYN.MARK.13.32.KENOSIS" = true ∧
    (synthesizePremiseReadings h3AgentBranches canonicalHinge3CertifiedCorpus).contains
      "R.SYN.MARK.13.32.AGENT" = true ∧
    (match compileTextToLogicProfileChecked [] canonicalHinge3CertifiedCorpus with
      | .ok p =>
        let ev := evaluateProfile p standardPhilologyDossiers
        ev.isPhilologicallyAdmissible && ev.isReadingConsistent &&
        (evalHinge3 p).status == .tied
      | .error _ => false) = true ∧
    (match compileTextToLogicProfileChecked h3CreatorBranches canonicalHinge3CertifiedCorpus with
      | .ok p =>
        let ev := evaluateProfile p standardPhilologyDossiers
        ev.isPhilologicallyAdmissible && ev.isReadingConsistent &&
        (evalHinge3 p).status == .creatorFavored &&
        decide (hinge3PosteriorOdds p = 13 / 8)
      | .error _ => false) = true ∧
    (match compileTextToLogicProfileChecked h3AgentBranches canonicalHinge3CertifiedCorpus with
      | .ok p =>
        let ev := evaluateProfile p standardPhilologyDossiers
        ev.isPhilologicallyAdmissible && ev.isReadingConsistent &&
        (evalHinge3 p).status == .commissionedAgentFavored
      | .error _ => false) = true ∧
    (compileTextToLogicProfileChecked h3MissingMark13Branches missingMark13Corpus).isOk = false ∧
    -- Item 5: Contradictory duplicate choices [2, 0] and [0, 2] on Matthew 25 fail closed in BOTH orders.
    isSatisfiable (compileCorpusFormulas .strictScoped matt25_20 canonicalSemanticCorpus) = false ∧
    isSatisfiable (compileCorpusFormulas .strictScoped matt25_02 canonicalSemanticCorpus) = false ∧
    synthesizePremiseReadings matt25_20 canonicalSemanticCorpus = ["R.PREM.UNSAT_CONFLICT_SENTINEL"] ∧
    synthesizePremiseReadings matt25_02 canonicalSemanticCorpus = ["R.PREM.UNSAT_CONFLICT_SENTINEL"] ∧
    (compileCertifiedProfileFromReadings "matt25_20" ""
      (synthesizePremiseReadings matt25_20 canonicalSemanticCorpus)).isOk = false ∧
    (compileCertifiedProfileFromReadings "matt25_02" ""
      (synthesizePremiseReadings matt25_02 canonicalSemanticCorpus)).isOk = false := by
  dsimp only
  simp only [compileTextToLogicProfileChecked, synthesizePremiseReadings,
    validateCorpusSources_canonicalSemanticCorpus,
    validateCorpusSources_canonicalHinge3CertifiedCorpus]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem evalForwardHinge3CertifiedChecked_eq_ok_of_profile
    {bs : List (String × Nat)} {st : VerdictStatus}
    (h : (match compileTextToLogicProfileChecked bs canonicalHinge3CertifiedCorpus with
          | .ok p =>
            let ev := evaluateProfile p standardPhilologyDossiers
            ev.isPhilologicallyAdmissible && ev.isReadingConsistent &&
            (evalHinge3 p).status == st
          | .error _ => false) = true) :
    evalForwardHinge3CertifiedChecked bs = .ok st := by
  unfold evalForwardHinge3CertifiedChecked
  cases hC : compileTextToLogicProfileChecked bs canonicalHinge3CertifiedCorpus with
  | error _ => simp [hC] at h
  | ok p =>
    simp only [hC, Bool.and_eq_true, beq_iff_eq] at h
    simp [Except.map, h.2]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
/-- Astra v3 Items 1, 2, 4, and 5 Regression Theorem:
1. **Item 1 (limitation sayings alone do not inject a `13:1` prerogative factor):**
   selecting ONLY the three limitation kenosis branches (`Mark 13:32`,
   `Matt 24:36`, `John 14:15-28` branch 0) omits
   `"R.PREM.H3.PREROGATIVE_CLEARS_PENALTY"`, passes strict `evaluateProfile`,
   and certifies `.commissionedAgentFavored` at exact posterior odds `1/8`,
   whereas adding explicit prerogative witnesses (`John 1` + `Col 1` branch 0)
   certifies `.creatorFavored` at exact posterior odds `13/8`.
2. **Item 2 (public certified `evalForwardHinge3` uses `canonicalHinge3CertifiedCorpus`):**
   both five-choice directional fixtures (`h3CreatorBranches` -> `.creatorFavored`,
   `h3AgentBranches` -> `.commissionedAgentFavored`) and limitation-only kenosis
   (`limOnlyKenosis` -> `.commissionedAgentFavored`) certify cleanly through
   `evalForwardHinge3` and `evalForwardHinge3CertifiedChecked`, while partial
   `John 1` alone still fails closed.
3. **Item 4 (empty, non-scriptural, and duplicate-clause corpora rejected):**
   - an empty corpus `[]` fails `validateCorpusSources` and
     `compileTextToLogicProfileChecked`;
   - a single clause citing the empirical Planck 2018 cosmology dataset
     (`"SRC.EMP.PLANCK.2018"`) with `.universalRestoration` or
     `.eternalConsciousTorment` fails `validateCorpusSources` and
     `compileTextToLogicProfileChecked`;
   - appending narrowed duplicates of the three contested Hinge 3 clauses to
     `canonicalHinge3CertifiedCorpus` fails `validateCorpusSources` and
     `compileTextToLogicProfileChecked []`.
4. **Item 5 (out-of-range branch fails closed as `.bot` even in the raw API):**
   Genesis branch `99` (`[("SRC.OT.GEN.1.1-3", 99)]`) compiles to `.bot` in
   `compileClauseFormula`, makes `compileCorpusFormulas .strictScoped` UNSAT,
   causes raw `synthesizePremiseReadingsFromFormulas` to emit
   `["R.PREM.UNSAT_CONFLICT_SENTINEL"]`, and fails closed in
   `compileCertifiedProfileFromReadings`. -/
theorem astra_v3_forward_items_1_2_4_5_verified :
    let limOnlyKenosis :=
      [ ("SRC.NT.SYN.MARK.13.32", 0), ("SRC.NT.SYN.MATT.24.36", 0)
      , ("SRC.NT.JA.JOHN.14.15-28", 0) ]
    let h3CreatorBranches :=
      [ ("SRC.NT.JOHN.1.1-18", 0), ("SRC.NT.COL.1.15-20", 0)
      , ("SRC.NT.SYN.MARK.13.32", 0), ("SRC.NT.SYN.MATT.24.36", 0)
      , ("SRC.NT.JA.JOHN.14.15-28", 0) ]
    let h3AgentBranches :=
      [ ("SRC.NT.JOHN.1.1-18", 1), ("SRC.NT.COL.1.15-20", 1)
      , ("SRC.NT.SYN.MARK.13.32", 1), ("SRC.NT.SYN.MATT.24.36", 1)
      , ("SRC.NT.JA.JOHN.14.15-28", 1) ]
    let planckUnivCorpus : List ParsedSemanticClause :=
      [ { sourceId := "SRC.EMP.PLANCK.2018"
          language := .greek
          morphologyTag := "Empirical CMB dataset"
          speechAct := .indicativeReport
          speaker := .narrator
          discourseFrame := .directAuthorAssertion
          literalAddressee := .universalCreaturely
          statedClaimReach := .universalCreaturely
          reachGround := "Adversarial empirical-to-eschatology injection test"
          textualCertainty := .secureAcrossTraditions
          branches := [⟨"Injected Univ", "Test", .atom .universalRestoration⟩] } ]
    let planckEctCorpus : List ParsedSemanticClause :=
      planckUnivCorpus.map fun c =>
        { c with branches := [⟨"Injected ECT", "Test", .atom .eternalConsciousTorment⟩] }
    let dupContestedCorpus : List ParsedSemanticClause :=
      canonicalHinge3CertifiedCorpus ++
        canonicalContestedHinge3Clauses.map fun c =>
          { c with branches := c.branches.take 1 }
    let gen99RawFs := compileCorpusFormulas .strictScoped [("SRC.OT.GEN.1.1-3", 99)] canonicalSemanticCorpus
    -- Item 1: 3 limitation kenosis readings alone yield 1/8 (.commissionedAgentFavored), NOT 13/8 (.creatorFavored).
    !(synthesizePremiseReadings limOnlyKenosis canonicalHinge3CertifiedCorpus).contains
      "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" = true ∧
    (match compileTextToLogicProfileChecked limOnlyKenosis canonicalHinge3CertifiedCorpus with
      | .ok p =>
        let ev := evaluateProfile p standardPhilologyDossiers
        ev.isPhilologicallyAdmissible && ev.isReadingConsistent &&
        (evalHinge3 p).status == .commissionedAgentFavored &&
        decide (hinge3PosteriorOdds p = 1 / 8)
      | .error _ => false) = true ∧
    -- Item 2: public certified evalForwardHinge3 handles both 5-choice directional fixtures and limitation-only kenosis.
    evalForwardHinge3CertifiedChecked h3CreatorBranches = .ok .creatorFavored ∧
    evalForwardHinge3 h3CreatorBranches = .creatorFavored ∧
    evalForwardHinge3CertifiedChecked h3AgentBranches = .ok .commissionedAgentFavored ∧
    evalForwardHinge3 h3AgentBranches = .commissionedAgentFavored ∧
    evalForwardHinge3CertifiedChecked limOnlyKenosis = .ok .commissionedAgentFavored ∧
    evalForwardHinge3 limOnlyKenosis = .commissionedAgentFavored ∧
    -- Item 4: empty corpus, Planck 2018 cosmology corpus, and narrowed duplicate contested clauses all fail closed.
    (validateCorpusSources []).isOk = false ∧
    (compileTextToLogicProfileChecked [] []).isOk = false ∧
    (validateCorpusSources planckUnivCorpus).isOk = false ∧
    (compileTextToLogicProfileChecked [] planckUnivCorpus).isOk = false ∧
    (validateCorpusSources planckEctCorpus).isOk = false ∧
    (compileTextToLogicProfileChecked [] planckEctCorpus).isOk = false ∧
    (validateCorpusSources dupContestedCorpus).isOk = false ∧
    (compileTextToLogicProfileChecked [] dupContestedCorpus).isOk = false ∧
    -- Item 5: Genesis branch 99 compiles to .bot / UNSAT even through the raw formula API.
    isSatisfiable gen99RawFs = false ∧
    synthesizePremiseReadingsFromFormulas gen99RawFs = ["R.PREM.UNSAT_CONFLICT_SENTINEL"] ∧
    (compileCertifiedProfileFromReadings "gen99_raw" ""
      (synthesizePremiseReadingsFromFormulas gen99RawFs)).isOk = false := by
  dsimp only
  have hCreatorFromV2 := astra_v2_forward_items_3_4_5_verified.2.2.2.2.2.2.2.1
  have hAgentFromV2 := astra_v2_forward_items_3_4_5_verified.2.2.2.2.2.2.2.2.1
  have hCreatorChecked :
      evalForwardHinge3CertifiedChecked
        [ ("SRC.NT.JOHN.1.1-18", 0), ("SRC.NT.COL.1.15-20", 0)
        , ("SRC.NT.SYN.MARK.13.32", 0), ("SRC.NT.SYN.MATT.24.36", 0)
        , ("SRC.NT.JA.JOHN.14.15-28", 0) ] = .ok .creatorFavored := by
    apply evalForwardHinge3CertifiedChecked_eq_ok_of_profile
    dsimp only at hCreatorFromV2
    cases hC : compileTextToLogicProfileChecked
        [ ("SRC.NT.JOHN.1.1-18", 0), ("SRC.NT.COL.1.15-20", 0)
        , ("SRC.NT.SYN.MARK.13.32", 0), ("SRC.NT.SYN.MATT.24.36", 0)
        , ("SRC.NT.JA.JOHN.14.15-28", 0) ] canonicalHinge3CertifiedCorpus with
    | error _ => simp [hC] at hCreatorFromV2
    | ok p =>
      simp only [hC, Bool.and_eq_true] at hCreatorFromV2 ⊢
      exact hCreatorFromV2.1
  have hAgentChecked :
      evalForwardHinge3CertifiedChecked
        [ ("SRC.NT.JOHN.1.1-18", 1), ("SRC.NT.COL.1.15-20", 1)
        , ("SRC.NT.SYN.MARK.13.32", 1), ("SRC.NT.SYN.MATT.24.36", 1)
        , ("SRC.NT.JA.JOHN.14.15-28", 1) ] = .ok .commissionedAgentFavored :=
    evalForwardHinge3CertifiedChecked_eq_ok_of_profile hAgentFromV2
  have hLimNotPrerog :
      !(synthesizePremiseReadings
        [ ("SRC.NT.SYN.MARK.13.32", 0), ("SRC.NT.SYN.MATT.24.36", 0)
        , ("SRC.NT.JA.JOHN.14.15-28", 0) ] canonicalHinge3CertifiedCorpus).contains
        "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" = true := by
    simp only [synthesizePremiseReadings, validateCorpusSources_canonicalHinge3CertifiedCorpus]
    decide +kernel
  have hLimProfile :
      (match compileTextToLogicProfileChecked
          [ ("SRC.NT.SYN.MARK.13.32", 0), ("SRC.NT.SYN.MATT.24.36", 0)
          , ("SRC.NT.JA.JOHN.14.15-28", 0) ] canonicalHinge3CertifiedCorpus with
        | .ok p =>
          let ev := evaluateProfile p standardPhilologyDossiers
          ev.isPhilologicallyAdmissible && ev.isReadingConsistent &&
          (evalHinge3 p).status == .commissionedAgentFavored &&
          decide (hinge3PosteriorOdds p = 1 / 8)
        | .error _ => false) = true := by
    simp only [compileTextToLogicProfileChecked, validateCorpusSources_canonicalHinge3CertifiedCorpus]
    decide +kernel
  have hLimChecked :
      evalForwardHinge3CertifiedChecked
        [ ("SRC.NT.SYN.MARK.13.32", 0), ("SRC.NT.SYN.MATT.24.36", 0)
        , ("SRC.NT.JA.JOHN.14.15-28", 0) ] = .ok .commissionedAgentFavored := by
    apply evalForwardHinge3CertifiedChecked_eq_ok_of_profile
    cases hC : compileTextToLogicProfileChecked
        [ ("SRC.NT.SYN.MARK.13.32", 0), ("SRC.NT.SYN.MATT.24.36", 0)
        , ("SRC.NT.JA.JOHN.14.15-28", 0) ] canonicalHinge3CertifiedCorpus with
    | error _ => simp [hC] at hLimProfile
    | ok p =>
      simp only [hC, Bool.and_eq_true] at hLimProfile ⊢
      exact hLimProfile.1
  refine ⟨hLimNotPrerog, hLimProfile, hCreatorChecked, ?_, hAgentChecked, ?_, hLimChecked, ?_,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  · simp [evalForwardHinge3, evalForwardHinge3Certified, hCreatorChecked]
  · simp [evalForwardHinge3, evalForwardHinge3Certified, hAgentChecked]
  · simp [evalForwardHinge3, evalForwardHinge3Certified, hLimChecked]

/-! ## 6. Pillar 2: Automated Existing-Premise Accuracy Scorecard Against Encoded Sources -/

/-- Honest 5-tier accuracy classification showing how each registered formal
premise family relates to the encoded Layer 0-2 clause corpus (computed
mechanically from live finite-model solver outputs). -/
inductive PremiseAccuracyGrade where
  | textForcedVerified
  | textOpenHingeBranchDependent
  | requiresExplicitScopeBridge
  | extraTextualMathOrEmpirical
  | textRefutedClaim
  deriving DecidableEq, Repr, Inhabited

def PremiseAccuracyGrade.label : PremiseAccuracyGrade → String
  | .textForcedVerified => "TEXT-FORCED (Entailed Across All Live Encoded Branches)"
  | .textOpenHingeBranchDependent => "OPEN HINGE (Branch-Dependent: Active Clauses Sustain Both Sides)"
  | .requiresExplicitScopeBridge => "LOCAL TEXT ONLY (Unconstrained Without Explicit ScopeLift Bridge)"
  | .extraTextualMathOrEmpirical => "NON-TEXTUAL (Pure Math / Empirical Premise, Not Scripture)"
  | .textRefutedClaim => "TEXT-REFUTED (Contradicted by Active Encoded Clauses)"

/-- One row of the Existing-Premise Accuracy Audit. -/
structure ExistingPremiseAuditRow where
  premiseId : String
  premiseTitle : String
  sourceBasis : List String
  linkedAtom? : Option SemanticAtom
  isLocalScopeOnly : Bool
  computedGrade : PremiseAccuracyGrade
  honestAccuracyNote : String
  deriving DecidableEq, Repr, Inhabited

/-- Compute an existing premise's accuracy grade mechanically from the live
solver output on `strictFormulas`. -/
def gradeExistingPremise (strictFormulas : List LinguisticFormula)
    (premiseId premiseTitle : String) (sourceBasis : List String)
    (linkedAtom? : Option SemanticAtom) (isLocalScopeOnly : Bool)
    (honestAccuracyNote : String) : ExistingPremiseAuditRow :=
  let grade : PremiseAccuracyGrade :=
    match linkedAtom? with
    | none => .extraTextualMathOrEmpirical
    | some a =>
      if isLocalScopeOnly then
        .requiresExplicitScopeBridge
      else
        match synthesizeAtomStatus strictFormulas a with
        | .forcedTrue => .textForcedVerified
        | .forcedFalse => .textRefutedClaim
        | .openHinge => .textOpenHingeBranchDependent
        | .unconstrained => .requiresExplicitScopeBridge
        | .corpusInconsistent => .textRefutedClaim
  { premiseId := premiseId
    premiseTitle := premiseTitle
    sourceBasis := sourceBasis
    linkedAtom? := linkedAtom?
    isLocalScopeOnly := isLocalScopeOnly
    computedGrade := grade
    honestAccuracyNote := honestAccuracyNote }

/-- Live 19-family Existing-Premise Accuracy Audit grading registered formal
premises against the `strictScoped` encoded clause corpus. -/
def existingPremiseAccuracyAudit : List ExistingPremiseAuditRow :=
  let fs := compileCorpusFormulas .strictScoped [] canonicalSemanticCorpus
  [ gradeExistingPremise fs "SRC.PREM.CONTINGENCY_GROUND"
      "Well-founded origin and self-existent ground"
      ["SRC.OT.GEN.1.1-3", "SRC.OT.EXOD.3.14"] (some .creationHasOrigin) false
      "Both syntactic branches of Gen 1:1-3 force divine cosmic origination/ordering under universal stated claim reach. Filtering by its Israelite audience leaves creationHasOrigin unconstrained. Exod 3:14 supplies self-existence. PHIL.CG.001 leaves the ex nihilo question open."
  , gradeExistingPremise fs "SRC.PREM.BEARER_NONFUNGIBLE_FLOOR"
      "Human image-bearing inviolability floor"
      ["SRC.OT.GEN.1.26-28", "SRC.OT.TH.GEN.9.5-6"] (some .humanImageBearing) false
      "Forced true across all live lexical branches of tselem and Noahic universal blood-inviolability (survives in strictLiteralAddresseeOnly mode)."
  , gradeExistingPremise fs "SRC.PREM.UNIVERSAL_LOVE_JUSTICE"
      "Universal duty of neighbor-love, justice, and humility"
      ["SRC.OT.MIC.6.8", "SRC.NT.SYN.MATT.22.34-40"] (some .universalLoveAndJustice) false
      "Forced true by Mic 6:8 and Matt 22:34-40 (survives in strictLiteralAddresseeOnly mode via Mic 6:8)."
  , gradeExistingPremise fs "SRC.PREM.ANTI_SLAVE_TRADE_UNIVERSAL"
      "Categorical universal prohibition on kidnapping and slave trading"
      ["SRC.CC.1TIM.1.8-11"] (some .forbidSlaveTradeAndAbduction) false
      "Forced true under statedClaimReach from 1 Tim 1:8-11 (andrapodistais); shifts to unconstrained under strictLiteralAddresseeOnly because the letter addresses Timothy in Ephesus."
  , gradeExistingPremise fs "SRC.PREM.SAFEGUARDING_ACCOUNTABILITY"
      "Impartial witness and accountability of exploitative rulers"
      ["SRC.OT.TH.EXOD.23.1-9", "SRC.OT.WP.EZEK.34.1-16"] (some .impartialWitnessAndLeaderAccountability) false
      "Forced true under statedClaimReach across Exod 23:1-9 and Ezek 34:1-16; shifts to unconstrained when restricted to covenant-local literalAddressee, and modern institutional protocols remain extra-textual engineering."
  , gradeExistingPremise fs "SRC.PREM.H2.REAL_INNOCENT_SUFFERING"
      "Innocent persons suffer in this life independent of personal fault"
      ["SRC.SE3.JOB.42.7-17", "SRC.CC.ECCL.9.11-12", "SRC.NT.JA.JOHN.9.1-7"] (some .innocentSufferPresently) false
      "Forced true across Job 42:7, Eccl 9:11-12, and John 9:1-7; survives even if Job 42 and John 9 are re-tagged episodic (via Eccl 9:11-12)."
  , gradeExistingPremise fs "SRC.PREM.ONT.NUMERICAL_CONTINUITY"
      "Future bodily resurrection of the dead"
      ["SRC.OT.DAN.12.2-3", "SRC.NT.1COR.15.12-28"] (some .bodilyResurrection) false
      "Forced true under eschatological statedClaimReach across Dan 12:2-3 and all three finality branches of 1 Cor 15:12-28; shifts to unconstrained under strictLiteralAddresseeOnly."
  , gradeExistingPremise fs "SRC.PREM.H3.INCARNATION_PREROGATIVE_BF"
      "Creator-Logos vs Commissioned-Agent mediator status (Hinge 3)"
      ["SRC.NT.JOHN.1.1-18", "SRC.NT.COL.1.15-20"] (some .mediatorUncreated) false
      "Active OPEN HINGE: unrestricted panta forces uncreated mediator, whereas Philonic instrumental dia / partitive prototokos keeps created agent satisfiable."
  , gradeExistingPremise fs "SRC.PREM.H4.ETERNAL_CONSCIOUS_TORMENT"
      "Unending conscious punishment finality branch (Hinge 4)"
      ["SRC.NT.MATT.25.41-46", "SRC.NT.REV.20.10-15"] (some .eternalConsciousTorment) false
      "Active OPEN HINGE: sustained by temporal-eternity symmetry of aionios, not uniquely forced across all encoded lexical branches."
  , gradeExistingPremise fs "SRC.PREM.H4.CONDITIONAL_IMMORTALITY"
      "Terminal destruction / second-death finality branch (Hinge 4)"
      ["SRC.NT.MATT.10.28", "SRC.NT.REV.20.10-15"] (some .conditionalDestruction) false
      "Active OPEN HINGE: sustained by terminal destruction sense of apollymi and deuteros thanatos, not uniquely forced."
  , gradeExistingPremise fs "SRC.PREM.H4.UNIVERSAL_RESTORATION"
      "Universal reconciliation finality branch (Hinge 4)"
      ["SRC.NT.ROM.5.18-19", "SRC.NT.1COR.15.12-28"] (some .universalRestoration) false
      "Active OPEN HINGE: the scope parallel requires an efficacy premise for restoration. No quantitative recovery bound follows."
  , gradeExistingPremise fs "SRC.PREM.DEUT32.DIVINE_COUNCIL_VARIANT"
      "Deut 32:8-9 nations apportioned by sons of God vs sons of Israel"
      ["SRC.SE1.DEUT.32.8-9"] (some .divineCouncilNations) false
      "Active OPEN HINGE driven by physical manuscript divergence (4QDeut^j + Old Greek vs Masoretic Text)."
  , gradeExistingPremise fs "SRC.PREM.DEUT23.FUGITIVE_SLAVE_ASYLUM"
      "Prohibition on extraditing an escaped slave (local covenant statute)"
      ["SRC.CC.DEUT.23.15-16"] (some .forbidExtraditingEscapedSlave) true
      "Explicitly scoped to covenant Israel in Deuteronomy (solver status: unconstrained); applying universally requires declaring BridgeRule.scopeLift."
  , gradeExistingPremise fs "SRC.PREM.BAYES.CONDITIONAL"
      "Bayesian likelihood-ratio and conditional odds updating"
      [] none false
      "A mathematical premise of probability theory, classified as extra-textual."
  , gradeExistingPremise fs "SRC.PREM.MDL.CODE_LENGTH"
      "Minimum description length / Kraft-inequality complexity bit penalty"
      [] none false
      "Pure information-theoretic theorem; NOT derived from Scripture and explicitly classified as extra-textual math."
  , gradeExistingPremise fs "SRC.PREM.COPY_DEPENDENCE_TESTIMONY"
      "Shared-source copying discounts joint witness likelihood ratios"
      [] none false
      "Pure probabilistic testimony model calibrated against manuscript stemmata; NOT a biblical quote."
  , gradeExistingPremise fs "SRC.PREM.H5.NONSELECTIVE_RESERVE_WEIGHT"
      "Positive reserve mixture floor under multi-episode animal pain panels"
      [] none false
      "Formal probabilistic mixture premise calibrated empirically (Crook 2014); NOT derived from biblical grammar."
  , gradeExistingPremise fs "SRC.RIVAL.ELIPHAZ_STRICT_RETRIBUTION"
      "Claim that the innocent never suffer or perish in this life"
      ["SRC.SE3.JOB.4.7-9", "SRC.SE3.JOB.42.7-17", "SRC.CC.ECCL.9.11-12"] (some .strictPresentRetribution) false
      "TEXT-REFUTED (0 models): Eliphaz's claim is quarantined as flawed dramatic foil and refuted by Job 42:7, Eccl 9:11-12, and John 9:1-7."
  , gradeExistingPremise fs "SRC.RIVAL.UNIVERSAL_CHATTEL_SLAVERY"
      "Claim that Lev 25:44-46 establishes a universal divine permit for chattel slavery"
      ["SRC.SE1.LEV.25.35-46", "SRC.CC.1TIM.1.8-11"] (some .permitChattelSlaveryUniversally) false
      "TEXT-REFUTED under strictScoped (0 models): Lev 25 is locally scoped to ancient Israel, and universalizing it collides (UNSAT) with 1 Tim 1:8-11 under the explicit normative/historical bridge connecting the universal slave-trade ban to excluding universal chattel slavery."
  ]

/-- Theorem 8 (Existing-Premise Accuracy Scorecard Verified):
Certifies the exact accuracy breakdown across all 19 audited premise families:
- 7 `textForcedVerified`,
- 5 `textOpenHingeBranchDependent`,
- 1 `requiresExplicitScopeBridge`,
- 4 `extraTextualMathOrEmpirical`,
- 2 `textRefutedClaim`. -/
theorem existingPremiseAccuracyAudit_verified :
    existingPremiseAccuracyAudit.length = 19 ∧
    existingPremiseAccuracyAudit.countP (fun r => r.computedGrade == .textForcedVerified) = 7 ∧
    existingPremiseAccuracyAudit.countP (fun r => r.computedGrade == .textOpenHingeBranchDependent) = 5 ∧
    existingPremiseAccuracyAudit.countP (fun r => r.computedGrade == .requiresExplicitScopeBridge) = 1 ∧
    existingPremiseAccuracyAudit.countP (fun r => r.computedGrade == .extraTextualMathOrEmpirical) = 4 ∧
    existingPremiseAccuracyAudit.countP (fun r => r.computedGrade == .textRefutedClaim) = 2 := by
  decide +kernel

/-! ## 7. Pillar 3: Audited End-to-End Language-to-Math Derivation Map (8 Corpus-Closed Chains) -/

/-- One audited 6-stage chain linking Encoded Original-Language Sources ->
Morphosyntax & Scope Context -> Live SAT Solver Status -> Premise Accuracy ->
Live `LogicEngine` Axis (via `compileProfileFromReadings`) -> Proved Lean Theorem. -/
structure EndToEndDerivationChain where
  chainId : String
  stage1_sources : List String
  stage2_languageAndContext : String
  stage3_atom : SemanticAtom
  stage3_solverStatus : SynthesizedStatus
  stage4_premiseId : String
  stage4_accuracyGrade : PremiseAccuracyGrade
  stage5_logicAxisAndVerdict : String
  stage6_provedMathTheorem : Lean.Name
  deriving DecidableEq, Repr, Inhabited

/-- Build the 8-chain End-to-End Language-to-Math Atlas from live solver
(`synthesizeAtomStatus`) and `compileProfileFromReadings`-backed `LogicEngine`
evaluators. Every `stage1_sources` anchor is proved present in
`canonicalSemanticCorpus` by `endToEndLanguageToMathMap_sources_in_sat_corpus`. -/
def endToEndLanguageToMathMap : List EndToEndDerivationChain :=
  let fs := compileCorpusFormulas .strictScoped [] canonicalSemanticCorpus
  let baseProf := compileTextToLogicProfile [] canonicalSemanticCorpus
  let creatorProf := compileTextToExploratoryProfile [("SRC.NT.JOHN.1.1-18", 0), ("SRC.NT.COL.1.15-20", 0)] canonicalSemanticCorpus
  let univProf := compileTextToLogicProfile
    [("SRC.NT.MATT.25.41-46", 2), ("SRC.NT.ROM.5.18-19", 0), ("SRC.NT.1COR.15.12-28", 0), ("SRC.NT.REV.20.10-15", 2)]
    canonicalSemanticCorpus
  [ { chainId := "E2E.01.GROUND"
      stage1_sources := ["SRC.OT.GEN.1.1-3", "SRC.OT.EXOD.3.14"]
      stage2_languageAndContext := "Hebrew Qal perf bara (Gen 1:1 divine cosmic origination/ordering; PHIL.CG.001 ex nihilo vs tohu wa-bohu remains open) + ehyeh asher ehyeh / LXX ho on (Exod 3:14); universal claim reach"
      stage3_atom := .creationHasOrigin
      stage3_solverStatus := synthesizeAtomStatus fs .creationHasOrigin
      stage4_premiseId := "SRC.PREM.CONTINGENCY_GROUND"
      stage4_accuracyGrade := .textForcedVerified
      stage5_logicAxisAndVerdict := s!"Ontology Ground -> {(evalOntologyGround baseProf).status.code}"
      stage6_provedMathTheorem := ``DDF.Reality.GroundAndContingency.contingent_reaches_ground }
  , { chainId := "E2E.02.BEARER_FLOOR"
      stage1_sources := ["SRC.OT.GEN.1.26-28", "SRC.OT.TH.GEN.9.5-6", "SRC.OT.MIC.6.8", "SRC.NT.SYN.MATT.22.34-40"]
      stage2_languageAndContext := "Hebrew tselem/demut + universal Noahic inviolability + universal imperatives (Mic 6:8, Matt 22:34-40)"
      stage3_atom := .humanImageBearing
      stage3_solverStatus := synthesizeAtomStatus fs .humanImageBearing
      stage4_premiseId := "SRC.PREM.BEARER_NONFUNGIBLE_FLOOR"
      stage4_accuracyGrade := .textForcedVerified
      stage5_logicAxisAndVerdict := s!"Allocation -> {(evalAllocation baseProf).status.code}"
      stage6_provedMathTheorem := ``DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary.bystander_is_unrepaired_maximum }
  , { chainId := "E2E.03.ANTI_SLAVE_TRADE"
      stage1_sources := ["SRC.CC.1TIM.1.8-11", "SRC.SE1.LEV.25.35-46", "SRC.CC.DEUT.23.15-16"]
      stage2_languageAndContext := "Greek vice-list ban on andrapodistais (1 Tim 1:10; literal addressee Timothy in Ephesus, universal claim reach) vs Sinai-scoped Lev 25:35-46 (UNSAT if flattened)"
      stage3_atom := .forbidSlaveTradeAndAbduction
      stage3_solverStatus := synthesizeAtomStatus fs .forbidSlaveTradeAndAbduction
      stage4_premiseId := "SRC.PREM.ANTI_SLAVE_TRADE_UNIVERSAL"
      stage4_accuracyGrade := .textForcedVerified
      stage5_logicAxisAndVerdict := "Flat-Literal Flattening -> UNSAT; Scoped Extraction -> Universal Ban Forced"
      stage6_provedMathTheorem := ``DDF.Kernel.ForwardPremiseCompiler.naive_covenant_universalization_exposes_slavery_tension }
  , { chainId := "E2E.04.ACCOUNTABILITY"
      stage1_sources := ["SRC.OT.TH.EXOD.23.1-9", "SRC.OT.WP.EZEK.34.1-16"]
      stage2_languageAndContext := "Hebrew prohibition of false report / crowd partiality + woe oracle deposing predatory shepherds (literal addressee Israel, universal claim reach)"
      stage3_atom := .impartialWitnessAndLeaderAccountability
      stage3_solverStatus := synthesizeAtomStatus fs .impartialWitnessAndLeaderAccountability
      stage4_premiseId := "SRC.PREM.SAFEGUARDING_ACCOUNTABILITY"
      stage4_accuracyGrade := .textForcedVerified
      stage5_logicAxisAndVerdict := s!"Safeguarding -> {(evalSafeguarding baseProf).status.code} (via explicit extra-textual engineering bridge mapping biblical impartial-witness/shepherd accountability to R.PREM.SAFE.STRENGTHENED)"
      stage6_provedMathTheorem := ``DDF.Meta.SafeguardingFormalVerificationSuite.reference_satisfies_strengthened }
  , { chainId := "E2E.05.REFUTE_ELIPHAZ"
      stage1_sources := ["SRC.SE3.JOB.4.7-9", "SRC.SE3.JOB.42.7-17", "SRC.CC.ECCL.9.11-12", "SRC.NT.JA.JOHN.9.1-7"]
      stage2_languageAndContext := "Eliphaz isolated as dramatic foil (Job 4:7) and rebuked (Job 42:7); Eccl 9:11 + John 9:3 confirm innocent suffering"
      stage3_atom := .strictPresentRetribution
      stage3_solverStatus := synthesizeAtomStatus fs .strictPresentRetribution
      stage4_premiseId := "SRC.RIVAL.ELIPHAZ_STRICT_RETRIBUTION"
      stage4_accuracyGrade := .textRefutedClaim
      stage5_logicAxisAndVerdict := "Strict Retribution Thesis -> FORCED FALSE (0 Models)"
      stage6_provedMathTheorem := ``DDF.Kernel.ForwardPremiseCompiler.strict_corpus_forces_universal_ethics_and_refutes_eliphaz }
  , { chainId := "E2E.06.IDENTITY"
      stage1_sources := ["SRC.OT.DAN.12.2-3", "SRC.NT.1COR.15.12-28"]
      stage2_languageAndContext := "Hebrew yaqitsu from dust (Dan 12:2) + Greek anastasis nekron across all 3 branches of 1 Cor 15 (eschatological reach)"
      stage3_atom := .bodilyResurrection
      stage3_solverStatus := synthesizeAtomStatus fs .bodilyResurrection
      stage4_premiseId := "SRC.PREM.ONT.NUMERICAL_CONTINUITY"
      stage4_accuracyGrade := .textForcedVerified
      stage5_logicAxisAndVerdict := s!"Personal Identity -> {(evalPersonalIdentity baseProf).status.code}"
      stage6_provedMathTheorem := ``DDF.Theology.NewCreationResurrectionAndContinuity.Passage.split_prevents_return }
  , { chainId := "E2E.07.HINGE3_CHRISTOLOGY"
      stage1_sources := ["SRC.NT.JOHN.1.1-18", "SRC.NT.COL.1.15-20"]
      stage2_languageAndContext := "Greek universal quantifier panta + dia + prototokos (unrestricted vs Philonic instrumental/partitive branches)"
      stage3_atom := .mediatorUncreated
      stage3_solverStatus := synthesizeAtomStatus fs .mediatorUncreated
      stage4_premiseId := "SRC.PREM.H3.INCARNATION_PREROGATIVE_BF"
      stage4_accuracyGrade := .textOpenHingeBranchDependent
      stage5_logicAxisAndVerdict := s!"Hinge 3 (Certified Unnarrowed -> {(evalHinge3 baseProf).status.code}; Exploratory (uncertified partial-corpus SAT): Branch 0 -> {(evalHinge3 creatorProf).status.code})"
      stage6_provedMathTheorem := ``DDF.Kernel.ForwardPremiseCompiler.end_to_end_text_branch_propagates_to_logic_engine }
  , { chainId := "E2E.08.HINGE4_FINALITY"
      stage1_sources := ["SRC.NT.MATT.10.28", "SRC.NT.MATT.25.41-46", "SRC.NT.ROM.5.18-19", "SRC.NT.1COR.15.12-28", "SRC.NT.REV.20.10-15"]
      stage2_languageAndContext := "Greek lexical trilemma across aionios, kolasis, apollymi, deuteros thanatos, and panta en pasin"
      stage3_atom := .universalRestoration
      stage3_solverStatus := synthesizeAtomStatus fs .universalRestoration
      stage4_premiseId := "SRC.PREM.H4.UNIVERSAL_RESTORATION"
      stage4_accuracyGrade := .textOpenHingeBranchDependent
      stage5_logicAxisAndVerdict := s!"Hinge 4 (Unnarrowed -> {(evalHinge4 baseProf).status.code}; Univ Branch -> {(evalHinge4 univProf).status.code})"
      stage6_provedMathTheorem := ``DDF.Kernel.ForwardPremiseCompiler.strict_corpus_genuinely_underdetermines_hinge3_and_hinge4 }
  ]

set_option maxRecDepth 32768 in
/-- Theorem 9 (End-to-End Language-to-Math Map Coherence):
Verifies that all 8 audited end-to-end chains resolve live against the solver
and `compileProfileFromReadings`-backed `LogicEngine` (including live
`Safeguarding -> StrengthenedSuiteSatisfied`, `Ontology Ground -> WellFoundedSelfExistentGround`,
`Allocation -> BearerFloorPreservesRedress`, and `Personal Identity -> NumericalBearerContinuity`
propagation) with exact status counts (5 forced-true, 1 forced-false, 2 open-hinge). -/
theorem endToEndLanguageToMathMap_coherent :
    let baseProf := compileTextToLogicProfile [] canonicalSemanticCorpus
    endToEndLanguageToMathMap.length = 8 ∧
    endToEndLanguageToMathMap.countP (fun c => c.stage3_solverStatus == .forcedTrue) = 5 ∧
    endToEndLanguageToMathMap.countP (fun c => c.stage3_solverStatus == .forcedFalse) = 1 ∧
    endToEndLanguageToMathMap.countP (fun c => c.stage3_solverStatus == .openHinge) = 2 ∧
    (evalSafeguarding baseProf).status = .strengthenedSuiteSatisfied ∧
    (evalOntologyGround baseProf).status = .wellFoundedSelfExistentGround ∧
    (evalAllocation baseProf).status = .bearerFloorPreservesRedress ∧
    (evalPersonalIdentity baseProf).status = .numericalBearerContinuity := by
  decide +kernel

/-- Theorem 10 (End-to-End Source Closure Inside the 26-Passage SAT Corpus):
Every single `stage1_sources` anchor cited in every row of
`endToEndLanguageToMathMap` is verified present inside `canonicalSemanticCorpus`,
preventing ungrounded chains whose sources are absent from the SAT solver. -/
theorem endToEndLanguageToMathMap_sources_in_sat_corpus :
    let corpusIds := canonicalSemanticCorpus.map ParsedSemanticClause.sourceId
    endToEndLanguageToMathMap.all (fun ch =>
      !ch.stage1_sources.isEmpty &&
      ch.stage1_sources.all (fun sid => corpusIds.contains sid)) = true := by
  decide +kernel

end DDF.Kernel.ForwardPremiseCompiler
