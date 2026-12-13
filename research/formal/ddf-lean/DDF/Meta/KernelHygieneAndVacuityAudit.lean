/-
  DDF.Meta.KernelHygieneAndVacuityAudit

  Semantic non-vacuity, constructive witness, unconstrained Prop-field,
  Stage 1 philology isolation, Trojan Unicode, and kernel-level hygiene
  auditor for DDF-Lean.

  Parts of this module (DAG-memoized dead-let and dead single-constructor
  eliminator proof pruning, strict dependent-binder unused-hypothesis analysis,
  non-vacuity and witness elaboration gates, unconstrained Prop-field
  inspection, and compiled `.olean` kernel hygiene checks for `import all`,
  `@[csimp]`, `unsafe`, `@[extern]`, `@[implemented_by]`, and
  `initialize`/`@[init]`) are adapted from Google DeepMind's Apache-2.0
  `formal-papers` (`PaperLib.Meta.Compat`, `PaperLib.Meta.Audit`,
  `PaperLib.Meta.VacuityAudit`, `PaperLib.Meta.StyleAudit`,
  `PaperLib.Meta.Linter.StructurePropField`, and `scripts/KernelCheck.lean`,
  Copyright 2026 Google LLC, Apache License 2.0).
-/

import Lean

namespace DDF.Meta.KernelHygieneAndVacuityAudit

open Lean Meta Elab Command Term

/-- Canonical foundational axioms permitted across DDF-Lean. -/
def allowedFoundationalAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

/-- Constructive ZF axioms permitted when `Classical.choice` is disallowed. -/
def constructiveAxioms : List Name :=
  [``propext, ``Quot.sound]

/-- Kernel axioms unconditionally rejected across all DDF declarations. -/
def forbiddenAxioms : List Name :=
  [`sorryAx, `Lean.ofReduceBool, `Lean.trustCompiler]

/-- Memoization cache for `pruneDeadLetsCore`. -/
private abbrev PruneCache := Std.HashMap ExprStructEq Expr

/-- Recognize single-constructor eliminator wrappers (`Exists.elim`,
`Nonempty.elim`, `And.elim`, single-branch matchers, and
`casesOn`/`recOn`/`ndrec`/`ndrecOn` on single-constructor inductives) that can
be unfolded to expose underlying recursors for dead-eliminator collapsing. -/
private def isUnfoldableElimWrapper (env : Environment) (fnName : Name) : Bool :=
  fnName == ``Exists.elim ||
  fnName == ``Nonempty.elim ||
  fnName == ``And.elim ||
  match getMatcherInfoCore? env fnName with
  | some mi => mi.numAlts == 1
  | none =>
    match fnName with
    | .str pfx s =>
      if s == "casesOn" || s == "recOn" || s == "ndrec" || s == "ndrecOn" then
        match env.find? pfx with
        | some (.inductInfo ival) => ival.ctors.length == 1
        | _ => false
      else
        false
    | _ => false

/-- Peel a telescope of `lam` (`true`) and `forallE` (`false`) binders whose
bound variables are never referenced in the resulting body. -/
private def peelUnusedBindersPure? : List Bool → Expr → Option Expr
  | [], body => some body.headBeta
  | wantLam :: rest, e =>
    match wantLam, e.headBeta with
    | true, .lam _ _ body _ =>
      match peelUnusedBindersPure? rest body with
      | none => none
      | some inner =>
        if inner.hasLooseBVar 0 then none else some (inner.lowerLooseBVars 1 1)
    | false, .forallE _ _ body _ =>
      match peelUnusedBindersPure? rest body with
      | none => none
      | some inner =>
        if inner.hasLooseBVar 0 then none else some (inner.lowerLooseBVars 1 1)
    | _, _ => none

/-- Strip `k` leading lambda binders whose bound variables are never referenced
in the body. -/
private def stripUnusedLamsPure? : Nat → Expr → Option Expr
  | 0, body => some body.headBeta
  | k + 1, e =>
    match e.headBeta with
    | .lam _ _ body _ =>
      match stripUnusedLamsPure? k body with
      | none => none
      | some inner =>
        if inner.hasLooseBVar 0 then none else some (inner.lowerLooseBVars 1 1)
    | _ => none

/-- Re-wrap a collapsed recursor minor body with `k` dummy lambdas when the
eliminator was under-applied relative to extra generalized arguments. -/
private def wrapDummyLams : Nat → Expr → Expr
  | 0, body => body
  | k + 1, body =>
    .lam .anonymous (mkConst ``True) (wrapDummyLams k (body.liftLooseBVars 0 1)) .default

/-- Attempt to collapse a single-rule recursor application at auxiliary
generalization depths in `ps` when neither the motive nor the minor premise
depends on the eliminated major premise or its destructured fields. -/
private def tryCollapseRecAtAuxDepth?
    (numIdxPlusMajor nfields numExtra : Nat)
    (motivePruned minorPruned : Expr) : List Nat → Option Expr
  | [] => none
  | p :: ps =>
    let binderSpec := List.replicate numIdxPlusMajor true ++ List.replicate p false
    if (peelUnusedBindersPure? binderSpec motivePruned).isSome then
      match stripUnusedLamsPure? (nfields + p) minorPruned with
      | some cleanBody => some (wrapDummyLams (p - numExtra) cleanBody)
      | none => tryCollapseRecAtAuxDepth? numIdxPlusMajor nfields numExtra motivePruned minorPruned ps
    else
      tryCollapseRecAtAuxDepth? numIdxPlusMajor nfields numExtra motivePruned minorPruned ps

/-- Unified DAG-memoized linear-time dead-`let`, dead-`Function.const`, beta,
and (when `env? = some env`) dead single-constructor eliminator reducer over
kernel `Expr`s. -/
private partial def pruneDeadLetsCore
    (env? : Option Environment)
    (defaultFuel fuel : Nat)
    (e : Expr) : StateM PruneCache Expr := do
  if fuel == defaultFuel then
    if let some cached := (← get)[({ val := e } : ExprStructEq)]? then
      return cached
  let res ← compute e
  if fuel == defaultFuel then
    modify fun cache =>
      cache.insert { val := e } res |>.insert { val := res } res
  return res
where
  compute (cur : Expr) : StateM PruneCache Expr := do
    if !cur.isApp then
      match cur with
      | .lam nm ty body bi =>
        return .lam nm
          (← pruneDeadLetsCore env? defaultFuel defaultFuel ty)
          (← pruneDeadLetsCore env? defaultFuel defaultFuel body)
          bi
      | .forallE nm ty body bi =>
        return .forallE nm
          (← pruneDeadLetsCore env? defaultFuel defaultFuel ty)
          (← pruneDeadLetsCore env? defaultFuel defaultFuel body)
          bi
      | .letE nm ty val body nonDep =>
        let bodyPruned ← pruneDeadLetsCore env? defaultFuel defaultFuel body
        if !bodyPruned.hasLooseBVar 0 then
          return bodyPruned.lowerLooseBVars 1 1
        else
          return .letE nm
            (← pruneDeadLetsCore env? defaultFuel defaultFuel ty)
            (← pruneDeadLetsCore env? defaultFuel defaultFuel val)
            bodyPruned
            nonDep
      | .mdata _ b =>
        return ← pruneDeadLetsCore env? defaultFuel fuel b
      | .proj t i s =>
        return .proj t i (← pruneDeadLetsCore env? defaultFuel defaultFuel s)
      | _ => return cur
    else
      cur.withApp fun fn args => do
        if fn.isConstOf ``Function.const && args.size >= 4 then
          let kept := args[2]!
          let rest := args.extract 4 args.size
          if rest.isEmpty then
            return ← pruneDeadLetsCore env? defaultFuel fuel kept
          else if fuel > 0 then
            return ← pruneDeadLetsCore env? defaultFuel (fuel - 1) (mkAppN kept rest)
        let fn' ← pruneDeadLetsCore env? defaultFuel defaultFuel fn
        let args' ← args.mapM (pruneDeadLetsCore env? defaultFuel defaultFuel)
        if fn'.isLambda && !args'.isEmpty && fuel > 0 then
          return ← pruneDeadLetsCore env? defaultFuel (fuel - 1) (fn'.beta args')
        if fuel > 0 then
          if let some env := env? then
            if let .const fnName lvls := fn' then
              -- Direct collapse for non-dependent Prop eliminators whose theorem
              -- bodies are not exported in Lean 4.36 `.olean` files (`hasValue = false`).
              if fnName == ``Exists.elim && args'.size >= 5 then
                if let some cleanBody := stripUnusedLamsPure? 2 args'[4]! then
                  let rest := args'.extract 5 args'.size
                  return ← pruneDeadLetsCore env? defaultFuel (fuel - 1) (mkAppN cleanBody rest)
              if fnName == ``Nonempty.elim && args'.size >= 4 then
                if let some cleanBody := stripUnusedLamsPure? 1 args'[3]! then
                  let rest := args'.extract 4 args'.size
                  return ← pruneDeadLetsCore env? defaultFuel (fuel - 1) (mkAppN cleanBody rest)
              if fnName == ``And.elim && args'.size >= 5 then
                if let some cleanBody := stripUnusedLamsPure? 2 args'[3]! then
                  let rest := args'.extract 5 args'.size
                  return ← pruneDeadLetsCore env? defaultFuel (fuel - 1) (mkAppN cleanBody rest)
              if isUnfoldableElimWrapper env fnName then
                if let some cinfo := env.find? fnName then
                  if cinfo.hasValue (allowOpaque := true) then
                    let val := cinfo.instantiateValueLevelParams! lvls (allowOpaque := true)
                    return ← pruneDeadLetsCore env? defaultFuel (fuel - 1) (val.beta args')
              if let some (.recInfo rval) := env.find? fnName then
                if _h : rval.rules.length = 1 then
                  if rval.numMotives == 1 then
                    let rule := rval.rules[0]
                    let motiveIdx := rval.numParams
                    let minorIdx := rval.numParams + 1
                    let majorIdx := rval.getMajorIdx
                    if args'.size > majorIdx && minorIdx < args'.size then
                      let numExtra := args'.size - (majorIdx + 1)
                      let motivePruned := args'[motiveIdx]!
                      let minorPruned := args'[minorIdx]!
                      let candidates :=
                        [numExtra, numExtra + 1, numExtra + 2, numExtra + 3, numExtra + 4]
                      if let some collapsed := tryCollapseRecAtAuxDepth?
                          (rval.numIndices + 1) rule.nfields numExtra motivePruned minorPruned
                          candidates then
                        return ← pruneDeadLetsCore env? defaultFuel (fuel - 1) collapsed
        return mkAppN fn' args'

/-- Eliminate unused `let`/`have` bindings, beta-reduce exposed lambdas, and
unfold `Function.const` applications inside a kernel proof term. -/
def pruneDeadLets (e : Expr) (fuel : Nat := 32) : Expr :=
  (pruneDeadLetsCore none fuel fuel e).run' {}

/-- Pure DAG-memoized linear-time dead-`let` and dead single-constructor
eliminator pruner over kernel `Expr`s. -/
def pruneDeadLetsAndElims
    (env : Environment)
    (e : Expr)
    (unfoldFuel : Nat := 32) : Expr :=
  (pruneDeadLetsCore (some env) unfoldFuel unfoldFuel e).run' {}

/-- True when `e` is a syntactic reflexivity equality `lhs = lhs`. -/
def isSyntacticEqSelf (e : Expr) : Bool :=
  match e.eq? with
  | some (_, lhs, rhs) => lhs == rhs
  | none => false

/-- True when `e` is a syntactic self-inequality `lhs ≠ lhs` or `¬ (lhs = lhs)`. -/
def isSyntacticNeqSelf (e : Expr) : Bool :=
  match e.ne? with
  | some (_, lhs, rhs) => lhs == rhs
  | none =>
    match e.not? with
    | some inner => isSyntacticEqSelf inner
    | none => false

/-- True when `e` is a syntactic excluded-middle tautology (`P ∨ ¬P` or `a = b ∨ a ≠ b`). -/
def isSyntacticExcludedMiddle (e : Expr) : Bool :=
  if !e.isAppOfArity ``Or 2 then
    false
  else
    let lhs := e.appFn!.appArg!
    let rhs := e.appArg!
    let directNot :=
      (match rhs.not? with | some inner => lhs == inner | none => false) ||
      (match lhs.not? with | some inner => rhs == inner | none => false)
    let eqNePair :=
      (match lhs.eq?, rhs.ne? with
       | some (_, a1, b1), some (_, a2, b2) => a1 == a2 && b1 == b2
       | _, _ => false) ||
      (match rhs.eq?, lhs.ne? with
       | some (_, a1, b1), some (_, a2, b2) => a1 == a2 && b1 == b2
       | _, _ => false)
    directNot || eqNePair

/-- Decode closed `Nat` literal expressions (`.lit (.natVal n)`, `Nat.zero`,
`Nat.succ`, or `OfNat.ofNat Nat n _`). -/
private def natLitVal? : Expr → Option Nat
  | .lit (.natVal n) => some n
  | .const ``Nat.zero _ => some 0
  | .app (.const ``Nat.succ _) a => (natLitVal? a).map (· + 1)
  | e =>
    if e.isAppOfArity ``OfNat.ofNat 3 then
      let ty := e.appFn!.appFn!.appArg!
      let raw := e.appFn!.appArg!
      if ty.isConstOf ``Nat then
        match raw with
        | .lit (.natVal n) => some n
        | _ => none
      else none
    else none

/-- True when `e` is a syntactic equality between two distinct closed `Nat`
literals (e.g. `(0 : Nat) = 1`) or distinct `Bool` literals (`true = false`). -/
def isSyntacticContraLitEq (e : Expr) : Bool :=
  match e.eq? with
  | some (_, lhs, rhs) =>
    match natLitVal? lhs, natLitVal? rhs with
    | some a, some b => a != b
    | _, _ =>
      (lhs.isConstOf ``Bool.true && rhs.isConstOf ``Bool.false) ||
      (lhs.isConstOf ``Bool.false && rhs.isConstOf ``Bool.true)
  | none => false

/-- True when `neg` is syntactically `¬ pos` or `a ≠ b` matching `pos` (`a = b` or `b = a`). -/
def isSyntacticNotOf (neg pos : Expr) : Bool :=
  match neg.not? with
  | some inner => inner == pos
  | none =>
    match neg.ne?, pos.eq? with
    | some (_, a1, b1), some (_, a2, b2) =>
      (a1 == a2 && b1 == b2) || (a1 == b2 && b1 == a2)
    | _, _ => false

/-- True when `e1` and `e2` form a syntactic contradiction pair (`P` and `¬P`, or
`a = b` and `a ≠ b`). -/
def areSyntacticContradictory (e1 e2 : Expr) : Bool :=
  isSyntacticNotOf e1 e2 || isSyntacticNotOf e2 e1

/-- Core logical connectives and standard library relational predicates whose
unfolding either turns `¬ P` into `P → False` or can legitimately reduce ground
facts to `True` / `... ∧ True` (e.g. `List.Pairwise` / `List.Nodup` or finite
`LT.lt` / `LE.le`). -/
private def isCoreProtectedHead (e : Expr) : Bool :=
  match e.getAppFn with
  | .const nm _ =>
    nm == ``Not || nm == ``Ne || nm == ``Eq || nm == ``Iff || nm == ``Or ||
    nm == ``Exists || nm == ``Nonempty || nm == ``True || nm == ``False ||
    nm == ``And ||
    nm == ``LT.lt || nm == ``LE.le || nm == ``GT.gt || nm == ``GE.ge ||
    nm == ``Membership.mem || nm == ``HasSubset.Subset ||
    nm == ``List.Nodup || nm == ``List.Pairwise
  | _ => false

/-- True when `e`'s body (after stripping up to 64 leading lambdas and `mdata`)
has a pattern-matching matcher or inductive eliminator (`casesOn`/`recOn`/`rec`)
at its head, indicating a genuine case-splitting domain predicate (such as a
state-action guard whose unconditional action constructor evaluates to `True`
while other constructors impose preconditions) rather than a transparent wrapper
alias. -/
private def isBranchingElimHead (env : Environment) (e : Expr) : Bool :=
  let rec stripLams : Nat → Expr → Expr
    | 0, t => t
    | k + 1, .lam _ _ b _ => stripLams k b
    | k + 1, .mdata _ b => stripLams k b
    | _, t => t
  match (stripLams 64 e).getAppFn with
  | .const nm _ =>
    (getMatcherInfoCore? env nm).isSome ||
    match env.find? nm with
    | some (.recInfo _) => true
    | _ =>
      match nm with
      | .str _ s => s == "casesOn" || s == "recOn" || s == "ndrec" || s == "ndrecOn" || s == "brecOn"
      | _ => false
  | _ => false

/-- True when `e`'s head is a case-splitting matcher/recursor `def` predicate. -/
private def isBranchingDefHead (env : Environment) (e : Expr) : Bool :=
  match e.getAppFn with
  | .const nm _ =>
    match env.find? nm with
    | some (.defnInfo dval) => isBranchingElimHead env dval.value
    | _ => false
  | _ => false

/-- Reduce `e` toward weak head normal form under `whnfCore` + `unfoldDefinition?`
while stopping immediately at core logical/relational heads (`Not`, `Ne`, `Eq`,
`And`, `LT.lt`, `LE.le`, `List.Nodup`, `List.Pairwise`, etc.), `.forallE`, or
`.letE`.
- When `allowBranchingAndProj = true` (used for witness unconditionality,
  implication/telescope exposure, and contradiction/identity normalization),
  reduces structure projections (`Expr.proj` and projection functions), closed
  `match` / recursor applications, `abbrev`/`def` aliases, and beta-redexes so
  neither a closed `match` nor a structure projection can conceal an implication
  (`0 = 1 → ...`).
- When `allowBranchingAndProj = false` (used inside `checkNoTrivialTrueConjunct`),
  stops at structure/typeclass projections (`env.isProjectionFn`) and
  case-splitting domain predicates (`isBranchingDefHead`) so genuine model
  predicate fields (like `GroundOrder.present`, `Delegation.Binding`,
  `Enabled s care .respite`, `a < b`, or `List.Nodup`) are not reduced into
  computed `True` conjuncts, while transparent `abbrev`/`def` aliases and
  beta-redexes hiding `True` are still unfolded and caught.
Fails closed (`throwError`) if the depth budget `fuel` expires. -/
private def whnfPreservingNotCore (gateLabel declLabel : String)
    (allowBranchingAndProj : Bool := true) : Nat → Expr → MetaM Expr
  | 0, e =>
    throwError m!"[{gateLabel}] {declLabel} exceeded head-normalization depth budget while inspecting `{e}`."
  | fuel + 1, e => withoutExporting <| withTransparency .default do
    let e := e.consumeMData
    let env ← getEnv
    let stopProj :=
      if allowBranchingAndProj then false
      else match e.getAppFn with
        | .const nm _ => env.isProjectionFn nm
        | _ => false
    let stopBranching := !allowBranchingAndProj && isBranchingDefHead env e
    if isCoreProtectedHead e || stopProj || stopBranching || e.isForall || e.isLet then
      return e
    let e' ← whnfCore e
    if e' != e then
      whnfPreservingNotCore gateLabel declLabel allowBranchingAndProj fuel e'
    else if let some e'' ← unfoldDefinition? e then
      if e'' == e then
        return e
      whnfPreservingNotCore gateLabel declLabel allowBranchingAndProj fuel e''
    else
      return e

/-- True when `e` reduces under `whnfD` to a canonical uninhabited type:
`Empty`, `PEmpty`, or `Fin 0` (where the index reduces under `whnfD` to `0`). -/
private def isUninhabitedType (e : Expr) : MetaM Bool :=
  withoutExporting <| withTransparency .default do
    let w ← whnfD e
    if w.isConstOf ``Empty || w.isConstOf ``PEmpty then
      return true
    if w.isAppOfArity ``Fin 1 then
      let nWhnf ← whnfD w.appArg!
      return natLitVal? nWhnf == some 0
    return false

/-- Normalize a proposition via `whnfPreservingNotCore` + `Core.betaReduce`,
also normalizing the inner proposition of `Not q` (`¬ Alias P` -> `¬ P`) and
both arms of `Or` (`Alias P ∨ ¬ P` -> `P ∨ ¬ P`) so transparent aliases inside
negations and disjunctions cannot hide contradictions or excluded-middle
tautologies. -/
private def normalizePropForCompare (gateLabel declLabel : String) (e : Expr) : MetaM Expr := do
  let e1 ← whnfPreservingNotCore gateLabel declLabel true 128 e
  let e1 ← Core.betaReduce e1
  if let some inner := e1.not? then
    let innerNorm ← whnfPreservingNotCore gateLabel declLabel true 128 inner
    let innerBeta ← Core.betaReduce innerNorm
    return mkApp (mkConst ``Not) innerBeta
  if e1.isAppOfArity ``Or 2 then
    let lhsNorm ← whnfPreservingNotCore gateLabel declLabel true 128 e1.appFn!.appArg!
    let lhsBeta ← Core.betaReduce lhsNorm
    let rhsRaw := e1.appArg!
    let rhsNorm ← whnfPreservingNotCore gateLabel declLabel true 128 rhsRaw
    let rhsBeta ← Core.betaReduce rhsNorm
    let rhsFinal ←
      if let some inner := rhsBeta.not? then
        let inNorm ← whnfPreservingNotCore gateLabel declLabel true 128 inner
        pure (mkApp (mkConst ``Not) (← Core.betaReduce inNorm))
      else pure rhsBeta
    let lhsFinal ←
      if let some inner := lhsBeta.not? then
        let inNorm ← whnfPreservingNotCore gateLabel declLabel true 128 inner
        pure (mkApp (mkConst ``Not) (← Core.betaReduce inNorm))
      else pure lhsBeta
    return mkApp2 (mkConst ``Or) lhsFinal rhsFinal
  return e1

/-- Verify that `e` does not reduce to `True` and does not contain a `True`
conjunct anywhere in its top-level conjunction tree (unfolding transparent
`abbrev`/`def` wrappers, structure projections, `let`s, and beta-redexes via
`whnfPreservingNotCore` without unfolding genuine semantic relations like
`LT.lt`, `List.Nodup`, or case-splitting domain predicates).
Fails closed (`throwError`) if the conjunction-depth budget `fuel` expires. -/
private def checkNoTrivialTrueConjunct (gateLabel declLabel : String) :
    Nat → Expr → MetaM Unit
  | 0, e =>
    throwError m!"[{gateLabel}] {declLabel} exceeded conjunction-depth inspection budget while checking `{e}`."
  | fuel + 1, e => withoutExporting <| withTransparency .default do
    let w ← whnfPreservingNotCore gateLabel declLabel false 128 e
    match w with
    | .letE n t v b _ =>
      withLetDecl n t v fun x =>
        checkNoTrivialTrueConjunct gateLabel declLabel fuel (b.instantiate1 x)
    | _ =>
      if w.isConstOf ``True then
        throwError m!"[{gateLabel}] {declLabel} contains a trivial `True` conjunct."
      if w.isAppOfArity ``And 2 then
        checkNoTrivialTrueConjunct gateLabel declLabel fuel w.appFn!.appArg!
        checkNoTrivialTrueConjunct gateLabel declLabel fuel w.appArg!

/-- Open the `forall` telescope of `ty` after reducing reducible aliases (`abbrev`,
`let`, beta-redexes) via `withTransparency .reducible (forallTelescopeReducing ...)`
without unfolding semireducible semantic definitions (`Not`, `Monotone`, `Injective`,
etc.), then restore the caller's transparency before invoking `k`. -/
private def withReducedForallTelescope {α : Type} (ty : Expr)
    (k : Array Expr → Expr → MetaM α) : MetaM α := do
  let origTransp ← getTransparency
  withTransparency .reducible <| forallTelescopeReducing ty fun xs concl =>
    withTransparency origTransp <| k xs concl

/-- Open the `forall` telescope of `ty`, additionally unfolding ordinary
transparent `def` aliases, structure projections, and closed `match` terms
whenever `whnfPreservingNotCore` exposes a `.forallE` binder (catching e.g.
`def HideImp : Prop := (0 : Nat) = 1 → (2 : Nat) = 3`), while stopping before
`Not` (`¬ P`) and failing closed if binder-depth fuel expires. -/
private def withNormalizedForallTelescopeAux {α : Type} (gateLabel declLabel : String) :
    Nat → Expr → Array Expr → (Array Expr → Expr → MetaM α) → MetaM α
  | 0, e, _, _ =>
    throwError m!"[{gateLabel}] {declLabel} exceeded telescope-inspection depth budget at `{e}`."
  | fuel + 1, e, xs, k => do
    let eNorm ← whnfPreservingNotCore gateLabel declLabel true 128 e
    match eNorm with
    | .forallE n dom body bi =>
      withLocalDecl n bi dom fun x =>
        withNormalizedForallTelescopeAux gateLabel declLabel fuel (body.instantiate1 x) (xs.push x) k
    | .letE n t v body _ =>
      withLetDecl n t v fun x =>
        withNormalizedForallTelescopeAux gateLabel declLabel fuel (body.instantiate1 x) xs k
    | _ => k xs e

private def withNormalizedForallTelescope {α : Type} (gateLabel declLabel : String)
    (ty : Expr) (k : Array Expr → Expr → MetaM α) : MetaM α :=
  withNormalizedForallTelescopeAux gateLabel declLabel 256 ty #[] k

/-- Find non-instance propositional hypotheses (explicit, implicit `{...}`, and
strict-implicit) that are unused in subsequent binder types, unused in the
conclusion, and absent from the beta-reduced, dead-`let` and dead-eliminator
pruned kernel proof term of `cinfo`. Typeclass instance binders `[...]` are
exempted. Opens reducible aliases (`abbrev` / beta-redexes) before inspecting
binders. -/
def findUnusedExplicitPropHypsStrict (cinfo : ConstantInfo) : MetaM (Array MessageData) := do
  let env := (← getEnv).setExporting false
  let lvls := cinfo.levelParams.map Level.param
  let ty := cinfo.instantiateTypeLevelParams lvls
  let some _ := cinfo.value? (allowOpaque := true)
    | return #[]
  let val := cinfo.instantiateValueLevelParams! lvls (allowOpaque := true)
  withReducedForallTelescope ty fun xs concl => do
    let mut propHyps : Array (FVarId × MessageData) := #[]
    for x in xs do
      let xDecl ← x.fvarId!.getDecl
      if !xDecl.binderInfo.isInstImplicit then
        let xType ← inferType x
        if ← isProp xType then
          let usedInSig ← xs.anyM fun y => do
            if y == x then return false
            return (← inferType y).containsFVar x.fvarId!
          let conclUsed := concl.containsFVar x.fvarId!
          if !usedInSig && !conclUsed then
            let label : MessageData :=
              if xDecl.userName.isInternal then m!"(_ : {xType})" else m!"{xDecl.userName}"
            propHyps := propHyps.push (x.fvarId!, label)
    if propHyps.isEmpty then
      return #[]
    let applied ← Core.betaReduce (mkAppN val xs)
    let pruned := pruneDeadLetsAndElims env applied
    let mut unused : Array MessageData := #[]
    for (fid, label) in propHyps do
      if !pruned.containsFVar fid then
        unused := unused.push label
    return unused

/-- Return descriptions of explicit propositional hypotheses absent from the
reduced kernel proof term (delegating to `findUnusedExplicitPropHypsStrict` so
dead single-constructor eliminators are collapsed and dependent binders do not
false-positive). -/
def findUnusedExplicitPropHyps (cinfo : ConstantInfo) : MetaM (Array MessageData) :=
  findUnusedExplicitPropHypsStrict cinfo

/-- Basic logical, arithmetic, and core container constants excluded when
checking domain linkage between a theorem signature and its constructive
witness. Typeclass instances are also excluded dynamically via `Meta.isInstance`. -/
private def foundationalLogicConsts : List Name :=
  [``Eq, ``Ne, ``Not, ``And, ``Or, ``Iff, ``Exists, ``Nonempty, ``True, ``False,
   ``Nat, ``Int, ``Bool, ``String, ``Char, ``Unit, ``PUnit, ``Empty, ``PEmpty,
   ``Prod, ``Sigma, ``PSigma, ``Subtype, ``Sum, ``Option, ``List, ``Array, ``Fin,
   ``OfNat.ofNat, ``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod,
   ``HPow.hPow, ``Neg.neg, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt,
   ``Add.add, ``Sub.sub, ``Mul.mul, ``Div.div, ``Mod.mod, ``Pow.pow,
   ``Min.min, ``Max.max, ``Membership.mem, ``HasSubset.Subset,
   ``EmptyCollection.emptyCollection, ``Decidable, ``DecidableEq, ``BEq.beq,
   ``decide, ``Bool.true, ``Bool.false, ``Nat.zero, ``Nat.succ, ``Fin.mk,
   ``Prod.mk, ``Prod.fst, ``Prod.snd, ``Subtype.mk, ``Subtype.val,
   ``And.intro, ``And.left, ``And.right, ``Or.inl, ``Or.inr,
   ``Exists.intro, ``Eq.refl, ``Function.comp, ``Function.const, ``id]

/-- True when `c` is a core foundational constant, compiler-generated internal
symbol (while preserving user-authored `private` domain predicates), or
typeclass instance rather than a domain predicate/definition. -/
private def isFoundationalOrInfraConst (c : Name) : MetaM Bool := do
  let userName := privateToUserName c
  if foundationalLogicConsts.contains c || foundationalLogicConsts.contains userName ||
      userName.isInternalDetail then
    return true
  isInstance c

/-- Collect deduplicated non-foundational domain constants referenced across `exprs`. -/
private def collectUniqueDomainConsts (exprs : Array Expr) : MetaM (Array Name) := do
  let mut seen : Std.HashSet Name := {}
  let mut out : Array Name := #[]
  for e in exprs do
    for c in e.getUsedConstants do
      if !seen.contains c then
        seen := seen.insert c
        if !(← isFoundationalOrInfraConst c) then
          out := out.push c
  return out

/-- Collect non-foundational domain constants across binders of `targetType`
(either explicit `Prop` hypotheses only when `explicitPropsOnly = true`, or all
binders in the premise telescope when `false`), falling back to `targetType`
when the filtered telescope introduces no domain constants. -/
private def collectTelescopeDomainConsts (explicitPropsOnly : Bool) (targetType : Expr) :
    MetaM (Array Name) :=
  forallTelescope targetType fun xs _ => do
    let mut binderTypes : Array Expr := #[]
    for x in xs do
      let xType ← inferType x
      if !explicitPropsOnly then
        binderTypes := binderTypes.push xType
      else
        let xDecl ← x.fvarId!.getDecl
        if xDecl.binderInfo.isExplicit && (← isProp xType) then
          binderTypes := binderTypes.push xType
    let consts ← collectUniqueDomainConsts binderTypes
    if !consts.isEmpty then
      return consts
    collectUniqueDomainConsts #[targetType]

/-- Collect all non-foundational domain constants appearing in the explicit
`Prop` hypotheses of `targetType` (falling back to all domain constants in
`targetType` if no explicit `Prop` hypothesis introduces a domain constant). -/
def collectExplicitPropHypDomainConsts (targetType : Expr) : MetaM (Array Name) :=
  collectTelescopeDomainConsts true targetType

/-- Collect all non-foundational domain constants appearing across every binder
in the premise telescope of `targetType` (falling back to `targetType` when the
premise telescope introduces no domain constants). -/
def collectPremiseTelescopeDomainConsts (targetType : Expr) : MetaM (Array Name) :=
  collectTelescopeDomainConsts false targetType

/-- Verify that `declName` is a theorem or definition whose transitive axiom
closure stays strictly inside `{propext, Classical.choice, Quot.sound}`. -/
def verifyConstAxioms (env : Environment) (declName : Name) : CommandElabM ConstantInfo := do
  let some info := env.find? declName
    | throwError m!"[DDF Audit Gate] Unknown constant `{declName}`."
  match info with
  | .axiomInfo _ =>
    throwError m!"[DDF Audit Gate] Forbidden `axiom` declaration: `{declName}`."
  | .opaqueInfo _ =>
    throwError m!"[DDF Audit Gate] Forbidden `opaque` declaration: `{declName}`."
  | .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ =>
    throwError m!"[DDF Audit Gate] `{declName}` is an inductive/constructor/recursor rather than a theorem or definition."
  | .thmInfo _ | .defnInfo _ => pure ()
  let axioms ← collectAxioms declName
  let bad := axioms.toList.filter fun ax =>
    forbiddenAxioms.contains ax || !allowedFoundationalAxioms.contains ax
  if !bad.isEmpty then
    throwError m!"[DDF Audit Gate] Disallowed axioms in `{declName}`: {bad}"
  return info

/-- Shared kernel-level non-vacuity check inspecting unused non-instance
propositional hypotheses, trivial conclusions (`True`, `True` conjuncts, `a = a`,
`P ∨ ¬P`, identity tautologies `h → h`), uninhabited empty binders (`Empty`,
`PEmpty`, `Fin 0`), and contradictory hypotheses (`False`, `a ≠ a`, distinct
closed literal equalities like `0 = 1`, and syntactic contradiction pairs
`P` / `¬P`, including alias-wrapped negations `¬ Alias P`).
Unfolds transparent aliases, structure projections, and closed `match` heads
exposing `forallE` binders via `withNormalizedForallTelescope`, normalizes
conclusions and hypotheses via `normalizePropForCompare` and `whnfD`, and fails
closed if any depth budget expires. -/
private def checkDeclNonVacuousCore (gateLabel declLabel : String)
    (cinfo : ConstantInfo) : MetaM Unit := do
  let unusedProps ← findUnusedExplicitPropHypsStrict cinfo
  if !unusedProps.isEmpty then
    throwError m!"[{gateLabel}] {declLabel} leaves non-instance propositional hypothesis(es) {unusedProps.toList} unused in its reduced kernel proof term."
  withNormalizedForallTelescope gateLabel declLabel cinfo.type fun xs concl => do
    let conclNoBranch ← whnfPreservingNotCore gateLabel declLabel false 128 concl
    if conclNoBranch.isConstOf ``True then
      throwError m!"[{gateLabel}] {declLabel} has trivial conclusion `True`."
    checkNoTrivialTrueConjunct gateLabel declLabel 4096 concl
    let conclNorm ← normalizePropForCompare gateLabel declLabel concl
    if isSyntacticEqSelf concl || isSyntacticEqSelf conclNorm then
      throwError m!"[{gateLabel}] {declLabel} has tautological reflexivity conclusion `{concl}`."
    if isSyntacticExcludedMiddle concl || isSyntacticExcludedMiddle conclNorm then
      throwError m!"[{gateLabel}] {declLabel} has tautological excluded-middle conclusion `{concl}`."
    let mut propHypTypes : Array (Expr × Expr) := #[]
    for x in xs do
      let xType ← inferType x
      let xWhnf ← whnfD xType
      let xNorm ← normalizePropForCompare gateLabel declLabel xType
      if xWhnf.isConstOf ``False then
        throwError m!"[{gateLabel}] {declLabel} assumes `False` directly."
      if ← isUninhabitedType xType then
        throwError m!"[{gateLabel}] {declLabel} assumes uninhabited empty type `{xType}`."
      if isSyntacticNeqSelf xType || isSyntacticNeqSelf xNorm then
        throwError m!"[{gateLabel}] {declLabel} assumes self-contradictory inequality `{xType}`."
      if isSyntacticContraLitEq xType || isSyntacticContraLitEq xNorm ||
          isSyntacticContraLitEq xWhnf then
        throwError m!"[{gateLabel}] {declLabel} assumes contradictory literal equality `{xType}`."
      if ← isProp xType then
        if concl == xType || conclNorm == xNorm then
          throwError m!"[{gateLabel}] {declLabel} has identity-tautology conclusion `{concl}` equal to hypothesis `{xType}`."
        for (prevType, prevNorm) in propHypTypes do
          if areSyntacticContradictory prevType xType ||
              areSyntacticContradictory prevNorm xNorm then
            throwError m!"[{gateLabel}] {declLabel} assumes contradictory hypothesis pair `{prevType}` and `{xType}`."
        propHypTypes := propHypTypes.push (xType, xNorm)

/-- Core implementation of the non-vacuity gate, usable both from the
`#ddf_check_nonvacuous` command and programmatically from `run_cmd` audits. -/
def checkNonVacuousDecl (declName : Name) : CommandElabM Unit := do
  let env ← getEnv
  let cinfo ← verifyConstAxioms env declName
  liftTermElabM <| checkDeclNonVacuousCore "DDF Non-Vacuity Gate" s!"`{declName}`" cinfo

/-- Verify that a `#ddf_witness` proposition is unconditional (bounded
structurally by `fuel`, failing closed on budget exhaustion):
- Peels `mdata` and `letE` wrappers and normalizes transparent head aliases
  (`abbrev` / `def` / structure projections / closed `match` / beta-redexes)
  via `whnfPreservingNotCore (allowBranchingAndProj := true)` without ever
  unfolding `Not` (`¬ P`) or `Ne` (`a ≠ b`), so wrapped implications such as
  `abbrev FakeImp := (0 = 1) → (1 = 2)`, closed `match` expressions, and
  structure projections are reduced and rejected while legitimate negation
  witnesses (`¬ ∃ ...`) pass cleanly.
- Rejects any top-level `Prop` implication binder (`P → Q`), any universally
  quantified `Sort`/`Prop` parameter (`∀ P : Prop, ...`), any uninhabited binder
  type (`Empty`, `PEmpty`, `Fin 0`), and any un-discharged closed (non-dependent)
  `Prop` premise binder after normalizing `dom` (so phantom guards like
  `def phantom (_ : Nat) : Prop := 1 < 0` reduce to `1 < 0` without referencing
  `n` and are rejected).
- Dependent value-indexed hypotheses (such as `∀ a : ℝ, 0 < a → ...`) are
  permitted as domain guards; general satisfiability of arbitrary mathematical
  predicates on quantified variables is not automatically decidable and remains
  the responsibility of the witness statement. -/
private def checkWitnessUnconditionalCore (targetName wName : Name) :
    Nat → Expr → Array FVarId → Bool → MetaM Unit
  | 0, e, _, _ =>
    throwError m!"[DDF Witness Gate] Witness `{wName}` for `{targetName}` exceeded unconditional binder-inspection depth budget at `{e}`."
  | fuel + 1, e, valueFVars, atTop => do
    let wLabel := s!"Witness `{wName}` for `{targetName}`"
    match e with
    | .mdata _ b => checkWitnessUnconditionalCore targetName wName fuel b valueFVars atTop
    | .letE n t v b _ =>
      withLetDecl n t v fun x =>
        checkWitnessUnconditionalCore targetName wName fuel (b.instantiate1 x) valueFVars atTop
    | .forallE n dom body bi =>
      if ← isProp dom then
        if atTop then
          throwError m!"[DDF Witness Gate] {wLabel} has a top-level propositional implication hypothesis `{dom}`; a constructive witness must be an unconditional inhabited proposition."
        let domNorm ← normalizePropForCompare "DDF Witness Gate" wLabel dom
        let dependsOnVal := valueFVars.any fun fv => domNorm.containsFVar fv
        if !dependsOnVal then
          throwError m!"[DDF Witness Gate] {wLabel} carries an un-discharged closed propositional premise `{dom}` (normalizes to `{domNorm}`); a constructive witness must be unconditional."
        withLocalDecl n bi dom fun x =>
          checkWitnessUnconditionalCore targetName wName fuel (body.instantiate1 x) valueFVars false
      else
        let domWhnf ← whnfD dom
        if domWhnf.isSort then
          throwError m!"[DDF Witness Gate] {wLabel} quantifies over schematic sort `{n} : {dom}`; a constructive witness must instantiate concrete domain objects."
        if ← isUninhabitedType dom then
          throwError m!"[DDF Witness Gate] {wLabel} quantifies over uninhabited empty type `{n} : {dom}`."
        withLocalDecl n bi dom fun x =>
          checkWitnessUnconditionalCore targetName wName fuel (body.instantiate1 x)
            (valueFVars.push x.fvarId!) false
    | _ =>
      if e.isAppOfArity ``Not 1 || e.isAppOfArity ``Ne 3 then
        return ()
      let eNorm ← whnfPreservingNotCore "DDF Witness Gate" wLabel true 128 e
      if eNorm != e then
        checkWitnessUnconditionalCore targetName wName fuel eNorm valueFVars atTop
      else
        return ()

/-- Verify that a witness theorem is unconditional, non-trivial, and non-vacuous. -/
private def checkWitnessNonTrivial (targetName wName : Name) (wInfo : ConstantInfo) : MetaM Unit := do
  checkWitnessUnconditionalCore targetName wName 64 wInfo.type #[] true
  checkDeclNonVacuousCore "DDF Witness Gate" s!"Witness `{wName}` for `{targetName}`" wInfo

/-- Verify strict domain-constant linkage between a target theorem and its
witness, pruning dead `let` bindings and dead single-constructor eliminators
from the witness proof body before collecting constants so an unused
`let _unused := @target` cannot spoof linkage. When `requireFullTelescope` is
`false` (`#ddf_witness`), the witness must either invoke `targetName` directly
in its type or pruned proof body OR reference every non-foundational domain
constant from the target's explicit `Prop` hypotheses (or target type if none).
When `requireFullTelescope` is `true` (`#ddf_witness_premises`), the witness
must reference every non-foundational domain constant from the target's entire
premise telescope. -/
def checkWitnessDomainLinkage (targetName wName : Name)
    (targetInfo wInfo : ConstantInfo) (requireFullTelescope : Bool := false) : MetaM Unit := do
  let env := (← getEnv).setExporting false
  let mut wConsts : Std.HashSet Name := {}
  for c in wInfo.type.getUsedConstants do
    wConsts := wConsts.insert c
  if let some val := wInfo.value? (allowOpaque := true) then
    let prunedVal := pruneDeadLetsAndElims env val
    for c in prunedVal.getUsedConstants do
      wConsts := wConsts.insert c
  if requireFullTelescope then
    let reqConsts ← collectPremiseTelescopeDomainConsts targetInfo.type
    if reqConsts.isEmpty then
      if !wConsts.contains targetName then
        throwError m!"[DDF Premise Witness Gate] Witness `{wName}` does not reference `{targetName}` and target has no non-foundational premise domain constants."
    else
      let missing := reqConsts.filter fun c => !wConsts.contains c
      if !missing.isEmpty then
        throwError m!"[DDF Premise Witness Gate] Witness `{wName}` for `{targetName}` omits required premise-telescope domain constant(s): {missing.toList}."
  else
    if wConsts.contains targetName then
      return ()
    let reqConsts ← collectExplicitPropHypDomainConsts targetInfo.type
    if reqConsts.isEmpty then
      throwError m!"[DDF Witness Gate] Witness `{wName}` does not reference `{targetName}` and target has no non-foundational domain constants."
    let missing := reqConsts.filter fun c => !wConsts.contains c
    if !missing.isEmpty then
      throwError m!"[DDF Witness Gate] Witness `{wName}` for `{targetName}` omits required premise domain constant(s): {missing.toList}."

/-- Shared elaborator for `#ddf_witness` and `#ddf_witness_premises`. -/
private def elabWitnessGate (id : Ident) (witnessTy proofTerm : Term)
    (suffix : String) (requireFullTelescope : Bool) : CommandElabM Unit := do
  let targetName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let env0 ← getEnv
  let targetInfo ← verifyConstAxioms env0 targetName
  let shortTarget := targetName.getString!
  let witnessId := mkIdent (Name.mkSimple (shortTarget ++ suffix))
  elabCommand (← `(command| theorem $witnessId : $witnessTy := $proofTerm))
  let env ← getEnv
  let wName ← liftCoreM <| realizeGlobalConstNoOverload witnessId
  let wInfo ← verifyConstAxioms env wName
  liftTermElabM do
    checkWitnessNonTrivial targetName wName wInfo
    checkWitnessDomainLinkage targetName wName targetInfo wInfo
      (requireFullTelescope := requireFullTelescope)

/-- Inspect a compiled theorem's signature and reduced proof term for vacuous
hypotheses, syntactically trivial conclusions, and unused explicit hypotheses. -/
elab "#ddf_check_nonvacuous " id:ident : command => do
  let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  checkNonVacuousDecl declName

/-- Register a constructive satisfiability witness theorem `<id>_witness_nonvacuous`
and verify axiom purity, witness non-triviality, and strict all-premise domain
linkage (either invoking `id` directly or referencing every non-foundational
domain constant in `id`'s explicit `Prop` hypotheses). -/
elab "#ddf_witness " id:ident " : " witnessTy:term " := " proofTerm:term : command =>
  elabWitnessGate id witnessTy proofTerm "_witness_nonvacuous" false

/-- Register a strict premise-telescope satisfiability witness theorem
`<id>_premises_witness` and verify axiom purity, witness non-triviality, and
that the witness references every non-foundational domain constant from the
target's entire premise telescope. -/
elab "#ddf_witness_premises " id:ident " : " witnessTy:term " := " proofTerm:term : command =>
  elabWitnessGate id witnessTy proofTerm "_premises_witness" true

/-- True when `type` reduces under `whnfR` to `Prop` after stripping `∀`/`→` binders
(i.e. an unconstrained free `Prop` or `... → Prop` field rather than a proof obligation). -/
partial def isUnconstrainedPropOrPred (type : Expr) : MetaM Bool := do
  let t ← whnfR type
  match t with
  | .forallE n d b bi =>
    withLocalDecl n bi d fun x => isUnconstrainedPropOrPred (b.instantiate1 x)
  | .sort .zero => return true
  | _ => return false

/-- Inspect a structure or class declaration and return any direct (non-subobject)
fields whose type is `Prop` or `... → Prop`. -/
def findUnconstrainedPropFields (declName : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let some structInfo := getStructureInfo? env declName | return #[]
  let mut badFields : Array Name := #[]
  for fieldInfo in structInfo.fieldInfo do
    if fieldInfo.subobject?.isNone then
      if let some constInfo := env.find? fieldInfo.projFn then
        if ← isUnconstrainedPropOrPred constInfo.type then
          badFields := badFields.push fieldInfo.fieldName
  return badFields

/-- True when `c` is a Unicode bidirectional override/isolate or zero-width
invisible control character (Trojan Source / identifier spoofing vector):
U+202A..U+202E, U+2066..U+2069, U+200B..U+200F, or U+FEFF. -/
def isTrojanUnicodeChar (c : Char) : Bool :=
  let n := c.toNat
  (0x202A <= n && n <= 0x202E) ||
  (0x2066 <= n && n <= 0x2069) ||
  (0x200B <= n && n <= 0x200F) ||
  n == 0xFEFF

/-- True when `s` contains any Unicode bidirectional override/isolate or
zero-width invisible control character. -/
def hasTrojanUnicode (s : String) : Bool :=
  s.any isTrojanUnicodeChar

/-- True when a constant name (after stripping private mangling) belongs to the
project-owned `DDF` namespace. -/
def isOwnedDDFConst (c : Name) : Bool :=
  let u := privateToUserName c
  u == `DDF || u.getRoot == `DDF

/-- Helper recognizing local multi-constructor inductives for Lean 4.36's
compiler-synthesized `T.ctorIdx._impl` helper (imported module variant). -/
private def isLocalMultiCtorInd (env : Environment) (modIdx : ModuleIdx) (ind : Name) : Bool :=
  match env.getModuleIdxFor? ind, env.checked.get.find? ind with
  | some idx, some (.inductInfo iv) => idx == modIdx && iv.numCtors > 1
  | _, _ => false

/-- Recognize compiler-synthesized `T.ctorIdx._impl` unsafe helper in an imported module. -/
private def isCompilerCtorIdxImpl (env : Environment) (modIdx : ModuleIdx) (n : Name) : Bool :=
  match n with
  | .str (.str ind "ctorIdx") "_impl" => isLocalMultiCtorInd env modIdx ind
  | _ => false

/-- Recognize compiler-synthesized `@[implemented_by T.ctorIdx._impl]` on `T.ctorIdx`
in an imported module. -/
private def isCompilerCtorIdx (env : Environment) (modIdx : ModuleIdx) (n target : Name) : Bool :=
  match n with
  | .str ind "ctorIdx" => target == .str n "_impl" && isLocalMultiCtorInd env modIdx ind
  | _ => false

/-- Helper recognizing multi-constructor inductives declared in the current module
being elaborated (where `getModuleIdxFor?` is `none`). -/
private def isCurrentModuleMultiCtorInd (env : Environment) (localNames : Std.HashSet Name)
    (ind : Name) : Bool :=
  localNames.contains ind &&
  match env.checked.get.find? ind with
  | some (.inductInfo iv) => iv.numCtors > 1
  | _ => false

/-- Recognize Lean 4.36's compiler-synthesized `T.ctorIdx._impl` unsafe helper for
a local multi-constructor inductive in the current module. -/
def isCurrentCompilerCtorIdxImpl (env : Environment) (localNames : Std.HashSet Name)
    (n : Name) : Bool :=
  match n with
  | .str (.str ind "ctorIdx") "_impl" => isCurrentModuleMultiCtorInd env localNames ind
  | _ => false

/-- Recognize Lean 4.36's compiler-synthesized `@[implemented_by T.ctorIdx._impl]`
on `T.ctorIdx` for a local multi-constructor inductive in the current module. -/
def isCurrentCompilerCtorIdx (env : Environment) (localNames : Std.HashSet Name)
    (n target : Name) : Bool :=
  match n with
  | .str ind "ctorIdx" => target == .str n "_impl" && isCurrentModuleMultiCtorInd env localNames ind
  | _ => false

/-! ## Unified Kernel Dependency-DAG Engine (`KernelGraphPolicy`) -/

/-- Reflexive-transitive reachability along a directed policy edge relation `step`. -/
inductive PolicyReach {α : Type u} (step : α → α → Prop) : α → α → Prop where
  | refl (x : α) : PolicyReach step x x
  | tail {x y z : α} : PolicyReach step x y → step y z → PolicyReach step x z

/-- Fundamental graph-policy isolation theorem: if `Safe` is closed under every
policy edge `step` and disjoint from `Forbidden`, then no `Forbidden` node is
reachable along `PolicyReach step` from any node in `Safe`.
Certifies simultaneously:
1. Transitive constant-level Stage 1 philology anti-circularity,
2. Axiom/opaque-free kernel dependency closure, and
3. Pruned `.thmInfo`-only transfer authenticity. -/
theorem policy_closure_isolated_of_closed_subset {α : Type u}
    (step : α → α → Prop) (Safe Forbidden : α → Prop)
    (hClosed : ∀ x y, Safe x → step x y → Safe y)
    (hDisjoint : ∀ x, Safe x → ¬ Forbidden x)
    {x y : α} (hx : Safe x) (hreach : PolicyReach step x y) :
    ¬ Forbidden y := by
  have hSafe : Safe y := by
    induction hreach with
    | refl => exact hx
    | tail _ hxy ih => exact hClosed _ _ ih hxy
  exact hDisjoint y hSafe

/-- Configurable kernel dependency-graph traversal policy unifying direct 1-hop
pruned `.thmInfo` proof-body gates, transitive `.thmInfo`-only pruned reachability,
full kernel axiom/opaque closure checks, and transitive constant-level Stage 1
philology isolation. -/
structure KernelGraphPolicy where
  /-- Prune dead `let`/`have`, beta-redexes, and single-constructor eliminators
  before collecting constants from theorem proof bodies. -/
  pruneProofBodies : Bool := true
  /-- Walk `.thmInfo` proof values only (eliminating type/definition ghost edges). -/
  theoremValuesOnly : Bool := false
  /-- Include type expressions in addition to values (ignored when `theoremValuesOnly = true`). -/
  includeTypes : Bool := true
  /-- Filter deciding which discovered neighbor constants to enqueue for further expansion. -/
  followConst : Name → Bool := fun _ => true
  /-- Optional boundary predicate: record matching nodes without expanding past them. -/
  stopAt : Name → Bool := fun _ => false
  /-- Bounded traversal fuel preventing runaway walks on degenerate graphs. -/
  maxSteps : Nat := 500000

/-- Collect direct constant dependencies of `c` in `env` according to `pol`. -/
def KernelGraphPolicy.directNeighbors (env : Environment) (pol : KernelGraphPolicy)
    (c : Name) : Array Name :=
  if pol.theoremValuesOnly then
    match env.find? c with
    | some (.thmInfo v) =>
      let val := if pol.pruneProofBodies then pruneDeadLetsAndElims env v.value else v.value
      val.getUsedConstants
    | _ => #[]
  else
    match env.find? c with
    | some (.thmInfo v) =>
      let val := if pol.pruneProofBodies then pruneDeadLetsAndElims env v.value else v.value
      if pol.includeTypes then v.type.getUsedConstants ++ val.getUsedConstants else val.getUsedConstants
    | some (.defnInfo v) =>
      if pol.includeTypes then v.type.getUsedConstants ++ v.value.getUsedConstants else v.value.getUsedConstants
    | some (.opaqueInfo v) =>
      if pol.includeTypes then v.type.getUsedConstants ++ v.value.getUsedConstants else v.value.getUsedConstants
    | some (.inductInfo v) => if pol.includeTypes then v.type.getUsedConstants else #[]
    | some (.ctorInfo v) => if pol.includeTypes then v.type.getUsedConstants else #[]
    | some (.recInfo v) => if pol.includeTypes then v.type.getUsedConstants else #[]
    | some (.axiomInfo v) => if pol.includeTypes then v.type.getUsedConstants else #[]
    | some (.quotInfo v) => if pol.includeTypes then v.type.getUsedConstants else #[]
    | none => #[]

/-- Propositional one-step policy edge relation connecting `u` to each constant in
`pol.directNeighbors env u`. -/
def KernelGraphPolicy.Step (env : Environment) (pol : KernelGraphPolicy) (u v : Name) : Prop :=
  v ∈ (pol.directNeighbors env u).toList

/-- Compute the set of constants reachable from `roots` under `pol` in `env`.
All direct neighbors of expanded nodes are recorded in the returned set; a
neighbor is pushed for further expansion iff `pol.followConst n && !pol.stopAt n`. -/
def KernelGraphPolicy.reachable (env : Environment) (pol : KernelGraphPolicy)
    (roots : Array Name) : Std.HashSet Name := Id.run do
  let mut expanded : Std.HashSet Name := {}
  let mut reached : Std.HashSet Name := {}
  let mut stack : Array Name := #[]
  for r in roots do
    reached := reached.insert r
    stack := stack.push r
  let mut fuel := pol.maxSteps
  while !stack.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let cur := stack.back!
    stack := stack.pop
    if !expanded.contains cur then
      expanded := expanded.insert cur
      for n in pol.directNeighbors env cur do
        reached := reached.insert n
        if pol.followConst n && !pol.stopAt n && !expanded.contains n then
          stack := stack.push n
  return reached

/-- True when a module name belongs to the project-owned `DDF` namespace. -/
def isOwnedDDFModule (modName : Name) : Bool :=
  modName == `DDF || modName.getRoot == `DDF

/-- Exact 12-module Stage 1 philology and raw-corpus morphology bridge roster:
the 8 `DDF.Kernel.Philology*` schema/lattice/dossier modules plus
`DDF.Kernel.TreebankMorphologyBridge` and `DDF.Kernel.LxxQumranMorphologyBridge`. -/
def expectedStage1PhilologyModules : List Name :=
  [ `DDF.Kernel.PhilologySchema
  , `DDF.Kernel.PhilologyLattice
  , `DDF.Kernel.PhilologyChristologyAndGround
  , `DDF.Kernel.PhilologyEcclesiologyCreationAndEthics
  , `DDF.Kernel.PhilologyFinalityAndSuffering
  , `DDF.Kernel.PhilologyHardTextsAndQumran
  , `DDF.Kernel.PhilologyPersonhoodLawAndWitness
  , `DDF.Kernel.PhilologySoteriologyAndCovenant
  , `DDF.Kernel.PhilologyEdenAndWilderness
  , `DDF.Philology.PhilologyAgencyAndGrace
  , `DDF.Kernel.TreebankMorphologyBridge
  , `DDF.Kernel.LxxQumranMorphologyBridge
  ]

/-- True iff `modName` is one of the 12 exact Stage 1 philology and raw-corpus
morphology bridge modules (`expectedStage1PhilologyModules`). -/
def isStage1PhilologyModule (modName : Name) : Bool :=
  expectedStage1PhilologyModules.contains modName

/-- Stage 1 anti-circularity module policy:
- Any project-owned `DDF` / `DDF.*` module is allowed ONLY iff it belongs to
  `expectedStage1PhilologyModules` (the 12 exact Stage 1 modules) or the raw
  primary-source registry namespace `DDF.Sources.*`. Every other `DDF.*` layer
  (including `DDF.Theology*`, `DDF.Hinges*`, `DDF.Rivals*`, `DDF.UnifiedReality*`,
  `DDF.Reality*`, `DDF.Metaphysics*`, `DDF.ChristologyAndGrace*`,
  `DDF.CovenantAndCanon*`, `DDF.IdentityAndFinality*`, `DDF.SufferingAndHiddenness*`,
  `DDF.WholeAccount*`, `DDF.Kernel.LogicEngine`, `DDF.Kernel.Hinge*`,
  `DDF.Kernel.PhilologicalTightening`, `DDF.Kernel.ReadingBridge`, etc.) is
  unconditionally forbidden.
- External non-`DDF` library and toolchain modules (not rooted at `DDF`, such as
  `Init`, `Std`, `Lean`, `Mathlib`, `Batteries`, `Aesop`, `Qq`, etc.) are permitted
  as external dependencies; `auditKernelHygieneAndIsolation` expands their imports
  across the entire compiled import graph (failing closed on missing module indices)
  to verify that no external dependency transitively imports any forbidden
  (non-Stage-1, non-`DDF.Sources.*`) `DDF.*` module. -/
def isAllowedStage1Module (modName : Name) : Bool :=
  if isOwnedDDFModule modName then
    isStage1PhilologyModule modName ||
    match modName.components with
    | `DDF :: `Sources :: _ => true
    | _ => false
  else
    true

/-- True when `modName` is forbidden for Stage 1 philology modules
(`!isAllowedStage1Module modName`). -/
def isForbiddenStage1Import (modName : Name) : Bool :=
  !isAllowedStage1Module modName

/-- Result of kernel-level hygiene and Stage 1 isolation checks across all owned
`DDF` modules in a compiled `Environment`. -/
structure KernelHygieneReport where
  /-- Owned modules checked for kernel hygiene. -/
  modulesChecked : Nat := 0
  /-- Count of Stage 1 philology and raw-morphology modules verified for anti-circular isolation. -/
  stage1PhilologyModulesChecked : Nat := 0
  /-- Exact Stage 1 modules from `expectedStage1PhilologyModules` observed and checked in `env`. -/
  stage1ModulesChecked : Array Name := #[]
  /-- Any `import all`, `@[csimp]`, `unsafe`, non-meta `.opaqueInfo`, `@[extern]`,
  `@[implemented_by]`, `init`, or Trojan Unicode identifier violations. -/
  hygieneViolations : Array String := #[]
  /-- Any Stage 1 philology module importing or transitively referencing any module
  or constant outside the Stage 1 isolation policy, any truncated/incomplete walk,
  or (when `requireFullStage1Roster = true`) any missing expected Stage 1 module. -/
  stage1IsolationViolations : Array String := #[]
  deriving Repr, Inhabited

/-- Modules explicitly authorized to register custom command elaborator `init`
hooks (such as `#ddf_check_nonvacuous`, `#ddf_witness`, `#ddf_witness_premises`,
`#ddf_audit_axioms`, and `#ddf_audit_frontier_module`). All mathematical and
kernel-registry modules are strictly forbidden from using `init` hooks. -/
def isElaboratorInfraModule (modName : Name) : Bool :=
  modName == `DDF.Meta.KernelHygieneAndVacuityAudit

/-- Meta-auditor modules authorized to contain internal `partial def` kernel-inspection
helpers (which Lean compiles as `.opaqueInfo`). All mathematical, theological, source,
kernel, and frontier modules are strictly forbidden from declaring `opaque` or
`partial def` constants. -/
def isAuditMetaOpaqueModule (modName : Name) : Bool :=
  modName == `DDF.Meta.KernelHygieneAndVacuityAudit ||
  modName == `DDF.Meta.TarjanAxiomAudit

/-- Determine whether constant `c` is owned by a `DDF` / `DDF.*` module by inspecting
its kernel-certified owning module via `privEnv.getModuleIdxFor?` directly (never
relying on declaration namespace prefixes that could be spoofed). Fails closed
(`true`) if a module index is out of bounds. -/
private def isOwnedConstByModule (privEnv : Environment) (modNames : Array Name)
    (c : Name) : Bool :=
  match privEnv.getModuleIdxFor? c with
  | some cModIdx =>
    if h : cModIdx.toNat < modNames.size then
      isOwnedDDFModule modNames[cModIdx.toNat]
    else
      true
  | none =>
    isOwnedDDFConst c

/-- Scan every imported owned `DDF` module in `env` for kernel-level hygiene
(`import all`, `@[csimp]`, `unsafe`, forbidden `.opaqueInfo`, `@[extern]`,
`@[implemented_by]`, `init`, Trojan Unicode characters in module/declaration names)
and verify Stage 1 philology isolation across:
1. The COMPLETE transitive compiled import graph (expanding BOTH owned `DDF.*` and
   external non-`DDF` modules via `modNameToIdx`, failing closed if any imported
   module index is missing or traversal does not drain), ensuring zero forbidden
   `DDF.*` modules are reachable through any direct or external chain.
2. A fail-closed transitive constant-level isolation walk that determines constant
   ownership directly via `privEnv.getModuleIdxFor?` (without trusting namespace
   prefixes), emits an explicit violation if the step budget ever runs out with
   unexamined work remaining, and NEVER caches unfinished walks in `safeStage1Consts`.
3. Exact 12-module roster verification against `expectedStage1PhilologyModules`
   when `requireFullStage1Roster = true`. -/
def auditKernelHygieneAndIsolation (env : Environment)
    (requireFullStage1Roster : Bool := false) : KernelHygieneReport := Id.run do
  let privEnv := env.setExporting false
  let modNames := privEnv.header.moduleNames
  let modData := privEnv.header.moduleData
  let mut modNameToIdx : Std.HashMap Name Nat := {}
  for i in [:modNames.size] do
    modNameToIdx := modNameToIdx.insert modNames[i]! i
  let stage1ConstPolicy : KernelGraphPolicy := {
    pruneProofBodies := false
    theoremValuesOnly := false
    includeTypes := true
    followConst := fun _ => true
  }
  let mut safeStage1Mods : Std.HashSet Name := {}
  let mut safeStage1Consts : Std.HashSet Name := {}
  let mut report : KernelHygieneReport := {}
  for i in [:modNames.size] do
    let modName := modNames[i]!
    if isOwnedDDFModule modName then
      report := { report with modulesChecked := report.modulesChecked + 1 }
      if hasTrojanUnicode modName.toString then
        report := { report with
          hygieneViolations := report.hygieneViolations.push
            s!"[{modName}] forbidden Trojan Unicode (bidi/zero-width) character in module name" }
      let md := modData[i]!
      let modIdx : ModuleIdx := i
      if md.imports.any (·.importAll) then
        report := { report with
          hygieneViolations := report.hygieneViolations.push s!"[{modName}] `import all` is forbidden" }
      if !(Compiler.CSimp.ext.ext.getModuleEntries privEnv modIdx).isEmpty then
        report := { report with
          hygieneViolations := report.hygieneViolations.push s!"[{modName}] `@[csimp]` is forbidden" }
      for name in md.constNames do
        if hasTrojanUnicode name.toString then
          report := { report with
            hygieneViolations := report.hygieneViolations.push
              s!"[{modName}] {name}: forbidden Trojan Unicode (bidi/zero-width) character in declaration name" }
        if let some ci := privEnv.checked.get.find? name then
          if ci.isUnsafe && !isCompilerCtorIdxImpl privEnv modIdx name then
            report := { report with
              hygieneViolations := report.hygieneViolations.push s!"[{modName}] {name}: `unsafe` declaration" }
          if let .opaqueInfo _ := ci then
            if !isAuditMetaOpaqueModule modName then
              report := { report with
                hygieneViolations := report.hygieneViolations.push
                  s!"[{modName}] {name}: `opaque` / `partial def` declaration is forbidden" }
        if isExtern privEnv name then
          report := { report with
            hygieneViolations := report.hygieneViolations.push s!"[{modName}] {name}: `@[extern]` is forbidden" }
        if let some impl := Compiler.getImplementedBy? privEnv name then
          if !isCompilerCtorIdx privEnv modIdx name impl then
            report := { report with
              hygieneViolations := report.hygieneViolations.push s!"[{modName}] {name}: `@[implemented_by]` is forbidden" }
        if !isElaboratorInfraModule modName &&
            (hasInitAttr privEnv name || isIOUnitInitFn privEnv name ||
              (getInitFnNameFor? privEnv name).isSome) then
          report := { report with
            hygieneViolations := report.hygieneViolations.push s!"[{modName}] {name}: `initialize`/`@[init]` is forbidden" }
      if isStage1PhilologyModule modName then
        report := { report with
          stage1PhilologyModulesChecked := report.stage1PhilologyModulesChecked + 1
          stage1ModulesChecked := report.stage1ModulesChecked.push modName }
        -- 1. Complete transitive module-import isolation walk across ALL reachable modules
        --    (both owned `DDF.*` and external non-`DDF` packages), failing closed if any
        --    imported module is missing from `modNameToIdx`.
        let mut seenMods : Std.HashSet Name := {}
        let mut modStack : Array Name := md.imports.map (·.module)
        let mut modViolation := false
        while !modStack.isEmpty do
          let m := modStack.back!
          modStack := modStack.pop
          if seenMods.contains m || safeStage1Mods.contains m then
            continue
          seenMods := seenMods.insert m
          if isForbiddenStage1Import m then
            modViolation := true
            report := { report with
              stage1IsolationViolations := report.stage1IsolationViolations.push
                s!"[{modName}] transitively imports forbidden DDF module {m}" }
          else
            match modNameToIdx[m]? with
            | some idx =>
              for nextImp in modData[idx]!.imports do
                if !seenMods.contains nextImp.module && !safeStage1Mods.contains nextImp.module then
                  modStack := modStack.push nextImp.module
            | none =>
              modViolation := true
              report := { report with
                stage1IsolationViolations := report.stage1IsolationViolations.push
                  s!"[{modName}] transitively imports module {m} missing from compiled module header index" }
        if !modViolation && modStack.isEmpty then
          for m in seenMods do
            safeStage1Mods := safeStage1Mods.insert m
        -- 2. Fail-closed transitive constant-level isolation walk using kernel-certified
        --    owning modules (`getModuleIdxFor?`) directly without namespace pre-filtering.
        let mut seenConsts : Std.HashSet Name := {}
        let mut constStack : Array Name := md.constNames
        let mut constViolation := false
        let mut fuel := stage1ConstPolicy.maxSteps
        while !constStack.isEmpty && fuel > 0 do
          fuel := fuel - 1
          let c := constStack.back!
          constStack := constStack.pop
          if seenConsts.contains c || safeStage1Consts.contains c then
            continue
          seenConsts := seenConsts.insert c
          let ownerCheck : Option (Option Name) :=
            match privEnv.getModuleIdxFor? c with
            | some cModIdx =>
              if h : cModIdx.toNat < modNames.size then
                let cMod := modNames[cModIdx.toNat]
                some (if isForbiddenStage1Import cMod then some cMod else none)
              else none
            | none => none
          match ownerCheck with
          | some (some badMod) =>
            constViolation := true
            report := { report with
              stage1IsolationViolations := report.stage1IsolationViolations.push
                s!"[{modName}] transitively references constant {c} from forbidden DDF module {badMod}" }
          | some none =>
            for next in stage1ConstPolicy.directNeighbors privEnv c do
              if !seenConsts.contains next && !safeStage1Consts.contains next then
                if isOwnedConstByModule privEnv modNames next then
                  constStack := constStack.push next
          | none =>
            if isForbiddenStage1Import (privateToUserName c) then
              constViolation := true
              report := { report with
                stage1IsolationViolations := report.stage1IsolationViolations.push
                  s!"[{modName}] transitively references unindexed forbidden constant {c}" }
            else
              for next in stage1ConstPolicy.directNeighbors privEnv c do
                if !seenConsts.contains next && !safeStage1Consts.contains next then
                  if isOwnedConstByModule privEnv modNames next then
                    constStack := constStack.push next
        if !constStack.isEmpty then
          constViolation := true
          report := { report with
            stage1IsolationViolations := report.stage1IsolationViolations.push
              s!"[{modName}] constant-isolation walk exhausted step budget ({stage1ConstPolicy.maxSteps}) with {constStack.size} constant(s) unexamined" }
        if !constViolation && constStack.isEmpty then
          for c in seenConsts do
            safeStage1Consts := safeStage1Consts.insert c
  if requireFullStage1Roster then
    for expectedMod in expectedStage1PhilologyModules do
      if !report.stage1ModulesChecked.contains expectedMod then
        report := { report with
          stage1IsolationViolations := report.stage1IsolationViolations.push
            s!"[Stage 1 Roster] Missing expected Stage 1 module `{expectedMod}` from audited environment" }
  return report

/-! ## Unified Frontier Module Audit Engine and Zero-`unsafe` Macros -/

/-- Decoupled transfer descriptor consumed by `auditFrontierModule` so
`KernelHygieneAndVacuityAudit` imports only `Lean` without depending on
`DDF.Reality.TypedBridgeConstitution`. -/
structure AuditTransfer where
  bridgeId : String
  sourceLawName : Name
  targetConsequenceName : Name
  kindTag : String := ""
  sourceNodeTag : String := ""
  targetNodeTag : String := ""
  deriving Repr, Inhabited, BEq

/-- Typeclass projecting domain transfer records (such as `ConstraintTransfer`)
into `AuditTransfer` without introducing circular imports or `unsafe` reflection. -/
class ToAuditTransfer (α : Type) where
  toAuditTransfer : α → AuditTransfer

instance : ToAuditTransfer AuditTransfer where
  toAuditTransfer := id

/-- Convert any list of `ToAuditTransfer` records into `List AuditTransfer`. -/
def AuditTransfer.ofList {α : Type} [ToAuditTransfer α] (xs : List α) : List AuditTransfer :=
  xs.map ToAuditTransfer.toAuditTransfer

/-- Strict pruned `.thmInfo`-only proof-body reachability mode for transfer audits. -/
inductive ReachabilityMode where
  /-- Direct 1-hop presence of `source` inside `(pruneDeadLetsAndElims env target.value)`. -/
  | directPruned
  /-- Transitive pruned `.thmInfo`-only reachability across local theorems. -/
  | transitiveLocalThmPruned
  /-- Transitive pruned `.thmInfo`-only reachability across all `DDF.*` theorems. -/
  | transitiveDdfThmPruned
  deriving DecidableEq, Repr, Inhabited

/-- Configuration record for `auditFrontierModule` and `#ddf_audit_frontier_module`. -/
structure ModuleAuditConfig where
  /-- Optional human-readable module label printed in the passing summary. -/
  label : String := ""
  /-- Optional master theorem verified to be a `.thmInfo` with `levelParams = []`. -/
  master : Option Name := none
  /-- Require `<master>_witness_nonvacuous` (or `masterWitness`) locally as `.thmInfo`. -/
  requireMasterWitness : Bool := false
  /-- Explicit master witness name (defaults to `<master>_witness_nonvacuous`). -/
  masterWitness : Option Name := none
  /-- Require every public local theorem (outside `master`, witness, and `masterCoverExempt`)
  to appear in the pruned proof body of `master`. -/
  requireMasterCoversPublic : Bool := false
  /-- Public theorems exempted from `requireMasterCoversPublic`. -/
  masterCoverExempt : List Name := []
  /-- Audit every public local `.thmInfo` (including sub-namespaces, via
  `!isPrivateName && !n.isInternalDetail`) with `checkNonVacuousDecl`. -/
  auditNonVacuous : Bool := true
  /-- Also audit `private` local `.thmInfo` lemmas with `checkNonVacuousDecl`. -/
  auditPrivateTheorems : Bool := false
  /-- Local theorems exempted from `checkNonVacuousDecl` (empty by default). -/
  nonVacuousExempt : List Name := []
  /-- Audit every local structure in the module for zero unconstrained `Prop` fields. -/
  checkAllLocalStructures : Bool := true
  /-- Optional list of local structures whose field projections must all appear
  in at least one pruned local theorem proof body. -/
  checkStructureFieldsLive : List Name := []
  /-- Cataloged transfers to verify via pruned `.thmInfo`-only reachability. -/
  transfers : List AuditTransfer := []
  /-- Additional `(sourceLaw, targetConsequence)` theorem couplings to verify. -/
  extraCouplings : List (Name × Name) := []
  /-- Pruned `.thmInfo`-only reachability mode for `transfers` and `extraCouplings`. -/
  reachabilityMode : ReachabilityMode := .directPruned
  /-- Required prefix for every `AuditTransfer.bridgeId` (empty disables prefix check). -/
  bridgeIdPrefix : String := ""
  /-- Require every transfer source to be an imported `DDF.*` theorem. -/
  requireImportedSources : Bool := true
  /-- Require every transfer target to be a local theorem. -/
  requireLocalTargets : Bool := true
  /-- Require every transfer to target a distinct consequence theorem. -/
  requireUniqueTargets : Bool := false
  /-- Require every transfer `(source, target)` pair to be distinct. -/
  requireUniquePairs : Bool := true
  /-- Require all four transfer kind tags (`forbids`, `prices`, `shapes`, `leavesOpen`). -/
  requireAllFourKinds : Bool := false
  /-- Optional exact count assertion on `transfers`. -/
  expectedTransferCount : Option Nat := none
  /-- Optional exact count assertion on audited public local theorems. -/
  expectedPublicTheoremCount : Option Nat := none
  /-- Optional exact count assertion on audited local structures. -/
  expectedStructureCount : Option Nat := none
  deriving Repr, Inhabited

/-- Append domain transfers (via `ToAuditTransfer`) to a `ModuleAuditConfig`. -/
def ModuleAuditConfig.withTransfers {α : Type} [ToAuditTransfer α]
    (cfg : ModuleAuditConfig) (ts : List α) : ModuleAuditConfig :=
  { cfg with transfers := cfg.transfers ++ AuditTransfer.ofList ts }

/-- Memoized cache state for pruned `.thmInfo`-only reachability across all
transfers and extra couplings in a module. -/
private structure PrunedReachCache where
  directPruned : Std.HashMap Name (Array Name) := {}
  reachSets : Std.HashMap Name (Std.HashSet Name) := {}

/-- Return memoized pruned proof-body constants for `.thmInfo` constant `c`. -/
private def prunedThmBodyConstsCached (env : Environment) (c : Name) :
    StateM PrunedReachCache (Array Name) := do
  if let some hit := (← get).directPruned[c]? then
    return hit
  let consts := match env.find? c with
    | some (.thmInfo v) => (pruneDeadLetsAndElims env v.value).getUsedConstants
    | _ => #[]
  modify fun st => { st with directPruned := st.directPruned.insert c consts }
  return consts

/-- Compute and memoize the pruned `.thmInfo`-only reachable constant set for
`target` under `mode`. -/
private def reachPrunedThmCached (env : Environment) (mode : ReachabilityMode)
    (localNames : Std.HashSet Name) (target : Name) :
    StateM PrunedReachCache (Std.HashSet Name) := do
  if let some hit := (← get).reachSets[target]? then
    return hit
  let mut reached : Std.HashSet Name := {}
  match mode with
  | .directPruned =>
    let direct ← prunedThmBodyConstsCached env target
    for n in direct do
      reached := reached.insert n
  | .transitiveLocalThmPruned | .transitiveDdfThmPruned =>
    let follow (n : Name) : Bool :=
      match mode with
      | .transitiveLocalThmPruned => localNames.contains n
      | .transitiveDdfThmPruned => isOwnedDDFConst n
      | .directPruned => false
    let mut expanded : Std.HashSet Name := {}
    let mut stack : Array Name := #[target]
    let mut fuel : Nat := 400000
    while !stack.isEmpty && fuel > 0 do
      fuel := fuel - 1
      let cur := stack.back!
      stack := stack.pop
      if !expanded.contains cur then
        expanded := expanded.insert cur
        let nexts ← prunedThmBodyConstsCached env cur
        for n in nexts do
          reached := reached.insert n
          if follow n && !expanded.contains n then
            if let some (.thmInfo _) := env.find? n then
              stack := stack.push n
  modify fun st => { st with reachSets := st.reachSets.insert target reached }
  return reached

/-- Audit every local declaration's kernel hygiene and transitive axiom/opaque
closure:
1. Fails immediately if any preceding declaration logged an error (`MonadLog.hasErrors`).
2. Rejects local `.axiomInfo`, local `.opaqueInfo`, Trojan Unicode identifiers,
   `@[extern]`, non-compiler `unsafe`, and non-compiler `@[implemented_by]`
   (with Lean 4.36's `T.ctorIdx._impl` / `T.ctorIdx` exemption).
3. Performs a single-pass kernel closure walk over `env.checked.get` verifying
   that all foundational assumptions remain strictly inside
   `[propext, Classical.choice, Quot.sound]`.
Returns `(localDeclCount, usedFoundationalAxioms)`. -/
def auditLocalAxiomsAndOpaques : CommandElabM (Nat × Array Name) := do
  if ← MonadLog.hasErrors then
    throwError "[DDF Audit Gate] A preceding declaration failed; aborting audit."
  let env := (← getEnv).setExporting false
  let localDecls := env.constants.map₂.toList
  let localNames : Std.HashSet Name := .ofList (localDecls.map Prod.fst)
  let mut pending : Array Name := #[]
  for (name, ci) in localDecls do
    if hasTrojanUnicode name.toString then
      throwError "[DDF Audit Gate] Forbidden Trojan Unicode character in local declaration `{name}`."
    if isExtern env name then
      throwError "[DDF Audit Gate] Forbidden `@[extern]` on local declaration `{name}`."
    if let some impl := Compiler.getImplementedBy? env name then
      if !isCurrentCompilerCtorIdx env localNames name impl then
        throwError "[DDF Audit Gate] Forbidden `@[implemented_by {impl}]` on local declaration `{name}`."
    if ci.isUnsafe && !isCurrentCompilerCtorIdxImpl env localNames name then
      throwError "[DDF Audit Gate] Forbidden `unsafe` local declaration `{name}`."
    match ci with
    | .axiomInfo _ =>
      throwError "[DDF Audit Gate] Forbidden local `axiom` declaration `{name}`."
    | .opaqueInfo _ =>
      throwError "[DDF Audit Gate] Forbidden local `opaque` declaration `{name}`."
    | _ =>
      if !isCurrentCompilerCtorIdxImpl env localNames name then
        pending := pending.push name
  let mut visited : Std.HashSet Name := {}
  let mut usedAxioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if visited.contains name then continue
    visited := visited.insert name
    let some info := env.checked.get.find? name
      | throwError "[DDF Audit Gate] Missing kernel declaration `{name}` in checked environment."
    match info with
    | .thmInfo _ | .defnInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ =>
      pure ()
    | .opaqueInfo _ =>
      if localNames.contains name then
        throwError "[DDF Audit Gate] Forbidden local `opaque` declaration `{name}`."
    | .axiomInfo _ =>
      if !allowedFoundationalAxioms.contains name || forbiddenAxioms.contains name then
        throwError "[DDF Audit Gate] Disallowed foundational assumption `{name}` in kernel closure."
      usedAxioms := usedAxioms.insert name
    for next in info.getUsedConstantsAsSet do
      if !visited.contains next then
        pending := pending.push next
  let axiomList := allowedFoundationalAxioms.toArray.filter usedAxioms.contains
  return (localDecls.length, axiomList)

/-- Unified compile-time frontier module auditor fixing all eight structural
audit defects (`MonadLog.hasErrors`, local `.opaqueInfo` rejection, sub-namespace
public theorem coverage via `!isPrivateName && !n.isInternalDetail`, all local
structures inspected, memoized pruned `.thmInfo`-only transfer reachability,
`isCurrentCompilerCtorIdxImpl` exemption, `levelParams = []` master check, and
single-pass non-vacuity sweep). -/
def auditFrontierModule (cfg : ModuleAuditConfig) : CommandElabM Unit := do
  let (localCount, usedAxioms) ← auditLocalAxiomsAndOpaques
  let env := (← getEnv).setExporting false
  let localDecls := env.constants.map₂.toList
  let localNames : Std.HashSet Name := .ofList (localDecls.map Prod.fst)
  -- 1. Master theorem, universe-monomorphism (`levelParams = []`), witness, and coverage.
  let mut masterUses : Std.HashSet Name := {}
  let mut resolvedWitness : Option Name := cfg.masterWitness
  if let some masterName := cfg.master then
    let some (.thmInfo masterInfo) := env.find? masterName
      | throwError "[DDF Frontier Audit] Missing master theorem `{masterName}`."
    unless masterInfo.levelParams.isEmpty do
      throwError "[DDF Frontier Audit] Master theorem `{masterName}` has non-empty levelParams: {masterInfo.levelParams}."
    if cfg.requireMasterWitness then
      let wName := cfg.masterWitness.getD (masterName.appendAfter "_witness_nonvacuous")
      resolvedWitness := some wName
      unless localNames.contains wName do
        throwError "[DDF Frontier Audit] Missing local master witness `{wName}`."
      let some (.thmInfo _) := env.find? wName
        | throwError "[DDF Frontier Audit] Master witness `{wName}` is not a theorem."
    if cfg.requireMasterCoversPublic then
      for c in (pruneDeadLetsAndElims env masterInfo.value).getUsedConstants do
        masterUses := masterUses.insert c
  -- 2. All local structures (zero unconstrained `Prop` fields) + sub-namespace-safe
  --    public (and optionally private) non-vacuity sweep.
  let mut pubThmCount : Nat := 0
  let mut privThmCount : Nat := 0
  let mut structCount : Nat := 0
  let mut usedInLocalPruned : Std.HashSet Name := {}
  let needFieldLiveness := !cfg.checkStructureFieldsLive.isEmpty
  for (name, ci) in localDecls do
    if cfg.checkAllLocalStructures && (getStructureInfo? env name).isSome then
      let bad ← liftTermElabM (findUnconstrainedPropFields name)
      unless bad.isEmpty do
        throwError "[DDF Frontier Audit] Unconstrained Prop field(s) {bad} on structure `{name}`."
      structCount := structCount + 1
    if let .thmInfo thm := ci then
      if needFieldLiveness then
        for c in (pruneDeadLetsAndElims env thm.value).getUsedConstants do
          usedInLocalPruned := usedInLocalPruned.insert c
      let isPriv := isPrivateName name
      let isInt := name.isInternalDetail
      if !isPriv && !isInt then
        if cfg.auditNonVacuous && !cfg.nonVacuousExempt.contains name then
          checkNonVacuousDecl name
        if cfg.requireMasterCoversPublic then
          let isMaster := cfg.master == some name
          let isWit := resolvedWitness == some name
          if !isMaster && !isWit && !cfg.masterCoverExempt.contains name then
            unless masterUses.contains name do
              throwError "[DDF Frontier Audit] Master theorem omits public theorem `{name}`."
        pubThmCount := pubThmCount + 1
      else if isPriv && !(privateToUserName name).isInternalDetail && cfg.auditPrivateTheorems &&
          !cfg.nonVacuousExempt.contains name &&
          !cfg.nonVacuousExempt.contains (privateToUserName name) then
        checkNonVacuousDecl name
        privThmCount := privThmCount + 1
  if needFieldLiveness then
    for st in cfg.checkStructureFieldsLive do
      let some sinfo := getStructureInfo? env st
        | throwError "[DDF Frontier Audit] Missing structure `{st}` for field-liveness check."
      for f in sinfo.fieldInfo do
        unless usedInLocalPruned.contains f.projFn do
          throwError "[DDF Frontier Audit] Unused structure field projection `{f.projFn}`."
  -- 3. Memoized pruned `.thmInfo`-only transfer and extra-coupling reachability gate.
  let mut cache : PrunedReachCache := {}
  let mut seenIds : Std.HashSet String := {}
  let mut seenTargets : Std.HashSet Name := {}
  let mut seenPairs : Std.HashSet (Name × Name) := {}
  let mut seenKinds : Std.HashSet String := {}
  let mut failures : Array String := #[]
  for tr in cfg.transfers do
    let src := tr.sourceLawName
    let tgt := tr.targetConsequenceName
    if !cfg.bridgeIdPrefix.isEmpty && !tr.bridgeId.startsWith cfg.bridgeIdPrefix then
      failures := failures.push s!"{tr.bridgeId}: missing prefix `{cfg.bridgeIdPrefix}`"
      continue
    if seenIds.contains tr.bridgeId then
      failures := failures.push s!"{tr.bridgeId}: duplicate bridgeId"
      continue
    if src == tgt then
      failures := failures.push s!"{tr.bridgeId}: self-referential law=result ({src})"
      continue
    if !isOwnedDDFConst src || !isOwnedDDFConst tgt then
      failures := failures.push s!"{tr.bridgeId}: endpoint outside DDF.* (law={src}, result={tgt})"
      continue
    if cfg.requireImportedSources && localNames.contains src then
      failures := failures.push s!"{tr.bridgeId}: source `{src}` must be imported rather than local"
      continue
    if cfg.requireLocalTargets && !localNames.contains tgt then
      failures := failures.push s!"{tr.bridgeId}: target `{tgt}` must be local"
      continue
    if cfg.requireUniqueTargets && seenTargets.contains tgt then
      failures := failures.push s!"{tr.bridgeId}: duplicate transfer target `{tgt}`"
      continue
    if cfg.requireUniquePairs && seenPairs.contains (src, tgt) then
      failures := failures.push s!"{tr.bridgeId}: duplicate transfer pair ({src}, {tgt})"
      continue
    match env.find? src, env.find? tgt with
    | some (.thmInfo _), some (.thmInfo _) =>
      let (reachSet, nextCache) := (reachPrunedThmCached env cfg.reachabilityMode localNames tgt).run cache
      cache := nextCache
      if !reachSet.contains src then
        failures := failures.push s!"{tr.bridgeId}: pruned proof body of `{tgt}` does not reach `{src}`"
      else
        seenIds := seenIds.insert tr.bridgeId
        seenTargets := seenTargets.insert tgt
        seenPairs := seenPairs.insert (src, tgt)
        if !tr.kindTag.isEmpty then
          seenKinds := seenKinds.insert tr.kindTag
    | some _, some _ =>
      failures := failures.push s!"{tr.bridgeId}: non-theorem endpoint (law={src}, result={tgt})"
    | _, _ =>
      failures := failures.push s!"{tr.bridgeId}: missing endpoint (law={src}, result={tgt})"
  for (src, tgt) in cfg.extraCouplings do
    if src == tgt || !isOwnedDDFConst src || !isOwnedDDFConst tgt then
      failures := failures.push s!"extra coupling ({src} -> {tgt}): invalid endpoints"
      continue
    if cfg.requireImportedSources && localNames.contains src then
      failures := failures.push s!"extra coupling ({src} -> {tgt}): source `{src}` must be imported"
      continue
    if cfg.requireLocalTargets && !localNames.contains tgt then
      failures := failures.push s!"extra coupling ({src} -> {tgt}): target `{tgt}` must be local"
      continue
    match env.find? src, env.find? tgt with
    | some (.thmInfo _), some (.thmInfo _) =>
      let (reachSet, nextCache) := (reachPrunedThmCached env cfg.reachabilityMode localNames tgt).run cache
      cache := nextCache
      if !reachSet.contains src then
        failures := failures.push s!"extra coupling: pruned proof body of `{tgt}` does not reach `{src}`"
    | _, _ =>
      failures := failures.push s!"extra coupling ({src} -> {tgt}): endpoints must be theorems"
  if !failures.isEmpty then
    throwError "[DDF Frontier Audit] Transfer proof-dependency gate failed ({failures.size} violation(s)):\n{String.intercalate "\n" failures.toList}"
  if cfg.requireAllFourKinds then
    for k in ["forbids", "prices", "shapes", "leavesOpen"] do
      unless seenKinds.contains k do
        throwError "[DDF Frontier Audit] Missing required transfer kind `{k}`."
  if let some n := cfg.expectedTransferCount then
    unless seenIds.size == n do
      throwError "[DDF Frontier Audit] Expected {n} verified transfers, got {seenIds.size}."
  if let some n := cfg.expectedPublicTheoremCount then
    unless pubThmCount == n do
      throwError "[DDF Frontier Audit] Expected {n} public local theorems, got {pubThmCount}."
  if let some n := cfg.expectedStructureCount then
    unless structCount == n do
      throwError "[DDF Frontier Audit] Expected {n} local structures, got {structCount}."
  let prefixTag := if cfg.label.isEmpty then "DDF Frontier Audit" else cfg.label
  logInfo m!"[{prefixTag}] PASSED: {localCount} local decls (axioms {usedAxioms}, 0 local opaques), {pubThmCount} public + {privThmCount} private non-vacuous theorems, {structCount} structures (0 unconstrained Prop fields), {seenIds.size} pruned transfers, {cfg.extraCouplings.length} extra couplings."

/-- Audit local declarations (zero arguments) or specific named declarations
(one or more identifiers) for standard foundational axioms only
(`[propext, Classical.choice, Quot.sound]`), zero local `opaque`/`axiom`, and
zero preceding elaboration errors. -/
elab "#ddf_audit_axioms" ids:ident* : command => do
  if ← MonadLog.hasErrors then
    throwError "[DDF Audit Gate] A preceding declaration failed; aborting `#ddf_audit_axioms`."
  if ids.isEmpty then
    let (localCount, usedAxioms) ← auditLocalAxiomsAndOpaques
    logInfo m!"[DDF Axiom Audit] PASSED: {localCount} local declarations within {usedAxioms} (0 local opaques/axioms)."
  else
    let env ← getEnv
    for id in ids do
      let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
      let _ ← verifyConstAxioms env declName
    logInfo m!"[DDF Axiom Audit] PASSED: {ids.size} specified declaration(s) within {allowedFoundationalAxioms}."

/-- Zero-`unsafe` compile-time frontier module audit macro expanding directly
into `run_cmd auditFrontierModule cfg`. -/
macro "#ddf_audit_frontier_module " cfg:term : command =>
  `(command| run_cmd DDF.Meta.KernelHygieneAndVacuityAudit.auditFrontierModule ($cfg))

/-! ### Self-tests verifying non-vacuity, dead-eliminator pruning, dependent
binders, strict witness linkage, and Trojan Unicode detection live -/

/-- Simple domain predicate for the module's non-vacuity self-test. -/
def strictGapBound (a b : Nat) : Prop := a + 1 ≤ b

/-- Secondary domain predicate for testing multi-predicate witness linkage. -/
private def strictUpperBound (a b : Nat) : Prop := a ≤ b + 1

/-- Sample theorem exercising `#ddf_check_nonvacuous`, `#ddf_witness`, and
`#ddf_witness_premises`. -/
theorem strictGapBound_trans {a b c : Nat}
    (hab : strictGapBound a b) (hbc : strictGapBound b c) :
    a + 2 ≤ c :=
  Nat.le_trans (Nat.add_le_add_right hab 1) hbc

/-- Sample witness demonstrating non-vacuous satisfiability of `strictGapBound_trans`. -/
theorem strictGapBound_trans_witness :
    strictGapBound 0 1 ∧ strictGapBound 1 2 ∧ 0 + 2 ≤ 2 :=
  ⟨Nat.le_refl 1, Nat.le_refl 2, Nat.le_refl 2⟩

/-- Negative self-test: destructures an unused `∃ n : Nat, n = n` hypothesis via
`Exists.elim`; `findUnusedExplicitPropHyps` must detect `hex` as unused. -/
private theorem deadExistsElim_sample (hex : ∃ n : Nat, n = n) (h : strictGapBound 0 1) :
    strictGapBound 0 1 :=
  Exists.elim hex (fun _ _ => h)

/-- Negative self-test: destructures an unused `∃ n : Nat, n = n` hypothesis via
`match`/`Exists.casesOn`; `findUnusedExplicitPropHyps` must detect `hex` as unused. -/
private theorem deadExistsMatch_sample (hex : ∃ n : Nat, n = n) (h : strictGapBound 0 1) :
    strictGapBound 0 1 := by
  cases hex with
  | intro _ _ => exact h

/-- Negative self-test: destructures an unused `Nonempty Nat` via `Nonempty.elim`;
`findUnusedExplicitPropHyps` must detect `hne` as unused. -/
private theorem deadNonemptyElim_sample (hne : Nonempty Nat) (h : strictGapBound 0 1) :
    strictGapBound 0 1 :=
  Nonempty.elim hne (fun _ => h)

/-- Negative self-test: destructures an unused conjunction via `And.casesOn`;
`findUnusedExplicitPropHyps` must detect `hand` as unused. -/
private theorem deadAndCases_sample (hand : strictGapBound 0 1 ∧ strictGapBound 1 2)
    (h : strictGapBound 2 3) : strictGapBound 2 3 :=
  And.casesOn hand (fun _ _ => h)

/-- Dependent-conclusion self-test: `h : 0 < n` is referenced in `Fin.mk 0 h` in
the conclusion while absent from the proof body (`rfl`), so the dependent-binder
guard must prevent a false positive. -/
private theorem dependentConclBinder_sample (n : Nat) (h : 0 < n) :
    (Fin.mk 0 h).val = 0 :=
  rfl

/-- Dependent-binder-type self-test: `h : 0 < n` is referenced in the subsequent
binder type `heq : (Fin.mk 0 h).val + 1 ≤ n` while absent from both the proof
body (`heq`) and conclusion (`1 ≤ n`). Must pass both `findUnusedExplicitPropHyps`
and full `checkNonVacuousDecl`. -/
private theorem dependentSigBinder_sample (n : Nat) (h : 0 < n)
    (heq : (Fin.mk 0 h).val + 1 ≤ n) : 1 ≤ n :=
  heq

/-- Two-predicate sample theorem for verifying strict all-premise domain linkage. -/
private theorem twoDomainPred_sample {a b : Nat}
    (h1 : strictGapBound a b) (h2 : strictUpperBound a b) :
    a + 1 ≤ b + 1 ∧ a ≤ b + 1 :=
  ⟨Nat.le_trans h1 (Nat.le_succ b), h2⟩

/-- Partial witness mentioning only `strictGapBound` and omitting `strictUpperBound`. -/
private theorem twoDomainPred_partial_witness : strictGapBound 0 1 :=
  Nat.le_refl 1

/-- Complete witness referencing both `strictGapBound` and `strictUpperBound`. -/
private theorem twoDomainPred_full_witness :
    strictGapBound 0 1 ∧ strictUpperBound 0 1 :=
  ⟨Nat.le_refl 1, Nat.zero_le 2⟩

-- Negative self-tests closing all 8 adversarial vacuity and witness bypasses.
private theorem exploit_unused_implicit_prop_sample {P : Prop} {_h : P} : 1 + 1 = 2 := rfl
private theorem exploit_unused_implicit_contra_sample {_h : (0 : Nat) = 1} : 1 + 1 = 2 := rfl
private theorem exploit_conj_true_sample : True ∧ True := ⟨trivial, trivial⟩
private theorem exploit_contra_arith_sample (h : (0 : Nat) = 1) : (2 : Nat) = 3 := by cases h
private theorem exploit_empty_type_sample (x : Empty) : (2 : Nat) = 3 := Empty.elim x
private theorem exploit_contra_hyps_sample (P : Prop) (h1 : P) (h2 : ¬P) : (2 : Nat) = 3 :=
  absurd h1 h2
private theorem exploit_tautology_imp_sample (P : Prop) (h : P) : P := h
private theorem exploit_cond_witness_sample : ((0 : Nat) = 1 → (1 : Nat) = 2) := fun h => by cases h
private theorem exploit_cond_pred_witness_sample :
    (strictGapBound 1 0 → (1 : Nat) = 2) := fun h => by
  unfold strictGapBound at h
  omega
private abbrev FakeImpAlias : Prop := (0 : Nat) = 1 → (1 : Nat) = 2
private theorem exploit_alias_cond_witness_sample : FakeImpAlias := fun h => by cases h
private abbrev FakeUnusedAlias : Prop := ∀ {_h : (0 : Nat) = 1}, 1 + 1 = 2
private theorem exploit_alias_unused_sample : FakeUnusedAlias := rfl
private def AliasNotP (P : Prop) : Prop := ¬ P
private theorem exploit_alias_contra_pair_sample (P : Prop) (h1 : P) (h2 : AliasNotP P) :
    (2 : Nat) = 3 := absurd h1 h2
private def AliasP (P : Prop) : Prop := P
private theorem exploit_alias_id_taut_sample (P : Prop) (h : AliasP P) : P := h

run_cmd do
  checkNonVacuousDecl ``strictGapBound_trans
  checkNonVacuousDecl ``strictGapBound_trans_witness
  checkNonVacuousDecl ``dependentSigBinder_sample
  -- 0. All vacuous/tautological exploits (including transparent aliases) MUST be rejected.
  for badDecl in #[
      ``exploit_unused_implicit_prop_sample,
      ``exploit_unused_implicit_contra_sample,
      ``exploit_conj_true_sample,
      ``exploit_contra_arith_sample,
      ``exploit_empty_type_sample,
      ``exploit_contra_hyps_sample,
      ``exploit_tautology_imp_sample,
      ``exploit_alias_unused_sample,
      ``exploit_alias_contra_pair_sample,
      ``exploit_alias_id_taut_sample] do
    let rejected ←
      try
        checkNonVacuousDecl badDecl
        pure false
      catch _ =>
        pure true
    if !rejected then
      throwError "self-test failed: vacuous/tautological exploit `{badDecl}` was not rejected"
  liftTermElabM do
    let env ← getEnv
    -- 0b. Conditional witness bypasses (including abbrev-wrapped and fuel=0 fail-closed) MUST be rejected.
    for badWit in #[
        ``exploit_cond_witness_sample,
        ``exploit_cond_pred_witness_sample,
        ``exploit_alias_cond_witness_sample] do
      let some wi := env.find? badWit
        | throwError "self-test missing `{badWit}`"
      let rejected ←
        try
          checkWitnessUnconditionalCore ``strictGapBound_trans badWit 64 wi.type #[] true
          pure false
        catch _ =>
          pure true
      if !rejected then
        throwError "self-test failed: conditional witness exploit `{badWit}` was not rejected"
    -- 0b'. Fuel exhaustion in BOTH witness check and conjunction check MUST fail closed.
    let some okWitInfo := env.find? ``strictGapBound_trans_witness
      | throwError "self-test missing `strictGapBound_trans_witness`"
    let witFuelRejected ←
      try
        checkWitnessUnconditionalCore ``strictGapBound_trans ``strictGapBound_trans_witness
          0 okWitInfo.type #[] true
        pure false
      catch _ =>
        pure true
    if !witFuelRejected then
      throwError "self-test failed: `checkWitnessUnconditionalCore` did not fail closed at fuel=0"
    let conjFuelRejected ←
      try
        checkNoTrivialTrueConjunct "SelfTest" "conj" 0 okWitInfo.type
        pure false
      catch _ =>
        pure true
    if !conjFuelRejected then
      throwError "self-test failed: `checkNoTrivialTrueConjunct` did not fail closed at fuel=0"
    -- 0c. Exact 12-module Stage 1 roster and Stage 1 isolation policy checks.
    if expectedStage1PhilologyModules.length != 12 then
      throwError "self-test failed: expected 12 Stage 1 modules, got {expectedStage1PhilologyModules.length}"
    for s1Mod in expectedStage1PhilologyModules do
      if !isStage1PhilologyModule s1Mod || isForbiddenStage1Import s1Mod then
        throwError "self-test failed: Stage 1 module `{s1Mod}` misclassified"
    if isStage1PhilologyModule `DDF.Kernel.PhilologyBogusInjected then
      throwError "self-test failed: unknown `Philology*` module was accepted by exact roster check"
    for allowedMod in #[`Init, `Std, `Lean.Data.Name, `Mathlib.Data.Rat.Defs, `Batteries,
        `Aesop, `Qq, `DDF.Sources.Schema, `DDF.Sources.Empirical] do
      if isForbiddenStage1Import allowedMod then
        throwError "self-test failed: allowed Stage 1 import `{allowedMod}` was forbidden"
    for forbiddenMod in #[
        `DDF.Theology.Example,
        `DDF.Hinges.Example,
        `DDF.Rivals.Example,
        `DDF.UnifiedReality.Example,
        `DDF.Reality.GroundAndContingency,
        `DDF.Metaphysics,
        `DDF.ChristologyAndGrace,
        `DDF.CovenantAndCanon,
        `DDF.IdentityAndFinality,
        `DDF.SufferingAndHiddenness,
        `DDF.WholeAccount,
        `DDF.Kernel.LogicEngine,
        `DDF.Kernel.HingeClosureFoundations,
        `DDF.Kernel.PhilologicalTightening,
        `DDF.Kernel.PhilologyBogusInjected] do
      if !isForbiddenStage1Import forbiddenMod then
        throwError "self-test failed: downstream module `{forbiddenMod}` escaped Stage 1 isolation"
    -- Verify `requireFullStage1Roster := true` flags missing expected modules on minimal env.
    let partialRep := auditKernelHygieneAndIsolation env (requireFullStage1Roster := true)
    if partialRep.stage1IsolationViolations.size != 12 then
      throwError "self-test failed: expected 12 missing-roster violations in minimal env, got {partialRep.stage1IsolationViolations.size}"
    -- 1. Dead `Exists.elim`, `cases`/`Exists.casesOn`, and `Nonempty.elim` MUST be caught.
    let some exInfo := env.find? ``deadExistsElim_sample
      | throwError "self-test missing `deadExistsElim_sample`"
    let exUnused ← findUnusedExplicitPropHyps exInfo
    if exUnused.size != 1 then
      throwError "self-test failed: expected 1 unused hyp for dead `Exists.elim`, got {exUnused.size}"
    let some exMatchInfo := env.find? ``deadExistsMatch_sample
      | throwError "self-test missing `deadExistsMatch_sample`"
    let exMatchUnused ← findUnusedExplicitPropHyps exMatchInfo
    if exMatchUnused.size != 1 then
      throwError "self-test failed: expected 1 unused hyp for dead `cases hex`, got {exMatchUnused.size}"
    let some neInfo := env.find? ``deadNonemptyElim_sample
      | throwError "self-test missing `deadNonemptyElim_sample`"
    let neUnused ← findUnusedExplicitPropHyps neInfo
    if neUnused.size != 1 then
      throwError "self-test failed: expected 1 unused hyp for dead `Nonempty.elim`, got {neUnused.size}"
    -- 2. Dead `And.casesOn` MUST be caught.
    let some andInfo := env.find? ``deadAndCases_sample
      | throwError "self-test missing `deadAndCases_sample`"
    let andUnused ← findUnusedExplicitPropHyps andInfo
    if andUnused.size != 1 then
      throwError "self-test failed: expected 1 unused hyp for dead `And.casesOn`, got {andUnused.size}"
    -- 3. Dependent conclusion binder MUST NOT false-positive.
    let some depConclInfo := env.find? ``dependentConclBinder_sample
      | throwError "self-test missing `dependentConclBinder_sample`"
    let depConclUnused ← findUnusedExplicitPropHyps depConclInfo
    if !depConclUnused.isEmpty then
      throwError "self-test failed: dependent conclusion binder false-positived: {depConclUnused.toList}"
    -- 4. Dependent signature binder MUST NOT false-positive.
    let some depSigInfo := env.find? ``dependentSigBinder_sample
      | throwError "self-test missing `dependentSigBinder_sample`"
    let depSigUnused ← findUnusedExplicitPropHyps depSigInfo
    if !depSigUnused.isEmpty then
      throwError "self-test failed: dependent signature binder false-positived: {depSigUnused.toList}"
    -- 5. Strict witness linkage MUST reject partial overlap and accept complete coverage.
    let some twoInfo := env.find? ``twoDomainPred_sample
      | throwError "self-test missing `twoDomainPred_sample`"
    let some partInfo := env.find? ``twoDomainPred_partial_witness
      | throwError "self-test missing `twoDomainPred_partial_witness`"
    let some fullInfo := env.find? ``twoDomainPred_full_witness
      | throwError "self-test missing `twoDomainPred_full_witness`"
    let partialRejected ←
      try
        checkWitnessDomainLinkage ``twoDomainPred_sample ``twoDomainPred_partial_witness
          twoInfo partInfo (requireFullTelescope := false)
        pure false
      catch _ =>
        pure true
    if !partialRejected then
      throwError "self-test failed: partial witness omitting `strictUpperBound` was not rejected"
    checkWitnessDomainLinkage ``twoDomainPred_sample ``twoDomainPred_full_witness
      twoInfo fullInfo (requireFullTelescope := false)
    checkWitnessDomainLinkage ``twoDomainPred_sample ``twoDomainPred_full_witness
      twoInfo fullInfo (requireFullTelescope := true)
  -- 6. Trojan Unicode detector checks.
  if hasTrojanUnicode "DDF.Kernel.normal_ident_123" then
    throwError "self-test failed: ASCII identifier flagged as Trojan Unicode"
  for cp in [0x202A, 0x202E, 0x2066, 0x2069, 0x200B, 0x200D, 0xFEFF] do
    let bad := "foo" ++ String.singleton (Char.ofNat cp) ++ "bar"
    if !hasTrojanUnicode bad then
      throwError "self-test failed: Trojan Unicode code point {cp} was not detected"
  -- 7. Verify `policy_closure_isolated_of_closed_subset` passes non-vacuity and pure axioms.
  checkNonVacuousDecl ``policy_closure_isolated_of_closed_subset
  -- 8. Negative self-test: `auditLocalAxiomsAndOpaques` MUST reject local `.opaqueInfo`
  --    (triggered here by local `partial def` helpers inside this meta module).
  let opaqueCaught ←
    try
      let _ ← auditLocalAxiomsAndOpaques
      pure false
    catch _ =>
      pure true
  if !opaqueCaught then
    throwError "self-test failed: `auditLocalAxiomsAndOpaques` did not reject local `.opaqueInfo`"
  -- 9. Verify `isCurrentCompilerCtorIdxImpl` recognizes local multi-constructor `ReachabilityMode.ctorIdx._impl`.
  let envLocal := (← getEnv).setExporting false
  let localNames : Std.HashSet Name := .ofList (envLocal.constants.map₂.toList.map Prod.fst)
  let ctorIdxImpl := ``ReachabilityMode |>.str "ctorIdx" |>.str "_impl"
  if localNames.contains ctorIdxImpl && !isCurrentCompilerCtorIdxImpl envLocal localNames ctorIdxImpl then
    throwError "self-test failed: `isCurrentCompilerCtorIdxImpl` did not recognize `{ctorIdxImpl}`"
  -- 10. Verify memoized pruned `.thmInfo`-only reachability catches direct dependency.
  let (reachSet, _) :=
    (reachPrunedThmCached envLocal .directPruned localNames ``strictGapBound_trans).run {}
  if !reachSet.contains ``Nat.le_trans then
    throwError "self-test failed: pruned direct reachability missed `Nat.le_trans` in `strictGapBound_trans`"

#ddf_audit_axioms policy_closure_isolated_of_closed_subset strictGapBound_trans strictGapBound_trans_witness

end DDF.Meta.KernelHygieneAndVacuityAudit
