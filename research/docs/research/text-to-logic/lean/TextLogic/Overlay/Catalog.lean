import TextLogic.Overlay.Semantics
import TextLogic.Overlay.Digest

namespace TextLogic.Overlay
open Lean

inductive FigureMode where
  | literal | metaphorical | metonymic | symbolic | layered
  deriving Repr, DecidableEq, ToJson, FromJson

inductive BridgeKind where
  | quotation | lexicalParallel | allusion | typology | thematicParallel
  deriving Repr, DecidableEq, ToJson, FromJson

inductive InterventionKind where
  | genuineAmbiguity | witnessDifference | editorialReconstruction | discourseInterpretation
  | lexicalInterpretation | intertextualHypothesis | grammarDefect | missingGrammarRule
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ChoiceAction where
  | selectReading (site : Anchor) (choiceKey option : String)
  | selectSense (site : Anchor) (lemmaName senseId : String)
  | resolveReferent (site referent : Anchor)
  | interpretFigure (site : Anchor) (mode : FigureMode)
  | selectWitness (site : Anchor) (witnessId : String)
  | admitReconstruction (site : Anchor) (completionId : String)
  | connect (source target : Anchor) (kind : BridgeKind)
  deriving Repr, DecidableEq, ToJson, FromJson

structure ProvenanceTag where
  id : String
  action : ChoiceAction
  interventionKind : InterventionKind
  requires : List String
  conflictsWith : List String
  justification : String
  citation : String
  revision : Nat
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Observations inspect actual supplied span text and its diplomatic status.
The label of a claim never participates in evaluation. -/
structure Observation where
  site : Anchor
  status : EvidenceStatus
  contains : List String
  deriving Repr, ToJson, FromJson

structure ClaimSpec where
  id : String
  label : String
  evidence : List Observation
  routes : List (List String)
  controls : List String := []
  deriving Repr, ToJson, FromJson

structure License where
  site : Anchor
  choiceKey : String
  options : List String
  deriving Repr, ToJson, FromJson

structure Catalog where
  catalogId : String
  grammarHash : String
  tags : List ProvenanceTag
  witnesses : List WitnessSpan
  claims : List ClaimSpec
  licenses : List License := []
  deriving Repr, ToJson, FromJson

structure Profile where
  id : String
  description : String
  selected : List String
  grammarHash : String
  catalogHash : String
  deriving Repr, ToJson, FromJson

structure RawGrammar (α : Type) where
  grammarHash : String
  output : α

structure Branch (α : Type) where
  raw : RawGrammar α
  profile : Profile
  curated : α

def applyProfile (raw : RawGrammar α) (p : Profile) (run : Profile → α → α) :
    Branch α := ⟨raw, p, run p raw.output⟩

theorem raw_preserved (raw : RawGrammar α) (p : Profile) (run : Profile → α → α) :
    (applyProfile raw p run).raw = raw := rfl

def ChoiceAction.site : ChoiceAction → Anchor
  | .selectReading a .. | .selectSense a .. | .resolveReferent a .. | .interpretFigure a ..
  | .selectWitness a .. | .admitReconstruction a .. | .connect a .. => a

def ChoiceAction.anchors (a : ChoiceAction) : List Anchor :=
  a.site :: match a with
  | .connect _ b _ | .resolveReferent _ b => [b]
  | _ => []

def ChoiceAction.pick : ChoiceAction → Option (String × String × String)
  | .selectReading a k o => some (k,a.startToken,o)
  | _ => none

def Catalog.tag (c : Catalog) (id : String) := c.tags.find? (·.id == id)

def Catalog.span (c : Catalog) (a : Anchor) := c.witnesses.find? (·.anchor == a)

def Catalog.selectedTags (c : Catalog) (ids : List String) :=
  c.tags.filter fun t => ids.contains t.id

def ProvenanceTag.repair (t : ProvenanceTag) :=
  t.interventionKind == .grammarDefect || t.interventionKind == .missingGrammarRule

def retirableInterventions (c : Catalog) (reproduced : List ChoiceAction) :=
  c.tags.filter fun t => t.repair && reproduced.contains t.action

private def sameStart (a b : Anchor) :=
  a.editionId == b.editionId && a.passageId == b.passageId && a.startToken == b.startToken

def incompatible (a b : ProvenanceTag) : Bool :=
  a.conflictsWith.contains b.id || b.conflictsWith.contains a.id ||
  (sameStart a.action.site b.action.site && match a.action, b.action with
    | .selectReading _ k x, .selectReading _ l y => k == l && x != y
    | .selectSense _ k x, .selectSense _ l y => k == l && x != y
    | .interpretFigure _ x, .interpretFigure _ y => x != y
    | .resolveReferent _ x, .resolveReferent _ y => x != y
    | .admitReconstruction _ x, .admitReconstruction _ y => x != y
    | .selectWitness _ x, .selectWitness _ y => x != y
    | _, _ => false)

/-- The least dependency closure, bounded by the number of registered tags.
Inputs must still be explicit when admitting an actual profile. -/
def closure (c : Catalog) (ids : List String) : List String := Id.run do
  let mut acc := ids.eraseDups
  for _ in [:c.tags.length] do
    let next := (acc ++ (c.selectedTags acc).flatMap (·.requires)).eraseDups
    if next == acc then break
    acc := next
  return acc

def independent (c : Catalog) (ids : List String) :=
  let ts := c.selectedTags ids
  ts.all fun t => ts.all fun u => !incompatible t u

def Observation.holds (c : Catalog) (o : Observation) :=
  (c.span o.site).any fun w =>
    w.status == o.status && o.contains.all (fun x => w.text.contains x)

def validText (s : String) := !s.trimAscii.isEmpty

def actionValid (c : Catalog) (a : ChoiceAction) :=
  match a with
  | .selectReading s k v =>
    c.licenses.any fun l => l.site == s && l.choiceKey == k && l.options.contains v
  | .selectWitness s w => s.witnessId == w && (c.span s).any fun (z : WitnessSpan) =>
      z.status == EvidenceStatus.extant || z.status == EvidenceStatus.uncertain
  | .admitReconstruction s id => validText id && (c.span s).any fun (z : WitnessSpan) => z.status == EvidenceStatus.reconstructed
  | .selectSense s l id => validText l && validText id && (c.span s).any (fun (w : WitnessSpan) => w.text.contains l)
  | .connect s t _ | .resolveReferent s t => s != t
  | .interpretFigure s _ => (c.span s).any WitnessSpan.isExtant

private def duplicateIds (ids : List String) :=
  !decide ids.Nodup || !(ids.all validText)

private def errIf (b : Bool) (msg : String) : List String := if b then [msg] else []

def auditProfile (c : Catalog) (digest : String) (p : Profile) : List String :=
  let ids := p.selected
  errIf (!validText p.id || !validText p.description) "TL004 missing profile identity" ++
  errIf (p.catalogHash != digest || p.grammarHash != c.grammarHash) "TL017 stale profile" ++
  errIf (p.id == "Raw" && !ids.isEmpty) "TL003 Raw must be empty" ++
  errIf (duplicateIds ids || ids.any fun i => (c.tag i).isNone) "TL004 duplicate or unknown selection" ++
  errIf (!independent c ids) "TL008 contradictory actions" ++
  (c.selectedTags ids).flatMap fun t =>
    errIf (t.requires.any fun i => !ids.contains i) ("TL008 missing dependency for " ++ t.id) ++
    errIf t.repair ("TL019 regression obligation cannot be selected " ++ t.id)

def auditCatalog (c : Catalog) : List String := Id.run do
  let ids := c.tags.map (·.id)
  let claims := c.claims.map (·.id)
  let mut errors := errIf (!validText c.catalogId || c.grammarHash.length != 64) "TL001 missing identity" ++
    errIf (duplicateIds ids || duplicateIds claims || claims.isEmpty) "TL004 invalid tag or claim IDs" ++
    errIf (!decide (c.witnesses.map (fun w =>
      let a := w.anchor
      (a.editionId,a.witnessId,a.passageId,a.startToken,a.endToken))).Nodup) "TL001 duplicate span" ++
    errIf (!decide (c.licenses.map fun l => (l.site,l.choiceKey)).Nodup) "TL005 duplicate license"
  for w in c.witnesses do
    let a := w.anchor
    if ![a.editionId,a.witnessId,a.passageId,a.startToken,a.endToken,w.editionRef].all validText ||
        a.sourceHash != sha256 w.text then
      errors := ("TL001 invalid span " ++ a.passageId) :: errors
    if (w.status == .lacuna) == validText w.text then
      errors := ("TL007 missing text or filled gap " ++ a.passageId) :: errors
  for l in c.licenses do
    if !(c.span l.site).any (·.isExtant) || !validText l.choiceKey ||
        duplicateIds l.options || l.options.length < 2 then
      errors := ("TL005 invalid license " ++ l.choiceKey) :: errors
  for t in c.tags do
    let deps := closure c t.requires
    if !validText t.justification || !validText t.citation || t.revision == 0 then
      errors := ("TL004 missing provenance " ++ t.id) :: errors
    if duplicateIds t.requires || duplicateIds t.conflictsWith || deps.contains t.id ||
        (t.requires ++ t.conflictsWith).any (fun i => !ids.contains i) ||
        !independent c (t.id :: deps) then
      errors := ("TL008 invalid dependency graph " ++ t.id) :: errors
    if !t.repair && (c.selectedTags deps).any (·.repair) then
      errors := ("TL019 dependency on regression obligation " ++ t.id) :: errors
    if !actionValid c t.action then errors := ("TL005 invalid action " ++ t.id) :: errors
    for a in t.action.anchors do
      match c.span a with
      | none => errors := ("TL011 missing endpoint " ++ t.id) :: errors
      | some w =>
        if w.status == .lacuna then errors := ("TL007 unavailable span " ++ t.id) :: errors
        if w.status == .uncertain && !(c.selectedTags (t.id :: deps)).any (fun u =>
            match u.action with
            | .selectWitness s _ => s == a
            | _ => false) then errors := ("TL007 missing uncertainty decision " ++ t.id) :: errors
        if w.requiresReconstruction && !(c.selectedTags (t.id :: deps)).any (fun u =>
            match u.action with
            | .admitReconstruction s _ => s == a
            | _ => false) then errors := ("TL006 missing completion " ++ t.id) :: errors
    if t.action matches .admitReconstruction .. then
      if t.interventionKind != .editorialReconstruction then
        errors := ("TL006 incorrect intervention " ++ t.id) :: errors
  for q in c.claims do
    if !validText q.label || q.evidence.isEmpty || q.routes.isEmpty ||
        q.controls.any (fun i => !claims.contains i || i == q.id) then
      errors := ("TL010 incomplete claim " ++ q.id) :: errors
    if duplicateIds q.controls then errors := ("TL010 duplicate control " ++ q.id) :: errors
    for o in q.evidence do
      if !(o.holds c) || (o.status == .lacuna) != o.contains.isEmpty || !o.contains.all validText then
        errors := ("TL010 failed observation " ++ q.id) :: errors
    for route in q.routes do
      let ds := closure c route
      let ts := c.selectedTags ds
      if duplicateIds route || ds.any (fun i => !ids.contains i) || !independent c ds ||
          ts.any (·.repair) then errors := ("TL008 invalid route " ++ q.id) :: errors
      for o in q.evidence do
        if o.status == .uncertain && !ts.any (fun t => match t.action with
          | .selectWitness a _ => a == o.site
          | _ => false) then errors := ("TL007 uncertain reading requires witness " ++ q.id) :: errors
        if o.status == .reconstructed && !ts.any (fun t => match t.action with
          | .admitReconstruction a _ => a == o.site
          | _ => false) then errors := ("TL006 detached reconstruction " ++ q.id) :: errors
  return errors.reverse

end TextLogic.Overlay
