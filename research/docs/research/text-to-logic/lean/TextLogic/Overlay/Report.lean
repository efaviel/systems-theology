import TextLogic.Overlay.Portable

namespace TextLogic.Overlay
open Lean

private def obj := Lean.Json.mkObj
private def joined (ids : List String) := "{" ++ ", ".intercalate ids ++ "}"
private def showClass (k : ClaimClassification) := ((toJson k).getStr?).toOption.getD "unknown"

private def certificate (index : Nat) (p : Problem) (gs : List Bits) (r : Option Results) :=
  let n := toString index
  -- Only bounded natural numbers, closed constructors and the SHA digest
  -- reach the source file. Labels and IDs are never interpolated into Lean.
  "def p" ++ n ++ " : Problem := ⟨" ++ toString p.size ++ ", " ++ reprStr p.routes ++
    ", " ++ reprStr p.exclusions ++ "⟩\n" ++
  "def profiles" ++ n ++ " : List Bits := " ++ reprStr gs ++ "\n" ++
  "def answer" ++ n ++ " : Option Results :=\n  " ++ (reprStr r).replace "\n" "\n  " ++ "\n" ++
  "theorem verified" ++ n ++ " : solve p" ++ n ++ " profiles" ++ n ++ " = answer" ++ n ++
    " := by decide\n" ++
  "theorem invariant" ++ n ++ " : profileInvariant p" ++ n ++ " profiles" ++ n ++ " = " ++
    toString (profileInvariant p gs) ++ " := by decide\n"

private def declarationHeader (digest : String) :=
  "import TextLogic.Overlay\nimport TextLogic.Reason.Prop\n\nopen TextLogic.Overlay\n" ++
  "namespace TextLogic.OverlayCertificates.C" ++ digest ++ "\n" ++
  "set_option maxRecDepth 16384\nset_option maxHeartbeats 8000000\n" ++
  "set_option synthInstance.maxSize 5000\n"

private def stableControls (c : Catalog) (q : ClaimSpec) : List String :=
  q.controls.filter fun i => c.claims.any fun other =>
    other.id == i && other.routes.contains [] && other.evidence.all (·.holds c)

private def summarize (b : Bundle) (q : ClaimSpec) (i : Nat) :
    Except String (String × J × String) := do
  let e := compileClaim b.catalog q
  let p := e.problem
  let errors := b.profiles.map (auditProfile b.catalog b.digest)
  -- The out-of-range bit is never accepted by any world. It preserves
  -- global profile conflicts even when all local switches are compatible.
  let gs := (b.profiles.zip errors).map fun (pr,errs) =>
    if errs.isEmpty then e.project pr.selected else [p.size]
  let answer := solve p gs
  let cert := certificate i p gs answer
  let controls := stableControls b.catalog q
  let mut lines := [q.id ++ "  " ++ q.label]
  let fields := [("profileInvariant",toJson (profileInvariant p gs)),("id",toJson q.id),("label",toJson q.label),("evidence",toJson q.evidence),
    ("controls",toJson q.controls),("independentControls",toJson controls),
    ("theorem",toJson ("verified" ++ toString i)),("tagOrder",toJson e.ids),
    ("problem",toJson p),("selections",toJson gs)]
  let some (ss,hits,nec,removals,outcomes) := answer | do
    let unknown := b.profiles.map fun pr => obj [("profile",toJson pr.id),("classification",toJson "unknown")]
    return (lines.headD "" ++ "\n  unknown for every profile (switch limit)",
      obj (fields ++ [("complete",toJson false),("profiles",toJson unknown)]),cert)
  let names := e.names
  let sets := fun rs => (rs : List Bits).map names
  let fmt := fun r => joined (names r)
  let many := fun rs => if (rs : List Bits).isEmpty then "none" else " ".intercalate (rs.map fmt)
  let world := fun w => ((w : Option Bits).map fmt).getD "none"
  let sources := q.evidence.map (·.site)
  let mut derivations := []
  for g in ss do
    let d : Derivation Nat Unit := ⟨"observed.route",sources,[],g,()⟩
    unless checkDerivation p.model (fun x =>
        x.ruleId == "observed.route" && x.sourceAnchors == sources &&
        p.routes.contains x.assumptions && q.evidence.all (·.holds b.catalog)) d do
      throw ("unregistered derivation for " ++ q.id)
    derivations := derivations ++ [obj [("ruleId",toJson d.ruleId),("sourceAnchors",toJson d.sourceAnchors),
      ("assumptions",toJson (names g)),("premises",toJson ([] : List String)),("conclusion",toJson q.id)]]
  lines := lines ++ ["  supports " ++ many ss ++ "   removals " ++ many hits,
    "  globallyNecessary " ++ fmt nec ++ "   independent controls " ++ joined controls]
  let mut deps := []
  for (g,t,w) in removals do
    unless checkRequires p.model (g.erase t) () t && w.isSome do
      throw ("missing dependency witness " ++ q.id)
    let id := e.ids[t]?.getD ""
    lines := lines ++ ["  " ++ fmt g ++ " minus " ++ id ++ " fails at " ++ world w]
    deps := deps ++ [obj [("support",toJson (names g)),("remove",toJson id),
      ("counterexample",toJson (w.map names))]]
  let mut profiles := []
  for pr in b.profiles, errorsHere in errors, (k,no,yes,localHits) in outcomes do
    let active := if errorsHere.isEmpty then ss.filter fun g => (names g).all pr.selected.contains else []
    lines := lines ++ ["  " ++ pr.id ++ "  " ++ showClass k ++
      "  false=" ++ world no ++ "  true=" ++ world yes ++ "  removals=" ++ many localHits]
    profiles := profiles ++ [obj [("profile",toJson pr.id),("classification",toJson k),
      ("errors",toJson errorsHere),("supports",toJson (sets active)),("hittingSets",toJson (sets localHits)),
      ("counterexample",toJson (no.map names)),("confirmingWorld",toJson (yes.map names))]]
  return ("\n".intercalate lines, obj (fields ++ [("complete",toJson true),
    ("minimalSupports",toJson (sets ss)),("minimalHittingSets",toJson (sets hits)),
    ("globallyNecessary",toJson (names nec)),("dependencies",toJson deps),
    ("derivations",toJson derivations),("profiles",toJson profiles)]),cert)

def runOverlay (path : String) (out : System.FilePath) : IO UInt32 := do
  let b ← loadBundle path
  let c := b.catalog
  let obligations := c.tags.filter (·.repair)
  let items ← IO.ofExcept (c.claims.zipIdx.mapM fun (q,i) => summarize b q i)
  let conflicts := b.profiles.flatMap fun pr =>
    (auditProfile c b.digest pr).map fun err => pr.id ++ " conflict " ++ err
  let invariantIds := (findProfileInvariantClaims c.claims (fun q => (compileClaim c q).problem)
    (fun q => b.profiles.map fun pr =>
      let e := compileClaim c q
      if (auditProfile c b.digest pr).isEmpty then e.project pr.selected else [e.problem.size])).map (·.id)
  let heading := c.catalogId ++ "\ngrammar " ++ c.grammarHash ++ "\ncatalog " ++ b.digest ++
    "\nInvariant across consistent profiles " ++ joined invariantIds ++
    "\nWorlds list enabled switches. Other switches in the claim are off." ++
    "\nRegression obligations " ++ joined (obligations.map (·.id)) ++
    (if conflicts.isEmpty then "" else "\n" ++ "\n".intercalate conflicts)
  let report := heading ++ "\n\n" ++ "\n\n".intercalate (items.map Prod.fst)
  let doc := obj [("invariants",toJson invariantIds),("schema",toJson 1),("catalogId",toJson c.catalogId),("grammarHash",toJson c.grammarHash),
    ("catalogHash",toJson b.digest),("runHash",toJson b.runHash),("switchLimit",toJson switchLimit),("profiles",toJson b.profiles),
    ("tags",toJson c.tags),("regressionObligations",toJson obligations),("claims",toJson (items.map (·.2.1)))]
  let cert := declarationHeader b.runHash ++ "\n" ++ "\n".intercalate (items.map (·.2.2)) ++
    "\nend TextLogic.OverlayCertificates.C" ++ b.runHash ++ "\n"
  IO.FS.createDirAll out
  IO.FS.writeFile (out / "overlay_report.txt") (report ++ "\n")
  IO.FS.writeFile (out / "overlay_report.json") (doc.pretty ++ "\n")
  IO.FS.writeFile (out / "OverlayCertificates.lean") cert
  IO.println report
  return 0

end TextLogic.Overlay
