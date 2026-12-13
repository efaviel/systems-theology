import TextLogic.Overlay.Portable
import TextLogic.Reason.Report

namespace TextLogic.Overlay

structure Live where
  bundle : Bundle
  profile : Profile
  tags : List ProvenanceTag
  picks : List (String × String × String)
  figures : List (Anchor × FigureMode × List Word)

private def inSpan (a : Anchor) (w : Word) :=
  (w.ref.splitOn "!").headD "" == a.passageId && a.startToken <= w.id && w.id <= a.endToken

/-- Match a live executable site to a whole local sentence. The row header,
word IDs, reference and ordered lemma text must all agree with the catalog. -/
def prepare (b : Bundle) (id edition : String) (ns : List Node) (rs : List Reading) :
    Except String Live := do
  let p ← b.profile id
  let tags := b.catalog.selectedTags p.selected
  let refs := rs.flatMap (·.refs)
  let words := ns.flatMap (·.words)
  let mut active := []
  let mut fs := []
  for t in tags do
    let a := t.action.site
    unless refs.contains a.passageId do continue
    unless t.action.pick.isSome || (t.action matches .interpretFigure ..) do continue
    let ws := (words.filter (inSpan a)).mergeSort (fun x y => x.id <= y.id)
    let text := " ".intercalate (ws.map (·.lemma))
    if a.editionId != edition || ws.head?.map (·.id) != some a.startToken ||
        ws.getLast?.map (·.id) != some a.endToken || a.sourceHash != sha256 text then
      throw ("TL001 live edition or text mismatch for " ++ t.id)
    if let .interpretFigure _ mode := t.action then
      if !(ws.any (·.isContent)) || !(ns.any fun n => ws.all fun w => n.words.any (·.id == w.id)) then
        throw ("TL005 figure needs a content word in one sentence " ++ t.id)
      -- Reason.apartMarks indexes content by sentence and lemma. Refuse
      -- ambiguous targets rather than change an unrelated occurrence.
      if ns.any (fun n => n.words.any (·.id == a.startToken) && n.words.any fun v =>
          !inSpan a v && ws.any fun w => w.isContent && w.lemma == v.lemma) then
        throw ("TL005 repeated figure lemma outside span " ++ t.id)
      if fs.any (fun (x,_,_) => ws.any (inSpan x)) then throw ("TL008 overlapping figures " ++ t.id)
      fs := fs ++ [(a,mode,ws)]
    if let some (k,i,v) := t.action.pick then
      unless rs.any (fun r => r.choices.any fun ch =>
        ch.kind == k && ch.anchor == i && ch.options.any (·.1 == v)) do
        throw ("TL005 grammar does not license " ++ t.id)
    active := active ++ [t]
  let picks := (active.filterMap (·.action.pick)).eraseDups
  return ⟨b,p,active,picks,fs⟩

def Live.checkPicks (live : Live) (rs : List Reading) : Except String Unit := do
  for (k,i,v) in live.picks do
    unless rs.any (fun r => r.choices.any fun ch =>
      ch.kind == k && ch.anchor == i && ch.taken == v) do
      throw ("TL005 inactive pick " ++ k ++ "@" ++ i ++ "=" ++ v)

/-- The baseline separates quoted metaphor marks by lemma and variable ID.
Map nonliteral modes to that existing partition and retain the precise mode
in provenance. A literal choice clears only the selected site's marks. -/
def Live.mark (live : Live) (ns : List Node) (rs : List Reading) : List Reading :=
  (rs.zip ns).map fun (r,n) => live.figures.foldl (fun acc (a,mode,ws) =>
    if !(n.words.any (·.id == a.startToken)) then acc else
    let lemmas := (ws.filter (·.isContent)).map (·.lemma)
    let ids := ws.map (·.id)
    let keep := acc.figures.filter fun (_,lemma,how) => how != "quote" || !lemmas.contains lemma
    let other := acc.figureWords.filter fun (_,i) => !ids.contains i
    let separate := mode != .literal
    {acc with
      figures := (keep ++ if separate then lemmas.map fun l => ("metaphor",l,"quote") else []).eraseDups
      figureWords := (other ++ if separate then ids.map fun i => ("metaphor",i) else []).eraseDups}) r

def Live.header (live : Live) : String :=
  let rows := live.tags.map fun t =>
    let action := match t.action with
    | .selectReading a k v => k ++ "@" ++ a.startToken ++ "=" ++ v
    | .interpretFigure a m => "figure@" ++ a.startToken ++ "=" ++ (Lean.toJson m).compress
    | _ => ""
    "  [" ++ t.id ++ "] " ++ action ++ "  " ++ t.citation
  "CURATED " ++ live.profile.id ++ "  catalog " ++ live.bundle.digest ++
    "\nSelected [" ++ ", ".intercalate live.profile.selected ++ "]\nLive actions\n" ++ "\n".intercalate rows

def Live.comparison (live : Live) (raw curated : Reason.Report) : Except String String := do
  let r ← Lean.Json.parse raw.json
  let c ← Lean.Json.parse curated.json
  return (Lean.Json.mkObj [("raw",r),("curated",c),("profile",Lean.toJson live.profile),
    ("runHash",Lean.toJson live.bundle.runHash),("applied",Lean.toJson live.tags),("provenance",Lean.toJson
      (live.bundle.catalog.selectedTags live.profile.selected))]).compress

end TextLogic.Overlay
