import TextLogic.Read
import TextLogic.Overlay.Portable

namespace TextLogic.Diff

/-- Ordered, addressed nodes. The scope keeps attitude holders separate
from speech acts and retains the paths of continuation sentences. -/
structure Node where
  path : List String
  kind : String
  value : String
  scope : List String
  deriving Repr, DecidableEq, Lean.ToJson

def trace (p s : List String) (f : Form) : List Node :=
  let atNode := fun k v => Node.mk p k v s
  match f with
  | .tt => [atNode "truth" "true"]
  | .ff => [atNode "truth" "false"]
  | .atom a => [atNode "predicate" a.pred, atNode "clause" a.render]
  | .unread note ws => [atNode "unread" (note ++ " " ++ " ".intercalate ws)]
  | .eq l r => [atNode "equality" (l.render ++ " = " ++ r.render)]
  | .neg x =>
    let k := if (x matches .eq ..) && s.contains "restrict" then "exclusion" else "polarity"
    atNode k "NOT" :: trace (p ++ ["neg"]) (s ++ ["NOT"]) x
  | .and a b => atNode "operator" "AND" ::
    trace (p ++ ["and.l"]) s a ++ trace (p ++ ["and.r"]) s b
  | .or a b => atNode "operator" "OR" ::
    trace (p ++ ["or.l"]) s a ++ trace (p ++ ["or.r"]) s b
  | .all x r b => atNode "quantifier" ("ALL " ++ x) ::
    trace (p ++ ["all.r"]) (s ++ ["ALL","restrict"]) r ++ trace (p ++ ["all.b"]) (s ++ ["ALL"]) b
  | .gen x r b => atNode "quantifier" ("GEN " ++ x) ::
    trace (p ++ ["gen.r"]) (s ++ ["GEN","restrict"]) r ++ trace (p ++ ["gen.b"]) (s ++ ["GEN"]) b
  | .ex x r b => atNode "quantifier" ("SOME " ++ x) ::
    trace (p ++ ["ex.r"]) (s ++ ["SOME","restrict"]) r ++ trace (p ++ ["ex.b"]) (s ++ ["SOME"]) b
  | .modal m x => atNode "modality" m.render :: trace (p ++ ["modal"]) (s ++ [m.render]) x
  | .ask x a => atNode "question" (if x == "" then "WHETHER" else x) ::
    trace (p ++ ["asked"]) (s ++ ["?"]) a
  | .att k event holder a =>
    let h := k.render ++ ":" ++ holder.render
    atNode "holder" h :: atNode "event" event.render ::
      trace (p ++ ["content"]) (s ++ [h]) a
  | .cond k a b => atNode "conditional" k.render ::
    trace (p ++ ["if"]) (s ++ [k.render,"if"]) a ++ trace (p ++ ["then"]) (s ++ [k.render,"then"]) b
  | .link k a b => atNode "link" k.render ::
    trace (p ++ ["dep"]) (s ++ [k.render,"dep"]) a ++ trace (p ++ ["main"]) (s ++ [k.render,"main"]) b

def nodes (rs : List Reading) : List Node := rs.zipIdx.flatMap fun (r,i) =>
  let p := [toString i]
  let s := r.speechPath.map ("SAY:" ++ ·)
  let inherited := s.zipIdx.map fun (h,j) => Node.mk (p ++ ["prior",toString j]) "holder" h (s.take j)
  inherited ++ trace (p ++ ["main"]) s r.form ++
    r.background.zipIdx.flatMap fun (a,j) => trace (p ++ ["background",toString j]) s a

def only [DecidableEq α] (a b : List α) := a.filter fun n => decide (n ∉ b)

theorem only_iff [DecidableEq α] (a b : List α) (x : α) :
    x ∈ only a b ↔ x ∈ a ∧ x ∉ b := by simp [only]

def delta [DecidableEq α] (a b : List α) := (only a b, only b a)

theorem added_iff [DecidableEq α] (a b : List α) (x : α) :
    x ∈ (delta a b).2 ↔ x ∈ b ∧ x ∉ a := only_iff b a x

theorem removed_iff [DecidableEq α] (a b : List α) (x : α) :
    x ∈ (delta a b).1 ↔ x ∈ a ∧ x ∉ b := only_iff a b x

theorem reverse_delta [DecidableEq α] (a b : List α) : delta b a = (delta a b).swap := rfl

theorem negation_visible (p s : List String) (a : Atom) :
    Node.mk (p ++ ["neg"]) "predicate" a.pred (s ++ ["NOT"]) ∈ trace p s (.neg (.atom a)) := by
  simp [trace]

private def display (sign : String) (n : Node) :=
  sign ++ " " ++ ".".intercalate n.path ++ " [" ++ " > ".intercalate n.scope ++ "] " ++
    n.kind ++ " " ++ n.value

def run (a b : List Reading) (out : System.FilePath) : IO UInt32 := do
  if a.isEmpty || b.isEmpty then throw (IO.userError "Empty comparison passage")
  let left := nodes a
  let right := nodes b
  let table := (left ++ right).eraseDups
  let l := left.map (table.idxOf ·)
  let r := right.map (table.idxOf ·)
  let d := delta l r
  let describe := fun (rs : List Reading) => (rs.flatMap (·.refs)).eraseDups
  let doc := Lean.Json.mkObj [("grammarHash",Lean.toJson Overlay.grammarHash),
    ("left",Lean.toJson (describe a)),("right",Lean.toJson (describe b)),
    ("nodes",Lean.toJson table),("before",Lean.toJson l),("after",Lean.toJson r),
    ("removed",Lean.toJson d.1),("added",Lean.toJson d.2)]
  let digest := Overlay.sha256 doc.compress
  let ns := "TextLogic.DiffCertificates.C" ++ digest
  let cert := "import TextLogic.Diff\nnamespace " ++ ns ++
    "\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 16384\n" ++
    "theorem exact_delta : TextLogic.Diff.delta (" ++ reprStr l ++ " : List Nat) " ++ reprStr r ++
    " = " ++ reprStr d ++ " := by decide\nend " ++ ns ++ "\n"
  let changes := delta left right
  let report := "\n".intercalate ((changes.1.map (display "-")) ++ changes.2.map (display "+"))
  IO.FS.createDirAll out
  IO.FS.writeFile (out / "diff.json") (doc.pretty ++ "\n")
  IO.FS.writeFile (out / "diff.txt") (report ++ "\n")
  IO.FS.writeFile (out / "DiffCertificates.lean") cert
  IO.println report
  return 0

end TextLogic.Diff
