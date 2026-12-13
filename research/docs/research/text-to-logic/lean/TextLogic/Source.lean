/-!
# Source rows and syntax trees

The system starts from rows. One row is one node of a treebank's syntax tree,
copied from the source with its nesting depth (see `pipeline/ingest_macula.py`
for the exact, mechanical conversion). This module turns a list of rows back
into trees inside Lean, so that every later step is a function of the rows.

Nothing here is specific to one language or one treebank.
-/

namespace TextLogic

/-- One node of a source tree: a sentence (`s`), a word group (`g`) or a word (`w`). -/
structure RawNode where
  depth : Nat
  kind : String
  text : String
  attrs : List (String × String)
  deriving Repr, DecidableEq, Inhabited

/-- Parse one line of a row file: depth, kind, text, then `key=value` pairs. -/
def parseRow (line : String) : Option RawNode :=
  match line.splitOn "\t" with
  | d :: kind :: text :: attrs =>
    match d.toNat? with
    | some depth =>
      some { depth := depth, kind := kind, text := text
             attrs := attrs.filterMap fun a =>
               match a.splitOn "=" with
               | k :: v :: more => some (k, "=".intercalate (v :: more))
               | _ => none }
    | none => none
  | _ => none

namespace RawNode

/-- First value of an attribute, or the empty string. -/
def get (n : RawNode) (key : String) : String :=
  match n.attrs.find? (fun p => p.1 == key) with
  | some p => p.2
  | none => ""

/-- Every value of a repeated attribute, in source order. -/
def getAll (n : RawNode) (key : String) : List String :=
  (n.attrs.filter (fun p => p.1 == key)).map Prod.snd

def has (n : RawNode) (key : String) : Bool := n.attrs.any (fun p => p.1 == key)

def isWord (n : RawNode) : Bool := n.kind == "w"
def isGroup (n : RawNode) : Bool := n.kind == "g"
def isSentence (n : RawNode) : Bool := n.kind == "s"

end RawNode

/-- A syntax tree rebuilt from rows. -/
inductive Tree where
  | node (raw : RawNode) (kids : List Tree)
  deriving Repr, Inhabited

namespace Tree

def raw : Tree → RawNode
  | node r _ => r

def kids : Tree → List Tree
  | node _ k => k

def attr (t : Tree) (key : String) : String := t.raw.get key
def attrs (t : Tree) (key : String) : List String := t.raw.getAll key
def isWord (t : Tree) : Bool := t.raw.isWord
def isGroup (t : Tree) : Bool := t.raw.isGroup

mutual
  /-- The words under a node, in tree order. -/
  def words : Tree → List RawNode
    | node r ks => if r.isWord then [r] else wordsOf ks
  def wordsOf : List Tree → List RawNode
    | [] => []
    | t :: ts => words t ++ wordsOf ts
end

mutual
  /-- Number of nodes in a tree. -/
  def size : Tree → Nat
    | node _ ks => 1 + sizeOf' ks
  def sizeOf' : List Tree → Nat
    | [] => 0
    | t :: ts => size t + sizeOf' ts
end

end Tree

/-- Read the trees whose roots sit at `depth` from a row list in document order.
Returns the trees and the rows that were not consumed. `fuel` bounds the work;
`rows.length + 1` is always enough. -/
def parseForest : Nat → Nat → List RawNode → List Tree × List RawNode
  | 0, _, rows => ([], rows)
  | _ + 1, _, [] => ([], [])
  | fuel + 1, depth, r :: rest =>
    if r.depth == depth then
      let (kids, rest1) := parseForest fuel (depth + 1) rest
      let (sibs, rest2) := parseForest fuel depth rest1
      (Tree.node r kids :: sibs, rest2)
    else
      ([], r :: rest)

/-- All sentences of a row list as trees, or `none` when some row does not fit. -/
def parseRows (rows : List RawNode) : Option (List Tree) :=
  match parseForest (rows.length + 1) 0 rows with
  | (trees, []) => some trees
  | (_, _ :: _) => none

/-- Mark each Hebrew word part that has "and" written onto it as one word:
the row before it is the conjunction and the two share a word number (the id
without its last digit). The treebank gives the conjunction a row of its own,
and a verb row alone does not show that it had one. -/
def markJoined (rows : List RawNode) : List RawNode :=
  let step (acc : List RawNode × String) (r : RawNode) : List RawNode × String :=
    if !r.isWord then (r :: acc.1, acc.2)
    else
      let id := r.get "id"
      let word := String.ofList (id.toList.take (id.length - 1))
      let r' := if acc.2 != "" && acc.2 == word then { r with attrs := r.attrs ++ [("joined", "and")] } else r
      let next := if r.get "lemma" == "וְ" && r.get "class" == "cj" then word else ""
      (r' :: acc.1, next)
  (rows.foldl step ([], "")).1.reverse

/-- The trees of a row list; empty when the rows are malformed. -/
def sentencesOf (rows : List RawNode) : List Tree := (parseRows (markJoined rows)).getD []

end TextLogic
