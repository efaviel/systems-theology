import TextLogic.Source

/-!
# Typed words

A word row carries its grammar as text ("aorist", "qatal", "nominative").
This module decodes those values into types, once, so that every rule is
written against grammar and never against spelling of a tag. A value the
decoder does not know stays visible: `Word.undecoded` reports it, and the
coverage reports count it.

Greek and Hebrew (with Aramaic) share one word type. The verb form keeps the
language's own categories: an aorist is not relabeled as a "past", and a qatal
is not relabeled as a "perfect". What a form means in a given context is the
business of `TextLogic.Context.Time`, not of this module.
-/

namespace TextLogic

inductive Lang where
  | greek | hebrew | aramaic
  deriving DecidableEq, Repr, Inhabited

inductive Voice where
  | active | middle | passive
  deriving DecidableEq, Repr, Inhabited

inductive Mood where
  | indicative | subjunctive | optative | imperative
  /-- Hebrew jussive and cohortative. -/
  | volitive
  | infinitive | participle
  deriving DecidableEq, Repr, Inhabited

/-- The morphological form of a verb, in the categories of its own language. -/
inductive VForm where
  | gPresent | gImperfect | gFuture | gAorist | gPerfect | gPluperfect
  | hQatal | hYiqtol | hWayyiqtol | hWeqatal
  | hImperative | hJussive | hCohortative
  | hParticiple | hPassiveParticiple | hInfConstruct | hInfAbsolute
  deriving DecidableEq, Repr, Inhabited

inductive Person where
  | first | second | third
  deriving DecidableEq, Repr, Inhabited

inductive Num where
  | singular | dual | plural
  deriving DecidableEq, Repr, Inhabited

inductive Case where
  | nominative | genitive | dative | accusative | vocative
  deriving DecidableEq, Repr, Inhabited

structure VerbInfo where
  form : VForm
  mood : Mood
  voice : Voice
  /-- Hebrew or Aramaic stem as the source names it; empty for Greek. -/
  stem : String
  deriving DecidableEq, Repr, Inhabited

/-- A word with its grammar decoded. `raw` keeps the source row. -/
structure Word where
  id : String
  ref : String
  text : String
  lemma : String
  cls : String
  typ : String
  role : String
  lang : Lang
  verb : Option VerbInfo
  gcase : Option Case
  number : Option Num
  person : Option Person
  gloss : String
  after : String
  /-- Level of quotation the outside quotation data gives the word: 1 the
  narrator, 2 a saying, 3 a saying inside a saying. 0 when it gives none. -/
  qdepth : Nat := 0
  /-- The speaker that data names for the stretch the word stands in. -/
  qspeaker : String := ""
  /-- "And" is written onto the word (Hebrew). -/
  joinedAnd : Bool := false
  raw : RawNode
  deriving Repr, Inhabited

def decodePerson (s : String) : Option Person :=
  if s == "first" then some .first
  else if s == "second" then some .second
  else if s == "third" then some .third
  else none

def decodeNum (s : String) : Option Num :=
  if s == "singular" then some .singular
  else if s == "plural" then some .plural
  else if s == "dual" then some .dual
  else none

def decodeCase (s : String) : Option Case :=
  if s == "nominative" then some .nominative
  else if s == "genitive" then some .genitive
  else if s == "dative" then some .dative
  else if s == "accusative" then some .accusative
  else if s == "vocative" then some .vocative
  else none

def decodeGreekTense (s : String) : Option VForm :=
  if s == "present" then some .gPresent
  else if s == "imperfect" then some .gImperfect
  else if s == "future" then some .gFuture
  else if s == "aorist" then some .gAorist
  else if s == "perfect" then some .gPerfect
  else if s == "pluperfect" then some .gPluperfect
  else none

def decodeGreekMood (s : String) : Option Mood :=
  if s == "indicative" then some .indicative
  else if s == "subjunctive" then some .subjunctive
  else if s == "optative" then some .optative
  else if s == "imperative" then some .imperative
  else if s == "infinitive" then some .infinitive
  else if s == "participle" then some .participle
  else none

def decodeGreekVoice (s : String) : Option Voice :=
  if s == "active" then some .active
  else if s == "middle" then some .middle
  else if s == "passive" then some .passive
  else none

/-- Hebrew and Aramaic verb form, from the source's `type` value. -/
def decodeHebrewForm (s : String) : Option (VForm × Mood) :=
  if s == "qatal" then some (.hQatal, .indicative)
  else if s == "yiqtol" then some (.hYiqtol, .indicative)
  else if s == "wayyiqtol" then some (.hWayyiqtol, .indicative)
  else if s == "weqatal" then some (.hWeqatal, .indicative)
  else if s == "imperative" then some (.hImperative, .imperative)
  else if s == "jussive" then some (.hJussive, .volitive)
  else if s == "cohortative" then some (.hCohortative, .volitive)
  else if s == "participle active" then some (.hParticiple, .participle)
  else if s == "participle passive" then some (.hPassiveParticiple, .participle)
  else if s == "infinitive construct" then some (.hInfConstruct, .infinitive)
  else if s == "infinitive absolute" then some (.hInfAbsolute, .infinitive)
  else none

/-- Stems whose subject undergoes the action. Used only when the source gives
no semantic frame for the verb. -/
def passiveStems : List String :=
  ["niphal", "pual", "hophal", "qal passive", "peil", "pulal", "polal", "poal", "hithpeel",
   "ithpeel", "nithpael"]

def reflexiveStems : List String :=
  ["hithpael", "hithpolel", "hithpaal", "hithpalpel", "ithpaal", "ithpoel", "hishtaphel"]

def decodeHebrewVoice (stem : String) (form : VForm) : Voice :=
  if form == .hPassiveParticiple then .passive
  else if passiveStems.contains stem then .passive
  else if reflexiveStems.contains stem then .middle
  else .active

def decodeLang (dflt : Lang) (s : String) : Lang :=
  if s == "A" then .aramaic else if s == "H" then .hebrew else dflt

def decodeVerb (lang : Lang) (r : RawNode) : Option VerbInfo :=
  if r.get "class" != "verb" then none
  else match lang with
    | .greek =>
      match decodeGreekTense (r.get "tense"), decodeGreekMood (r.get "mood"),
            decodeGreekVoice (r.get "voice") with
      | some form, some mood, some voice => some { form, mood, voice, stem := "" }
      | _, _, _ => none
    | _ =>
      match decodeHebrewForm (r.get "type") with
      | some (form, mood) =>
        some { form, mood, voice := decodeHebrewVoice (r.get "stem") form, stem := r.get "stem" }
      | none => none

/-- Decode one word row. `dflt` is the language of the file; a Hebrew file
marks its Aramaic words itself. -/
def decodeWord (dflt : Lang) (r : RawNode) : Word :=
  let lang := decodeLang dflt (r.get "lang")
  { id := r.get "id"
    ref := r.get "ref"
    text := r.text
    lemma := r.get "lemma"
    cls := r.get "class"
    typ := r.get "type"
    role := r.get "role"
    lang := lang
    verb := decodeVerb lang r
    gcase := decodeCase (r.get "case")
    number := decodeNum (r.get "number")
    person := decodePerson (r.get "person")
    gloss := if r.has "gloss" then r.get "gloss" else r.get "english"
    after := r.get "after"
    qdepth := (r.get "qd").toNat?.getD 0
    qspeaker := r.get "qs"
    joinedAnd := r.get "joined" == "and"
    raw := r }

namespace Word

def isVerb (w : Word) : Bool := w.cls == "verb"

/-- A verb row whose form the decoder did not recognize. -/
def undecoded (w : Word) : Bool := w.isVerb && w.verb.isNone

def isFinite (w : Word) : Bool :=
  match w.verb with
  | some v => v.mood != .infinitive && v.mood != .participle
  | none => false

def isParticiple (w : Word) : Bool :=
  match w.verb with
  | some v => v.mood == .participle
  | none => false

def isInfinitive (w : Word) : Bool :=
  match w.verb with
  | some v => v.mood == .infinitive
  | none => false

/-- Values of a pointer attribute such as `A0`, `subjref` or `referent`. -/
def pointers (w : Word) (key : String) : List String := w.raw.getAll key

/-- A word that names or describes something, as against a word of grammar. -/
def isContent (w : Word) : Bool := ["noun", "verb", "adj", "adv"].contains w.cls

/-- Kinds of figure of speech the outside notes mark on the word. `key` says
how the word was found: `fig` (the note quotes the word in the original),
`figg` (found through the English glosses), `figv` (a note on the verse whose
words were not found). -/
def marks (w : Word) (key : String) : List String :=
  ((w.raw.get key).splitOn "+").filter fun k => k != ""

/-- The word's meaning as the outside dictionaries code it: its entry (the
Louw-Nida number for Greek; entry and sense in the Semantic Dictionary of
Biblical Hebrew for Hebrew). Empty when the row files were made without the
codes. -/
def senseEntry (w : Word) : String :=
  if w.raw.has "ln" then w.raw.get "ln" else w.raw.get "sdbh"

/-- The domain of meaning those dictionaries put the word in. -/
def senseDomain (w : Word) : String :=
  if w.raw.has "domain" then w.raw.get "domain" else w.raw.get "lexdomain"

end Word

end TextLogic
