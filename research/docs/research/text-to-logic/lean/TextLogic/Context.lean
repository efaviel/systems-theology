import TextLogic.Interp

/-!
# Where a sentence stands

The same verb form can refer to different times depending on where it is
used. A Hebrew qatal in a battle report says what happened; in an oracle it
can announce what will happen, told as already done. A Greek present in a
story can report a past event. This module decides, for each sentence, which
of those settings it stands in.

A setting decides which readings of a verb form are offered as licensed
alternatives (`Choice`); it does not change the time a clause is given by
default. Two declared defaults do depend on the setting, and each remains an
open `Choice`: in a law book a second-person future is read as a command, and
in books that state general truths a description ("the one who ...") is read
as "whoever". A wrong setting therefore costs an extra option, a missing one
or a wrong default, and all three show up in the validation scores.

Two inputs decide the setting, and both are declared here:

* the kind of book (`genreOf`), a table of 66 entries;
* formulas in the text itself that open an oracle or a vision report
  (`Lex.oracleFormulas`), such as "thus says the LORD".
-/

namespace TextLogic

inductive Genre where
  | narrative | law | prophecy | poetry | wisdom | gospel | letter | apocalypse
  deriving DecidableEq, Repr, Inhabited

/-- Kind of book, by the book code used in verse references. Mixed books get
the kind of most of their text; formulas in the text refine it. -/
def genreOf (book : String) : Genre :=
  if ["GEN", "JOS", "JDG", "RUT", "1SA", "2SA", "1KI", "2KI", "1CH", "2CH", "EZR", "NEH", "EST",
      "JON", "ACT"].contains book then .narrative
  else if ["EXO", "LEV", "NUM", "DEU"].contains book then .law
  else if ["ISA", "JER", "EZK", "HOS", "JOL", "AMO", "OBA", "MIC", "NAM", "HAB", "ZEP", "HAG",
           "ZEC", "MAL"].contains book then .prophecy
  else if ["PSA", "SNG", "LAM"].contains book then .poetry
  else if ["JOB", "PRO", "ECC"].contains book then .wisdom
  else if ["MAT", "MRK", "LUK", "JHN"].contains book then .gospel
  else if ["DAN", "REV"].contains book then .apocalypse
  else .letter

/-- What the surroundings of a sentence license. -/
structure Frame where
  /-- Third-person narration is the base layer of the book. -/
  narrative : Bool := false
  /-- The sentence stands in an oracle or a vision report. -/
  oracle : Bool := false
  /-- The book states general truths: wisdom, poetry, law. -/
  general : Bool := false
  /-- The book is a law collection. -/
  law : Bool := false
  /-- The rule that put it there. -/
  why : String := ""
  deriving DecidableEq, Repr, Inhabited

/-- Book code and chapter of a verse reference such as `ISA 9:5`. -/
def bookOf (ref : String) : String := (ref.splitOn " ").headD ""

def chapterOf (ref : String) : String :=
  match ref.splitOn " " with
  | _ :: rest :: _ => (rest.splitOn ":").headD ""
  | _ => ""

/-- The sentence contains a formula that opens an oracle or a vision report. -/
def hasOracleFormula (lex : Lex) (lemmas : List String) : Bool :=
  lex.oracleFormulas.any fun f => f.all lemmas.contains

/-- The setting of one sentence, given whether an oracle formula has been
seen earlier in the same chapter. -/
def frameOf (lex : Lex) (genre : Genre) (formulaOpen : Bool) (lemmas : List String) : Frame :=
  let narrative := genre == .narrative || genre == .gospel || genre == .law
  let general := genre == .wisdom || genre == .poetry || genre == .law
  if genre == .prophecy || genre == .apocalypse then
    { narrative := false, oracle := true, why := "F-ORACLE-BOOK" }
  else if hasOracleFormula lex lemmas then
    { narrative := narrative, oracle := true, general := general, law := genre == .law, why := "F-ORACLE-FORMULA" }
  else if formulaOpen then
    { narrative := narrative, oracle := true, general := general, law := genre == .law, why := "F-ORACLE-CONTINUES" }
  else { narrative := narrative, oracle := false, general := general, law := genre == .law, why := "F-BOOK" }

/-- Settings for a run of sentences. Each sentence is given as its first
verse reference, its lemmas, and whether it takes the story up again. A
formula keeps the oracle setting open to the end of its chapter, or, in a
book that tells a story, to the sentence that takes the story up again. -/
def framesOf (lex : Lex) : List (String × List String × Bool) → String → Bool → List Frame
  | [], _, _ => []
  | (ref, lemmas, resumes) :: rest, chapter, formulaOpen =>
    let here := bookOf ref ++ " " ++ chapterOf ref
    let genre := genreOf (bookOf ref)
    let story := genre == .narrative || genre == .gospel || genre == .law
    let carried := formulaOpen && here == chapter && !(story && resumes)
    let frame := frameOf lex genre carried lemmas
    frame :: framesOf lex rest here (carried || hasOracleFormula lex lemmas)

end TextLogic
