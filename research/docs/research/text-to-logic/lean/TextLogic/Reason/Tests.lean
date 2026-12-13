import TextLogic.Reason.Report
import TextLogic.Data.FirstCorinthians15

/-!
# Tests of the reasoning layer

Each `#guard` is evaluated when the library is built, and the build fails if
one is false. The readings are written by hand so that each test says exactly
what it is about; the final groups run syntax rows through the reader and reasoner.
-/

namespace TextLogic.Reason.Tests

open TextLogic TextLogic.Reason

def say (pred : String) (args : List (String × String)) : Form :=
  .atom { pred := pred, time := .present
          args := args.map fun (r, t) => { role := r, term := .ent [t] } }

def saying (who : String) (content : Form) : Form :=
  .att .speech { pred := "say", time := .past, args := [{ role := "A0", term := .ent [who] }] }
    (.ent [who]) content

def sentence (ref : String) (form : Form) (conn : List String := []) : Reading :=
  { (default : Reading) with refs := [ref], form := form, conn := conn }

def run (rs : List Reading) (opts : Options := {}) : Report := analyse greekLex opts "test" rs

def supportLabels (f : Finding) : List String := f.support.map fun p => p.1

/-! ## What speakers say is theirs -/

def raining := say "rain" [("A0", "sky")]

/-- Two speakers contradict each other. -/
def twoSpeakers : List Reading :=
  [sentence "T 1:1" (saying "Anna" raining), sentence "T 1:2" (saying "Boaz" (.neg raining))]

-- reporting a disagreement is not a contradiction
#guard (run twoSpeakers).conflict.isNone
#guard (run twoSpeakers).modelChecked

-- trusting both makes it one: the conflict names both sentences and both bridges
#guard ((run twoSpeakers { trusted := ["*"] }).conflict.map fun f => f.confirmed) == some true
#guard ((run twoSpeakers { trusted := ["*"] }).conflict.map fun f =>
  (supportLabels f).filter fun l => l.startsWith "S") == some ["S1 T 1:1.2", "S2 T 1:2.2"]
#guard ((run twoSpeakers { trusted := ["*"] }).conflict.map fun f =>
  ((supportLabels f).filter fun l => l == "B-TRUST").length) == some 2

-- trusting one of them leaves the other's statement his own
#guard (run twoSpeakers { trusted := ["say:Anna"] }).conflict.isNone

/-- One speaker contradicts himself. -/
def oneSpeaker : List Reading :=
  [sentence "T 2:1" (saying "Anna" raining), sentence "T 2:2" (saying "Anna" (.neg raining))]

-- that is a conflict inside his account, with nobody trusted
#guard ((run oneSpeaker).conflict.map fun f => f.confirmed) == some true

/-! ## Commands are not statements -/

def commanded : List Reading :=
  [sentence "T 3:1" (.modal .obligation (say "go" [("A0", "Anna")])),
   sentence "T 3:2" (.neg (say "go" [("A0", "Anna")]))]

-- "Anna must go" and "Anna does not go" can both hold
#guard (run commanded).conflict.isNone

def twoCommands : List Reading :=
  [sentence "T 3:3" (.modal .obligation (say "go" [("A0", "Anna")])),
   sentence "T 3:4" (.modal .obligation (.neg (say "go" [("A0", "Anna")])))]

-- "must go" and "must not go" cannot both be kept
#guard ((run twoCommands).conflict.map fun f => f.confirmed) == some true

def twoPermissions : List Reading :=
  [sentence "T 3:5" (.modal .permission (say "go" [("A0", "Anna")])),
   sentence "T 3:6" (.modal .permission (.neg (say "go" [("A0", "Anna")])))]

-- "may go" and "may stay" can
#guard (run twoPermissions).conflict.isNone

/-! ## Rules and their instances -/


def everyManDies : Form :=
  .all "x" (.atom { pred := "man", time := .timeless, args := [{ role := "is", term := .var "x" }] })
    (.atom { pred := "die", time := .timeless, args := [{ role := "A0", term := .var "x" }] })

def socrates : List Reading :=
  [sentence "T 4:1" everyManDies,
   sentence "T 4:2" (.atom { pred := "man", time := .timeless
                             args := [{ role := "is", term := .ent ["Socrates"] }] })]

-- a rule and a case give what the rule says of the case, and name both
#guard ((run socrates).derived.map fun f => f.statement) == ["die[gnomic](A0=Socrates)"]
#guard (run socrates).derived.all fun f =>
  f.confirmed && (supportLabels f).length == 2 &&
    (supportLabels f).any (fun l => l.startsWith "S1 T 4:1") &&
    (supportLabels f).contains "S2 T 4:2"

def generic : List Reading :=
  [sentence "T 4:3" (.gen "x"
     (.atom { pred := "man", time := .timeless, args := [{ role := "is", term := .var "x" }] })
     (.atom { pred := "die", time := .timeless, args := [{ role := "A0", term := .var "x" }] })),
   sentence "T 4:4" (.atom { pred := "man", time := .timeless
                             args := [{ role := "is", term := .ent ["Socrates"] }] })]

-- "men characteristically die" is not applied to a case unless asked
#guard (run generic).derived.isEmpty
#guard ((run generic { genericsAsRules := true }).derived.map fun f => f.statement) ==
  ["die[gnomic](A0=Socrates)"]

/-! ## Participants -/

def detail : List Reading :=
  [sentence "T 5:1" (.cond .real (.neg (say "rise" [("A1", "Christ")])) (say "empty" [("s", "faith")])),
   sentence "T 5:2" (.neg (say "empty" [("s", "faith")])),
   sentence "T 5:3" (say "see" [("A0", "Anna")])]

-- denying what would follow denies the condition (and nothing is said of Anna)
#guard ((run detail).derived.map fun f => f.statement) == ["rise[pres](A1=Christ)"]

def fewer : List Reading :=
  [sentence "T 5:4" (.cond .real (say "rise" [("A1", "Christ")]) (say "glad" [("s", "Anna")])),
   sentence "T 5:5" (say "rise" [("A1", "Christ"), ("ἐκ", "dead")])]

-- "raised from the dead" counts as "raised", through a named bridge
#guard ((run fewer).derived.map fun f => (f.statement, supportLabels f)) ==
  [("glad[pres](s=Anna)", ["S1 T 5:4", "S2 T 5:5", "B-ARG-DROP"])]

def same : List Reading :=
  [sentence "T 5:6" (.eq (.ent ["Cephas"]) (.ent ["Peter"])),
   sentence "T 5:7" (say "fish" [("A0", "Cephas")]),
   sentence "T 5:8" (.cond .real (say "fish" [("A0", "Peter")]) (say "glad" [("s", "Anna")]))]

-- what is said of one name holds of the other, once the passage identifies them
#guard ((run same).derived.map fun f => f.statement).contains "glad[pres](s=Anna)"
#guard ((run same).derived.all fun f => (supportLabels f).contains "B-SAME")

/-! ## Questions, aims and what could not be read commit to nothing -/

def uncommitted : List Reading :=
  [sentence "T 6:1" (.ask "" raining),
   sentence "T 6:2" (.link .aim raining (say "pray" [("A0", "Anna")])),
   sentence "T 6:3" (.link .before raining (say "pray" [("A0", "Anna")])),
   sentence "T 6:4" (.neg raining)]

-- asking whether it rains, praying for rain, and praying before it rains do
-- not say that it rains
#guard (run uncommitted).conflict.isNone

def committed : List Reading :=
  [sentence "T 6:5" (.link .reason raining (say "pray" [("A0", "Anna")])),
   sentence "T 6:6" (.neg raining)]

-- praying because it rains does
#guard ((run committed).conflict.map fun f => f.confirmed) == some true

/-! ## Steps the text marks -/

def step : List Reading :=
  [sentence "T 7:1" (.cond .real raining (say "wet" [("s", "ground")])),
   sentence "T 7:2" raining,
   sentence "T 7:3" (say "wet" [("s", "ground")]) ["ἄρα"]]

-- "therefore the ground is wet" follows from the two sentences before it
#guard ((run step).steps.map fun s => (s.kind, s.finding.holds, s.finding.confirmed,
  supportLabels s.finding)) == [("therefore", true, true, ["S1 T 7:1", "S2 T 7:2"])]

def stepShort : List Reading :=
  [sentence "T 7:4" (.cond .real raining (say "wet" [("s", "ground")])),
   sentence "T 7:5" (say "wet" [("s", "ground")]) ["ἄρα"]]

-- and does not follow from the rule alone
#guard ((run stepShort).steps.map fun s => s.finding.holds) == [false]

def ground' : List Reading :=
  [sentence "T 7:6" (say "wet" [("s", "ground")]),
   sentence "T 7:7" (.and raining (.cond .real raining (say "wet" [("s", "ground")]))) ["γάρ"]]

-- "the ground is wet, for it rains and rain wets it": the ground given is enough
#guard ((run ground').steps.map fun s => (s.kind, s.finding.holds)) == [("for", true)]

/-! ## Statements not meant literally -/

def isDoor := say "be" [("s", "Anna"), ("p", "door")]

def marked (kind : String) (r : Reading) : Reading :=
  { r with figures := [(kind, "door", "quote")] }

def door : List Reading :=
  [marked "metaphor" (sentence "T 8:1" isDoor),
   sentence "T 8:2" (.cond .real isDoor (say "wooden" [("s", "Anna")]))]

-- "Anna is a door" as a metaphor does not meet the literal "if Anna is a door"
#guard (run door).derived.isEmpty
#guard (run door).apart.length == 1
-- unless the caller asks for everything to be read as it stands
#guard ((run door { literal := true }).derived.map fun f => f.statement) == ["wooden[pres](s=Anna)"]

def doorTwice : List Reading :=
  [marked "metaphor" (sentence "T 8:3" isDoor),
   marked "metaphor" (sentence "T 8:4" (.cond .real isDoor (say "wooden" [("s", "Anna")])))]

-- two sentences that use the same figure of the same things do meet
#guard ((run doorTwice).derived.map fun f => f.statement) == ["wooden[pres](s=Anna)"]

def doorIdiom : List Reading :=
  [marked "idiom" (sentence "T 8:5" isDoor),
   sentence "T 8:6" (.cond .real isDoor (say "wooden" [("s", "Anna")]))]

-- an idiom is used as read, and the conclusion says that it rests on one
#guard ((run doorIdiom).derived.map fun f => (f.statement, f.cautions.length)) ==
  [("wooden[pres](s=Anna)", 1)]

def doorByGloss : List Reading :=
  [{ sentence "T 8:7" isDoor with figures := [("metaphor", "door", "gloss")] },
   sentence "T 8:8" (.cond .real isDoor (say "wooden" [("s", "Anna")]))]

-- a mark placed only through English glosses is reported, not acted on
#guard ((run doorByGloss).derived.map fun f => f.cautions.length) == [1]

def sheep : List Reading :=
  [{ sentence "T 8:9" (say "hear" [("A0", "sheep"), ("A1", "Anna")]) with
       figures := [("metaphor", "sheep", "quote")] },
   sentence "T 8:10" (.cond .real (say "hear" [("A0", "sheep"), ("A1", "Anna")])
     (say "glad" [("s", "Anna")]))]

-- a mark on a participant marks the statement: the sheep that hear are not
-- the sheep of a sentence that means sheep
#guard (run sheep).derived.isEmpty
#guard ((run sheep { literal := true }).derived.map fun f => f.statement) == ["glad[pres](s=Anna)"]

def light (first second : String) : List Reading :=
  [{ sentence "T 8:15" (.neg (say "come" [("A0", "Boaz"), ("to", "light")])) with
       figures := [(first, "light", "quote")] },
   { sentence "T 8:16" (.cond .real (say "true" [("s", "Boaz")])
       (say "come" [("A0", "Boaz"), ("to", "light")])) with
       figures := [(second, "light", "quote"), (second, "come", "quote")] }]

-- an argument inside a figure runs, also where the notes quote more words in
-- one verse than in the other, or give the figure another name
#guard ((run (light "metaphor" "metaphor")).derived.map fun f => f.statement) == ["NOT true[pres](s=Boaz)"]
#guard ((run (light "metaphor" "exmetaphor")).derived.map fun f => f.statement) == ["NOT true[pres](s=Boaz)"]

/-! ## What has happened and stands, happened -/

def at' (t : TimeRef) (pred : String) (args : List (String × String)) : Form :=
  .atom { pred := pred, time := t, args := args.map fun (r, x) => { role := r, term := .ent [x] } }

def risen : List Reading :=
  [sentence "T 9:1" (at' .result "rise" [("A1", "Christ"), ("ἐκ", "dead")]),
   sentence "T 9:2" (.cond .real (at' .past "rise" [("A1", "Christ")]) (say "glad" [("s", "Anna")]))]

-- "has been raised from the dead" gives "was raised", through a named bridge
#guard ((run risen).derived.map fun f => (f.statement, supportLabels f)) ==
  [("glad[pres](s=Anna)", ["S1 T 9:1", "S2 T 9:2", "B-TIME"])]

def roseOnce : List Reading :=
  [sentence "T 9:3" (at' .past "rise" [("A1", "Christ")]),
   sentence "T 9:4" (.cond .real (at' .result "rise" [("A1", "Christ")]) (say "glad" [("s", "Anna")]))]

-- "was raised" does not give "has been raised and stands so"
#guard (run roseOnce).derived.isEmpty

/-! ## What a step that does not go through would need -/

def gapKinds (r : Report) : List (List String) := r.steps.map fun s => s.gaps.map fun g => g.kind

-- "if it rains the ground is wet; therefore the ground is wet": it holds in
-- the case the sentence before states
#guard gapKinds (run stepShort) == [["case"]]

def stepLate : List Reading :=
  [sentence "T 10:1" (.cond .real raining (say "wet" [("s", "ground")])),
   sentence "T 10:2" (say "wet" [("s", "ground")]) ["ἄρα"],
   sentence "T 10:3" raining]

-- the same, with "it rains" stated only afterwards
#guard gapKinds (run stepLate) == [["case", "later"]]

def stepTime : List Reading :=
  [sentence "T 10:4" (at' .past "rain" [("A0", "sky")]),
   sentence "T 10:5" (.cond .real raining (say "wet" [("s", "ground")])),
   sentence "T 10:6" (say "wet" [("s", "ground")]) ["ἄρα"]]

-- "it rained; if it rains the ground is wet; therefore the ground is wet":
-- it would follow if "rained" and "rains" were one statement
#guard gapKinds (run stepTime) == [["case", "link"]]
#guard (run stepTime).steps.all fun s => s.gaps.any fun g =>
  g.kind == "link" && (g.text.splitOn "the same statement at another time").length == 2

def stepNew : List Reading :=
  [sentence "T 10:7" raining, sentence "T 10:8" (say "wet" [("s", "ground")]) ["ἄρα"]]

-- a conclusion that nothing before it mentions
#guard gapKinds (run stepNew) == [["new"]]

def stepTrust : List Reading :=
  [sentence "T 10:9" (saying "Anna" raining), sentence "T 10:10" raining ["ἄρα"]]

-- "Anna says it rains; therefore it rains" follows if Anna is counted as right
#guard (gapKinds (run stepTrust)).all fun ks => ks.contains "assumption"
#guard ((run stepTrust { trusted := ["*"] }).steps.map fun s => s.finding.holds) == [true]

/-! ## The search against the truth table

The search is not proved correct, so it is compared here, on formulas made by
a fixed rule from a number, with trying every valuation. -/

def nextSeed (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

def madeForm : Nat → Nat → NForm × Nat
  | 0, s => let s := nextSeed s; (.atom ((s / 65536) % 5), s)
  | d + 1, s =>
    let s := nextSeed s
    match (s / 65536) % 7 with
    | 0 => (.atom ((s / 1024) % 5), s)
    | 1 => let (f, s) := madeForm d s; (.neg f, s)
    | 2 => let (f, s) := madeForm d s; let (g, s) := madeForm d s; (.and f g, s)
    | 3 => let (f, s) := madeForm d s; let (g, s) := madeForm d s; (.or f g, s)
    | 4 => let (f, s) := madeForm d s; (.neg f, s)
    | _ => let (f, s) := madeForm d s; let (g, s) := madeForm d s; (.imp f g, s)

/-- `n` formulas over five statements, from one number. -/
def madeForms (n depth seed : Nat) : List NForm :=
  ((List.range n).foldl (fun (acc : List NForm × Nat) _ =>
    let (f, s) := madeForm depth acc.2
    (acc.1 ++ [f], s)) ([], seed * 7919 + 1)).1

def tableSat (fs : List NForm) : Bool :=
  (List.range 32).any fun v => fs.all fun f => PForm.eval (fun a => (v / 2 ^ a) % 2 == 1) f

def numbered (fs : List NForm) : List (Nat × NForm) := (List.range fs.length).zip fs

-- the search and the table agree on whether the formulas can hold together,
-- and a valuation the search gives satisfies them
#guard (List.range 600).all fun k =>
  let fs := madeForms 4 3 k
  satisfiable fs == tableSat fs &&
    (match search fs [] with
     | some asg => checksModel fs asg
     | none => true)

-- of formulas that cannot hold together, the set kept still cannot, and it
-- can once any one member is taken out
#guard (List.range 600).all fun k =>
  let fs := madeForms 7 2 k
  tableSat fs ||
    (let core := (shrink [] (numbered fs)).map fun p => p.2
     !tableSat core && !core.isEmpty &&
       (List.range core.length).all fun i => tableSat (core.take i ++ core.drop (i + 1)))

-- both kinds of case occur among the formulas made
#guard ((List.range 600).filter fun k => tableSat (madeForms 7 2 k)).length > 50
#guard ((List.range 600).filter fun k => !tableSat (madeForms 7 2 k)).length > 50

def stepEmpty : List Reading :=
  [sentence "T 10:11" raining,
   sentence "T 10:12" (.cond .real (.neg raining) (say "wet" [("s", "ground")])) ["ἄρα"]]

-- "it rains; therefore, if it does not rain, the ground is wet" holds only
-- because its condition is ruled out, and that does not count as following
#guard ((run stepEmpty).steps.map fun s => (s.finding.holds, s.gaps.map fun g => g.kind)) ==
  [(false, ["empty", "new"])]

-- a "therefore" on the first sentence of a passage points outside it
#guard ((run [sentence "T 10:13" raining ["ἄρα"]]).steps.map fun s => s.gaps.map fun g => g.kind) ==
  [["outside"]]

-- a sentence with unread words cannot be shown to follow
#guard ((run [sentence "T 10:14" raining,
              sentence "T 10:15" (.and raining (.unread "no rule" ["w1", "w2"])) ["ἄρα"]]).steps.map
          fun s => s.gaps.map fun g => g.kind) == [["unread"]]

/-- Made-up codes: two words with different entries in one domain. -/
def twoSenses : Std.HashMap String (String × String) :=
  (({} : Std.HashMap String (String × String)).insert "rise" ("1.1", "001")).insert "sleep" ("1.2", "001")

-- two statements are offered as one only on strong grounds: sharing a domain
-- of meaning is not enough, sharing the word is
#guard !(kinship twoSenses
          { ctx := [], pred := "rise", time := "past", args := [("A1", "Anna")] }
          { ctx := [], pred := "sleep", time := "past", args := [("A1", "Anna")] }).strong
#guard (kinship twoSenses
          { ctx := [], pred := "rise", time := "past", args := [("A1", "Anna")] }
          { ctx := [], pred := "sleep", time := "past", args := [("A1", "Anna")] }).score ≥ 2
#guard (kinship {} { ctx := [], pred := "rise", time := "past", args := [("A1", "Anna")] }
          { ctx := [], pred := "rise", time := "perf", args := [("A1", "dead")] }).strong

def isAnything : Form :=
  .ex "w6" .tt (.atom { pred := "εἰμί", time := .present
                        args := [{ role := "s", term := .ent ["planter"] },
                                 { role := "p", term := .var "w6" }] })

def isHelper : Form :=
  .atom { pred := "εἰμί", time := .present
          args := [{ role := "s", term := .ent ["planter"] }, { role := "p", term := .ent ["helper"] }] }

def nothingAtAll (marks : List (String × String)) : List Reading :=
  [{ sentence "T 8:13" (.neg isAnything) with figureWords := marks },
   sentence "T 8:14" isHelper]

-- "the planter is not anything" and "the planter is a helper" cannot both
-- hold as they stand
#guard (run (nothingAtAll [])).conflict.isSome
-- with "anything" marked as an overstatement they can, and the statement
-- about it is listed as kept apart
#guard (run (nothingAtAll [("hyperbole", "w6")])).conflict.isNone
#guard (run (nothingAtAll [("hyperbole", "w6")])).apart.length == 1
-- a kind that does not keep statements apart changes nothing
#guard (run (nothingAtAll [("idiom", "w6")])).conflict.isSome
#guard (run (nothingAtAll [("hyperbole", "w6")]) { literal := true }).conflict.isSome

def firstfruits : List Reading :=
  [{ sentence "T 8:11" (.and (.eq (.ent ["Anna"]) (.ent ["door"])) (say "glad" [("s", "door")])) with
       figures := [("metaphor", "door", "quote")] },
   sentence "T 8:12" (.cond .real (say "glad" [("s", "Anna")]) (say "sing" [("A0", "Anna")]))]

-- "Anna, the door" as a metaphor does not make what is said of the door hold of Anna
#guard (run firstfruits).derived.isEmpty
#guard !((run firstfruits { literal := true }).derived.isEmpty)

-- a step that goes through has nothing to close
#guard gapKinds (run step) == [[]]

/-! ## Conclusions and the reading choices they rest on -/

def openChoice : Choice :=
  { kind := "time", anchor := "w1", options := [("present", "R-A"), ("past", "R-B")]
    taken := "present" }

def chosen (t : TimeRef) : List Reading :=
  [sentence "T 11:1" (.cond .real (.neg (say "rise" [("A1", "Christ")])) (say "empty" [("s", "faith")])),
   { sentence "T 11:2" (.neg (at' t "empty" [("s", "faith")])) with choices := [openChoice] }]

def rereadChosen (picks : List (String × String × String)) : List Reading :=
  if picks.contains ("time", "w1", "past") then chosen .past else chosen .present

-- "Christ is raised" is forced while the second sentence is read as present,
-- and no longer when it is read as past
#guard ((run (chosen .present)).derived.map fun f => f.statement) == ["rise[pres](A1=Christ)"]
#guard (((run (chosen .present)).checkChoices rereadChosen).derived.map fun f =>
  (f.checked, f.checks.map fun c => (c.other, c.stands))) == [(true, [("past", false)])]

-- a choice the conclusion does not turn on leaves it standing
def rereadSame (_ : List (String × String × String)) : List Reading := chosen .present
#guard (((run (chosen .present)).checkChoices rereadSame).derived.map fun f =>
  f.checks.map fun c => c.stands) == [[true]]

/-! ## The whole chain on 1 Corinthians 15:12-20 -/

def corinthians : List Reading :=
  readPassage greekLex [] Data.FirstCorinthians15.rows

def corinthiansReport : Report := analyse greekLex {} "1CO 15:12-20" corinthians

#guard corinthiansReport.conflict.isNone
#guard corinthiansReport.modelChecked

-- "if there is no resurrection of the dead, Christ has not been raised"
-- (15:13) and "Christ has been raised from the dead" (15:20) force "there is
-- a resurrection of the dead", which no sentence of the passage states
#guard corinthiansReport.derived.any fun f =>
  f.statement == "εἰμί[pres](A0=ἀνάστασις/νεκρός)" && f.confirmed &&
    (supportLabels f).any (fun l => l.endsWith "1CO 15:13") &&
    (supportLabels f).any (fun l => l.endsWith "1CO 15:20")

/-! ## Source-to-account regressions

These fixtures retain grammatical annotations and speaker levels only.
Select the test cases here, never in the interpreter. -/

def rowsOf (data : String) : List RawNode :=
  ((data.replace "\r" "").splitOn "\n").filterMap parseRow

def eden (picks : List (String × String × String) := []) :=
  readPassage hebrewLex picks (rowsOf (include_str "../Data/Genesis.rows"))

def luke := readPassage greekLex [] (rowsOf (include_str "../Data/Luke.rows"))
def romans := readPassage greekLex [] (rowsOf (include_str "../Data/Romans.rows"))

def atVerse (rs : List Reading) (verse : String) : Reading :=
  (rs.find? fun r => r.refs.contains verse).getD default

def hasChoice (r : Reading) (kind taken alt : String) : Bool :=
  r.choices.any fun c => c.kind == kind && c.taken == taken && c.options.any (·.1 == alt)

def containsAll (r : Reading) (parts : List String) : Bool :=
  parts.all (hasSubstr r.form.render)

def checkGarden (rs : List Reading) : Bool :=
  let vocation := atVerse rs "GEN 2:15"
  let gift := atVerse rs "GEN 2:16"
  let bound := atVerse rs "GEN 2:17"
  let report := analyse hebrewLex {} "garden" [gift, bound]
  containsAll vocation ["עָבַד[-](", "שָׁמַר[-]("] &&
    (vocation.form.render.splitOn "A1=גַּן/עֵדֶן").length == 3 &&
    hasChoice gift "force" "permission" "statement" &&
    gift.rules.contains "R-PARTITIVE-EXCEPTION" && containsAll gift ["MAY(", "NOT ?", " = עֵץ/דַּעַת"] &&
    readingCtx [] bound == ["say:יהוה"] &&
    containsAll bound ["MUST(NOT אָכַל", "WHENEVER(אָכַל", "מוּת[fut]"] &&
    report.modelChecked && report.conflict.isNone && report.derived.isEmpty

#guard checkGarden (eden [])

def checkEden (rs : List Reading) : Bool :=
  let challenge := atVerse rs "GEN 3:1"
  let answer := atVerse rs "GEN 3:3"
  let report := analyse hebrewLex {} "reported speech" [atVerse rs "GEN 3:2", answer]
  rs.all (fun r => r.freeVars.isEmpty) &&
    hasChoice challenge "question" "question" "assertion" &&
    hasChoice challenge "scope" "universal_negation" "negated_universal" &&
    containsAll challenge ["WHETHER SAY:", "ALL ?", "] NOT אָכַל"] &&
    readingCtx [] answer == ["say:אִשָּׁה"] &&
    containsAll answer ["MUST(NOT נָגַע"] &&
    report.accounts.contains "say:אִשָּׁה > say:אֱלֹהִים > must" &&
    !report.accounts.contains "say:אֱלֹהִים" &&
    (atVerse rs "GEN 3:5").skipped.isEmpty &&
    containsAll (atVerse rs "GEN 3:5") ["WHENEVER(", "פָּקַח", "A1=טוֹב/+/רַע"] &&
    containsAll (atVerse rs "GEN 3:6") ["שָׂכַל[-](A0=אִשָּׁה)"] &&
    containsAll (atVerse rs "GEN 3:7") ["פָּקַח"] &&
    hasChoice (atVerse rs "GEN 3:22") "link" "respect" "purpose"

#guard checkEden (eden [])

def alternate := eden [("question", "010030010161", "assertion"),
  ("scope", "010030010191", "negated_universal"), ("force", "010020160111", "statement"),
  ("force", "010020170061", "statement")]

#guard containsAll (atVerse alternate "GEN 3:1") ["{NOT ALL ?"]
#guard !hasSubstr (atVerse alternate "GEN 3:1").form.render "WHETHER"
#guard (analyse hebrewLex { trusted := ["*"] } "exception"
  [atVerse alternate "GEN 2:16", atVerse alternate "GEN 2:17"]).derived.isEmpty

def checkLuke (rs : List Reading) : Bool :=
  let psalm := atVerse rs "LUK 4:10"
  let reply := atVerse rs "LUK 4:12"
  (List.range 13).all (fun i => rs.any fun r => r.refs.contains ("LUK 4:" ++ toString (i + 1))) &&
    rs.all (fun r => r.freeVars.isEmpty) &&
    rs.any (fun r => containsAll r ["NOT ἐσθίω", "πεινάω"]) &&
    readingCtx [] psalm == ["say:διάβολος"] && psalm.refs.contains "LUK 4:11" &&
    psalm.rules.contains "R-COORD-CONTENT" &&
    containsAll psalm ["SAY:γράφω", "ἐντέλλομαι", "αἴρω"] &&
    !hasSubstr psalm.form.render "BECAUSE" &&
    containsAll reply ["MUST(NOT ἐκπειράζω"] && hasChoice reply "force" "command" "statement" &&
    containsAll (atVerse rs "LUK 24:31") ["διανοίγω[past](A1=ὀφθαλμός", "ἐπιγινώσκω[past]"] &&
    rs.any (fun r => r.refs.contains "LUK 24:31" && containsAll r ["ἄφαντος"])

#guard checkLuke luke
#guard (atVerse romans "ROM 5:18").coverage == 100
#guard containsAll (atVerse romans "ROM 5:18")
  [" AS ALL ?", "διά=δικαίωμα", "διά=παράπτωμα", "εἰς=κατάκριμα", "εἰς=δικαίωσις/ζωή"]
#guard romans.any fun r => containsAll r ["MUST(NOT ἐπιθυμέω", "διά=νόμος"]

#guard ((run [sentence "T" raining ["ἄρα", "οὖν"]]).steps.map (·.conn)) == ["ἄρα οὖν"]
#guard !satisfiable [.imp .tt .ff]
#guard discourseTerms [sentence "T" (saying "Anna" raining)] == [.ent ["Anna"]]
#guard (discourseTerms [sentence "T" (saying "Anna" (say "see" [("s", "Anna")]))]).isEmpty

#guard !subsetArgs "εἰμί" [("s","x")] [("s","x"),("p","y")]
#guard !subsetArgs "enter" [("s","x")] [("s","x"),("adv","then")]
#guard !subsetArgs "do" [("A0","x")] [("A0","x"),("A1","y")]
#guard contrastScope ["οὔτε"] false
  (.and (.neg (.cond .general raining .tt)) (.neg (.cond .general (.neg raining) .tt))) ==
  .and (.cond .general raining (.neg .tt)) (.cond .general (.neg raining) (.neg .tt))

private def polarityNoun (role lemma : String) : Node :=
  wordNode greekLex { depth := 1, kind := "w", text := lemma, attrs := [("role",role),("class","ptcl"),("lemma",lemma)] }

#guard (particleMention greekLex default [polarityNoun "s" "οὔ",polarityNoun "p" "οὔ"]).isSome
#guard (particleMention greekLex default [polarityNoun "adv" "οὐ",polarityNoun "p" "οὔ"]).isNone

end TextLogic.Reason.Tests
