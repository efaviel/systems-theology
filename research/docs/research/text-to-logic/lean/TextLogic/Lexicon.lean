import TextLogic.Word
import TextLogic.LF

/-!
# Function-word tables

The rules never look at content words to decide what a text means. They do
look at a closed set of function words (conjunctions, negatives, quantifiers)
and at verb classes that change how a dependent clause is read (saying,
knowing, thinking, wanting, swearing). Those tables are here, one per
language, so that every such decision is on one page and can be challenged.

Each table is a declared input. A lemma missing from a table is never guessed
at: the clause it governs is read with the weakest class (`AttClass.other`),
or stays unread.
-/

namespace TextLogic

/-- How a clause-linking word relates the clause it introduces to its host. -/
inductive Link where
  /-- Open condition. -/
  | condReal
  /-- General or future contingency. -/
  | condGeneral
  | condCounterfactual
  | concessive
  /-- Gives the ground of the host clause. The ground is asserted. -/
  | cause
  /-- Gives the aim of the host clause. The aim is not asserted. -/
  | purpose
  /-- "Lest": the aim is that the clause not come about. -/
  | lest
  /-- Gives what followed from the host clause. -/
  | result
  /-- "When", "while". -/
  | temporal
  | before
  | after
  | until
  | comparison
  /-- Introduces what is said, known, thought or wanted. -/
  | content
  /-- "Except", "unless". -/
  | exception
  deriving DecidableEq, Repr, Inhabited

/-- How a sentence connective relates its sentence to what came before. -/
inductive Relation where
  | reason | inference | contrast | addition | alternative
  /-- The speaker turns from what has been said to what follows from it or is
  to be done next: "and now". -/
  | turn
  | none
  deriving DecidableEq, Repr, Inhabited

structure Lex where
  lang : Lang
  /-- Lemma used for the predicate of a clause that has no verb. -/
  copula : String
  links : List (String × Link)
  /-- Negatives that negate on their own and cancel in pairs. -/
  simpleNeg : List String
  /-- Negatives that negate on their own and reinforce another negative. -/
  compoundNeg : List String
  /-- Coordinators that negate the member they introduce ("nor"). -/
  norLinks : List String
  /-- Coordinators meaning "or". -/
  orLinks : List String
  quantAll : List String
  quantNo : List String
  quantSome : List String
  speechVerbs : List String
  factiveVerbs : List String
  beliefVerbs : List String
  desireVerbs : List String
  oathVerbs : List String
  modalVerbs : List (String × Modality)
  /-- Verbs whose perfect or qatal form states a present condition. -/
  stativeNow : List String
  relations : List (String × Relation)
  /-- Particles that mark a solemn declaration. -/
  solemn : List String
  /-- Words that mark a question expecting "yes". -/
  expectYes : List String
  /-- Words that mark a question expecting "no". -/
  expectNo : List String
  /-- Subordinators that can introduce what is said, known or wanted. -/
  contentLinks : List String
  /-- Particles that turn a clause into a yes-or-no question. -/
  questionParticles : List String
  /-- Question words not marked as interrogative in the source. -/
  whWords : List String
  /-- Quoted speech follows its verb of saying as sibling clauses, with no
  embedding in the tree (true of the Hebrew source). -/
  speechSequence : Bool
  /-- Adverbs that add to or focus a statement without changing its content
  ("also", "even"). They are recorded as not read. -/
  focusAdverbs : List String
  /-- Particles and interjections that call for attention or mark a clause as
  contingent, and add no content of their own ("behold", "please"). A word
  listed here and tagged as a conjunction keeps its work as a conjunction. -/
  emptyParticles : List String
  /-- Verbs of saying that are always followed by what is said. -/
  quoteVerbs : List String := []
  /-- Verbs whose bare infinitive after a preposition only marks that a
  quotation follows ("saying"). -/
  quotative : List String := []
  /-- Words that open a sentence either as "for" or as the "when" of a case. -/
  caseLinks : List String := []
  /-- Adjectives that shut out everything else when they follow what they
  belong to: "him alone". -/
  onlyWords : List String := []
  /-- Words that name someone or something not yet identified: "one",
  "another". Each use gets a name of its own, so that two different "ones"
  are never taken for the same individual. -/
  indefiniteNames : List String := []
  /-- Words that present what follows to the hearer: "behold". Before a
  participle they count as evidence for an announcement. -/
  beholdWords : List String := []
  /-- Phrases that point to a time to come ("in that day", "days are
  coming"). Each is a set of lemmas that must all stand in the same sentence.
  They count as evidence for reading a past form as an announcement. -/
  futureFormulas : List (List String) := []
  /-- Formulas that open a prophetic oracle or vision report. Each is a set of
  lemmas that must all stand in the same sentence. -/
  oracleFormulas : List (List String)
  deriving Inhabited

namespace Lex

def link (lex : Lex) (lemma : String) : Option Link :=
  match lex.links.find? (fun p => p.1 == lemma) with
  | some p => some p.2
  | none => none

def relation (lex : Lex) (lemma : String) : Relation :=
  match lex.relations.find? (fun p => p.1 == lemma) with
  | some p => p.2
  | none => .none

def attClass (lex : Lex) (lemma : String) : AttClass :=
  if lex.oathVerbs.contains lemma then .oath
  else if lex.speechVerbs.contains lemma then .speech
  else if lex.factiveVerbs.contains lemma then .factive
  else if lex.beliefVerbs.contains lemma then .belief
  else if lex.desireVerbs.contains lemma then .desire
  else .other

def modality (lex : Lex) (lemma : String) : Option Modality :=
  match lex.modalVerbs.find? (fun p => p.1 == lemma) with
  | some p => some p.2
  | none => none

def isNeg (lex : Lex) (lemma : String) : Bool :=
  lex.simpleNeg.contains lemma || lex.compoundNeg.contains lemma

end Lex

/-- Koine Greek. Lemmas are spelled as in MACULA Greek. -/
def greekLex : Lex where
  lang := .greek
  copula := "εἰμί"
  links :=
    [ ("εἰ", .condReal), ("εἴπερ", .condReal), ("εἴτε", .condReal)
    , ("ἐάν", .condGeneral), ("ἐάνπερ", .condGeneral), ("ἄν", .condGeneral)
    , ("ὅταν", .condGeneral), ("ἐπάν", .condGeneral), ("ὁσάκις", .condGeneral)
    , ("κἄν", .concessive), ("καίπερ", .concessive)
    , ("ὅτι", .cause), ("διότι", .cause), ("ἐπεί", .cause), ("ἐπειδή", .cause)
    , ("ἐπειδήπερ", .cause), ("καθότι", .cause), ("γάρ", .cause)
    , ("ἵνα", .purpose), ("ὅπως", .purpose), ("μήποτε", .lest)
    , ("ὥστε", .result), ("ἄρα", .result)
    , ("ὅτε", .temporal), ("ἕως", .until), ("πρίν", .before), ("ἄχρι", .until)
    , ("μέχρι(ς)", .until), ("ἡνίκα", .temporal)
    , ("ὡς", .comparison), ("καθώς", .comparison), ("ὥσπερ", .comparison)
    , ("καθάπερ", .comparison), ("ὡσεί", .comparison), ("καθό", .comparison)
    , ("πλήν", .exception)
      -- prepositions before an infinitive with the article
    , ("εἰς", .purpose), ("πρός", .purpose), ("διά", .cause), ("ἐν", .temporal)
    , ("μετά", .after), ("πρό", .before) ]
  simpleNeg := ["οὐ", "μή", "οὐχί", "οὔ"]
  compoundNeg :=
    ["οὐδέ", "μηδέ", "οὔτε", "μήτε", "οὐκέτι", "μηκέτι", "οὔπω", "μήπω", "οὐδέποτε",
     "μηδέποτε", "οὐδαμῶς", "μηδαμῶς", "οὐδέπω", "μήγε"]
  norLinks := ["οὐδέ", "μηδέ", "οὔτε", "μήτε"]
  orLinks := ["ἤ", "εἴτε"]
  quantAll := ["πᾶς", "ἅπας", "ἕκαστος"]
  quantNo := ["οὐδείς", "μηδείς"]
  quantSome := ["τις"]
  speechVerbs :=
    ["λέγω", "φημί", "λαλέω", "ἀποκρίνομαι", "γράφω", "κηρύσσω", "μαρτυρέω", "ἀπαγγέλλω",
     "ἀναγγέλλω", "καταγγέλλω", "διδάσκω", "ὁμολογέω", "ἀρνέομαι", "εὐαγγελίζω", "κράζω",
     "βοάω", "προφητεύω", "διαμαρτύρομαι", "φάσκω", "ἐρωτάω", "ἐπερωτάω", "παραγγέλλω",
     "κελεύω", "ἐντέλλομαι", "προλέγω", "ἐξομολογέω", "δηλόω", "ἀποφθέγγομαι"]
  factiveVerbs :=
    ["οἶδα", "γινώσκω", "ἐπιγινώσκω", "ὁράω", "βλέπω", "θεωρέω", "μνημονεύω",
     "μιμνῄσκομαι", "ἐπίσταμαι", "συνίημι", "ἀγνοέω"]
  beliefVerbs :=
    ["νομίζω", "δοκέω", "πιστεύω", "πείθω", "λογίζομαι", "ἡγέομαι", "ὑπολαμβάνω", "οἶμαι",
     "κρίνω", "ὑπονοέω"]
  desireVerbs :=
    ["θέλω", "βούλομαι", "ἐλπίζω", "ζητέω", "αἰτέω", "δέομαι", "προσεύχομαι", "εὔχομαι",
     "ἐπιθυμέω", "φοβέομαι", "παρακαλέω"]
  oathVerbs := ["ὀμνύω", "ὁρκίζω", "ἐπαγγέλλομαι"]
  modalVerbs :=
    [ ("δύναμαι", .ability), ("ἰσχύω", .ability), ("δεῖ", .necessity), ("ὀφείλω", .obligation)
    , ("ἔξεστι(ν)", .permission) ]
  stativeNow := ["οἶδα", "ἵστημι", "πείθω", "μιμνῄσκομαι"]
  relations :=
    [ ("γάρ", .reason)
    , ("οὖν", .inference), ("ἄρα", .inference), ("διό", .inference), ("ὥστε", .inference)
    , ("τοίνυν", .inference), ("διόπερ", .inference), ("τοιγαροῦν", .inference)
    , ("ὅθεν", .inference), ("οὐκοῦν", .inference)
    , ("ἀλλά", .contrast), ("δέ", .contrast), ("πλήν", .contrast), ("μέντοι", .contrast)
    , ("καίτοι", .contrast)
    , ("καί", .addition), ("τέ", .addition), ("μέν", .addition)
    , ("ἤ", .alternative) ]
  solemn := ["ἀμήν", "ναί"]
  expectYes := ["οὐ", "οὐχί", "οὐκοῦν", "οὔ"]
  expectNo := ["μή", "μήτι"]
  contentLinks := ["ὅτι", "ἵνα", "ὡς", "πῶς", "εἰ", "μή", "ὅπως", "μήποτε"]
  questionParticles := ["ἆρα"]
  whWords := ["πῶς", "ποῦ", "πότε", "πόθεν", "ποῖος", "πόσος", "ποταπός", "πηλίκος",
              "ἱνατί", "ποσάκις"]
  speechSequence := false
  quoteVerbs := ["λέγω", "φημί", "ἀποκρίνομαι"]
  focusAdverbs := ["καί", "μόνον", "γέ", "μέν", "δέ", "τέ"]
  emptyParticles := ["ἰδού", "ἴδε", "ἄν", "ἐάν", "δή", "ἀμήν", "ὦ"]
  onlyWords := ["μόνος"]
  indefiniteNames := ["εἷς", "ἄλλος", "ἕτερος"]
  beholdWords := ["ἰδού", "ἴδε"]
  futureFormulas :=
    [ ["ἡμέρα", "ἐκεῖνος"]  -- "in that day"
    , ["ἡμέρα", "ἔρχομαι"]  -- "days are coming"
    , ["ὥρα", "ἔρχομαι"] ]  -- "an hour is coming"
  oracleFormulas :=
    [ ["ὅδε", "λέγω"] ]     -- τάδε λέγει: "thus says"

/-- Biblical Hebrew and Aramaic. Lemmas are spelled as in MACULA Hebrew. -/
def hebrewLex : Lex where
  lang := .hebrew
  copula := "הָיָה"
  links :=
    [ ("אִם", .condReal), ("הֵן", .condReal)
    , ("לוּ", .condCounterfactual), ("לוּלֵא", .condCounterfactual)
    , ("כִּי", .cause), ("יַעַן", .cause), ("עֵקֶב", .cause)
    , ("לְמַעַן", .purpose), ("פֶּן", .lest), ("בְּ עָבוּר", .purpose)
    , ("כְּ אֲשֶׁר", .comparison)
    , ("עַד", .until), ("טֶרֶם", .before), ("בְּ טֶרֶם", .before)
    , ("אֲשֶׁר", .content)
    , ("בֵּלֶת", .exception), ("זוּלָה", .exception)
      -- prepositions before an infinitive construct
    , ("לְ", .purpose), ("בְּ", .temporal), ("כְּ", .temporal), ("עַל", .cause)
    , ("אַחַר", .after), ("אַחַר אֲשֶׁר", .after), ("עַד אֲשֶׁר", .until), ("מִן", .cause) ]
  simpleNeg := ["לֹא", "אַל", "לָא", "בַּל", "אַיִן", "בְּלִי", "אִין"]
  compoundNeg := []
  norLinks := []
  orLinks := ["אוֹ"]
  quantAll := ["כֹּל"]
  quantNo := []
  quantSome := []
  speechVerbs :=
    ["אָמַר", "דָבַר", "קָרָא", "עָנָה", "נָגַד", "צָוָה", "סָפַר", "כָּתַב", "נָבָא", "שָׁאַל",
     "אֲמַר", "צָעַק", "זָעַק"]
  factiveVerbs := ["יָדַע", "רָאָה", "זָכַר", "שָׁמַע", "בִּין"]
  beliefVerbs := ["חָשַׁב", "אָמַן"]
  desireVerbs := ["חָפֵץ", "אָבָה", "בָּקַשׁ", "יָרֵא", "קָוָה"]
  oathVerbs := ["שָׁבַע"]
  modalVerbs := [("יָכֹל", .ability)]
  stativeNow :=
    ["יָדַע", "אָהֵב", "שָׂנֵא", "זָכַר", "חָפֵץ", "בָּטַח", "יָרֵא", "גָּדַל", "קָטֹן", "זָקֵן",
     "מָלֵא", "כָּבֵד", "יָכֹל"]
  relations :=
    [ ("כִּי", .reason)
    , ("לָכֵן", .inference), ("עַל כֵּן", .inference), ("כֵּן", .inference)
    , ("אוּלָם", .contrast), ("אַךְ", .contrast), ("אֲבָל", .contrast)
    , ("וְ", .addition), ("גַּם", .addition), ("אַף", .addition)
    , ("אוֹ", .alternative)
    , ("וְ עַתָּה", .turn) ]
  solemn := ["אָמֵן"]
  expectYes := ["לֹא"]
  expectNo := []
  contentLinks := ["כִּי", "אֲשֶׁר", "אִם"]
  questionParticles := ["הֲ"]
  whWords := []
  speechSequence := true
  indefiniteNames := ["אֶחָד", "אַחֵר"]
  beholdWords := ["הִנֵּה", "הֵן"]
  futureFormulas :=
    [ ["יוֹם", "הוּא", "בְּ"]   -- "in that day"
    , ["יוֹם", "בּוֹא", "הִנֵּה"] -- "behold, days are coming"
    , ["אַחֲרִית", "יוֹם"] ]     -- "in the latter days"
  quoteVerbs := ["אָמַר", "אֲמַר"]
  quotative := ["אָמַר"]
  caseLinks := ["כִּי"]
  focusAdverbs := ["גַּם", "אַף", "רַק", "אַךְ"]
  emptyParticles := ["הִנֵּה", "הֵן", "נָא"]
  oracleFormulas :=
    [ ["כֹּה", "אָמַר", "יהוה"]            -- "thus says the LORD"
    , ["נְאֻם"]                            -- "utterance of the LORD"
    , ["דָּבָר", "יהוה", "הָיָה", "אֶל"]     -- "the word of the LORD came to"
    , ["חָזוֹן"]                           -- "vision"
    , ["אַחֲרִית", "יוֹם"] ]                  -- "in the latter days": opens a prediction

end TextLogic
