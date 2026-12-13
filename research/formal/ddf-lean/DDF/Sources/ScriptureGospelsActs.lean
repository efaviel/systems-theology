import DDF.Sources.Schema

/-!
# The Gospels and Acts

Greek excerpts follow Nestle-Aland, Novum Testamentum Graece, 28th ed.
(Deutsche Bibelgesellschaft, 2012). An ellipsis marks a break between excerpts
and square brackets retain the edition's textual uncertainty. Transliteration
uses ē and ō for eta and omega, writes iota subscript as i, and omits accents.
[Edition](https://www.die-bibel.de/bibel/NA28/JHN.1)

Manuscript notes identify the verse and the extent of each witness where it
matters. Sigla follow Gregory-Aland. See the transcriptions by Alan Bunning
and the Center for New Testament Restoration.
[Transcriptions](https://github.com/Center-for-New-Testament-Restoration/transcriptions)
-/

namespace DDF.Sources

namespace InternalScriptureGospelsActs1
def anchor (id bookName passage subject originalText transliteration : String)
    (keyTerms : List LexicalTerm) (witnesses : List TextualWitness)
    (genre addresseeScope : String) : SourceRecord :=
  { id, title := s!"{bookName} {passage} ({subject})"
    payload := .scripture {
      testament := "New Testament"
      bookName, passage
      language := OriginalLanguage.greek
      originalText, transliteration, keyTerms, witnesses, genre, addresseeScope } }

end InternalScriptureGospelsActs1
open InternalScriptureGospelsActs1

/-- Greek excerpts, lexical evidence and manuscript witnesses for each passage. -/
def gospelsActsSources : List SourceRecord := [
  -- The Word, divine authority and the Son of Man
  anchor "SRC.NT.JOHN.1.1-18" "John" "1:1-18"
    "The Word and the flesh"
    "Ἐν ἀρχῇ ἦν ὁ λόγος … θεὸς ἦν ὁ λόγος … ὁ λόγος σὰρξ ἐγένετο"
    "En archēi ēn ho logos … theos ēn ho logos … ho logos sarx egeneto"
    [⟨"λόγος", "logos",
       "Nominative masculine singular. The article marks the subject of ἦν in John 1:1.",
       ["word", "speech", "account"]⟩,
     ⟨"θεός", "theos",
       "Nominative masculine singular. The predicate precedes ἦν without an article in John 1:1.",
       ["God", "a god", "deity"]⟩,
     ⟨"σάρξ", "sarx",
       "Nominative feminine singular. Predicate complement of ἐγένετο in John 1:14.",
       ["flesh", "embodied human existence"]⟩,
     ⟨"μονογενής", "monogenēs",
       "Nominative masculine singular in John 1:18, describing the unique one in relation to the Father.",
       ["one and only", "unique", "only child"]⟩]
    [⟨"NA28",
       "John 1:18 prints μονογενὴς θεός. The predicate in John 1:1 and the incarnation clause in John 1:14 occur at separate points in the prologue.",
       "The noun and article in John 1:18 vary."⟩,
     ⟨"P66",
       "The papyrus has the God reading without the article before μονογενής in John 1:18.",
       "Supports the wording printed in NA28."⟩,
     ⟨"P75",
       "The papyrus reads ὁ μονογενὴς θεός with the article in John 1:18.",
       "Agrees on the noun while differing on the article."⟩,
     ⟨"Alexandrinus (A)",
       "The codex reads ὁ μονογενὴς υἱός in John 1:18.",
       "An alternative noun explicitly identifies the Son."⟩]
    "Literary prologue with poetic parallelism and testimony"
    "The narrator addresses Gospel readers. The first-person plural in John 1:14 voices the testimony of those who beheld the Word's glory.",
  anchor "SRC.NT.JOHN.5.17-29" "John" "5:17-29"
    "The Son gives life and judges"
    "τὴν κρίσιν πᾶσαν δέδωκεν τῷ υἱῷ"
    "tēn krisin pasan dedōken tōi huiōi"
    [⟨"κρίσις", "krisis",
       "Accusative feminine singular, qualified by πᾶσαν as the object of the Father's gift.",
       ["judgment", "adjudication", "verdict"]⟩,
     ⟨"δίδωμι", "didōmi",
       "δέδωκεν is perfect active indicative, third singular. The grant has the Son as its dative recipient.",
       ["give", "grant", "entrust"]⟩]
    [⟨"NA28",
       "John 5:22 gives the Father as giver and the Son as recipient. John 5:23 sets the honor paid to the Son beside that paid to the Father.",
       "Both grant and honor belong to the printed argument."⟩,
     ⟨"P66",
       "John 5:22 preserves the perfect verb of giving with all judgment as its object.",
       "The central grant is attested in papyrus."⟩]
    "Dispute discourse following a Sabbath healing"
    "Jesus answers his opponents in Jerusalem. He speaks about his relation to the Father and about those who will hear his voice.",
  anchor "SRC.NT.JOHN.8.58" "John" "8:58"
    "Before Abraham"
    "πρὶν Ἀβραὰμ γενέσθαι ἐγὼ εἰμί"
    "prin Abraam genesthai egō eimi"
    [⟨"γίνομαι", "ginomai",
       "γενέσθαι is an aorist middle infinitive after πρίν, with Abraham as its subject.",
       ["come into being", "become", "arise"]⟩,
     ⟨"εἰμί", "eimi",
       "First singular present indicative with the explicit pronoun ἐγώ and no expressed predicate complement.",
       ["be", "exist", "be the one in question"]⟩]
    [⟨"NA28",
       "The saying puts an infinitive of coming to be alongside a present-tense self-declaration.",
       "The juxtaposition is present in the critical text."⟩,
     ⟨"P75",
       "The papyrus has the Abraham clause and the first-person present εἰμί.",
       "Both verb forms are attested together."⟩]
    "Solemn pronouncement in a temple dispute"
    "Jesus answers interlocutors who have asked how he could have seen Abraham. The narrative then describes their attempt to stone him.",
  anchor "SRC.NT.JOHN.10.28-38" "John" "10:28-38"
    "The Father and the Son keep the sheep"
    "ἐγὼ καὶ ὁ πατὴρ ἕν ἐσμεν"
    "egō kai ho patēr hen esmen"
    [⟨"εἷς", "heis",
       "ἕν is nominative neuter singular used predicatively with the coordinated personal subjects.",
       ["one", "a unity"]⟩,
     ⟨"εἰμί", "eimi",
       "ἐσμεν is present indicative, first plural. Jesus speaks of himself and the Father together.",
       ["be", "stand in a stated relation"]⟩]
    [⟨"NA28",
       "In John 10:29 the neuter wording makes the Father's gift the object of comparison. A masculine relative and comparative in other witnesses make the Father himself greater than all.",
       "The competing constructions precede the unity saying in John 10:30."⟩,
     ⟨"P66",
       "John 10:30 has a neuter predicate for one and a plural verb for the Father and Jesus.",
       "The syntax of the unity saying is directly attested."⟩]
    "Shepherd discourse and scriptural defense"
    "Jesus speaks to questioners at the festival of Dedication in Jerusalem. A dispute over blasphemy follows his promise to the sheep.",
  anchor "SRC.NT.JOHN.14.6-11" "John" "14:6-11"
    "Seeing Jesus and seeing the Father"
    "ὁ ἑωρακὼς ἐμὲ ἑώρακεν τὸν πατέρα"
    "ho heōrakōs eme heōraken ton patera"
    [⟨"ὁράω", "horaō",
       "ἑωρακώς is a perfect active participle, nominative masculine singular. ἑώρακεν is the corresponding third singular perfect indicative.",
       ["see", "perceive", "recognize"]⟩,
     ⟨"πατήρ", "patēr",
       "πατέρα is accusative masculine singular, the object of the second verb of seeing.",
       ["father", "parent", "the Father of Jesus"]⟩]
    [⟨"NA28",
       "John 14:9 answers Philip's request to see the Father. John 14:10 explains the saying by referring to the Father's indwelling and works.",
       "The two statements share an immediate discourse context."⟩,
     ⟨"P75",
       "John 14:9 adds καί before the second object, giving the sense of having seen the Father also.",
       "Both acts of seeing remain linked."⟩]
    "Farewell discourse with disciple questions"
    "Jesus answers Thomas about the way to the Father and Philip about seeing the Father, in the presence of the other disciples.",
  anchor "SRC.NT.JOHN.20.28" "John" "20:28"
    "Thomas addresses the risen Jesus"
    "ὁ κύριός μου καὶ ὁ θεός μου"
    "ho kyrios mou kai ho theos mou"
    [⟨"κύριος", "kyrios",
       "Nominative masculine singular with an article, functioning as address. The enclitic μου is possessive.",
       ["lord", "master", "sovereign"]⟩,
     ⟨"θεός", "theos",
       "Nominative masculine singular with its own article and possessive μου, coordinated with κύριος.",
       ["God", "deity", "a god"]⟩]
    [⟨"NA28",
       "The speech introduction says that Thomas answered and spoke to him. The two titles follow in a single utterance.",
       "The narrative identifies the person addressed."⟩,
     ⟨"Vaticanus (B)",
       "The codex has both titles, each with an article and the first-person possessive.",
       "The two-part address is attested."⟩]
    "Recognition scene and direct confession"
    "Thomas speaks to Jesus during the second appearance to the gathered disciples. Jesus then speaks about those who believe without seeing.",
  anchor "SRC.NT.MARK.2.5-12" "Mark" "2:5-12"
    "Authority to forgive sins"
    "ἐξουσίαν ἔχει ὁ υἱὸς τοῦ ἀνθρώπου ἀφιέναι ἁμαρτίας"
    "exousian echei ho huios tou anthrōpou aphienai hamartias"
    [⟨"ἐξουσία", "exousia",
       "ἐξουσίαν is accusative feminine singular, the object of ἔχει. The infinitive specifies what the authority permits.",
       ["authority", "right", "jurisdiction"]⟩,
     ⟨"ἀφίημι", "aphiēmi",
       "ἀφιέναι is a present active infinitive with sins as its accusative object.",
       ["release", "remit a debt", "forgive"]⟩]
    [⟨"NA28",
       "Mark 2:10 puts the reference to earth after forgiving sins. The spoken healing in Mark 2:11 supplies the visible sign.",
       "The authority saying and the healing are linked."⟩,
     ⟨"Sinaiticus (א)",
       "The codex places the phrase about earth before the infinitive for forgiving in Mark 2:10.",
       "Word order differs while the subject and authority remain explicit."⟩]
    "Healing narrative with a controversy pronouncement"
    "Jesus speaks to the paralytic and responds to the scribes' inward objection in a crowded house at Capernaum.",
  anchor "SRC.NT.MATT.11.27" "Matthew" "11:27"
    "Reciprocal knowledge and revelation"
    "Πάντα μοι παρεδόθη ὑπὸ τοῦ πατρός μου"
    "Panta moi paredothē hypo tou patros mou"
    [⟨"παραδίδωμι", "paradidōmi",
       "παρεδόθη is aorist passive indicative, third singular with the neuter plural subject Πάντα. The Father is the expressed agent.",
       ["hand over", "entrust", "deliver"]⟩,
     ⟨"ἐπιγινώσκω", "epiginōskō",
       "ἐπιγινώσκει is present active indicative, third singular, used in both directions of the Father and Son knowledge saying.",
       ["recognize", "know", "know accurately"]⟩]
    [⟨"NA28",
       "The saying moves from a grant of all things to exclusive reciprocal knowledge and the Son's choice to reveal.",
       "Grant and revelation occur within the same saying."⟩,
     ⟨"Vaticanus (B)",
       "The codex has the passive of handing over and both exceptions naming the knower of Father or Son.",
       "The reciprocal structure is attested."⟩]
    "Revelatory saying following thanksgiving"
    "After addressing the Father, Jesus speaks about the Son and those to whom the Son chooses to reveal the Father.",
  anchor "SRC.NT.MATT.28.18-20" "Matthew" "28:18-20"
    "Authority and the commission to disciple"
    "ἐδόθη μοι πᾶσα ἐξουσία"
    "edothē moi pasa exousia"
    [⟨"δίδωμι", "didōmi",
       "ἐδόθη is aorist passive indicative, third singular. The dative μοι names Jesus as recipient.",
       ["give", "grant", "confer"]⟩,
     ⟨"ἐξουσία", "exousia",
       "Nominative feminine singular, modified by πᾶσα. Heaven and earth specify the reach of the authority.",
       ["authority", "right to act", "jurisdiction"]⟩,
     ⟨"μαθητεύω", "mathēteuō",
       "μαθητεύσατε in Matthew 28:19 is aorist active imperative, second plural, governing all the nations.",
       ["make disciples", "train as disciples"]⟩]
    [⟨"NA28",
       "Matthew 28:19 gives the singular name followed by Father, Son and Holy Spirit in the baptismal commission.",
       "The threefold wording is printed in full."⟩,
     ⟨"Sinaiticus (א)",
       "Matthew 28:19 includes all three designations following the singular name.",
       "The threefold formula has direct Greek manuscript support."⟩]
    "Resurrection appearance and mission commission"
    "The risen Jesus addresses the eleven on a mountain in Galilee. All nations are the object of their disciple-making commission.",
  anchor "SRC.NT.MARK.10.45" "Mark" "10:45"
    "The Son of Man gives his life"
    "δοῦναι τὴν ψυχὴν αὐτοῦ λύτρον ἀντὶ πολλῶν"
    "dounai tēn psychēn autou lytron anti pollōn"
    [⟨"λύτρον", "lytron",
       "Accusative neuter singular in apposition to the life given. The noun denotes the means or price of release.",
       ["ransom", "price of release"]⟩,
     ⟨"ἀντί", "anti",
       "Preposition governing the genitive plural πολλῶν. It marks an exchange or substitution relation.",
       ["in place of", "in exchange for"]⟩,
     ⟨"ψυχή", "psychē",
       "ψυχήν is accusative feminine singular, the object of the infinitive δοῦναι.",
       ["life", "self", "soul"]⟩]
    [⟨"NA28",
       "The ransom phrase ends a saying that first describes the Son of Man's coming to serve. No recipient of a payment is named.",
       "Both service and exchange language are present."⟩,
     ⟨"Vaticanus (B)",
       "The codex preserves the ransom noun followed by ἀντί and the genitive plural.",
       "The construction for the many is attested."⟩]
    "Ransom saying in instruction on leadership"
    "Jesus calls the Twelve together after the request of James and John, addressing their rivalry over rank and rule.",
  anchor "SRC.NT.MARK.14.61-64" "Mark" "14:61-64"
    "The Son of Man before the council"
    "ἐκ δεξιῶν καθήμενον τῆς δυνάμεως καὶ ἐρχόμενον μετὰ τῶν νεφελῶν"
    "ek dexiōn kathēmenon tēs dynameōs kai erchomenon meta tōn nephelōn"
    [⟨"κάθημαι", "kathēmai",
       "καθήμενον is a present middle participle, accusative masculine singular, describing the Son of Man seated at the right hand.",
       ["sit", "be seated", "occupy a seat"]⟩,
     ⟨"δύναμις", "dynamis",
       "δυνάμεως is genitive feminine singular. The Power functions as a reverential designation for God.",
       ["power", "might", "the Power"]⟩,
     ⟨"νεφέλη", "nephelē",
       "νεφελῶν is genitive feminine plural after μετά, part of the cloud-coming image.",
       ["cloud", "mass of clouds"]⟩]
    [⟨"NA28",
       "Mark 14:62 links the right hand of Power with the clouds of heaven in the reply to the high priest.",
       "Both scriptural images occur in sequence."⟩,
     ⟨"Sinaiticus (א)",
       "The reply begins with a direct affirmation and proceeds to both the seating and coming participles.",
       "The paired images are attested in the trial speech."⟩]
    "Judicial interrogation and apocalyptic pronouncement"
    "Jesus answers the high priest, then addresses the council in the plural. The council interprets his words as blasphemy.",

  -- Kingdom ethics, protection of the vulnerable, and communal judgment
  anchor "SRC.NT.MATT.5.3-48" "Matthew" "5:3-48"
    "Blessing, retaliation and enemy love"
    "ἀγαπᾶτε τοὺς ἐχθροὺς ὑμῶν καὶ προσεύχεσθε ὑπὲρ τῶν διωκόντων ὑμᾶς"
    "agapate tous echthrous hymōn kai proseuchesthe hyper tōn diōkontōn hymas"
    [⟨"ἀγαπάω", "agapaō",
       "ἀγαπᾶτε is present active imperative, second plural, with enemies as the direct object.",
       ["love", "cherish", "show concern for"]⟩,
     ⟨"διώκω", "diōkō",
       "διωκόντων is a present active participle, genitive masculine plural after ὑπέρ, identifying the persecutors as beneficiaries of prayer.",
       ["pursue", "persecute", "harass"]⟩]
    [⟨"NA28",
       "Matthew 5:44 joins loving enemies to praying for persecutors. Some witnesses expand the instructions with blessing and doing good, as in Luke 6:27-28.",
       "The expansion affects the list of actions."⟩,
     ⟨"Sinaiticus (א)",
       "The codex gives the shorter sequence of loving enemies and praying for persecutors.",
       "Both core directives are present."⟩]
    "Beatitudes and antithetical instruction in the Sermon on the Mount"
    "Jesus teaches the disciples in the hearing of the crowds, extending obligations of love to enemies and persecutors.",
  anchor "SRC.NT.MATT.18.6-10" "Matthew" "18:6-10"
    "The little ones and the danger of causing a fall"
    "σκανδαλίσῃ ἕνα τῶν μικρῶν τούτων τῶν πιστευόντων εἰς ἐμέ"
    "skandalisēi hena tōn mikrōn toutōn tōn pisteuontōn eis eme"
    [⟨"σκανδαλίζω", "skandalizō",
       "σκανδαλίσῃ is aorist active subjunctive, third singular, in an indefinite relative clause with ἄν.",
       ["cause to stumble", "entice to sin", "bring to a fall"]⟩,
     ⟨"μικρός", "mikros",
       "μικρῶν is genitive masculine plural, used substantivally after ἕνα. The following participle describes the little ones as believers.",
       ["small", "little", "of low standing"]⟩]
    [⟨"NA28",
       "Matthew 18:6 qualifies the little ones by their faith. Matthew 18:10 repeats the designation in the warning against contempt.",
       "Both occurrences belong to the warning."⟩,
     ⟨"Vaticanus (B)",
       "The codex preserves the believing qualifier in Matthew 18:6 and the command against despising one of these in Matthew 18:10.",
       "The descriptions of the protected group are attested."⟩]
    "Community instruction with a warning and a child as exemplar"
    "Jesus addresses disciples who had asked about greatness. A child has just been placed among them, and the warning names little ones who believe in him.",
  anchor "SRC.NT.MATT.18.15-17" "Matthew" "18:15-17"
    "Reproof, witnesses and the assembly"
    "ἔλεγξον αὐτὸν μεταξὺ σοῦ καὶ αὐτοῦ μόνου"
    "elenxon auton metaxy sou kai autou monou"
    [⟨"ἐλέγχω", "elenchō",
       "ἔλεγξον is aorist active imperative, second singular. The object is the offending brother.",
       ["reprove", "expose a fault", "convince"]⟩,
     ⟨"μόνος", "monos",
       "μόνου is genitive masculine singular agreeing with αὐτοῦ, restricting the first conversation to the two parties.",
       ["alone", "only", "by oneself"]⟩,
     ⟨"ἐκκλησία", "ekklēsia",
       "ἐκκλησίᾳ in Matthew 18:17 is dative feminine singular, the recipient of the final report.",
       ["assembly", "congregation", "gathered community"]⟩]
    [⟨"NA28",
       "Matthew 18:15 brackets εἰς σέ, meaning against you. Both forms of the opening lead into escalation to witnesses and the assembly.",
       "The initial description of the offense is textually uncertain."⟩,
     ⟨"Sinaiticus (א)",
       "The opening condition omits the words against you, as does Vaticanus (B).",
       "Attests the shorter description of the offense."⟩,
     ⟨"Bezae (D)",
       "The opening condition includes the second-person phrase after the verb for sinning.",
       "Attests the expressly personal wording."⟩]
    "Conditional instructions for addressing an offense within the community"
    "Jesus addresses disciples about an offending brother, then additional witnesses and the assembly. The stated aim of the first approach is recovering the brother.",
  anchor "SRC.NT.MATT.23.23" "Matthew" "23:23"
    "The weightier matters of the law"
    "τὰ βαρύτερα τοῦ νόμου, τὴν κρίσιν καὶ τὸ ἔλεος καὶ τὴν πίστιν"
    "ta barytera tou nomou, tēn krisin kai to eleos kai tēn pistin"
    [⟨"βαρύς", "barys",
       "βαρύτερα is accusative neuter plural comparative, used substantivally for the weightier requirements.",
       ["heavy", "weighty", "important"]⟩,
     ⟨"κρίσις", "krisis",
       "κρίσιν is accusative feminine singular, the first item explaining the weightier matters.",
       ["judgment", "justice", "fair adjudication"]⟩,
     ⟨"πίστις", "pistis",
       "πίστιν is accusative feminine singular, coordinated with justice and mercy.",
       ["faith", "trust", "fidelity"]⟩]
    [⟨"NA28",
       "The triad follows the critique of herb tithes. The closing clause also commends attending to the other duties.",
       "The comparison of obligations is explicit."⟩,
     ⟨"Vaticanus (B)",
       "The codex preserves all three terms and the closing injunction concerning the other duties.",
       "The ordering of justice, mercy and faithfulness is attested."⟩]
    "Prophetic woe in a public controversy discourse"
    "The woe addresses scribes and Pharisees in the hearing of crowds and disciples. It criticizes a particular ordering of religious duties.",
  anchor "SRC.NT.MATT.25.31-40" "Matthew" "25:31-40"
    "The king and the least of his siblings"
    "ἑνὶ τούτων τῶν ἀδελφῶν μου τῶν ἐλαχίστων, ἐμοὶ ἐποιήσατε"
    "heni toutōn tōn adelphōn mou tōn elachistōn, emoi epoiēsate"
    [⟨"ἀδελφός", "adelphos",
       "ἀδελφῶν is genitive masculine plural in a partitive phrase with ἑνί. The king calls these people his siblings.",
       ["brother", "sibling", "fellow member"]⟩,
     ⟨"ἐλάχιστος", "elachistos",
       "ἐλαχίστων is a superlative adjective, genitive masculine plural, qualifying the siblings.",
       ["least", "smallest", "of lowest standing"]⟩]
    [⟨"NA28",
       "Matthew 25:40 calls the recipients the king's siblings. The parallel reply in Matthew 25:45 retains the least designation.",
       "The kinship term is explicit in the positive verdict."⟩,
     ⟨"Sinaiticus (א)",
       "The codex includes the king's possessive with his siblings and the superlative describing them.",
       "The expression whose referent is disputed is attested."⟩]
    "Eschatological judgment scene with a royal dialogue"
    "Jesus teaches his disciples. Within the scene all the nations are gathered and the king addresses those at his right about people they aided.",
  anchor "SRC.NT.LUKE.4.1-13" "Luke" "4:1-13"
    "The tested Son in the wilderness"
    "εἰ υἱὸς εἶ τοῦ θεοῦ … Γέγραπται ὅτι οὐκ ἐπ’ ἄρτῳ μόνῳ ζήσεται ὁ ἄνθρωπος … Γέγραπται … γέγραπται γὰρ … Εἴρηται· Οὐκ ἐκπειράσεις κύριον τὸν θεόν σου … ἄχρι καιροῦ"
    "ei huios ei tou theou … gegraptai hoti ouk ep’ artō monō zēsetai ho anthrōpos … gegraptai … gegraptai gar … eirētai, ouk ekpeiraseis kyrion ton theon sou … achri kairou"
    [⟨"εἰ υἱὸς εἶ", "ei huios ei", "Conditional with present indicative at vv. 3 and 9, echoing 3:22 and 3:38", ["if you are Son"]⟩,
     ⟨"γέγραπται / εἴρηται", "gegraptai / eirētai", "Third singular perfect passives. Jesus cites Deuteronomy twice with the first. The tester uses it for Ps 90 LXX before Jesus answers with the second.", ["it stands written", "it has been said"]⟩,
     ⟨"ἄχρι καιροῦ", "achri kairou", "Preposition and temporal genitive in v. 13", ["until an opportune time"]⟩]
    [⟨"NA28 / SBLGNT / Sinaiticus (01) / Vaticanus (03)",
      "The shorter early text in v. 4 ends with ὁ ἄνθρωπος. The longer continuation about every word of God resembles Deut 8:3 and Matt 4:4.",
      "P4 and P75 both break off at Luke 4:2 in this unit. Neither can decide the reading at 4:4."⟩]
    "Wilderness testing and competing scriptural appeals"
    "Luke's reader can compare bread shared in 9:16, trials and a kingdom in 22:28-30 and the repeated challenges to save oneself in 23:35-39.",
  anchor "SRC.NT.LUKE.4.18-19" "Luke" "4:18-19"
    "Release in the Nazareth proclamation"
    "ἀποστεῖλαι τεθραυσμένους ἐν ἀφέσει"
    "aposteilai tethrausmenous en aphesei"
    [⟨"θραύω", "thrauō",
       "τεθραυσμένους is a perfect passive participle, accusative masculine plural. It names people in the resulting condition of having been crushed.",
       ["break", "crush", "oppress"]⟩,
     ⟨"ἄφεσις", "aphesis",
       "ἀφέσει is dative feminine singular after ἐν. The same noun appears as the proclaimed release earlier in Luke 4:18.",
       ["release", "remission", "forgiveness"]⟩]
    [⟨"NA28",
       "The synagogue reading combines language of Isaiah 61:1-2 and Isaiah 58:6. Other copies add the healing of the brokenhearted from Isaiah 61:1.",
       "The release of the oppressed belongs to the shorter text as well."⟩,
     ⟨"Vaticanus (B)",
       "The codex has the phrase about sending the crushed away in release and omits the additional healing phrase.",
       "The excerpt is attested in the shorter reading."⟩]
    "Prophetic citation within a synagogue reading and inaugural address"
    "Jesus reads Isaiah to the Nazareth assembly. The commission in the citation names the poor, captives, blind and oppressed.",
  anchor "SRC.NT.LUKE.10.25-37" "Luke" "10:25-37"
    "The Samaritan's mercy"
    "ὁ ποιήσας τὸ ἔλεος μετ’ αὐτοῦ"
    "ho poiēsas to eleos met’ autou"
    [⟨"ποιέω", "poieō",
       "ποιήσας is an aorist active participle, nominative masculine singular with an article. It identifies the person by his deed.",
       ["do", "make", "perform"]⟩,
     ⟨"ἔλεος", "eleos",
       "Accusative neuter singular in the idiom for showing mercy to someone.",
       ["mercy", "compassion", "practical kindness"]⟩]
    [⟨"NA28",
       "Luke 10:36 asks which of the three became a neighbor. The legal expert answers by identifying the one who practiced mercy.",
       "The direction of the closing question is explicit."⟩,
     ⟨"P45",
       "The partially preserved text of Luke 10:37 contains the Samaritan's act of mercy in the expert's answer.",
       "Papyrus evidence reaches the closing exchange."⟩,
     ⟨"P75",
       "The papyrus preserves the expression for doing mercy with the injured man.",
       "The identifying deed has a second papyrus witness."⟩]
    "Legal dialogue enclosing an example story"
    "Jesus answers a legal expert asking about eternal life and the scope of neighbor love. Within the story a Samaritan cares for an injured traveler.",
  anchor "SRC.NT.LUKE.12.47-48" "Luke" "12:47-48"
    "Accountability for knowledge and entrustment"
    "ᾧ ἐδόθη πολύ, πολὺ ζητηθήσεται παρ’ αὐτοῦ"
    "hōi edothē poly, poly zētēthēsetai par’ autou"
    [⟨"δίδωμι", "didōmi",
       "ἐδόθη is aorist passive indicative, third singular. The dative relative marks the one to whom much was given.",
       ["give", "grant", "entrust"]⟩,
     ⟨"ζητέω", "zēteō",
       "ζητηθήσεται is future passive indicative, third singular, with παρά naming the person from whom much will be required.",
       ["seek", "ask for", "require"]⟩]
    [⟨"NA28",
       "Luke 12:47-48 distinguishes servants according to knowledge before the maxim distinguishes them according to what they received.",
       "Both comparisons occur in the printed unit."⟩,
     ⟨"P75",
       "The papyrus preserves both uses of much and the future passive of requiring in Luke 12:48.",
       "The maxim of proportionate accountability is attested."⟩]
    "Interpretation of a household stewardship parable"
    "Jesus answers Peter's question about the audience of the preceding parable. The illustrated cases distinguish servants with different knowledge and responsibilities.",
  anchor "SRC.NT.LUKE.17.1-4" "Luke" "17:1-4"
    "Stumbling, repentance and repeated forgiveness"
    "ἐὰν μετανοήσῃ ἄφες αὐτῷ"
    "ean metanoēsēi aphes autōi"
    [⟨"μετανοέω", "metanoeō",
       "μετανοήσῃ is aorist active subjunctive, third singular, in the condition introduced by ἐάν.",
       ["repent", "change one's mind", "turn from wrongdoing"]⟩,
     ⟨"ἀφίημι", "aphiēmi",
       "ἄφες is aorist active imperative, second singular. The dative identifies the person to be forgiven.",
       ["release", "remit", "forgive"]⟩,
     ⟨"ἐπιτιμάω", "epitimaō",
       "ἐπιτίμησον in Luke 17:3 is aorist active imperative, second singular, introducing the duty to rebuke the wrong.",
       ["rebuke", "reprove", "censure"]⟩]
    [⟨"NA28",
       "Luke 17:3 joins reproof to conditional forgiveness. Luke 17:4 specifies repeated wrong against you and repeated return.",
       "The two instructions can be located separately."⟩,
     ⟨"Vaticanus (B)",
       "The codex has the condition of repentance and the imperative of forgiveness in Luke 17:3.",
       "Both the condition and the commanded response are attested."⟩]
    "Discipleship sayings on stumbling and repeated wrongdoing"
    "Jesus speaks to his disciples about harm to little ones and the response to a fellow disciple who sins and returns professing repentance.",
  anchor "SRC.NT.JOHN.8.31-32" "John" "8:31-32"
    "Abiding, truth and freedom"
    "ἡ ἀλήθεια ἐλευθερώσει ὑμᾶς"
    "hē alētheia eleutherōsei hymas"
    [⟨"ἀλήθεια", "alētheia",
       "Nominative feminine singular, the subject of the future verb. It repeats the preceding object of knowing.",
       ["truth", "truthfulness", "what is true"]⟩,
     ⟨"ἐλευθερόω", "eleutheroō",
       "ἐλευθερώσει is future active indicative, third singular. Its object is the plural audience.",
       ["set free", "liberate", "emancipate"]⟩]
    [⟨"NA28",
       "John 8:31 conditions discipleship on remaining in Jesus' word before John 8:32 speaks of knowing the truth and liberation.",
       "The promise has a stated discipleship context."⟩,
     ⟨"P66",
       "The papyrus gives truth as the grammatical subject of the future verb for liberation.",
       "The relation of agent to beneficiaries is attested."⟩]
    "Conditional discipleship saying in a public dispute"
    "Jesus addresses Jewish interlocutors described as having believed him. The following exchange takes up enslavement to sin.",
  anchor "SRC.NT.ACTS.15.1-29" "Acts" "15:1-29"
    "Deliberation and the Jerusalem letter"
    "ἔδοξεν γὰρ τῷ πνεύματι τῷ ἁγίῳ καὶ ἡμῖν"
    "edoxen gar tōi pneumati tōi hagiōi kai hēmin"
    [⟨"δοκέω", "dokeō",
       "ἔδοξεν is aorist active indicative, third singular, used impersonally with dative participants in a resolution formula.",
       ["seem good", "resolve", "judge fitting"]⟩,
     ⟨"πνεῦμα", "pneuma",
       "πνεύματι is dative neuter singular. The Holy Spirit and the first-person plural ἡμῖν are coordinated in Acts 15:28.",
       ["spirit", "breath", "the Spirit"]⟩,
     ⟨"βάρος", "baros",
       "Accusative neuter singular in Acts 15:28, the object of imposing in the clause limiting further demands.",
       ["weight", "load", "burden"]⟩]
    [⟨"NA28 / Sinaiticus (א) / Alexandrinus (A) / Vaticanus (B)",
       "In Acts 15:23 the senders are οἱ ἀπόστολοι καὶ οἱ πρεσβύτεροι ἀδελφοί. The apostles and elders are described as brothers. The Byzantine text has καὶ οἱ ἀδελφοί after the elders, making the brothers a third group of senders.",
       "The whole assembly joins in choosing messengers in 15:22. The sender formula in 15:23 varies."⟩,
     ⟨"P45",
       "In Acts 15:20 P45 gives three prohibitions. It retains pollution from idols, strangled meat and blood, and omits πορνεία. Its surviving text lacks 15:29.",
       "P45 attests only the first of the two lists."⟩,
     ⟨"Vaticanus (B)",
       "The codex includes the resolution formula in Acts 15:28 and all four restrictions in Acts 15:29.",
       "Attests the four-item decree."⟩,
     ⟨"Bezae (D)",
       "Acts 15:29 omits the restriction on strangled meat and adds a negative form of the Golden Rule.",
       "The contents of the decree vary in this witness."⟩]
    "Council narrative incorporating speeches, Scripture and an official letter"
    "Apostles and elders deliberate in Jerusalem with the assembly present. The letter addresses Gentile believers in Antioch, Syria and Cilicia.",

  -- Eyewitnesses, inquiry and resurrection
  anchor "SRC.NT.LUKE.1.1-4" "Luke" "1:1-4"
    "Eyewitness tradition and an orderly account"
    "αὐτόπται καὶ ὑπηρέται … παρηκολουθηκότι ἄνωθεν πᾶσιν ἀκριβῶς"
    "autoptai kai hypēretai … parēkolouthēkoti anōthen pasin akribōs"
    [⟨"αὐτόπτης", "autoptēs",
       "αὐτόπται is nominative masculine plural, describing those who handed down the tradition from the beginning.",
       ["eyewitness", "one who sees for oneself"]⟩,
     ⟨"παρακολουθέω", "parakoloutheō",
       "παρηκολουθηκότι is a perfect active participle, dative masculine singular, describing the writer whose decision is expressed by κἀμοί.",
       ["follow closely", "trace the course of", "investigate"]⟩,
     ⟨"καθεξῆς", "kathexēs",
       "Adverb in Luke 1:3 modifying the proposed writing and describing its arrangement.",
       ["in sequence", "in order", "successively"]⟩]
    [⟨"NA28",
       "Luke 1:2 identifies the transmitters in the plural. Luke 1:3 introduces the writer's own undertaking in the singular.",
       "The two grammatical roles are distinguishable."⟩,
     ⟨"Sinaiticus (א) / Alexandrinus (A) / Vaticanus (B)",
       "These codices preserve the preface, including the eyewitnesses in 1:2 and the writer's account of inquiry in 1:3.",
       "The transition from transmitters to writer is preserved."⟩,
     ⟨"P4 / P75 / Ephraemi Rescriptus (C)",
       "P4 begins at Luke 1:58. P75 also lacks the preface. C begins partway through 1:2.",
       "Of these witnesses, only C preserves any of 1:1-4."⟩,
     ⟨"Bezae (D)",
       "In 1:2 D has καθά where NA28 reads καθώς. In 1:4 D has περὶ τῶν where NA28 reads περὶ ὧν.",
       "D varies in both the transmission clause and the purpose clause."⟩]
    "Formal historiographical preface and dedication"
    "The writer addresses Theophilus, already instructed in these matters. Earlier narrators and those who transmitted eyewitness testimony are distinguished in the preface.",
  anchor "SRC.NT.LUKE.24.36-43" "Luke" "24:36-43"
    "Hands, feet and the shared sight of eating"
    "ψηλαφήσατέ με καὶ ἴδετε"
    "psēlaphēsate me kai idete"
    [⟨"ψηλαφάω", "psēlaphaō",
       "ψηλαφήσατε is aorist active imperative, second plural. The following με makes Jesus himself the object of touch.",
       ["feel", "handle", "explore by touch"]⟩,
     ⟨"ὁράω", "horaō",
       "ἴδετε is the second plural aorist active imperative from the suppletive stem ἰδ-. It coordinates sight with touch.",
       ["see", "look at", "perceive"]⟩,
     ⟨"ὀστέον", "osteon",
       "ὀστέα is accusative neuter plural in Luke 24:39, coordinated with flesh in the explanation of bodily presence.",
       ["bone", "skeletal bone"]⟩]
    [⟨"NA28",
       "Luke 24:39 issues the invitation. Luke 24:40 describes a display of hands and feet. Luke 24:42 mentions broiled fish, to which some copies add honeycomb.",
       "The invitation and eating scene are present in the shorter food description."⟩,
     ⟨"P75",
       "The papyrus includes the invitation in Luke 24:39 and the display in Luke 24:40.",
       "Supports the presence of the display."⟩,
     ⟨"Bezae (D)",
       "The codex omits Luke 24:40.",
       "The omission concerns the subsequent display of hands and feet."⟩]
    "Resurrection appearance and recognition narrative"
    "Jesus addresses the frightened Jerusalem gathering, including the eleven and their companions, after the return of the travelers from Emmaus.",
  anchor "SRC.NT.JOHN.20.1-31" "John" "20:1-31"
    "Resurrection signs addressed to readers"
    "ταῦτα δὲ γέγραπται ἵνα πιστεύ[σ]ητε"
    "tauta de gegraptai hina pisteu[s]ēte"
    [⟨"γράφω", "graphō",
       "γέγραπται is perfect passive indicative, third singular, with a neuter plural subject denoting selected written material.",
       ["write", "record", "set down"]⟩,
     ⟨"πιστεύω", "pisteuō",
       "πιστεύητε and πιστεύσητε are second plural active subjunctives, respectively present and aorist, in the purpose clause.",
       ["believe", "trust", "place confidence in"]⟩]
    [⟨"NA28",
       "John 20:31 brackets the sigma of the purpose verb, registering both present and aorist forms.",
       "The aspect of believing is textually uncertain."⟩,
     ⟨"Vaticanus (B)",
       "The purpose clause reads πιστεύητε, the present subjunctive.",
       "Attests the form without sigma."⟩,
     ⟨"Alexandrinus (A)",
       "The purpose clause reads πιστεύσητε, the aorist subjunctive.",
       "Attests the form with sigma."⟩]
    "Empty-tomb and appearance narratives ending in a purpose statement"
    "Mary Magdalene, disciples at the tomb, the gathered disciples and Thomas appear in distinct scenes. The final purpose clause turns to readers.",
  anchor "SRC.NT.JOHN.21.24" "John" "21:24"
    "The disciple's witness and the plural attestation"
    "ὁ μαρτυρῶν περὶ τούτων καὶ ὁ γράψας ταῦτα"
    "ho martyrōn peri toutōn kai ho grapsas tauta"
    [⟨"μαρτυρέω", "martyreō",
       "μαρτυρῶν is a present active participle, nominative masculine singular with an article, describing the disciple.",
       ["testify", "bear witness", "attest"]⟩,
     ⟨"γράφω", "graphō",
       "γράψας is an aorist active participle, nominative masculine singular. The same disciple is designated as writer.",
       ["write", "record", "compose"]⟩,
     ⟨"οἶδα", "oida",
       "οἴδαμεν is first plural perfect indicative with present sense in the concluding endorsement.",
       ["know", "be aware", "be acquainted with"]⟩]
    [⟨"NA28",
       "The epilogue moves from the disciple's singular participles to a first-person plural endorsement of his testimony.",
       "The change of grammatical person is explicit."⟩,
     ⟨"Vaticanus (B)",
       "The codex includes an additional καί before the witnessing participle and retains the plural verb of knowing.",
       "The variation leaves the shift to the plural in place."⟩]
    "Epilogue and testimonial attestation"
    "The narrator identifies the disciple just discussed with Peter. An unnamed plural voice commends that disciple's testimony to readers.",
  anchor "SRC.NT.ACTS.1.3" "Acts" "1:3"
    "The appearances and the forty days"
    "παρέστησεν ἑαυτὸν ζῶντα … ἐν πολλοῖς τεκμηρίοις"
    "parestēsen heauton zōnta … en pollois tekmēriois"
    [⟨"παρίστημι", "paristēmi",
       "παρέστησεν is transitive aorist active indicative, third singular. The reflexive object and participle describe Jesus presenting himself alive.",
       ["present", "show", "bring into someone's presence"]⟩,
     ⟨"τεκμήριον", "tekmērion",
       "τεκμηρίοις is dative neuter plural after ἐν with πολλοῖς, describing grounds for recognizing that he lived.",
       ["convincing indication", "proof", "evidence"]⟩]
    [⟨"NA28",
       "The text sets the evidences after Jesus' suffering and associates his appearances with a period of forty days and teaching about the kingdom.",
       "The number qualifies the span of appearances."⟩,
     ⟨"Sinaiticus (א)",
       "The codex transmits the plural evidential noun and the forty-day expression together.",
       "The prologue's evidential and temporal wording is attested."⟩]
    "Narratorial summary in the prologue to Acts"
    "The narrator addresses Theophilus and describes what Jesus presented to the apostles he had chosen.",
  anchor "SRC.NT.ACTS.2.22-36" "Acts" "2:22-36"
    "Peter's resurrection testimony at Pentecost"
    "τοῦτον τὸν Ἰησοῦν ἀνέστησεν ὁ θεός, οὗ πάντες ἡμεῖς ἐσμεν μάρτυρες"
    "touton ton Iēsoun anestēsen ho theos, hou pantes hēmeis esmen martyres"
    [⟨"ἀνίστημι", "anistēmi",
       "ἀνέστησεν is transitive aorist active indicative, third singular. God is subject and this Jesus the object.",
       ["raise", "cause to stand", "raise from the dead"]⟩,
     ⟨"μάρτυς", "martys",
       "μάρτυρες is nominative masculine plural, predicate of the emphatic first-person group.",
       ["witness", "one who attests"]⟩]
    [⟨"NA28",
       "Acts 2:32 links the assertion of divine raising to plural witness. The speech reads Psalms 16 and 110 in relation to resurrection and enthronement.",
       "Testimony and scriptural argument occur in the same speech."⟩,
     ⟨"Vaticanus (B)",
       "The codex names Jesus as the one God raised and predicates witness of the first-person group.",
       "The speaker's identification of the witnesses is attested."⟩]
    "Pentecost proclamation with scriptural exposition"
    "Peter stands with the eleven and addresses an Israelite audience in Jerusalem. The listeners are distinguished from the group claiming witness.",
  anchor "SRC.NT.ACTS.17.22-31" "Acts" "17:22-31"
    "Resurrection as assurance in the Areopagus address"
    "πίστιν παρασχὼν πᾶσιν ἀναστήσας αὐτὸν ἐκ νεκρῶν"
    "pistin paraschōn pasin anastēsas auton ek nekrōn"
    [⟨"πίστις", "pistis",
       "πίστιν is accusative feminine singular, the object of the participle for furnishing. Its recipients are expressed by πᾶσιν.",
       ["assurance", "pledge", "faith"]⟩,
     ⟨"παρέχω", "parechō",
       "παρασχών is an aorist active participle, nominative masculine singular, describing what God furnished.",
       ["provide", "furnish", "afford"]⟩,
     ⟨"ἀνίστημι", "anistēmi",
       "ἀναστήσας is aorist active participle, nominative masculine singular. The object αὐτόν refers to the appointed man.",
       ["raise up", "raise from death"]⟩]
    [⟨"NA28",
       "Acts 17:31 states the raising after the appointment of the judge, as the ground of assurance given to all.",
       "Both participles refer to divine action."⟩,
     ⟨"Sinaiticus (א)",
       "The codex has the provision of assurance followed by the raising from the dead.",
       "The two actions are joined in the manuscript."⟩]
    "Public address moving from creation to repentance and judgment"
    "Paul speaks to Athenians at the Areopagus, including hearers from a philosophical setting. The call to repent extends to people everywhere.",

  -- Judgment, refusal and restoration
  anchor "SRC.NT.MATT.10.28" "Matthew" "10:28"
    "The power to destroy soul and body"
    "τὸν δυνάμενον καὶ ψυχὴν καὶ σῶμα ἀπολέσαι ἐν γεέννῃ"
    "ton dynamenon kai psychēn kai sōma apolesai en geennēi"
    [⟨"δύναμαι", "dynamai",
       "δυνάμενον is a present middle participle, accusative masculine singular with an article. Its infinitive complement specifies the capacity in view.",
       ["be able", "have the power"]⟩,
     ⟨"ἀπόλλυμι", "apollymi",
       "ἀπολέσαι is a transitive aorist active infinitive, governing both soul and body.",
       ["destroy", "bring to ruin", "lose"]⟩,
     ⟨"ψυχή", "psychē",
       "ψυχήν is accusative feminine singular, paired with the neuter σῶμα as an object of destruction.",
       ["life", "self", "soul"]⟩]
    [⟨"NA28",
       "Matthew 10:28 first speaks of human killers and then places both soul and body before the infinitive of destroying in Gehenna.",
       "The second clause uses a verb of capacity."⟩,
     ⟨"Vaticanus (B)",
       "The codex has both accusative objects followed by ἀπολέσαι and the location Gehenna.",
       "The modal construction and its two objects are attested."⟩]
    "Mission discourse and a warning about fear"
    "Jesus addresses the Twelve as prospective targets of persecution. He redirects their fear by comparing human power with a greater power.",
  anchor "SRC.NT.MATT.12.31-32" "Matthew" "12:31-32"
    "The warning about blasphemy against the Spirit"
    "οὐκ ἀφεθήσεται αὐτῷ οὔτε ἐν τούτῳ τῷ αἰῶνι οὔτε ἐν τῷ μέλλοντι"
    "ouk aphethēsetai autōi oute en toutōi tōi aiōni oute en tōi mellonti"
    [⟨"ἀφίημι", "aphiēmi",
       "ἀφεθήσεται is future passive indicative, third singular. The negative governs forgiveness of speech against the Spirit.",
       ["forgive", "release", "remit"]⟩,
     ⟨"αἰών", "aiōn",
       "αἰῶνι is dative masculine singular after ἐν. The adjective-like participle μέλλοντι supplies a second age by ellipsis.",
       ["age", "era", "world order"]⟩,
     ⟨"μέλλω", "mellō",
       "μέλλοντι is a present active participle, dative masculine singular, describing the implied coming age.",
       ["be about to", "be destined", "be forthcoming"]⟩]
    [⟨"NA28",
       "Matthew 12:32 gives one denial of forgiveness across two ages. The controversy concerns the source of Jesus' exorcisms.",
       "Both temporal expressions belong to the denial."⟩,
     ⟨"Vaticanus (B)",
       "The codex uses the emphatic οὐ μή with a subjunctive for the second denial and also names both ages.",
       "The negative construction differs while the two-age scope is preserved."⟩]
    "Controversy pronouncement after an exorcism"
    "Jesus responds to Pharisees who attributed his work to Beelzebul. The warning is framed in general terms about whoever speaks against the Spirit.",
  anchor "SRC.NT.MATT.25.41-46" "Matthew" "25:41-46"
    "Punishment and life in the final verdict"
    "εἰς κόλασιν αἰώνιον, οἱ δὲ δίκαιοι εἰς ζωὴν αἰώνιον"
    "eis kolasin aiōnion, hoi de dikaioi eis zōēn aiōnion"
    [⟨"κόλασις", "kolasis",
       "κόλασιν is accusative feminine singular after εἰς, naming the destination assigned to the first group.",
       ["punishment", "penalty", "chastisement"]⟩,
     ⟨"αἰώνιος", "aiōnios",
       "αἰώνιον is accusative feminine singular in both phrases. The adjective modifies punishment and life in parallel.",
       ["eternal", "lasting", "belonging to the age to come"]⟩,
     ⟨"ζωή", "zōē",
       "ζωήν is accusative feminine singular after the second εἰς, naming the destiny of the righteous.",
       ["life", "living existence"]⟩]
    [⟨"NA28",
       "Matthew 25:41 names fire prepared for the devil and his angels. Matthew 25:46 repeats the same adjective on both sides of the verdict.",
       "The adjectival parallel is explicit."⟩,
     ⟨"Vaticanus (B)",
       "Both predicate destinations in Matthew 25:46 have the adjective αἰώνιον.",
       "The repeated adjective has direct manuscript support."⟩,
     ⟨"P45",
       "The fragment at Matthew 25:46 preserves portions of the punishment and righteous clauses. Parts of the line are reconstructed.",
       "Fragmentary support for the parallel verdict."⟩]
    "Eschatological royal verdict and concluding summary"
    "The king addresses those at his left about aid withheld from the least. The narrator of the scene then describes the destinations of both groups.",
  anchor "SRC.NT.MARK.9.43-49" "Mark" "9:43-49"
    "Gehenna, the undying worm and salting with fire"
    "τὸ πῦρ τὸ ἄσβεστον … Πᾶς γὰρ πυρὶ ἁλισθήσεται"
    "to pyr to asbeston … Pas gar pyri halisthēsetai"
    [⟨"ἄσβεστος", "asbestos",
       "ἄσβεστον is accusative neuter singular in the second attributive position, describing the fire in Mark 9:43.",
       ["unquenchable", "inextinguishable"]⟩,
     ⟨"πῦρ", "pyr",
       "πυρί is dative neuter singular in Mark 9:49, used instrumentally with the passive verb of salting.",
       ["fire", "flame"]⟩,
     ⟨"ἁλίζω", "halizō",
       "ἁλισθήσεται is future passive indicative, third singular. The subject is the distributive πᾶς.",
       ["salt", "season with salt"]⟩]
    [⟨"NA28",
       "The refrain from Isaiah 66:24 stands at Mark 9:48. NA28 omits its repetitions numbered Mark 9:44 and Mark 9:46 and prints a short fire-salting saying at Mark 9:49.",
       "The refrain's repetition and the wording about salt both vary."⟩,
     ⟨"Vaticanus (B)",
       "B has the refrain once. In 9:49 it reads ἁλισθήσεται ('will be salted').",
       "Supports the short sequence."⟩,
     ⟨"Alexandrinus (A)",
       "The codex repeats the refrain and adds a clause in Mark 9:49 about every sacrifice being salted with salt.",
       "Attests an expanded sequence."⟩,
     ⟨"Bezae (D)",
       "In Mark 9:49 the codex gives the sacrifice-and-salt clause on its own.",
       "The sacrificial wording also circulated as a replacement."⟩,
     ⟨"Washingtonianus (W)",
       "In Mark 9:49 W reads ἀλισγηθήσεται, the future passive of ἀλισγέω ('defile' or 'pollute').",
       "W gives the fire saying a different verb."⟩]
    "Hyperbolic discipleship warnings followed by a salt saying"
    "Jesus addresses disciples about occasions of stumbling. The warnings address an individual in the singular before the salting saying speaks of everyone.",
  anchor "SRC.NT.LUKE.16.19-31" "Luke" "16:19-31"
    "The fixed chasm and the appeal to Moses and the prophets"
    "χάσμα μέγα ἐστήρικται"
    "chasma mega estēriktai"
    [⟨"χάσμα", "chasma",
       "Nominative neuter singular, modified by μέγα, naming the spatial division in Abraham's reply.",
       ["chasm", "gulf", "opening"]⟩,
     ⟨"στηρίζω", "stērizō",
       "ἐστήρικται is perfect passive indicative, third singular, presenting the chasm as fixed with an enduring result.",
       ["fix", "establish", "make firm"]⟩]
    [⟨"NA28",
       "Luke 16:19 leaves the wealthy man anonymous. Luke 16:23 locates him in Hades, and Luke 16:26 describes a barrier to crossing.",
       "The location and the fixed barrier are explicit within the story."⟩,
     ⟨"P75",
       "The papyrus gives the rich man a name in Luke 16:19 and preserves the fixed-chasm wording in Luke 16:26.",
       "Variation in the man's designation leaves the chasm in place."⟩]
    "Reversal parable with a dialogue across the divide of death"
    "The story follows a dispute with money-loving Pharisees. Abraham addresses the dead rich man, whose brothers are still alive and can hear Scripture.",
  anchor "SRC.NT.JOHN.3.16-21" "John" "3:16-21"
    "Love of the world and preference for darkness"
    "ἠγάπησαν οἱ ἄνθρωποι μᾶλλον τὸ σκότος ἢ τὸ φῶς"
    "ēgapēsan hoi anthrōpoi mallon to skotos ē to phōs"
    [⟨"ἀγαπάω", "agapaō",
       "ἠγάπησαν is aorist active indicative, third plural. The comparative construction expresses a preference.",
       ["love", "cherish", "prefer in this comparison"]⟩,
     ⟨"σκότος", "skotos",
       "Accusative neuter singular with the article, the preferred object contrasted with light.",
       ["darkness", "obscurity", "moral darkness"]⟩,
     ⟨"κρίσις", "krisis",
       "Nominative feminine singular in John 3:19. The following ὅτι clause explains the judgment in relation to the light's arrival.",
       ["judgment", "decision", "condemnation"]⟩]
    [⟨"NA28",
       "The Greek presents the declaration after Jesus' conversation with Nicodemus. The placement of the end of direct speech is an editorial and interpretive decision.",
       "The light and darkness contrast is explicit under either speaker assignment."⟩,
     ⟨"P66",
       "John 3:19 puts the comparative adverb before the human subject while preserving the preference for darkness over light.",
       "The word-order difference leaves the objects of preference clear."⟩]
    "Revelatory discourse and theological exposition"
    "The unit follows the exchange with Nicodemus. Its statements concern the world, everyone who believes, and people faced with the light.",
  anchor "SRC.NT.JOHN.6.37-44" "John" "6:37-44"
    "The Father's drawing and the Son's welcome"
    "τὸν ἐρχόμενον πρὸς ἐμὲ οὐ μὴ ἐκβάλω ἔξω … ἑλκύσῃ αὐτόν"
    "ton erchomenon pros eme ou mē ekbalō exō … helkysēi auton"
    [⟨"ἐκβάλλω", "ekballō",
       "ἐκβάλω is aorist active subjunctive, first singular, in the emphatic negative οὐ μή. The object is the one who comes.",
       ["cast out", "expel", "drive away"]⟩,
     ⟨"ἕλκω", "helkō",
       "ἑλκύσῃ is aorist active subjunctive, third singular, after ἐὰν μή in John 6:44. The Father is its subject.",
       ["draw", "pull", "attract"]⟩,
     ⟨"ἔρχομαι", "erchomai",
       "ἐρχόμενον is a present middle participle, accusative masculine singular with an article, designating the one coming to Jesus.",
       ["come", "approach"]⟩]
    [⟨"NA28",
       "John 6:37 promises welcome to the one coming. John 6:44 relates coming to the Father's drawing and to resurrection on the last day.",
       "The necessity of drawing and the promise of welcome are both expressed."⟩,
     ⟨"P66",
       "The papyrus attests the emphatic negative in John 6:37 and the Father's act of drawing in John 6:44.",
       "Both actions are present in one early witness."⟩]
    "Bread of life discourse and response to murmuring"
    "Jesus speaks first to the crowd and then addresses objectors to his heavenly origin. He describes those given, drawn, coming and raised.",
  anchor "SRC.NT.JOHN.12.32" "John" "12:32"
    "The lifted Jesus draws all"
    "πάντας ἑλκύσω πρὸς ἐμαυτόν"
    "pantas helkysō pros emauton"
    [⟨"πᾶς", "pas",
       "πάντας is accusative masculine plural used substantivally as the object of drawing.",
       ["all", "everyone", "all within a stated group"]⟩,
     ⟨"ἕλκω", "helkō",
       "ἑλκύσω is future active indicative, first singular. The directional phrase points back to the speaker.",
       ["draw", "pull", "attract"]⟩,
     ⟨"ὑψόω", "hypsoō",
       "ὑψωθῶ earlier in the verse is aorist passive subjunctive, first singular, in the condition of being lifted up.",
       ["lift up", "exalt"]⟩]
    [⟨"NA28",
       "John 12:32 prints masculine πάντας. John 12:33 identifies the lifting up with the manner of Jesus' death.",
       "The object of drawing has a significant variant."⟩,
     ⟨"Vaticanus (B)",
       "The codex has the masculine plural object for all persons.",
       "Supports the printed gender."⟩,
     ⟨"P66",
       "The papyrus reads neuter πάντα, which also allows the rendering all things.",
       "The competing form broadens the possible referent."⟩]
    "Public prediction of death and its reach"
    "Jesus speaks after Greeks have asked to see him. The speaker refers to his own lifting up, and the crowd responds to his words.",
  anchor "SRC.NT.ACTS.3.21" "Acts" "3:21"
    "The times of restoration"
    "ἄχρι χρόνων ἀποκαταστάσεως πάντων"
    "achri chronōn apokatastaseōs pantōn"
    [⟨"ἀποκατάστασις", "apokatastasis",
       "ἀποκαταστάσεως is genitive feminine singular dependent on χρόνων, specifying what will characterize the times.",
       ["restoration", "reestablishment", "return to a former condition"]⟩,
     ⟨"πᾶς", "pas",
       "πάντων is genitive plural, formally masculine or neuter, dependent on restoration. The following relative clause relates its scope to prophetic speech.",
       ["all", "the whole", "everything in view"]⟩,
     ⟨"χρόνος", "chronos",
       "χρόνων is genitive masculine plural after ἄχρι, marking the limit of the preceding statement about heaven receiving Jesus.",
       ["time", "period", "span"]⟩]
    [⟨"NA28",
       "The restoration phrase is followed by a relative clause about what God spoke through the prophets. The wider speech also calls the audience to turn back.",
       "The totalizing expression and its prophetic qualification belong together."⟩,
     ⟨"Vaticanus (B)",
       "The codex preserves the plural times, restoration, πάντων and the following relative pronoun.",
       "The words at issue in delimiting restoration are attested."⟩]
    "Prophetic promise within Peter's temple address"
    "Peter addresses Israelites after the healing at the temple. The hearers are urged to turn, and the promise is related to the prophets."
]

namespace InternalScriptureGospelsActs2
def contested (readingId sourceId label originalBasis formalParameterTag : String) :
    ReadingOption :=
  { readingId, sourceId, label, originalBasis, formalParameterTag, isContested := true }

end InternalScriptureGospelsActs2
open InternalScriptureGospelsActs2

/-- Competing inferences from the passages, each keyed to the source that supports the discussion. -/
def gospelsActsReadings : List ReadingOption := [
  -- The Word, divine authority and the Son of Man
  contested "R.GA.JOHN1.CREATOR_LOGOS"
    "SRC.NT.JOHN.1.1-18"
    "The Word shares the Creator's identity"
    "The Word already was when all things came to be through him. The predicate θεός and the same \
      subject becoming flesh support reading Jesus as the Creator's personal self-revelation."
    "christology.identity.creator_self_revelation",
  contested "R.GA.JOHN1.COMMISSIONED_AGENT"
    "SRC.NT.JOHN.1.1-18"
    "The Word is God's preexistent agent"
    "The Word is with God, mediates creation through δι’ αὐτοῦ, and makes the unseen Father known. This \
      reading treats those relations as the work of a distinct, commissioned agent and must account for \
      θεός in John 1:1."
    "christology.identity.commissioned_agent",
  contested "R.GA.JOHN1.IMPERSONAL_WISDOM"
    "SRC.NT.JOHN.1.1-18"
    "God's personified wisdom takes human form"
    "The beginning and creation language recalls Jewish depictions of divine Wisdom. This reading \
      locates personal embodiment in John 1:14 and takes the earlier personal language as \
      personification."
    "christology.logos.personified_wisdom",

  contested "R.GA.JOHN5.DIVINE_PREROGATIVE"
    "SRC.NT.JOHN.5.17-29"
    "The Son exercises God's life-giving and judicial authority"
    "In John 5:21 the Son gives life to whomever he wills. The demand for honor corresponding to the \
      Father's in John 5:23 extends the argument beyond the power to decide cases."
    "christology.identity.creator_self_revelation",
  contested "R.GA.JOHN5.DELEGATED_AGENCY"
    "SRC.NT.JOHN.5.17-29"
    "The Father entrusts judgment and life to the Son"
    "The Father gives all judgment in John 5:22 and grants the Son to have life in himself in John 5:26. \
      The Son's inability to act from himself in John 5:19 grounds an agency reading."
    "christology.identity.commissioned_agent",

  contested "R.GA.JOHN8.58.DIVINE_SELF_IDENTIFICATION"
    "SRC.NT.JOHN.8.58"
    "The absolute self-declaration evokes divine speech"
    "The present ἐγὼ εἰμί stands across the temporal boundary set by Abraham's coming to be. Read \
      alongside God's self-declarations in Isaiah 43:10, the wording invites a divine identification."
    "christology.identity.creator_self_revelation",
  contested "R.GA.JOHN8.58.PREEXISTENT_AGENT"
    "SRC.NT.JOHN.8.58"
    "The saying establishes priority to Abraham"
    "The πρίν clause answers the question about Abraham by asserting existence before him. A preexistent \
      emissary could make that temporal assertion without claiming to be the Creator."
    "christology.identity.commissioned_agent",

  contested "R.GA.JOHN10.30.SHARED_DIVINE_IDENTITY"
    "SRC.NT.JOHN.10.28-38"
    "One divine work of giving life and keeping the sheep"
    "The inability to snatch the sheep from either hand leads into ἕν. Giving eternal life and the \
      mutual indwelling in John 10:38 support reading the unity as participation in divine identity."
    "christology.identity.creator_self_revelation",
  contested "R.GA.JOHN10.30.UNITY_OF_ACTION"
    "SRC.NT.JOHN.10.28-38"
    "Father and Son act together to protect the flock"
    "The neuter ἕν and plural ἐσμεν allow unity of action between distinct agents. Jesus invokes \
      Psalm 82 and describes himself as consecrated and sent in John 10:34-36."
    "christology.identity.commissioned_agent",

  contested "R.GA.JOHN14.9.DIVINE_SELF_DISCLOSURE"
    "SRC.NT.JOHN.14.6-11"
    "The unseen Father makes himself visible in the Son"
    "The perfect forms of seeing connect the sight of Jesus to the sight of the Father. The mutual \
      indwelling of John 14:10-11 supplies the ground for recognizing divine self-disclosure."
    "christology.identity.creator_self_revelation",
  contested "R.GA.JOHN14.9.REPRESENTATIVE_REVELATION"
    "SRC.NT.JOHN.14.6-11"
    "The Son makes the Father known as his authorized representative"
    "Jesus attributes his words and works to the Father who abides in him. Seeing the faithful \
      representative can disclose the sender while preserving their distinct roles."
    "christology.identity.commissioned_agent",

  contested "R.GA.JOHN20.28.DIVINE_ADDRESS"
    "SRC.NT.JOHN.20.28"
    "Thomas calls the risen Jesus his God"
    "Thomas speaks to Jesus, and both possessives belong to that address. Read beside θεός in John 1:1, \
      the confession identifies the risen one with the divine identity announced in the prologue."
    "christology.identity.creator_self_revelation",
  contested "R.GA.JOHN20.28.REPRESENTATIVE_TITLE"
    "SRC.NT.JOHN.20.28"
    "Thomas addresses the one in whom God is encountered"
    "This reading grants that both titles address Jesus. It takes θεός as honoring the unique bearer of \
      the Father's presence, appealing to the seeing language of John 14:9 and Jesus' own reference to \
      his God in John 20:17."
    "christology.identity.commissioned_agent",

  contested "R.GA.MARK2.DIVINE_PREROGATIVE"
    "SRC.NT.MARK.2.5-12"
    "The healing vindicates a divine prerogative of forgiveness"
    "The scribes frame forgiveness as God's exclusive act in Mark 2:7. Jesus makes the man's rising a \
      visible test of the Son of Man's authority to forgive the unseen offense."
    "christology.identity.creator_self_revelation",
  contested "R.GA.MARK2.DELEGATED_AGENCY"
    "SRC.NT.MARK.2.5-12"
    "God authorizes the Son of Man to pronounce forgiveness"
    "The passive forgiveness declaration in Mark 2:5 can leave God as the forgiving agent. The healing \
      establishes Jesus' ἐξουσία on earth, which the crowd receives by glorifying God."
    "christology.identity.commissioned_agent",

  contested "R.GA.MATT11.27.UNIQUE_FILIAL_KNOWLEDGE"
    "SRC.NT.MATT.11.27"
    "Reciprocal knowledge expresses a unique divine relation"
    "Only Father and Son know one another in the two reciprocal exceptions. The Son's freedom to \
      disclose the Father gives this knowledge a reach beyond ordinary prophetic insight."
    "christology.identity.creator_self_revelation",
  contested "R.GA.MATT11.27.ENTRUSTED_REVELATION"
    "SRC.NT.MATT.11.27"
    "The Son's knowledge and mission derive from the Father"
    "The passive παρεδόθη names the Father as the one who entrusted all things. This reading understands \
      the Son's exclusive revelatory role within that prior commission."
    "christology.identity.commissioned_agent",

  contested "R.GA.MATT28.19.SHARED_DIVINE_NAME"
    "SRC.NT.MATT.28.18-20"
    "The Son belongs within the one baptismal name"
    "A single ὄνομα governs Father, Son and Holy Spirit. The Son's promise of continuing presence in \
      Matthew 28:20 gives the naming formula significance beyond the eleven's immediate mission."
    "christology.identity.creator_self_revelation",
  contested "R.GA.MATT28.18.CONFERRED_MESSIANIC_RULE"
    "SRC.NT.MATT.28.18-20"
    "The risen Messiah receives authority to commission the nations"
    "The passive ἐδόθη makes the risen speaker the recipient of universal authority. On this reading \
      baptism names the relationships governing discipleship, while the grant explains the Son's \
      jurisdiction."
    "christology.identity.commissioned_agent",

  contested "R.GA.MARK10.45.REPRESENTATIVE_RANSOM"
    "SRC.NT.MARK.10.45"
    "The Son's self-gift effects release for the many"
    "The object given is his own life, described as λύτρον ἀντὶ πολλῶν. The exchange phrase supports a \
      vicarious act through which the many obtain release."
    "christology.ransom.vicarious_release",
  contested "R.GA.MARK10.45.SERVANT_COMMISSION"
    "SRC.NT.MARK.10.45"
    "The commissioned servant's death defines rule through service"
    "Mark 10:42-45 answers a dispute about status. The stated purpose of serving directs attention to \
      the cost of the Son of Man's mission and to the pattern his followers must imitate."
    "christology.ransom.servant_mission",
  contested "R.GA.MARK10.45.DIVINE_REDEMPTIVE_PREROGATIVE"
    "SRC.NT.MARK.10.45"
    "The self-gift enacts God's own redemption"
    "Psalm 49:7-9, 15 sets human inability to ransom another beside God's power to redeem a life. Read \
      against that distinction, the giving of a λύτρον for many can point to the Creator acting in the \
      Son."
    "christology.identity.creator_self_revelation",

  contested "R.GA.MARK14.62.DIVINE_ENTHRONEMENT"
    "SRC.NT.MARK.14.61-64"
    "The Son of Man participates in divine rule"
    "Mark 14:62 joins the right hand of Psalm 110:1 with the clouds of Daniel 7:13. The heavenly imagery \
      and the blasphemy verdict lend the reply the force of a claim to divine prerogative."
    "christology.identity.creator_self_revelation",
  contested "R.GA.MARK14.62.VINDICATED_AGENT"
    "SRC.NT.MARK.14.61-64"
    "God enthrones and vindicates his human representative"
    "The one seated at the right hand is distinguished from the Power. Daniel 7:13-14 depicts a figure \
      receiving dominion, a pattern that can explain both the promise of vindication and the court's \
      outrage."
    "christology.identity.commissioned_agent",

  -- Kingdom ethics, protection of the vulnerable, and communal judgment
  contested "R.GA.MATT5.NONRETALIATION_IN_ALL_ROLES"
    "SRC.NT.MATT.5.3-48"
    "Enemy love rules out violent retaliation by disciples in any role"
    "The sequence from turning the other cheek to prayer for persecutors culminates in imitation of the \
      Father's generosity to his enemies. This reading extends the commands across private and public \
      roles."
    "ethics.nonretaliation.all_roles",
  contested "R.GA.MATT5.PERSONAL_VENGEANCE_SCOPE"
    "SRC.NT.MATT.5.3-48"
    "Jesus forbids personal vengeance while allowing protection of others"
    "The examples in Matthew 5:39-42 address a person who has been struck, sued or pressed into service. \
      This reading limits the direct ban to retaliation and leaves room for proportionate intervention \
      on another's behalf."
    "ethics.nonretaliation.personal_vengeance",

  contested "R.GA.MATT18.6.CHILD_AND_VULNERABLE_PROTECTION"
    "SRC.NT.MATT.18.6-10"
    "The child and the little ones ground an obligation of protection"
    "Jesus places a child among the disciples before warning against causing even one little one to \
      fall. The threat and the prohibition on contempt give vulnerable members a claim on the \
      community's protection."
    "safeguarding.protection.vulnerable_members",
  contested "R.GA.MATT18.6.VULNERABLE_DISCIPLES_SCOPE"
    "SRC.NT.MATT.18.6-10"
    "The warning directly concerns disciples vulnerable to falling away"
    "The phrase τῶν πιστευόντων εἰς ἐμέ identifies believers, and σκανδαλίζω can describe inducing sin \
      or abandonment of faith. Applying this saying to every kind of injury requires an argument by \
      analogy."
    "safeguarding.protection.discipleship_scope",

  contested "R.GA.MATT18.15.PRIVATE_DISPUTE_SCOPE_NOT_ABUSE_MEDIATION"
    "SRC.NT.MATT.18.15-17"
    "Ordinary fraternal reproof has a limited scope"
    "The aim is to gain a brother who will listen. The disputed εἰς σέ specifies a personal wrong in \
      some witnesses. The scene gives no instruction to make a person facing abuse meet the offender \
      before seeking protection or reporting harm."
    "safeguarding.reproof.private_dispute",
  contested "R.GA.MATT18.15.UNIVERSAL_CONFRONTATION_MISREADING"
    "SRC.NT.MATT.18.15-17"
    "Misreading that requires private confrontation before any report"
    "Omission of εἰς σέ permits an offense with a wider reach. Extending ἔλεγξον to a compulsory meeting \
      in every abuse case adds an obligation the passage never assigns to an endangered person."
    "safeguarding.reproof.compulsory_confrontation",
  contested "R.GA.MATT18.15.COMMUNAL_CORRECTION"
    "SRC.NT.MATT.18.15-17"
    "Fellow disciples may address wrongdoing that affects the community"
    "The shorter opening leaves the injured party unspecified. The appeal to witnesses and the assembly \
      can support broader community responsibility while allowing others to act when a private approach \
      would expose someone to danger."
    "safeguarding.reproof.communal_responsibility",

  contested "R.GA.MATT23.23.FIDELITY_IN_JUSTICE"
    "SRC.NT.MATT.23.23"
    "The third weightier matter is fidelity in dealings with others"
    "The grouping of πίστις with judgment and mercy gives it an interpersonal sense. On this reading, \
      reliable conduct toward one's neighbor is among the obligations neglected in meticulous tithing."
    "ethics.weightier_matters.fidelity",
  contested "R.GA.MATT23.23.TRUST_IN_GOD"
    "SRC.NT.MATT.23.23"
    "The third weightier matter includes trust in God"
    "Πίστις can denote faith or trust. Its place among duties of the law permits a God-directed sense \
      alongside the outward practice of justice and mercy."
    "ethics.weightier_matters.trust",

  contested "R.GA.MATT25.40.ALL_IN_NEED"
    "SRC.NT.MATT.25.31-40"
    "The king identifies himself with all who lack basic care"
    "The list of hunger, thirst, estrangement, nakedness, sickness and imprisonment identifies need \
      across social boundaries. This reading extends the least siblings to any person in such need."
    "ethics.least_siblings.all_in_need",
  contested "R.GA.MATT25.40.MESSENGER_DISCIPLES"
    "SRC.NT.MATT.25.31-40"
    "The least siblings are vulnerable disciples or emissaries"
    "The possessive μου makes kinship with the king explicit. Matthew 10:40-42 and Matthew 12:49-50 \
      connect receiving Jesus with receiving his disciples and help specify the group judged here."
    "ethics.least_siblings.disciples",

  contested "R.GA.LUKE4.18.MATERIAL_LIBERATION"
    "SRC.NT.LUKE.4.18-19"
    "The announcement promises release with concrete social force"
    "Captives, the poor and the crushed receive the proclamation. The use of Isaiah 58:6 alongside \
      Isaiah 61:1-2 gives freedom from oppressive conditions a place in the announced mission."
    "kingdom.release.social_liberation",
  contested "R.GA.LUKE4.18.MESSIANIC_REMISSION"
    "SRC.NT.LUKE.4.18-19"
    "Messianic remission of sins is the primary referent of release"
    "Ἄφεσις also names forgiveness in Luke 3:3 and Luke 24:47. Reading the inaugural proclamation across \
      the Gospel gives pardon priority in interpreting liberation imagery."
    "kingdom.release.remission_of_sins",

  contested "R.GA.LUKE10.37.DUTY_OF_THE_PASSERBY"
    "SRC.NT.LUKE.10.25-37"
    "The parable places a direct duty on the person who encounters the injured"
    "The legal expert is asked who became a neighbor, then told to do likewise. The individual \
      imperative makes practical care across hostility a personal obligation."
    "ethics.neighbor.personal_rescue",
  contested "R.GA.LUKE10.37.ORGANIZED_CONTINUING_CARE"
    "SRC.NT.LUKE.10.25-37"
    "Mercy extends to arranging and funding ongoing care"
    "In Luke 10:34-35 the Samaritan transports the man, engages an innkeeper and undertakes future \
      costs. This reading takes the arrangements as grounds for a wider social obligation to organize \
      care."
    "ethics.neighbor.shared_provision",

  contested "R.GA.LUKE12.48.GRADED_ACCOUNTABILITY"
    "SRC.NT.LUKE.12.47-48"
    "Knowledge and resources calibrate culpability"
    "The servants receive many or few blows according to knowledge. The paired uses of much extend the \
      principle to resources entrusted, supporting proportionate assessment of responsibility."
    "judgment.accountability.proportional",
  contested "R.GA.LUKE12.48.STEWARDSHIP_WARNING"
    "SRC.NT.LUKE.12.47-48"
    "The contrast primarily warns entrusted leaders"
    "Peter's question precedes the steward parable. The final maxim can heighten a leader's \
      accountability without supplying a scale of penalties for every person's ultimate fate."
    "judgment.accountability.stewardship_scope",

  contested "R.GA.LUKE17.3-4.FORGIVENESS_DISTINCT_FROM_UNSAFE_ACCESS"
    "SRC.NT.LUKE.17.1-4"
    "Forgiveness can coexist with boundaries on access"
    "The conditional ἐὰν μετανοήσῃ leads to ἄφες, and the same instruction permits rebuke. Releasing an \
      offense leaves open how to protect others, assess trust or determine future contact."
    "safeguarding.forgiveness.bounded_access",
  contested "R.GA.LUKE17.3-4.UNCONDITIONAL_TRUST_RESTORATION_MISREADING"
    "SRC.NT.LUKE.17.1-4"
    "Misreading that equates repeated forgiveness with automatic trust"
    "Seven returns in a day make forgiveness repeatable. Inferring immediate restoration of access or \
      office treats a profession of repentance as proof of safety, a step for which Luke gives no \
      command."
    "safeguarding.forgiveness.automatic_trust",

  contested "R.GA.JOHN8.32.DISCIPLESHIP_FREEDOM"
    "SRC.NT.JOHN.8.31-32"
    "Freedom is liberation from slavery to sin"
    "Remaining in Jesus' word conditions discipleship and knowledge of the truth. The discussion of \
      slavery to sin in John 8:34-36 gives the promised freedom a specific personal and theological \
      object."
    "discipleship.freedom.from_sin",
  contested "R.GA.JOHN8.32.TRUTHFUL_WITNESS_EXTENSION"
    "SRC.NT.JOHN.8.31-32"
    "Truthful witness also opposes coercive control"
    "The promise presents truth as the agent of liberation and invites continued adherence to a word. \
      This reading extends the discipleship saying to communities whose members need freedom to speak \
      truth."
    "discipleship.freedom.truthful_witness",

  contested "R.GA.ACTS15.CONCILIAR_ACCOUNTABILITY"
    "SRC.NT.ACTS.15.1-29"
    "The deliberation offers a pattern for accountable communal judgments"
    "The apostles and elders hear the dispute and James reasons from Scripture. The whole assembly joins \
      in choosing messengers. In 15:23 the critical text names the apostles and elders as senders, and \
      the Byzantine reading also names the brothers. The episode offers a precedent for deliberation."
    "governance.authority.conciliar_discernment",
  contested "R.GA.ACTS15.APOSTOLIC_DECREE_SCOPE"
    "SRC.NT.ACTS.15.1-29"
    "The decision exercises a distinctive apostolic commission"
    "The resolution attributes the decision to the Spirit and the Jerusalem leaders, and the letter \
      names the Gentile communities at issue. Its authority can be read as specific to this apostolic \
      settlement."
    "governance.authority.apostolic_settlement",

  -- Eyewitnesses, inquiry and resurrection
  contested "R.GA.LUKE1.EYEWITNESS_INQUIRY"
    "SRC.NT.LUKE.1.1-4"
    "The preface describes an inquiry into transmitted eyewitness accounts"
    "The writer distinguishes the αὐτόπται who handed down material from his own careful following of \
      events. The sequence supports a chain from earlier testimony through investigation to an ordered \
      account."
    "testimony.preface.investigated_tradition",
  contested "R.GA.LUKE1.LITERARY_CREDENTIALS"
    "SRC.NT.LUKE.1.1-4"
    "The preface primarily establishes a narrator's literary credentials"
    "Παρακολουθέω can describe close acquaintance, and καθεξῆς can describe orderly exposition. Neither \
      word supplies a list of interviewed witnesses or a strictly chronological method."
    "testimony.preface.literary_authorization",

  contested "R.GA.LUKE24.39.BODILY_CONTINUITY"
    "SRC.NT.LUKE.24.36-43"
    "The narrative offers bodily identification of the risen Jesus"
    "The invitation to touch and see follows the disciples' fear of seeing a spirit. Jesus points to \
      hands, feet, flesh and bones, then eats before them. The narrated tests support continuity with \
      the crucified person."
    "resurrection.identity.bodily_continuity",
  contested "R.GA.LUKE24.39.APOLOGETIC_NARRATION"
    "SRC.NT.LUKE.24.36-43"
    "The physical details dramatize the narrator's answer to a spirit interpretation"
    "The coordinated invitations and the meal are arranged to overcome the group's doubt. Assessed as a \
      literary defense of bodily rising, the episode gives one narrated attestation and does not \
      enumerate independent reports of each test."
    "testimony.appearances.literary_attestation",

  contested "R.GA.JOHN20.WOUNDS_IDENTIFY_THE_RISEN_ONE"
    "SRC.NT.JOHN.20.1-31"
    "The wounds identify the risen speaker with the crucified Jesus"
    "Jesus shows his hands and side in John 20:20 and invites Thomas to inspect them in John 20:27. The \
      narrator records the invitation and Thomas's confession while leaving his actual touching \
      unreported."
    "resurrection.identity.bodily_continuity",
  contested "R.GA.JOHN20.SIGNS_ELICIT_BELIEF"
    "SRC.NT.JOHN.20.1-31"
    "The selected signs invite readers to come to faith"
    "The purpose clause follows an acknowledgment of signs omitted from the written account. The aorist \
      reading πιστεύσητε fits viewing belief as a whole response, including a reader's initial \
      confession."
    "testimony.signs.initial_belief",
  contested "R.GA.JOHN20.SIGNS_SUSTAIN_BELIEF"
    "SRC.NT.JOHN.20.1-31"
    "The selected signs sustain readers who already believe"
    "The present reading πιστεύητε fits an ongoing response, and the blessing in John 20:29 reaches \
      people who believe without seeing. The aspect of the verb alone does not identify the readers' \
      prior commitments."
    "testimony.signs.sustained_belief",

  contested "R.GA.JOHN21.24.EYEWITNESS_AUTHOR"
    "SRC.NT.JOHN.21.24"
    "The witness is responsible for writing the narrated material"
    "The two articular participles identify the same disciple as witness and writer. On a direct \
      authorship reading, the plural endorsement confirms an account substantially written by that \
      disciple."
    "testimony.authorship.eyewitness_writer",
  contested "R.GA.JOHN21.24.EDITORIAL_ENDORSEMENT"
    "SRC.NT.JOHN.21.24"
    "An editorial voice vouches for the disciple's underlying testimony"
    "The shift to οἴδαμεν distinguishes an endorsing voice from the disciple described in the third \
      person. This permits a final editor or circle to transmit and certify material attributed to him."
    "testimony.authorship.editorial_endorsement",

  contested "R.GA.ACTS1.3.REPEATED_ENCOUNTERS"
    "SRC.NT.ACTS.1.3"
    "The plural indications and extended appearances carry cumulative weight"
    "The plural τεκμήρια and appearances over forty days present more than a moment of recognition. On \
      this reading the summary refers back to a series of encounters with the risen Jesus."
    "testimony.appearances.cumulative_encounters",
  contested "R.GA.ACTS1.3.NARRATOR_SUMMARY"
    "SRC.NT.ACTS.1.3"
    "The prologue states one narrator's judgment of evidential sufficiency"
    "The plural noun characterizes evidence in a summary to Theophilus. A count of independent observers \
      or reports would need evidence beyond the forty-day span and the narrator's assessment."
    "testimony.appearances.summary_attestation",

  contested "R.GA.ACTS2.32.APOSTOLIC_WITNESS"
    "SRC.NT.ACTS.2.22-36"
    "Peter appeals to a group claiming to witness the risen Jesus"
    "The demonstration moves from David's grave and the psalm to this Jesus whom God raised. The \
      emphatic first-person plural presents the speakers as accountable witnesses to that raising."
    "testimony.proclamation.corporate_witness",
  contested "R.GA.ACTS2.32.NARRATED_KERYGMA"
    "SRC.NT.ACTS.2.22-36"
    "The speech attests the community's proclamation as presented in Acts"
    "Peter's witness formula is embedded in a speech built from Psalms 16 and 110. A historian can treat \
      it as evidence of a preached interpretation while counting the reported speech as one transmitted \
      account."
    "testimony.proclamation.narrated_speech",

  contested "R.GA.ACTS17.31.PUBLIC_ASSURANCE"
    "SRC.NT.ACTS.17.22-31"
    "The reported resurrection supplies a warrant open to public consideration"
    "Πίστιν παρασχών takes all as recipients. The raising is offered to the Athenian audience as grounds \
      for Paul's declaration that the appointed man will judge."
    "testimony.resurrection.public_warrant",
  contested "R.GA.ACTS17.31.DIVINE_PLEDGE"
    "SRC.NT.ACTS.17.22-31"
    "The raising primarily functions as God's pledge of future judgment"
    "The sentence first names a fixed day and an appointed judge. Πίστις can denote the assurance God \
      gives of that future event, leaving the question of independent access to the raising outside the \
      speech."
    "judgment.assurance.divine_pledge",

  -- Judgment, refusal and restoration
  contested "R.GA.MATT10.28.ONTOLOGICAL_DESTRUCTION"
    "SRC.NT.MATT.10.28"
    "God can bring the whole person to an end"
    "Both ψυχή and σῶμα are objects of ἀπολέσαι. The contrast with persecutors who can kill only the \
      body supports reading the greater destruction as actual loss of personal existence."
    "finality.judgment.conditional_cessation",
  contested "R.GA.MATT10.28.RUIN_WITHOUT_EXTINCTION"
    "SRC.NT.MATT.10.28"
    "Destruction can mean the ruin of a person who continues to exist"
    "Ἀπόλλυμι can describe a loss or ruin whose subject persists, as with the lost sheep in \
      Matthew 10:6. Applying that range to Gehenna makes destruction comprehensive without determining \
      extinction."
    "finality.judgment.enduring_ruin",
  contested "R.GA.MATT10.28.WARNING_CAPABILITY"
    "SRC.NT.MATT.10.28"
    "The warning establishes capacity and directs fear"
    "The governing participle δυνάμενον says what the one feared can do. The exhortation supplies a \
      reason for courage under persecution while leaving open whether that capacity is exercised on any \
      particular person."
    "finality.warning.capacity_only",

  contested "R.GA.MATT12.32.IRREVOCABLE_REFUSAL"
    "SRC.NT.MATT.12.31-32"
    "Blasphemy against the Spirit constitutes an unforgivable refusal"
    "The paired οὔτε expressions deny forgiveness in this age and the coming one. Taken as exhaustive, \
      the warning identifies an offense with a permanently binding consequence."
    "finality.refusal.irrevocable",
  contested "R.GA.MATT12.32.PERSISTENT_OPPOSITION"
    "SRC.NT.MATT.12.31-32"
    "The warning concerns opposition that repudiates the very work of the Spirit"
    "The charge about Beelzebul identifies a posture that calls God's liberating work evil. This reading \
      takes the denial with full seriousness while asking whether someone who later repents still \
      instantiates that posture."
    "finality.refusal.persistence_condition",

  contested "R.GA.MATT25.46.RESTORATIVE_PRUNING"
    "SRC.NT.MATT.25.41-46"
    "The punishment of the coming age is corrective"
    "Κόλασις names a penalty and can carry a corrective purpose. This reading takes αἰώνιος as locating \
      it in the age to come and infers eventual healing. Pruning is an interpretive analogy, and Matthew \
      supplies no explicit endpoint."
    "finality.judgment.restorative_punishment",
  contested "R.GA.MATT25.46.CONDITIONAL_CESSATION"
    "SRC.NT.MATT.25.41-46"
    "The punishment is irreversible loss of life"
    "The verdict assigns life to the righteous and punishment to the others. On a \
      conditional-immortality reading the adjective marks the permanence of a death sentence's effect, \
      without requiring an endlessly experienced process."
    "finality.judgment.conditional_cessation",
  contested "R.GA.MATT25.46.ECT"
    "SRC.NT.MATT.25.41-46"
    "Punishment and life both continue without end"
    "The same αἰώνιον qualifies the two destinations in a balanced sentence. Reading the symmetry as one \
      of duration supports eternal conscious punishment if the condemned continue to experience their \
      penalty."
    "finality.judgment.eternal_conscious_punishment",

  contested "R.GA.MARK9.CONSUMING_FIRE_CESSATION"
    "SRC.NT.MARK.9.43-49"
    "Unquenchable fire completes a destruction no one can arrest"
    "The worm and fire recall the corpses of rebels in Isaiah 66:24. If the image emphasizes the agents \
      that finish consuming their objects, it supports a final destruction of the condemned."
    "finality.judgment.conditional_cessation",
  contested "R.GA.MARK9.ENDLESS_TORMENT"
    "SRC.NT.MARK.9.43-49"
    "The undying worm and inextinguishable fire signify continuing punishment"
    "The two negations in Mark 9:48 present no terminus to either agent. This reading extends the \
      duration of the imagery to the conscious experience of those cast into Gehenna."
    "finality.judgment.eternal_conscious_punishment",
  contested "R.GA.MARK9.PURIFYING_SALT_FIRE"
    "SRC.NT.MARK.9.43-49"
    "Salting with fire gives the ordeal a purifying function"
    "In the salting form of Mark 9:49, the universal subject and the sacrificial salt imagery of \
      Leviticus 2:13 allow fire to stand for testing or purification. Extending the saying to eventual \
      restoration of the condemned is a further inference."
    "finality.judgment.purifying_fire",

  contested "R.GA.LUKE16.26.FIXED_POSTMORTEM_DIVIDE"
    "SRC.NT.LUKE.16.19-31"
    "The fixed chasm makes postmortem separation irreversible"
    "The perfect ἐστήρικται depicts an established barrier, and Abraham explicitly excludes travel in \
      both directions. This reading treats the barrier as disclosing the finality of the dead man's \
      condition."
    "finality.refusal.fixed_after_death",
  contested "R.GA.LUKE16.26.PARABOLIC_HADES_SCOPE"
    "SRC.NT.LUKE.16.19-31"
    "The divide serves the story's warning to its living hearers"
    "The rich man is in Hades while his brothers can still hear Moses and the prophets. The chasm closes \
      off rescue within the parable, leaving the state after the final resurrection beyond the narrated \
      scene."
    "finality.warning.intermediate_state",

  contested "R.GA.JOHN3.19.SELF_EXCLUSION"
    "SRC.NT.JOHN.3.16-21"
    "Preference for darkness makes condemnation a form of self-exclusion"
    "The passage locates judgment in the coming of light and a human preference for darkness. Reading \
      that avoidance as a continuing refusal explains how a person could remain outside life."
    "finality.refusal.self_exclusion",
  contested "R.GA.JOHN3.19.PRESENT_DIAGNOSIS"
    "SRC.NT.JOHN.3.16-21"
    "Present judgment exposes a response that can still change"
    "John 3:17 gives the sending a saving purpose, and John 3:21 describes coming to the light. The \
      aorist preference in John 3:19 describes the response to light without fixing the duration of each \
      person's resistance."
    "finality.refusal.revisable_response",

  contested "R.GA.JOHN6.44.EFFECTUAL_DRAWING"
    "SRC.NT.JOHN.6.37-44"
    "The Father draws those whom the Son will raise"
    "What the Father gives will come in John 6:37. John 6:44 joins the Father's drawing of a person to \
      the Son's promise to raise him, supporting the efficacy of grace for those so given."
    "grace.drawing.effectual",
  contested "R.GA.JOHN6.44.ENABLING_GRACE"
    "SRC.NT.JOHN.6.37-44"
    "The Father's drawing enables a response that can be resisted"
    "The ἐὰν μή construction gives a necessary condition of coming. The one who comes receives the \
      welcome in John 6:37. Whether every person drawn actually comes requires a further inference."
    "grace.drawing.resistible",

  contested "R.GA.JOHN12.32.UNIVERSAL_RESTORATION"
    "SRC.NT.JOHN.12.32"
    "The lifted Jesus will eventually draw every person to himself"
    "The masculine πάντας has no expressed restriction and the future announces what Jesus will do. An \
      effective sense of drawing, informed by John 6:44, yields a universal outcome if coming to Jesus \
      culminates in reconciliation."
    "finality.scope.universal_restoration",
  contested "R.GA.JOHN12.32.NON_COERCIVE_UNIVERSAL_OFFER"
    "SRC.NT.JOHN.12.32"
    "The cross draws people of every nation while leaving a response open"
    "The coming of Greeks in John 12:20 sets a multiethnic horizon. The promise extends the reach of \
      drawing to all peoples, while the distinction between drawing and a completed response allows \
      persistent refusal."
    "finality.scope.non_coercive_universal_offer",

  contested "R.GA.ACTS3.21.UNIVERSAL_RESTORATION"
    "SRC.NT.ACTS.3.21"
    "The promised restoration ultimately includes every person"
    "The genitive πάντων gives restoration a potentially comprehensive scope. Reading the prophetic \
      promises as encompassing every creature yields eventual reconciliation, including the eventual \
      willing return of those now resistant."
    "finality.scope.universal_restoration",
  contested "R.GA.ACTS3.21.NON_COERCIVE_UNIVERSAL_OFFER"
    "SRC.NT.ACTS.3.21"
    "Restoration fulfills the prophets' promises with a genuine call to repent"
    "The relative ὧν connects the scope of restoration to what God announced. Acts 3:19 calls the \
      hearers to turn, and Acts 3:23 warns those who refuse to listen. Renewing the promised order can \
      allow a universally extended invitation whose reception remains open."
    "finality.scope.non_coercive_universal_offer"
]

theorem gospelsActsSources_valid : sourceIdsValid gospelsActsSources = true := by
  decide +kernel

theorem gospelsActsReadings_valid : readingsValid gospelsActsSources gospelsActsReadings = true := by
  decide +kernel

theorem gospelsActsSources_nonempty : 35 ≤ gospelsActsSources.length := by
  decide +kernel

end DDF.Sources
