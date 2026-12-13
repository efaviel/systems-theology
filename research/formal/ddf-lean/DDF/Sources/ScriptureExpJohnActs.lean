import DDF.Sources.Schema

/-!
# Greek sources from the Gospel of John and the Acts of the Apostles (SE7)

Greek excerpts from 25 passages in the Gospel of John and 25 passages in the
Acts of the Apostles, paired with reading options grounded in Greek grammar,
immediate literary context, and manuscript witnesses.

All source IDs use the `SRC.SE7.*` prefix and all reading IDs use the `R.SE7.*`
prefix, remaining disjoint from `ScriptureGospelsActs.lean` and
`ScriptureJohnActsExtended.lean`.

Greek excerpts follow Nestle-Aland, Novum Testamentum Graece, 28th ed. (2012)
and SBLGNT conventions. An ellipsis marks omitted clauses within a pericope,
single brackets retain NA28 textual uncertainty, and double brackets retain
NA28 judgments on passages absent from the earliest witnesses (notably John
7:53-8:11). Transliteration marks long vowels (`ē`, `ō`), writes iota subscript
as `i`, marks rough breathing with `h`, and omits pitch accents.

Manuscript notes follow Gregory-Aland sigla (`P5`, `P38`, `P45`, `P48`, `P66`,
`P74`, `P75`, Sinaiticus `01`, Alexandrinus `02`, Vaticanus `03`, Ephraemi `04`,
Bezae `05`, Laudianus `08`, Washingtonianus `032` / `W`, `f1`, `f13`) and
respect known codex lacunae (including P66 at John 6:12-35a, 15:27, and after
21:9; P75 at John 12:1-2, 14:1-7, and after 15:8; Alexandrinus at John
6:50-8:52; Bezae at John 18:14-20:13, Acts 8:29-10:14, 21:16-18, and after Acts
22:29; and Laudianus at Acts 26:29-28:26).
-/

namespace DDF.Sources

namespace InternalScriptureExpJohnActs

def se7Anchor (id bookName verses subject originalText transliteration : String)
    (keyTerms : List LexicalTerm) (witnesses : List TextualWitness)
    (genre addresseeScope : String) : SourceRecord :=
  let passage := s!"{bookName} {verses}"
  { id, title := s!"{passage}: {subject}"
    payload := .scripture {
      testament := "New Testament", bookName, passage, language := .greek
      originalText, transliteration, keyTerms, witnesses, genre, addresseeScope } }

def se7Reading (readingId sourceId label originalBasis formalParameterTag : String)
    (isContested : Bool := false) : ReadingOption :=
  { readingId, sourceId, label, originalBasis, formalParameterTag, isContested }

end InternalScriptureExpJohnActs
open InternalScriptureExpJohnActs

/-- Greek passages from the Gospel of John and the Acts of the Apostles with
lexical forms, manuscript witnesses, and narrative addressees (50 entries: 25
from John, 25 from Acts). -/
def se7JohnActsSources : List SourceRecord := [
  -- ==========================================================================
  -- 1. Gospel of John (25 passages)
  -- ==========================================================================
  se7Anchor "SRC.SE7.JOHN.1.19-34" "John" "1:19-34"
    "John the Baptist's testimony to the Lamb of God"
    "ἴδε ὁ ἀμνὸς τοῦ θεοῦ ὁ αἴρων τὴν ἁμαρτίαν τοῦ κόσμου … κἀγὼ ἑώρακα καὶ μεμαρτύρηκα ὅτι οὗτός ἐστιν ὁ υἱὸς τοῦ θεοῦ."
    "ide ho amnos tou theou ho airōn tēn hamartian tou kosmou … kagō heōraka kai memartyrēka hoti houtos estin ho huios tou theou."
    [⟨"ἀμνός", "amnos",
      "Nominative masculine singular predicate designation applied to Jesus by John the Baptist in John 1:29 (repeated in 1:36).",
      ["lamb", "Passover lamb", "sacrificial lamb"]⟩,
     ⟨"αἴρω", "airō",
      "Present active participle nominative masculine singular (αἴρων), denoting taking away or lifting off sin.",
      ["take away", "lift up", "bear away"]⟩,
     ⟨"μαρτυρέω", "martyreō",
      "Perfect active indicative first singular (μεμαρτύρηκα) paired with perfect ἑώρακα, expressing completed seeing and standing testimony.",
      ["bear witness", "testify", "attest"]⟩]
    [⟨"NA28 / P66 / P75 / Vaticanus (03)",
      "All three early Alexandrian witnesses preserve the Lamb-of-God statement in 1:29 and read ὁ υἱὸς τοῦ θεοῦ ('the Son of God') in 1:34.",
      "High stability in 1:29; title variant noted in 1:34"⟩,
     ⟨"Sinaiticus (01*) / P5 / P106vid",
      "Early witnesses including original Sinaiticus, P5, and Old Syriac read ὁ ἐκλεκτὸς τοῦ θεοῦ ('the Chosen One of God') in 1:34, matching Isaiah 42:1 wording.",
      "Title variant in 1:34"⟩]
    "Testimony and identification narrative"
    "Priests and Levites sent from Jerusalem question John at Bethany beyond the Jordan; the next day John points out Jesus to his hearers.",

  se7Anchor "SRC.SE7.JOHN.1.35-51" "John" "1:35-51"
    "Come and see: the first disciples meet Jesus"
    "λέγει αὐτοῖς· ἔρχεσθε καὶ ὄψεσθε … λέγει αὐτῷ ὁ Φίλιππος· ἔρχου καὶ ἴδε … ἀμὴν ἀμὴν λέγω ὑμῖν, ὄψεσθε τὸν οὐρανὸν ἀνεῳγότα καὶ τοὺς ἀγγέλους τοῦ θεοῦ ἀναβαίνοντας καὶ καταβαίνοντας ἐπὶ τὸν υἱὸν τοῦ ἀνθρώπου."
    "legei autois: erchesthe kai opsesthe … legei autōi ho Philippos: erchou kai ide … amēn amēn legō hymin, opsesthe ton ouranon aneōigota kai tous angelous tou theou anabainontas kai katabainontas epi ton huion tou anthrōpou."
    [⟨"ἔρχομαι", "erchomai",
      "Present middle imperatives second plural (ἔρχεσθε, 1:39) and second singular (ἔρχου, 1:46), inviting the hearers to come and look.",
      ["come", "approach", "draw near"]⟩,
     ⟨"ὁράω", "horaō",
      "Future middle indicative second plural (ὄψεσθε, 1:39, 51) and aorist active imperative second singular (ἴδε, 1:46).",
      ["see", "observe", "experience directly"]⟩,
     ⟨"ἀνοίγω", "anoigō",
      "Perfect active participle accusative masculine singular (ἀνεῳγότα), describing heaven standing open over the Son of Man.",
      ["open", "stand open", "unseal"]⟩]
    [⟨"NA28 / P66 / P75 / Sinaiticus (01) / Vaticanus (03)",
      "Early Alexandrian witnesses agree on the invitations in 1:39 and 1:46 and omit ἀπ᾽ ἄρτι ('from now on') in 1:51.",
      "High stability"⟩,
     ⟨"Alexandrinus (02) / Washingtonianus (W)",
      "Later uncials insert ἀπ᾽ ἄρτι before ὄψεσθε in 1:51, likely harmonized from Matthew 26:64.",
      "Minor temporal harmonization in later manuscripts"⟩]
    "Call narrative with linked invitations"
    "Two disciples of John (including Andrew), Simon Peter, Philip, and Nathanael, who questions Nazareth, meet Jesus in sequence.",

  se7Anchor "SRC.SE7.JOHN.2.13-18" "John" "2:13-18"
    "Clearing the temple courts and zeal for the Father's house"
    "καὶ ποιήσας φραγέλλιον ἐκ σχοινίων πάντας ἐξέβαλεν ἐκ τοῦ ἱεροῦ τά τε πρόβατα καὶ τοὺς βόας … μὴ ποιεῖτε τὸν οἶκον τοῦ πατρός μου οἶκον ἐμπορίου … ὁ ζῆλος τοῦ οἴκου σου καταφάγεταί με."
    "kai poiēsas phragellion ek schoiniōn pantas exebalen ek tou hierou ta te probata kai tous boas … mē poieite ton oikon tou patros mou oikon emporiou … ho zēlos tou oikou sou kataphagetai me."
    [⟨"ἱερόν", "hieron",
      "Genitive neuter singular (ἱεροῦ), denoting the broader outer temple precinct rather than the inner sanctuary (ναός).",
      ["temple precincts", "outer temple courts", "sacred enclosure"]⟩,
     ⟨"ἐμπόριον", "emporion",
      "Genitive neuter singular (ἐμπορίου, NT hapax), describing a place of buying and selling.",
      ["marketplace", "house of trade", "commercial exchange"]⟩,
     ⟨"ζῆλος", "zēlos",
      "Nominative masculine singular (ζῆλος) from LXX Psalm 68:10, paired with future middle καταφάγεταί ('will consume').",
      ["zeal", "ardent devotion", "jealous passion"]⟩]
    [⟨"NA28 / P66 / P75 / Vaticanus (03)",
      "Both Bodmer papyri and Vaticanus preserve the cord-whip action, the explicit specification of sheep and cattle (τά τε πρόβατα καὶ τοὺς βόας), and the Psalm 69:9 citation; P66 adds ὡς ('like') before φραγέλλιον.",
      "High stability; minor qualifying particle in P66"⟩,
     ⟨"Sinaiticus (01) / Alexandrinus (02)",
      "Both uncials support the future tense καταφάγεταί ('will consume') in 2:17 against the aorist of LXX Psalm 68:10.",
      "Future-tense wording firmly attested"⟩]
    "Passover temple-clearing narrative and dispute"
    "Passover pilgrims, animal sellers, moneychangers, Jerusalem temple authorities asking for a sign, and observing disciples.",

  se7Anchor "SRC.SE7.JOHN.3.22-36" "John" "3:22-36"
    "He must increase, I must decrease, and abiding wrath"
    "ἐκεῖνον δεῖ αὐξάνειν, ἐμὲ δὲ ἐλαττοῦσθαι … ὁ πιστεύων εἰς τὸν υἱὸν ἔχει ζωὴν αἰώνιον· ὁ δὲ ἀπειθῶν τῷ υἱῷ οὐκ ὄψεται ζωήν, ἀλλ᾽ ἡ ὀργὴ τοῦ θεοῦ μένει ἐπ᾽ αὐτόν."
    "ekeinon dei auxanein, eme de elattousthai … ho pisteuōn eis ton huion echei zōēn aiōnion; ho de apeithōn tōi huiōi ouk opsetai zōēn, all' hē orgē tou theou menei ep' auton."
    [⟨"αὐξάνω", "auxanō",
      "Present active infinitive (αὐξάνειν) governed by impersonal δεῖ, stating what must grow.",
      ["increase", "grow", "rise in prominence"]⟩,
     ⟨"ἐλαττόω", "elattoō",
      "Present passive infinitive (ἐλαττοῦσθαι) governed by δεῖ, paired in contrast with αὐξάνειν.",
      ["decrease", "become less", "step back"]⟩,
     ⟨"ἀπειθέω", "apeitheō",
      "Present active participle nominative masculine singular (ἀπειθῶν), set in contrast with ὁ πιστεύων ('the one who trusts').",
      ["disobey", "refuse trust", "reject allegiance"]⟩]
    [⟨"NA28 / P66 / P75 / Sinaiticus (01) / Vaticanus (03)",
      "Early Alexandrian witnesses agree on John's saying in 3:30 and the present-tense verb μένει ('remains') in 3:36.",
      "High stability"⟩,
     ⟨"Alexandrinus (02) / Codex Bezae (05 / D)",
      "Early Greek manuscripts lack quotation marks, leaving the boundary between John's speech and the narrator's continuation in 3:31-36 unmarked.",
      "Text stable; speaker boundary in 3:31-36 is unmarked in Greek"⟩]
    "Baptist's reply and discourse on the Son"
    "John's disciples near Aenon, concerned that crowds are going to Jesus to be baptized, followed by statements in 3:31-36 addressed to the same hearers or Gospel readers.",

  se7Anchor "SRC.SE7.JOHN.4.1-20.25-42" "John" "4:1-20, 25-42"
    "The Samaritan woman at Jacob's well and the townspeople"
    "οὐ γὰρ συγχρῶνται Ἰουδαῖοι Σαμαρίταις … τὸ ὕδωρ ὃ δώσω αὐτῷ γενήσεται ἐν αὐτῷ πηγὴ ὕδατος ἁλλομένου εἰς ζωὴν αἰώνιον … δεῦτε ἴδετε ἄνθρωπον ὃς εἶπέν μοι πάντα ἃ ἐποίησα· μήτι οὗτός ἐστιν ὁ Χριστός; … αὐτοὶ γὰρ ἀκηκόαμεν καὶ οἴδαμεν ὅτι οὗτός ἐστιν ἀληθῶς ὁ σωτὴρ τοῦ κόσμου."
    "ou gar synchrōntai Ioudaioi Samaritais … to hydōr ho dōsō autōi genēsetai en autōi pēgē hydatos hallomenou eis zōēn aiōnion … deute idete anthrōpon hos eipen moi panta ha epoiēsa; mēti houtos estin ho Christos? … autoi gar akēkoamen kai oidamen hoti houtos estin alēthōs ho sōtēr tou kosmou."
    [⟨"συγχράομαι", "synchraomai",
      "Present middle indicative third plural (συγχρῶνται, NT hapax), referring either to shared vessels or general social dealings.",
      ["share vessels with", "associate with", "have dealings with"]⟩,
     ⟨"ἅλλομαι", "hallomai",
      "Present middle participle genitive neuter singular (ἁλλομένου), describing spring water welling up continuously.",
      ["spring up", "leap", "bubble forth"]⟩,
     ⟨"σωτήρ", "sōtēr",
      "Nominative masculine singular (σωτήρ) with genitive τοῦ κόσμου, the title spoken by the Samaritan townspeople in 4:42.",
      ["savior", "deliverer", "preserver"]⟩]
    [⟨"NA28 / P66 / P75 / Vaticanus (03)",
      "The Bodmer papyri and Vaticanus retain the explanatory aside in 4:9b, read ἃ ἐποίησα in 4:29, and print the shorter confession ὁ σωτὴρ τοῦ κόσμου without ὁ Χριστός in 4:42.",
      "High stability in core dialogue and Samaritan witness"⟩,
     ⟨"Sinaiticus (01*) / Codex Bezae (05 / D)",
      "Original Sinaiticus and Bezae omit the parenthetical remark in 4:9b ('for Jews do not share vessels with Samaritans'); A and D append ὁ Χριστός in 4:42.",
      "Notable explanatory-gloss variation in 4:9b and expansion in 4:42"⟩]
    "Dialogue at the well and village report"
    "An unnamed Samaritan woman at Jacob's well near Sychar, Jesus' returning disciples, and the Samaritan townspeople who hear her report and invite Jesus to stay.",

  se7Anchor "SRC.SE7.JOHN.5.1-16" "John" "5:1-16"
    "Healing at the Jerusalem pool and Sabbath dispute"
    "θέλεις ὑγιὴς γενέσθαι; … ἔγειρε ἆρον τὸν κράβαττόν σου καὶ περιπάτει … ἴδε ὑγιὴς γέγονας· μηκέτι ἁμάρτανε, ἵνα μὴ χεῖρόν σοί τι γένηται."
    "theleis hygiēs genesthai? … egeire aron ton krabatton sou kai peripatei … ide hygiēs gegonas; mēketi hamartane, hina mē cheiron soi ti genētai."
    [⟨"ὑγιής", "hygiēs",
      "Nominative masculine singular predicate adjective (ὑγιής) repeated in 5:6, 9, 11, and 14.",
      ["whole", "sound", "healed"]⟩,
     ⟨"κράβαττος", "krabattos",
      "Accusative masculine singular (κράβαττόν), a portable mat carried on the Sabbath.",
      ["mat", "pallet", "cot"]⟩,
     ⟨"ἁμαρτάνω", "hamartanō",
      "Present active imperative second singular with μηκέτι (μηκέτι ἁμάρτανε), commanding the healed man to stop sinning lest something worse happen to him.",
      ["sin", "go on sinning", "err morally"]⟩]
    [⟨"NA28 / P66 / P75 / Sinaiticus (01) / Vaticanus (03) / Washingtonianus (W)",
      "The earliest papyri and primary uncials completely omit John 5:3b-4 (waiting for the water's stirring and the angel troubling the pool), which NA28 relegates to the apparatus; the pool name varies among Βηθζαθά (01, L), Βηθσαϊδά (P75, 03, W), and Βηθεσδά (02, C).",
      "Major secondary addition excluded at 5:3b-4; core healing and temple warning stable"⟩,
     ⟨"Alexandrinus (02) / Codex Bezae (05 / D)",
      "Alexandrinus includes the angel explanation in 5:4, while Codex Bezae includes 5:3b but omits 5:4, showing two stages of an explanatory expansion absent from the earliest papyri and uncials.",
      "Two-stage secondary expansion in later witnesses"⟩]
    "Healing narrative and Sabbath dispute"
    "A man ill for thirty-eight years by the pool near the Sheep Gate in Jerusalem, and Jerusalem authorities who object to carrying a mat on the Sabbath.",

  se7Anchor "SRC.SE7.JOHN.6.1-15" "John" "6:1-15"
    "Feeding five thousand and withdrawing from the crowd"
    "ἔλαβεν οὖν τοὺς ἄρτους ὁ Ἰησοῦς καὶ εὐχαριστήσας διέδωκεν τοῖς ἀνακειμένοις … Ἰησοῦς οὖν γνοὺς ὅτι μέλλουσιν ἔρχεσθαι καὶ ἁρπάζειν αὐτὸν ἵνα ποιήσωσιν βασιλέα, ἀνεχώρησεν πάλιν εἰς τὸ ὄρος αὐτὸς μόνος."
    "elaben oun tous artous ho Iēsous kai eucharistēsas diedōken tois anakeimenois … Iēsous oun gnous hoti mellousin erchesthai kai harpazein auton hina poiēsōsin basilea, anechōrēsen palin eis to oros autos monos."
    [⟨"εὐχαριστέω", "eucharisteō",
      "Aorist active participle nominative masculine singular (εὐχαριστήσας), reporting Jesus' thanksgiving before distributing the loaves.",
      ["give thanks", "offer thanksgiving", "bless gratefully"]⟩,
     ⟨"ἁρπάζω", "harpazō",
      "Present active infinitive (ἁρπάζειν) after μέλλουσιν, naming the crowd's intent to seize Jesus and make him king.",
      ["seize by force", "snatch", "carry off"]⟩,
     ⟨"ἀναχωρέω", "anachōreō",
      "Aorist active indicative third singular (ἀνεχώρησεν), reporting Jesus' solitary departure to the mountain.",
      ["withdraw", "retreat", "depart quietly"]⟩]
    [⟨"NA28 / P75 / Vaticanus (03) / Alexandrinus (02) / Codex Bezae (05 / D)",
      "P75 and major uncials preserve both the thanksgiving distribution and the withdrawal verb ἀνεχώρησεν in 6:15; P66 breaks off after 6:11 and is lacunose through 6:35a.",
      "High stability"⟩,
     ⟨"Sinaiticus (01*)",
      "Original Sinaiticus reads φεύγει ('he flees') in 6:15 instead of ἀνεχώρησεν ('he withdrew').",
      "Lexical variant describing Jesus' departure in 6:15"⟩]
    "Passover feeding narrative and withdrawal"
    "A crowd of five thousand men gathered near Passover by the Sea of Tiberias, along with Philip, Andrew, and a boy supplying barley loaves and fish.",

  se7Anchor "SRC.SE7.JOHN.6.25-36" "John" "6:25-36"
    "True bread from heaven and the work of God"
    "ἐργάζεσθε μὴ τὴν βρῶσιν τὴν ἀπολλυμένην, ἀλλὰ τὴν βρῶσιν τὴν μένουσαν εἰς ζωὴν αἰώνιον … τοῦτό ἐστιν τὸ ἔργον τοῦ θεοῦ ἵνα πιστεύητε εἰς ὃν ἀπέστειλεν ἐκεῖνος … ἐγώ εἰμι ὁ ἄρτος τῆς ζωῆς· ὁ ἐρχόμενος πρὸς ἐμὲ οὐ μὴ πεινάσῃ, καὶ ὁ πιστεύων εἰς ἐμὲ οὐ μὴ διψήσει πώποτε."
    "ergazesthe mē tēn brōsin tēn apollymenēn, alla tēn brōsin tēn menousan eis zōēn aiōnion … touto estin to ergon tou theou hina pisteuēte eis hon apesteilen ekeinos … egō eimi ho artos tēs zōēs; ho erchomenos pros eme ou mē peinasēi, kai ho pisteuōn eis eme ou mē dipsēsei pōpote."
    [⟨"βρῶσις", "brōsis",
      "Accusative feminine singular (βρῶσιν), contrasting food that perishes (τὴν ἀπολλυμένην) with food that remains to eternal life.",
      ["food", "sustenance", "eating"]⟩,
     ⟨"ἔργον", "ergon",
      "Nominative neuter singular (ἔργον), answering the crowd's plural τὰ ἔργα τοῦ θεοῦ (6:28) with a single ἵνα clause about believing.",
      ["work", "deed", "required action"]⟩,
     ⟨"ἄρτος", "artos",
      "Nominative masculine singular (ἄρτος) in the predicate saying ἐγώ εἰμι ὁ ἄρτος τῆς ζωῆς, set beside the manna citation in 6:31.",
      ["bread", "loaf", "life-giving sustenance"]⟩]
    [⟨"NA28 / P75 / Vaticanus (03) / Sinaiticus (01)",
      "P75, Sinaiticus, and Vaticanus preserve the Bread of Life dialogue intact; P66 is lacunose from 6:12 through 6:35a and resumes in 6:35b.",
      "High stability"⟩,
     ⟨"Alexandrinus (02) / Codex Bezae (05 / D) / Washingtonianus (W)",
      "In 6:35 NA28 follows 01, 02, and D in printing future indicative διψήσει after οὐ μή, while P75, 03, and W read aorist subjunctive διψήσῃ with identical emphatic negation.",
      "Minor mood variation without semantic shift"⟩]
    "Capernaum dialogue on manna and the bread of life"
    "Members of the crowd who crossed the lake to Capernaum looking for Jesus and asking for a sign like the manna in the wilderness.",

  se7Anchor "SRC.SE7.JOHN.6.60-71" "John" "6:60-71"
    "The hard saying, Spirit-giving words, and Peter's confession"
    "σκληρός ἐστιν ὁ λόγος οὗτος· τίς δύναται αὐτοῦ ἀκούειν; … τὸ πνεῦμά ἐστιν τὸ ζῳοποιοῦν, ἡ σὰρξ οὐκ ὠφελεῖ οὐδέν· τὰ ῥήματα ἃ ἐγὼ λελάληκα ὑμῖν πνεῦμά ἐστιν καὶ ζωή ἐστιν … κύριε, πρὸς τίνα ἀπελευσόμεθα; ῥήματα ζωῆς αἰωνίου ἔχεις, καὶ ἡμεῖς πεπιστεύκαμεν καὶ ἐγνώκαμεν ὅτι σὺ εἶ ὁ ἅγιος τοῦ θεοῦ."
    "sklēros estin ho logos houtos; tis dynatai autou akouein? … to pneuma estin to zōopoioun, hē sarx ouk ōphelei ouden; ta rhēmata ha egō lelalēka hymin pneuma estin kai zōē estin … kyrie, pros tina apeleusometha? rhēmata zōēs aiōniou echeis, kai hēmeis pepisteukamen kai egnōkamen hoti sy ei ho hagios tou theou."
    [⟨"σκληρός", "sklēros",
      "Nominative masculine singular predicate adjective (σκληρός) describing Jesus' speech in the reaction of grumbling disciples.",
      ["hard", "harsh", "offensive"]⟩,
     ⟨"ζῳοποιέω", "zōopoieō",
      "Present active participle nominative neuter singular (ζῳοποιοῦν), contrasting what gives life (τὸ πνεῦμα) with ἡ σάρξ ('the flesh').",
      ["give life", "make alive", "vivify"]⟩,
     ⟨"ἅγιος", "hagios",
      "Substantival adjective nominative masculine singular (ὁ ἅγιος τοῦ θεοῦ) in Peter's reply in 6:69.",
      ["holy one", "consecrated one", "set apart"]⟩]
    [⟨"NA28 / P66 / P75 / Sinaiticus (01) / Vaticanus (03) / Washingtonianus (W)",
      "Both Bodmer papyri and the primary Alexandrian uncials support the terse confession ὁ ἅγιος τοῦ θεοῦ in 6:69 (Alexandrinus is lacunose from 6:50 to 8:52).",
      "High stability in earliest strata"⟩,
     ⟨"Byzantine tradition / Codex Bezae (05 / D)",
      "Later witnesses harmonize 6:69 toward Matthew 16:16 (reading ὁ Χριστὸς ὁ υἱὸς τοῦ θεοῦ [τοῦ ζῶντος]); P66 reads ὁ Χριστὸς ὁ ἅγιος τοῦ θεοῦ.",
      "Clear Synoptic harmonization in secondary witnesses"⟩]
    "Departure of disciples and Peter's reply"
    "Disciples in Capernaum who grumble and turn back from following Jesus, followed by Jesus questioning the Twelve and Simon Peter answering.",

  se7Anchor "SRC.SE7.JOHN.7.53-8.11" "John" "7:53-8:11"
    "The woman caught in adultery (Pericope Adulterae)"
    "[[… ὁ ἀναμάρτητος ὑμῶν πρῶτος ἐπ᾽ αὐτὴν βαλέτω λίθον … οὐδὲ ἐγώ σε κατακρίνω· πορεύου, [καὶ] ἀπὸ τοῦ νῦν μηκέτι ἁμάρτανε.]]"
    "[[… ho anamartētos hymōn prōtos ep' autēn baletō lithon … oude egō se katakrinō; poreuou, [kai] apo tou nyn mēketi hamartane.]]"
    [⟨"ἀναμάρτητος", "anamartētos",
      "Nominative masculine singular substantival adjective (ἀναμάρτητος, NT hapax) with partitive genitive ὑμῶν in 8:7.",
      ["without sin", "guiltless", "blameless"]⟩,
     ⟨"κατακρίνω", "katakrinō",
      "Present active indicative first singular (κατακρίνω) with οὐδέ in 8:11 after the accusers depart.",
      ["condemn", "pass sentence against", "adjudge guilty"]⟩,
     ⟨"ἁμαρτάνω", "hamartanō",
      "Present active imperative second singular with μηκέτι (μηκέτι ἁμάρτανε) in 8:11.",
      ["sin", "continue sinning", "transgress"]⟩]
    [⟨"NA28 / P66 / P75 / Sinaiticus (01) / Vaticanus (03) / Washingtonianus (W)",
      "John 7:53-8:11 is absent from P66, P75, Sinaiticus (01), Vaticanus (03, which places a marginal distigme at 7:52), Washingtonianus (W), and leaf-space calculations for Alexandrinus (02) and Ephraemi (04); NA28 encloses the unit in double square brackets [[...]].",
      "Absent from all earliest Greek manuscripts; double-bracketed in NA28"⟩,
     ⟨"Codex Bezae (05 / D) / Family 1 (f1) / Family 13 (f13)",
      "Codex Bezae (5th c.) is the earliest surviving Greek manuscript containing the pericope here; f1 places it after John 21:25, f13 places it after Luke 21:38, and numerous manuscripts mark it with obeli or asterisks.",
      "Floating location and high internal textual variability across later witnesses"⟩]
    "Temple controversy narrative (textually floating unit)"
    "Scribes and Pharisees bring a woman caught in adultery before Jesus in the temple courts without the man involved; after they leave, Jesus speaks to the woman.",

  se7Anchor "SRC.SE7.JOHN.8.33-47" "John" "8:33-47"
    "Dispute over Abraham's paternity and lying"
    "ὑμεῖς ἐκ τοῦ πατρὸς τοῦ διαβόλου ἐστὲ καὶ τὰς ἐπιθυμίας τοῦ πατρὸς ὑμῶν θέλετε ποιεῖν. ἐκεῖνος ἀνθρωποκτόνος ἦν ἀπ᾽ ἀρχῆς καὶ ἐν τῇ ἀληθείᾳ οὐκ ἔστηκεν, ὅτι οὐκ ἔστιν ἀλήθεια ἐν αὐτῷ. ὅταν λαλῇ τὸ ψεῦδος, ἐκ τῶν ἰδίων λαλεῖ, ὅτι ψεύστης ἐστὶν καὶ ὁ πατὴρ αὐτοῦ … ὁ ὢν ἐκ τοῦ θεοῦ τὰ ῥήματα τοῦ θεοῦ ἀκούει· διὰ τοῦτο ὑμεῖς οὐκ ἀκούετε, ὅτι ἐκ τοῦ θεοῦ οὐκ ἐστέ."
    "hymeis ek tou patros tou diabolou este kai tas epithymias tou patros hymōn thelete poiein. ekeinos anthrōpoktonos ēn ap' archēs kai en tēi alētheiai ouk estēken, hoti ouk estin alētheia en autōi. hotan lalēi to pseudos, ek tōn idiōn lalei, hoti pseustēs estin kai ho patēr autou … ho ōn ek tou theou ta rhēmata tou theou akouei; dia touto hymeis ouk akouete, hoti ek tou theou ouk este."
    [⟨"διάβολος", "diabolos",
      "Genitive masculine singular (τοῦ διαβόλου) in apposition to τοῦ πατρός in 8:44, paired with doing the father's desires.",
      ["devil", "slanderer", "adversary"]⟩,
     ⟨"ἀνθρωποκτόνος", "anthrōpoktonos",
      "Nominative masculine singular predicate noun (ἀνθρωποκτόνος, only here and 1 John 3:15 in NT), paired with ἀπ᾽ ἀρχῆς ('from the beginning').",
      ["murderer", "manslayer", "killer of humans"]⟩,
     ⟨"ψεῦδος", "pseudos",
      "Accusative neuter singular (τὸ ψεῦδος), a candidate antecedent for genitive αὐτοῦ in καὶ ὁ πατὴρ αὐτοῦ (8:44b).",
      ["falsehood", "lie", "deception"]⟩]
    [⟨"NA28 / P66 / P75 / Sinaiticus (01) / Vaticanus (03)",
      "All primary early witnesses preserve the exchange (Alexandrinus 02 is lacunose across 6:50-8:52); NA28 prints smooth-breathing imperfect οὐκ ἔστηκεν in 8:44, matching the unelided form οὐκ.",
      "Textually stable; syntax of 8:44b is grammatically debated"⟩,
     ⟨"Codex Bezae (05 / D) / Washingtonianus (W)",
      "The closing phrase ὅτι ψεύστης ἐστὶν καὶ ὁ πατὴρ αὐτοῦ is attested across Alexandrian and Western witnesses, leaving open grammatically whether αὐτοῦ refers back to τὸ ψεῦδος ('father of lying') or to a masculine antecedent.",
      "Pronoun antecedent in 8:44b debated since antiquity"⟩]
    "Temple controversy dialogue on paternity and truth"
    "Jesus speaks in the Jerusalem temple to interlocutors who claim descent from Abraham while seeking to kill him (8:37, 40).",

  se7Anchor "SRC.SE7.JOHN.9.8-41" "John" "9:8-41"
    "Questioning of the man born blind and Jesus' saying on sight"
    "ἓν οἶδα ὅτι τυφλὸς ὢν ἄρτι βλέπω … σὺ πιστεύεις εἰς τὸν υἱὸν τοῦ ἀνθρώπου; … εἰς κρίμα ἐγὼ εἰς τὸν κόσμον τοῦτον ἦλθον, ἵνα οἱ μὴ βλέποντες βλέπωσιν καὶ οἱ βλέποντες τυφλοὶ γένωνται … νῦν δὲ λέγετε ὅτι βλέπομεν· ἡ ἁμαρτία ὑμῶν μένει."
    "hen oida hoti typhlos ōn arti blepō … sy pisteueis eis ton huion tou anthrōpou? … eis krima egō eis ton kosmon touton ēlthon, hina hoi mē blepontes blepōsin kai hoi blepontes typhloi genōntai … nyn de legete hoti blepomen; hē hamartia hymōn menei."
    [⟨"ἀποσυνάγωγος", "aposynagōgos",
      "Predicate adjective in 9:22 (occurring only in John 9:22, 12:42, 16:2), naming expulsion from the synagogue.",
      ["put out of the synagogue", "expelled from the assembly", "excommunicated"]⟩,
     ⟨"κρίμα", "krima",
      "Accusative neuter singular (κρίμα) after εἰς in 9:39, followed by a ἵνα clause reversing sight and blindness.",
      ["judgment", "discriminating verdict", "sifting decision"]⟩,
     ⟨"τυφλός", "typhlos",
      "Nominative masculine singular and plural (τυφλός / τυφλοί), shifting in the chapter from physical blindness (9:1, 25) to the Pharisees' claim to see (9:39-41).",
      ["blind", "unseeing", "unable to see"]⟩]
    [⟨"NA28 / P66 / P75 / Sinaiticus (01) / Vaticanus (03) / Washingtonianus (W)",
      "The earliest papyri and Alexandrian uncials read τὸν υἱὸν τοῦ ἀνθρώπου ('the Son of Man') in 9:35; P75, 01*, and W omit 9:38-39a (the blind man's worship), whereas P66, 02, 03, and D preserve it.",
      "High stability in the questioning; title variant in 9:35 and omission variant in 9:38-39a"⟩,
     ⟨"Alexandrinus (02) / Codex Bezae (05 / D)",
      "Alexandrinus, Bezae, and Byzantine witnesses read τὸν υἱὸν τοῦ θεοῦ ('the Son of God') in 9:35, matching more frequent confession formulas elsewhere in John.",
      "Title harmonization in 9:35"⟩]
    "Healing inquiry narrative and dialogue on blindness"
    "Neighbors, the healed man's parents, questioning Pharisees, the healed man expelled from the synagogue, and Jesus addressing him and the Pharisees who hear.",

  se7Anchor "SRC.SE7.JOHN.10.1-9" "John" "10:1-9"
    "The sheepfold, the shepherd's voice, and the gate"
    "καὶ τὰ ἴδια πρόβατα φωνεῖ κατ᾽ ὄνομα καὶ ἐξάγει αὐτά … καὶ τὰ πρόβατα αὐτῷ ἀκολουθεῖ, ὅτι οἴδασιν τὴν φωνὴν αὐτοῦ … ἐγώ εἰμι ἡ θύρα· δι᾽ ἐμοῦ ἐάν τις εἰσέλθῃ σωθήσεται καὶ εἰσελεύσεται καὶ ἐξελεύσεται καὶ νομὴν εὑρήσει."
    "kai ta idia probata phōnei kat' onoma kai exagei auta … kai ta probata autōi akolouthei, hoti oidasin tēn phōnēn autou … egō eimi hē thyra; di' emou ean tis eiselthēi sōthēsetai kai eiseleusetai kai exeleusetai kai nomēn heurēsei."
    [⟨"θύρα", "thyra",
      "Nominative feminine singular (ἡ θύρα) in 10:7 and 10:9, designating the entrance to the sheepfold.",
      ["door", "gate", "entrance"]⟩,
     ⟨"φωνή", "phōnē",
      "Accusative feminine singular (φωνήν), the basis on which the sheep follow the shepherd (10:4) and do not follow a stranger (10:5).",
      ["voice", "call", "sound"]⟩,
     ⟨"νομή", "nomē",
      "Accusative feminine singular (νομήν), the pasture found by those entering and going out through the gate (10:9).",
      ["pasture", "nourishment", "grazing ground"]⟩]
    [⟨"NA28 / P66 / P45 / Sinaiticus (01) / Vaticanus (03)",
      "P45 (extant from 10:7), P66, Sinaiticus, and Vaticanus support ἡ θύρα ('the gate') in 10:7 and 10:9 alongside the contrast with thieves and robbers.",
      "High stability"⟩,
     ⟨"P75 / Sahidic Coptic",
      "P75 uniquely reads ὁ ποιμήν ('the shepherd') in 10:7 (while reading ἡ θύρα in 10:9), smoothing the mixed metaphor between gate and shepherd.",
      "Harmonizing variant in P75 at 10:7"⟩]
    "Figure of speech (paroimia) on sheep and gate"
    "The Pharisees present after the dialogue in John 9, who do not understand the figure of speech Jesus speaks to them (10:6).",

  se7Anchor "SRC.SE7.JOHN.11.1-24" "John" "11:1-24"
    "Jesus' two-day delay and Martha's meeting with him"
    "αὕτη ἡ ἀσθένεια οὐκ ἔστιν πρὸς θάνατον ἀλλ᾽ ὑπὲρ τῆς δόξης τοῦ θεοῦ, ἵνα δοξασθῇ ὁ υἱὸς τοῦ θεοῦ δι᾽ αὐτῆς … ὡς οὖν ἤκουσεν ὅτι ἀσθενεῖ, τότε μὲν ἔμεινεν ἐν ᾧ ἦν τόπῳ δύο ἡμέρας … κύριε, εἰ ἦς ὧδε οὐκ ἂν ἀπέθανεν ὁ ἀδελφός μου· [ἀλλὰ] καὶ νῦν οἶδα ὅτι ὅσα ἂν αἰτήσῃ τὸν θεὸν δώσει σοι ὁ θεός."
    "hautē hē astheneia ouk estin pros thanaton all' hyper tēs doxēs tou theou, hina doxasthēi ho huios tou theou di' autēs … hōs oun ēkousen hoti asthenei, tote men emeinen en hōi ēn topōi dyo hēmeras … kyrie, ei ēs hōde ouk an apethanen ho adelphos mou; [alla] kai nyn oida hoti hosa an aitēsēi ton theon dōsei soi ho theos."
    [⟨"ἀσθένεια", "astheneia",
      "Nominative feminine singular (ἀσθένεια), naming Lazarus's illness in 11:4.",
      ["illness", "weakness", "infirmity"]⟩,
     ⟨"μένω", "menō",
      "Aorist active indicative third singular (ἔμεινεν), stating that Jesus stayed two days in the place where he was after hearing Lazarus was ill (11:6).",
      ["remain", "stay behind", "tarry"]⟩,
     ⟨"δοξάζω", "doxazō",
      "Aorist passive subjunctive third singular (δοξασθῇ) in a ἵνα purpose clause stating the aim of the illness in 11:4.",
      ["be glorified", "be honored", "be revealed in splendor"]⟩]
    [⟨"NA28 / P45 / P66 / P75 / Vaticanus (03)",
      "All three early papyri (P45 at 11:1-10, 18-24; P66; P75) and Vaticanus preserve the statement of Jesus' love (11:5) followed directly by the two-day delay (11:6).",
      "High stability"⟩,
     ⟨"Sinaiticus (01*) / Alexandrinus (02) / Codex Bezae (05 / D)",
      "NA28 brackets [ἀλλὰ] in 11:22 because P75, 01*, 03, C*, and W omit the conjunction while P45, P66, A, and D include it.",
      "Minor adversative particle variation in 11:22"⟩]
    "Illness report, delay, and dialogue with Martha"
    "Messengers from Mary and Martha of Bethany, Jesus' disciples (including Thomas), and Martha meeting Jesus outside Bethany after Lazarus's death.",

  se7Anchor "SRC.SE7.JOHN.12.1-8" "John" "12:1-8"
    "Mary anoints Jesus' feet in Bethany and Judas objects"
    "ἡ οὖν Μαριὰμ λαβοῦσα λίτραν μύρου νάρδου πιστικῆς πολυτίμου ἤλειψεν τοὺς πόδας τοῦ Ἰησοῦ καὶ ἐξέμαξεν ταῖς θριξὶν αὐτῆς τοὺς πόδας αὐτοῦ … ἄφες αὐτήν, ἵνα εἰς τὴν ἡμέραν τοῦ ἐνταφιασμοῦ μου τηρήσῃ αὐτό· τοὺς πτωχοὺς γὰρ πάντοτε ἔχετε μεθ᾽ ἑαυτῶν, ἐμὲ δὲ οὐ πάντοτε ἔχετε."
    "hē oun Mariam labousa litran myrou nardou pistikēs polytimou ēleipsen tous podas tou Iēsou kai exemaxen tais thrixin autēs tous podas autou … aphes autēn, hina eis tēn hēmeran tou entaphiasmou mou tērēsēi auto; tous ptōchous gar pantote echete meth' heautōn, eme de ou pantote echete."
    [⟨"μύρον", "myron",
      "Genitive neuter singular (μύρου), modified by πιστικῆς ('genuine/pure') and πολυτίμου ('very costly'), valued at three hundred denarii (12:5).",
      ["perfumed ointment", "fragrant oil", "spikenard"]⟩,
     ⟨"ἐνταφιασμός", "entaphiasmos",
      "Genitive masculine singular (ἐνταφιασμοῦ), naming the day of burial preparation in 12:7.",
      ["burial preparation", "embalming", "funerary anointing"]⟩,
     ⟨"πτωχός", "ptōchos",
      "Accusative masculine plural (τοὺς πτωχούς), the poor contrasted with Jesus' temporary bodily presence in 12:8 (compare Deut 15:11).",
      ["poor", "destitute", "needy"]⟩]
    [⟨"NA28 / P66 / P75 / Sinaiticus (01) / Vaticanus (03)",
      "P66, P75 (extant from 12:3), Sinaiticus, and Vaticanus read the difficult purpose clause ἵνα ... τηρήσῃ in 12:7 and include 12:8.",
      "High stability in Alexandrian tradition"⟩,
     ⟨"Codex Bezae (05 / D) / Old Syriac (sy^s)",
      "Codex Bezae and Sinaitic Syriac omit 12:8 ('you always have the poor with you'), while later Byzantine copies smooth 12:7 to τετήρηκεν ('she has kept it').",
      "Western omission of 12:8 and syntactic smoothing in 12:7"⟩]
    "Dinner narrative and dispute over anointing oil"
    "Dinner guests in Bethany with Martha, Lazarus, and Mary, together with Judas Iscariot, whom the narrator describes as keeper of the money box who took what was put into it (12:6).",

  se7Anchor "SRC.SE7.JOHN.12.20-31" "John" "12:20-31"
    "Greeks seek Jesus, the grain of wheat, and judgment of this world"
    "κύριε, θέλομεν τὸν Ἰησοῦν ἰδεῖν … ἐὰν μὴ ὁ κόκκος τοῦ σίτου πεσὼν εἰς τὴν γῆν ἀποθάνῃ, αὐτὸς μόνος μένει· ἐὰν δὲ ἀποθάνῃ, πολὺν καρπὸν φέρει … νῦν κρίσις ἐστὶν τοῦ κόσμου τούτου, νῦν ὁ ἄρχων τοῦ κόσμου τούτου ἐκβληθήσεται ἔξω"
    "kyrie, thelomen ton Iēsoun idein … ean mē ho kokkos tou sitou pesōn eis tēn gēn apothanēi, autos monos menei; ean de apothanēi, polyn karpon pherei … nyn krisis estin tou kosmou toutou, nyn ho archōn tou kosmou toutou ekblēthēsetai exō"
    [⟨"κόκκος", "kokkos",
      "Nominative masculine singular (κόκκος) in a conditional saying contrasting a single seed that remains alone with one that dies and bears fruit (12:24).",
      ["grain", "kernel", "seed"]⟩,
     ⟨"κρίσις", "krisis",
      "Nominative feminine singular (κρίσις) preceded by temporal νῦν ('now') in 12:31.",
      ["judgment", "decisive verdict", "trial"]⟩,
     ⟨"ἄρχων", "archōn",
      "Nominative masculine singular (ὁ ἄρχων τοῦ κόσμου τούτου) as subject of future passive ἐκβληθήσεται ἔξω ('will be cast out', 12:31).",
      ["ruler", "prince", "chief power"]⟩]
    [⟨"NA28 / P66 / P75 / Sinaiticus (01) / Vaticanus (03)",
      "Alexandrian witnesses preserve the arrival of Greek pilgrims as the setting for Jesus' 'hour' statement and print ἐκβληθήσεται ἔξω ('will be cast out') in 12:31.",
      "High stability"⟩,
     ⟨"P66* / Codex Bezae (05 / D) / Old Latin",
      "Original P66 and Codex Bezae read βληθήσεται κάτω ('will be cast down') in 12:31.",
      "Directional verb variant in 12:31"⟩]
    "Passover discourse and voice from heaven"
    "Greeks who came to worship at the festival and approached Philip and Andrew, together with the crowd in Jerusalem that hears the voice from heaven.",

  se7Anchor "SRC.SE7.JOHN.12.37-43" "John" "12:37-43"
    "Unbelief after the signs and the citation of Isaiah 6:10"
    "τοσαῦτα δὲ αὐτοῦ σημεῖα πεποιηκότος ἔμπροσθεν αὐτῶν οὐκ ἐπίστευον εἰς αὐτόν … τετύφλωκεν αὐτῶν τοὺς ὀφθαλμοὺς καὶ ἐπώρωσεν αὐτῶν τὴν καρδίαν, ἵνα μὴ ἴδωσιν τοῖς ὀφθαλμοῖς καὶ νοήσωσιν τῇ καρδίᾳ καὶ στραφῶσιν, καὶ ἰάσομαι αὐτούς. ταῦτα εἶπεν Ἠσαΐας ὅτι εἶδεν τὴν δόξαν αὐτοῦ, καὶ ἐλάλησεν περὶ αὐτοῦ … ἠγάπησαν γὰρ τὴν δόξαν τῶν ἀνθρώπων μᾶλλον ἤπερ τὴν δόξαν τοῦ θεοῦ."
    "tosauta de autou sēmeia pepoiēkotos emprosthen autōn ouk episteuon eis auton … tetyphlōken autōn tous ophthalmous kai epōrōsen autōn tēn kardian, hina mē idōsin tois ophthalmois kai noēsōsin tēi kardiai kai straphōsin, kai iasomai autous. tauta eipen Ēsaias hoti eiden tēn doxan autou, kai elalēsen peri autou … ēgapēsan gar tēn doxan tōn anthrōpōn mallon ēper tēn doxan tou theou."
    [⟨"τυφλόω", "typhloō",
      "Perfect active indicative third singular (τετύφλωκεν), rendering Isaiah 6:10 with an active third-person verb rather than the LXX passive or Hebrew imperative.",
      ["blind", "deprive of sight", "darken perception"]⟩,
     ⟨"πωρόω", "pōroō",
      "Aorist active indicative third singular (ἐπώρωσεν), paired with τετύφλωκεν and object τὴν καρδίαν ('the heart').",
      ["harden", "render insensible", "callous"]⟩,
     ⟨"δόξα", "doxa",
      "Accusative feminine singular (δόξαν), used both for what Isaiah saw (12:41) and for human approval preferred by silent believing rulers (12:43).",
      ["glory", "divine splendor", "human approval"]⟩]
    [⟨"NA28 / P66 / P75 / Sinaiticus (01) / Vaticanus (03)",
      "Early Alexandrian witnesses agree on aorist ἐπώρωσεν in 12:40 and causal ὅτι ('because he saw his glory') in 12:41.",
      "High stability in Alexandrian text"⟩,
     ⟨"Codex Bezae (05 / D) / Byzantine tradition",
      "Codex Bezae and later manuscripts read perfect πεπώρωκεν in 12:40 (matching τετύφλωκεν) and temporal ὅτε ('when he saw') in 12:41.",
      "Minor tense and conjunction smoothing"⟩]
    "Narrator's summary with Isaiah quotations"
    "The narrator addresses Gospel readers at the close of Jesus' public ministry, contrasting persistent unbelief with rulers who believe in secret out of fear of synagogue expulsion.",

  se7Anchor "SRC.SE7.JOHN.14.1-5" "John" "14:1-5"
    "Many dwelling places in the Father's house and Thomas's question"
    "μὴ ταρασσέσθω ὑμῶν ἡ καρδία· πιστεύετε εἰς τὸν θεόν, καὶ εἰς ἐμὲ πιστεύετε. ἐν τῇ οἰκίᾳ τοῦ πατρός μου μοναὶ πολλαί εἰσιν· εἰ δὲ μή, εἶπον ἂν ὑμῖν ὅτι πορεύομαι ἑτοιμάσαι τόπον ὑμῖν; … κύριε, οὐκ οἴδαμεν ποῦ ὑπάγεις· πῶς δυνάμεθα τὴν ὁδὸν εἰδέναι;"
    "mē tarassesthō hymōn hē kardia; pisteuete eis ton theon, kai eis eme pisteuete. en tēi oikiai tou patros mou monai pollai eisin; ei de mē, eipon an hymin hoti poreuomai hetoimasai topon hymin? … kyrie, ouk oidamen pou hypageis; pōs dynametha tēn hodon eidenai?"
    [⟨"ταράσσω", "tarassō",
      "Present passive imperative third singular with μή (μὴ ταρασσέσθω) with subject ἡ καρδία in 14:1.",
      ["trouble", "unsettle", "distress deeply"]⟩,
     ⟨"μονή", "monē",
      "Nominative feminine plural (μοναί, only here and 14:23 in NT), cognate with μένω ('remain, stay').",
      ["dwelling place", "room", "abode"]⟩,
     ⟨"ἑτοιμάζω", "hetoimazō",
      "Aorist active infinitive (ἑτοιμάσαι) expressing purpose after πορεύομαι ('I go to prepare a place for you', 14:2).",
      ["prepare", "make ready", "arrange"]⟩]
    [⟨"NA28 / P66 / Sinaiticus (01) / Vaticanus (03) / Alexandrinus (02) / Codex Bezae (05 / D)",
      "Early witnesses attest ὅτι before πορεύομαι in 14:2 (P75 is lacunose in 14:1-7), creating a punctuation choice between a rhetorical question and a causal statement.",
      "High stability; punctuation of 14:2 and indicative vs imperative mood of πιστεύετε in 14:1 are open in Greek"⟩,
     ⟨"Ephraemi Rescriptus (04^c) / Byzantine tradition",
      "Later corrections omit ὅτι in 14:2 to simplify the clause into a straightforward statement ('if it were not so, I would have told you; I go to prepare...').",
      "Secondary simplification of difficult conjunction"⟩]
    "Farewell dialogue with the disciples"
    "The disciples remaining with Jesus at the supper after Peter's predicted denial, with Thomas asking where Jesus is going and how they can know the way.",

  se7Anchor "SRC.SE7.JOHN.15.18-27" "John" "15:18-27"
    "The world's hatred, the Advocate, and the disciples' witness"
    "εἰ ὁ κόσμος ὑμᾶς μισεῖ, γινώσκετε ὅτι ἐμὲ πρῶτον ὑμῶν μεμίσηκεν … ἐμίσησάν με δωρεάν … ὅταν ἔλθῃ ὁ παράκλητος ὃν ἐγὼ πέμψω ὑμῖν παρὰ τοῦ πατρός, τὸ πνεῦμα τῆς ἀληθείας ὃ παρὰ τοῦ πατρὸς ἐκπορεύεται, ἐκεῖνος μαρτυρήσει περὶ ἐμοῦ· καὶ ὑμεῖς δὲ μαρτυρεῖτε, ὅτι ἀπ᾽ ἀρχῆς μετ᾽ ἐμοῦ ἐστε."
    "ei ho kosmos hymas misei, ginōskete hoti eme prōton hymōn memisēken … emisēsan me dōrean … hotan elthēi ho paraklētos hon egō pempsō hymin para tou patros, to pneuma tēs alētheias ho para tou patros ekporeuetai, ekeinos martyrēsei peri emou; kai hymeis de martyreite, hoti ap' archēs met' emou este."
    [⟨"μισέω", "miseō",
      "Present active indicative (μισεῖ) and perfect active indicative (μεμίσηκεν), stating the world's hostility toward Jesus and his disciples.",
      ["hate", "detest", "actively oppose"]⟩,
     ⟨"δωρεάν", "dōrean",
      "Adverbial accusative (δωρεάν, quoting Psalm 35:19 / 69:4), stating that they hated him without cause.",
      ["without cause", "gratuitously", "for no reason"]⟩,
     ⟨"ἐκπορεύομαι", "ekporeuomai",
      "Present middle indicative third singular (ἐκπορεύεται) with παρὰ τοῦ πατρός, describing the Spirit of Truth alongside Jesus' sending (πέμψω).",
      ["proceed", "go forth", "issue from"]⟩]
    [⟨"NA28 / P66 / Sinaiticus (01) / Vaticanus (03)",
      "P66 (extant through 15:26, lacunose at 15:27), Sinaiticus, and Vaticanus preserve both the Psalm citation in 15:25 and the dual witness of Paraclete and disciples in 15:26-27 (P75 ends at 15:8).",
      "High stability"⟩,
     ⟨"Alexandrinus (02) / Codex Bezae (05 / D)",
      "All major Greek uncials agree on ὃ παρὰ τοῦ πατρὸς ἐκπορεύεται in 15:26.",
      "High stability; relation of ἐκπορεύεται and πέμψω debated in later reception"⟩]
    "Farewell warning and promise of the Spirit's witness"
    "The eleven disciples at the farewell meal, told to expect hostility and to bear witness because they have been with Jesus from the beginning.",

  se7Anchor "SRC.SE7.JOHN.18.1-11" "John" "18:1-11"
    "Arrest in the garden and the command to sheath the sword"
    "ὡς οὖν εἶπεν αὐτοῖς· ἐγώ εἰμι, ἀπῆλθον εἰς τὰ ὀπίσω καὶ ἔπεσαν χαμαί … εἰ οὖν ἐμὲ ζητεῖτε, ἄφετε τούτους ὑπάγειν … βάλε τὴν μάχαιραν εἰς τὴν θήκην· τὸ ποτήριον ὃ δέδωκέν μοι ὁ πατὴρ οὐ μὴ πίω αὐτό;"
    "hōs oun eipen autois: egō eimi, apēlthon eis ta opisō kai epesan chamai … ei oun eme zēteite, aphete toutous hypagein … bale tēn machairan eis tēn thēkēn; to potērion ho dedōken moi ho patēr ou mē piō auto?"
    [⟨"μάχαιρα", "machaira",
      "Accusative feminine singular (μάχαιραν), the blade Simon Peter draws to cut off the ear of Malchus, the high priest's servant.",
      ["sword", "short blade", "dagger"]⟩,
     ⟨"θήκη", "thēkē",
      "Accusative feminine singular (θήκην, NT hapax), the sheath into which Jesus tells Peter to return the sword.",
      ["sheath", "scabbard", "receptacle"]⟩,
     ⟨"ποτήριον", "potērion",
      "Accusative neuter singular (ποτήριον), the cup given by the Father in the rhetorical question with emphatic negation οὐ μή (18:11).",
      ["cup", "appointed portion", "cup of suffering"]⟩]
    [⟨"NA28 / P66 / Sinaiticus (01) / Vaticanus (03) / Codex Bezae (05 / D)",
      "P66, Alexandrian uncials, and Codex Bezae (extant through 18:13 before its 18:14-20:13 lacuna) attest Jesus telling the arresting party to let the others go and telling Peter to put away the sword.",
      "High stability"⟩,
     ⟨"Alexandrinus (02) / Washingtonianus (W)",
      "Minor variations occur in pronoun order and adding σου after μάχαιραν (02, D, W).",
      "High stability across textual streams"⟩]
    "Arrest narrative"
    "Judas, a Roman cohort and temple officers, the high priest's servant Malchus, Simon Peter, and the disciples whom Jesus tells the arresting party to let go.",

  se7Anchor "SRC.SE7.JOHN.18.19-24" "John" "18:19-24"
    "Questioning before Annas and challenging an officer's blow"
    "ἐγὼ παρρησίᾳ λελάληκα τῷ κόσμῳ· ἐγὼ πάντοτε ἐδίδαξα ἐν συναγωγῇ καὶ ἐν τῷ ἱερῷ, ὅπου πάντες οἱ Ἰουδαῖοι συνέρχονται, καὶ ἐν κρυπτῷ ἐλάλησα οὐδέν … εἰ κακῶς ἐλάλησα, μαρτύρησον περὶ τοῦ κακοῦ· εἰ δὲ καλῶς, τί με δέρεις;"
    "egō parrhēsiai lelalēka tōi kosmōi; egō pantote edidaxa en synagōgēi kai en tōi hierōi, hopou pantes hoi Ioudaioi synerchontai, kai en kryptōi elalēsa ouden … ei kakōs elalēsa, martyrēson peri tou kakou; ei de kalōs, ti me dereis?"
    [⟨"παρρησία", "parrhēsia",
      "Dative feminine singular used adverbially (παρρησίᾳ), describing Jesus' open public speaking in synagogue and temple in contrast with ἐν κρυπτῷ ('in secret').",
      ["openness", "public candor", "plain speech"]⟩,
     ⟨"μαρτυρέω", "martyreō",
      "Aorist active imperative second singular (μαρτύρησον), demanding testimony about anything spoken wrongly.",
      ["testify", "provide evidence", "bear witness"]⟩,
     ⟨"δέρω", "derō",
      "Present active indicative second singular (δέρεις), questioning why the officer strikes him if he spoke well.",
      ["strike", "beat", "flog"]⟩]
    [⟨"NA28 / P66 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03) / Washingtonianus (W)",
      "All extant Greek witnesses preserve Jesus' defense of open teaching and his challenge to the strike (P75 and Codex Bezae are lacunose here).",
      "High stability in Greek tradition"⟩,
     ⟨"Sinaitic Syriac (sy^s)",
      "The Old Syriac transposes 18:24 earlier (after 18:13) to harmonize the questioning under Annas and Caiaphas, whereas the unanimous Greek sequence places 18:24 after the exchange with Annas.",
      "Syriac rearrangement of Annas-Caiaphas order; dialogue content stable"⟩]
    "Preliminary hearing narrative"
    "The high priest Annas questioning Jesus about his disciples and teaching, an officer standing by who strikes Jesus, and those in the courtyard.",

  se7Anchor "SRC.SE7.JOHN.19.1-16" "John" "19:1-16"
    "Pilate's trial, authority from above, and the cry for Caesar"
    "ἰδοὺ ὁ ἄνθρωπος … οὐκ εἶχες ἐξουσίαν κατ᾽ ἐμοῦ οὐδεμίαν εἰ μὴ ἦν δεδομένον σοι ἄνωθεν· διὰ τοῦτο ὁ παραδούς μέ σοι μείζονα ἁμαρτίαν ἔχει … καὶ ἐκάθισεν ἐπὶ βήματος … οὐκ ἔχομεν βασιλέα εἰ μὴ Καίσαρα."
    "idou ho anthrōpos … ouk eiches exousian kat' emou oudemian ei mē ēn dedomenon soi anōthen; dia touto ho paradous me soi meizona hamartian echei … kai ekathisen epi bēmatos … ouk echomen basilea ei mē Kaisara."
    [⟨"ἐξουσία", "exousia",
      "Accusative feminine singular (ἐξουσίαν), negated by οὐδεμίαν except as given to Pilate from above (ἄνωθεν, 19:11).",
      ["authority", "jurisdiction", "delegated power"]⟩,
     ⟨"βῆμα", "bēma",
      "Genitive neuter singular (βήματος), the raised judgment seat at the Stone Pavement (Gabbatha) in 19:13.",
      ["judgment seat", "tribunal", "judicial bench"]⟩,
     ⟨"παραδίδωμι", "paradidōmi",
      "Aorist active participle nominative masculine singular (ὁ παραδούς), the subject said to have 'greater sin' (μείζονα ἁμαρτίαν) in 19:11.",
      ["hand over", "deliver up", "betray"]⟩]
    [⟨"NA28 / P66 / Sinaiticus (01) / Vaticanus (03) / Washingtonianus (W)",
      "Early Alexandrian witnesses preserve the aorist participle ὁ παραδούς in 19:11 and the chief priests' answer in 19:15 (P75 and Codex Bezae are lacunose here).",
      "High stability"⟩,
     ⟨"Alexandrinus (02) / Byzantine tradition",
      "Alexandrinus and later manuscripts read present participle ὁ παραδιδούς in 19:11; across all witnesses ἐκάθισεν in 19:13 admits either intransitive ('Pilate sat down') or transitive ('Pilate seated Jesus') syntax.",
      "Minor participle tense variant; genuine syntactic ambiguity in 19:13"⟩]
    "Roman governor's trial narrative"
    "Roman prefect Pontius Pilate, Roman soldiers, chief priests invoking Caesar, and the crowd demanding crucifixion.",

  se7Anchor "SRC.SE7.JOHN.19.17-29" "John" "19:17-29"
    "The crucifixion, trilingual notice, and words to Jesus' mother and the disciple"
    "Ἰησοῦς ὁ Ναζωραῖος ὁ βασιλεὺς τῶν Ἰουδαίων … καὶ ἦν γεγραμμένον Ἑβραϊστί, Ῥωμαϊστί, Ἑλληνιστί … γύναι, ἴδε ὁ υἱός σου. εἶτα λέγει τῷ μαθητῇ· ἴδε ἡ μήτηρ σου … διψῶ … σπόγγον οὖν μεστὸν τοῦ ὄξους ὑσσώπῳ περιθέντες προσήνεγκαν αὐτοῦ τῷ στόματι."
    "Iēsous ho Nazōraios ho basileus tōn Ioudaiōn … kai ēn gegrammenon Hebraisti, Rhōmaisti, Hellēnisti … gynai, ide ho huios sou. eita legei tōi mathētēi: ide hē mētēr sou … dipsō … spongon oun meston tou oxous hyssōpōi perithentes prosēnenkan autou tōi stomati."
    [⟨"τίτλος", "titlos",
      "Latin loanword (titulus, in 19:19-20), the public placard fastened to the cross stating the charge.",
      ["inscription", "placard", "legal notice"]⟩,
     ⟨"σταυρός", "stauros",
      "Accusative masculine singular (τὸν σταυρόν in 19:17), governed by βαστάζων ἑαυτῷ ('carrying for himself').",
      ["cross", "execution beam", "instrument of crucifixion"]⟩,
     ⟨"ὕσσωπος", "hyssōpos",
      "Dative feminine singular (ὑσσώπῳ), the plant stalk used to lift the vinegar-soaked sponge to Jesus' mouth (compare Exod 12:22).",
      ["hyssop", "Passover sprinkling plant", "stalk"]⟩]
    [⟨"NA28 / P66 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03) / Washingtonianus (W)",
      "All primary extant witnesses attest the trilingual titulus (with minor language-order variations), the words to Mary and the disciple, and ὑσσώπῳ in 19:29 (P75 and D are lacunose).",
      "High stability"⟩,
     ⟨"Minuscule 476* (11th c.)",
      "A single late correction reads ὑσσῷ ('on a javelin/pike') in 19:29, proposed by some modern critics as a mechanical origin for ὑσσώπῳ, though uncial and papyrus support for hyssop is unanimous.",
      "Nearly unanimous manuscript attestation for ὑσσώπῳ"⟩]
    "Crucifixion narrative"
    "Roman soldiers, chief priests objecting to the placard wording, Pilate, Jesus' mother, her sister, Mary wife of Clopas, Mary Magdalene, and the disciple standing near the cross.",

  se7Anchor "SRC.SE7.JOHN.20.11-18" "John" "20:11-18"
    "Mary Magdalene meets the risen Jesus and reports to the disciples"
    "λέγει αὐτῇ Ἰησοῦς· Μαριάμ. στραφεῖσα ἐκείνη λέγει αὐτῷ Ἑβραϊστί· ῥαββουνί (ὃ λέγεται διδάσκαλε). λέγει αὐτῇ Ἰησοῦς· μή μου ἅπτου, οὔπω γὰρ ἀναβέβηκα πρὸς τὸν πατέρα· πορεύου δὲ πρὸς τοὺς ἀδελφούς μου … ἔρχεται Μαριὰμ ἡ Μαγδαληνὴ ἀγγέλλουσα τοῖς μαθηταῖς ὅτι ἑώρακα τὸν κύριον"
    "legei autēi Iēsous: Mariam. strapheisa ekeinē legei autōi Hebraisti: rhabbouni (ho legetai didaskale). legei autēi Iēsous: mē mou haptou, oupō gar anabebēka pros ton patera; poreuou de pros tous adelphous mou … erchetai Mariam hē Magdalēnē angellousa tois mathētais hoti heōraka ton kyrion"
    [⟨"ῥαββουνί", "rhabbouni",
      "Aramaic title transliterated into Greek (only here and Mark 10:51 in NT), glossed by the narrator as 'teacher'.",
      ["my teacher", "my master", "revered rabbi"]⟩,
     ⟨"ἅπτομαι", "haptomai",
      "Present middle imperative second singular with μή (μή μου ἅπτου), literally 'do not hold/cling to me' or 'do not touch me', followed by οὔπω γὰρ ἀναβέβηκα ('for I have not yet ascended').",
      ["cling to", "hold on to", "touch"]⟩,
     ⟨"ἀγγέλλω", "angellō",
      "Present active participle nominative feminine singular (ἀγγέλλουσα, NT hapax), reporting Mary's announcement to the disciples.",
      ["announce", "proclaim", "report"]⟩]
    [⟨"NA28 / P66 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)",
      "P66 (extant through 20:20) and the Alexandrian uncials preserve Mary's recognition, the instruction to go to 'my brothers', and her report 'I have seen the Lord'.",
      "High stability"⟩,
     ⟨"Codex Bezae (05 / D) / Washingtonianus (W)",
      "Codex Bezae resumes from its lacuna at 20:14 and joins Alexandrian witnesses in attesting Mary's encounter and report, with minor variation between ἀγγέλλουσα (01*, 03) and ἀπαγγέλλουσα (02, D, W).",
      "Minor compound-verb prefix variation in 20:18"⟩]
    "Resurrection appearance and report narrative"
    "Mary Magdalene weeping outside the tomb, addressed by two angels and the risen Jesus, followed by the disciples receiving her report.",

  se7Anchor "SRC.SE7.JOHN.21.1-14" "John" "21:1-14"
    "Breakfast on the shore of the Sea of Tiberias"
    "βλέπουσιν ἀνθρακιὰν κειμένην καὶ ὀψάριον ἐπικείμενον καὶ ἄρτον … μεστὸν ἰχθύων μεγάλων ἑκατὸν πεντήκοντα τριῶν … δεῦτε ἀριστήσατε. οὐδεὶς δὲ ἐτόλμα τῶν μαθητῶν ἐξετάσαι αὐτόν· σὺ τίς εἶ; εἰδότες ὅτι ὁ κύριός ἐστιν."
    "blepousin anthrakian keimenēn kai opsarion epikeimenon kai arton … meston ichthyōn megalōn hekaton pentēkonta triōn … deute aristēsate. oudeis de etolma tōn mathētōn exetasai auton: sy tis ei? eidotes hoti ho kyrios estin."
    [⟨"ἀνθρακιά", "anthrakia",
      "Accusative feminine singular (ἀνθρακιάν, only here and John 18:18 in NT), a charcoal fire seen on the shore.",
      ["charcoal fire", "bed of glowing coals", "fire of embers"]⟩,
     ⟨"ἀριστάω", "aristaō",
      "Aorist active imperative second plural (ἀριστήσατε), Jesus' invitation to eat the morning meal.",
      ["eat breakfast", "share a morning meal", "dine"]⟩,
     ⟨"ἐξετάζω", "exetazō",
      "Aorist active infinitive (ἐξετάσαι) after οὐδεὶς δὲ ἐτόλμα ('no one dared'), describing the disciples' silence because they knew it was the Lord.",
      ["question closely", "interrogate", "inquire"]⟩]
    [⟨"NA28 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03) / Codex Bezae (05 / D)",
      "All major uncials preserve John 21:1-14 intact, including the exact catch count of 153 large fish and the shared breakfast of bread and fish.",
      "High stability"⟩,
     ⟨"P66",
      "P66 survives through 21:9 (attesting the charcoal fire and fish on the shore) and breaks off before 21:10-14; no surviving Greek manuscript of John ends at 20:31.",
      "Early papyrus confirms John 21 circulation in the second/third century"⟩]
    "Resurrection appearance and meal narrative"
    "Seven disciples fishing on the Sea of Tiberias (Simon Peter, Thomas, Nathanael, Zebedee's sons, and two unnamed disciples) invited to eat by Jesus on the shore.",

  -- ==========================================================================
  -- 2. Acts of the Apostles (25 passages)
  -- ==========================================================================
  se7Anchor "SRC.SE7.ACTS.1.6-14" "Acts" "1:6-14"
    "The question on Israel's kingdom, witness to the ends of the earth, and prayer in the upper room"
    "κύριε, εἰ ἐν τῷ χρόνῳ τούτῳ ἀποκαθιστάνεις τὴν βασιλείαν τῷ Ἰσραήλ; εἶπεν δὲ πρὸς αὐτούς· οὐχ ὑμῶν ἐστιν γνῶναι χρόνους ἢ καιροὺς οὓς ὁ πατὴρ ἔθετο ἐν τῇ ἰδίᾳ ἐξουσίᾳ, ἀλλὰ λήμψεσθε δύναμιν ἐπελθόντος τοῦ ἁγίου πνεύματος ἐφ᾽ ὑμᾶς καὶ ἔσεσθέ μου μάρτυρες … ἕως ἐσχάτου τῆς γῆς … οὗτοι πάντες ἦσαν προσκαρτεροῦντες ὁμοθυμαδὸν τῇ προσευχῇ σὺν γυναιξὶν καὶ Μαριὰμ τῇ μητρὶ τοῦ Ἰησοῦ"
    "kyrie, ei en tōi chronōi toutōi apokathistaneis tēn basileian tōi Israēl? eipen de pros autous: ouch hymōn estin gnōnai chronous ē kairous hous ho patēr etheto en tēi idiai exousiai, alla lēmpsesthe dynamin epelthontos tou hagiou pneumatos eph' hymas kai esesthe mou martyres … heōs eschatou tēs gēs … houtoi pantes ēsan proskarterountes homothymadon tēi proseuchēi syn gynaixin kai Mariam tēi mētri tou Iēsou"
    [⟨"ἀποκαθίστημι", "apokathistēmi",
      "Present active indicative second singular (ἀποκαθιστάνεις), used in the disciples' question about restoring the kingdom to Israel.",
      ["restore", "reestablish", "return to former state"]⟩,
     ⟨"μάρτυς", "martys",
      "Nominative masculine plural predicate (μάρτυρες), stating the disciples' role in Jerusalem, Judea, Samaria, and to the end of the earth (1:8).",
      ["witness", "eyewitness", "testifier"]⟩,
     ⟨"ὁμοθυμαδόν", "homothymadon",
      "Adverb occurring ten times in Acts, describing the shared prayer of the apostles, the women, Mary, and Jesus' brothers (1:14).",
      ["with one accord", "in unity of purpose", "together with one mind"]⟩]
    [⟨"NA28 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)",
      "All primary Alexandrian uncials agree on Jesus' reply about times and seasons, the witness charge in 1:8, and the inclusion of women in 1:14.",
      "High stability"⟩,
     ⟨"Codex Bezae (05 / D)",
      "Codex Bezae expands 1:14 to σὺν ταῖς γυναιξὶν καὶ τέκνοις ('with the wives/women and children').",
      "Western expansion adding 'and children' in 1:14"⟩]
    "Ascension narrative and upper-room prayer notice"
    "The apostles gathered with Jesus at the Mount of Olives, followed by the upper-room group of the Eleven, women, Mary the mother of Jesus, and his brothers in Jerusalem.",

  se7Anchor "SRC.SE7.ACTS.2.1-21" "Acts" "2:1-21"
    "Pentecost tongues, native languages, and the quotation of Joel"
    "καὶ ἐπλήσθησαν πάντες πνεύματος ἁγίου καὶ ἤρξαντο λαλεῖν ἑτέραις γλώσσαις καθὼς τὸ πνεῦμα ἐδίδου ἀποφθέγγεσθαι αὐτοῖς … ἤκουον εἷς ἕκαστος τῇ ἰδίᾳ διαλέκτῳ λαλούντων αὐτῶν … ἐκχεῶ ἀπὸ τοῦ πνεύματός μου ἐπὶ πᾶσαν σάρκα, καὶ προφητεύσουσιν οἱ υἱοὶ ὑμῶν καὶ αἱ θυγατέρες ὑμῶν … καὶ πᾶς ὃς ἂν ἐπικαλέσηται τὸ ὄνομα κυρίου σωθήσεται."
    "kai eplēsthēsan pantes pneumatos hagiou kai ērxanto lalein heterais glōssais kathōs to pneuma edidou apophthengesthai autois … ēkouon heis hekastos tēi idiai dialektōi lalountōn autōn … ekcheō apo tou pneumatos mou epi pasan sarka, kai prophēteusousin hoi huioi hymōn kai hai thygateres hymōn … kai pas hos an epikalesētai to onoma kyriou sōthēsetai."
    [⟨"γλῶσσα", "glōssa",
      "Dative feminine plural (ἑτέραις γλώσσαις), speech in other tongues linked in 2:6-11 to the hearers' own languages.",
      ["tongue", "language", "speech"]⟩,
     ⟨"διάλεκτος", "dialektos",
      "Dative feminine singular (τῇ ἰδίᾳ διαλέκτῳ), each hearer's own native tongue in 2:6 and 2:8.",
      ["native language", "local tongue", "dialect"]⟩,
     ⟨"ἐκχέω", "ekcheō",
      "Future active indicative first singular (ἐκχεῶ, quoting LXX Joel 3:1-5), promising the Spirit on all flesh, including sons, daughters, and male and female servants.",
      ["pour out", "shed forth abundantly", "bestow"]⟩]
    [⟨"NA28 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)",
      "Primary uncials preserve the list of diaspora regions and the Joel quotation covering sons, daughters, and male and female servants.",
      "High stability"⟩,
     ⟨"Codex Bezae (05 / D) / Laudianus (08 / E)",
      "Codex Bezae adjusts details in 2:17 (reading ἐπὶ πάσας σάρκας and omitting 'in the last days' substitution ἐν ταῖς ἐσχάταις ἡμέραις in favor of μετὰ ταῦτα, matching LXX Joel).",
      "Minor LXX harmonization in Western witnesses"⟩]
    "Pentecost narrative and prophetic quotation speech"
    "Devout diaspora Jews and proselytes from every nation under heaven gathered in Jerusalem for the Feast of Weeks (Shavuot), addressed by Peter and the Eleven.",

  se7Anchor "SRC.SE7.ACTS.3.1-16" "Acts" "3:1-16"
    "Healing at the Beautiful Gate and Peter's speech in Solomon's Portico"
    "ἀργύριον καὶ χρυσίον οὐχ ὑπάρχει μοι, ὃ δὲ ἔχω τοῦτό σοι δίδωμι· ἐν τῷ ὀνόματι Ἰησοῦ Χριστοῦ τοῦ Ναζωραίου [ἔγειρε καὶ] περιπάτει … τὸν δὲ ἀρχηγὸν τῆς ζωῆς ἀπεκτείνατε, ὃν ὁ θεὸς ἤγειρεν ἐκ νεκρῶν, οὗ ἡμεῖς μάρτυρές ἐσμεν … ἡ πίστις ἡ δι᾽ αὐτοῦ ἔδωκεν αὐτῷ τὴν ὁλοκληρίαν ταύτην ἀπέναντι πάντων ὑμῶν."
    "argyrion kai chrysion ouch hyparchei moi, ho de echō touto soi didōmi; en tōi onomati Iēsou Christou tou Nazōraiou [egeire kai] peripatei … ton de archēgon tēs zōēs apekteinate, hon ho theos ēgeiren ek nekrōn, hou hēmeis martyres esmen … hē pistis hē di' autou edōken autōi tēn holoklērian tautēn apenanti pantōn hymōn."
    [⟨"ἀρχηγός", "archēgos",
      "Accusative masculine singular (ἀρχηγόν) with τῆς ζωῆς ('of life'), the title applied to Jesus in 3:15.",
      ["author", "originator", "pioneer leader"]⟩,
     ⟨"ὁλοκληρία", "holoklēria",
      "Accusative feminine singular (ὁλοκληρίαν, NT hapax), complete bodily soundness granted before all onlookers in 3:16.",
      ["complete soundness", "wholeness", "full restoration"]⟩,
     ⟨"ὄνομα", "onoma",
      "Dative neuter singular (ὀνόματι), the name of Jesus invoked in 3:6 and 3:16 in contrast with Peter and John's own power or piety (3:12).",
      ["name", "living authority", "reputation"]⟩]
    [⟨"NA28 / Sinaiticus (01) / Vaticanus (03) / Codex Bezae (05 / D)",
      "Sinaiticus, Vaticanus, and Bezae omit ἔγειρε καὶ in 3:6 (reading simply 'walk!'), which NA28 retains inside single brackets [ἔγειρε καὶ] based on A, C, and E.",
      "High stability; minor command-formula variation in 3:6"⟩,
     ⟨"Alexandrinus (02) / Ephraemi Rescriptus (04 / C) / Laudianus (08 / E)",
      "These uncials supply the fuller imperative ἔγειρε καὶ περιπάτει in 3:6; all witnesses agree on Peter's question disclaiming his own power or piety in 3:12 and on ἀρχηγὸν τῆς ζωῆς in 3:15.",
      "Core wording in 3:12 and 3:15 is stable"⟩]
    "Temple healing narrative and portico speech"
    "A man lame from birth begging at the temple's Beautiful Gate, followed by astonished Jerusalem worshippers crowding into Solomon's Portico.",

  se7Anchor "SRC.SE7.ACTS.5.1-11" "Acts" "5:1-11"
    "Ananias and Sapphira keep back part of the price and die"
    "διὰ τί ἐπλήρωσεν ὁ σατανᾶς τὴν καρδίαν σου, ψεύσασθαί σε τὸ πνεῦμα τὸ ἅγιον καὶ νοσφίσασθαι ἀπὸ τῆς τιμῆς τοῦ χωρίου; οὐχὶ μένον σοὶ ἔμενεν καὶ πραθὲν ἐν τῇ σῇ ἐξουσίᾳ ὑπῆρχεν; … οὐκ ἐψεύσω ἀνθρώποις ἀλλὰ τῷ θεῷ. ἀκούων δὲ ὁ Ἁνανίας τοὺς λόγους τούτους πεσὼν ἐξέψυξεν … καὶ ἐγένετο φόβος μέγας ἐφ᾽ ὅλην τὴν ἐκκλησίαν"
    "dia ti eplērōsen ho satanas tēn kardian sou, pseusasthai se to pneuma to hagion kai nosphisasthai apo tēs timēs tou chōriou? ouchi menon soi emenen kai prathen en tēi sēi exousiai hypērchen? … ouk epseusō anthrōpois alla tōi theōi. akouōn de ho Hananias tous logous toutous pesōn exepsyxen … kai egeneto phobos megas eph' holēn tēn ekklēsian"
    [⟨"νοσφίζομαι", "nosphizomai",
      "Aorist middle infinitive (νοσφίσασθαι), the verb also used in LXX Joshua 7:1 for Achan keeping back devoted goods.",
      ["misappropriate", "hold back deceitfully", "pilfer"]⟩,
     ⟨"ἐκψύχω", "ekpsychō",
      "Aorist active indicative third singular (ἐξέψυξεν, repeated for Sapphira in 5:10), stating sudden death after Peter's words.",
      ["expire", "breathe one's last", "die suddenly"]⟩,
     ⟨"ἐκκλησία", "ekklēsia",
      "Accusative feminine singular (ἐκκλησίαν), the first occurrence of the noun in Acts.",
      ["assembly", "congregation", "church"]⟩]
    [⟨"NA28 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)",
      "All major Alexandrian witnesses preserve Peter's questions affirming that the field and its proceeds remained in Ananias's control (5:4) alongside the statement that he lied not to humans but to God.",
      "High stability"⟩,
     ⟨"P45 / Codex Bezae (05 / D)",
      "P45 survives for 5:10-11 (Sapphira's burial and the great fear upon the whole church), while Codex Bezae adds narrative expansions noting Sapphira's burial beside her husband.",
      "Early papyrus confirms conclusion; minor Western elaborations"⟩]
    "Community fraud and sudden death narrative"
    "Believers Ananias and Sapphira questioned before Peter in the Jerusalem assembly, followed by great fear coming upon the whole church and all who heard.",

  se7Anchor "SRC.SE7.ACTS.5.33-42" "Acts" "5:33-42"
    "Gamaliel's counsel to the Sanhedrin and the flogging of the apostles"
    "ἐάσατε αὐτούς· ὅτι ἐὰν ᾖ ἐξ ἀνθρώπων ἡ βουλὴ αὕτη ἢ τὸ ἔργον τοῦτο, καταλυθήσεται· εἰ δὲ ἐκ θεοῦ ἐστιν, οὐ δυνήσεσθε καταλῦσαι αὐτούς, μήποτε καὶ θεομάχοι εὑρεθῆτε … χαίροντες ἀπὸ προσώπου τοῦ συνεδρίου ὅτι κατηξιώθησαν ὑπὲρ τοῦ ὀνόματος ἀτιμασθῆναι"
    "easate autous; hoti ean ēi ex anthrōpōn hē boulē hautē ē to ergon touto, katalythēsetai; ei de ek theou estin, ou dynēsesthe katalysai autous, mēpote kai theomachoi heurethēte … chairontes apo prosōpou tou synedriou hoti katēxiōthēsan hyper tou onomatos atimasthēnai"
    [⟨"καταλύω", "katalyō",
      "Future passive indicative (καταλυθήσεται) and aorist active infinitive (καταλῦσαι), contrasting a human plan that will fail with one from God that the council cannot overthrow.",
      ["dissolve", "overthrow", "come to nothing"]⟩,
     ⟨"θεομάχος", "theomachos",
      "Nominative masculine plural (θεομάχοι, NT hapax), warning that the council might be found fighting against God.",
      ["fighter against God", "opposer of God", "god-resister"]⟩,
     ⟨"ἀτιμάζω", "atimazō",
      "Aorist passive infinitive (ἀτιμασθῆναι) after κατηξιώθησαν ('considered worthy'), reporting the apostles' response after being beaten (5:41).",
      ["dishonor", "shame publicly", "humiliate"]⟩]
    [⟨"NA28 / P45 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)",
      "P45 (extant 5:30-39) and the primary Alexandrian uncials attest Gamaliel's counsel, including the reference to Theudas before Judas the Galilean in 5:36-37.",
      "High stability in Alexandrian witnesses"⟩,
     ⟨"Codex Bezae (05 / D) / Laudianus (08 / E)",
      "Codex Bezae amplifies 5:38-39 ('without defiling your hands... neither you nor kings nor tyrants can overthrow them').",
      "Western rhetorical expansion"⟩]
    "Council deliberation speech and release narrative"
    "The Pharisee and teacher of the law Gamaliel advises the Jerusalem Sanhedrin after ordering the apostles put outside briefly; the council then beats and releases the apostles.",

  se7Anchor "SRC.SE7.ACTS.7.1-16.57-60" "Acts" "7:1-16, 57-60"
    "Stephen's opening history, prayer to Jesus, and plea for his killers"
    "ὁ θεὸς τῆς δόξης ὤφθη τῷ πατρὶ ἡμῶν Ἀβραὰμ ὄντι ἐν τῇ Μεσοποταμίᾳ … καὶ ἦν ὁ θεὸς μετ᾽ αὐτοῦ … κύριε Ἰησοῦ, δέξαι τὸ πνεῦμά μου. θεὶς δὲ τὰ γόνατα ἔκραξεν φωνῇ μεγάλῃ· κύριε, μὴ στήσῃς αὐτοῖς ταύτην τὴν ἁμαρτίαν."
    "ho theos tēs doxēs ōphthē tōi patri hēmōn Abraam onti en tēi Mesopotamiai … kai ēn ho theos met' autou … kyrie Iēsou, dexai to pneuma mou. theis de ta gonata ekraxen phōnēi megalēi: kyrie, mē stēsēis autois tautēn tēn hamartian."
    [⟨"δόξα", "doxa",
      "Genitive feminine singular (ὁ θεὸς τῆς δόξης, compare LXX Psalm 28:3), identifying the God who appeared to Abraham in Mesopotamia.",
      ["glory", "radiant divine presence", "majesty"]⟩,
     ⟨"ἐπικαλέομαι", "epikaleomai",
      "Present middle participle accusative masculine singular (ἐπικαλούμενον in 7:59), a verb used in the LXX for calling on the Lord, here introducing Stephen's address to Lord Jesus.",
      ["call upon in prayer", "invoke", "appeal to"]⟩,
     ⟨"ἵστημι", "histēmi",
      "Aorist active subjunctive second singular with μή (μὴ στήσῃς), asking that this sin not be weighed or charged against them.",
      ["hold against", "weigh out", "establish as guilt"]⟩]
    [⟨"NA28 / P45 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)",
      "P45 (extant at 7:1-2, 10-16, 57-60) and the great uncials preserve both Stephen's opening history (including the compressed Shechem burial reference in 7:16) and his dying prayers in 7:59-60.",
      "High stability across Alexandrian and early papyrus witnesses"⟩,
     ⟨"Ephraemi Rescriptus (04 / C) / Codex Bezae (05 / D) / Laudianus (08 / E)",
      "Western and mixed uncials agree on both prayers in 7:59-60, differing only in minor word order in 7:60 (αὐτοῖς ταύτην τὴν ἁμαρτίαν vs ταύτην τὴν ἁμαρτίαν αὐτοῖς).",
      "Wording of both prayers in 7:59-60 is stable"⟩]
    "Defense speech and stoning narrative"
    "The high priest, the Jerusalem Sanhedrin, witnesses laying their garments at Saul's feet, and Stephen addressing the Lord Jesus as he is stoned.",

  se7Anchor "SRC.SE7.ACTS.8.9-24" "Acts" "8:9-24"
    "Simon offers money for laying on hands and Peter rebukes him"
    "δότε κἀμοὶ τὴν ἐξουσίαν ταύτην ἵνα ᾧ ἐὰν ἐπιθῶ τὰς χεῖρας λαμβάνῃ πνεῦμα ἅγιον. Πέτρος δὲ εἶπεν πρὸς αὐτόν· τὸ ἀργύριόν σου σὺν σοὶ εἴη εἰς ἀπώλειαν, ὅτι τὴν δωρεὰν τοῦ θεοῦ ἐνόμισας διὰ χρημάτων κτᾶσθαι … μετανόησον οὖν ἀπὸ τῆς κακίας σου ταύτης"
    "dote kamoi tēn exousian tautēn hina hōi ean epithō tas cheiras lambanēi pneuma hagion. Petros de eipen pros auton: to argyrion sou syn soi eiē eis apōleian, hoti tēn dōrean tou theou enomisas dia chrēmatōn ktasthai … metanoēson oun apo tēs kakias sou tautēs"
    [⟨"δωρεά", "dōrea",
      "Accusative feminine singular (τὴν δωρεὰν τοῦ θεοῦ), naming what Simon thought to acquire with money (8:20).",
      ["free gift", "bounty", "gracious endowment"]⟩,
     ⟨"κτάομαι", "ktaomai",
      "Present middle infinitive (κτᾶσθαι) with διὰ χρημάτων ('through money'), describing Simon's attempt to acquire the gift of God.",
      ["acquire", "purchase", "obtain for oneself"]⟩,
     ⟨"ἀπώλεια", "apōleia",
      "Accusative feminine singular (ἀπώλειαν) after εἰς in Peter's optative rebuke (8:20), followed by a call to repent (8:22).",
      ["ruin", "destruction", "perdition"]⟩]
    [⟨"NA28 / P45 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)",
      "P45 (extant 8:14-24) and Alexandrian uncials preserve Simon's offer of money, Peter's refusal, and the call to repent.",
      "High stability"⟩,
     ⟨"Codex Bezae (05 / D) / Laudianus (08 / E)",
      "Codex Bezae adds in 8:24 that Simon 'did not cease shedding many tears'.",
      "Western narrative expansion in 8:24"⟩]
    "Samaria mission narrative and rebuke dialogue"
    "Samaritan converts baptized by Philip, apostles Peter and John sent from Jerusalem, and Simon, who had practiced magic in the city.",

  se7Anchor "SRC.SE7.ACTS.9.36-43" "Acts" "9:36-43"
    "Tabitha (Dorcas), a female disciple raised in Joppa"
    "ἐν Ἰόππῃ δέ τις ἦν μαθήτρια ὀνόματι Ταβιθά, ἣ διερμηνευομένη λέγεται Δορκάς· αὕτη ἦν πλήρης ἔργων ἀγαθῶν καὶ ἐλεημοσυνῶν ὧν ἐποίει … Ταβιθά, ἀνάστηθι. ἡ δὲ ἤνοιξεν τοὺς ὀφθαλμοὺς αὐτῆς"
    "en Ioppēi de tis ēn mathētria onomati Tabitha, hē diermēneuomenē legetai Dorkas; hautē ēn plērēs ergōn agathōn kai eleēmosynōn hōn epoiei … Tabitha, anastēthi. hē de ēnoixen tous ophthalmous autēs"
    [⟨"μαθήτρια", "mathētria",
      "Nominative feminine singular (μαθήτρια, NT hapax), the only feminine form of 'disciple' in the New Testament.",
      ["female disciple", "woman learner", "woman follower"]⟩,
     ⟨"ἐλεημοσύνη", "eleēmosynē",
      "Genitive feminine plural (ἐλεημοσυνῶν), paired with ἔργων ἀγαθῶν ('good works') and illustrated by the tunics and cloaks shown by the widows (9:39).",
      ["acts of charity", "almsgiving", "practical mercy"]⟩,
     ⟨"ἀνίστημι", "anistēmi",
      "Aorist active imperative second singular (ἀνάστηθι), Peter's command after kneeling and praying (compare Mark 5:41).",
      ["rise", "stand up", "awaken from death"]⟩]
    [⟨"NA28 / P45 / P74 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)",
      "P45 (extant 9:35-10:2) and all primary uncials preserve the noun μαθήτρια and the widows' display of tunics and cloaks (Codex Bezae D is lacunose from 8:29 to 10:14).",
      "High stability"⟩,
     ⟨"Ephraemi Rescriptus (04 / C) / Laudianus (08 / E)",
      "Mixed witnesses transmit both the Aramaic name Tabitha and its Greek translation Dorcas ('gazelle').",
      "High stability across extant witnesses"⟩]
    "Healing and raising narrative in Joppa"
    "The believing community and bereaved widows of Joppa, Peter summoned from nearby Lydda, and Simon the tanner hosting Peter afterward.",

  se7Anchor "SRC.SE7.ACTS.10.1-33" "Acts" "10:1-33"
    "Cornelius, Peter's sheet vision, and refusing prostration"
    "ἃ ὁ θεὸς ἐκαθάρισεν, σὺ μὴ κοίνου … ἀνάστηθι· καὶ ἐγὼ αὐτὸς ἄνθρωπός εἰμι … κἀμοὶ ὁ θεὸς ἔδειξεν μηδένα κοινὸν ἢ ἀκάθαρτον λέγειν ἄνθρωπον"
    "ha ho theos ekatharisen, sy mē koinou … anastēthi; kai egō autos anthrōpos eimi … kamoi ho theos edeixen mēdena koinon ē akatharton legein anthrōpon"
    [⟨"καθαρίζω", "katharizō",
      "Aorist active indicative third singular (ἐκαθάρισεν) with subject ὁ θεός in the voice's declaration (10:15).",
      ["cleanse", "declare clean", "purify"]⟩,
     ⟨"κοινόω", "koinoō",
      "Present active imperative second singular with μή (μὴ κοίνου), commanding Peter not to call profane what God cleansed.",
      ["call profane", "treat as defiled", "declare common"]⟩,
     ⟨"κοινός", "koinos",
      "Accusative masculine singular (κοινόν) paired with ἀκάθαρτον ('unclean') in 10:28, applied by Peter to calling any human being common or unclean.",
      ["profane", "ritually common", "impure"]⟩]
    [⟨"NA28 / P45 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)",
      "P45 (extant at 10:1-2, 10-23, 31-33) and the Alexandrian uncials preserve both the thrice-repeated sheet vision and Peter's refusal of Cornelius's prostration.",
      "High stability"⟩,
     ⟨"Codex Bezae (05 / D) / Laudianus (08 / E)",
      "Codex Bezae resumes from its lacuna at 10:15 and elaborates Peter's arrival at Caesarea in 10:25-27, while retaining Peter's reply 'I myself am also a human being'.",
      "Minor Western expansion; wording of 10:15, 10:26, and 10:28 is stable"⟩]
    "Paired vision and meeting narrative"
    "Roman centurion Cornelius, his household and close friends in Caesarea, and Peter summoned from Joppa after his rooftop vision.",

  se7Anchor "SRC.SE7.ACTS.11.19-30" "Acts" "11:19-30"
    "Preaching in Antioch, the name Christians, and famine relief"
    "ἐλάλουν καὶ πρὸς τοὺς Ἑλληνιστὰς εὐαγγελιζόμενοι τὸν κύριον Ἰησοῦν … χρηματίσαι τε πρώτως ἐν Ἀντιοχείᾳ τοὺς μαθητὰς Χριστιανούς … τῶν δὲ μαθητῶν καθὼς εὐπορεῖτό τις, ὥρισαν ἕκαστος αὐτῶν εἰς διακονίαν πέμψαι τοῖς κατοικοῦσιν ἐν τῇ Ἰουδαίᾳ ἀδελφοῖς"
    "elaloun kai pros tous Hellēnistas euangelizomenoi ton kyrion Iēsoun … chrēmatisai te prōtōs en Antiocheiai tous mathētas Christianous … tōn de mathētōn kathōs euporeito tis, hōrisan hekastos autōn eis diakonian pempsai tois katoikousin en tēi Ioudaiai adelphois"
    [⟨"Χριστιανός", "Christianos",
      "Accusative masculine plural (Χριστιανούς, Latin-style -ianus suffix), the first occurrence in Acts of the name given to the disciples in Antioch.",
      ["Christian", "partisan of Christ", "Christ-follower"]⟩,
     ⟨"εὐπορέω", "euporeō",
      "Imperfect middle indicative third singular (εὐπορεῖτό, NT hapax), stating that each disciple determined to send aid according to his means.",
      ["be able to afford", "have means", "have resources"]⟩,
     ⟨"διακονία", "diakonia",
      "Accusative feminine singular (διακονίαν) after εἰς, naming the famine relief sent to the brothers and sisters in Judea.",
      ["relief service", "practical aid", "ministry"]⟩]
    [⟨"NA28 / P74 / Vaticanus (03) / Codex Bezae (05* / D*)",
      "Vaticanus and original Bezae read Ἑλληνιστάς in 11:20 (printed in NA28), though the immediate contrast with Ἰουδαίοις in 11:19 indicates Greek-speaking Gentiles; P45 survives for 11:24-30.",
      "Notable ethnolinguistic variant in 11:20; rest of pericope stable"⟩,
     ⟨"Sinaiticus (01^c) / Alexandrinus (02) / Codex Bezae (05^c)",
      "Alexandrinus and early correctors of Sinaiticus and Bezae read Ἕλληνας ('Greeks' / Gentiles) in 11:20 (01* accidentally wrote εὐαγγελιστάς).",
      "Clear contextual support for Gentile outreach regardless of 11:20 spelling"⟩]
    "Church founding and famine-relief report"
    "Unnamed believers from Cyprus and Cyrene speaking to Greek-speaking residents in Antioch, Barnabas and Saul teaching there, prophet Agabus, and the elders in Judea receiving relief.",

  se7Anchor "SRC.SE7.ACTS.12.1-24" "Acts" "12:1-24"
    "Herod Agrippa I's arrest of Peter, acclamation, and death"
    "ὁ δὲ δῆμος ἐπεφώνει· θεοῦ φωνὴ καὶ οὐκ ἀνθρώπου. παραχρῆμα δὲ ἐπάταξεν αὐτὸν ἄγγελος κυρίου ἀνθ᾽ ὧν οὐκ ἔδωκεν τὴν δόξαν τῷ θεῷ, καὶ γενόμενος σκωληκόβρωτος ἐξέψυξεν. ὁ δὲ λόγος τοῦ θεοῦ ηὔξανεν καὶ ἐπληθύνετο."
    "ho de dēmos epephōnei: theou phōnē kai ouk anthrōpou. parachrēma de epataxen auton angelos kyriou anth' hōn ouk edōken tēn doxan tōi theōi, kai genomenos skōlēkobrōtos exepsyxen. ho de logos tou theou ēuxanen kai eplēthyneto."
    [⟨"ἐπιφωνέω", "epiphōneō",
      "Imperfect active indicative third singular (ἐπεφώνει), reporting the Caesarean crowd shouting 'the voice of a god and not of a human'.",
      ["shout in acclaim", "call out", "chant"]⟩,
     ⟨"σκωληκόβρωτος", "skōlēkobrōtos",
      "Nominative masculine singular compound adjective (NT hapax), literally 'eaten by worms' (compare 2 Maccabees 9:9).",
      ["eaten by worms", "consumed by parasites", "struck with fatal bowel affliction"]⟩,
     ⟨"αὐξάνω", "auxanō",
      "Imperfect active indicative third singular (ηὔξανεν), paired with ἐπληθύνετο ('kept multiplying') of the word of God in 12:24.",
      ["grow", "increase", "spread continually"]⟩]
    [⟨"NA28 / P45 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)",
      "P45 (extant at 12:1-5, 13-22) and the primary uncials preserve both Peter's escape and Herod's Caesarean death; in 12:24 Vaticanus reads τοῦ κυρίου where 01, 02, and D read τοῦ θεοῦ.",
      "High stability; minor genitive variation in 12:24"⟩,
     ⟨"Codex Bezae (05 / D) / Laudianus (08 / E)",
      "Codex Bezae adds vivid details to Peter's escape (descending seven steps, 12:10) and Herod's death, independently converging in main historical outline (44 CE, Caesarea) with Josephus, Antiquities 19.343-350.",
      "External historical convergence on Herod Agrippa I's 44 CE death"⟩]
    "Prison escape narrative and report of Herod's death"
    "The persecuted Jerusalem church (including Mary's household and servant Rhoda), King Herod Agrippa I, Tyrian and Sidonian delegates, and the Caesarean crowd.",

  se7Anchor "SRC.SE7.ACTS.13.1-12" "Acts" "13:1-12"
    "Sending from Antioch and the encounter with Sergius Paulus on Cyprus"
    "ἀφορίσατε δή μοι τὸν Βαρναβᾶν καὶ Σαῦλον εἰς τὸ ἔργον ὃ προσκέκλημαι αὐτούς … σὺν τῷ ἀνθυπάτῳ Σεργίῳ Παύλῳ, ἀνδρὶ συνετῷ … καὶ ἔσῃ τυφλὸς μὴ βλέπων τὸν ἥλιον ἄχρι καιροῦ … τότε ἰδὼν ὁ ἀνθύπατος τὸ γεγονὸς ἐπίστευσεν ἐκπλησσόμενος ἐπὶ τῇ διδαχῇ τοῦ κυρίου."
    "aphorisate dē moi ton Barnaban kai Saulon eis to ergon ho proskeklēmai autous … syn tōi anthypatōi Sergiōi Paulōi, andri synetōi … kai esēi typhlos mē blepōn ton hēlion achri kairou … tote idōn ho anthypatos to gegonos episteusen ekplēssomenos epi tēi didachēi tou kyriou."
    [⟨"ἀφορίζω", "aphorizō",
      "Aorist active imperative second plural (ἀφορίσατε), the Holy Spirit's instruction to the prophets and teachers at Antioch to set apart Barnabas and Saul.",
      ["set apart", "commission", "designate for service"]⟩,
     ⟨"ἀνθύπατος", "anthypatos",
      "Dative masculine singular (ἀνθυπάτῳ), the title for the Roman senatorial governor of Cyprus after 22 BCE.",
      ["proconsul", "senatorial provincial governor"]⟩,
     ⟨"συνετός", "synetos",
      "Dative masculine singular adjective (συνετῷ), describing proconsul Sergius Paulus as a discerning or intelligent man.",
      ["intelligent", "discerning", "understanding"]⟩]
    [⟨"NA28 / P45 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)",
      "P45 (extant 13:6-12) and Alexandrian uncials preserve the proconsular title, the shift from Saul to Paul (13:9), and the temporary blinding of Bar-Jesus.",
      "High stability"⟩,
     ⟨"Codex Bezae (05 / D) / Laudianus (08 / E)",
      "Western witnesses confirm the narrative structure with minor wording expansions (D notes that Bar-Jesus listened gladly yet sought to divert the proconsul from hearing the word).",
      "Core titles and narrative details stable"⟩]
    "Commissioning notice and Cyprus encounter narrative"
    "Antioch prophets and teachers (Barnabas, Simeon Niger, Lucius of Cyrene, Manaen, Saul), Roman proconsul Sergius Paulus at Paphos, and court magician Bar-Jesus/Elymas.",

  se7Anchor "SRC.SE7.ACTS.13.26-48" "Acts" "13:26-48"
    "Pisidian Antioch synagogue speech, forgiveness, and Gentile response"
    "διὰ τούτου ὑμῖν ἄφεσις ἁμαρτιῶν καταγγέλλεται, καὶ ἀπὸ πάντων ὧν οὐκ ἠδυνήθητε ἐν νόμῳ Μωϋσέως δικαιωθῆναι, ἐν τούτῳ πᾶς ὁ πιστεύων δικαιοῦται … τέθεικά σε εἰς φῶς ἐθνῶν τοῦ εἶναί σε εἰς σωτηρίαν ἕως ἐσχάτου τῆς γῆς … καὶ ἐπίστευσαν ὅσοι ἦσαν τεταγμένοι εἰς ζωὴν αἰώνιον."
    "dia toutou hymin aphesis hamartiōn katangelletai, kai apo pantōn hōn ouk ēdynēthēte en nomōi Mōyseōs dikaiōthēnai, en toutōi pas ho pisteuōn dikaioutai … tetheika se eis phōs ethnōn tou einai se eis sōtērian heōs eschatou tēs gēs … kai episteusan hosoi ēsan tetagmenoi eis zōēn aiōnion."
    [⟨"δικαιόω", "dikaioō",
      "Aorist passive infinitive (δικαιωθῆναι) and present passive indicative (δικαιοῦται), stating what could not be acquitted under Moses' law and is acquitted through Jesus (13:38-39).",
      ["justify", "acquit", "set free from guilt"]⟩,
     ⟨"τάσσω", "tassō",
      "Perfect passive or middle participle nominative masculine plural (τεταγμένοι) in periphrastic construction (ἦσαν τεταγμένοι) in 13:48.",
      ["appoint", "ordain", "align or dispose oneself"]⟩,
     ⟨"ἄφεσις", "aphesis",
      "Nominative feminine singular (ἄφεσις) with genitive ἁμαρτιῶν ('of sins') proclaimed in 13:38.",
      ["forgiveness", "release", "remission"]⟩]
    [⟨"NA28 / P45 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)",
      "P45 (extant 13:26-36, 46-48) and all major uncials preserve both the acquittal statement in 13:38-39 and the periphrastic τεταγμένοι clause in 13:48.",
      "High stability"⟩,
     ⟨"Codex Bezae (05 / D) / Laudianus (08 / E)",
      "Codex Bezae retains τεταγμένοι in 13:48 while transposing the verb order and noting Gentile rejoicing over the word of God (03 reads τοῦ κυρίου, 01/D/E read τοῦ θεοῦ).",
      "Periphrastic participle τεταγμένοι unanimous across Greek manuscripts"⟩]
    "Synagogue speech and Gentile response narrative"
    "Jews and God-fearing Gentiles in the synagogue of Pisidian Antioch, followed on the next Sabbath by nearly the whole city gathering to hear the word.",

  se7Anchor "SRC.SE7.ACTS.14.8-14.18-23" "Acts" "14:8-14, 18-23"
    "Lystra crowd offering sacrifice, stoning, and appointing elders"
    "οἱ θεοὶ ὁμοιωθέντες ἀνθρώποις κατέβησαν πρὸς ἡμᾶς … διαρρήξαντες τὰ ἱμάτια ἑαυτῶν ἐξεπήδησαν εἰς τὸν ὄχλον … ὅτι διὰ πολλῶν θλίψεων δεῖ ἡμᾶς εἰσελθεῖν εἰς τὴν βασιλείαν τοῦ θεοῦ. χειροτονήσαντες δὲ αὐτοῖς κατ᾽ ἐκκλησίαν πρεσβυτέρους"
    "hoi theoi homoiōthentes anthrōpois katebēsan pros hēmas … diarrēxantes ta himatia heautōn exepēdēsan eis ton ochlon … hoti dia pollōn thlipseōn dei hēmas eiselthein eis tēn basileian tou theou. cheirotonēsantes de autois kat' ekklēsian presbyterous"
    [⟨"ὁμοιόω", "homoioō",
      "Aorist passive participle nominative masculine plural (ὁμοιωθέντες), used in the Lycaonian crowd's shout that the gods had come down in human likeness.",
      ["become like", "take the likeness of", "appear in human form"]⟩,
     ⟨"θλῖψις", "thlipsis",
      "Genitive feminine plural (θλίψεων) after διά, stating that entry into the kingdom of God passes through many hardships (14:22).",
      ["affliction", "tribulation", "hardship"]⟩,
     ⟨"χειροτονέω", "cheirotoneō",
      "Aorist active participle nominative masculine plural (χειροτονήσαντες), reporting the appointment of elders in each church (14:23).",
      ["appoint", "elect by show of hands", "designate"]⟩]
    [⟨"NA28 / P45 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)",
      "P45 (extant 14:18-23) and the primary uncials preserve both the apostles tearing their garments to stop the sacrifice and their return through Lystra, Iconium, and Antioch.",
      "High stability"⟩,
     ⟨"Codex Bezae (05 / D) / Laudianus (08 / E)",
      "Codex Bezae preserves the local Lycaonian dialect reference (Λυκαονιστί, 14:11) and expands the account of the crowd turning from offering sacrifice to stoning Paul.",
      "Wording of the rejection of sacrifice (14:14) and hardship statement (14:22) is stable"⟩]
    "Healing reaction narrative and return visit report"
    "A man lame from birth and Lycaonian-speaking crowds with the priest of Zeus at Lystra, followed by disciples in Lystra, Iconium, and Antioch where elders are appointed.",

  se7Anchor "SRC.SE7.ACTS.16.16-40" "Acts" "16:16-40"
    "The enslaved divining girl, the Philippian jailer, and Roman citizenship"
    "παιδίσκην τινὰ ἔχουσαν πνεῦμα πύθωνα, ἥτις ἐργασίαν πολλὴν παρεῖχεν τοῖς κυρίοις αὐτῆς μαντευομένη … ἰδόντες δὲ οἱ κύριοι αὐτῆς ὅτι ἐξῆλθεν ἡ ἐλπὶς τῆς ἐργασίας αὐτῶν … κύριοι, τί με δεῖ ποιεῖν ἵνα σωθῶ; οἱ δὲ εἶπαν· πίστευσον ἐπὶ τὸν κύριον Ἰησοῦν καὶ σωθήσῃ σὺ καὶ ὁ οἶκός σου … δείραντες ἡμᾶς δημοσίᾳ ἀκατακρίτους, ἀνθρώπους Ῥωμαίους ὑπάρχοντας, ἔβαλαν εἰς φυλακήν"
    "paidiskēn tina echousan pneuma pythōna, hētis ergasian pollēn pareichen tois kyriois autēs manteuomenē … idontes de hoi kyrioi autēs hoti exēlthen hē elpis tēs ergasias autōn … kyrioi, ti me dei poiein hina sōthō? hoi de eipan: pisteuson epi ton kyrion Iēsoun kai sōthēsēi sy kai ho oikos sou … deirantes hēmas dēmosiai akatakritous, anthrōpous Rhōmaious hyparchontas, ebalan eis phylakēn"
    [⟨"ἐργασία", "ergasia",
      "Accusative and genitive feminine singular (ἐργασίαν / ἐργασίας), naming the income the girl's owners earned from her fortune-telling and lost upon exorcism (16:16, 19).",
      ["financial profit", "business gain", "lucrative trade"]⟩,
     ⟨"ἀκατάκριτος", "akatakritos",
      "Accusative masculine plural (ἀκατακρίτους, only here and Acts 22:25 in NT), describing Roman citizens beaten publicly without trial (16:37).",
      ["uncondemned", "without trial", "unconvicted"]⟩,
     ⟨"οἶκος", "oikos",
      "Nominative masculine singular (ὁ οἶκός σου), the jailer's household to whom Paul and Silas speak the word of the Lord and whom they baptize (16:31-34).",
      ["household", "family", "domestic community"]⟩]
    [⟨"NA28 / P45 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)",
      "P45 (extant 16:16-21, 32-40) and primary Alexandrian uncials preserve the exorcism of the enslaved girl, the jailer's household conversion, and Paul's protest over being beaten without trial; 01, 02, 03, D* read πύθωνα in 16:16 while P45 and Byzantine read genitive πύθωνος.",
      "High stability"⟩,
     ⟨"Codex Bezae (05 / D) / Laudianus (08 / E)",
      "Codex Bezae expands 16:38-40, depicting the Philippian magistrates arriving with many friends to apologize in person and plead with Paul and Silas to leave peacefully.",
      "Western amplification of the magistrates' apology"⟩]
    "Exorcism, imprisonment, conversion, and release narrative"
    "An enslaved divining girl and her owners who profit from her divination, Philippian magistrates (στρατηγοί), fellow prisoners, the jailer and his household, and the believers at Lydia's house.",

  se7Anchor "SRC.SE7.ACTS.17.1-10" "Acts" "17:1-10"
    "Reasoning from the Scriptures in Thessalonica and the charge before the politarchs"
    "ἐπὶ σάββατα τρία διελέξατο αὐτοῖς ἀπὸ τῶν γραφῶν, διανοίγων καὶ παρατιθέμενος ὅτι τὸν Χριστὸν ἔδει παθεῖν καὶ ἀναστῆναι ἐκ νεκρῶν … ἔσυρον Ἰάσονα καί τινας ἀδελφοὺς ἐπὶ τοὺς πολιτάρχας βοῶντες ὅτι οἱ τὴν οἰκουμένην ἀναστατώσαντες οὗτοι καὶ ἐνθάδε πάρεισιν … βασιλέα ἕτερον λέγοντες εἶναι Ἰησοῦν."
    "epi sabbata tria dielexato autois apo tōn graphōn, dianoigōn kai paratithemenos hoti ton Christon edei pathein kai anastēnai ek nekrōn … esyron Iasona kai tinas adelphous epi tous politarchas boōntes hoti hoi tēn oikoumenēn anastatōsantes houtoi kai enthade pareisin … basilea heteron legontes einai Iēsoun."
    [⟨"διαλέγομαι", "dialegomai",
      "Aorist middle indicative third singular (διελέξατο), reporting Paul's three-Sabbath synagogue discussions from the Scriptures.",
      ["reason with", "discuss", "engage in dialogue"]⟩,
     ⟨"πολιτάρχης", "politarchēs",
      "Accusative masculine plural (πολιτάρχας), the civic magistrate title attested in Macedonian and Thessalonian inscriptions.",
      ["politarch", "city magistrate", "civic official"]⟩,
     ⟨"ἀναστατόω", "anastatoō",
      "Aorist active participle nominative masculine plural (ἀναστατώσαντες), the accusers' charge that Paul and his companions have upset the inhabited world.",
      ["turn upside down", "unsettle", "incite unrest"]⟩]
    [⟨"NA28 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)",
      "Primary Alexandrian uncials attest the local title πολιτάρχας, the inclusion of prominent women (17:4), and the charge concerning 'another king, Jesus' (P45 survives at 17:9-10).",
      "High stability; epigraphically corroborated civic terminology"⟩,
     ⟨"Codex Bezae (05 / D) / Laudianus (08 / E)",
      "In 17:4, 01, 02, and D read τῶν τε σεβομένων καὶ Ἑλλήνων ('both devout [Jews] and Greeks'), whereas 03 and Byzantine read τῶν τε σεβομένων Ἑλλήνων ('devout Greeks').",
      "Minor conjunction variation in 17:4; civic charges stable"⟩]
    "Synagogue discussion and city-magistrate hearing narrative"
    "Thessalonian synagogue worshippers, devout Greeks, leading city women, host Jason, market agitators, and the city politarchs taking security bond.",

  se7Anchor "SRC.SE7.ACTS.18.1-17" "Acts" "18:1-17"
    "Aquila, Priscilla, tentmaking, and Gallio's tribunal in Corinth"
    "Ἀκύλαν … καὶ Πρίσκιλλαν γυναῖκα αὐτοῦ διὰ τὸ διατεταχέναι Κλαύδιον χωρίζεσθαι πάντας τοὺς Ἰουδαίους ἀπὸ τῆς Ῥώμης … ἦσαν γὰρ σκηνοποιοὶ τῇ τέχνῃ … Γαλλίωνος δὲ ἀνθυπάτου ὄντος τῆς Ἀχαΐας … εἰ μὲν ἦν ἀδίκημά τι ἢ ῥᾳδιούργημα πονηρόν, ὦ Ἰουδαῖοι, κατὰ λόγον ἂν ἀνεσχόμην ὑμῶν· εἰ δὲ ζητήματά ἐστιν περὶ λόγου καὶ ὀνομάτων καὶ νόμου τοῦ καθ᾽ ὑμᾶς, ὄψεσθε αὐτοί· κριτὴς ἐγὼ τούτων οὐ βούλομαι εἶναι."
    "Akylan … kai Priskillan gynaika autou dia to diatetachenai Klaudion chōrizesthai pantas tous Ioudaious apo tēs Rhōmēs … ēsan gar skēnopoioi tēi technēi … Galliōnos de anthypatou ontos tēs Achaias … ei men ēn adikēma ti ē rhadiourgēma ponēron, ō Ioudaioi, kata logon an aneschomēn hymōn; ei de zētēmata estin peri logou kai onomatōn kai nomou tou kath' hymas, opsesthe autoi; kritēs egō toutōn ou boulomai einai."
    [⟨"σκηνοποιός", "skēnopoios",
      "Nominative masculine plural (σκηνοποιοί, NT hapax), stating the craft shared by Paul, Aquila, and Priscilla (18:3).",
      ["tentmaker", "leatherworker", "artisan craftsperson"]⟩,
     ⟨"ἀνθύπατος", "anthypatos",
      "Genitive masculine singular (ἀνθυπάτου), naming Junius Gallio's office in Achaia, dated to 51-52 CE by the Delphi inscription (SIG3 801D).",
      ["proconsul", "provincial governor"]⟩,
     ⟨"ῥᾳδιούργημα", "rhadiourgēma",
      "Nominative neuter singular (ῥᾳδιούργημα, NT hapax), paired with ἀδίκημα ('wrongdoing') in Gallio's distinction between criminal charges and disputes over words, names, and Jewish law (18:14-15).",
      ["vicious crime", "serious fraud", "felony"]⟩]
    [⟨"NA28 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)",
      "All primary Alexandrian uncials agree on Claudius's expulsion edict (c. 49 CE, compare Suetonius, Claudius 25.4), Gallio's proconsular dismissal, and the abrupt subject πάντες ('all') beating Sosthenes in 18:17.",
      "High stability; external chronological synchronization point"⟩,
     ⟨"Codex Bezae (05 / D) / Laudianus (08 / E)",
      "Western and Byzantine witnesses clarify 18:17 as πάντες οἱ Ἕλληνες ('all the Greeks') beating synagogue leader Sosthenes in front of Gallio's tribunal, while Gallio pays no heed.",
      "Explanatory expansion in 18:17 identifying the assailants"⟩]
    "Corinth mission and proconsular hearing narrative"
    "Jewish refugees Aquila and Priscilla, Corinthian synagogue members including Crispus and Sosthenes, Gentile worshipper Titius Justus, and proconsul Gallio.",

  se7Anchor "SRC.SE7.ACTS.19.1-20" "Acts" "19:1-20"
    "The hall of Tyrannus, the sons of Sceva, and burning magical scrolls"
    "καθ᾽ ἡμέραν διαλεγόμενος ἐν τῇ σχολῇ Τυράννου … τὸν μὲν Ἰησοῦν γινώσκω καὶ τὸν Παῦλον ἐπίσταμαι, ὑμεῖς δὲ τίνες ἐστέ; … ἱκανοὶ δὲ τῶν τὰ περίεργα πραξάντων συνενέγκαντες τὰς βίβλους κατέκαιον ἐνώπιον πάντων· καὶ συνεψήφισαν τὰς τιμὰς αὐτῶν καὶ εὗρον ἀργυρίου μυριάδας πέντε."
    "kath' hēmeran dialegomenos en tēi scholēi Tyrannou … ton men Iēsoun ginōskō kai ton Paulon epistamai, hymeis de tines este? … hikanoi de tōn ta perierga praxantōn synenenkantes tas biblous katekaion enōpion pantōn; kai synepsēphisan tas timas autōn kai heuron argyriou myriadas pente."
    [⟨"σχολή", "scholē",
      "Dative feminine singular (σχολῇ, NT hapax), a lecture hall where Paul held daily discussions for two years (19:9-10).",
      ["lecture hall", "school", "public study venue"]⟩,
     ⟨"περίεργος", "periergos",
      "Substantival neuter plural accusative (τὰ περίεργα), Hellenistic usage for magical practices and incantations (19:19).",
      ["magical arts", "occult practices", "curious incantations"]⟩,
     ⟨"κατακαίω", "katakaiō",
      "Imperfect active indicative third plural (κατέκαιον), reporting former practitioners bringing out and burning their own scrolls publicly (19:19).",
      ["burn up completely", "consume by fire", "destroy openly"]⟩]
    [⟨"NA28 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03) / Laudianus (08 / E)",
      "Primary uncials preserve the twelve disciples of John (19:1-7), the two-year Tyrannus hall discussions, the sons of Sceva episode, and the 50,000-drachma scroll burning.",
      "High stability"⟩,
     ⟨"P38 / Codex Bezae (05 / D)",
      "Early Western papyrus P38 (extant 19:1-6, 12-16) and Codex Bezae preserve characteristic Western details, including D's note in 19:9 that Paul taught daily 'from the fifth hour to the tenth' (roughly 11 a.m. to 4 p.m.).",
      "Local-schedule detail in Codex Bezae at 19:9"⟩]
    "Ephesus teaching and exorcism narrative"
    "Twelve disciples of John the Baptist, Ephesian synagogue and Tyrannus lecture-hall hearers, itinerant Jewish exorcists (sons of Sceva), and former magical practitioners.",

  se7Anchor "SRC.SE7.ACTS.19.23-41" "Acts" "19:23-41"
    "Demetrius's silversmith riot and the Ephesian town clerk's speech"
    "ἄνδρες, ἐπίστασθε ὅτι ἐκ ταύτης τῆς ἐργασίας ἡ εὐπορία ἡμῖν ἐστιν … μεγάλη ἡ Ἄρτεμις Ἐφεσίων … ἠγάγετε γὰρ τοὺς ἄνδρας τούτους οὔτε ἱεροσύλους οὔτε βλασφημοῦντας τὴν θεὸν ἡμῶν … ἐν τῇ ἐννόμῳ ἐκκλησίᾳ ἐπιλυθήσεται."
    "andres, epistasthe hoti ek tautēs tēs ergasias hē euporia hēmin estin … megalē hē Artemis Ephesiōn … ēgagete gar tous andras toutous oute hierosylous oute blasphēmountas tēn theon hēmōn … en tēi ennomōi ekklēsiai epilythēsetai."
    [⟨"εὐπορία", "euporia",
      "Nominative feminine singular (εὐπορία, NT hapax), naming the artisans' livelihood from making Artemis shrines as Demetrius opens his speech (19:25).",
      ["livelihood", "wealth", "abundant means"]⟩,
     ⟨"ἱερόσυλος", "hierosylos",
      "Accusative masculine plural (ἱεροσύλους, NT hapax), the clerk's denial that Gaius and Aristarchus are temple-robbers (19:37).",
      ["temple-robber", "sacrilegious plunderer"]⟩,
     ⟨"ἔννομος", "ennomos",
      "Dative feminine singular adjective modifying ἐκκλησίᾳ (τῇ ἐννόμῳ ἐκκλησίᾳ), referring to the regularly constituted civic assembly (19:39).",
      ["lawful", "regularly constituted", "bound by law"]⟩]
    [⟨"NA28 / Sinaiticus (01) / Vaticanus (03) / Laudianus (08 / E)",
      "Primary witnesses preserve Ephesian civic terminology (νεωκόρος 'temple guardian', Ἀσιάρχαι 'Asiarchs', γραμματεύς 'town clerk') and print τὴν θεὸν ἡμῶν ('our goddess') in 19:37.",
      "High stability; civic titles attested in Ephesian inscriptions"⟩,
     ⟨"Alexandrinus (02) / Codex Bezae (05 / D)",
      "Alexandrinus and Bezae read τὴν θεὰν ὑμῶν ('your goddess') in 19:37 without altering the clerk's statement clearing Gaius and Aristarchus.",
      "Minor pronoun and gender-ending variation in 19:37"⟩]
    "Civic riot narrative and town clerk's speech"
    "Silversmith Demetrius and Artemis shrine artisans, a chaotic Ephesian theater crowd, friendly Asiarchs warning Paul, Jewish spokesman Alexander, and the Ephesian town clerk.",

  se7Anchor "SRC.SE7.ACTS.21.27-40" "Acts" "21:27-40"
    "Temple-defilement accusation, arrest, and speaking from the steps"
    "ἔτι τε καὶ Ἕλληνας εἰσήγαγεν εἰς τὸ ἱερὸν καὶ κεκοίνωκεν τὸν ἅγιον τόπον τοῦτον … ἐγὼ ἄνθρωπος μέν εἰμι Ἰουδαῖος, Ταρσεὺς τῆς Κιλικίας, οὐκ ἀσήμου πόλεως πολίτης … προσεφώνησεν τῇ Ἑβραΐδι διαλέκτῳ"
    "eti te kai Hellēnas eisēgagen eis to hieron kai kekoinōken ton hagion topon touton … egō anthrōpos men eimi Ioudaios, Tarseus tēs Kilikias, ouk asēmou poleōs politēs … prosephōnēsen tēi Hebraidi dialektōi"
    [⟨"κοινόω", "koinoō",
      "Perfect active indicative third singular (κεκοίνωκεν), accusing Paul of defiling the temple by bringing Greeks inside (compare the Jerusalem temple balustrade warning inscription, OGIS 598).",
      ["defile", "render ritually profane", "pollute"]⟩,
     ⟨"πολίτης", "politēs",
      "Nominative masculine singular (πολίτης), stating Paul's citizenship in Tarsus of Cilicia ('no obscure city') while speaking Greek to the tribune (21:39).",
      ["citizen", "free municipal burgher", "civic member"]⟩,
     ⟨"χιλίαρχος", "chiliarchos",
      "Nominative masculine singular (in 21:31-37), the Roman military tribune commanding the cohort who intervenes to stop the beating.",
      ["military tribune", "cohort commander", "officer of a thousand"]⟩]
    [⟨"NA28 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)",
      "Alexandrian uncials transmit the assumption about Trophimus the Ephesian, the tribune's confusion of Paul with the Egyptian insurgent (compare Josephus, Jewish War 2.261-263), and Paul's Aramaic/Hebrew address.",
      "High stability; archaeological and Josephan parallels"⟩,
     ⟨"Codex Bezae (05 / D) / Laudianus (08 / E)",
      "Codex Bezae is extant here (after its 21:16-18 lacuna) and confirms the arrest and Paul's shift from Greek to the local Semitic dialect.",
      "High stability across Alexandrian and Western witnesses"⟩]
    "Temple arrest narrative"
    "Jews from Asia accusing Paul in the Jerusalem temple, a crowd trying to kill him, Roman tribune Claudius Lysias and soldiers, and Paul addressing the crowd from the barracks steps.",

  se7Anchor "SRC.SE7.ACTS.22.1-29" "Acts" "22:1-29"
    "Paul's speech in Jerusalem and his claim of Roman citizenship"
    "πορεύου, ὅτι ἐγὼ εἰς ἔθνη μακρὰν ἐξαποστελῶ σε … εἰ ἄνθρωπον Ῥωμαῖον καὶ ἀκατάκριτον ἔξεστιν ὑμῖν μαστίζειν; … ἐγὼ πολλοῦ κεφαλαίου τὴν πολιτείαν ταύτην ἐκτησάμην. ὁ δὲ Παῦλος ἔφη· ἐγὼ δὲ καὶ γεγέννημαι."
    "poreuou, hoti egō eis ethnē makran exapostelō se … ei anthrōpon Rhōmaion kai akatakriton exestin hymin mastizein? … egō pollou kephalaiou tēn politeian tautēn ektēsamēn. ho de Paulos ephē: egō de kai gegennēmai."
    [⟨"μαστίζω", "mastizō",
      "Present active infinitive (μαστίζειν, NT hapax), interrogative scourging prohibited against uncondemned Roman citizens under Roman statutes (Lex Julia, Lex Porcia).",
      ["scourge", "whip under interrogation", "flog"]⟩,
     ⟨"πολιτεία", "politeia",
      "Accusative feminine singular (πολιτείαν), Roman citizenship (civitas), which the tribune bought for a large sum and Paul held by birth (22:28).",
      ["citizenship", "civic franchise", "commonwealth status"]⟩,
     ⟨"ἀκατάκριτος", "akatakritos",
      "Accusative masculine singular (ἀκατάκριτον), uncondemned by trial (compare Acts 16:37).",
      ["uncondemned", "unconvicted", "without judicial sentence"]⟩]
    [⟨"NA28 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03) / Laudianus (08 / E)",
      "Alexandrian and mixed uncials preserve Paul's speech, the crowd's outcry at the word 'Gentiles' (22:21-22), and the citizenship exchange halting the flogging.",
      "High stability"⟩,
     ⟨"Codex Bezae (05 / D)",
      "Codex Bezae survives through Acts 22:29 (confirming the tribune's alarm upon discovering he had bound a Roman citizen) and breaks off permanently for the remainder of Acts.",
      "Final extant passage of Codex Bezae in Acts"⟩]
    "Defense speech and citizenship exchange"
    "The Jerusalem temple crowd listening in Aramaic/Hebrew until the Gentile mission statement, followed by the Roman centurion and tribune inside the Antonia barracks.",

  se7Anchor "SRC.SE7.ACTS.23.1-11" "Acts" "23:1-11"
    "Hearing before the Sanhedrin, division over resurrection, and night vision"
    "καὶ σὺ κάθῃ κρίνων με κατὰ τὸν νόμον, καὶ παρανομῶν κελεύεις με τύπτεσθαι; … γέγραπται γὰρ ὅτι ἄρχοντα τοῦ λαοῦ σου οὐκ ἐρεῖς κακῶς … περὶ ἐλπίδος καὶ ἀναστάσεως νεκρῶν [ἐγὼ] κρίνομαι … θάρσει· ὡς γὰρ διεμαρτύρω τὰ περὶ ἐμοῦ εἰς Ἰερουσαλὴμ οὕτω σε δεῖ καὶ εἰς Ῥώμην μαρτυρῆσαι."
    "kai sy kathēi krinōn me kata ton nomon, kai paranomōn keleueis me typtesthai? … gegraptai gar hoti archonta tou laou sou ouk ereis kakōs … peri elpidos kai anastaseōs nekrōn [egō] krinomai … tharsei; hōs gar diemartyrō ta peri emou eis Ierousalēm houtō se dei kai eis Rhōmēn martyrēsai."
    [⟨"παρανομέω", "paranomeō",
      "Present active participle nominative masculine singular (παρανομῶν, NT hapax), charging the sitting judge with breaking the law by ordering a blow (23:3).",
      ["act contrary to law", "violate legal procedure", "break the Torah"]⟩,
     ⟨"ἀνάστασις", "anastasis",
      "Genitive feminine singular (ἀναστάσεως), naming the resurrection of the dead over which Pharisees and Sadducees divide in 23:6-8.",
      ["resurrection", "rising from the dead", "raising of the dead"]⟩,
     ⟨"θαρσέω", "tharseō",
      "Present active imperative second singular (θάρσει), the Lord's command to take courage in the night vision (23:11).",
      ["take courage", "be of good cheer", "do not fear"]⟩]
    [⟨"NA28 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03) / Laudianus (08 / E)",
      "Primary uncials preserve Paul's Exodus 22:28 citation, the council split, and the night vision (Codex Bezae is lacunose from 22:29 onward); NA28 brackets [ἐγὼ] in 23:6 (present in 01, 02, C; absent in 03, E).",
      "High stability"⟩,
     ⟨"P48",
      "The third-century Western papyrus P48 begins at Acts 23:11, providing an early Egyptian papyrus witness to the Lord's promise that Paul will testify in Rome.",
      "Early papyrus confirmation of 23:11"⟩]
    "Council hearing narrative and night vision"
    "High priest Ananias, a divided Sanhedrin of Sadducees and Pharisaic scribes, the intervening Roman tribune, and Paul alone in custody at night.",

  se7Anchor "SRC.SE7.ACTS.25.6-12" "Acts" "25:6-12"
    "Hearing before Festus and Paul's appeal to Caesar"
    "οὔτε εἰς τὸν νόμον τῶν Ἰουδαίων οὔτε εἰς τὸ ἱερὸν οὔτε εἰς Καίσαρά τι ἥμαρτον … ἐπὶ τοῦ βήματος Καίσαρος ἑστώς εἰμι, οὗ με δεῖ κρίνεσθαι … εἰ μὲν οὖν ἀδικῶ καὶ ἄξιον θανάτου πέπραχά τι, οὐ παραιτοῦμαι τὸ ἀποθανεῖν … Καίσαρα ἐπικαλοῦμαι. τότε ὁ Φῆστος … ἀπεκρίθη· Καίσαρα ἐπικέκλησαι, ἐπὶ Καίσαρα πορεύσῃ."
    "oute eis ton nomon tōn Ioudaiōn oute eis to hieron oute eis Kaisara ti hēmarton … epi tou bēmatos Kaisaros hestōs eimi, hou me dei krinesthai … ei men oun adikō kai axion thanatou pepracha ti, ou paraitoumai to apothanein … Kaisara epikaloumai. tote ho Phēstos … apekrithē: Kaisara epikeklēsai, epi Kaisara poreusēi."
    [⟨"βῆμα", "bēma",
      "Genitive neuter singular (τοῦ βήματος Καίσαρος), the governor's court recognized by Paul as Caesar's tribunal (25:10).",
      ["tribunal", "judgment seat", "court of law"]⟩,
     ⟨"παραιτέομαι", "paraiteomai",
      "Present middle indicative first singular (παραιτοῦμαι), Paul's statement that he does not ask to escape death if he has committed a capital wrong (25:11).",
      ["beg off from", "refuse", "seek exemption from"]⟩,
     ⟨"ἐπικαλέομαι", "epikaleomai",
      "Present middle (ἐπικαλοῦμαι) and perfect middle (ἐπικέκλησαι), the Greek legal phrase for Roman provocatio ad Caesarem (25:11-12).",
      ["appeal to", "invoke higher jurisdiction", "call upon"]⟩]
    [⟨"NA28 / P74 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)",
      "All primary Alexandrian witnesses preserve Paul's threefold denial of wrongdoing, his statement on capital liability, and his appeal to Caesar.",
      "High stability"⟩,
     ⟨"Laudianus (08 / E)",
      "Bilingual codex Laudianus confirms the formal legal exchange between Paul and newly arrived procurator Porcius Festus (c. 59-60 CE) with minor orthographic variations.",
      "Consistent attestation across Greek and Latin-aligned witnesses"⟩]
    "Provincial court hearing and appeal"
    "Governor Porcius Festus, his council (συμβούλιον), Jerusalem accusers requesting a transfer to Jerusalem, and Paul appealing to Caesar at Caesarea.",

  se7Anchor "SRC.SE7.ACTS.27.21-44" "Acts" "27:21-44"
    "The storm, staying with the ship, breaking bread, and reaching land"
    "ἀποβολὴ γὰρ ψυχῆς οὐδεμία ἔσται ἐξ ὑμῶν πλὴν τοῦ πλοίου … ἐὰν μὴ οὗτοι μείνωσιν ἐν τῷ πλοίῳ, ὑμεῖς σωθῆναι οὐ δύνασθε … λαβὼν ἄρτον εὐχαρίστησεν τῷ θεῷ ἐνώπιον πάντων καὶ κλάσας ἤρξατο ἐσθίειν … καὶ οὕτως ἐγένετο πάντας διασωθῆναι ἐπὶ τὴν γῆν."
    "apobolē gar psychēs oudemia estai ex hymōn plēn tou ploiou … ean mē houtoi meinōsin en tōi ploiōi, hymeis sōthēnai ou dynasthe … labōn arton eucharistēsen tōi theōi enōpion pantōn kai klasas ērxato esthiein … kai houtōs egeneto pantas diasōthēnai epi tēn gēn."
    [⟨"ἀποβολή", "apobolē",
      "Nominative feminine singular (ἀποβολή), stating there will be no loss of life among those aboard, only of the ship (27:22).",
      ["loss", "casting away", "forfeiture"]⟩,
     ⟨"εὐχαριστέω", "eucharisteō",
      "Aorist active indicative third singular (εὐχαρίστησεν), reporting Paul giving thanks to God before everyone over bread before eating (27:35).",
      ["give thanks", "bless God over food", "offer gratitude"]⟩,
     ⟨"διασῴζω", "diasōizō",
      "Aorist passive infinitive (διασωθῆναι), reporting that all were brought safely to land (27:44).",
      ["bring safely through", "rescue completely", "deliver alive"]⟩]
    [⟨"NA28 / P74 / Sinaiticus (01) / Alexandrinus (02)",
      "P74, Sinaiticus, Alexandrinus, and Ephraemi preserve the nautical vocabulary, Paul's warning in 27:31, and the passenger count διακόσιαι ἑβδομήκοντα ἕξ ('276') in 27:37 (Laudianus E is lacunose 26:29-28:26 and D ends at 22:29).",
      "High stability in core narrative; passenger count variant in 27:37"⟩,
     ⟨"Vaticanus (03)",
      "Vaticanus reads ὡς ἑβδομήκοντα ἕξ ('about 76') in 27:37, likely through an early scribal misreading of ωσ (200 in numerals or 'about') combined with the previous word.",
      "Well-known numerical transcription variant in Vaticanus at 27:37"⟩]
    "First-person sea-voyage and shipwreck narrative"
    "Roman centurion Julius, soldiers prevented from killing prisoners, Alexandrian grain-ship crew attempting to abandon ship, and all fellow prisoners and passengers.",

  se7Anchor "SRC.SE7.ACTS.28.17-31" "Acts" "28:17-31"
    "Paul's meeting with Roman Jews, the Isaiah 6 quotation, and two years in Rome"
    "ἀκοῇ ἀκούσετε καὶ οὐ μὴ συνῆτε, καὶ βλέποντες βλέψετε καὶ οὐ μὴ ἴδητε. ἐπαχύνθη γὰρ ἡ καρδία τοῦ λαοῦ τούτου … γνωστὸν οὖν ἔστω ὑμῖν ὅτι τοῖς ἔθνεσιν ἀπεστάλη τοῦτο τὸ σωτήριον τοῦ θεοῦ· αὐτοὶ καὶ ἀκούσονται … ἀπεδέχετο πάντας τοὺς εἰσπορευομένους πρὸς αὐτόν, κηρύσσων τὴν βασιλείαν τοῦ θεοῦ καὶ διδάσκων τὰ περὶ τοῦ κυρίου Ἰησοῦ Χριστοῦ μετὰ πάσης παρρησίας ἀκωλύτως."
    "akoēi akousete kai ou mē synēte, kai blepontes blepsete kai ou mē idēte. epachynthē gar hē kardia tou laou toutou … gnōston oun estō hymin hoti tois ethnesin apestalē touto to sōtērion tou theou; autoi kai akousontai … apedecheto pantas tous eisporeuomenous pros auton, kēryssōn tēn basileian tou theou kai didaskōn ta peri tou kyriou Iēsou Christou meta pasēs parrhēsias akōlytōs."
    [⟨"παχύνω", "pachynō",
      "Aorist passive indicative third singular (ἐπαχύνθη, quoting LXX Isaiah 6:9-10), stating that this people's heart has grown dull (28:27).",
      ["grow dull", "become callous", "grow insensitive"]⟩,
     ⟨"παρρησία", "parrhēsia",
      "Genitive feminine singular (μετὰ πάσης παρρησίας), describing Paul's open speech during his two years in rented quarters (28:31).",
      ["boldness", "openness", "unafraid candor"]⟩,
     ⟨"ἀκωλύτως", "akōlytōs",
      "Adverb (NT hapax), the final word of Acts describing Paul's preaching and teaching without hindrance (28:31).",
      ["unhindered", "without obstruction", "freely"]⟩]
    [⟨"NA28 / P74 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03) / Laudianus (08 / E)",
      "All primary early witnesses (including Laudianus, which resumes at 28:26) omit Acts 28:29 (describing the Jews departing in great dispute) and end Acts on the adverb ἀκωλύτως.",
      "High stability; Acts 28:29 is absent from earliest witnesses and omitted by NA28"⟩,
     ⟨"Byzantine tradition / Vulgate",
      "Later manuscripts insert Acts 28:29 to smooth the transition from Paul's Isaiah 6:9-10 warning to the two-year summary in 28:30-31.",
      "Secondary transitional insertion in later witnesses"⟩]
    "Closing meeting and two-year summary"
    "Leading Roman Jews visiting Paul's rented lodging to hear his account, followed by all who came to him over two years in Rome."
]

/-- Candidate readings for `se7JohnActsSources` (92 entries: 47 for John, 45 for
Acts), stating what the Greek wording, syntax, immediate context, and manuscript
witnesses support for each option. -/
def se7JohnActsReadings : List ReadingOption := [
  -- ==========================================================================
  -- 1. Gospel of John Readings (47 entries)
  -- ==========================================================================
  se7Reading "R.SE7.JOHN1.LAMB_SACRIFICIAL_ATONEMENT" "SRC.SE7.JOHN.1.19-34"
    "The Lamb who takes away sin recalls Passover and Isaiah 53"
    "John calls Jesus ὁ ἀμνὸς τοῦ θεοῦ ὁ αἴρων τὴν ἁμαρτίαν τοῦ κόσμου (1:29), and later places the crucifixion on the day of Passover preparation with hyssop and unbroken bones (19:14, 29, 36). Read with Isaiah 53:7, 12, αἴρων means bearing or removing sin through sacrifice; both 1:34 variants (ὁ υἱός and ὁ ἐκλεκτός, compare Isa 42:1) identify Jesus as God's chosen servant or Son."
    "christology.john1.lamb_passover_isaiah53_sin_bearing" (isContested := true),
  se7Reading "R.SE7.JOHN1.LAMB_APOCALYPTIC_CONQUEROR" "SRC.SE7.JOHN.1.19-34"
    "The Lamb title can point to a conquering deliverer who removes evil"
    "In Second Temple writings such as 1 Enoch 90 and Testament of Joseph 19, a horned lamb or ram destroys hostile powers. On that background, αἴρων ('taking away') names the removal of sin from the world by victorious action rather than solely by cultic offering, and the 1:34 variant ὁ ἐκλεκτός fits a chosen deliverer."
    "christology.john1.lamb_apocalyptic_deliverer" (isContested := true),

  se7Reading "R.SE7.JOHN1.COME_AND_SEE_INQUIRY" "SRC.SE7.JOHN.1.35-51"
    "Jesus and Philip answer inquiry with an invitation to come and see"
    "When John's disciples ask where he stays, Jesus replies ἔρχεσθε καὶ ὄψεσθε ('come and you will see', 1:39). When Nathanael questions Nazareth, Philip replies ἔρχου καὶ ἴδε ('come and see', 1:46). Both answers point the questioner to direct meeting rather than argument alone."
    "epistemology.discipleship.come_and_see_empirical_invitation",

  se7Reading "R.SE7.JOHN2.TEMPLE_PROPHETIC_PURIFICATION" "SRC.SE7.JOHN.2.13-18"
    "Jesus drives animals from the outer court to stop trade in the Father's house"
    "In 2:15 the appositional phrase τά τε πρόβατα καὶ τοὺς βόας ('both the sheep and the cattle') specifies the antecedent of πάντας ('all') driven from the outer court (ἱερόν). Jesus' command μὴ ποιεῖτε τὸν οἶκον τοῦ πατρός μου οἶκον ἐμπορίου (2:16) protests turning the temple courts into a house of trade."
    "ethics.worship.john2_prophetic_purification_anti_commercial" (isContested := true),
  se7Reading "R.SE7.JOHN2.TEMPLE_SYMBOLIC_JUDGMENT_CHRONOLOGY" "SRC.SE7.JOHN.2.13-18"
    "The Passover clearing points to the temple's end and raises a placement difference"
    "Unlike the Synoptics, John places the temple clearing at an early Passover and pairs it with Jesus speaking of the sanctuary (ναός) of his body (2:19-21). This reading takes the act as a sign announcing the replacement of animal sacrifice and notes the chronological difference from the Synoptic final week."
    "historiography.gospels.john2_temple_judgment_and_placement_tension" (isContested := true),

  se7Reading "R.SE7.JOHN3.NON_POSSESSIVE_LEADERSHIP" "SRC.SE7.JOHN.3.22-36"
    "John states that he must decrease while Jesus increases"
    "When his disciples complain that everyone is going to Jesus to be baptized (3:26), John answers with impersonal δεῖ ('it is necessary') governing two contrasted infinitives: ἐκεῖνον δεῖ αὐξάνειν, ἐμὲ δὲ ἐλαττοῦσθαι (3:30). He defines his own role as the bridegroom's friend who rejoices at the bridegroom's voice (3:29)."
    "ethics.leadership.non_possessive_forerunner_humility",
  se7Reading "R.SE7.JOHN3.WRATH_RELATIONAL_CONSEQUENCE" "SRC.SE7.JOHN.3.22-36"
    "Present-tense μένει links God's wrath to ongoing refusal of the Son"
    "John 3:36 contrasts two present participles: ὁ πιστεύων ('the one trusting') already has eternal life, while upon ὁ ἀπειθῶν ('the one disobeying/refusing') ἡ ὀργὴ τοῦ θεοῦ μένει ('remains'). The present verb μένει describes an existing condition that continues while refusal persists; Greek manuscripts leave unmarked whether John or the narrator speaks 3:31-36."
    "theology.judgment.john3_36_abiding_relational_consequence" (isContested := true),
  se7Reading "R.SE7.JOHN3.WRATH_JUDICIAL_RETRIBUTION" "SRC.SE7.JOHN.3.22-36"
    "God's wrath in John 3:36 can denote active divine condemnation"
    "In 3:36 ἡ ὀργὴ τοῦ θεοῦ ('the wrath of God') is the grammatical subject of μένει ἐπ᾽ αὐτόν ('remains upon him'), paired with the future negation οὐκ ὄψεται ζωήν ('will not see life'). Reading ὀργή as God's active judicial sentence treats unbelief as incurring divine condemnation, not only a self-caused state."
    "theology.judgment.john3_36_forensic_divine_wrath" (isContested := true),

  se7Reading "R.SE7.JOHN4.SAMARITAN_WOMAN_FIRST_EVANGELIST" "SRC.SE7.JOHN.4.1-20.25-42"
    "The Samaritan woman's dialogue and report bring her town to Jesus"
    "Jesus talks at length with a Samaritan woman across the social divide noted in 4:9 and 4:27, and answers her question about the Messiah directly (4:25-26). She invites the townspeople with δεῦτε ἴδετε (4:29), and many Samaritans first believe through her word before hearing Jesus and calling him ὁ σωτὴρ τοῦ κόσμου (4:39, 42)."
    "ethics.inclusion.john4_samaritan_woman_theological_witness" (isContested := true),
  se7Reading "R.SE7.JOHN4.SAMARITAN_WOMAN_MARGINALIZATION_DEBATE" "SRC.SE7.JOHN.4.1-20.25-42"
    "The text does not state why the woman had five husbands or came at noon"
    "Jesus states in 4:18 that she had five husbands and that the man she now has is not her husband, without naming a sin or issuing a rebuke. While many readers infer sexual misconduct and social avoidance at the sixth hour (4:6), ancient law also allowed widowhood, levirate marriage, and unilateral male divorce, leaving her circumstances unspecified."
    "hermeneutics.social_history.john4_five_husbands_vulnerability_vs_stigma" (isContested := true),

  se7Reading "R.SE7.JOHN5.SIN_NO_MORE_ESCHATOLOGICAL_WARNING" "SRC.SE7.JOHN.5.1-16"
    "The warning in 5:14 points to a worse fate without linking all illness to sin"
    "In the temple Jesus tells the healed man μηκέτι ἁμάρτανε, ἵνα μὴ χεῖρόν σοί τι γένηται (5:14), warning of something worse than thirty-eight years of illness. Read alongside John 9:3, where Jesus denies that a man's congenital blindness resulted from his or his parents' sin, 5:14 warns against final judgment rather than stating a general rule about illness; earliest manuscripts also omit the angel-stirring note in 5:3b-4."
    "theology.suffering.john5_14_eschatological_warning_non_retributive" (isContested := true),
  se7Reading "R.SE7.JOHN5.SIN_NO_MORE_PERSONAL_CAUSAL" "SRC.SE7.JOHN.5.1-16"
    "The phrase μηκέτι ἁμάρτανε can imply prior sin in this man's own history"
    "The adverb μηκέτι ('no longer') paired with present imperative ἁμάρτανε and the comparative χεῖρόν τι ('something worse', 5:14) implies he had sinned before and could suffer a worse outcome if he continues. On this reading the text allows a connection in this particular case while leaving other illnesses, such as John 9:3, separate."
    "theology.suffering.john5_14_case_specific_moral_link" (isContested := true),

  se7Reading "R.SE7.JOHN6.REFUSAL_OF_COERCED_KINGSHIP" "SRC.SE7.JOHN.6.1-15"
    "Jesus withdraws alone when the crowd intends to make him king by force"
    "Recognizing that the crowd is about to come and seize him (ἁρπάζειν αὐτὸν ἵνα ποιήσωσιν βασιλέα, 6:15), Jesus withdraws (ἀνεχώρησεν; original Sinaiticus reads φεύγει, 'flees') alone to the mountain. The verb ἁρπάζειν explicitly marks force, which Jesus refuses by leaving."
    "ethics.politics.john6_15_rejection_of_coerced_kingship" (isContested := true),
  se7Reading "R.SE7.JOHN6.MATERIAL_PROVISION_NON_SPIRITUALIZED" "SRC.SE7.JOHN.6.1-15"
    "Refusing kingship does not negate Jesus' concrete feeding of the crowd"
    "Before withdrawing in 6:15, Jesus asks where to buy bread (6:5), gives thanks and distributes barley loaves and fish until all have as much as they want (εὐχαριστήσας διέδωκεν, 6:11), and orders the leftover pieces gathered so nothing is lost (6:12). The narrative pairs refusal of forced rule with direct care for physical hunger."
    "ethics.economics.john6_11_embodied_material_provision" (isContested := true),

  se7Reading "R.SE7.JOHN6.BREAD_OF_LIFE_TRUST_WORK" "SRC.SE7.JOHN.6.25-36"
    "Jesus defines the work of God as trusting the one whom God sent"
    "When the crowd asks in the plural what to do to perform τὰ ἔργα τοῦ θεοῦ (6:28), Jesus answers in the singular: τοῦτό ἐστιν τὸ ἔργον τοῦ θεοῦ ἵνα πιστεύητε εἰς ὃν ἀπέστειλεν ἐκεῖνος (6:29). He then contrasts perishable food (βρῶσιν τὴν ἀπολλυμένην, 6:27) with himself as ὁ ἄρτος τῆς ζωῆς (6:35)."
    "theology.grace.john6_29_faith_as_receptive_work",

  se7Reading "R.SE7.JOHN6.HARD_SAYING_SPIRIT_NOT_FLESH" "SRC.SE7.JOHN.6.60-71"
    "Jesus points to Spirit-giving words and Peter stays for words of eternal life"
    "When disciples call his speech σκληρός ('hard/offensive', 6:60), Jesus replies τὸ πνεῦμά ἐστιν τὸ ζῳοποιοῦν, ἡ σὰρξ οὐκ ὠφελεῖ οὐδέν· τὰ ῥήματα ἃ ἐγὼ λελάληκα ὑμῖν πνεῦμά ἐστιν καὶ ζωή ἐστιν (6:63), shifting attention from physical flesh to his words and the Spirit. Peter answers for the Twelve by confessing ῥήματα ζωῆς αἰωνίου ἔχεις and calling Jesus ὁ ἅγιος τοῦ θεοῦ (6:68-69)."
    "christology.john6.spirit_giving_words_and_peters_confession" (isContested := true),
  se7Reading "R.SE7.JOHN6.DIVINE_GRANTING_DETERMINISM_TENSION" "SRC.SE7.JOHN.6.60-71"
    "John 6:64-65 links coming to Jesus with what the Father grants"
    "Jesus states that no one can come to him unless it has been granted by the Father (ἐὰν μὴ ᾖ δεδομένον αὐτῷ ἐκ τοῦ πατρός, 6:65), alongside the narrator's note that Jesus knew from the beginning who would not believe and who would hand him over (6:64, 70-71). Readers divide over whether the perfect passive δεδομένον implies unconditional divine determination or divine enabling that still permits refusal."
    "theology.agency.john6_65_divine_granting_tension" (isContested := true),

  se7Reading "R.SE7.JOHN7_53.NON_JOHANNINE_INTERPOLATION" "SRC.SE7.JOHN.7.53-8.11"
    "Manuscript evidence shows John 7:53-8:11 was not in the earliest text of John"
    "The passage is absent from P66, P75, Sinaiticus (01), Vaticanus (03), Washingtonianus (W), and the calculated leaf space of Alexandrinus (02) and Ephraemi (04). Later witnesses also place it in different locations, such as after John 21:25 (f1) or after Luke 21:38 (f13), supporting NA28's double brackets excluding it from the original Fourth Gospel."
    "textual.john7_53_8_11.non_johannine_interpolation" (isContested := true),
  se7Reading "R.SE7.JOHN7_53.EARLY_AUTHENTIC_ORAL_TRADITION" "SRC.SE7.JOHN.7.53-8.11"
    "Later manuscripts and patristic parallels preserve the scene as an early Jesus tradition"
    "Although secondary in John, the story appears in Codex Bezae (05), is echoed by fourth-century writers (Didymus the Blind, Ambrose, Augustine), and matches the form of Synoptic test questions. Some interpreters therefore treat it as an early circulating story about Jesus inserted into the Gospels later."
    "textual.john7_53_8_11.early_authentic_oral_jesus_tradition" (isContested := true),
  se7Reading "R.SE7.JOHN7_53.ANTI_DOUBLE_STANDARD_MERCY" "SRC.SE7.JOHN.7.53-8.11"
    "Jesus exposes selective accusation and pairs non-condemnation with a call to stop sinning"
    "The accusers bring only the woman to test Jesus (8:6), although Leviticus 20:10 and Deuteronomy 22:22 prescribe judgment on both man and woman. Jesus answers with ὁ ἀναμάρτητος ὑμῶν πρῶτος ἐπ᾽ αὐτὴν βαλέτω λίθον (8:7); once all accusers leave, he pronounces οὐδὲ ἐγώ σε κατακρίνω followed by the imperative μηκέτι ἁμάρτανε (8:11)."
    "ethics.justice.john8_11_anti_entrapment_restorative_mercy" (isContested := true),

  se7Reading "R.SE7.JOHN8.INTRA_JEWISH_PROPHETIC_POLEMIC" "SRC.SE7.JOHN.8.33-47"
    "Jesus' harsh paternity rebuke targets specific temple opponents seeking to kill him"
    "In 8:37 and 8:40 Jesus explicitly identifies his addressees in the Jerusalem temple as people trying to kill him while invoking descent from Abraham. Calling them ἐκ τοῦ πατρὸς τοῦ διαβόλου (8:44) follows Israelite prophetic rebuke (compare Isa 1:4; Ezek 16:3) within an intra-Jewish dispute rather than condemning Jewish descent itself."
    "hermeneutics.john8.intra_jewish_prophetic_polemic" (isContested := true),
  se7Reading "R.SE7.JOHN8.ANTI_JUDAISM_HERMENEUTIC_SAFEGUARD" "SRC.SE7.JOHN.8.33-47"
    "Context restricts οἱ Ἰουδαῖοι in John 8:44 to the immediate violent interlocutors"
    "In John 8:31-47 the speakers include Jesus himself (a Jew, 4:9) and Judeans who had believed him (8:31) before turning hostile and seeking to kill him (8:37, 40). Reading the pronoun ὑμεῖς ('you', 8:44) in its immediate temple setting restricts the charge to those plotters and blocks generalizing it to all Jewish people across history."
    "safeguarding.hermeneutics.john8_44_anti_judaism_firewall" (isContested := true),
  se7Reading "R.SE7.JOHN8.ANTI_DETERMINISTIC_MORAL_ALIGNMENT" "SRC.SE7.JOHN.8.33-47"
    "John 8:44 defines paternity by chosen desires and deeds rather than fixed nature"
    "Jesus links 'of your father the devil' directly to volition and conduct: τὰς ἐπιθυμίας τοῦ πατρὸς ὑμῶν θέλετε ποιεῖν ('you want to do the desires of your father', 8:44), namely murder and lying. Taking genitive αὐτοῦ in καὶ ὁ πατὴρ αὐτοῦ as referring back to neuter τὸ ψεῦδος ('father of lying') also excludes readings that posit a separate cosmic father of the devil."
    "theology.agency.john8_44_moral_alignment_not_ontological_caste" (isContested := true),

  se7Reading "R.SE7.JOHN9.INSTITUTIONAL_EXPULSION_VS_TESTIMONY" "SRC.SE7.JOHN.9.8-41"
    "Under threat of synagogue expulsion the healed man stands on direct observation"
    "The narrator reports an agreement that anyone confessing Jesus as Christ would become ἀποσυνάγωγος ('put out of the synagogue', 9:22), which silences the man's parents (9:22-23). The healed man refuses to withdraw his witness, grounding it in direct experience: ἓν οἶδα ὅτι τυφλὸς ὢν ἄρτι βλέπω (9:25)."
    "epistemology.safeguarding.john9_empirical_testimony_vs_expulsion" (isContested := true),
  se7Reading "R.SE7.JOHN9.EPISTEMIC_HUMILITY_AND_BLINDNESS_IRONY" "SRC.SE7.JOHN.9.8-41"
    "Claiming to see while rejecting the evidence leaves guilt in place"
    "After Jesus states that he came for judgment (εἰς κρίμα) so those not seeing may see and those seeing may become blind (9:39), he answers the Pharisees' question with a conditional contrast: if they were blind they would not have sin, νῦν δὲ λέγετε ὅτι βλέπομεν· ἡ ἁμαρτία ὑμῶν μένει (9:41). The text ties remaining guilt to insisting one already sees."
    "epistemology.virtue.john9_41_confident_blindness_culpability" (isContested := true),

  se7Reading "R.SE7.JOHN10.PROTECTIVE_PASTORAL_GATE" "SRC.SE7.JOHN.10.1-9"
    "The shepherd calls the sheep by name and the gate secures safe entry and pasture"
    "Set against Ezekiel 34's indictment of shepherds who feed themselves at the flock's expense, John 10:3-9 contrasts thieves who climb in elsewhere with the shepherd who calls his own sheep by name, leads them out, and is recognized by his voice (φωνή), and with ἡ θύρα through which anyone entering is saved and finds pasture (νομή)."
    "safeguarding.leadership.john10_protective_shepherd_gate" (isContested := true),
  se7Reading "R.SE7.JOHN10.EXCLUSIVISM_BOUNDARY_TENSION" "SRC.SE7.JOHN.10.1-9"
    "The scope of 'all who came before me are thieves and bandits' in 10:8 is disputed"
    "John 10:8 uses the unqualified plural πάντες ὅσοι ἦλθον [πρὸ ἐμοῦ] κλέπται εἰσὶν καὶ λῃσταί (some manuscripts omit πρὸ ἐμοῦ). Because John elsewhere affirms Moses, Isaiah, and John the Baptist (1:6; 5:46; 12:41), readers debate whether 10:8 targets recent messianic pretenders and corrupt Jerusalem leaders or carries sharper polemical hyperbole."
    "hermeneutics.john10.v8_hyperbolic_polemic_scoping_tension" (isContested := true),

  se7Reading "R.SE7.JOHN11.TELEOLOGICAL_GLORY_TIMING" "SRC.SE7.JOHN.11.1-24"
    "Jesus' two-day delay serves the stated goal of revealing God's glory"
    "John 11:4 states that Lazarus's illness is ὑπὲρ τῆς δόξης τοῦ θεοῦ, ἵνα δοξασθῇ ὁ υἱὸς τοῦ θεοῦ δι᾽ αὐτῆς. Immediately after noting Jesus' love for Martha, Mary, and Lazarus (11:5), the conjunction οὖν ('therefore') connects that love to his staying two more days (ἔμεινεν ... δύο ἡμέρας, 11:6) so that the disciples may believe (11:15)."
    "theology.providence.john11_6_teleological_glory_delay" (isContested := true),
  se7Reading "R.SE7.JOHN11.HIDDENNESS_AND_LAMENT_TENSION" "SRC.SE7.JOHN.11.1-24"
    "Martha's reproach registers the real pain of Jesus' delay without being rebuked"
    "When Martha meets Jesus, she addresses him with a contrary-to-fact conditional: κύριε, εἰ ἦς ὧδε οὐκ ἂν ἀπέθανεν ὁ ἀδελφός μου (11:21; repeated verbatim by Mary in 11:32). Jesus does not correct her complaint; the narrative records both her grief and her continuing trust in what God will give him (11:22)."
    "hinge5.hiddenness.john11_21_deliberate_delay_and_honest_lament" (isContested := true),

  se7Reading "R.SE7.JOHN12.SINGULAR_BURIAL_DEVOTION_DEUT15" "SRC.SE7.JOHN.12.1-8"
    "Jesus defends Mary's anointing for his burial while echoing Deuteronomy 15:11"
    "The narrator explains that Judas objected not out of care for the poor but because he stole from the money box (12:6). Jesus links Mary's act to the day of his burial (12:7) and cites wording from Deuteronomy 15:11 ('you always have the poor with you', 12:8), where the poor's continual presence grounds the command to open one's hand freely."
    "ethics.devotion.john12_8_burial_occasion_and_deut15_generosity" (isContested := true),
  se7Reading "R.SE7.JOHN12.ANTI_COMPLACENCY_POVERTY_GUARD" "SRC.SE7.JOHN.12.1-8"
    "John 12:8 contrasts a singular burial occasion with ongoing care, not indifference to the poor"
    "The Greek balances πάντοτε ('always') against οὐ πάντοτε ('not always', 12:8), marking the uniqueness of Jesus' remaining days before crucifixion rather than excusing neglect of the poor. Codex Bezae (05) and Sinaitic Syriac omit 12:8 altogether, showing its textual variability while keeping Jesus' defense of Mary against Judas's pretext intact."
    "safeguarding.economics.john12_8_anti_fatalism_poverty_guard" (isContested := true),

  se7Reading "R.SE7.JOHN12.DYING_SEED_UNIVERSAL_HARVEST" "SRC.SE7.JOHN.12.20-31"
    "The request of the Greeks introduces Jesus' death as a fruit-bearing grain and judgment"
    "When Greeks ask Philip and Andrew to see Jesus (12:20-22), Jesus announces that his hour has come and states the grain-of-wheat condition (ἐὰν δὲ ἀποθάνῃ, πολὺν καρπὸν φέρει, 12:24). He then links this hour to judgment on this world and the casting out of ὁ ἄρχων τοῦ κόσμου τούτου (12:31; P66* and D read βληθήσεται κάτω, 'cast down')."
    "christology.atonement.john12_24_generative_self_sacrifice_and_victory",

  se7Reading "R.SE7.JOHN12.JUDICIAL_CONSEQUENTIAL_HARDENING" "SRC.SE7.JOHN.12.37-43"
    "The Isaiah 6:10 quotation follows a report of persistent refusal and fear of human opinion"
    "Before citing Isaiah 6:10, the narrator states that although Jesus had done so many signs before them, they kept not believing (οὐκ ἐπίστευον, imperfect, 12:37), and afterward adds that many rulers did believe yet stayed silent because they loved human praise more than God's glory (12:42-43). Reading 12:40 within those bookends treats the hardening as confirming prior refusal."
    "theology.agency.john12_40_consequential_judicial_hardening" (isContested := true),
  se7Reading "R.SE7.JOHN12.SOVEREIGN_DIVINE_HARDENING_TENSION" "SRC.SE7.JOHN.12.37-43"
    "Active verbs in John 12:40 attribute blinding and hardening directly to God"
    "Unlike LXX Isaiah 6:10 (passive 'the heart was dulled') and MT Isaiah 6:10 (imperative to the prophet), John 12:40 uses active third-singular verbs (τετύφλωκεν ... ἐπώρωσεν, 'he has blinded ... he has hardened') immediately after οὐκ ἠδύναντο πιστεύειν ('they could not believe', 12:39). This syntax directly attributes inability to believe to divine action, creating tension with accounts of unconstrained human response."
    "theology.agency.john12_40_sovereign_blinding_hard_text" (isContested := true),

  se7Reading "R.SE7.JOHN14.SPACIOUS_RELATIONAL_HOSPITALITY" "SRC.SE7.JOHN.14.1-5"
    "Many dwelling places in the Father's house promise abiding room prepared by Jesus"
    "The noun μοναί (14:2, occurring in the NT only here and 14:23) shares its root with μένω ('remain, abide'). Paired with πορεύομαι ἑτοιμάσαι τόπον ὑμῖν ('I go to prepare a place for you'), it promises ample room in the Father's household, and the dialogue leaves room for Thomas's direct question in 14:5."
    "eschatology.hope.john14_2_abundant_relational_dwelling" (isContested := true),
  se7Reading "R.SE7.JOHN14.WAYSTATIONS_AND_HOTI_SYNTAX" "SRC.SE7.JOHN.14.1-5"
    "The noun μοναί and the conjunction ὅτι in John 14:2 admit two grammatical readings"
    "In Hellenistic Greek μονή can denote a traveler's resting station along a road (a sense noted by Origen) as well as a permanent dwelling. In addition, early manuscripts retain ὅτι after εἶπον ἂν ὑμῖν (14:2), allowing either a question ('would I have told you that I go to prepare a place?') or a causal statement ('for I go to prepare a place')."
    "eschatology.john14_2_waystations_and_hoti_punctuation" (isContested := true),

  se7Reading "R.SE7.JOHN15.ADVOCATE_WITNESS_AMID_HOSTILITY" "SRC.SE7.JOHN.15.18-27"
    "The Spirit of Truth and the disciples testify jointly amid causeless hostility"
    "Citing Psalm 35:19 / 69:4 (ἐμίσησάν με δωρεάν, 'they hated me without cause', 15:25), Jesus pairs two witnesses: ὁ παράκλητος ... τὸ πνεῦμα τῆς ἀληθείας sent by Jesus and proceeding from the Father (15:26), and the disciples themselves (καὶ ὑμεῖς δὲ μαρτυρεῖτε, 15:27) because they have been with him from the beginning."
    "pneumatology.witness.john15_26_paraclete_and_apostolic_testimony" (isContested := true),
  se7Reading "R.SE7.JOHN15.ANTI_SECTARIAN_PERSECUTION_GUARD" "SRC.SE7.JOHN.15.18-27"
    "The adverb δωρεάν narrows the warning to hatred without just cause"
    "In 15:25 the quotation specifies that Jesus was hated δωρεάν ('without cause' or 'for no reason'), linked in 15:22-24 to his words and works. The wording therefore applies to opposition arising without wrongdoing, not to justified criticism for genuine faults."
    "safeguarding.epistemics.john15_18_anti_sectarian_critique_guard" (isContested := true),

  se7Reading "R.SE7.JOHN18.PRINCIPLED_RENUNCIATION_OF_SWORD" "SRC.SE7.JOHN.18.1-11"
    "Jesus commands Peter to sheath the sword while securing the disciples' release"
    "After telling the arresting party ἄφετε τούτους ὑπάγειν ('let these go', 18:8) and rebuking Peter's strike on Malchus with βάλε τὴν μάχαιραν εἰς τὴν θήκην (18:11), Jesus later tells Pilate that his servants do not fight because his kingdom is not from this world (18:36). Together these passages prohibit armed force in defense of Jesus' kingdom."
    "ethics.nonviolence.john18_11_principled_sword_renunciation" (isContested := true),
  se7Reading "R.SE7.JOHN18.SITUATIONAL_PASSION_CUP_COMPLIANCE" "SRC.SE7.JOHN.18.1-11"
    "The question about the Father's cup ties the command specifically to Jesus' arrest"
    "Jesus immediately grounds βάλε τὴν μάχαιραν εἰς τὴν θήκην in a question about his appointed suffering: τὸ ποτήριον ὃ δέδωκέν μοι ὁ πατὴρ οὐ μὴ πίω αὐτό; (18:11b). On this reading, the command forbids obstructing Jesus' arrest and death rather than issuing a universal rule on every civil use of force."
    "ethics.nonviolence.john18_11_situational_cup_obedience" (isContested := true),

  se7Reading "R.SE7.JOHN18.PUBLIC_CANDOR_AND_DUE_PROCESS" "SRC.SE7.JOHN.18.19-24"
    "Jesus appeals to open public teaching and demands testimony instead of a blow"
    "Before Annas, Jesus states ἐγὼ παρρησίᾳ λελάληκα τῷ κόσμῳ ('I have spoken openly to the world') in synagogue and temple and nothing in secret (18:20), directing him to ask those who heard. When an officer strikes him, Jesus demands evidence (εἰ κακῶς ἐλάλησα, μαρτύρησον περὶ τοῦ κακοῦ· εἰ δὲ καλῶς, τί με δέρεις;, 18:23), contesting an arbitrary blow without retaliating."
    "ethics.law.john18_23_transparent_defense_and_procedural_protest",

  se7Reading "R.SE7.JOHN19.BOUNDED_DELEGATED_AUTHORITY" "SRC.SE7.JOHN.19.1-16"
    "Pilate's authority is given from above, and guilt is graded without clearing Pilate"
    "Jesus tells Pilate οὐκ εἶχες ἐξουσίαν κατ᾽ ἐμοῦ οὐδεμίαν εἰ μὴ ἦν δεδομένον σοι ἄνωθεν ('unless it had been given you from above', 19:11), setting a higher source over imperial office. Saying ὁ παραδούς μέ σοι μείζονα ἁμαρτίαν ἔχει ('has greater sin') assigns heavier guilt to the one who handed him over while the comparative μείζονα implies Pilate still bears sin; the scene closes with the chief priests saying οὐκ ἔχομεν βασιλέα εἰ μὴ Καίσαρα (19:15)."
    "ethics.politics.john19_11_bounded_authority_and_graded_culpability" (isContested := true),
  se7Reading "R.SE7.JOHN19.IRONIC_BEMA_AND_STATE_RISK" "SRC.SE7.JOHN.19.1-16"
    "The verb ἐκάθισεν in 19:13 admits transitive syntax and 19:11 limits royal claims"
    "In 19:13 ἐκάθισεν ἐπὶ βήματος can be read intransitively ('Pilate sat on the judgment seat') or transitively ('Pilate seated Jesus on the judgment seat'), which puts the accused in the judge's chair. Meanwhile, stating that Pilate's authority is given from above (19:11) while still imputing sin to him distinguishes derived jurisdiction from moral approval of a governor's verdict."
    "hermeneutics.politics.john19_13_transitive_bema_and_anti_quietism" (isContested := true),

  se7Reading "R.SE7.JOHN19.TRILINGUAL_KINGSHIP_AND_NEW_FAMILY" "SRC.SE7.JOHN.19.17-29"
    "The trilingual placard names Jesus king while Jesus joins his mother and the disciple"
    "Pilate refuses to alter the notice written in Hebrew/Aramaic, Latin, and Greek declaring Jesus 'the King of the Jews' (19:19-22). From the cross Jesus addresses his mother and the disciple as son and mother (19:26-27), forming a household tie at the cross, and receives sour wine lifted on hyssop (ὑσσώπῳ, 19:29; compare Exod 12:22)."
    "christology.community.john19_26_universal_kingship_and_cross_kinship",

  se7Reading "R.SE7.JOHN20.MARY_MAGDALENE_APOSTLE_TO_APOSTLES" "SRC.SE7.JOHN.20.11-18"
    "Mary Magdalene is sent first to announce the risen Lord to the disciples"
    "The risen Jesus names Mary personally and sends her with the imperative πορεύου δὲ πρὸς τοὺς ἀδελφούς μου (20:17), and she goes announcing (ἀγγέλλουσα) to the disciples ἑώρακα τὸν κύριον ('I have seen the Lord', 20:18). First-century Jewish and Greco-Roman courts commonly discounted women's legal testimony (compare Josephus, Antiquities 4.219), making the choice of Mary as first witness notable in historical discussion."
    "history.testimony.john20_18_mary_magdalene_primary_herald" (isContested := true),
  se7Reading "R.SE7.JOHN20.STOP_CLINGING_VS_DO_NOT_TOUCH" "SRC.SE7.JOHN.20.11-18"
    "The prohibition μή μου ἅπτου is read either as 'stop holding on' or 'do not touch'"
    "Present imperative with μή (μή μου ἅπτου, 20:17) often forbids continuing an action already begun ('stop clinging to me'), followed by οὔπω γὰρ ἀναβέβηκα πρὸς τὸν πατέρα ('for I have not yet ascended to the Father'). Other readers take it as 'do not touch me', contrasting it with Jesus' invitation to Thomas in 20:27."
    "exegesis.john20_17_stop_clinging_vs_do_not_touch" (isContested := true),

  se7Reading "R.SE7.JOHN21.SOMATIC_HOSPITALITY_AND_CHARCOAL_GRACE" "SRC.SE7.JOHN.21.1-14"
    "The risen Jesus hosts a shore breakfast beside a charcoal fire"
    "On the shore the disciples see an ἀνθρακιά ('charcoal fire', 21:9, a noun occurring elsewhere in the NT only at Peter's denial in John 18:18) with fish and bread laid on it. Jesus invites them δεῦτε ἀριστήσατε ('come, eat breakfast', 21:12) and serves them bread and fish, setting recognition in an ordinary shared meal."
    "resurrection.hospitality.john21_9_somatic_breakfast_and_charcoal_echo",

  -- ==========================================================================
  -- 2. Acts of the Apostles Readings (45 entries)
  -- ==========================================================================
  se7Reading "R.SE7.ACTS1.MISSIONAL_REDIRECTION_AND_WOMEN" "SRC.SE7.ACTS.1.6-14"
    "Jesus turns aside timing questions to charge witness, and women join the upper-room prayer"
    "Jesus tells the apostles οὐχ ὑμῶν ἐστιν γνῶναι χρόνους ἢ καιρούς (1:7) and instead promises the Spirit's power so they will be his witnesses to the end of the earth (1:8). In 1:14 the narrator explicitly includes women, Mary the mother of Jesus, and his brothers praying together with one accord (ὁμοθυμαδόν); Codex Bezae alters 1:14 to 'with the wives/women and children'."
    "missiology.ecclesiology.acts1_8_global_witness_and_upper_room_women" (isContested := true),
  se7Reading "R.SE7.ACTS1.DEFERRED_ISRAEL_RESTORATION_DEBATE" "SRC.SE7.ACTS.1.6-14"
    "Jesus withholds the timing without directly negating the question about Israel's kingdom"
    "Asked εἰ ἐν τῷ χρόνῳ τούτῳ ἀποκαθιστάνεις τὴν βασιλείαν τῷ Ἰσραήλ (1:6), Jesus says the times and seasons belong to the Father's authority (1:7) rather than denying Israel's restoration outright. Readers therefore differ over whether Acts redefines the kingdom through the wider witness in 1:8 or leaves a future restoration for Israel open."
    "eschatology.israel.acts1_6_redefined_vs_deferred_restoration" (isContested := true),

  se7Reading "R.SE7.ACTS2.MULTILINGUAL_BABEL_REVERSAL" "SRC.SE7.ACTS.2.1-21"
    "Hearers understand in their native languages and Joel's promise extends prophecy to all groups"
    "Each diaspora listener hears the speakers in τῇ ἰδίᾳ διαλέκτῳ ('his own native language', 2:6, 8) across the listed regions (2:9-11). Peter then cites LXX Joel 3:1-5 (2:17-18), where God pours out the Spirit on all flesh so sons, daughters, young, old, and male and female servants prophesy."
    "pneumatology.inclusion.acts2_multilingual_babel_reversal_and_joel" (isContested := true),
  se7Reading "R.SE7.ACTS2.XENOLALIA_VS_HEARING_MIRACLE" "SRC.SE7.ACTS.2.1-21"
    "The Pentecost speech is read either as foreign languages spoken or as utterance understood in hearing"
    "Acts 2:4 states that the speakers began λαλεῖν ἑτέραις γλώσσαις ('to speak in other tongues'), which 2:6-11 links to the hearers' native languages. Because 2:13 reports bystanders mocking them as drunk and 1 Corinthians 14 describes unintelligible tongues without an interpreter, some readers ask whether the marvel lay in speaking foreign languages or in the crowd's hearing."
    "pneumatology.acts2_4_xenolalia_vs_ecstatic_hearing_miracle" (isContested := true),

  se7Reading "R.SE7.ACTS3.HEALING_WITHOUT_PERSONAL_CREDIT" "SRC.SE7.ACTS.3.1-16"
    "Peter denies having silver or personal power and attributes the healing to Jesus' name"
    "At the Beautiful Gate Peter says ἀργύριον καὶ χρυσίον οὐχ ὑπάρχει μοι ('silver and gold I do not have') and commands the man to walk in the name of Jesus Christ (3:6). In Solomon's Portico he asks why the crowd stares as if his own power or piety made the man walk (3:12), attributing the man's public soundness (ὁλοκληρία, 3:16) to the name of ὁ ἀρχηγὸς τῆς ζωῆς (3:15)."
    "ministry.integrity.acts3_disavowing_personal_credit_and_wealth",

  se7Reading "R.SE7.ACTS5.VOLUNTARY_PROPERTY_AND_FRAUD_JUDGMENT" "SRC.SE7.ACTS.5.1-11"
    "Peter affirms Ananias kept ownership rights and names deceit before God as the offense"
    "Peter asks two rhetorical questions with οὐχί expecting 'yes': while unsold the land remained his, and after sale the proceeds remained under his authority (ἐν τῇ σῇ ἐξουσίᾳ, 5:4). The charge is therefore holding back part deceitfully (νοσφίσασθαι, as in LXX Josh 7:1) and lying to the Holy Spirit and God, not refusing mandatory surrender of property."
    "ethics.integrity.acts5_4_voluntary_property_and_fraud_judgment" (isContested := true),
  se7Reading "R.SE7.ACTS5.DISPROPORTIONATE_SANCTION_CRITIQUE" "SRC.SE7.ACTS.5.1-11"
    "The sudden deaths of Ananias and Sapphira stand in sharp contrast with leniency elsewhere"
    "Both Ananias and Sapphira fall dead on the spot after Peter confronts them (πεσὼν ἐξέψυξεν, 5:5, 10), bringing great fear on the whole church (5:11). Readers comparing this severity with the patient treatment of Peter's denial or later community disputes often note the stark severity and compare it to founding-boundary warnings like Leviticus 10 and Joshua 7."
    "ethics.hard_texts.acts5_1_11_disproportionate_sanction_critique" (isContested := true),
  se7Reading "R.SE7.ACTS5.NO_HUMAN_LETHAL_ECCLESIAL_DISCIPLINE" "SRC.SE7.ACTS.5.1-11"
    "Neither Peter nor the assembly inflicts physical violence in Acts 5:1-11"
    "The Greek verbs record that Ananias and Sapphira hear Peter's words, fall, and expire (πεσὼν ἐξέψυξεν, 5:5; ἔπεσεν ... καὶ ἐξέψυξεν, 5:10) without any human hand striking or executing them. The narrative attributes the deaths directly to divine judgment rather than portraying an execution carried out by community leaders."
    "safeguarding.governance.acts5_bar_on_coercive_church_discipline" (isContested := true),

  se7Reading "R.SE7.ACTS5.GAMALIEL_ANTI_COERCION_RESTRAINT" "SRC.SE7.ACTS.5.33-42"
    "Gamaliel advises the council to leave the apostles alone lest they fight against God"
    "When the council wants to kill the apostles (5:33), Gamaliel warns ἐάσατε αὐτούς ('leave them alone', 5:38) on a two-sided conditional: a plan of human origin will fail (καταλυθήσεται), whereas one from God cannot be overthrown, μήποτε καὶ θεομάχοι εὑρεθῆτε ('lest you even be found fighting against God', 5:39)."
    "ethics.liberty.acts5_38_gamaliel_restraint_principle" (isContested := true),
  se7Reading "R.SE7.ACTS5.SURVIVAL_FALLACY_AND_THEUDAS_TENSION" "SRC.SE7.ACTS.5.33-42"
    "Gamaliel's test is pragmatic, and his ordering of Theudas and Judas differs from Josephus"
    "Gamaliel's argument tests origin by whether a movement collapses, yet endurance alone does not settle truth. In addition, Acts 5:36-37 places Theudas before Judas the Galilean (the 6 CE census), whereas Josephus dates a rebel named Theudas under Fadus around 44-46 CE (Antiquities 20.97-102), creating a well-known chronological discrepancy."
    "historiography.acts5_36_theudas_chronology_and_survival_caveat" (isContested := true),

  se7Reading "R.SE7.ACTS7.CHRISTOLOGICAL_PRAYER_AND_FORGIVENESS" "SRC.SE7.ACTS.7.1-16.57-60"
    "Stephen addresses dying prayers directly to Lord Jesus and asks pardon for his killers"
    "As he is stoned, Stephen calls out (ἐπικαλούμενον, a Septuagint verb for calling on the Lord) κύριε Ἰησοῦ, δέξαι τὸ πνεῦμά μου (7:59), and kneeling asks κύριε, μὴ στήσῃς αὐτοῖς ταύτην τὴν ἁμαρτίαν (7:60). Both petitions closely parallel Jesus' words in Luke 23:34 and 23:46."
    "christology.ethics.acts7_59_prayer_to_jesus_and_enemy_forgiveness" (isContested := true),
  se7Reading "R.SE7.ACTS7.GENESIS_BURIAL_TELESCOPING" "SRC.SE7.ACTS.7.1-16.57-60"
    "Stephen's summary of the ancestors' burial in 7:16 compresses two Genesis purchases"
    "Acts 7:16 states that the fathers were brought to Shechem and laid in a tomb Abraham bought from the sons of Hamor in Shechem. In Genesis, Abraham bought the cave at Machpelah near Hebron from Ephron (Gen 23), while Jacob bought land at Shechem from the sons of Hamor (Gen 33:19; Josh 24:32), showing narrative compression in Stephen's speech."
    "historiography.acts7_16_genesis_burial_tradition_compression" (isContested := true),

  se7Reading "R.SE7.ACTS8.ABSOLUTE_ANTI_SIMONY_NORM" "SRC.SE7.ACTS.8.9-24"
    "Peter refuses Simon's offer of money because God's gift cannot be bought"
    "When Simon offers money for the power to impart the Holy Spirit by laying on hands (8:18-19), Peter answers with a wish of ruin on the silver (8:20) and states the reason: τὴν δωρεὰν τοῦ θεοῦ ἐνόμισας διὰ χρημάτων κτᾶσθαι ('you thought to acquire the gift of God with money'). Peter immediately adds a call to repent and pray for forgiveness (8:22)."
    "safeguarding.economics.acts8_20_absolute_anti_simony_barrier" (isContested := true),
  se7Reading "R.SE7.ACTS8.SIMON_FAITH_AND_SPIRIT_SEQUENCE_DEBATE" "SRC.SE7.ACTS.8.9-24"
    "The narrative leaves Simon's earlier belief and the timing of the Spirit in Samaria open to debate"
    "Acts 8:13 reports that Simon believed and was baptized, yet in 8:21-23 Peter says his heart is not right before God and he is in the gall of bitterness. In addition, the Samaritans receive the Holy Spirit only when Peter and John arrive from Jerusalem and lay hands on them (8:14-17), prompting debate over whether this sequence was a one-time link between Jerusalem and Samaria or a recurring pattern."
    "pneumatology.soteriology.acts8_simon_faith_and_spirit_sequence" (isContested := true),

  se7Reading "R.SE7.ACTS9.TABITHA_FEMALE_DISCIPLE_DIACONATE" "SRC.SE7.ACTS.9.36-43"
    "Luke names Tabitha with the sole feminine word for disciple and records her care for widows"
    "Acts 9:36 introduces Tabitha (Dorcas) as a μαθήτρια ('female disciple', the only occurrence of the feminine noun in the NT) who was full of good works and acts of charity (ἐλεημοσυνῶν). When Peter arrives, the widows weep and display the tunics and cloaks she made while she was with them (9:39)."
    "ecclesiology.women.acts9_36_tabitha_female_disciple_ministry",

  se7Reading "R.SE7.ACTS10.DISMANTLING_ETHNIC_IMPURITY_AND_VENERATION" "SRC.SE7.ACTS.10.1-33"
    "Peter applies the rooftop vision to human beings and refuses Cornelius's prostration"
    "After hearing the voice say ἃ ὁ θεὸς ἐκαθάρισεν, σὺ μὴ κοίνου (10:15), Peter explains its meaning at Cornelius's house in terms of people: κἀμοὶ ὁ θεὸς ἔδειξεν μηδένα κοινὸν ἢ ἀκάθαρτον λέγειν ἄνθρωπον (10:28). Earlier, when Cornelius falls at his feet, Peter lifts him up saying ἀνάστηθι· καὶ ἐγὼ αὐτὸς ἄνθρωπός εἰμι ('stand up; I myself am also a human being', 10:26)."
    "ethics.inclusion.acts10_28_ethnic_barrier_removal_and_anti_veneration" (isContested := true),
  se7Reading "R.SE7.ACTS10.JEWISH_DIETARY_TORAH_CONTINUITY_DEBATE" "SRC.SE7.ACTS.10.1-33"
    "Readers debate whether Acts 10:15 ends Levitical food laws or addresses Gentile fellowship"
    "The vision in 10:11-16 directly commands Peter to kill and eat animals forbidden in Leviticus 11, which many readers take as ending dietary distinctions for all believers. Other readers emphasize that Peter's own explicit explanation in 10:28 (and 11:18) applies the vision to welcoming Gentiles as clean rather than commanding Jewish believers to abandon ancestral food customs."
    "hermeneutics.torah.acts10_15_dietary_abrogation_vs_gentile_inclusion" (isContested := true),

  se7Reading "R.SE7.ACTS11.ANTIOCH_INCLUSION_AND_FAMINE_SOLIDARITY" "SRC.SE7.ACTS.11.19-30"
    "Believers in Antioch preach to Greeks, receive the name Christians, and send proportional famine relief"
    "Unnamed men from Cyprus and Cyrene speak the message of the Lord Jesus to Greek-speaking non-Jews in Antioch (11:20, whether spelled Ἑλληνιστάς or Ἕλληνας in manuscripts), where the disciples are first called Χριστιανούς (11:26). Upon Agabus's famine prophecy, each disciple decides according to his means (καθὼς εὐπορεῖτό τις, 11:29) to send relief (διακονία) to the elders in Judea."
    "ethics.solidarity.acts11_29_multiethnic_mission_and_famine_aid",

  se7Reading "R.SE7.ACTS12.ANTI_APOTHEOSIS_AND_JOSEPHUS_CONVERGENCE" "SRC.SE7.ACTS.12.1-24"
    "Acts links Herod Agrippa I's sudden death in Caesarea to accepting divine acclaim, matching Josephus's outline"
    "Acts 12:22-23 reports that when the Caesarean crowd shouted 'the voice of a god and not of a human' and Herod did not give glory to God, he was struck and died, contrasted with the word of God growing and multiplying (12:24). Josephus (Antiquities 19.343-350) independently places Agrippa I's fatal abdominal collapse in Caesarea in 44 CE immediately after crowd acclamations calling him more than mortal."
    "history.theology.acts12_23_herod_hubris_and_josephus_convergence" (isContested := true),
  se7Reading "R.SE7.ACTS12.NATURALISTIC_MEDICAL_CAUSATION" "SRC.SE7.ACTS.12.1-24"
    "Medical historians read Agrippa I's fatal illness through physical causes behind ancient idiom"
    "Josephus describes severe five-day abdominal pain without mentioning worms, while Acts 12:23 uses σκωληκόβρωτος ('eaten by worms'), an established motif for a tyrant's death (compare 2 Macc 9:9). Historians therefore note physical causes such as intestinal parasites, perforation, or poisoning as possible medical explanations behind the narrative idiom."
    "history.causation.acts12_23_naturalistic_medical_explanation" (isContested := true),

  se7Reading "R.SE7.ACTS13.MULTIETHNIC_SENDING_AND_CYPRUS_ACCURACY" "SRC.SE7.ACTS.13.1-12"
    "Antioch's diverse prophets and teachers send Barnabas and Saul, who meet Cyprus's proconsul"
    "Acts 13:1 lists five leaders of varied origins (Barnabas, Simeon called Niger, Lucius of Cyrene, Manaen brought up with Herod, and Saul) who fast, pray, and send Barnabas and Saul (13:2-3). At Paphos they meet Sergius Paulus, accurately titled ἀνθύπατος ('proconsul', 13:7), the title held by the governor of senatorial Cyprus after 22 BCE."
    "history.ecclesiology.acts13_diverse_commissioning_and_proconsul_title" (isContested := true),
  se7Reading "R.SE7.ACTS13.ELYMAS_PUNITIVE_BLINDING_TENSION" "SRC.SE7.ACTS.13.1-12"
    "Paul's pronouncement of temporary blindness on Bar-Jesus creates tension with purely verbal persuasion"
    "When Bar-Jesus tries to turn the proconsul away from the faith (13:8), Paul pronounces blindness 'for a time' (ἄχρι καιροῦ, 13:11), echoing Paul's own temporary blindness after Damascus (9:8-9). Readers note the tension between this punitive miracle and passages elsewhere in the New Testament that rely strictly on verbal persuasion."
    "ethics.hard_texts.acts13_11_punitive_blinding_tension" (isContested := true),

  se7Reading "R.SE7.ACTS13.SOVEREIGN_ORDINATION_TETAGMENOI" "SRC.SE7.ACTS.13.26-48"
    "Periphrastic passive ἦσαν τεταγμένοι in Acts 13:48 can express prior divine appointment"
    "In 13:48 ἐπίστευσαν ὅσοι ἦσαν τεταγμένοι εἰς ζωὴν αἰώνιον uses a pluperfect-sense periphrastic passive ('as many as had been appointed to eternal life'). Reading the unexpressed agent as God makes divine appointment the basis of the Gentiles' belief, alongside acquittal through Jesus in 13:38-39."
    "theology.election.acts13_48_divine_passive_ordination" (isContested := true),
  se7Reading "R.SE7.ACTS13.MIDDLE_VOICE_DISPOSED_ALIGNMENT" "SRC.SE7.ACTS.13.26-48"
    "The participle τεταγμένοι in Acts 13:48 can be read as middle or stative disposition"
    "In Greek the perfect participle τεταγμένοι has identical middle and passive forms and can describe being ranged, disposed, or aligned (compare 1 Cor 16:15; Acts 20:13). Set directly after 13:46, where opponents 'judge yourselves unworthy of eternal life', this reading takes 13:48 to describe Gentiles who had aligned themselves for eternal life."
    "theology.agency.acts13_48_middle_disposition_alignment" (isContested := true),

  se7Reading "R.SE7.ACTS14.ANTI_APOTHEOSIS_AND_HARDSHIP_REALISM" "SRC.SE7.ACTS.14.8-14.18-23"
    "Barnabas and Paul reject sacrifice as mortals, endure stoning, and warn of hardships while appointing elders"
    "When the Lystra crowd calls them Zeus and Hermes and brings bulls for sacrifice, Barnabas and Paul tear their clothes and rush into the crowd to stop them (14:11-14). After Paul is stoned and left for dead (14:19), they return through the cities telling disciples that entry into God's kingdom passes διὰ πολλῶν θλίψεων ('through many hardships', 14:22) and appointing elders in each church (14:23)."
    "safeguarding.leadership.acts14_anti_deification_and_hardship_realism",

  se7Reading "R.SE7.ACTS16.EXPLOITATION_EXPOSURE_AND_CIVIL_RIGHTS" "SRC.SE7.ACTS.16.16-40"
    "The owners' lost divination income drives the arrest, and Paul invokes Roman protection against beating without trial"
    "Acts 16:16 and 16:19 explicitly tie the owners' reaction to losing the income (ἐργασία) they made from the enslaved girl's divination, though before the magistrates they frame their charge as civic disorder (16:20-21). After being beaten and jailed, Paul refuses a secret release and points out that the magistrates beat uncondemned Roman citizens (ἀκατακρίτους, ἀνθρώπους Ῥωμαίους, 16:37) in public."
    "ethics.justice.acts16_anti_exploitation_and_civil_due_process" (isContested := true),
  se7Reading "R.SE7.ACTS16.HOUSEHOLD_BAPTISM_DEBATE" "SRC.SE7.ACTS.16.16-40"
    "The phrase 'you and your household' in 16:31-34 is read differently on who was baptized"
    "Paul and Silas promise σωθήσῃ σὺ καὶ ὁ οἶκός σου (16:31) and baptize the jailer and all who belonged to him (16:33), which some readers take to include all household members regardless of age. Other readers point out that Paul and Silas spoke the word of the Lord to everyone in the house (16:32) and that the jailer rejoiced with his whole household having believed in God (16:34)."
    "ecclesiology.baptism.acts16_31_household_vs_believer_scope" (isContested := true),
  se7Reading "R.SE7.ACTS16.NON_ABOLITIONIST_HORIZON_CRITIQUE" "SRC.SE7.ACTS.16.16-40"
    "Acts 16:16-24 reports the girl's exorcism but does not record her legal release from slavery"
    "Although the narrator notes that her owners used her fortune-telling for much profit (16:16, 19), once Paul casts out the spirit the narrative follows the owners dragging Paul and Silas before the magistrates (16:19-24). The text says nothing further about the girl's legal status or emancipation."
    "ethics.slavery.acts16_16_emancipation_silence_critique" (isContested := true),

  se7Reading "R.SE7.ACTS17.NONVIOLENT_COUNTER_IMPERIAL_KINGSHIP" "SRC.SE7.ACTS.17.1-10"
    "The accusers' charge of 'another king, Jesus' reflects tension between Messiah's rule and Caesar's decrees"
    "Paul argues for three Sabbaths from the Scriptures that the Messiah had to suffer and rise (17:2-3), persuading Jews, devout Greeks, and leading women (17:4). The crowd's charge before the politarchs that they act against Caesar's decrees by calling Jesus βασιλέα ἕτερον ('another king', 17:7) registers the political friction caused by proclaiming a crucified king."
    "ethics.politics.acts17_7_nonviolent_messianic_allegiance" (isContested := true),
  se7Reading "R.SE7.ACTS17.HOSTILE_CIVIC_SEDITION_DISTORTION" "SRC.SE7.ACTS.17.1-10"
    "The politarchs require only a security bond, showing the riot charge overstated the threat"
    "Market crowds hired by jealous opponents (17:5) drag Jason before the local magistrates (πολιτάρχας, a title corroborated by Thessalonian inscriptions) accusing Paul's group of upsetting the inhabited world (17:6). After hearing the charge, the politarchs simply take security (τὸ ἱκανόν) from Jason and the others and release them (17:9)."
    "history.law.acts17_6_politarchs_and_sedition_charge_falsity" (isContested := true),

  se7Reading "R.SE7.ACTS18.GALLIO_ANCHOR_AND_ARTISAN_PARTNERSHIP" "SRC.SE7.ACTS.18.1-17"
    "Claudius's edict, Aquila and Priscilla's shared trade, and Gallio's proconsulship anchor Acts in 51-52 CE"
    "Acts 18:2-3 connects Paul's tentmaking work (σκηνοποιοί) with Aquila and Priscilla to Claudius's edict expelling Jews from Rome (c. 49 CE, compare Suetonius, Claudius 25.4). Gallio's office as proconsul of Achaia (18:12), dated by the Delphi inscription (SIG3 801D) to 51-52 CE, anchors Paul's Corinthian stay while recording Gallio's refusal to judge intra-Jewish disputes over words, names, and law (18:14-15)."
    "history.chronology.acts18_12_gallio_delphi_anchor_51_52_ce" (isContested := true),
  se7Reading "R.SE7.ACTS18.GALLIO_INDIFFERENCE_TO_MOB_VIOLENCE" "SRC.SE7.ACTS.18.1-17"
    "Gallio refuses to intervene when bystanders beat Sosthenes in front of his tribunal"
    "Immediately after Gallio drives the accusers from the judgment seat (18:16), 'all' (πάντες; Western and Byzantine witnesses specify 'all the Greeks') seize synagogue leader Sosthenes and beat him before the tribunal, and the narrator adds that none of these things mattered to Gallio (18:17). The scene depicts Roman administrative indifference to street violence alongside refusal to hear religious charges."
    "ethics.law.acts18_17_gallio_indifference_to_mob_assault" (isContested := true),

  se7Reading "R.SE7.ACTS19.VOLUNTARY_OCCULT_RENUNCIATION_AND_DIALOGUE" "SRC.SE7.ACTS.19.1-20"
    "Daily discussion in Tyrannus's hall coincides with converts burning their own magical scrolls"
    "Paul holds daily discussions for two years in the lecture hall of Tyrannus (19:9-10; Codex Bezae adds 'from the fifth hour to the tenth'). After the sons of Sceva fail to use Jesus' name as an exorcism formula (19:13-16), believers who had practiced τὰ περίεργα ('magical arts') bring their own scrolls valued at 50,000 pieces of silver and burn them publicly (19:18-19)."
    "epistemology.ministry.acts19_public_hall_and_voluntary_magic_break" (isContested := true),
  se7Reading "R.SE7.ACTS19.INITIATION_SEQUENCE_AND_BOOK_BURNING_GUARD" "SRC.SE7.ACTS.19.1-20"
    "Acts 19:1-7 raises questions on baptism and the Spirit, and 19:19 describes self-disposal of private scrolls"
    "Twelve disciples who knew only John's baptism are baptized in Jesus' name and receive the Holy Spirit when Paul lays hands on them (19:1-6), feeding long-standing debate over whether Spirit reception accompanies or follows water baptism. In 19:19 the subject of κατέκαιον ('kept burning') is strictly the former practitioners destroying their own books, not officials seizing others' property."
    "safeguarding.liberty.acts19_19_anti_censorship_and_initiation_debate" (isContested := true),

  se7Reading "R.SE7.ACTS19.ECONOMIC_RIOT_AND_RULE_OF_LAW_CLERK" "SRC.SE7.ACTS.19.23-41"
    "Demetrius appeals first to shrine income, and the town clerk directs disputes to lawful courts"
    "Demetrius opens his speech to the silversmiths by reminding them ἐκ ταύτης τῆς ἐργασίας ἡ εὐπορία ἡμῖν ἐστιν ('from this trade comes our livelihood', 19:25) before warning of danger to Artemis's temple (19:27). The Ephesian town clerk calms the theater by noting that Gaius and Aristarchus are neither temple-robbers (ἱεροσύλους) nor blasphemers of the goddess (19:37), and directs complaints to proconsular courts and the regular assembly (τῇ ἐννόμῳ ἐκκλησίᾳ, 19:38-39)."
    "ethics.law.acts19_37_economic_motive_and_civic_due_process",

  se7Reading "R.SE7.ACTS21.TEMPLE_BOUNDARY_RUMOR_AND_CIVIC_ORDER" "SRC.SE7.ACTS.21.27-40"
    "An unfounded assumption about Trophimus sparks a riot halted by the Roman tribune"
    "The narrator explicitly notes that Asian Jews assumed Paul had brought Trophimus the Ephesian into the temple merely because they had seen him with Paul in the city (21:29; compare the Greek balustrade warning inscription OGIS 598). After Roman soldiers stop the beating, Paul identifies himself in Greek as a citizen of Tarsus (21:39) and then addresses the crowd in Aramaic/Hebrew (21:40)."
    "history.law.acts21_28_temple_inscription_and_rumor_mob_restraint",

  se7Reading "R.SE7.ACTS22.STATUTORY_PROTECTION_AGAINST_TORTURE" "SRC.SE7.ACTS.22.1-29"
    "Paul cites his Roman citizenship by birth to halt interrogative scourging without trial"
    "When stretched out for leather straps, Paul asks the centurion εἰ ἄνθρωπον Ῥωμαῖον καὶ ἀκατάκριτον ἔξεστιν ὑμῖν μαστίζειν; ('is it lawful for you to scourge a Roman citizen who is uncondemned?', 22:25), citing protection under Roman law. Told that the tribune bought citizenship for a large sum, Paul replies ἐγὼ δὲ καὶ γεγέννημαι ('but I was even born one', 22:28), stopping the examination."
    "ethics.human_rights.acts22_25_statutory_bar_against_torture",

  se7Reading "R.SE7.ACTS23.PRINCIPLED_RESURRECTION_CONTINUITY" "SRC.SE7.ACTS.23.1-11"
    "Paul cites Exodus 22:28 when corrected and links his trial to Israel's resurrection hope"
    "After protesting that ordering him struck breaks the law (παρανομῶν, 23:3), Paul accepts correction on learning Ananias is high priest by citing Exodus 22:28 (23:5). He then declares περὶ ἐλπίδος καὶ ἀναστάσεως νεκρῶν [ἐγὼ] κρίνομαι (23:6), identifying with the Pharisees' hope in the resurrection, followed by the Lord's night vision reassuring him that he will testify in Rome (23:11)."
    "theology.resurrection.acts23_6_pharisee_continuity_and_self_correction" (isContested := true),
  se7Reading "R.SE7.ACTS23.TACTICAL_RHETORICAL_POLARIZATION" "SRC.SE7.ACTS.23.1-11"
    "Paul's cry about resurrection can be read as a deliberate tactic to divide the Sanhedrin"
    "The narrator introduces Paul's declaration with γνοὺς δὲ ὁ Παῦλος ὅτι τὸ ἓν μέρος ἐστὶν Σαδδουκαίων τὸ δὲ ἕτερον Φαρισαίων ('knowing that one part was Sadducees and the other Pharisees', 23:6), and the resulting uproar forces the tribune to pull Paul to safety (23:7-10). Some readers view this as a calculated tactical maneuver rather than a full statement of the charges (compare Paul's own later words in 24:21)."
    "ethics.rhetoric.acts23_6_tactical_court_polarization_tension" (isContested := true),

  se7Reading "R.SE7.ACTS25.LAWFUL_APPEAL_AGAINST_VENUE_AMBUSH" "SRC.SE7.ACTS.25.6-12"
    "Paul accepts capital liability if proven guilty but appeals to Caesar against a Jerusalem transfer"
    "Denying any offense against Jewish law, the temple, or Caesar (25:8), Paul states that if he has done anything worthy of death he does not seek to escape dying (οὐ παραιτοῦμαι τὸ ἀποθανεῖν, 25:11). Because the accusers sought to ambush him on the road to Jerusalem (25:3), he invokes Caesar's jurisdiction (Καίσαρα ἐπικαλοῦμαι, 25:11), which Festus grants after consulting his council (25:12)."
    "ethics.law.acts25_11_lawful_appellate_due_process" (isContested := true),
  se7Reading "R.SE7.ACTS25.APPEAL_TO_NERO_POLITICAL_TENSION" "SRC.SE7.ACTS.25.6-12"
    "Appealing to Caesar's court stands in historical tension with Nero's later persecution"
    "In 25:10-12 Paul treats Caesar's tribunal as a lawful forum against local hostility, matching Luke's repeated portrayal of Roman officials finding no capital charge against him (18:14; 23:29; 25:25; 26:31). Historically, the Caesar of c. 59-60 CE was Nero, whose later violent crackdown in Rome (Tacitus, Annals 15.44) highlights the gap between ideal imperial procedure and actual rule."
    "history.politics.acts25_11_imperial_court_apologetic_tension" (isContested := true),

  se7Reading "R.SE7.ACTS27.PROVIDENCE_AND_HUMAN_AGENCY_CONCURRENCE" "SRC.SE7.ACTS.27.21-44"
    "Paul pairs the promise that all will survive with the condition that the sailors stay aboard"
    "After declaring ἀποβολὴ γὰρ ψυχῆς οὐδεμία ἔσται ἐξ ὑμῶν ('there will be no loss of life among you', 27:22), Paul warns the centurion and soldiers when sailors try to flee in the lifeboat: ἐὰν μὴ οὗτοι μείνωσιν ἐν τῷ πλοίῳ, ὑμεῖς σωθῆναι οὐ δύνασθε ('unless these stay in the ship, you cannot be saved', 27:31). The soldiers cut the boat loose, Paul urges everyone to eat, the centurion stops the soldiers from killing the prisoners, and all reach land safely (27:42-44)."
    "theology.providence.acts27_31_divine_promise_human_agency_concurrence" (isContested := true),
  se7Reading "R.SE7.ACTS27.ORDINARY_THANKSGIVING_VS_EUCHARIST" "SRC.SE7.ACTS.27.21-44"
    "Breaking bread before the ship's company is read either as ordinary meal blessing or eucharistic echo"
    "Acts 27:35 uses the sequence λαβὼν ἄρτον εὐχαρίστησεν τῷ θεῷ ... καὶ κλάσας ἤρξατο ἐσθίειν, which closely resembles the wording of Luke 22:19. Most readers treat it as a normal Jewish table blessing offered before starving non-Christian sailors, soldiers, and prisoners so they will eat for strength (27:34), while some note deliberate verbal resonance with the Last Supper."
    "liturgy.acts27_35_ordinary_table_blessing_vs_eucharist" (isContested := true),

  se7Reading "R.SE7.ACTS28.INTRA_JEWISH_LAMENT_AND_UNHINDERED_MISSION" "SRC.SE7.ACTS.28.17-31"
    "Divided response among Roman Jews leads into two years welcoming all visitors without hindrance"
    "After Paul argues from Moses and the Prophets, some Roman Jews are convinced while others disbelieve (28:24). Paul quotes LXX Isaiah 6:9-10 and declares that God's salvation has been sent to the Gentiles (28:26-28), yet the book closes with Paul welcoming everyone who came to him (πάντας, 28:30) and teaching with all openness ἀκωλύτως ('unhindered', 28:31)."
    "missiology.acts28_31_open_ended_unhindered_hospitality" (isContested := true),
  se7Reading "R.SE7.ACTS28.ANTI_SUPERSESSIONIST_SAFEGUARD" "SRC.SE7.ACTS.28.17-31"
    "Acts 28:24 and 28:30 weigh against reading 28:28 as a final rejection of all Jews"
    "The immediate context notes that some Roman Jews were persuaded (οἱ μὲν ἐπείθοντο, 28:24) and that Paul subsequently welcomed all who came to him (πάντας, 28:30) without excluding Jews. Read alongside Paul's own repeated return to synagogues earlier in Acts and his argument in Romans 11:1-2, 26-29, 28:28 announces Gentile inclusion without declaring God's permanent rejection of Israel."
    "safeguarding.hermeneutics.acts28_28_anti_supersessionist_guard" (isContested := true)
]

/-- Every source ID in `se7JohnActsSources` is non-empty and unique. -/
theorem se7JohnActsSources_valid : sourceIdsValid se7JohnActsSources = true := by decide

/-- Every reading in `se7JohnActsReadings` has a unique non-empty ID and
resolves to a source in `se7JohnActsSources`. -/
theorem se7JohnActsReadings_valid :
    readingsValid se7JohnActsSources se7JohnActsReadings = true := by decide

/-- `se7JohnActsSources` contains at least 50 primary John and Acts anchors. -/
theorem se7JohnActsSources_count : 50 ≤ se7JohnActsSources.length := by decide

end DDF.Sources
