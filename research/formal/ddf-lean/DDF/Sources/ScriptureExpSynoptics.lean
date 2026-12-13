import DDF.Sources.Schema

/-!
# Synoptic Gospels Expanded Primary Source Anchors (Matthew, Mark, Luke)

Standalone, original-language (NA28 / SBLGNT Greek) expanded primary source
registry and multi-sided interpretive reading bridges for the Synoptic Gospels.
All 52 primary anchors (19 Matthew, 16 Mark, 17 Luke) use the `SRC.SE6.*`
prefix and all interpretive readings use the `R.SE6.*` prefix, remaining
strictly disjoint from `ScriptureGospelsActs.lean` and
`ScriptureSynopticsExtended.lean`.

Greek excerpts follow Nestle-Aland, Novum Testamentum Graece, 28th ed. (NA28)
and the SBL Greek New Testament (SBLGNT). An ellipsis (`…`) marks omitted
clauses within a pericope, and square brackets retain NA28 textual uncertainty.
Transliteration marks long vowels (`ē`, `ō`), writes iota subscript as `i`,
marks rough breathing with `h`, and omits pitch accents.

Manuscript witnesses follow Gregory-Aland sigla (`P1`, `P4`, `P45`, `P75`,
Sinaiticus `01`, Alexandrinus `02`, Vaticanus `03`, Ephraemi `04`, Bezae `05`,
Washingtonianus `032`) and respect documented codex lacunae (including
Alexandrinus missing Matthew 1:1-25:6, Bezae missing Matthew 1:1-20 and
6:20-9:2, and P75 missing Luke 4:3-33 and 17:16-18).

Passages with competing grammatical, contextual, or textual readings carry
multiple `ReadingOption` entries marked `isContested := true`, keeping the
attested Greek text distinct from downstream interpretive choices.
-/

namespace DDF.Sources

namespace InternalScriptureExpSynoptics

def synopticAnchor (id bookName verses subject originalText transliteration : String)
    (keyTerms : List LexicalTerm) (witnesses : List TextualWitness)
    (genre addresseeScope : String) : SourceRecord :=
  let passage := s!"{bookName} {verses}"
  { id, title := s!"{passage} ({subject})"
    payload := .scripture {
      testament := "New Testament", bookName, passage, language := .greek
      originalText, transliteration, keyTerms, witnesses, genre, addresseeScope } }

def synopticReading (readingId sourceId label originalBasis formalParameterTag : String)
    (isContested : Bool := false) : ReadingOption :=
  { readingId, sourceId, label, originalBasis, formalParameterTag, isContested }

end InternalScriptureExpSynoptics
open InternalScriptureExpSynoptics

/-- Fifty-two Greek passages across Matthew (19), Mark (16), and Luke (17) with
their attested wording, lexical forms, manuscript witnesses, and immediate
addressees, disjoint from prior Synoptic registries. -/
def se6SynopticsSources : List SourceRecord := [
    synopticAnchor "SRC.SE6.MATT.5.3-16" "Matthew" "5:3-16" "Beatitudes, salt and light"
      "Μακάριοι οἱ πτωχοὶ τῷ πνεύματι, ὅτι αὐτῶν ἐστιν ἡ βασιλεία τῶν οὐρανῶν. \
       μακάριοι οἱ πενθοῦντες, ὅτι αὐτοὶ παρακληθήσονται. \
       μακάριοι οἱ πραεῖς, ὅτι αὐτοὶ κληρονομήσουσι τὴν γῆν. \
       μακάριοι οἱ πεινῶντες καὶ διψῶντες τὴν δικαιοσύνην, ὅτι αὐτοὶ χορτασθήσονται. \
       μακάριοι οἱ ἐλεήμονες, ὅτι αὐτοὶ ἐλεηθήσονται. \
       μακάριοι οἱ καθαροὶ τῇ καρδίᾳ, ὅτι αὐτοὶ τὸν θεὸν ὄψονται. \
       μακάριοι οἱ εἰρηνοποιοί, ὅτι αὐτοὶ υἱοὶ θεοῦ κληθήσονται. \
       μακάριοι οἱ δεδιωγμένοι ἕνεκεν δικαιοσύνης, ὅτι αὐτῶν ἐστιν ἡ βασιλεία τῶν οὐρανῶν. \
       μακάριοί ἐστε ὅταν ὀνειδίσωσιν ὑμᾶς καὶ διώξωσιν καὶ εἴπωσιν πᾶν πονηρὸν καθʼ ὑμῶν ψευδόμενοι ἕνεκεν ἐμοῦ. \
       χαίρετε καὶ ἀγαλλιᾶσθε, ὅτι ὁ μισθὸς ὑμῶν πολὺς ἐν τοῖς οὐρανοῖς· οὕτως γὰρ ἐδίωξαν τοὺς προφήτας τοὺς πρὸ ὑμῶν. \
       Ὑμεῖς ἐστε τὸ ἅλας τῆς γῆς· ἐὰν δὲ τὸ ἅλας μωρανθῇ, ἐν τίνι ἁλισθήσεται; εἰς οὐδὲν ἰσχύει ἔτι εἰ μὴ βληθὲν ἔξω καταπατεῖσθαι ὑπὸ τῶν ἀνθρώπων. \
       Ὑμεῖς ἐστε τὸ φῶς τοῦ κόσμου. οὐ δύναται πόλις κρυβῆναι ἐπάνω ὄρους κειμένη· \
       οὐδὲ καίουσιν λύχνον καὶ τιθέασιν αὐτὸν ὑπὸ τὸν μόδιον ἀλλʼ ἐπὶ τὴν λυχνίαν, καὶ λάμπει πᾶσιν τοῖς ἐν τῇ οἰκίᾳ. \
       οὕτως λαμψάτω τὸ φῶς ὑμῶν ἔμπροσθεν τῶν ἀνθρώπων, ὅπως ἴδωσιν ὑμῶν τὰ καλὰ ἔργα καὶ δοξάσωσιν τὸν πατέρα ὑμῶν τὸν ἐν τοῖς οὐρανοῖς."
      "makarioi hoi ptōchoi tōi pneumati, hoti autōn estin hē basileia tōn ouranōn. makarioi hoi penthountes, hoti autoi paraklēthēsontai. makarioi hoi praeis, hoti autoi klēronomēsousi tēn gēn. makarioi hoi peinōntes kai dipsōntes tēn dikaiosynēn, hoti autoi chortasthēsontai. makarioi hoi eleēmones, hoti autoi eleēthēsontai. makarioi hoi katharoi tēi kardiai, hoti autoi ton theon opsontai. makarioi hoi eirēnopoioi, hoti autoi hyioi theou klēthēsontai. makarioi hoi dediōgmenoi heneken dikaiosynēs, hoti autōn estin hē basileia tōn ouranōn. makarioi este hotan oneidisōsin hymas kai diōxōsin kai eipōsin pan ponēron kathʼ hymōn pseudomenoi heneken emou. chairete kai agalliasthe, hoti ho misthos hymōn polys en tois ouranois· houtōs gar ediōxan tous prophētas tous pro hymōn. hymeis este to halas tēs gēs· ean de to halas mōranthēi, en tini halisthēsetai; eis ouden ischyei eti ei mē blēthen exō katapateisthai hypo tōn anthrōpōn. hymeis este to phōs tou kosmou. ou dynatai polis krybēnai epanō orous keimenē· oude kaiousin lychnon kai titheasin auton hypo ton modion allʼ epi tēn lychnian, kai lampei pasin tois en tēi oikiai. houtōs lampsatō to phōs hymōn emprosthen tōn anthrōpōn, hopōs idōsin hymōn ta kala erga kai doxasōsin ton patera hymōn ton en tois ouranois."
      [⟨"λάμπω", "lampō", "λαμψάτω is an aorist active imperative, third singular, with τὸ φῶς as subject in v. 16.", ["shine"]⟩]
      [⟨"Michael W. Holmes, The Greek New Testament: SBL Edition (SBLGNT, 2010), CC BY 4.0",
          "SBLGNT running text of Matthew 5:3-16 with apparatus sigla omitted.",
          "Text of the named edition."⟩]
      "Teaching discourse"
      "Jesus teaches his disciples on the mountain in the hearing of the crowds.",

    synopticAnchor "SRC.SE6.MATT.7.24-27" "Matthew" "7:24-27" "Two hearers and their houses"
      "Πᾶς οὖν ὅστις ἀκούει μου τοὺς λόγους τούτους καὶ ποιεῖ αὐτούς, ὁμοιωθήσεται ἀνδρὶ φρονίμῳ, ὅστις ᾠκοδόμησεν αὐτοῦ τὴν οἰκίαν ἐπὶ τὴν πέτραν. \
       καὶ κατέβη ἡ βροχὴ καὶ ἦλθον οἱ ποταμοὶ καὶ ἔπνευσαν οἱ ἄνεμοι καὶ προσέπεσαν τῇ οἰκίᾳ ἐκείνῃ, καὶ οὐκ ἔπεσεν, τεθεμελίωτο γὰρ ἐπὶ τὴν πέτραν. \
       καὶ πᾶς ὁ ἀκούων μου τοὺς λόγους τούτους καὶ μὴ ποιῶν αὐτοὺς ὁμοιωθήσεται ἀνδρὶ μωρῷ, ὅστις ᾠκοδόμησεν αὐτοῦ τὴν οἰκίαν ἐπὶ τὴν ἄμμον. \
       καὶ κατέβη ἡ βροχὴ καὶ ἦλθον οἱ ποταμοὶ καὶ ἔπνευσαν οἱ ἄνεμοι καὶ προσέκοψαν τῇ οἰκίᾳ ἐκείνῃ, καὶ ἔπεσεν, καὶ ἦν ἡ πτῶσις αὐτῆς μεγάλη."
      "pas oun hostis akouei mou tous logous toutous kai poiei autous, homoiōthēsetai andri phronimōi, hostis ōikodomēsen autou tēn oikian epi tēn petran. kai katebē hē brochē kai ēlthon hoi potamoi kai epneusan hoi anemoi kai prosepesan tēi oikiai ekeinēi, kai ouk epesen, tethemeliōto gar epi tēn petran. kai pas ho akouōn mou tous logous toutous kai mē poiōn autous homoiōthēsetai andri mōrōi, hostis ōikodomēsen autou tēn oikian epi tēn ammon. kai katebē hē brochē kai ēlthon hoi potamoi kai epneusan hoi anemoi kai prosekopsan tēi oikiai ekeinēi, kai epesen, kai ēn hē ptōsis autēs megalē."
      [⟨"ποιέω", "poieō", "Present indicative ποιεῖ in parallel affirmative and negated clauses.", ["do"]⟩]
      [⟨"Michael W. Holmes, The Greek New Testament: SBL Edition (SBLGNT, 2010), CC BY 4.0",
          "SBLGNT running text of Matthew 7:24-27 with apparatus sigla omitted.",
          "Text of the named edition."⟩]
      "Teaching discourse"
      "At the close of the discourse Jesus compares hearers who act on his words with hearers who leave them undone.",

  -- =========================================================================
  -- 1. Gospel of Matthew (17 anchors)
  -- =========================================================================

  synopticAnchor "SRC.SE6.MATT.1.1-17" "Matthew" "1:1-17"
    "Genealogy from Abraham and David naming five women"
    "Βίβλος γενέσεως Ἰησοῦ Χριστοῦ υἱοῦ Δαυὶδ υἱοῦ Ἀβραάμ … ἐκ τῆς Θαμάρ … ἐκ τῆς Ῥαχάβ … ἐκ τῆς Ῥούθ … ἐκ τῆς τοῦ Οὐρίου … Ἰακὼβ δὲ ἐγέννησεν τὸν Ἰωσὴφ τὸν ἄνδρα Μαρίας, ἐξ ἧς ἐγεννήθη Ἰησοῦς ὁ λεγόμενος Χριστός."
    "Biblos geneseōs Iēsou Christou huiou Dauid huiou Abraam … ek tēs Thamar … ek tēs Rhachab … ek tēs Rhouth … ek tēs tou Ouriou … Iakōb de egennēsen ton Iōsēph ton andra Marias, ex hēs egennēthē Iēsous ho legomenos Christos."
    [⟨"γένεσις", "genesis",
      "γενέσεως, genitive feminine singular. Matches the opening phrase of LXX Genesis 2:4 and 5:1.",
      ["origin", "genealogy", "genesis"]⟩,
     ⟨"γεννάω", "gennaō",
      "ἐγέννησεν (aorist active indicative, third singular) repeats through the male ancestors before shifting to passive ἐγεννήθη with feminine relative ἐξ ἧς for Mary alone.",
      ["beget", "father", "be born of"]⟩,
     ⟨"ἀνήρ", "anēr",
      "ἄνδρα, accusative masculine singular. Identifies Joseph as Mary's husband in 1:16 where the active paternal verb stops.",
      ["husband", "man"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03)",
      "Both fourth-century uncials preserve all five women (Tamar, Rahab, Ruth, Uriah's wife, Mary) and the passive syntax ἐξ ἧς ἐγεννήθη in 1:16; Alexandrinus (02) and Bezae (05) are lacunose here.",
      "High stability for the passive birth clause and female names."⟩,
     ⟨"P1 (third century)",
      "Fragmentary papyrus preserving Matthew 1:1-9, 12, 14-20, confirming the Alexandrian royal spellings (Ἀσάφ, Ἀμώς) and the passive wording at 1:16.",
      "Earliest papyrus support for the Matthean genealogy."⟩]
    "Opening genealogy arranged in three fourteen-generation sets"
    "The narrator traces Jesus' lineage from Abraham and David to Mary and Joseph for the Gospel's readers.",

  synopticAnchor "SRC.SE6.MATT.2.13-18" "Matthew" "2:13-18"
    "Flight to Egypt and killing of Bethlehem's boys"
    "παράλαβε τὸ παιδίον καὶ τὴν μητέρα αὐτοῦ καὶ φεῦγε εἰς Αἴγυπτον … Ἐξ Αἰγύπτου ἐκάλεσα τὸν υἱόν μου … ἀποστείλας ἀνεῖλεν πάντας τοὺς παῖδας τοὺς ἐν Βηθλέεμ … Ῥαχὴλ κλαίουσα τὰ τέκνα αὐτῆς, καὶ οὐκ ἤθελεν παρακληθῆναι, ὅτι οὐκ εἰσίν."
    "paralabe to paidion kai tēn mētera autou kai pheuge eis Aigypton … Ex Aigyptou ekalesa ton huion mou … aposteilas aneilen pantas tous paidas tous en Bēthleem … Rhachēl klaiousa ta tekna autēs, kai ouk ēthelen paraklēthēnai, hoti ouk eisin."
    [⟨"ἀναιρέω", "anaireō",
      "ἀνεῖλεν, aorist active indicative, third singular. Reports Herod's order to kill all boys in Bethlehem two years old and under.",
      ["kill", "slaughter", "do away with"]⟩,
     ⟨"κλαίω", "klaiō",
      "κλαίουσα, present active participle, nominative feminine singular. Quoted from Jeremiah 31:15 of Rachel weeping for her children.",
      ["weep", "lament", "mourn"]⟩,
     ⟨"παρακαλέω", "parakaleō",
      "παρακληθῆναι, aorist passive infinitive governed by οὐκ ἤθελεν. States that Rachel refused to be comforted because her children are no more.",
      ["console", "comfort"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03)",
      "Preserves the Hosea 11:1 and Jeremiah 31:15 citations and reads κλαυθμὸς καὶ ὀδυρμὸς πολύς in 2:18 without the longer addition θρῆνος καί.",
      "Core narrative and unconsoled lament are firmly attested."⟩,
     ⟨"Codex Bezae (05)",
      "Extant across 2:13-18; expands 2:18 with θρῆνος καὶ κλαυθμὸς καὶ ὀδυρμὸς πολύς (aligning more fully with LXX Jeremiah 38:15) while retaining the full flight and killing account.",
      "Minor citation expansion; narrative sequence identical."⟩]
    "Infancy flight narrative with prophetic citations"
    "An angel warns Joseph in a dream to flee with the child and his mother. The narrator links the flight and Herod's slaughter in Bethlehem to words from Hosea 11:1 and Jeremiah 31:15.",

  synopticAnchor "SRC.SE6.MATT.6.1-8.19-34" "Matthew" "6:1-8, 19-34"
    "Giving and praying in secret; serving God or Mammon"
    "Προσέχετε [δὲ] τὴν δικαιοσύνην ὑμῶν μὴ ποιεῖν ἔμπροσθεν τῶν ἀνθρώπων πρὸς τὸ θεαθῆναι αὐτοῖς … μὴ γνώτω ἡ ἀριστερά σου τί ποιεῖ ἡ δεξιά σου … οὐ δύνασθε θεῷ δουλεύειν καὶ μαμωνᾷ … ζητεῖτε δὲ πρῶτον τὴν βασιλείαν [τοῦ θεοῦ] καὶ τὴν δικαιοσύνην αὐτοῦ"
    "Prosechete [de] tēn dikaiosynēn hymōn mē poiein emprosthen tōn anthrōpōn pros to theathēnai autois … mē gnōtō hē aristera sou ti poiei hē dexia sou … ou dynasthe theōi douleuein kai mamōnai … zēteite de prōton tēn basileian [tou theou] kai tēn dikaiosynēn autou"
    [⟨"δικαιοσύνη", "dikaiosynē",
      "δικαιοσύνην, accusative feminine singular in 6:1 and 6:33. Heading term in 6:1 introducing almsgiving, prayer, and fasting, and paired with the kingdom in 6:33.",
      ["righteousness", "justice", "charitable practice"]⟩,
     ⟨"θεάομαι", "theaomai",
      "θεαθῆναι, aorist passive infinitive after πρὸς τό. Marks the purpose of acting before people in order to be seen by them.",
      ["be observed", "be viewed as a spectacle"]⟩,
     ⟨"μαμωνᾶς", "mamōnas",
      "μαμωνᾷ, dative masculine singular (Aramaic loanword). Paired with God as a second master whom one cannot serve (δουλεύειν) at the same time.",
      ["wealth", "money", "Mammon"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03)",
      "Reads δικαιοσύνην in 6:1 (01, 03, 05) against the later reading ἐλεημοσύνην ('almsgiving', Byzantine majority), and brackets τοῦ θεοῦ in 6:33 where 01 omits the genitive.",
      "The warning against being seen and the contrast between God and Mammon are stable."⟩,
     ⟨"Codex Bezae (05)",
      "Extant through 6:19 (lacunose from 6:20 to 9:2), confirming δικαιοσύνην in 6:1 and the secrecy instructions for charity and prayer.",
      "Confirms early Western agreement on 6:1-8."⟩]
    "Teaching on devotion and possessions in the Sermon on the Mount"
    "Jesus addresses his disciples with crowds listening (5:1; 7:28) on charity, prayer, treasures, serving Mammon, and anxiety over food and clothing.",

  synopticAnchor "SRC.SE6.MATT.8.5-13" "Matthew" "8:5-13"
    "The centurion's trust and diners from east and west"
    "Κύριε, οὐκ εἰμὶ ἱκανὸς ἵνα μου ὑπὸ τὴν στέγην εἰσέλθῃς, ἀλλὰ μόνον εἰπὲ λόγῳ, καὶ ἰαθήσεται ὁ παῖς μου … παρ’ οὐδενὶ τοσαύτην πίστιν ἐν τῷ Ἰσραὴλ εὗρον … πολλοὶ ἀπὸ ἀνατολῶν καὶ δυσμῶν ἥξουσιν καὶ ἀνακλιθήσονται μετὰ Ἀβραὰμ καὶ Ἰσαὰκ καὶ Ἰακὼβ ἐν τῇ βασιλείᾳ τῶν οὐρανῶν"
    "Kyrie, ouk eimi hikanos hina mou hypo tēn stegēn eiselthēis, alla monon eipe logōi, kai iathēsetai ho pais mou … par’ oudeni tosautēn pistin en tōi Israēl heuron … polloi apo anatolōn kai dysmōn hēxousin kai anaklithēsontai meta Abraam kai Isaak kai Iakōb en tēi basileiai tōn ouranōn"
    [⟨"ἑκατόνταρχος", "hekatontarchos",
      "Nominative masculine singular in 8:5. Military officer over roughly a hundred soldiers who addresses Jesus as Κύριε.",
      ["centurion", "military officer"]⟩,
     ⟨"πίστις", "pistis",
      "πίστιν, accusative feminine singular. Commended after the officer asks Jesus to heal his servant (παῖς) by a spoken word alone.",
      ["faith", "trust", "confidence"]⟩,
     ⟨"ἀνακλίνω", "anaklinō",
      "ἀνακλιθήσονται, future passive indicative, third plural. Describes many coming from east and west to recline at table with Abraham, Isaac, and Jacob in the kingdom of heaven.",
      ["recline at table", "share a banquet"]⟩]
    [⟨"NA28 / SBLGNT (Vaticanus 03, Sinaiticus 01)",
      "Vaticanus (03) and Washingtonianus (032) read παρ’ οὐδενὶ τοσαύτην πίστιν ἐν τῷ Ἰσραὴλ εὗρον in 8:10, while 01 reads οὐδὲ ἐν τῷ Ἰσραὴλ τοσαύτην πίστιν εὗρον; both convey the same commendation.",
      "High stability across Alexandrian witnesses; 02 and 05 are lacunose here."⟩,
     ⟨"Codex Ephraemi (04) / Washingtonianus (032)",
      "Corroborate the centurion's distance-healing dialogue and the east-and-west banquet declaration in 8:11-12.",
      "Consistent textual attestation of the passage."⟩]
    "Healing narrative at a distance with a banquet saying"
    "In Capernaum, a centurion appeals to Jesus for his paralyzed servant. Jesus turns to those following him and contrasts the officer's trust with what he has found in Israel.",

  synopticAnchor "SRC.SE6.MATT.9.9-13" "Matthew" "9:9-13"
    "Calling Matthew, dining with tax collectors, and Hosea 6:6"
    "Διὰ τί μετὰ τῶν τελωνῶν καὶ ἁμαρτωλῶν ἐσθίει ὁ διδάσκαλος ὑμῶν; … Οὐ χρείαν ἔχουσιν οἱ ἰσχύοντες ἰατροῦ ἀλλ’ οἱ κακῶς ἔχοντες. πορευθέντες δὲ μάθετε τί ἐστιν· ἔλεος θέλω καὶ οὐ θυσίαν· οὐ γὰρ ἦλθον καλέσαι δικαίους ἀλλὰ ἁμαρτωλούς."
    "Dia ti meta tōn telōnōn kai hamartōlōn esthiei ho didaskalos hymōn? … Ou chreian echousin hoi ischyontes iatrou all’ hoi kakōs echontes. poreuthentes de mathete ti estin, eleos thelō kai ou thysian; ou gar ēlthon kalesai dikaious alla hamartōlous."
    [⟨"τελώνης", "telōnēs",
      "τελωνῶν, genitive masculine plural. Local toll collectors paired here with 'sinners' (ἁμαρτωλῶν) in the Pharisees' complaint.",
      ["tax collector", "toll agent"]⟩,
     ⟨"ἔλεος", "eleos",
      "Accusative neuter singular quoting LXX Hosea 6:6 (Hebrew ḥesed). Placed before θυσίαν ('sacrifice') in Jesus' reply to the Pharisees.",
      ["mercy", "steadfast compassion"]⟩,
     ⟨"ἰατρός", "iatros",
      "ἰατροῦ, genitive masculine singular. Used in a proverb comparing the sick needing a doctor with those Jesus came to call.",
      ["physician", "healer"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03)",
      "Closes 9:13 at ἀλλὰ ἁμαρτωλούς (01, 03, 05, 032), omitting the later addition εἰς μετάνοιαν ('to repentance') drawn from Luke 5:32.",
      "Shorter ending and Hosea 6:6 citation firmly attested."⟩,
     ⟨"Codex Bezae (05)",
      "Resumes at Matthew 9:2 and confirms both the Hosea 6:6 quotation and the shorter ending of 9:13.",
      "Alexandrian and Western agreement."⟩]
    "Call narrative and table dispute citing Hosea"
    "Pharisees question Jesus' disciples about his dining with tax collectors and sinners in the house; Jesus overhears and answers the Pharisees directly.",

  synopticAnchor "SRC.SE6.MATT.10.34-39" "Matthew" "10:34-39"
    "Not peace, but a sword; household division and taking up the cross"
    "Μὴ νομίσητε ὅτι ἦλθον βαλεῖν εἰρήνην ἐπὶ τὴν γῆν· οὐκ ἦλθον βαλεῖν εἰρήνην ἀλλὰ μάχαιραν. ἦλθον γὰρ διχάσαι ἄνθρωπον κατὰ τοῦ πατρὸς αὐτοῦ … καὶ ὃς οὐ λαμβάνει τὸν σταυρὸν αὐτοῦ καὶ ἀκολουθεῖ ὀπίσω μου, οὐκ ἔστιν μου ἄξιος."
    "Mē nomisēte hoti ēlthon balein eirēnēn epi tēn gēn; ouk ēlthon balein eirēnēn alla machairan. ēlthon gar dichasai anthrōpon kata tou patros autou … kai hos ou lambanei ton stauron autou kai akolouthei opisō mou, ouk estin mou axios."
    [⟨"μάχαιρα", "machaira",
      "μάχαιραν, accusative feminine singular. Short sword or dagger in 10:34, followed in 10:35 by γάρ ('for') and διχάσαι (compare Luke 12:51 διαμερισμόν).",
      ["sword", "dagger", "sharp division"]⟩,
     ⟨"διχάζω", "dichazō",
      "διχάσαι, aorist active infinitive (New Testament hapax legomenon). Introduces the household division lines drawn from Micah 7:6.",
      ["split in two", "set at variance", "divide"]⟩,
     ⟨"σταυρός", "stauros",
      "σταυρόν, accusative masculine singular. Roman execution stake named in 10:38 as the object of λαμβάνει ('takes up') in following Jesus.",
      ["cross", "execution stake"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03)",
      "Unanimously attests ἀλλὰ μάχαιραν (10:34), διχάσαι with the Micah 7:6 household lines (10:35-36), and taking up the cross (10:38).",
      "Completely stable; no ancient scribal alteration of μάχαιραν."⟩,
     ⟨"Codex Bezae (05) / Washingtonianus (032)",
      "Preserve the full discourse sequence, confirming μάχαιραν across Alexandrian and Western witnesses.",
      "High manuscript stability."⟩]
    "Mission discourse warnings on division and discipleship"
    "Jesus instructs the twelve apostles (10:1, 5) on family conflict and loss of life that will accompany following him.",

  synopticAnchor "SRC.SE6.MATT.11.2-19" "Matthew" "11:2-19"
    "John's question from prison and Wisdom vindicated by deeds"
    "Σὺ εἶ ὁ ἐρχόμενος ἢ ἕτερον προσδοκῶμεν; … καὶ μακάριός ἐστιν ὃς ἐὰν μὴ σκανδαλισθῇ ἐν ἐμοί … καὶ ἐδικαιώθη ἡ σοφία ἀπὸ τῶν ἔργων αὐτῆς."
    "Sy ei ho erchomenos ē heteron prosdokōmen? … kai makarios estin hos ean mē skandalisthēi en emoi … kai edikaiōthē hē sophia apo tōn ergōn autēs."
    [⟨"προσδοκάω", "prosdokaō",
      "προσδοκῶμεν, present active subjunctive or indicative, first plural. Asks whether John and his followers should wait for someone else.",
      ["wait for", "expect", "look for"]⟩,
     ⟨"σκανδαλίζω", "skandalizō",
      "σκανδαλισθῇ, aorist passive subjunctive, third singular. Used in 11:6 to pronounce blessed anyone who does not stumble over Jesus.",
      ["stumble", "take offense", "fall away"]⟩,
     ⟨"δικαιόω", "dikaioō",
      "ἐδικαιώθη, aorist passive indicative, third singular. Summary aorist declaring Wisdom vindicated by her deeds (ἔργων).",
      ["vindicate", "prove right", "justify"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03*)",
      "Reads ἀπὸ τῶν ἔργων αὐτῆς ('by her deeds', 01, 03*, 032) in 11:19 against τέκνων ('children', 03², 04, 05, Byzantine, matching Luke 7:35).",
      "Deed-based wording strongly supported in earliest Alexandrian witnesses."⟩,
     ⟨"Codex Bezae (05)",
      "Preserves John's prison question and Jesus' praise of John fully, while reading τέκνων in 11:19.",
      "Core inquiry and response dialogue uncontested."⟩]
    "Prophetic inquiry dialogue and wisdom saying"
    "Imprisoned John sends his disciples to ask whether Jesus is the coming one. Jesus tells them to report what they hear and see, then speaks to the crowds about John and this generation.",

  synopticAnchor "SRC.SE6.MATT.12.1-14" "Matthew" "12:1-14"
    "Sabbath grain plucking, healing the withered hand, and Hosea 6:6"
    "εἰ δὲ ἐγνώκειτε τί ἐστιν· ἔλεος θέλω καὶ οὐ θυσίαν, οὐκ ἂν κατεδικάσατε τοὺς ἀναιτίους. κύριος γάρ ἐστιν τοῦ σαββάτου ὁ υἱὸς τοῦ ἀνθρώπου … ὥστε ἔξεστιν τοῖς σάββασιν καλῶς ποιεῖν."
    "ei de egnōkeite ti estin, eleos thelō kai ou thysian, ouk an katedikasate tous anaitious. kyrios gar estin tou sabbatou ho huios tou anthrōpou … hōste exestin tois sabbasin kalōs poiein."
    [⟨"καταδικάζω", "katadikazō",
      "κατεδικάσατε, aorist active indicative, second plural in a contrary-to-fact conditional clause, with τοὺς ἀναιτίους ('the guiltless') as object.",
      ["condemn", "pronounce guilty"]⟩,
     ⟨"κύριος", "kyrios",
      "Nominative masculine singular predicating ὁ υἱὸς τοῦ ἀνθρώπου, governing τοῦ σαββάτου ('of the Sabbath').",
      ["lord", "master", "sovereign authority"]⟩,
     ⟨"ἔξεστιν", "exestin",
      "Present active indicative impersonal, third singular. States what is permitted on the Sabbath after the comparison of a person to a sheep in a pit (12:11-12).",
      ["it is lawful", "it is permitted"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03)",
      "Unanimously attests Matthew's second Hosea 6:6 citation (unique to Matthew in the Sabbath dispute) and the conclusion καλῶς ποιεῖν in 12:12.",
      "High textual stability across early uncials."⟩,
     ⟨"Codex Bezae (05)",
      "Preserves both Sabbath disputes and the Pharisees' resulting plot to destroy Jesus in 12:14.",
      "Full narrative agreement between Alexandrian and Western lines."⟩]
    "Paired Sabbath legal disputes and synagogue healing"
    "Pharisees object when Jesus' disciples pluck grain on the Sabbath and then question him in their synagogue about a man with a withered hand; Jesus answers them with examples from Scripture and daily life.",

  synopticAnchor "SRC.SE6.MATT.13.1-23" "Matthew" "13:1-23"
    "Parable of the Sower, Isaiah 6, and four soils"
    "διὰ τοῦτο ἐν παραβολαῖς αὐτοῖς λαλῶ, ὅτι βλέποντες οὐ βλέπουσιν καὶ ἀκούοντες οὐκ ἀκούουσιν οὐδὲ συνίουσιν … ἐπαχύνθη γὰρ ἡ καρδία τοῦ λαοῦ τούτου … ὁ δὲ ἐπὶ τὴν καλὴν γῆν σπαρείς, οὗτός ἐστιν ὁ τὸν λόγον ἀκούων καὶ συνιείς"
    "dia touto en parabolais autois lalō, hoti blepontes ou blepousin kai akouontes ouk akouousin oude syniousin … epachynthē gar hē kardia tou laou toutou … ho de epi tēn kalēn gēn spareis, houtos estin ho ton logon akouōn kai synieis"
    [⟨"ὅτι", "hoti",
      "Causal conjunction in 13:13 ('because'), standing where Mark 4:12 has ἵνα ('in order that').",
      ["because", "since", "that"]⟩,
     ⟨"παχύνω", "pachynō",
      "ἐπαχύνθη, aorist passive indicative, third singular (quoting LXX Isaiah 6:10). Describes this people's heart as having grown thick or dull.",
      ["grow dull", "become calloused", "thicken"]⟩,
     ⟨"συνίημι", "syniēmi",
      "συνιείς, present active participle, nominative masculine singular in 13:23. Describes the good-soil hearer who hears the word, understands it, and bears fruit.",
      ["understand", "comprehend", "grasp"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03)",
      "Preserves causal ὅτι in 13:13 (01, 03, 04, 032) together with the full LXX Isaiah 6:9-10 quotation in 13:14-15.",
      "Causal ὅτι is firmly established as the Matthean reading."⟩,
     ⟨"Codex Bezae (05)",
      "Reads ἵνα in 13:13 (assimilating Matthew back toward Mark 4:12), showing early scribal awareness of the causal-versus-purpose difference.",
      "Documented assimilation variant."⟩]
    "Agricultural parable with private explanation"
    "Jesus speaks the parable to crowds from a boat by the sea, then answers his disciples' question about why he speaks in parables and explains the four soils to them.",

  synopticAnchor "SRC.SE6.MATT.13.44-50" "Matthew" "13:44-50"
    "Hidden treasure, pearl of great price, and dragnet"
    "Ὁμοία ἐστὶν ἡ βασιλεία τῶν οὐρανῶν θησαυρῷ κεκρυμμένῳ ἐν τῷ ἀγρῷ … εὑρὼν δὲ ἕνα πολύτιμον μαργαρίτην ἀπελθὼν πέπρακεν πάντα ὅσα εἶχεν καὶ ἠγόρασεν αὐτόν. Πάλιν ὁμοία ἐστὶν ἡ βασιλεία τῶν οὐρανῶν σαγήνῃ βληθείσῃ εἰς τὴν θάλασσαν καὶ ἐκ παντὸς γένους συναγαγούσῃ"
    "Homoia estin hē basileia tōn ouranōn thēsaurōi kekrymmenōi en tōi agrōi … heurōn de hena polytimon margaritēn apelthōn pepraken panta hosa eichen kai ēgorasen auton. Palin homoia estin hē basileia tōn ouranōn sagēnēi blētheisēi eis tēn thalassan kai ek pantos genous synagagousēi"
    [⟨"θησαυρός", "thēsauros",
      "θησαυρῷ, dative masculine singular with perfect passive participle κεκρυμμένῳ. Found in a field; the finder hides it again and in joy (ἀπὸ τῆς χαρᾶς) sells all he has to buy the field.",
      ["treasure", "buried store"]⟩,
     ⟨"πολύτιμος", "polytimos",
      "πολύτιμον, accusative masculine singular modifying μαργαρίτην. Names the single costly pearl for which a merchant sells all he owns.",
      ["very costly", "of surpassing value"]⟩,
     ⟨"σαγήνη", "sagēnē",
      "σαγήνῃ, dative feminine singular (New Testament hapax legomenon). Large dragnet gathering fish of every kind until they are sorted on shore at the close of the age.",
      ["dragnet", "sweep-net"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03)",
      "Unanimously attests all three kingdom parables unique to Matthew alongside the angelic sorting explanation in 13:49-50.",
      "High manuscript stability."⟩,
     ⟨"Codex Bezae (05)",
      "Preserves the triad of treasure, pearl, and dragnet with minor stylistic word-order variants in 13:44-46.",
      "Consistent Western attestation."⟩]
    "Three kingdom parables with an explanation of final sorting"
    "Jesus speaks indoors to his disciples (13:36) using three short comparisons for the kingdom of heaven.",

  synopticAnchor "SRC.SE6.MATT.15.21-28" "Matthew" "15:21-28"
    "The Canaanite woman's petition and reply about table crumbs"
    "Οὐκ ἀπεστάλην εἰ μὴ εἰς τὰ πρόβατα τὰ ἀπολωλότα οἴκου Ἰσραήλ … Οὐκ ἔστιν καλὸν λαβεῖν τὸν ἄρτον τῶν τέκνων καὶ βαλεῖν τοῖς κυναρίοις. ἡ δὲ εἶπεν· ναὶ κύριε, καὶ γὰρ τὰ κυνάρια ἐσθίει ἀπὸ τῶν ψιχίων τῶν πιπτόντων ἀπὸ τῆς τραπέζης τῶν κυρίων αὐτῶν. τότε ἀποκριθεὶς ὁ Ἰησοῦς εἶπεν αὐτῇ· ὦ γύναι, μεγάλη σου ἡ πίστις"
    "Ouk apestalēn ei mē eis ta probata ta apolōlota oikou Israēl … Ouk estin kalon labein ton arton tōn teknōn kai balein tois kynariois. hē de eipen, nai kyrie, kai gar ta kynaria esthiei apo tōn psichiōn tōn piptontōn apo tēs trapezēs tōn kyriōn autōn. tote apokritheis ho Iēsous eipen autēi, ō gynai, megalē sou hē pistis"
    [⟨"κυνάριον", "kynarion",
      "κυναρίοις (dative) and κυνάρια (nominative), neuter plural diminutive of κύων. Used by Jesus in 15:26 to contrast children's bread with dogs, then taken up by the woman in 15:27.",
      ["little dog", "household dog", "puppy"]⟩,
     ⟨"ψιχίον", "psichion",
      "ψιχίων, genitive neuter plural. Scraps falling from the masters' table, cited by the woman in her reply.",
      ["crumb", "scrap"]⟩,
     ⟨"μέγας", "megas",
      "μεγάλη, nominative feminine singular predicating πίστις in 15:28. The only place in Matthew where Jesus calls someone's faith 'great'.",
      ["great", "extraordinary"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03)",
      "Unanimously retains Jesus' initial silence (15:23), the Israel-only mission restriction (15:24), κυναρίοις (15:26), and μεγάλη σου ἡ πίστις (15:28).",
      "Dialogue preserved intact in earliest Alexandrian codices."⟩,
     ⟨"Codex Bezae (05)",
      "Reads οὐκ ἔξεστιν ('it is not lawful') instead of οὐκ ἔστιν καλόν in 15:26, sharpening the legal wording prior to the woman's reply.",
      "Western wording variant; core exchange intact."⟩]
    "Dialogue and healing narrative in the district of Tyre and Sidon"
    "In the district of Tyre and Sidon, a Canaanite woman appeals to Jesus for her demon-tormented daughter. The disciples urge him to send her away, and Jesus debates with her before granting her request.",

  synopticAnchor "SRC.SE6.MATT.16.21-28" "Matthew" "16:21-28"
    "First passion prediction, Peter's rebuke, and taking up the cross"
    "δεῖ αὐτὸν εἰς Ἱεροσόλυμα ἀπελθεῖν καὶ πολλὰ παθεῖν … Ὕπαγε ὀπίσω μου, σατανᾶ· σκάνδαλον εἶ ἐμοῦ, ὅτι οὐ φρονεῖς τὰ τοῦ θεοῦ ἀλλὰ τὰ τῶν ἀνθρώπων … Εἴ τις θέλει ὀπίσω μου ἐλθεῖν, ἀπαρνησάσθω ἑαυτὸν καὶ ἀράτω τὸν σταυρὸν αὐτοῦ καὶ ἀκολουθείτω μοι."
    "dei auton eis Hierosolyma apelthein kai polla pathein … Hypage opisō mou, satana; skandalon ei emou, hoti ou phroneis ta tou theou alla ta tōn anthrōpōn … Ei tis thelei opisō mou elthein, aparnēsasthō heauton kai aratō ton stauron autou kai akoloutheitō moi."
    [⟨"δεῖ", "dei",
      "Present active indicative impersonal, third singular. Expresses necessity before the infinitives of going to Jerusalem, suffering, being killed, and being raised.",
      ["it is necessary", "must"]⟩,
     ⟨"σκάνδαλον", "skandalon",
      "Nominative neuter singular (unique to Matthew's account of the rebuke). Calls Peter a stumbling block five verses after calling him πέτρα ('rock', 16:18).",
      ["stumbling block", "trap", "hindrance"]⟩,
     ⟨"φρονέω", "phroneō",
      "φρονεῖς, present active indicative, second singular. Contrasts setting one's mind on τὰ τοῦ θεοῦ ('the things of God') with τὰ τῶν ἀνθρώπων ('the things of humans').",
      ["set one's mind on", "value", "think"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03)",
      "Preserves the immediate juxtaposition of Peter's confession (16:16-19) with σατανᾶ· σκάνδαλον (16:23), cross-bearing (16:24), and the coming Son of Man saying (16:28).",
      "High stability across major witnesses."⟩,
     ⟨"Codex Bezae (05)",
      "Confirms σκάνδαλον εἶ ἐμοῦ and the following imperatives in 16:24-28.",
      "Consistent Western attestation."⟩]
    "Announcement of suffering, rebuke of Peter, and sayings on following"
    "After Peter's confession near Caesarea Philippi, Jesus tells his disciples he must suffer in Jerusalem, rebukes Peter's objection, and speaks to all the disciples about cross-bearing and the coming Son of Man.",

  synopticAnchor "SRC.SE6.MATT.20.1-16" "Matthew" "20:1-16"
    "Laborers in the vineyard paid one denarius each"
    "Ἑταῖρε, οὐκ ἀδικῶ σε· οὐχὶ δηναρίου συνεφώνησάς μοι; … ἢ ὁ ὀφθαλμός σου πονηρός ἐστιν ὅτι ἐγὼ ἀγαθός εἰμι; οὕτως ἔσονται οἱ ἔσχατοι πρῶτοι καὶ οἱ πρῶτοι ἔσχατοι."
    "Hetaire, ouk adikō se; ouchi dēnariou synephōnēsas moi? … ē ho ophthalmos sou ponēros estin hoti egō agathos eimi? houtōs esontai hoi eschatoi prōtoi kai hoi prōtoi eschatoi."
    [⟨"δηνάριον", "dēnarion",
      "δηναρίου, genitive neuter singular of price. Standard daily wage agreed upon (συνεφώνησας) with the first group of day laborers.",
      ["denarius", "day's subsistence wage"]⟩,
     ⟨"ὀφθαλμὸς πονηρός", "ophthalmos ponēros",
      "Nominative masculine singular Semitic idiom ('evil eye'). Contrasted directly with the landowner's statement ἐγὼ ἀγαθός εἰμι ('I am generous/good').",
      ["envious eye", "begrudging resentment"]⟩,
     ⟨"ἀγαθός", "agathos",
      "Nominative masculine singular predicating the landowner in 20:15, describing his choice to pay the late-hired workers a full denarius.",
      ["good", "generous", "gracious"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03)",
      "Ends 20:16 at οἱ πρῶτοι ἔσχατοι (01, 03, L, Z), omitting the later assimilation πολλοὶ γάρ εἰσιν κλητοί, ὀλίγοι δὲ ἐκλεκτοί drawn from Matthew 22:14.",
      "Shorter Alexandrian ending strongly supported."⟩,
     ⟨"Codex Bezae (05)",
      "Preserves the full vineyard dialogue and appends the closing line from 22:14 (with 04, 032, Byzantine).",
      "Core parable dialogue identical across traditions."⟩]
    "Parable of vineyard wages unique to Matthew"
    "Following Peter's question about what the disciples will receive (19:27-30), Jesus tells them a parable ending with the first-and-last reversal.",

  synopticAnchor "SRC.SE6.MATT.21.12-17" "Matthew" "21:12-17"
    "Driving merchants from the temple, healing the blind and lame, and children's cries"
    "καὶ ἐξέβαλεν πάντας τοὺς πωλοῦντας καὶ ἀγοράζοντας ἐν τῷ ἱερῷ, καὶ τὰς τραπέζας τῶν κολλυβιστῶν κατέστρεψεν … Ὁ οἶκός μου οἶκος προσευχῆς κληθήσεται, ὑμεῖς δὲ αὐτὸν ποιεῖτε σπήλαιον λῃστῶν. Καὶ προσῆλθον αὐτῷ τυφλοὶ καὶ χωλοὶ ἐν τῷ ἱερῷ, καὶ ἐθεράπευσεν αὐτούς."
    "kai exebalen pantas tous pōlountas kai agorazontas en tōi hierōi, kai tas trapezas tōn kollybistōn katestrepsen … Ho oikos mou oikos proseuchēs klēthēsetai, hymeis de auton poieite spēlaion lēistōn. Kai prosēlthon autōi typhloi kai chōloi en tōi hierōi, kai etherapeusen autous."
    [⟨"καταστρέφω", "katastrephō",
      "κατέστρεψεν, aorist active indicative, third singular. Direct physical overturning of currency-exchange tables inside the temple courts.",
      ["overturn", "upset", "disrupt"]⟩,
     ⟨"σπήλαιον λῃστῶν", "spēlaion lēistōn",
      "Accusative neuter singular plus genitive masculine plural (quoting Jeremiah 7:11). Contrasts a house of prayer (Isaiah 56:7) with a hideout for robbers.",
      ["den of brigands", "hideout of robbers"]⟩,
     ⟨"τυφλοὶ καὶ χωλοί", "typhloi kai chōloi",
      "Nominative masculine plural (unique to Matthew in the temple scene). Blind and lame persons who approach Jesus inside the temple and are healed (compare 2 Samuel 5:8).",
      ["blind and lame"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03)",
      "Preserves the Isaiah 56:7 and Jeremiah 7:11 composite rebuke, the healing of blind and lame persons in 21:14, and children citing Psalm 8:2 in 21:15-16.",
      "High stability across Alexandrian uncials."⟩,
     ⟨"P45 (third century) / Codex Bezae (05)",
      "P45 survives fragmentarily for Matthew 21:13-19, supporting the Jeremiah citation and temple healings alongside Bezae.",
      "Early papyrus and Western corroboration."⟩]
    "Temple action, healings, and dispute with chief priests and scribes"
    "In the Jerusalem temple, Jesus drives out sellers and buyers, heals the blind and lame who come to him, and answers chief priests and scribes objecting to children's acclamations.",

  synopticAnchor "SRC.SE6.MATT.22.15-22" "Matthew" "22:15-22"
    "The poll-tax coin and giving back to Caesar and to God"
    "ἐπιδείξατέ μοι τὸ νόμισμα τοῦ κήνσου. οἱ δὲ προσήνεγκαν αὐτῷ δηνάριον. καὶ λέγει αὐτοῖς· τίνος ἡ εἰκὼν αὕτη καὶ ἡ ἐπιγραφή; λέγουσιν αὐτῷ· Καίσαρος. τότε λέγει αὐτοῖς· ἀπόδοτε οὖν τὰ Καίσαρος Καίσαρι καὶ τὰ τοῦ θεοῦ τῷ θεῷ."
    "epideixate moi to nomisma tou kēnsou. hoi de prosēnenkan autōi dēnarion. kai legei autois, tinos hē eikōn hautē kai hē epigraphē? legousin autōi, Kaisaros. tote legei autois, apodote oun ta Kaisaros Kaisari kai ta tou theou tōi theōi."
    [⟨"εἰκών", "eikōn",
      "Nominative feminine singular. Portrait stamped on the denarius alongside its inscription (ἐπιγραφή); the same Greek word renders 'image' in LXX Genesis 1:27.",
      ["image", "portrait", "likeness"]⟩,
     ⟨"ἀποδίδωμι", "apodidōmi",
      "ἀπόδοτε, aorist active imperative, second plural. 'Give back' or 'return what is owed,' shifting the opponents' verb δοῦναι ('give', 22:17).",
      ["give back", "render", "repay"]⟩,
     ⟨"κῆνσος", "kēnsos",
      "κήνσου, genitive masculine singular (Latin loanword census). Roman imperial poll tax levied on subject provinces.",
      ["poll tax", "imperial tribute"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03)",
      "Unanimously attests the Pharisee-Herodian coalition, the denarius inquiry, and the exact ἀπόδοτε maxim in 22:21.",
      "Virtually complete textual stability."⟩,
     ⟨"Codex Bezae (05)",
      "Confirms εἰκών, ἐπιγραφή, and ἀπόδοτε verbatim across the Western tradition.",
      "Uncontested Greek wording."⟩]
    "Controversy dialogue over the imperial tax"
    "Disciples of the Pharisees together with Herodians ask Jesus whether it is lawful to pay the poll tax to Caesar in order to trap him in his words (22:15).",

  synopticAnchor "SRC.SE6.MATT.23.13-39" "Matthew" "23:13-39"
    "Seven woes against scribes and Pharisees and lament over Jerusalem"
    "Οὐαὶ δὲ ὑμῖν, γραμματεῖς καὶ Φαρισαῖοι ὑποκριταί, ὅτι κλείετε τὴν βασιλείαν τῶν οὐρανῶν ἔμπροσθεν τῶν ἀνθρώπων … παρομοιάζετε τάφοις κεκονιαμένοις … Ἰερουσαλὴμ Ἰερουσαλήμ … ποσάκις ἠθέλησα ἐπισυναγαγεῖν τὰ τέκνα σου, ὃν τρόπον ὄρνις ἐπισυνάγει τὰ νοσσία αὐτῆς ὑπὸ τὰς πτέρυγας, καὶ οὐκ ἠθελήσατε."
    "Ouai de hymin, grammateis kai Pharisaioi hypokritai, hoti kleiete tēn basileian tōn ouranōn emprosthen tōn anthrōpōn … paromoiazete taphois kekoniamenois … Ierousalēm Ierousalēm … posakis ēthelēsa episynagagein ta tekna sou, hon tropon ornis episynagei ta nossia autēs hypo tas pterygas, kai ouk ēthelēsate."
    [⟨"ὑποκριτής", "hypokritēs",
      "ὑποκριταί, vocative masculine plural. Literally a play-actor or pretender; repeated seven times in the woes against scribes and Pharisees.",
      ["hypocrite", "play-actor", "pretender"]⟩,
     ⟨"οὐαί", "ouai",
      "Interjection introducing both prophetic denunciations and laments (compare LXX Isaiah 5 and Habakkuk 2).",
      ["woe", "alas"]⟩,
     ⟨"ἐπισυνάγω", "episynagō",
      "ἐπισυναγαγεῖν, aorist active infinitive. Compared to a hen gathering her chicks under her wings, followed by καὶ οὐκ ἠθελήσατε ('and you were not willing').",
      ["gather together", "shelter"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03)",
      "Omits the secondary verse 23:14 ('devouring widows' houses', assimilated from Mark 12:40 in 032 and Byzantine witnesses) in 01, 03, 05, preserving seven woes ending in the Jerusalem lament.",
      "Seven-woe structure and Jerusalem lament firmly attested."⟩,
     ⟨"Codex Bezae (05)",
      "Agrees with 01 and 03 in omitting 23:14 and confirms the exact volitional contrast ἠθέλησα ... καὶ οὐκ ἠθελήσατε in 23:37.",
      "Alexandrian and Western agreement on omission and lament."⟩]
    "Series of prophetic woes closing with a lament over Jerusalem"
    "Speaking to the crowds and his disciples (23:1), Jesus addresses scribes and Pharisees directly in seven woes before turning to apostrophize Jerusalem.",

  synopticAnchor "SRC.SE6.MATT.28.1-10" "Matthew" "28:1-10"
    "Mary Magdalene and the other Mary at the empty tomb"
    "ἦλθεν Μαριὰμ ἡ Μαγδαληνὴ καὶ ἡ ἄλλη Μαρία θεωρῆσαι τὸν τάφον … οὐκ ἔστιν ὧδε, ἠγέρθη γὰρ καθὼς εἶπεν· δεῦτε ἴδετε τὸν τόπον ὅπου ἔκειτο· καὶ ταχὺ πορευθεῖσαι εἴπατε τοῖς μαθηταῖς αὐτοῦ … Χαίρετε … μὴ φοβεῖσθε· ὑπάγετε ἀπαγγείλατε τοῖς ἀδελφοῖς μου"
    "ēlthen Mariam hē Magdalēnē kai hē allē Maria theōrēsai ton taphon … ouk estin hōde, ēgerthē gar kathōs eipen; deute idete ton topon hopou ekeito; kai tachy poreutheisai eipate tois mathētais autou … Chairete … mē phobeisthe; hypagete apangeilate tois adelphois mou"
    [⟨"ἐγείρω", "egeirō",
      "ἠγέρθη, aorist passive indicative, third singular. Passive form announcing that Jesus has been raised.",
      ["be raised", "be awakened"]⟩,
     ⟨"ἀπαγγέλλω", "apangellō",
      "ἀπαγγείλατε, aorist active imperative, second plural. Command given by Jesus to the women to report to his 'brothers' (ἀδελφοῖς, 28:10) to go to Galilee.",
      ["announce", "report", "proclaim"]⟩,
     ⟨"προσκυνέω", "proskyneō",
      "προσεκύνησαν in 28:9 (aorist active indicative, third plural). Describes the women taking hold of Jesus' feet and bowing in homage.",
      ["worship", "offer homage"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03)",
      "Reads ὅπου ἔκειτο in 28:6 (01, 03) without the Byzantine expansion ὁ κύριος, and preserves both the angelic announcement and Jesus' direct meeting with the women in 28:9-10.",
      "Firm Alexandrian attestation."⟩,
     ⟨"Codex Alexandrinus (02) / Bezae (05)",
      "Both extant for Matthew 28; corroborate Mary Magdalene and the other Mary as the primary witnesses commissioned to inform the male disciples.",
      "Unanimous testimony to female first witnesses."⟩]
    "Empty-tomb narrative and commissioning of the women"
    "At dawn an angel and then the risen Jesus speak to Mary Magdalene and the other Mary, instructing them to tell the disciples to meet him in Galilee.",

  -- =========================================================================
  -- 2. Gospel of Mark (16 anchors)
  -- =========================================================================

  synopticAnchor "SRC.SE6.MARK.1.1-11" "Mark" "1:1-11"
    "Prologue citing Isaiah and Malachi, baptism, and torn heavens"
    "Ἀρχὴ τοῦ εὐαγγελίου Ἰησοῦ Χριστοῦ [υἱοῦ θεοῦ]. Καθὼς γέγραπται ἐν τῷ Ἠσαΐᾳ τῷ προφήτῃ· ἰδοὺ ἀποστέλλω τὸν ἄγγελόν μου πρὸ προσώπου σου … εἶδεν σχιζομένους τοὺς οὐρανοὺς καὶ τὸ πνεῦμα ὡς περιστερὰν καταβαῖνον εἰς αὐτόν· καὶ φωνὴ ἐγένετο ἐκ τῶν οὐρανῶν· σὺ εἶ ὁ υἱός μου ὁ ἀγαπητός, ἐν σοὶ εὐδόκησα."
    "Archē tou euangeliou Iēsou Christou [huiou theou]. Kathōs gegraptai en tōi Ēsaiai tōi prophētēi, idou apostellō ton angelon mou pro prosōpou sou … eiden schizomenous tous ouranous kai to pneuma hōs peristeran katabainon eis auton; kai phōnē egeneto ek tōn ouranōn, sy ei ho huios mou ho agapētos, en soi eudokēsa."
    [⟨"εὐαγγέλιον", "euangelion",
      "εὐαγγελίου, genitive neuter singular. Used in LXX Isaiah (40:9; 52:7, verb) for announcing deliverance and in Greco-Roman inscriptions for royal accession announcements.",
      ["good news", "gospel", "royal proclamation"]⟩,
     ⟨"σχίζω", "schizō",
      "σχιζομένους, present passive participle, accusative masculine plural. Describes the heavens being torn open (compare Isaiah 64:1 and the same verb for the temple curtain in Mark 15:38).",
      ["tear apart", "split open"]⟩,
     ⟨"ἀγαπητός", "agapētos",
      "Nominative masculine singular modifying υἱός. Echoes Psalm 2:7 ('my son') and Isaiah 42:1 ('in whom I am well pleased').",
      ["beloved", "only beloved"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01*, Vaticanus 03)",
      "Brackets υἱοῦ θεοῦ in 1:1 (omitted by 01* and Θ; included by 01¹, 03, 05, 032) and retains the harder attribution ἐν τῷ Ἠσαΐᾳ τῷ προφήτῃ in 1:2 (01, 03, 05, L), combining Malachi 3:1 / Exodus 23:20 with Isaiah 40:3.",
      "Two classic textual cruces in Mark 1:1-2 well documented in early witnesses."⟩,
     ⟨"Codex Alexandrinus (02) / Bezae (05)",
      "Both include υἱοῦ τοῦ θεοῦ in 1:1; Bezae retains ἐν τῷ Ἠσαΐᾳ while Alexandrinus smooths 1:2 to ἐν τοῖς προφήταις.",
      "Illustrates early scribal smoothing of composite scriptural attribution."⟩]
    "Opening prologue, prophetic quotation, and baptism narrative"
    "Narrator announces the beginning of the gospel to readers; the heavenly voice addresses Jesus directly in the second person ('you are my beloved Son').",

  synopticAnchor "SRC.SE6.MARK.1.40-45" "Mark" "1:40-45"
    "Touching the leper and the compassion-versus-anger textual variant"
    "Ἐὰν θέλῃς δύνασαί με καθαρίσαι. καὶ σπλαγχνισθεὶς ἐκτείνας τὴν χεῖρα αὐτοῦ ἥψατο καὶ λέγει αὐτῷ· θέλω, καθαρίσθητι· καὶ εὐθὺς ἀπῆλθεν ἀπ’ αὐτοῦ ἡ λέπρα, καὶ ἐκαθαρίσθη."
    "Ean thelēis dynasai me katharisai. kai splanchnistheis ekteinas tēn cheira autou hēpsato kai legei autōi, thelō, katharisthēti; kai euthys apēlthen ap’ autou hē lepra, kai ekatharisthē."
    [⟨"σπλαγχνίζομαι", "splanchnizomai",
      "σπλαγχνισθείς, aorist passive participle, nominative masculine singular. Reads 'moved with compassion' in Alexandrian codices, whereas Codex Bezae and some Old Latin witnesses read ὀργισθείς ('moved with anger').",
      ["be moved with compassion", "feel deep pity"]⟩,
     ⟨"ἅπτω", "haptō",
      "ἥψατο, aorist middle indicative, third singular. Reports Jesus stretching out his hand and touching the man before speaking the cleansing command.",
      ["touch", "take hold of"]⟩,
     ⟨"καθαρίζω", "katharizō",
      "καθαρίσθητι, aorist passive imperative, second singular. Command for cleansing, followed by instructions to show himself to the priest and offer what Moses commanded (1:44).",
      ["be cleansed", "be declared clean"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03, Alexandrinus 02)",
      "Attest σπλαγχνισθείς in 1:41 alongside Mark's stern verbs ἐμβριμησάμενος ('snorting/charging sternly') and ἐξέβαλεν ('drove him out') in 1:43.",
      "Majority and Alexandrian support for compassion."⟩,
     ⟨"Codex Bezae (05) / Old Latin (a, ff², r¹)",
      "Read ὀργισθείς ('moved with anger') in 1:41, a notable harder reading matching 1:43's sternness and explaining why Matthew 8:3 and Luke 5:13 omit the emotion participle entirely.",
      "Contested Western lectio difficilior."⟩]
    "Healing narrative involving skin disease and priestly inspection"
    "A man with a skin disease kneels before Jesus asking to be made clean. Jesus touches and cleanses him, warns him sternly, and sends him to the priest for verification.",

  synopticAnchor "SRC.SE6.MARK.3.20-35" "Mark" "3:20-35"
    "Family's attempt to restrain Jesus and his saying on mother and brothers"
    "καὶ ἀκούσαντες οἱ παρ’ αὐτοῦ ἐξῆλθον κρατῆσαι αὐτόν· ἔλεγον γὰρ ὅτι ἐξέστη … Τίς ἐστιν ἡ μήτηρ μου καὶ οἱ ἀδελφοί [μου]; … ἴδε ἡ μήτηρ μου καὶ οἱ ἀδελφοί μου. ὃς [γὰρ] ἂν ποιήσῃ τὸ θέλημα τοῦ θεοῦ, οὗτος ἀδελφός μου καὶ ἀδελφὴ καὶ μήτηρ ἐστίν."
    "kai akousantes hoi par’ autou exēlthon kratēsai auton; elegon gar hoti exestē … Tis estin hē mētēr mou kai hoi adelphoi [mou]? … ide hē mētēr mou kai hoi adelphoi mou. hos [gar] an poiēsēi to thelēma tou theou, houtos adelphos mou kai adelphē kai mētēr estin."
    [⟨"ἐξίστημι", "existēmi",
      "ἐξέστη, aorist active indicative, third singular. Literally 'he stands beside himself' (has lost his mind), a stark detail omitted by Matthew and Luke.",
      ["be out of one's mind", "be beside oneself"]⟩,
     ⟨"κρατέω", "krateō",
      "κρατῆσαι, aorist active infinitive. To seize or physically restrain, echoing arrest terminology elsewhere in Mark (6:17; 14:1).",
      ["seize", "restrain", "arrest"]⟩,
     ⟨"θέλημα", "thelēma",
      "Accusative neuter singular. Doing the will of God defines who is called Jesus' brother, sister (ἀδελφή), and mother in 3:35.",
      ["will", "purpose", "desire"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03, Alexandrinus 02)",
      "Attest οἱ παρ’ αὐτοῦ ('his family/own people') and ἐξέστη in 3:21, framing the Beelzebul controversy (3:22-30) inside the kinship sandwich.",
      "Firm Alexandrian attestation of the family's intervention."⟩,
     ⟨"Codex Bezae (05) / Washingtonianus (032)",
      "Replace οἱ παρ’ αὐτοῦ with οἱ γραμματεῖς καὶ οἱ λοιποί ('the scribes and the rest') in 3:21, shifting the speaker of ἐξέστη away from Jesus' family.",
      "Documented variant altering the subject of 3:21."⟩]
    "Framed household scene surrounding the Beelzebul dispute"
    "Jesus speaks to crowds seated around him inside a crowded house while his mother and brothers wait outside seeking to restrain him.",

  synopticAnchor "SRC.SE6.MARK.4.10-12" "Mark" "4:10-12"
    "The secret of the kingdom and the Isaiah 6 quotation on parables"
    "Ὑμῖν τὸ μυστήριον δέδοται τῆς βασιλείας τοῦ θεοῦ· ἐκείνοις δὲ τοῖς ἔξω ἐν παραβολαῖς τὰ πάντα γίνεται, ἵνα βλέποντες βλέπωσιν καὶ μὴ ἴδωσιν, καὶ ἀκούοντες ἀκούωσιν καὶ μὴ συνιῶσιν, μήποτε ἐπιστρέψωσιν καὶ ἀφεθῇ αὐτοῖς."
    "Hymin to mystērion dedotai tēs basileias tou theou; ekeinois de tois exō en parabolais ta panta ginetai, hina blepontes blepōsin kai mē idōsin, kai akouontes akouōsin kai mē syniōsin, mēpote epistrepsōsin kai aphethēi autois."
    [⟨"ἵνα", "hina",
      "Subordinating conjunction governing subjunctives in 4:12. Usually expresses purpose ('in order that'), though also discussed as indicating result or abbreviating an Aramaic relative particle.",
      ["in order that", "so that", "with the result that"]⟩,
     ⟨"μήποτε", "mēpote",
      "Negative conjunction ('lest' / 'so that not') introducing the subjunctives ἐπιστρέψωσιν καὶ ἀφεθῇ αὐτοῖς ('turn and be forgiven').",
      ["lest", "so that not", "perhaps"]⟩,
     ⟨"οἱ ἔξω", "hoi exō",
      "Dative masculine plural τοῖς ἔξω. 'Those outside,' contrasted with those around Jesus with the Twelve who stay behind to ask questions (4:10).",
      ["outsiders", "those outside"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03)",
      "Ends 4:12 at ἀφεθῇ αὐτοῖς (01, 03, 04, L, 032, echoing Targum Isaiah's 'forgiven' rather than LXX 'healed'), omitting the Byzantine addition τὰ ἁμαρτήματα.",
      "Unsoftened ἵνα and μήποτε firmly established in all major witnesses."⟩,
     ⟨"Codex Alexandrinus (02) / Bezae (05)",
      "Retain ἵνα and μήποτε verbatim while appending τὰ ἁμαρτήματα ('their sins') as the explicit subject of ἀφεθῇ.",
      "Minor clarifying gloss; sharp syntax fully preserved."⟩]
    "Private explanation of why Jesus speaks in parables"
    "Jesus answers the Twelve and accompanying questioners privately after teaching the crowd by the sea.",

  synopticAnchor "SRC.SE6.MARK.5.1-20" "Mark" "5:1-20"
    "The Gerasene demoniac, Legion, the herd of pigs, and the man's report"
    "Λεγιὼν ὄνομά μοι, ὅτι πολλοί ἐσμεν … καὶ ἐπέτρεψεν αὐτοῖς. καὶ ἐξελθόντα τὰ πνεύματα τὰ ἀκάθαρτα εἰσῆλθον εἰς τοὺς χοίρους, καὶ ὥρμησεν ἡ ἀγέλη κατὰ τοῦ κρημνοῦ εἰς τὴν θάλασσαν, ὡς δισχίλιοι, καὶ ἐπνίγοντο ἐν τῇ θαλάσσῃ … Ὕπαγε εἰς τὸν οἶκόν σου πρὸς τοὺς σοὺς καὶ ἀπάγγειλον αὐτοῖς ὅσα ὁ κύριός σοι πεποίηκεν καὶ ἠλέησέν σε."
    "Legiōn onoma moi, hoti polloi esmen … kai epetrepsen autois. kai exelthonta ta pneumata ta akatharta eisēlthon eis tous choirous, kai hōrmēsen hē agelē kata tou krēmnou eis tēn thalassan, hōs dischilioi, kai epnigonto en tēi thalassēi … Hypage eis ton oikon sou pros tous sous kai apangeilon autois hosa ho kyrios soi pepoiēken kai ēleēsen se."
    [⟨"λεγιών", "legiōn",
      "Nominative singular Latin loanword (legio), denoting a Roman army division of several thousand soldiers; explained in 5:9 by ὅτι πολλοί ἐσμεν ('for we are many').",
      ["legion", "Roman military division"]⟩,
     ⟨"ἐπιτρέπω", "epitrepō",
      "ἐπέτρεψεν, aorist active indicative, third singular. Reports that Jesus gave the unclean spirits permission to enter the herd of roughly two thousand pigs.",
      ["permit", "allow", "grant leave"]⟩,
     ⟨"σωφρονέω", "sōphroneō",
      "σωφρονοῦντα in 5:15 (present active participle, accusative masculine singular). Restored to sound mind, clothed, and seated after living chained among tombs.",
      ["be in one's right mind", "be restored to sanity"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01*, Vaticanus 03, Bezae 05)",
      "Read Γερασηνῶν in 5:1 despite Gerasa lying roughly thirty-five miles from the lake; later scribes adjusted the toponym to Γαδαρηνῶν (02, 04) or Γεργεσηνῶν (01², L, Θ).",
      "The Legion exorcism and Decapolis report are stable; the regional place-name varies across manuscripts."⟩,
     ⟨"P45 (third century)",
      "Survives fragmentarily across Mark 5:15-20, confirming the man's restored sanity, the villagers' plea for Jesus to depart, and his commission to proclaim mercy.",
      "Earliest papyrus witness to the closing scene."⟩]
    "Exorcism narrative in the Decapolis"
    "Across the sea in the region of the Gerasenes, Jesus casts unclean spirits out of a man living among tombs and tells him to report to his own household what the Lord has done for him.",

  synopticAnchor "SRC.SE6.MARK.5.25-34" "Mark" "5:25-34"
    "The woman with a twelve-year hemorrhage touching Jesus' cloak"
    "ἔλεγεν γὰρ ὅτι ἐὰν ἅψωμαι κἂν τῶν ἱματίων αὐτοῦ σωθήσομαι. καὶ εὐθὺς ἐξηράνθη ἡ πηγὴ τοῦ αἵματος αὐτῆς … ἐπιγνοὺς ἐν ἑαυτῷ τὴν ἐξ αὐτοῦ δύναμιν ἐξελθοῦσαν … Θυγάτηρ, ἡ πίστις σου σέσωκέν σε· ὕπαγε εἰς εἰρήνην καὶ ἴσθι ὑγιὴς ἀπὸ τῆς μάστιγός σου."
    "elegen gar hoti ean hapsōmai kan tōn himatiōn autou sōthēsomai. kai euthys exēranthē hē pēgē tou haimatos autēs … epignous en heautōi tēn ex autou dynamin exelthousan … Thygatēr, hē pistis sou sesōken se; hypage eis eirēnēn kai isthi hygiēs apo tēs mastigos sou."
    [⟨"δύναμις", "dynamis",
      "δύναμιν, accusative feminine singular. Healing power sensed departing from Jesus (ἐξελθοῦσαν) before he identifies who touched his cloak.",
      ["power", "healing force"]⟩,
     ⟨"θυγάτηρ", "thygatēr",
      "Nominative-for-vocative feminine singular. The sole instance in the Gospels where Jesus addresses a woman as 'Daughter'.",
      ["daughter"]⟩,
     ⟨"σῴζω", "sōzō",
      "σέσωκεν, perfect active indicative, third singular. States that her faith has made her well/saved her, followed by the assurance of peace and freedom from her affliction.",
      ["heal", "make whole", "save"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03, Alexandrinus 02)",
      "Preserve Mark's statement that she suffered much under many physicians without benefit (5:26, shortened in Luke 8:43) and Jesus' question 'Who touched my garments?' (5:30).",
      "High stability across major Greek uncials."⟩,
     ⟨"P45 (third century) / Codex Bezae (05)",
      "P45 preserves fragments of 5:25-26 while Bezae attests the full narrative including the public address Θυγάτηρ, ἡ πίστις σου σέσωκέν σε.",
      "Early papyrus and Western support."⟩]
    "Healing narrative nested within the Jairus episode"
    "In a crowd on the way to Jairus's house, a woman with a twelve-year flow of blood touches Jesus' garment; Jesus asks who touched him, hears her tell the whole truth, and addresses her publicly.",

  synopticAnchor "SRC.SE6.MARK.6.1-6" "Mark" "6:1-6"
    "Rejection in Nazareth: Jesus could do no mighty work there"
    "οὐχ οὗτός ἐστιν ὁ τέκτων, ὁ υἱὸς τῆς Μαρίας … καὶ ἐσκανδαλίζοντο ἐν αὐτῷ … καὶ οὐκ ἐδύνατο ἐκεῖ ποιῆσαι οὐδεμίαν δύναμιν, εἰ μὴ ὀλίγοις ἀρρώστοις ἐπιθεὶς τὰς χεῖρας ἐθεράπευσεν. καὶ ἐθαύμαζεν διὰ τὴν ἀπιστίαν αὐτῶν."
    "ouch houtos estin ho tektōn, ho huios tēs Marias … kai eskandalizonto en autōi … kai ouk edynato ekei poiēsai oudemian dynamin, ei mē oligois arrōstois epitheis tas cheiras etherapeusen. kai ethaumazen dia tēn apistian autōn."
    [⟨"τέκτων", "tektōn",
      "Nominative masculine singular. Artisan working in wood, stone, or construction; identified via his mother (ὁ υἱὸς τῆς Μαρίας) rather than Joseph.",
      ["carpenter", "builder", "artisan"]⟩,
     ⟨"δύναμαι", "dynamai",
      "οὐκ ἐδύνατο, imperfect middle/passive indicative, third singular. Literally 'he was not able' to do any mighty work there, where Matthew 13:58 reads οὐκ ἐποίησεν ('he did not do').",
      ["be able", "have capacity"]⟩,
     ⟨"ἀπιστία", "apistia",
      "ἀπιστίαν, accusative feminine singular. Object of διά explaining why Jesus marveled (ἐθαύμαζεν).",
      ["unbelief", "distrust", "lack of faith"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03, Alexandrinus 02, Bezae 05)",
      "Unanimously preserve ὁ τέκτων, ὁ υἱὸς τῆς Μαρίας in 6:3 and the verb οὐκ ἐδύνατο in 6:5.",
      "Strongest early uncial attestation for both difficult phrases."⟩,
     ⟨"P45 (third century)",
      "Reads ὁ τοῦ τέκτονος υἱός ('the carpenter's son', with f¹³) in 6:3, matching Matthew 13:55 instead of 'the carpenter, the son of Mary'.",
      "Early papyrus evidence of assimilation to Matthew 13:55."⟩]
    "Hometown synagogue rejection narrative"
    "Jesus teaches in his hometown synagogue; local hearers question his origin by naming his craft and family, and Jesus replies with a proverb about a prophet without honor.",

  synopticAnchor "SRC.SE6.MARK.7.24-30" "Mark" "7:24-30"
    "The Syrophoenician woman's reply about crumbs under the table"
    "Ἄφες πρῶτον χορτασθῆναι τὰ τέκνα, οὐ γάρ ἐστιν καλὸν λαβεῖν τὸν ἄρτον τῶν τέκνων καὶ τοῖς κυναρίοις βαλεῖν. ἡ δὲ ἀπεκρίθη καὶ λέγει αὐτῷ· κύριε, καὶ τὰ κυνάρια ὑποκάτω τῆς τραπέζης ἐσθίουσιν ἀπὸ τῶν ψιχίων τῶν παιδίων. καὶ εἶπεν αὐτῇ· διὰ τοῦτον τὸν λόγον ὕπαγε, ἐξελήλυθεν ἐκ τῆς θυγατρός σου τὸ δαιμόνιον."
    "Aphes prōton chortasthēnai ta tekna, ou gar estin kalon labein ton arton tōn teknōn kai tois kynariois balein. hē de apekrithē kai legei autōi, kyrie, kai ta kynaria hypokatō tēs trapezēs esthiousin apo tōn psichiōn tōn paidiōn. kai eipen autēi, dia touton ton logon hypage, exelēlythen ek tēs thygatros sou to daimonion."
    [⟨"πρῶτον", "prōton",
      "Temporal adverb ('first', present in Mark 7:27 and absent in Matthew 15:26). Qualifies the command 'let the children be fed'.",
      ["first", "in the first place"]⟩,
     ⟨"κυνάριον", "kynarion",
      "κυναρίοις / κυνάρια, neuter plural diminutive of κύων. Used by Jesus in 7:27 and taken up by the woman in 7:28 in reference to crumbs under the table.",
      ["little dog", "household dog"]⟩,
     ⟨"λόγος", "logos",
      "λόγον, accusative masculine singular in διὰ τοῦτον τὸν λόγον ('because of this word/saying'). Names the stated reason Jesus tells her the demon has left her daughter.",
      ["word", "argument", "reply"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03, Alexandrinus 02)",
      "Preserve πρῶτον in 7:27 and διὰ τοῦτον τὸν λόγον in 7:29, while omitting ναί before κύριε in 7:28 (03, P45).",
      "Core verbal contest firmly established."⟩,
     ⟨"P45 (third century) / Codex Bezae (05)",
      "P45 is extant across Mark 7:25-30 supporting the concise Tyre dialogue; Bezae omits πρῶτον in 7:27, making Jesus' opening refusal starker.",
      "Early papyrus attestation alongside a notable Western omission."⟩]
    "Dialogue and exorcism at a distance in Tyre"
    "In a house in the region of Tyre where Jesus wanted no one to know he was there, a Greek Syrophoenician woman falls at his feet and debates with him for her daughter's release.",

  synopticAnchor "SRC.SE6.MARK.8.27-33" "Mark" "8:27-33"
    "Caesarea Philippi confession, suffering Son of Man, and rebuking Peter"
    "Ὑμεῖς δὲ τίνα με λέγετε εἶναι; ἀποκριθεὶς ὁ Πέτρος λέγει αὐτῷ· σὺ εἶ ὁ Χριστός … καὶ ἤρξατο διδάσκειν αὐτοὺς ὅτι δεῖ τὸν υἱὸν τοῦ ἀνθρώπου πολλὰ παθεῖν καὶ ἀποδοκιμασθῆναι … καὶ παρρησίᾳ τὸν λόγον ἐλάλει … Ὕπαγε ὀπίσω μου, σατανᾶ, ὅτι οὐ φρονεῖς τὰ τοῦ θεοῦ ἀλλὰ τὰ τῶν ἀνθρώπων."
    "Hymeis de tina me legete einai? apokritheis ho Petros legei autōi, sy ei ho Christos … kai ērxato didaskein autous hoti dei ton huion tou anthrōpou polla pathein kai apodokimasthēnai … kai parrēsiai ton logon elalei … Hypage opisō mou, satana, hoti ou phroneis ta tou theou alla ta tōn anthrōpōn."
    [⟨"Χριστός", "Christos",
      "Nominative masculine singular. Title spoken by Peter in 8:29, immediately followed by Jesus' instruction that the Son of Man must suffer and be rejected.",
      ["Messiah", "Christ", "Anointed One"]⟩,
     ⟨"ἀποδοκιμάζω", "apodokimazō",
      "ἀποδοκιμασθῆναι, aorist passive infinitive. Names rejection by the elders, chief priests, and scribes (the same Greek verb as LXX Psalm 117:22 / MT 118:22).",
      ["reject after scrutiny", "disqualify"]⟩,
     ⟨"παρρησία", "parrēsia",
      "παρρησίᾳ, dative feminine singular. Marks that Jesus spoke the word plainly/openly to the disciples in 8:32.",
      ["plainly", "openly", "frankly"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03, Alexandrinus 02)",
      "Unanimously transmit Peter's concise confession σὺ εἶ ὁ Χριστός without Matthew 16:17-19's Petrine rock-and-keys blessing, moving directly to the passion prediction and rebuke.",
      "High stability across Alexandrian and Byzantine witnesses."⟩,
     ⟨"Codex Bezae (05)",
      "Confirms the direct sequence from confession to public rebuke before the other disciples (ἰδὼν τοὺς μαθητὰς αὐτοῦ, 8:33).",
      "Consistent Western attestation."⟩]
    "Dialogue on identity, suffering prediction, and rebuke of Peter"
    "On the way to the villages of Caesarea Philippi, Jesus asks the disciples who people and they say he is, predicts his suffering, and rebukes Peter while looking at the other disciples.",

  synopticAnchor "SRC.SE6.MARK.9.14-29" "Mark" "9:14-29"
    "Father's cry 'I believe; help my unbelief' and prayer variant"
    "Τὸ Εἰ δύνῃ, πάντα δυνατὰ τῷ πιστεύοντι. εὐθὺς κράξας ὁ πατὴρ τοῦ παιδίου ἔλεγεν· πιστεύω· βοήθει μου τῇ ἀπιστίᾳ … Τοῦτο τὸ γένος ἐν οὐδενὶ δύναται ἐξελθεῖν εἰ μὴ ἐν προσευχῇ."
    "To Ei dynēi, panta dynata tōi pisteuonti. euthys kraxas ho patēr tou paidiou elegen, pisteuō; boēthei mou tēi apistiai … Touto to genos en oudeni dynatai exelthein ei mē en proseuchēi."
    [⟨"πιστεύω", "pisteuō",
      "Present active indicative, first singular. Spoken by the boy's father directly before his plea βοήθει μου τῇ ἀπιστίᾳ.",
      ["believe", "trust"]⟩,
     ⟨"βοηθέω", "boētheō",
      "βοήθει, present active imperative, second singular. Governs the dative τῇ ἀπιστίᾳ ('come to the aid of my unbelief').",
      ["help", "come to the aid of"]⟩,
     ⟨"ἀπιστία", "apistia",
      "ἀπιστίᾳ, dative feminine singular. Paired directly with πιστεύω in the father's cry just before Jesus commands the spirit to leave.",
      ["unbelief", "doubt", "wavering trust"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01*, Vaticanus 03)",
      "Ends 9:29 at ἐν προσευχῇ ('by prayer'), omitting καὶ νηστείᾳ ('and fasting'), and preserves the concise cry in 9:24 without μετὰ δακρύων or κύριε.",
      "Earliest Alexandrian witnesses favor the shorter wording in both 9:24 and 9:29."⟩,
     ⟨"Sinaiticus corrector (01²) / Alexandrinus (02) / Bezae (05)",
      "Add καὶ νηστείᾳ ('and fasting') in 9:29 and μετὰ δακρύων ('with tears') in 9:24; P45 survives fragmentarily across 9:18-29.",
      "Notable expansion variant in 9:29."⟩]
    "Exorcism narrative with dialogue on belief and prayer"
    "After the disciples fail to cast out a spirit while scribes argue with them, Jesus speaks with the boy's father in the crowd and later answers the disciples privately indoors.",

  synopticAnchor "SRC.SE6.MARK.9.33-42" "Mark" "9:33-42"
    "Embracing a child, welcoming the outside exorcist, and millstone warning"
    "εἴ τις θέλει πρῶτος εἶναι ἔσται πάντων ἔσχατος καὶ πάντων διάκονος … ὃς ἂν ἓν τῶν τοιούτων παιδίων δέξηται ἐπὶ τῷ ὀνόματί μου, ἐμὲ δέχεται … Μὴ κωλύετε αὐτόν … ὃς γὰρ οὐκ ἔστιν καθ’ ἡμῶν, ὑπὲρ ἡμῶν ἐστιν … καὶ ὃς ἂν σκανδαλίσῃ ἕνα τῶν μικρῶν τούτων τῶν πιστευόντων [εἰς ἐμέ], καλόν ἐστιν αὐτῷ μᾶλλον εἰ περίκειται μύλος ὀνικὸς περὶ τὸν τράχηλον αὐτοῦ καὶ βέβληται εἰς τὴν θάλασσαν."
    "ei tis thelei prōtos einai estai pantōn eschatos kai pantōn diakonos … hos an hen tōn toioutōn paidiōn dexētai epi tōi onomati mou, eme dechetai … Mē kōlyete auton … hos gar ouk estin kath’ hēmōn, hyper hēmōn estin … kai hos an skandalisēi hena tōn mikrōn toutōn tōn pisteuontōn [eis eme], kalon estin autōi mallon ei perikeitai mylos onikos peri ton trachēlon autou kai beblētai eis tēn thalassan."
    [⟨"ἐναγκαλίζομαι", "enankalizomai",
      "ἐναγκαλισάμενος in 9:36 (aorist middle participle, nominative masculine singular; unique to Mark here). Describes Jesus taking a child in his arms while addressing the disciples' argument over greatness.",
      ["take in one's arms", "embrace"]⟩,
     ⟨"κωλύω", "kōlyō",
      "μὴ κωλύετε, present active imperative, second plural. Commands the disciples not to stop a man casting out demons in Jesus' name who does not follow with them.",
      ["forbid", "hinder", "stop"]⟩,
     ⟨"σκανδαλίζω", "skandalizō",
      "σκανδαλίσῃ, aorist active subjunctive, third singular. Governs ἕνα τῶν μικρῶν τούτων ('one of these little ones') in the millstone warning of 9:42.",
      ["cause to stumble", "harm", "trap"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03)",
      "Reads first-person plural καθ’ ἡμῶν ... ὑπὲρ ἡμῶν in 9:40 (01, 03, 04, 032) and brackets εἰς ἐμέ in 9:42 (omitted by 01, 04*; included by 02, 03, 05, 032).",
      "The sayings on receiving a child, not stopping the outside exorcist, and the millstone warning are stable."⟩,
     ⟨"Codex Alexandrinus (02) / Bezae (05)",
      "Read second-person plural ὑμῶν in 9:40 while confirming both μὴ κωλύετε and the μύλος ὀνικός warning verbatim.",
      "Pronoun shift leaves the structure of the saying intact."⟩]
    "Indoor teaching on greatness, the outside exorcist, and little ones"
    "Inside a house in Capernaum, Jesus answers the Twelve's dispute over who was greatest and John's report of stopping an exorcist outside their group.",

  synopticAnchor "SRC.SE6.MARK.10.17-31" "Mark" "10:17-31"
    "Rich man, 'Why do you call me good?', and camel through a needle's eye"
    "Τί με λέγεις ἀγαθόν; οὐδεὶς ἀγαθὸς εἰ μὴ εἷς ὁ θεός … ὁ δὲ Ἰησοῦς ἐμβλέψας αὐτῷ ἠγάπησεν αὐτὸν καὶ εἶπεν αὐτῷ· ἕν σε ὑστερεῖ· ὕπαγε, ὅσα ἔχεις πώλησον καὶ δὸς [τοῖς] πτωχοῖς … εὐκοπώτερόν ἐστιν κάμηλον διὰ [τῆς] τρυμαλιᾶς [τῆς] ῥαφίδος διελθεῖν ἢ πλούσιον εἰς τὴν βασιλείαν τοῦ θεοῦ εἰσελθεῖν … παρὰ ἀνθρώποις ἀδύνατον, ἀλλ’ οὐ παρὰ θεῷ· πάντα γὰρ δυνατὰ παρὰ τῷ θεῷ."
    "Ti me legeis agathon? oudeis agathos ei mē heis ho theos … ho de Iēsous emblepsas autōi ēgapēsen auton kai eipen autōi, hen se hysterei; hypage, hosa echeis pōlēson kai dos [tois] ptōchois … eukopōteron estin kamēlon dia [tēs] trymalias [tēs] rhaphidos dielthein ē plousion eis tēn basileian tou theou eiselthein … para anthrōpois adynaton, all’ ou para theōi; panta gar dynata para tōi theōi."
    [⟨"ἀγαθός", "agathos",
      "ἀγαθόν / ἀγαθός in 10:18. Questioned by Jesus with οὐδεὶς ἀγαθὸς εἰ μὴ εἷς ὁ θεός ('no one is good except God alone'), whereas Matthew 19:17 reads 'Why do you ask me about what is good?'",
      ["good", "morally good"]⟩,
     ⟨"ἀγαπάω", "agapaō",
      "ἠγάπησεν, aorist active indicative, third singular (unique to Mark here). Reports that Jesus looked at the man and loved him before telling him to sell all he had and give to the poor.",
      ["love", "regard with affection"]⟩,
     ⟨"κάμηλος", "kamēlos",
      "κάμηλον, accusative singular. Paired with τρυμαλιᾶς τῆς ῥαφίδος ('eye of a sewing needle') in a proverb followed by the comment 'with humans it is impossible' (ἀδύνατον).",
      ["camel"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03)",
      "Preserve Τί με λέγεις ἀγαθόν; in 10:18 and the shorter reading in 10:24 (πῶς δύσκολόν ἐστιν εἰς τὴν βασιλείαν τοῦ θεοῦ εἰσελθεῖν, 01, 03, Δ) without the phrase 'for those who trust in riches'.",
      "Earliest Alexandrian manuscripts preserve the shorter wording in 10:24 alongside 10:18."⟩,
     ⟨"Codex Alexandrinus (02) / Bezae (05)",
      "Retain 10:18 and ἠγάπησεν while adding τοὺς πεποιθότας ἐπὶ τοῖς χρήμασιν ('for those who trust in riches') in 10:24.",
      "Well-documented qualifying variant in 10:24."⟩]
    "Roadside inquiry and teaching on wealth and entering the kingdom"
    "A wealthy man runs up on the road asking how to inherit eternal life; after he departs grieving, Jesus speaks to his astonished disciples about wealth and what is possible with God.",

  synopticAnchor "SRC.SE6.MARK.11.12-25" "Mark" "11:12-25"
    "The fruitless fig tree framing the temple disruption and prayer saying"
    "ὁ γὰρ καιρὸς οὐκ ἦν σύκων. καὶ ἀποκριθεὶς εἶπεν αὐτῇ· μηκέτι εἰς τὸν αἰῶνα ἐκ σοῦ μηδεὶς καρπὸν φάγοι … Οὐ γέγραπται ὅτι ὁ οἶκός μου οἶκος προσευχῆς κληθήσεται πᾶσιν τοῖς ἔθνεσιν; ὑμεῖς δὲ πεποιήκατε αὐτὸν σπήλαιον λῃστῶν … καὶ ὅταν στήκετε προσευχόμενοι, ἀφίετε εἴ τι ἔχετε κατά τινος"
    "ho gar kairos ouk ēn sykōn. kai apokritheis eipen autēi, mēketi eis ton aiōna ek sou mēdeis karpon phagoi … Ou gegraptai hoti ho oikos mou oikos proseuchēs klēthēsetai pasin tois ethnesin? hymeis de pepoiēkate auton spēlaion lēistōn … kai hotan stēkete proseuchomenoi, aphiete ei ti echete kata tinos"
    [⟨"καιρός", "kairos",
      "Nominative masculine singular in the narrator's aside ὁ γὰρ καιρὸς οὐκ ἦν σύκων ('for it was not the season for figs') just before Jesus speaks to the tree.",
      ["season", "appointed time"]⟩,
     ⟨"πᾶσιν τοῖς ἔθνεσιν", "pasin tois ethnesin",
      "Dative neuter plural quoting Isaiah 56:7 (retained in Mark 11:17, omitted in Matthew 21:13 and Luke 19:46). Names all nations as the stated scope of the house of prayer.",
      ["for all the nations", "for all Gentiles"]⟩,
     ⟨"ἀφίημι", "aphiēmi",
      "ἀφίετε, present active imperative, second plural. Instructs the disciples, when standing to pray, to forgive anything they hold against another.",
      ["forgive", "release"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03)",
      "Preserve the full intercalated structure (11:12-14, 15-19, 20-25), πᾶσιν τοῖς ἔθνεσιν, and close at 11:25 (01, 03, L, 032, Δ), omitting verse 26 assimilated from Matthew 6:15.",
      "High stability for the framed sequence and the full Isaiah 56:7 quotation."⟩,
     ⟨"Codex Alexandrinus (02) / Bezae (05)",
      "Confirm both the out-of-season parenthetical and πᾶσιν τοῖς ἔθνεσιν while appending verse 26 from Matthew 6:15.",
      "Secondary addition at 11:26 from Matthew 6:15; core passage intact."⟩]
    "Interwoven fig-tree and temple narrative followed by sayings on prayer"
    "Walking between Bethany and Jerusalem with his disciples, Jesus speaks against a leafy fig tree, clears the temple courts before the crowd and authorities, and teaches the disciples about faith and forgiveness when they see the withered tree.",

  synopticAnchor "SRC.SE6.MARK.12.28-34" "Mark" "12:28-34"
    "The Shema, the two love commands, and the scribe's reply"
    "Ἄκουε, Ἰσραήλ, κύριος ὁ θεὸς ἡμῶν κύριος εἷς ἐστιν, καὶ ἀγαπήσεις κύριον τὸν θεόν σου ἐξ ὅλης τῆς καρδίας σου … Ἀγαπήσεις τὸν πλησίον σου ὡς σεαυτόν … περισσότερόν ἐστιν πάντων τῶν ὁλοκαυτωμάτων καὶ θυσιῶν … Οὐ μακρὰν εἶ ἀπὸ τῆς βασιλείας τοῦ θεοῦ."
    "Akoue, Israēl, kyrios ho theos hēmōn kyrios heis estin, kai agapēseis kyrion ton theon sou ex holēs tēs kardias sou … Agapēseis ton plēsion sou hōs seauton … perissoteron estin pantōn tōn holokautōmatōn kai thysiōn … Ou makran ei apo tēs basileias tou theou."
    [⟨"εἷς", "heis",
      "Nominative masculine singular in Mark's unique inclusion of the Shema opening (Deuteronomy 6:4) prior to the command to love God.",
      ["one", "sole"]⟩,
     ⟨"διάνοια", "dianoia",
      "διανοίας in 12:30 (genitive feminine singular). Listed alongside heart, soul, and strength in Mark's rendering of Deuteronomy 6:5.",
      ["mind", "understanding", "intellect"]⟩,
     ⟨"νουνεχῶς", "nounechōs",
      "Adverb in 12:34 (New Testament hapax legomenon). Characterizes the scribe's reply affirming that loving God and neighbor is much more than burnt offerings and sacrifices.",
      ["wisely", "intelligently", "discerningly"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03, Alexandrinus 02)",
      "Unanimously transmit the full Shema opening in 12:29, the scribe's collegial agreement in 12:32-33, and Jesus' commendation in 12:34.",
      "High stability across all major uncials."⟩,
     ⟨"P45 (third century) / Codex Bezae (05)",
      "P45 ends its extant Mark portion at 12:28 (preserving the scribe's respectful approach), while Bezae attests the complete non-hostile exchange.",
      "Consistent early witness to Mark's sympathetic scribe."⟩]
    "Temple dialogue on the foremost commandment"
    "A scribe who heard Jesus answer well asks which commandment is first of all; after the scribe agrees with Jesus' reply, Jesus tells him he is not far from the kingdom of God.",

  synopticAnchor "SRC.SE6.MARK.12.41-44" "Mark" "12:41-44"
    "The poor widow's two small coins at the temple treasury"
    "καὶ ἐλθοῦσα μία χήρα πτωχὴ ἔβαλεν λεπτὰ δύο, ὅ ἐστιν κοδράντης … ἡ χήρα αὕτη ἡ πτωχὴ πλεῖον πάντων ἔβαλεν τῶν βαλλόντων εἰς τὸ γαζοφυλάκιον· πάντες γὰρ ἐκ τοῦ περισσεύοντος αὐτοῖς ἔβαλον, αὕτη δὲ ἐκ τῆς ὑστερήσεως αὐτῆς πάντα ὅσα εἶχεν ἔβαλεν, ὅλον τὸν βίον αὐτῆς."
    "kai elthousa mia chēra ptōchē ebalen lepta dyo, ho estin kodrantēs … hē chēra hautē hē ptōchē pleion pantōn ebalen tōn ballontōn eis to gazophylakion; pantes gar ek tou perisseuontos autois ebalon, hautē de ek tēs hysterēseōs autēs panta hosa eichen ebalen, holon ton bion autēs."
    [⟨"λεπτόν", "lepton",
      "λεπτά, accusative neuter plural (glossed for Roman readers as one κοδράντης). Smallest bronze coin in circulation.",
      ["lepton", "tiny copper coin"]⟩,
     ⟨"ὑστέρησις", "hysterēsis",
      "ὑστερήσεως, genitive feminine singular. Material lack or want, contrasted with the rich giving from their surplus (περισσεύοντος).",
      ["poverty", "destitution", "lack"]⟩,
     ⟨"βίος", "bios",
      "βίον, accusative masculine singular in ὅλον τὸν βίον αὐτῆς ('her whole livelihood'). Placed immediately after 12:40 ('devouring widows' houses') and before 13:2 (the temple's coming ruin).",
      ["livelihood", "means of subsistence", "life"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03, Alexandrinus 02)",
      "Unanimously preserve ὅλον τὸν βίον αὐτῆς and the tight literary placement between 12:40's indictment of devouring widows' houses and 13:1-2's temple doom oracle.",
      "Uncontested text and structural framing."⟩,
     ⟨"Codex Bezae (05)",
      "Attests λεπτὰ δύο, ὑστερήσεως, and ὅλον τὸν βίον αὐτῆς in identical narrative sequence.",
      "Full agreement between Alexandrian and Western witnesses."⟩]
    "Temple treasury observation placed between 12:40 and 13:1-2"
    "Seated opposite the temple treasury right after warning against scribes who devour widows' houses, Jesus summons his disciples and comments on a poor widow placing two lepta in the box.",

  synopticAnchor "SRC.SE6.MARK.15.33-41" "Mark" "15:33-41"
    "Cry from Psalm 22, torn curtain, centurion's remark, and watching women"
    "Ελωι ελωι λεμα σαβαχθανι; ὅ ἐστιν μεθερμηνευόμενον· ὁ θεός μου ὁ θεός μου, εἰς τί ἐγκατέλιπές με; … Καὶ τὸ καταπέτασμα τοῦ ναοῦ ἐσχίσθη εἰς δύο ἀπ’ ἄνωθεν ἕως κάτω … Ἀληθῶς οὗτος ὁ ἄνθρωπος υἱὸς θεοῦ ἦν. Ἦσαν δὲ καὶ γυναῖκες ἀπὸ μακρόθεν θεωροῦσαι, ἐν αἷς καὶ Μαρία ἡ Μαγδαληνὴ καὶ Μαρία ἡ Ἰακώβου τοῦ μικροῦ καὶ Ἰωσῆτος μήτηρ καὶ Σαλώμη"
    "Elōi elōi lema sabachthani? ho estin methermēneuomenon, ho theos mou ho theos mou, eis ti enkatelipes me? … Kai to katapetasma tou naou eschisthē eis dyo ap’ anōthen heōs katō … Alēthōs houtos ho anthrōpos huios theou ēn. Ēsan de kai gynaikes apo makrothen theōrousai, en hais kai Maria hē Magdalēnē kai Maria hē Iakōbou tou mikrou kai Iōsētos mētēr kai Salōmē"
    [⟨"ἐγκαταλείπω", "enkataleipō",
      "ἐγκατέλιπές, aorist active indicative, second singular. 'You have forsaken me,' translating Aramaic lema sabachthani (Psalm 22:1) as Mark's sole spoken cross saying.",
      ["forsake", "abandon", "leave behind"]⟩,
     ⟨"σχίζω", "schizō",
      "ἐσχίσθη, aorist passive indicative, third singular. Reports the temple curtain torn in two from top to bottom (compare σχιζομένους at the baptism in Mark 1:10).",
      ["be torn", "be split apart"]⟩,
     ⟨"υἱὸς θεοῦ", "huios theou",
      "Anarthrous nominative masculine singular spoken by the centurion standing opposite Jesus. Grammatically admits definite ('the Son of God') or indefinite ('a son of God') translation.",
      ["Son of God", "a son of God"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03, Alexandrinus 02)",
      "Preserve Ελωι ... λεμα σαβαχθανι, ἐγκατέλιπές με, the torn curtain, the centurion's anarthrous υἱὸς θεοῦ, and the named Galilean women who followed and supported Jesus (15:40-41).",
      "Strongest Alexandrian support for the unsoftened cry of abandonment."⟩,
     ⟨"Codex Bezae (05) / Old Latin (c, i, k)",
      "Replace ἐγκατέλιπές με ('forsaken me') with ὠνείδισάς με ('reproached me') in 15:34.",
      "Notable Western lexical variant in 15:34."⟩]
    "Crucifixion death scene with Psalm 22 cry and witnesses"
    "At the ninth hour in darkness at Golgotha, Jesus cries out to God while bystanders, a Roman centurion facing him, and named women watching from a distance witness his death.",

  -- =========================================================================
  -- 3. Gospel of Luke (17 anchors)
  -- =========================================================================

  synopticAnchor "SRC.SE6.LUKE.1.26-38" "Luke" "1:26-38"
    "Gabriel's announcement to Mary and her reply"
    "Χαῖρε, κεχαριτωμένη, ὁ κύριος μετὰ σοῦ … Πῶς ἔσται τοῦτο, ἐπεὶ ἄνδρα οὐ γινώσκω; … Πνεῦμα ἅγιον ἐπελεύσεται ἐπὶ σὲ καὶ δύναμις ὑψίστου ἐπισκιάσει σοι … Ἰδοὺ ἡ δούλη κυρίου· γένοιτό μοι κατὰ τὸ ῥῆμά σου."
    "Chaire, kecharitōmenē, ho kyrios meta sou … Pōs estai touto, epei andra ou ginōskō? … Pneuma hagion epeleusetai epi se kai dynamis hypsistou episkiasei soi … Idou hē doulē kyriou; genoito moi kata to rhēma sou."
    [⟨"χαριτόω", "charitoō",
      "κεχαριτωμένη, perfect passive participle, vocative feminine singular. 'Favored/graced one' (occurring elsewhere in the New Testament only at Ephesians 1:6).",
      ["highly favored", "graced", "endowed with grace"]⟩,
     ⟨"ἐπισκιάζω", "episkiazō",
      "ἐπισκιάσει, future active indicative, third singular. 'Overshadow,' the same verb used of the cloud covering the tabernacle in LXX Exodus 40:35.",
      ["overshadow", "envelop with presence"]⟩,
     ⟨"γίνομαι", "ginomai",
      "γένοιτό, aorist middle optative, third singular (optative of wish). Expresses Mary's willing reply ('may it happen to me according to your word') after asking how this can occur.",
      ["let it be", "may it happen"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03)",
      "Ends 1:28 at ὁ κύριος μετὰ σοῦ (01, 03, L, 032, omitting εὐλογημένη σὺ ἐν γυναιξίν assimilated from 1:42 in 02, 04, 05, Byzantine) and preserves Mary's question and volitive optative.",
      "High stability for the annunciation dialogue and consent."⟩,
     ⟨"Codex Alexandrinus (02) / Bezae (05)",
      "Confirm Mary's question (1:34) and willing assent (1:38) while incorporating the 1:42 blessing phrase into 1:28.",
      "Minor liturgical assimilation in 1:28; consent clause identical."⟩]
    "Birth announcement dialogue"
    "The angel Gabriel speaks to Mary, a betrothed virgin in Nazareth, answers her question in 1:34, and receives her reply in 1:38.",

  synopticAnchor "SRC.SE6.LUKE.2.1-14" "Luke" "2:1-14"
    "Caesar Augustus's census, manger birth, and angelic announcement to shepherds"
    "Ἐγένετο δὲ ἐν ταῖς ἡμέραις ἐκείναις ἐξῆλθεν δόγμα παρὰ Καίσαρος Αὐγούστου ἀπογράφεσθαι πᾶσαν τὴν οἰκουμένην. αὕτη ἀπογραφὴ πρώτη ἐγένετο ἡγεμονεύοντος τῆς Συρίας Κυρηνίου … ἀνέκλινεν αὐτὸν ἐν φάτνῃ … ἐτέχθη ὑμῖν σήμερον σωτὴρ ὅς ἐστιν χριστὸς κύριος … Δόξα ἐν ὑψίστοις θεῷ καὶ ἐπὶ γῆς εἰρήνη ἐν ἀνθρώποις εὐδοκίας."
    "Egeneto de en tais hēmerais ekeinais exēlthen dogma para Kaisaros Augoustou apographesthai pasan tēn oikoumenēn. hautē apographē prōtē egeneto hēgemoneuontos tēs Syrias Kyrēniou … aneklinen auton en phatnēi … etechthē hymin sēmeron sōtēr hos estin christos kyrios … Doxa en hypsistois theōi kai epi gēs eirēnē en anthrōpois eudokias."
    [⟨"ἀπογραφή", "apographē",
      "Nominative feminine singular with πρώτη ('first', also debated as comparative 'before'). Enrollment linked to Quirinius as governor of Syria, where Josephus dates Quirinius's census to 6 CE after Herod's death in 4 BCE.",
      ["census", "tax registration", "enrollment"]⟩,
     ⟨"σωτήρ", "sōtēr",
      "Nominative masculine singular paired with εἰρήνη ('peace') and εὐαγγελίζομαι (2:10); these same Greek terms appear in Roman inscriptions honoring Augustus.",
      ["savior", "deliverer"]⟩,
     ⟨"εὐδοκία", "eudokia",
      "εὐδοκίας, genitive feminine singular ('people of his good pleasure/favor', paralleling Qumran Hebrew anshê rāṣôn).",
      ["good pleasure", "divine favor", "goodwill"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01*, Vaticanus 03*, Alexandrinus 02, Bezae 05)",
      "Strongly support genitive εὐδοκίας in 2:14 (01*, 02, 03*, 05, 032) against later nominative εὐδοκία (01², 03³, Byzantine); P4 (late second/early third century) survives fragmentarily at 2:1 and 2:6-7.",
      "Earliest papyrus and uncial witnesses confirm both the census reference and genitive εὐδοκίας."⟩,
     ⟨"Codex Bezae (05)",
      "Preserves the Quirinius synchronization in 2:2 and genitive εὐδοκίας in 2:14 alongside Alexandrian codices.",
      "Alexandrian and Western agreement on key phrasing."⟩]
    "Birth narrative set under Roman census with angelic announcement"
    "The narrator places Jesus' birth in Bethlehem during Augustus's decree; an angel and heavenly host announce the child's birth to shepherds keeping watch in nearby fields.",

  synopticAnchor "SRC.SE6.LUKE.3.7-14" "Luke" "3:7-14"
    "John the Baptist's instructions to crowds, tax collectors, and soldiers"
    "ποιήσατε οὖν καρποὺς ἀξίους τῆς μετανοίας … Ὁ ἔχων δύο χιτῶνας μεταδότω τῷ μὴ ἔχοντι, καὶ ὁ ἔχων βρώματα ὁμοίως ποιείτω … Μηδὲν πλέον παρὰ τὸ διατεταγμένον ὑμῖν πράσσετε … Μηδένα διασείσητε μηδὲ συκοφαντήσητε, καὶ ἀρκεῖσθε τοῖς ὀψωνίοις ὑμῶν."
    "poiēsate oun karpous axious tēs metanoias … Ho echōn dyo chitōnas metadotō tōi mē echonti, kai ho echōn brōmata homoiōs poieitō … Mēden pleon para to diatetagmenon hymin prassete … Mēdena diaseisēte mēde sykophantēsēte, kai arkeisthe tois opsōniois hymōn."
    [⟨"μεταδίδωμι", "metadidōmi",
      "μεταδότω, aorist active imperative, third singular. Directs anyone with two tunics or food to share with someone who has none.",
      ["share", "give a portion to"]⟩,
     ⟨"διασείω", "diaseiō",
      "διασείσητε, aorist active subjunctive, second plural (New Testament hapax legomenon). Extorting money by physical intimidation or violence, prohibited to soldiers (3:14).",
      ["extort by threat", "shake down", "intimidate"]⟩,
     ⟨"συκοφαντέω", "sykophanteō",
      "συκοφαντήσητε, aorist active subjunctive, second plural. Extorting through false accusation (the same verb used by Zacchaeus in Luke 19:8).",
      ["extort by false accusation", "defraud"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03, Alexandrinus 02)",
      "Unanimously attest Luke's distinctive three-part ethical dialogue with crowds, tax collectors, and soldiers in 3:10-14.",
      "High manuscript stability."⟩,
     ⟨"P4 (late second/early third century) / Codex Bezae (05)",
      "P4 preserves Luke 3:8-14 directly, providing early papyrus support for John's commands on sharing and avoiding extortion alongside Bezae.",
      "Very early papyrus and Western attestation."⟩]
    "Question-and-answer instructions on repentance"
    "At the Jordan, John answers crowds, tax collectors, and soldiers who each ask what they should do to bear fruits worthy of repentance.",

  synopticAnchor "SRC.SE6.LUKE.4.22-30" "Luke" "4:22-30"
    "Nazareth synagogue dispute citing Elijah and Elisha"
    "πολλαὶ χῆραι ἦσαν ἐν ταῖς ἡμέραις Ἠλίου ἐν τῷ Ἰσραήλ … καὶ πρὸς οὐδεμίαν αὐτῶν ἐπέμφθη Ἠλίας εἰ μὴ εἰς Σάρεπτα τῆς Σιδωνίας πρὸς γυναῖκα χήραν. καὶ πολλοὶ λεπροὶ ἦσαν ἐν τῷ Ἰσραὴλ ἐπὶ Ἐλισαίου τοῦ προφήτου, καὶ οὐδεὶς αὐτῶν ἐκαθαρίσθη εἰ μὴ Ναιμὰν ὁ Σύρος. καὶ ἐπλήσθησαν πάντες θυμοῦ ἐν τῇ συναγωγῇ ἀκούοντες ταῦτα"
    "pollai chērai ēsan en tais hēmerais Ēliou en tōi Israēl … kai pros oudemian autōn epemphthē Ēlias ei mē eis Sarepta tēs Sidōnias pros gynaika chēran. kai polloi leproi ēsan en tōi Israēl epi Elisaiou tou prophētou, kai oudeis autōn ekatharisthē ei mē Naiman ho Syros. kai eplēsthēsan pantes thymou en tēi synagōgēi akouontes tauta"
    [⟨"θυμός", "thymos",
      "θυμοῦ, genitive masculine singular. Anger that fills those in the synagogue after Jesus cites the widow of Zarephath and Naaman the Syrian.",
      ["wrath", "fury", "rage"]⟩,
     ⟨"κατακρημνίζω", "katakrēmnizō",
      "κατακρημνίσαι in 4:29 (aorist active infinitive, New Testament hapax legomenon). Names the crowd's intent to throw Jesus down from the brow of the hill.",
      ["throw down off a cliff", "hurl headlong"]⟩,
     ⟨"εἰ μή", "ei mē",
      "Exceptive construction ('except / only') restricting both the Elijah sending (1 Kings 17) and Elisha cleansing (2 Kings 5) to non-Israelites.",
      ["except", "but only"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03, Alexandrinus 02)",
      "Unanimously preserve the shift from amazement at Jesus' words (4:22) to driving him toward the cliff (4:28-29) after citing 1 Kings 17 and 2 Kings 5.",
      "High stability across major Greek uncials; P75 is lacunose across 4:3-33."⟩,
     ⟨"P4 (late second/early third century) / Codex Bezae (05)",
      "P4 preserves 4:29-30 fragmentarily alongside Bezae's full text of the synagogue confrontation and escape.",
      "Early papyrus and Western support for the climax."⟩]
    "Hometown synagogue speech and rejection narrative"
    "After reading Isaiah 61 in the Nazareth synagogue (4:18-19), Jesus responds to hometown hearers by citing Elijah's visit to Zarephath and Elisha's cleansing of Naaman.",

  synopticAnchor "SRC.SE6.LUKE.6.20-26" "Luke" "6:20-26"
    "Sermon on the Plain: blessings on the poor and woes on the rich"
    "Μακάριοι οἱ πτωχοί, ὅτι ὑμετέρα ἐστὶν ἡ βασιλεία τοῦ θεοῦ. μακάριοι οἱ πεινῶντες νῦν, ὅτι χορτασθήσεσθε … Πλὴν οὐαὶ ὑμῖν τοῖς πλουσίοις, ὅτι ἀπέχετε τὴν παράκλησιν ὑμῶν. οὐαὶ ὑμῖν, οἱ ἐμπεπλησμένοι νῦν, ὅτι πεινάσετε."
    "Makarioi hoi ptōchoi, hoti hymetera estin hē basileia tou theou. makarioi hoi peinōntes nyn, hoti chortasthēsesthe … Plēn ouai hymin tois plousiois, hoti apechete tēn paraklēsin hymōn. ouai hymin, hoi empeplēsmenoi nyn, hoti peinasete."
    [⟨"πτωχός", "ptōchos",
      "πτωχοί, nominative masculine plural without Matthew 5:3's qualifier τῷ πνεύματι. Paired with those who are hungry now (πεινῶντες νῦν) and weeping now.",
      ["poor", "destitute", "impoverished"]⟩,
     ⟨"πλούσιος", "plousios",
      "πλουσίοις, dative masculine plural after οὐαί ('woe'), with ἀπέχετε (a commercial receipt verb) stating they have already received their consolation.",
      ["rich", "wealthy"]⟩,
     ⟨"νῦν", "nyn",
      "Temporal adverb ('now') contrasting present hunger and fullness (6:21, 25) with future reversal.",
      ["now", "at present"]⟩]
    [⟨"NA28 / SBLGNT (P75, Sinaiticus 01, Vaticanus 03, Alexandrinus 02)",
      "Unanimously preserve Luke's stark unqualified οἱ πτωχοί and the four matched economic and social woes in 6:24-26.",
      "Earliest papyrus (P75) and uncial codices fully aligned."⟩,
     ⟨"Codex Bezae (05)",
      "Confirms the symmetry of four second-person blessings and four second-person woes.",
      "Uncontested across Alexandrian and Western lines."⟩]
    "Matched blessings and woes in the Sermon on the Plain"
    "Looking up at his disciples on a level place with a large crowd from Judea, Jerusalem, Tyre, and Sidon present (6:17, 20), Jesus pronounces four blessings and four matching woes.",

  synopticAnchor "SRC.SE6.LUKE.7.36-50" "Luke" "7:36-50"
    "The weeping woman at Simon's dinner and the two-debtors parable"
    "Βλέπεις ταύτην τὴν γυναῖκα; εἰσῆλθόν σου εἰς τὴν οἰκίαν, ὕδωρ μοι ἐπὶ πόδας οὐκ ἔδωκας· αὕτη δὲ τοῖς δάκρυσιν ἔβρεξέν μου τοὺς πόδας … οὗ χάριν λέγω σοι, ἀφέωνται αἱ ἁμαρτίαι αὐτῆς αἱ πολλαί, ὅτι ἠγάπησεν πολύ· ᾧ δὲ ὀλίγον ἀφίεται, ὀλίγον ἀγαπᾷ. εἶπεν δὲ αὐτῇ· ἀφέωνταί σου αἱ ἁμαρτίαι."
    "Blepeis tautēn tēn gynaika? eisēlthon sou eis tēn oikian, hydōr moi epi podas ouk edōkas; hautē de tois dakrysin ebrexen mou tous podas … hou charin legō soi, apheōntai hai hamartiai autēs hai pollai, hoti ēgapēsen poly; hōi de oligon aphietai, oligon agapai. eipen de autēi, apheōntai sou hai hamartiai."
    [⟨"ἀφίημι", "aphiēmi",
      "ἀφέωνται, perfect passive indicative, third plural. States that her many sins stand forgiven, repeated directly to the woman in 7:48.",
      ["have been forgiven", "stand released"]⟩,
     ⟨"ὅτι", "hoti",
      "Conjunction in ἀφέωνται ... ὅτι ἠγάπησεν πολύ; grammatically open to evidential ('as evidenced by the fact that she loved much') or causal ('because she loved much') construal.",
      ["for", "because", "as shown by"]⟩,
     ⟨"βλέπω", "blepō",
      "Βλέπεις, present active indicative, second singular ('Do you see this woman?'). Introduces Jesus' point-by-point contrast between Simon's omissions and the woman's hospitality.",
      ["see", "perceive", "recognize"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03, Alexandrinus 02)",
      "Preserve the complete symposium narrative, the two-debtors parable (7:41-43), perfect passive ἀφέωνται, and closing declaration ἡ πίστις σου σέσωκέν σε (7:50).",
      "High textual stability across major witnesses."⟩,
     ⟨"P75 (early third century) / Codex Bezae (05)",
      "P75 survives across 7:35-39, 41-43, and 46-50 alongside Bezae's full text, jointly corroborating ἀφέωνται ... ὅτι ἠγάπησεν πολύ.",
      "Early papyrus and Western corroboration."⟩]
    "Dinner scene with embedded two-debtors parable"
    "Dining at the house of Simon the Pharisee, Jesus answers Simon's unspoken objection to an unnamed woman weeping at his feet, then speaks directly to the woman.",

  synopticAnchor "SRC.SE6.LUKE.8.1-3" "Luke" "8:1-3"
    "Galilean women accompanying and supporting Jesus' group"
    "καὶ οἱ δώδεκα σὺν αὐτῷ, καὶ γυναῖκές τινες αἳ ἦσαν τεθεραπευμέναι ἀπὸ πνευμάτων πονηρῶν καὶ ἀσθενειῶν, Μαρία ἡ καλουμένη Μαγδαληνή … καὶ Ἰωάννα γυνὴ Χουζᾶ ἐπιτρόπου Ἡρῴδου καὶ Σουσάννα καὶ ἕτεραι πολλαί, αἵτινες διηκόνουν αὐτοῖς ἐκ τῶν ὑπαρχόντων αὐταῖς."
    "kai hoi dōdeka syn autōi, kai gynaikes tines hai ēsan tetherapeumenai apo pneumatōn ponērōn kai astheneiōn, Maria hē kaloumenē Magdalēnē … kai Iōanna gynē Chouza epitropou Hērōidou kai Sousanna kai heterai pollai, haitines diēkonoun autois ek tōn hyparchontōn autais."
    [⟨"διακονέω", "diakoneō",
      "διηκόνουν, imperfect active indicative, third plural. Denotes ongoing support or service funded ἐκ τῶν ὑπαρχόντων αὐταῖς ('out of their own resources').",
      ["provide for", "serve", "support financially"]⟩,
     ⟨"ὑπάρχοντα", "hyparchonta",
      "ὑπαρχόντων, present active participle, genitive neuter plural. Possessions or financial resources belonging to the named women.",
      ["resources", "property", "financial means"]⟩,
     ⟨"ἐπίτροπος", "epitropos",
      "ἐπιτρόπου, genitive masculine singular. Estate manager or steward of Herod Antipas, linking Joanna directly to the Herodian court.",
      ["steward", "financial manager", "administrator"]⟩]
    [⟨"NA28 / SBLGNT (P75, Sinaiticus 01, Alexandrinus 02)",
      "Read plural αὐτοῖς ('them', P75, 01, 02, L, 032) in 8:3, indicating that the named women funded Jesus and the Twelve together.",
      "Earliest papyrus and major uncial support for plural αὐτοῖς."⟩,
     ⟨"Vaticanus (03) / Codex Bezae (05)",
      "Read singular αὐτῷ ('him') in 8:3 while fully preserving Mary Magdalene, Joanna, Susanna, and 'many other women' as traveling supporters.",
      "Pronoun variation leaves female financial support fully attested."⟩]
    "Travel summary naming women who accompanied and supported Jesus"
    "The narrator summarizes Jesus' preaching tour through towns and villages, naming the Twelve and several women who traveled with and funded the group.",

  synopticAnchor "SRC.SE6.LUKE.9.51-56" "Luke" "9:51-56"
    "James and John ask to call down fire on a Samaritan village"
    "Κύριε, θέλεις εἴπωμεν πῦρ καταβῆναι ἀπὸ τοῦ οὐρανοῦ καὶ ἀναλῶσαι αὐτούς; στραφεὶς δὲ ἐπετίμησεν αὐτοῖς. καὶ ἐπορεύθησαν εἰς ἑτέραν κώμην."
    "Kyrie, theleis eipōmen pyr katabēnai apo tou ouranou kai analōsai autous? strapheis de epetimēsen autois. kai eporeuthēsan eis heteran kōmēn."
    [⟨"ἀναλίσκω", "analiskō",
      "ἀναλῶσαι, aorist active infinitive. 'To consume' by fire from heaven, echoing the language of 2 Kings 1:10-12.",
      ["consume", "destroy", "annihilate"]⟩,
     ⟨"ἐπιτιμάω", "epitimaō",
      "ἐπετίμησεν, aorist active indicative, third singular. Reports that Jesus turned and rebuked James and John.",
      ["rebuke", "reprimand sternly"]⟩,
     ⟨"κώμη", "kōmē",
      "κώμην, accusative feminine singular. Destination to which the group moves on after the first Samaritan village refuses to receive Jesus.",
      ["village", "settlement"]⟩]
    [⟨"NA28 / SBLGNT (P45, P75, Sinaiticus 01, Vaticanus 03)",
      "Retain the concise wording without ὡς καὶ Ἠλίας ἐποίησεν (9:54) and without the explanatory glosses 'you do not know what spirit you are of; the Son of Man came not to destroy human lives but to save them' (9:55-56).",
      "Strongest early papyrus and Alexandrian attestation for the concise rebuke."⟩,
     ⟨"Codex Bezae (05) / Byzantine witnesses",
      "D adds 'you do not know what spirit you are of' in 9:55, and later Byzantine/Old Latin manuscripts add the 'Elijah' reference and 'Son of Man came to save' rationale.",
      "Classic Western-Byzantine explanatory expansion."⟩]
    "Travel-narrative episode at a Samaritan village"
    "At the opening of the journey toward Jerusalem, a Samaritan village declines to receive Jesus; James and John propose calling fire down from heaven, and Jesus rebukes them.",

  synopticAnchor "SRC.SE6.LUKE.10.38-42" "Luke" "10:38-42"
    "Mary listening at Jesus' feet and Martha's hosting"
    "Μαριάμ, ἣ καὶ παρακαθεσθεῖσα πρὸς τοὺς πόδας τοῦ κυρίου ἤκουεν τὸν λόγον αὐτοῦ … Μάρθα Μάρθα, μεριμνᾷς καὶ θορυβάζῃ περὶ πολλά, ὀλίγων δέ ἐστιν χρεία ἢ ἑνός· Μαριὰμ γὰρ τὴν ἀγαθὴν μερίδα ἐξελέξατο ἥτις οὐκ ἀφαιρεθήσεται αὐτῆς."
    "Mariam, hē kai parakathestheisa pros tous podas tou kyriou ēkouen ton logon autou … Martha Martha, merimnais kai thorybazēi peri polla, oligōn de estin chreia ē henos; Mariam gar tēn agathēn merida exelexato hētis ouk aphairethēsetai autēs."
    [⟨"παρακαθέζομαι", "parakathezomai",
      "παρακαθεσθεῖσα, aorist passive participle, nominative feminine singular. Sitting 'at the feet' (πρὸς τοὺς πόδας), the recognized posture of a Torah student (compare Acts 22:3).",
      ["sit beside", "take a student's seat"]⟩,
     ⟨"μερίς", "meris",
      "μερίδα, accusative feminine singular in τὴν ἀγαθὴν μερίδα ('the good portion'), followed by the future passive promise οὐκ ἀφαιρεθήσεται ('will not be taken away').",
      ["portion", "share", "part"]⟩,
     ⟨"θορυβάζω", "thorybazō",
      "θορυβάζῃ, present middle/passive indicative, second singular (New Testament hapax legomenon). Paired with μεριμνᾷς ('you are anxious') over many things (περὶ πολλά).",
      ["be troubled", "be distracted", "be flustered"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03)",
      "Read the harder, nuanced clause ὀλίγων δέ ἐστιν χρεία ἢ ἑνός ('few things are needed, or indeed only one', 01, 03, 04², L) in 10:42.",
      "Major textual crux well preserved in fourth-century Alexandrian codices."⟩,
     ⟨"P45 / P75 (third century) / Codex Bezae (05)",
      "P45, P75, 02, 04*, and 032 read the simpler ἑνὸς δέ ἐστιν χρεία ('only one thing is needed'), whereas Bezae omits μεριμνᾷς ... ἢ ἑνός altogether.",
      "Three ancient textual forms of 10:41-42; Jesus' closing affirmation of Mary's chosen portion is stable in all."⟩]
    "Household visit and pronouncement story"
    "After Martha welcomes Jesus into her home and asks him to tell Mary to help serve, Jesus answers Martha by defending Mary's choice to sit and listen to his word.",

  synopticAnchor "SRC.SE6.LUKE.11.37-54" "Luke" "11:37-54"
    "Six woes at a Pharisee's table against Pharisees and legal experts"
    "ἀλλὰ οὐαὶ ὑμῖν τοῖς Φαρισαίοις, ὅτι ἀποδεκατοῦτε τὸ ἡδύοσμον καὶ τὸ πήγανον καὶ πᾶν λάχανον, καὶ παρέρχεσθε τὴν κρίσιν καὶ τὴν ἀγάπην τοῦ θεοῦ … Καὶ ὑμῖν τοῖς νομικοῖς οὐαί, ὅτι φορτίζετε τοὺς ἀνθρώπους φορτία δυσβάστακτα, καὶ αὐτοὶ ἑνὶ τῶν δακτύλων ὑμῶν οὐ προσψαύετε τοῖς φορτίοις … οὐαὶ ὑμῖν τοῖς νομικοῖς, ὅτι ἤρατε τὴν κλεῖδα τῆς γνώσεως"
    "alla ouai hymin tois Pharisaiois, hoti apodekatoute to hēdyosmon kai to pēganon kai pan lachanon, kai parercheste tēn krisin kai tēn agapēn tou theou … Kai hymin tois nomikois ouai, hoti phortizete tous anthrōpous phortia dysbastakta, kai autoi heni tōn daktylōn hymōn ou prospsauete tois phortiois … ouai hymin tois nomikois, hoti ērate tēn kleida tēs gnōseōs"
    [⟨"φορτίζω", "phortizō",
      "φορτίζετε, present active indicative, second plural governing φορτία δυσβάστακτα ('burdens hard to bear'), contrasted with not touching the burdens with a single finger.",
      ["load with burdens", "weigh down"]⟩,
     ⟨"κλεὶς τῆς γνώσεως", "kleis tēs gnōseōs",
      "Accusative feminine singular plus genitive feminine singular. Object of ἤρατε ('you took away') in the final woe to the νομικοί ('legal experts').",
      ["key of knowledge", "access to understanding"]⟩,
     ⟨"κρίσις", "krisis",
      "κρίσιν, accusative feminine singular paired with τὴν ἀγάπην τοῦ θεοῦ ('justice and the love of God'), contrasted with tithing mint, rue, and every herb.",
      ["justice", "right judgment"]⟩]
    [⟨"NA28 / SBLGNT (P45, P75, Sinaiticus 01, Vaticanus 03)",
      "Preserve six balanced woes (three to Pharisees, three to legal experts) delivered at a dinner table, including ἤρατε τὴν κλεῖδα τῆς γνώσεως (P75, 01, 02, 03).",
      "Strong papyrus and uncial support across 11:37-54."⟩,
     ⟨"Codex Bezae (05)",
      "Reads ἐκρύψατε ('you hid') instead of ἤρατε ('you took away') in 11:52 and sharpens the concluding scribal ambush in 11:53-54.",
      "Minor Western lexical variant; six-woe structure intact."⟩]
    "Dinner dispute and six woes"
    "Dining in a Pharisee's house after his host notices he did not wash before the meal, Jesus delivers three woes to Pharisees and, after a legal expert protests, three woes to legal experts.",

  synopticAnchor "SRC.SE6.LUKE.12.13-21" "Luke" "12:13-21"
    "Refusing an inheritance dispute and the parable of the rich fool"
    "Ὁρᾶτε καὶ φυλάσσεσθε ἀπὸ πάσης πλεονεξίας, ὅτι οὐκ ἐν τῷ περισσεύειν τινὶ ἡ ζωὴ αὐτοῦ ἐστιν ἐκ τῶν ὑπαρχόντων αὐτῷ … καθελῶ μου τὰς ἀποθήκας καὶ μείζονας οἰκοδομήσω … Ἄφρων, ταύτῃ τῇ νυκτὶ τὴν ψυχήν σου ἀπαιτοῦσιν ἀπὸ σοῦ· ἃ δὲ ἡτοίμασας, τίνι ἔσται; οὕτως ὁ θησαυρίζων ἑαυτῷ καὶ μὴ εἰς θεὸν πλουτῶν."
    "Horate kai phylassesthe apo pasēs pleonexias, hoti ouk en tōi perisseuein tini hē zōē autou estin ek tōn hyparchontōn autōi … kathelō mou tas apothēkas kai meizonas oikodomēsō … Aphrōn, tautēi tēi nykti tēn psychēn sou apaitousin apo sou; ha de hētoimasas, tini estai? houtōs ho thēsaurizōn heautōi kai mē eis theon ploutōn."
    [⟨"πλεονεξία", "pleonexia",
      "πλεονεξίας, genitive feminine singular after πάσης ('every kind of greed'). Followed by the statement that one's life does not consist in an abundance of possessions.",
      ["greed", "covetousness", "acquisitive hoarding"]⟩,
     ⟨"ἀπαιτέω", "apaiteō",
      "ἀπαιτοῦσιν, present active indicative, third plural (impersonal plural). Commercial verb for demanding back a loan, with τὴν ψυχήν σου ('your life') as object.",
      ["demand back", "require repayment of"]⟩,
     ⟨"ἄφρων", "aphrōn",
      "Vocative masculine singular (compare LXX Psalm 13:1 / MT 14:1). God's address to the landowner who plans bigger barns for his own surplus.",
      ["fool", "senseless one"]⟩]
    [⟨"NA28 / SBLGNT (P75, Sinaiticus 01, Vaticanus 03, Alexandrinus 02)",
      "Unanimously preserve the inheritance refusal (12:13-14), πάσης πλεονεξίας (P75, 01, 03, L, 032), and the summarizing verdict in 12:21.",
      "Earliest papyrus and Alexandrian consensus."⟩,
     ⟨"P45 (third century) / Codex Bezae (05)",
      "P45 survives across 12:18-21 confirming the barn-building soliloquy and midnight reckoning; Bezae omits verse 21 in company with Old Latin witnesses a and b.",
      "Core parable text stable; minor Western abridgment of 12:21."⟩]
    "Refusal to arbitrate an inheritance followed by a parable on wealth"
    "When someone in the crowd asks Jesus to tell his brother to divide an inheritance, Jesus refuses to act as judge and addresses the crowd with a warning and parable.",

  synopticAnchor "SRC.SE6.LUKE.14.7-24" "Luke" "14:7-24"
    "Inviting the poor and disabled, and the parable of the great dinner"
    "ἀλλ’ ὅταν δοχὴν ποιῇς, κάλει πτωχούς, ἀναπείρους, χωλούς, τυφλούς· καὶ μακάριος ἔσῃ, ὅτι οὐκ ἔχουσιν ἀνταποδοῦναί σοι … ἔξελθε ταχέως εἰς τὰς πλατείας καὶ ῥύμας τῆς πόλεως, καὶ τοὺς πτωχοὺς καὶ ἀναπείρους καὶ τυφλοὺς καὶ χωλοὺς εἰσάγαγε ὧδε … ἔξελθε εἰς τὰς ὁδοὺς καὶ φραγμοὺς καὶ ἀνάγκασον εἰσελθεῖν, ἵνα γεμισθῇ μου ὁ οἶκος."
    "all’ hotan dochēn poiēis, kalei ptōchous, anapeirous, chōlous, typhlous; kai makarios esēi, hoti ouk echousin antapodounai soi … exelthe tacheōs eis tas plateias kai rhymas tēs poleōs, kai tous ptōchous kai anapeirous kai typhlous kai chōlous eisagage hōde … exelthe eis tas hodous kai phragmous kai anankason eiselthein, hina gemisthēi mou ho oikos."
    [⟨"ἀνάπειρος", "anapeiros",
      "ἀναπείρους, accusative masculine plural (in the New Testament only at Luke 14:13, 21). Listed with the poor, lame, and blind among those to invite (compare the exclusion list in Qumran 1QSa 2:5-9).",
      ["crippled", "disabled", "maimed"]⟩,
     ⟨"ἀνταποδίδωμι", "antapodidōmi",
      "ἀνταποδοῦναι, aorist active infinitive. Gives the reason for the blessing in 14:14: these guests cannot repay the host in kind.",
      ["repay", "reciprocate"]⟩,
     ⟨"ἀναγκάζω", "anankazō",
      "ἀνάγκασον, aorist active imperative, second singular. Ranges in Greek from pressing or strongly urging reluctant guests to compelling by force.",
      ["urge strongly", "press", "compel"]⟩]
    [⟨"NA28 / SBLGNT (P75, Sinaiticus 01, Vaticanus 03, Alexandrinus 02)",
      "Unanimously attest the fourfold guest list (πτωχούς, ἀναπείρους, χωλούς, τυφλούς) in both 14:13 and 14:21, and ἀνάγκασον εἰσελθεῖν in 14:23.",
      "Full agreement across earliest papyrus and uncial witnesses."⟩,
     ⟨"P45 (third century) / Codex Bezae (05)",
      "P45 survives at 14:7-10 and 14:17-24 alongside Bezae, corroborating both the guest list and ἀνάγκασον εἰσελθεῖν.",
      "High stability across all early textual traditions."⟩]
    "Sabbath meal sayings and parable of a great dinner"
    "Dining on the Sabbath at the house of a leading Pharisee, Jesus addresses the guests about seating, instructs his host about whom to invite, and answers a fellow diner with a banquet parable.",

  synopticAnchor "SRC.SE6.LUKE.16.1-15" "Luke" "16:1-15"
    "Parable of the dishonest manager and serving God rather than Mammon"
    "καὶ ἐπῄνεσεν ὁ κύριος τὸν οἰκονόμον τῆς ἀδικίας ὅτι φρονίμως ἐποίησεν … καὶ ἐγὼ ὑμῖν λέγω· ἑαυτοῖς ποιήσατε φίλους ἐκ τοῦ μαμωνᾶ τῆς ἀδικίας … Οὐδεὶς οἰκέτης δύναται δυσὶ κυρίοις δουλεύειν … οὐ δύνασθε θεῷ δουλεύειν καὶ μαμωνᾷ … τὸ ἐν ἀνθρώποις ὑψηλὸν βδέλυγμα ἐνώπιον τοῦ θεοῦ."
    "kai epēinesen ho kyrios ton oikonomon tēs adikias hoti phronimōs epoiēsen … kai egō hymin legō, heautois poiēsate philous ek tou mamōna tēs adikias … Oudeis oiketēs dynatai dysi kyriois douleuein … ou dynasthe theōi douleuein kai mamōnai … to en anthrōpois hypsēlon bdelygma enōpion tou theou."
    [⟨"οἰκονόμος τῆς ἀδικίας", "oikonomos tēs adikias",
      "Accusative masculine singular plus genitive of quality. Literally 'manager of unrighteousness'; the master praises him specifically ὅτι φρονίμως ἐποίησεν ('because he acted shrewdly').",
      ["dishonest manager", "steward of unrighteousness"]⟩,
     ⟨"μαμωνᾶς τῆς ἀδικίας", "mamōnas tēs adikias",
      "Genitive masculine singular. Literally 'wealth of unrighteousness', named in 16:9 as the means for making friends.",
      ["unrighteous wealth", "tainted Mammon"]⟩,
     ⟨"βδέλυγμα", "bdelygma",
      "Nominative neuter singular (common LXX term for abomination). Predicated of what is exalted among people in Jesus' reply to the money-loving (φιλάργυροι) Pharisees (16:14-15).",
      ["abomination", "detestable thing"]⟩]
    [⟨"NA28 / SBLGNT (P75, Sinaiticus 01, Vaticanus 03, Alexandrinus 02)",
      "Unanimously preserve the praise of τὸν οἰκονόμον τῆς ἀδικίας (16:8), making friends via unrighteous Mammon (16:9), and the impossibility of serving both God and Mammon (16:13).",
      "Paradoxical phrasing completely stable across earliest witnesses."⟩,
     ⟨"Codex Bezae (05)",
      "Confirms ὅτι φρονίμως ἐποίησεν and the full sequence of economic applications through 16:15.",
      "Alexandrian and Western agreement."⟩]
    "Parable of a household manager followed by sayings on wealth"
    "Jesus tells the parable to his disciples while money-loving Pharisees overhear and mock him, prompting his rebuke in 16:14-15.",

  synopticAnchor "SRC.SE6.LUKE.17.11-19" "Luke" "17:11-19"
    "Ten lepers cleansed and the returning Samaritan"
    "εἷς δὲ ἐξ αὐτῶν, ἰδὼν ὅτι ἰάθη, ὑπέστρεψεν μετὰ φωνῆς μεγάλης δοξάζων τὸν θεόν, καὶ ἔπεσεν ἐπὶ πρόσωπον παρὰ τοὺς πόδας αὐτοῦ εὐχαριστῶν αὐτῷ· καὶ αὐτὸς ἦν Σαμαρίτης … οὐχ εὑρέθησαν ὑποστρέψαντες δοῦναι δόξαν τῷ θεῷ εἰ μὴ ὁ ἀλλογενὴς οὗτος; … ἡ πίστις σου σέσωκέν σε."
    "heis de ex autōn, idōn hoti iathē, hypestrepsen meta phōnēs megalēs doxazōn ton theon, kai epesen epi prosōpon para tous podas autou eucharistōn autōi; kai autos ēn Samaritēs … ouch heurethēsan hypostrepsantes dounai doxan tōi theōi ei mē ho allogenēs houtos? … hē pistis sou sesōken se."
    [⟨"ἀλλογενής", "allogenēs",
      "Nominative masculine singular (New Testament hapax legomenon; the same term appears on the Jerusalem temple balustrade inscription barring foreigners). Applied by Jesus to the returning Samaritan in 17:18.",
      ["foreigner", "person of another nation", "outsider"]⟩,
     ⟨"εὐχαριστέω", "eucharisteō",
      "εὐχαριστῶν, present active participle, nominative masculine singular. Gratitude offered at Jesus' feet alongside loud praise to God (δοξάζων τὸν θεόν).",
      ["give thanks", "express gratitude"]⟩,
     ⟨"σῴζω", "sōzō",
      "σέσωκεν, perfect active indicative, third singular. Spoken to the returning Samaritan ('your faith has saved/made you well') after all ten had already been cleansed (ἐκαθαρίσθησαν, 17:14).",
      ["make whole", "save", "restore"]⟩]
    [⟨"NA28 / SBLGNT (Sinaiticus 01, Vaticanus 03, Alexandrinus 02)",
      "Unanimously preserve Luke's ten-lepers account, the term ἀλλογενής in 17:18, and the closing statement ἡ πίστις σου σέσωκέν σε.",
      "High stability across major Greek uncials."⟩,
     ⟨"P75 (early third century) / Codex Bezae (05)",
      "P75 preserves 17:11-15 and 17:19 (lacunose across 17:16-18), while Bezae attests the complete passage including Σαμαρίτης and ἀλλογενής.",
      "Early papyrus and Western support."⟩]
    "Healing narrative on the border of Samaria and Galilee"
    "Traveling along the border between Samaria and Galilee, Jesus sends ten men with skin disease to the priests and speaks to the one Samaritan who turns back praising God.",

  synopticAnchor "SRC.SE6.LUKE.18.9-14" "Luke" "18:9-14"
    "Parable of the Pharisee and the tax collector"
    "Ὁ θεός, εὐχαριστῶ σοι ὅτι οὐκ εἰμὶ ὥσπερ οἱ λοιποὶ τῶν ἀνθρώπων … ὁ δὲ τελώνης μακρόθεν ἑστὼς οὐκ ἤθελεν οὐδὲ τοὺς ὀφθαλμοὺς ἐπᾶραι εἰς τὸν οὐρανόν, ἀλλ’ ἔτυπτεν τὸ στῆθος αὐτοῦ λέγων· ὁ θεός, ἱλάσθητί μοι τῷ ἁμαρτωλῷ. λέγω ὑμῖν, κατέβη οὗτος δεδικαιωμένος εἰς τὸν οἶκον αὐτοῦ παρ’ ἐκεῖνον."
    "Ho theos, eucharistō soi hoti ouk eimi hōsper hoi loipoi tōn anthrōpōn … ho de telōnēs makrothen hestōs ouk ēthelen oude tous ophthalmous eparai eis ton ouranon, all’ etypten to stēthos autou legōn, ho theos, hilasthēti moi tōi hamartōlōi. legō hymin, katebē houtos dedikaiōmenos eis ton oikon autou par’ ekeinon."
    [⟨"ἱλάσκομαι", "hilaskomai",
      "ἱλάσθητί, aorist passive imperative, second singular (elsewhere in the New Testament only at Hebrews 2:17). Petition for mercy directed to God with μοι τῷ ἁμαρτωλῷ ('to me, the sinner').",
      ["be merciful", "show atoning mercy"]⟩,
     ⟨"δικαιόω", "dikaioō",
      "δεδικαιωμένος, perfect passive participle, nominative masculine singular. States that the tax collector went down to his house justified/put right.",
      ["be justified", "be declared in the right"]⟩,
     ⟨"παρ’ ἐκεῖνον", "par’ ekeinon",
      "Comparative prepositional phrase ('rather than that one'). Contrasts the outcome of the tax collector's prayer with that of the Pharisee.",
      ["rather than that one", "beyond the other"]⟩]
    [⟨"NA28 / SBLGNT (P75, Sinaiticus 01, Vaticanus 03)",
      "Read the concise comparative παρ’ ἐκεῖνον in 18:14 (P75, 01, 03, L) rather than the smoother Byzantine ἢ ἐκεῖνος (02, 032) or Bezae's μᾶλλον παρ’ ἐκεῖνον.",
      "Earliest papyrus and Alexandrian consensus."⟩,
     ⟨"Codex Alexandrinus (02) / Bezae (05)",
      "Preserve the full temple-prayer contrast and the closing reversal maxim πᾶς ὁ ὑψῶν ἑαυτὸν ταπεινωθήσεται verbatim.",
      "Complete narrative stability across textual lines."⟩]
    "Parable of two prayers in the temple"
    "Jesus addresses listeners who trusted in their own righteousness and treated others with contempt (18:9).",

  synopticAnchor "SRC.SE6.LUKE.22.35-38" "Luke" "22:35-38"
    "'Buy a sword' and 'It is enough' at the Last Supper"
    "ἀλλὰ νῦν ὁ ἔχων βαλλάντιον ἀράτω, ὁμοίως καὶ πήραν, καὶ ὁ μὴ ἔχων πωλησάτω τὸ ἱμάτιον αὐτοῦ καὶ ἀγορασάτω μάχαιραν. λέγω γὰρ ὑμῖν ὅτι τοῦτο τὸ γεγραμμένον δεῖ τελεσθῆναι ἐν ἐμοί, τό· καὶ μετὰ ἀνόμων ἐλογίσθη … οἱ δὲ εἶπαν· κύριε, ἰδοὺ μάχαιραι ὧδε δύο. ὁ δὲ εἶπεν αὐτοῖς· ἱκανόν ἐστιν."
    "alla nyn ho echōn ballantion aratō, homoiōs kai pēran, kai ho mē echōn pōlēsatō to himation autou kai agorasatō machairan. legō gar hymin hoti touto to gegrammenon dei telesthēnai en emoi, to, kai meta anomōn elogisthē … hoi de eipan, kyrie, idou machairai hōde dyo. ho de eipen autois, hikanon estin."
    [⟨"μάχαιρα", "machaira",
      "μάχαιραν (accusative singular) and μάχαιραι (nominative plural). Short sword or dagger, followed immediately by γάρ ('for') and the quotation of Isaiah 53:12 ('counted with the lawless').",
      ["sword", "short blade", "dagger"]⟩,
     ⟨"ἱκανόν ἐστιν", "hikanon estin",
      "Nominative neuter singular plus present indicative. Idiom that can mean either 'Enough of that!' (breaking off a conversation, compare LXX Deuteronomy 3:26) or 'Two are sufficient'.",
      ["it is enough", "enough of this"]⟩,
     ⟨"ἄνομος", "anomos",
      "ἀνόμων, genitive masculine plural quoting LXX Isaiah 53:12. 'Lawless ones' or 'transgressors', cited by Jesus as scripture that must be fulfilled in him.",
      ["lawless", "transgressor", "rebel"]⟩]
    [⟨"NA28 / SBLGNT (P75, Sinaiticus 01, Vaticanus 03, Alexandrinus 02)",
      "Unanimously attest the sharp shift ἀλλὰ νῦν ... ἀγορασάτω μάχαιραν, the Isaiah 53:12 quotation, the two swords, and ἱκανόν ἐστιν.",
      "Completely stable across earliest papyrus and uncial witnesses."⟩,
     ⟨"Codex Bezae (05)",
      "Preserves the entire Last Supper sword dialogue verbatim, followed shortly by Luke 22:49-51 where Jesus halts armed resistance (ἐᾶτε ἕως τούτου) and heals the struck ear.",
      "Uncontested Greek text; interpretive clash resides in meaning, not transmission."⟩]
    "Table dialogue before Gethsemane"
    "At the table before going to the Mount of Olives, Jesus reminds the apostles of their earlier unarmed journey (Luke 9:3; 10:4) and tells them conditions have now changed.",

  synopticAnchor "SRC.SE6.LUKE.24.1-12" "Luke" "24:1-12"
    "The women's report at the empty tomb, the apostles' disbelief, and Peter's visit"
    "οὐκ ἔστιν ὧδε, ἀλλὰ ἠγέρθη· μνήσθητε ὡς ἐλάλησεν ὑμῖν ἔτι ὢν ἐν τῇ Γαλιλαίᾳ … ἦσαν δὲ ἡ Μαγδαληνὴ Μαρία καὶ Ἰωάννα καὶ Μαρία ἡ Ἰακώβου καὶ αἱ λοιπαὶ σὺν αὐταῖς ἔλεγον πρὸς τοὺς ἀποστόλους ταῦτα. καὶ ἐφάνησαν ἐνώπιον αὐτῶν ὡσεὶ λῆρος τὰ ῥήματα ταῦτα, καὶ ἠπίστουν αὐταῖς. Ὁ δὲ Πέτρος ἀναστὰς ἔδραμεν ἐπὶ τὸ μνημεῖον καὶ παρακύψας βλέπει τὰ ὀθόνια μόνα, καὶ ἀπῆλθεν πρὸς ἑαυτὸν θαυμάζων τὸ γεγονός."
    "ouk estin hōde, alla ēgerthē; mnēsthēte hōs elalēsen hymin eti ōn en tēi Galilaiai … ēsan de hē Magdalēnē Maria kai Iōanna kai Maria hē Iakōbou kai hai loipai syn autais elegon pros tous apostolous tauta. kai ephanēsan enōpion autōn hōsei lēros ta rhēmata tauta, kai ēpistoun autais. Ho de Petros anastas edramen epi to mnēmeion kai parakypsas blepei ta othonia mona, kai apēlthen pros heauton thaumazōn to gegonos."
    [⟨"λῆρος", "lēros",
      "Nominative masculine singular (New Testament hapax legomenon; used in medical and rhetorical Greek for idle talk or delirium). Describes how the women's words appeared to the apostles.",
      ["nonsense", "idle tale", "delirious talk"]⟩,
     ⟨"ἀπιστέω", "apisteō",
      "ἠπίστουν, imperfect active indicative, third plural. Imperfect aspect marking ongoing disbelief toward the women's report.",
      ["disbelieve", "refuse to trust"]⟩,
     ⟨"ὀθόνιον", "othonion",
      "ὀθόνια, accusative neuter plural in 24:12. Linen grave cloths lying alone when Peter stoops to inspect the tomb.",
      ["linen cloths", "burial wrappings"]⟩]
    [⟨"NA28 / SBLGNT (P75, Sinaiticus 01, Vaticanus 03, Alexandrinus 02)",
      "Unanimously preserve λῆρος and ἠπίστουν in 24:11, and include both 24:6a (οὐκ ἔστιν ὧδε, ἀλλὰ ἠγέρθη) and 24:12 across P75, 01, 02, 03, and 032.",
      "P75 firmly grounds 24:6a and 24:12 in early third-century Alexandrian transmission."⟩,
     ⟨"Codex Bezae (05) / Old Latin (a, b, d, e, l, r¹)",
      "Omit 24:6a and all of 24:12 (classic 'Western non-interpolations') while fully retaining the dismissal of the named women's report as λῆρος in 24:11.",
      "Major Western omission variant alongside unanimous testimony to 24:10-11."⟩]
    "Empty-tomb narrative with the women's report and Peter's inspection"
    "Mary Magdalene, Joanna, Mary the mother of James, and the other women with them report the empty tomb and the men's words to the Eleven and all the rest, who disbelieve them, while Peter runs to the tomb."
]

/-- Interpretive readings for all fifty-two Synoptic passages, setting out the
grammatical, contextual, and textual grounds for each reading alongside
competing alternatives. -/
def se6SynopticsReadings : List ReadingOption := [
    { readingId := "R.SE6.MATT.5.3-16.VISIBLE_FRUIT"
      sourceId := "SRC.SE6.MATT.5.3-16"
      label := "Beatitudes, salt and light"
      originalBasis := "The ὅπως clause connects seeing the disciples' deeds to the witnesses glorifying their Father."
      formalParameterTag := "formation.visible_fruit"
      isContested := false },

    { readingId := "R.SE6.MATT.7.24-27.HEARING_AND_DOING"
      sourceId := "SRC.SE6.MATT.7.24-27"
      label := "Two hearers and their houses"
      originalBasis := "Both builders hear. The contrast in doing the words precedes the contrast between rock and sand."
      formalParameterTag := "formation.hearing_and_doing"
      isContested := false },

  -- =========================================================================
  -- 1. Matthew Readings
  -- =========================================================================

  synopticReading "R.SE6.MATT1.INCLUSION" "SRC.SE6.MATT.1.1-17"
    "Five named women and the passive verb at 1:16 break the male chain"
    "Tamar, Rahab, Ruth, the wife of Uriah, and Mary interrupt the repeated formula 'X fathered Y' (ἐγέννησεν), bringing non-Israelite ancestry and irregular unions into David's line before the syntax shifts to passive ἐξ ἧς ἐγεννήθη ('of whom was born') for Mary alone."
    "christology.genealogy.marginalizedInclusion" (isContested := true),
  synopticReading "R.SE6.MATT1.SCHEMATIC" "SRC.SE6.MATT.1.1-17"
    "Three sets of fourteen generations arrange the list schematically"
    "Matthew omits several Judahite kings known from 1 Chronicles 3 to produce three fourteen-generation spans (1:17) and differs in names from Luke 3:23-38, showing a patterned royal-line summary rather than an unbroken biological list."
    "history.genealogy.schematicRedaction" (isContested := true),

  synopticReading "R.SE6.MATT2.REFUGEE" "SRC.SE6.MATT.2.13-18"
    "The flight and Jeremiah quotation keep grief over the slain children open"
    "Joseph flees Herod's lethal order (ἀνεῖλεν) with the child into Egypt, and the narrator quotes Jeremiah 31:15 (οὐκ ἤθελεν παρακληθῆναι, 'she refused to be comforted'), leaving the mourning over Bethlehem's boys unsoftened."
    "ethics.political.refugeeSolidarityAndLament" (isContested := true),
  synopticReading "R.SE6.MATT2.SELECTIVE" "SRC.SE6.MATT.2.13-18"
    "One family's warning and silence in outside histories raise questions"
    "An angel's dream warns Joseph while Herod kills all the other boys in Bethlehem (ἀνεῖλεν πάντας τοὺς παῖδας). Josephus records Herod's violence against his own family without mentioning this massacre, and the episode shares motifs with the Exodus infancy account."
    "theodicy.providence.selectiveRescueAndHistoricity" (isContested := true),

  synopticReading "R.SE6.MATT6.MAMMON" "SRC.SE6.MATT.6.1-8.19-34"
    "Hidden practice and rejecting Mammon oppose display and divided service"
    "Jesus forbids practicing δικαιοσύνη ('righteousness') in order to be seen (πρὸς τὸ θεαθῆναι) and sets serving God against serving Mammon (θεῷ δουλεύειν καὶ μαμωνᾷ), linking hidden devotion with seeking the kingdom first."
    "economics.allegiance.antiTheatricalAndAntiMammon" (isContested := true),
  synopticReading "R.SE6.MATT6.PRECARITY" "SRC.SE6.MATT.6.1-8.19-34"
    "The promise of food and clothing stands in tension with continuing scarcity"
    "Matthew 6:33 promises that food and clothing will be added to those who seek the kingdom first. Taken as an unconditional material guarantee, that statement stands in tension with hunger and deprivation experienced by faithful disciples elsewhere in the New Testament (compare 2 Corinthians 11:27)."
    "theodicy.economics.provisionPromiseTension" (isContested := true),

  synopticReading "R.SE6.MATT8.GENTILE" "SRC.SE6.MATT.8.5-13"
    "The centurion's trust introduces table fellowship with Abraham, Isaac, and Jacob"
    "After commending the Roman officer's trust as unmatched in Israel (παρ’ οὐδενὶ τοσαύτην πίστιν), Jesus says many will come from east and west and recline at table (ἀνακλιθήσονται) with Abraham, Isaac, and Jacob in the kingdom of heaven."
    "soteriology.inclusion.gentileFaithBanquet" (isContested := true),
  synopticReading "R.SE6.MATT8.IMPERIAL" "SRC.SE6.MATT.8.5-13"
    "The officer's military role is left unchallenged alongside a harsh warning"
    "Jesus heals the servant without telling the centurion to leave Roman military service, and 8:12 warns that 'sons of the kingdom' will be cast into outer darkness. Readers dispute whether 8:12 addresses unfaithful contemporaries inside Israel or implies a broader displacement."
    "political.reception.militaryAmbiguityAndPolemic" (isContested := true),

  synopticReading "R.SE6.MATT9.MERCY" "SRC.SE6.MATT.9.9-13"
    "Hosea 6:6 and the physician proverb ground dining with tax collectors"
    "Jesus answers the Pharisees' objection to his meal companions by quoting LXX Hosea 6:6 (ἔλεος θέλω καὶ οὐ θυσίαν, 'I desire mercy and not sacrifice') and comparing his call of sinners to a physician (ἰατρός) attending the sick."
    "hermeneutics.torah.mercyGovernsTableFellowship",

  synopticReading "R.SE6.MATT10.DIVISION" "SRC.SE6.MATT.10.34-39"
    "Verse 35 explains the sword through household division and cross-bearing"
    "Immediately after ἀλλὰ μάχαιραν ('but a sword', 10:34), γάρ ('for') introduces διχάσαι ('to set at variance', 10:35) with Micah 7:6's household lines (compare Luke 12:51 διαμερισμόν, 'division'), followed by taking up one's cross (10:38), pointing to enduring family rupture rather than wielding weapons."
    "nonviolence.hermeneutics.propheticDivisionNotViolence" (isContested := true),
  synopticReading "R.SE6.MATT10.COERCION" "SRC.SE6.MATT.10.34-39"
    "The stark contrast of sword against peace complicates simple nonviolent readings"
    "Matthew's choice of μάχαιραν ('sword') where Luke 12:51 writes 'division' leaves an unsoftened martial noun on the surface of the text, which later readers have cited in tension with peacemaking sayings."
    "criticism.violence.swordMetaphorCoerciveHazard" (isContested := true),
  synopticReading "R.SE6.MATT10.KINSHIP" "SRC.SE6.MATT.10.34-39"
    "Placing allegiance to Jesus above parents and children creates household tension"
    "Matthew 10:37 declares anyone who loves father, mother, son, or daughter more than Jesus unworthy of him. While this prepares disciples for hostile households, the wording stands in tension with duties to honor parents (compare Matthew 15:4) when read without that conflict context."
    "safeguarding.kinship.sectarianIsolationRisk" (isContested := true),

  synopticReading "R.SE6.MATT11.DOUBT" "SRC.SE6.MATT.11.2-19"
    "Jesus answers John's prison question with observable deeds and public praise"
    "Instead of rebuking John's inquiry (Σὺ εἶ ὁ ἐρχόμενος;), Jesus tells John's messengers to report the healings and proclamation to the poor they hear and see, praises John before the crowds, and closes with Wisdom vindicated by her deeds (ἔργων, 11:19)."
    "epistemology.doubt.honestQuestionAndDeedVerification" (isContested := true),
  synopticReading "R.SE6.MATT11.FRICTION" "SRC.SE6.MATT.11.2-19"
    "John's question reflects a gap between expected fiery judgment and Jesus' works"
    "John had announced imminent winnowing fire (Matthew 3:10-12) and now sits in prison unrescued; his question from jail and Jesus' blessing on anyone who does not stumble (σκανδαλισθῇ, 11:6) show an unfulfilled expectation in John's picture of the coming one."
    "history.eschatology.unfulfilledJudgmentExpectation" (isContested := true),

  synopticReading "R.SE6.MATT12.HALAKHAH" "SRC.SE6.MATT.12.1-14"
    "Scriptural precedents and Hosea 6:6 allow feeding and healing on the Sabbath"
    "Jesus argues from David eating the bread of the Presence, priests working in the temple, lifting a sheep from a pit, and Hosea 6:6 (ἔλεος θέλω καὶ οὐ θυσίαν) to conclude that it is lawful to do good (καλῶς ποιεῖν) on the Sabbath."
    "sabbath.ethics.humanWellbeingGovernsLaw" (isContested := true),
  synopticReading "R.SE6.MATT12.SOVEREIGNTY" "SRC.SE6.MATT.12.1-14"
    "Son of Man lordship over the Sabbath goes beyond routine legal dispute"
    "Stating that something greater than the temple is here (12:6) and that the Son of Man is lord of the Sabbath (κύριος ... τοῦ σαββάτου, 12:8) asserts personal authority above ordinary Sabbath argument, immediately followed by the Pharisees' plot to destroy him (12:14)."
    "christology.sabbath.escalatedAuthorityAndPolemic" (isContested := true),

  synopticReading "R.SE6.MATT13.CAUSAL" "SRC.SE6.MATT.13.1-23"
    "Matthew's causal hoti ties parables to hearers who already do not see"
    "Where Mark 4:12 uses ἵνα ('in order that'), Matthew 13:13 uses causal ὅτι ('because seeing they do not see'), presenting parables as answering hearts already grown dull (ἐπαχύνθη, Isaiah 6:10) while the good soil hears, understands (συνιείς), and bears fruit."
    "parables.epistemology.causalReceptivityDiagnosis" (isContested := true),
  synopticReading "R.SE6.MATT13.GIFT" "SRC.SE6.MATT.13.1-23"
    "The contrast 'to you it has been given, to them not' keeps an uneven division"
    "Even with causal ὅτι in 13:13, the passive contrast in 13:11 ('to you it has been given to know the secrets of the kingdom, but to them it has not been given') retains a tension between divine bestowal and human responsiveness."
    "soteriology.epistemology.asymmetricGiftTension" (isContested := true),

  synopticReading "R.SE6.MATT13.WORTH" "SRC.SE6.MATT.13.44-50"
    "Joyful sale of all holdings pairs with sorting deferred to the age's end"
    "Both the hidden treasure (θησαυρῷ) and the costly pearl (πολύτιμον μαργαρίτην) move the finder to sell everything from joy (13:44), while the dragnet (σαγήνῃ) gathers every kind until angels separate the wicked from the righteous at the close of the age (13:49)."
    "kingdom.discipleship.joyfulWorthAndDeferredSorting" (isContested := true),
  synopticReading "R.SE6.MATT13.FURNACE" "SRC.SE6.MATT.13.44-50"
    "Buying the field with hidden treasure and the fiery furnace leave sharp edges"
    "The finder re-hides treasure in another person's field before buying the land (13:44), showing that a single comparison point need not endorse every detail of the story; the closing furnace of fire (13:50) fuels continuing debate over final judgment imagery."
    "judgment.parables.fieldEthicsAndFurnaceTension" (isContested := true),

  synopticReading "R.SE6.MATT15.OVERFLOW" "SRC.SE6.MATT.15.21-28"
    "The exchange tests the request and draws out commended faith from a Canaanite"
    "After Jesus' initial silence, the disciples' urge to send her away, and the proverb of children's bread and household dogs, the woman's reply about falling crumbs (ψιχίων) elicits Matthew's highest commendation of faith (μεγάλη σου ἡ πίστις) and immediate healing."
    "hermeneutics.inclusion.pedagogicalTestAndOverflow" (isContested := true),
  synopticReading "R.SE6.MATT15.PERSUASION" "SRC.SE6.MATT.15.21-28"
    "Taken plainly, the woman's argument changes Jesus' stated refusal"
    "Read directly from the dialogue, Jesus first states a restricted mission ('sent only to the lost sheep of the house of Israel', 15:24) and refuses, then reverses his stance after the woman's answer in 15:27 and grants her petition."
    "christology.kenosis.genuinePersuasionExpansion" (isContested := true),
  synopticReading "R.SE6.MATT15.SLUR" "SRC.SE6.MATT.15.21-28"
    "Calling a foreign mother's people dogs remains harsh even in diminutive form"
    "Although κυναρίοις is the diminutive ('little dogs' or 'household dogs') rather than wild street dogs, placing a pleading Canaanite woman on the dog side of the children-versus-dogs contrast retains an ethnic slight in the Greek wording."
    "criticism.ethics.ethnicMetaphorMoralFriction" (isContested := true),

  synopticReading "R.SE6.MATT16.CRUCIFORM" "SRC.SE6.MATT.16.21-28"
    "Calling Peter a stumbling block links messiahship directly to suffering"
    "Five verses after calling Peter a rock (16:18), Jesus calls him σκάνδαλον ('stumbling block', 16:23) for resisting the necessity (δεῖ) of suffering in Jerusalem, then binds following him to denying oneself and taking up the cross (16:24)."
    "christology.leadership.antiTriumphalistCruciformity" (isContested := true),
  synopticReading "R.SE6.MATT16.IMMINENCE" "SRC.SE6.MATT.16.21-28"
    "The statement that some bystanders will not die first raises timing questions"
    "Matthew 16:28 states that some standing there will not taste death until they see the Son of Man coming in his kingdom. Readers divide over whether this refers to the transfiguration (17:1-8), the resurrection, the fall of Jerusalem in 70 CE, or an expected early return."
    "eschatology.timing.imminentComingTension" (isContested := true),

  synopticReading "R.SE6.MATT20.GRACE" "SRC.SE6.MATT.20.1-16"
    "Equal daily pay fulfills the agreed contract while showing generosity to latecomers"
    "The landowner answers the complaint by pointing to the agreed denarius (οὐκ ἀδικῶ σε, 'I am doing you no wrong', 20:13) and contrasting the early workers' begrudging eye (ὀφθαλμὸς πονηρός) with his own generosity (ἀγαθός) toward workers hired late in the day."
    "economics.grace.subsistenceGenerosityOverEnvy" (isContested := true),
  synopticReading "R.SE6.MATT20.DESERT" "SRC.SE6.MATT.20.1-16"
    "Paying one hour the same as twelve stands in tension with proportional reward"
    "Giving identical wages to those who worked one hour and those who bore the day's heat runs against strict proportional desert and sits alongside other Matthean parables that assign graded rewards (compare Matthew 25:14-30)."
    "ethics.justice.proportionalDesertTension" (isContested := true),

  synopticReading "R.SE6.MATT21.REFORM" "SRC.SE6.MATT.21.12-17"
    "Clearing merchants precedes healing the blind and lame inside the temple"
    "After overturning money-changers' tables (κατέστρεψεν) and contrasting a house of prayer with a den of robbers (σπήλαιον λῃστῶν), Matthew immediately reports blind and lame persons (τυφλοὶ καὶ χωλοί) entering the temple to be healed while children shout praise."
    "justice.temple.antiExploitationAndDisabilityInclusion" (isContested := true),
  synopticReading "R.SE6.MATT21.JUDGMENT" "SRC.SE6.MATT.21.12-17"
    "Quoting Jeremiah 7:11 points to judgment on the temple rather than mere reform"
    "In Jeremiah 7:11-14, calling the temple a den of robbers introduces an announcement of the house's coming destruction; on this reading, halting temple trade acts as a prophetic sign of judgment against the sanctuary itself."
    "history.temple.symbolicEschatologicalJudgment" (isContested := true),

  synopticReading "R.SE6.MATT22.TWOSPHERES" "SRC.SE6.MATT.22.15-22"
    "Returning Caesar's coin separates civic tribute from what belongs to God"
    "Using ἀπόδοτε ('give back') for the denarius stamped with Caesar's portrait and inscription distinguishes returning civic coinage from the exclusive due of what belongs to God (τὰ τοῦ θεοῦ)."
    "political.authority.twoSpheresCivicTax" (isContested := true),
  synopticReading "R.SE6.MATT22.SUBVERSIVE" "SRC.SE6.MATT.22.15-22"
    "The Greek word eikōn narrows Caesar's share against Genesis 1:27"
    "Because Jesus asks whose εἰκών ('image') is on the coin, readers comparing LXX Genesis 1:27 note that while silver bears Caesar's image, human beings bear God's image, sharply limiting what belongs to Caesar."
    "political.subversion.imagoDeiLimitsEmpire" (isContested := true),
  synopticReading "R.SE6.MATT22.QUIETISM" "SRC.SE6.MATT.22.15-22"
    "The saying leaves the boundary between Caesar's share and God's share unstated"
    "Jesus does not list which obligations fall under τὰ Καίσαρος and which fall under τὰ τοῦ θεοῦ, leaving an open border that different readers have drawn either toward broad civic compliance or toward refusal of state demands."
    "criticism.political.quietismBoundaryAmbiguity" (isContested := true),

  synopticReading "R.SE6.MATT23.INTRAJEWISH" "SRC.SE6.MATT.23.13-39"
    "The seven woes stand within Israel's prophetic rebuke and end in grief"
    "Delivered to crowds and disciples in Jerusalem, the woes echo Israel's prophetic indictments (οὐαί, Isaiah 5) against closing the kingdom and outward show, then close with longing to shelter Jerusalem's children like a hen under her wings (ὄρνις ... ὑπὸ τὰς πτέρυγας)."
    "hermeneutics.prophetic.intraJewishCritiqueAndLament" (isContested := true),
  synopticReading "R.SE6.MATT23.POLEMIC" "SRC.SE6.MATT.23.13-39"
    "Blanket labels and blood-guilt language reflect sharp first-century conflict"
    "Sweeping phrases such as 'hypocrites', 'brood of vipers', and charging 'this generation' with all righteous blood (23:33-36) go beyond individual faults and reflect fierce rivalry between early Jesus followers and rival Jewish leaders, which later readers often detached from its Jewish setting."
    "history.reception.antiJudaismPolemicHazard" (isContested := true),
  synopticReading "R.SE6.MATT23.VOLITION" "SRC.SE6.MATT.23.13-39"
    "Paired forms of thelō contrast divine desire with human refusal"
    "In 23:37 the same verb appears twice in direct opposition: ποσάκις ἠθέλησα ('how often I wanted') to gather your children, καὶ οὐκ ἠθελήσατε ('and you were not willing'), expressing resisted divine desire in plain grammatical terms."
    "soteriology.freedom.volitionalResistanceToGrace" (isContested := true),

  synopticReading "R.SE6.MATT28.WITNESSES" "SRC.SE6.MATT.28.1-10"
    "Commissioning two women first runs against first-century witness norms"
    "Both the angel and the risen Jesus instruct Mary Magdalene and the other Mary to report the resurrection to the male disciples (ἀπαγγείλατε τοῖς ἀδελφοῖς μου), placing female testimony first despite contemporary Jewish and Roman restrictions on women as legal witnesses."
    "witness.resurrection.womenFirstCommissioned" (isContested := true),
  synopticReading "R.SE6.MATT28.APOCALYPTIC" "SRC.SE6.MATT.28.1-10"
    "Earthquake, descending angel, and guards distinguish Matthew from Mark and Luke"
    "Matthew alone includes the earthquake, the angel rolling back the stone before the women, and the stunned guards (28:2-4), differences from Mark 16:1-8 and Luke 24:1-12 that point to distinct Matthean narrative shaping and resist simple merging of the scenes."
    "history.resurrection.apocalypticRedactionDivergence" (isContested := true),

  -- =========================================================================
  -- 2. Mark Readings
  -- =========================================================================

  synopticReading "R.SE6.MARK1.PROLOGUE" "SRC.SE6.MARK.1.1-11"
    "Naming Isaiah for a composite quote frames the opening around Isaiah's exodus"
    "Mark 1:2-3 combines Exodus 23:20, Malachi 3:1, and Isaiah 40:3 under Isaiah's name (a convention of naming the major prophet), while the torn heavens (σχιζομένους, Isaiah 64:1) and heavenly voice (Psalm 2:7; Isaiah 42:1) open the narrative with Israel's deliverance scriptures."
    "christology.prologue.compositePropheticInauguration" (isContested := true),
  synopticReading "R.SE6.MARK1.TENSIONS" "SRC.SE6.MARK.1.1-11"
    "Textual variants at 1:1-2 and the Spirit entering Jesus fuel early debates"
    "Sinaiticus* omits υἱοῦ θεοῦ in 1:1, Mark 1:2 attributes lines from Malachi to Isaiah (altered to 'the prophets' in Codex Alexandrinus), and 1:10 says the Spirit descends εἰς αὐτόν ('into him'), details that have long shaped debates over Mark's opening title and view of the baptism."
    "text.christology.mark1VariantAndAdoptionistDebate" (isContested := true),

  synopticReading "R.SE6.MARK1.COMPASSION" "SRC.SE6.MARK.1.40-45"
    "Touching the man cleanses him while keeping Moses' priestly inspection"
    "With the Alexandrian reading σπλαγχνισθείς ('moved with compassion'), Jesus touches an unclean leper before speaking cure, then sends him to the priest for the offering Moses commanded (1:44) so he can return to community life."
    "purity.healing.compassionateContagiousCleansing" (isContested := true),
  synopticReading "R.SE6.MARK1.ANGER" "SRC.SE6.MARK.1.40-45"
    "Codex Bezae's 'moved with anger' fits Mark's stern verbs in 1:43"
    "Codex Bezae and several Old Latin manuscripts read ὀργισθείς ('moved with anger') in 1:41. That harder reading aligns with the stern verbs ἐμβριμησάμενος ('charging sternly') and ἐξέβαλεν ('drove out') in 1:43 and explains why Matthew 8:3 and Luke 5:13 omit the emotion participle altogether."
    "text.emotion.westernAngerLectioDifficilior" (isContested := true),

  synopticReading "R.SE6.MARK3.KINSHIP" "SRC.SE6.MARK.3.20-35"
    "The family's charge 'he is out of his mind' introduces a household of God's will"
    "Mark preserves the unflattering report that Jesus' own people tried to seize him saying ἐξέστη ('he is out of his mind', 3:21, omitted by Matthew and Luke), then records Jesus naming everyone who does God's will as his brother, sister (ἀδελφή), and mother (3:35), with no human father listed."
    "ecclesiology.kinship.egalitarianChosenFamily" (isContested := true),
  synopticReading "R.SE6.MARK3.ALIENATION" "SRC.SE6.MARK.3.20-35"
    "The family's intervention sits in tension with the birth narratives"
    "Having Jesus' mother and brothers stand outside after his own people tried to restrain him as out of his mind creates narrative friction with Luke 1:26-38's earlier angelic announcement to Mary and shows sharp conflict with biological kin."
    "history.kinship.familyRiftAndCanonTension" (isContested := true),

  synopticReading "R.SE6.MARK4.TELIC" "SRC.SE6.MARK.4.10-12"
    "Standard purpose syntax presents parables as concealing truth from outsiders"
    "Taken in its usual grammatical force, ἵνα ('in order that') with μήποτε ('lest') and subjunctive verbs in 4:12 states that everything comes in parables to those outside (τοῖς ἔξω) so that they may see without perceiving and not turn and be forgiven, echoing Isaiah 6:9-10."
    "parables.hardening.telicJudicialConcealment" (isContested := true),
  synopticReading "R.SE6.MARK4.RESULTATIVE" "SRC.SE6.MARK.4.10-12"
    "Result syntax and Mark 4:21-33 read parables as sifting attentive hearers"
    "Reading ἵνα as indicating result ('with the result that') or reflecting an Aramaic relative marker, together with 4:22 ('nothing is hidden except to be disclosed') and 4:33 ('as they were able to hear'), treats parables as testing responsiveness rather than blocking sincere repentance."
    "parables.hermeneutics.resultativeFilteringDiscernment" (isContested := true),
  synopticReading "R.SE6.MARK4.HIDDENNESS" "SRC.SE6.MARK.4.10-12"
    "The clause 'lest they turn and be forgiven' states deliberate concealment"
    "Read directly from the Greek clause μήποτε ἐπιστρέψωσιν καὶ ἀφεθῇ αὐτοῖς ('lest they turn and be forgiven'), 4:12 attributes an intended barrier to understanding and forgiveness, creating a direct difficulty for views assuming universal openness in proclamation."
    "criticism.hiddenness.intentionalOpacityObjection" (isContested := true),

  synopticReading "R.SE6.MARK5.LIBERATION" "SRC.SE6.MARK.5.1-20"
    "Naming the force Legion sets one man's restoration above the drowned herd"
    "The Latin military loanword Λεγιών, the herd's plunge into the sea, and the man's return to sound mind (σωφρονοῦντα), clothing, and witness in the Decapolis depict his release as overturning violent bondage and valuing his recovery over the lost herd."
    "political.liberation.antiImperialLegionExorcism" (isContested := true),
  synopticReading "R.SE6.MARK5.SWINE" "SRC.SE6.MARK.5.1-20"
    "Permitting two thousand pigs to drown raises harm and location questions"
    "Jesus gives permission (ἐπέτρεψεν, 5:13) for the spirits to enter roughly two thousand pigs, destroying the animals and local herdsmen's stock; in addition, the earliest reading Γερασηνῶν (5:1) names a city roughly thirty-five miles from the lake, prompting ancient scribes to substitute Gadara or Gergesa."
    "criticism.ethics.animalHarmAndGerasaGeography" (isContested := true),

  synopticReading "R.SE6.MARK5.AGENCY" "SRC.SE6.MARK.5.25-34"
    "The woman's touch brings healing and public address as 'Daughter'"
    "After twelve years of bleeding and poverty, the woman acts on her own resolve to touch Jesus' cloak; instead of condemning ritual contact, Jesus brings her forward, addresses her as Θυγάτηρ ('Daughter'), and credits her faith (ἡ πίστις σου σέσωκέν σε)."
    "gender.purity.femaleAgencyAndPublicHonor" (isContested := true),
  synopticReading "R.SE6.MARK5.POWER" "SRC.SE6.MARK.5.25-34"
    "Power leaving Jesus before he knows who touched him shows human limitation"
    "Mark states that Jesus perceived power (δύναμιν) had gone out from him and asked 'Who touched my garments?' (5:30), depicting healing force transmitted through contact and Jesus genuinely not knowing who had touched him until she spoke."
    "christology.kenosis.tactilePowerAndLimitedKnowledge" (isContested := true),

  synopticReading "R.SE6.MARK6.RELATIONAL" "SRC.SE6.MARK.6.1-6"
    "Inability to do mighty works reflects the crowd's refusal of trust"
    "Because Jesus still lays hands on and heals a few sick people (6:5b) and marvels at their distrust (ἀπιστίαν, 6:6), one reading takes οὐκ ἐδύνατο as relational rather than physical: mighty works in Mark are linked to receptive trust, not forced display."
    "miracles.relational.nonCoerciveSignAlignment" (isContested := true),
  synopticReading "R.SE6.MARK6.LIMITATION" "SRC.SE6.MARK.6.1-6"
    "Plain 'he was not able' and astonishment attest limits altered in Matthew"
    "Mark writes literally οὐκ ἐδύνατο ('he was not able', 6:5) and adds that Jesus marveled (ἐθαύμαζεν, 6:6); Matthew 13:58 changes the verb to οὐκ ἐποίησεν ('he did not do') and drops the astonishment, suggesting Mark preserves a starker statement of Jesus' limits."
    "christology.kenosis.embarrassmentPowerLimitation" (isContested := true),

  synopticReading "R.SE6.MARK7.LOGOS" "SRC.SE6.MARK.7.24-30"
    "Mark credits the woman's spoken argument for her daughter's release"
    "In Mark 7:29 Jesus tells the Syrophoenician mother διὰ τοῦτον τὸν λόγον ('because of this word/reply') the demon has left her daughter, explicitly attributing the change from refusal to deliverance to her own counter-argument."
    "gender.inclusion.gentileMotherWinsLogosArgument" (isContested := true),
  synopticReading "R.SE6.MARK7.FRICTION" "SRC.SE6.MARK.7.24-30"
    "The word 'first' signals sequence while leaving the dog comparison intact"
    "Mark's πρῶτον ('first', 7:27, omitted in Codex Bezae and Matthew 15:26) sets a temporal order for feeding the children rather than permanent exclusion, yet comparing a foreign mother's request to tossing children's bread to dogs (κυναρίοις) keeps a harsh ethnic contrast."
    "criticism.ethics.priorityAndDogMetaphorFriction" (isContested := true),

  synopticReading "R.SE6.MARK8.SUFFERING" "SRC.SE6.MARK.8.27-33"
    "The suffering prediction immediately reshapes Peter's confession of Messiah"
    "Right after Peter says σὺ εἶ ὁ Χριστός (8:29), Jesus teaches plainly (παρρησίᾳ) that the Son of Man must (δεῖ) suffer and be rejected, and rebukes Peter as 'Satan' for setting his mind on human things rather than God's."
    "christology.passion.sufferingRedefinesMessiah" (isContested := true),
  synopticReading "R.SE6.MARK8.PETRINE" "SRC.SE6.MARK.8.27-33"
    "Mark moves from Peter's confession straight to rebuke without the keys saying"
    "Unlike Matthew 16:17-19, Mark records no blessing on Peter as rock and no gift of the keys after 8:29, passing directly from the silence command to the passion prediction and public rebuke in sight of the other disciples (8:33)."
    "ecclesiology.comparative.markanSilenceOnPetrineKeys" (isContested := true),

  synopticReading "R.SE6.MARK9.UNBELIEF" "SRC.SE6.MARK.9.14-29"
    "Jesus heals immediately after the father confesses belief mixed with unbelief"
    "The father answers Jesus' saying with πιστεύω· βοήθει μου τῇ ἀπιστίᾳ ('I believe; help my unbelief', 9:24), and Jesus drives out the spirit without demanding unmixed certainty first."
    "epistemology.pastoral.mixedFaithAndHonestDoubt" (isContested := true),
  synopticReading "R.SE6.MARK9.FASTING" "SRC.SE6.MARK.9.14-29"
    "The saying 'all things are possible' and the fasting variant carry cautions"
    "Taken in isolation from the scene, πάντα δυνατὰ τῷ πιστεύοντι ('all things are possible for one who believes', 9:23) can imply failure is always caused by weak faith; in 9:29, the earliest witnesses (01*, 03) read 'by prayer' alone, showing that 'and fasting' (καὶ νηστείᾳ) is a later manuscript addition."
    "text.pastoral.faithMaximAndFastingVariant" (isContested := true),

  synopticReading "R.SE6.MARK9.SAFEGUARDING" "SRC.SE6.MARK.9.33-42"
    "Embracing a child, allowing an outside exorcist, and the millstone warning protect the vulnerable"
    "Jesus answers the Twelve's status rivalry by taking a child in his arms (ἐναγκαλισάμενος), forbids them from stopping an exorcist outside their circle (μὴ κωλύετε), and warns against causing any little one to stumble (σκανδαλίσῃ) with the severe millstone image (μύλος ὀνικός)."
    "safeguarding.ecclesiology.antiGatekeepingAndChildProtection",

  synopticReading "R.SE6.MARK10.GOODNESS" "SRC.SE6.MARK.10.17-31"
    "Questioning 'good teacher' divides readings of Jesus' relation to God"
    "Jesus asks Τί με λέγεις ἀγαθόν; οὐδεὶς ἀγαθὸς εἰ μὴ εἷς ὁ θεός ('Why do you call me good? No one is good except God alone', 10:18; altered in Matthew 19:17). Some readers take this as distinguishing Jesus from the one God; others read it as deflecting casual flattery and pointing the inquirer to God."
    "christology.subordination.goodnessDeflectionDebate" (isContested := true),
  synopticReading "R.SE6.MARK10.DIVESTMENT" "SRC.SE6.MARK.10.17-31"
    "The literal camel saying and shorter text of 10:24 make wealth a hard barrier"
    "Pairing a literal camel (κάμηλον) and sewing needle (10:25) with the shorter Alexandrian text of 10:24 ('how hard it is to enter the kingdom of God', without 'for those who trust in riches') presents wealth itself as a humanly impossible obstacle apart from God."
    "economics.wealth.radicalCamelBarrier" (isContested := true),
  synopticReading "R.SE6.MARK10.STEWARDSHIP" "SRC.SE6.MARK.10.17-31"
    "The command 'one thing you lack' addresses this specific inquirer"
    "Jesus looks at this particular man, loves him (ἠγάπησεν, 10:21), and names what he personally lacks (ἕν σε ὑστερεῖ), whereas other Gospel scenes show supporters retaining homes and resources (compare Luke 8:3; 10:38), leading many readers to treat total sale as a targeted call rather than a uniform rule."
    "economics.stewardship.vocationalDiagnosticCall" (isContested := true),

  synopticReading "R.SE6.MARK11.SANDWICH" "SRC.SE6.MARK.11.12-25"
    "The out-of-season note links the withered fig tree to the temple scene"
    "Mark's aside ὁ γὰρ καιρὸς οὐκ ἦν σύκων ('for it was not the season for figs', 11:13) signals that the leafy tree without fruit (compare Jeremiah 8:13) interprets the enclosed temple action defending a house of prayer 'for all the nations' (πᾶσιν τοῖς ἔθνεσιν)."
    "hermeneutics.mark.intercalatedPropheticSign" (isContested := true),
  synopticReading "R.SE6.MARK11.CURSE" "SRC.SE6.MARK.11.12-25"
    "Read literally, cursing an out-of-season tree looks arbitrary"
    "Because the narrator explicitly notes it was not fig season (11:13), taking the cursing and withering of the tree as a straightforward miracle rather than a symbolic act leaves Jesus condemning a tree for lacking fruit when none could grow."
    "criticism.miracles.outOfSeasonFigCurseObjection" (isContested := true),

  synopticReading "R.SE6.MARK12.SHEMA" "SRC.SE6.MARK.12.28-34"
    "Jesus and a discerning scribe agree on the Shema and love over sacrifice"
    "Mark alone quotes the opening of the Shema (κύριος ὁ θεὸς ἡμῶν κύριος εἷς ἐστιν, Deuteronomy 6:4), and records a scribe agreeing that loving God and neighbor outweighs burnt offerings and sacrifices, whom Jesus commends as answering wisely (νουνεχῶς) and being not far from God's kingdom."
    "hermeneutics.monotheism.shemaAndScribalConvergence",

  synopticReading "R.SE6.MARK12.DEVOTION" "SRC.SE6.MARK.12.41-44"
    "Giving out of poverty contrasts wholehearted offering with surplus gifts"
    "Jesus tells his disciples that the poor widow put in more than all the wealthy donors because they gave from surplus (ἐκ τοῦ περισσεύοντος) while she gave out of her want (ἐκ τῆς ὑστερήσεως αὐτῆς), a contrast widely read as praising proportionate sacrifice."
    "economics.devotion.sacrificialWidowExemplar" (isContested := true),
  synopticReading "R.SE6.MARK12.EXPLOITATION" "SRC.SE6.MARK.12.41-44"
    "Placement between 12:40 and 13:2 frames her loss as a lament over temple extraction"
    "The scene sits directly between Jesus indicting scribes who devour widows' houses (12:40) and predicting the temple's ruin (13:2). Jesus never praises the treasury or tells anyone to imitate her; he states bluntly that she put her whole livelihood (ὅλον τὸν βίον αὐτῆς) into a temple about to fall."
    "justice.temple.widowExploitationLamentCritique" (isContested := true),

  synopticReading "R.SE6.MARK15.LAMENT" "SRC.SE6.MARK.15.33-41"
    "Psalm 22:1, the torn curtain, and watching women frame Jesus' death in scripture"
    "Jesus' sole spoken word in Mark quotes Psalm 22:1, a lament psalm that moves toward trust and vindication; at his death the temple curtain tears from top to bottom (ἐσχίσθη), a Roman centurion speaks, and named Galilean women remain watching after the male disciples fled."
    "atonement.lament.psalm22SolidarityAndOpenAccess" (isContested := true),
  synopticReading "R.SE6.MARK15.DERELICTION" "SRC.SE6.MARK.15.33-41"
    "The unsoftened cry of abandonment stands in sharp tension with later Gospel scenes"
    "Mark records only ἐγκατέλιπές με ('why have you forsaken me?', 15:34), whereas Luke 23:46 and John 19:30 supply calm final words; Codex Bezae's substitution ὠνείδισάς με ('reproached me') confirms early scribal unease with Jesus crying out in divine abandonment."
    "christology.theodicy.abandonmentImpassibilityCrisis" (isContested := true),
  synopticReading "R.SE6.MARK15.CENTURION" "SRC.SE6.MARK.15.33-41"
    "Anarthrous huios theou from a Roman officer allows three distinct readings"
    "Because υἱὸς θεοῦ in 15:39 lacks the Greek definite article and is spoken by a Roman centurion overseeing an execution, readers debate whether it means 'the Son of God' (echoing 1:1), 'a son of a god' in Roman heroic usage, or bitter irony."
    "christology.syntax.anarthrousCenturionConfession" (isContested := true),

  -- =========================================================================
  -- 3. Luke Readings
  -- =========================================================================

  synopticReading "R.SE6.LUKE1.CONSENT" "SRC.SE6.LUKE.1.26-38"
    "Gabriel answers Mary's question and waits for her optative assent"
    "The announcement precedes conception, Gabriel answers Mary's practical question ('since I do not know a man', 1:34), and Mary replies with a volitive optative (γένοιτό μοι κατὰ τὸ ῥῆμά σου, 'may it happen to me according to your word', 1:38), expressing willing consent."
    "gender.agency.marianConsentAndDiscipleship" (isContested := true),
  synopticReading "R.SE6.LUKE1.ASYMMETRY" "SRC.SE6.LUKE.1.26-38"
    "Unequal status in 'servant of the Lord' and silence elsewhere raise questions"
    "Mary calls herself ἡ δούλη κυρίου ('the female servant/slave of the Lord') before a heavenly messenger announcing what will happen, highlighting steep power inequality; in addition, Mark and Paul do not mention a virginal conception, keeping the narrative's historical origin debated."
    "criticism.gender.consentAsymmetryAndHistoricity" (isContested := true),

  synopticReading "R.SE6.LUKE2.COUNTERIMPERIAL" "SRC.SE6.LUKE.2.1-14"
    "Applying Augustan titles to a manger child contrasts him with Caesar"
    "Setting the birth under Caesar Augustus's decree (2:1) while angels announce σωτήρ ('savior'), κύριος ('lord'), εἰρήνη ('peace'), and good news (εὐαγγελίζομαι) for an infant in a feeding trough (φάτνῃ) transfers terms familiar from Roman imperial inscriptions to a child announced to shepherds."
    "political.christology.counterImperialIncarnation" (isContested := true),
  synopticReading "R.SE6.LUKE2.QUIRINIUS" "SRC.SE6.LUKE.2.1-14"
    "Linking the census to Quirinius conflicts with Herod's death in 4 BCE"
    "Josephus dates Quirinius's governorship and Judean census to 6 CE, roughly ten years after Herod the Great died in 4 BCE (presupposed in Luke 1:5 and Matthew 2:1). Proposals translating πρώτη as 'before' remain grammatically disputed, making 2:2 a major chronological crux."
    "history.chronology.quiriniusCensusConflict" (isContested := true),

  synopticReading "R.SE6.LUKE3.REDISTRIBUTION" "SRC.SE6.LUKE.3.7-14"
    "John defines fruits of repentance through sharing goods and ending extortion"
    "Asked what to do, John commands sharing a second tunic and food (μεταδότω), forbids tax collectors from taking more than appointed, and forbids soldiers from violent intimidation (διασείσητε) or false accusation (συκοφαντήσητε), tying repentance to concrete economic conduct."
    "economics.repentance.embodiedSharingAndAntiExtortion" (isContested := true),
  synopticReading "R.SE6.LUKE3.VOCATION" "SRC.SE6.LUKE.3.7-14"
    "Allowing tax collectors and soldiers to remain in their posts divides readers"
    "John tells tax collectors to collect only what is appointed and soldiers to be content with their wages (3:13-14) without instructing either group to resign, sustaining debate between working honestly inside state offices and withdrawing from military service."
    "political.ethics.institutionalReformVsPacifism" (isContested := true),

  synopticReading "R.SE6.LUKE4.UNIVERSAL" "SRC.SE6.LUKE.4.22-30"
    "Elijah and Elisha's examples challenge hometown expectations using Israel's own scriptures"
    "Citing 1 Kings 17 (the Sidonian widow of Zarephath) and 2 Kings 5 (Naaman the Syrian) with the exceptive phrase εἰ μή ('except / only') shows God sending prophetic help beyond Israel and triggers the synagogue's sudden fury (θυμοῦ)."
    "soteriology.inclusion.antiEthnocentricMercy" (isContested := true),
  synopticReading "R.SE6.LUKE4.REJECTION" "SRC.SE6.LUKE.4.22-30"
    "The abrupt swing from praise to cliff violence reflects Lukan narrative shaping"
    "Moving in six verses from amazement at Jesus' gracious words (4:22) to an attempt to throw him off a cliff (4:28-29) condenses into one Nazareth episode Luke's wider pattern of hometown rejection and mission turning toward Gentiles, which belongs to that specific scene rather than a general judgment on Jewish hearers."
    "history.redaction.nazarethRejectionPolemicRisk" (isContested := true),

  synopticReading "R.SE6.LUKE6.MATERIAL" "SRC.SE6.LUKE.6.20-26"
    "Unqualified 'poor' and 'rich' with 'now' name material economic reversal"
    "Luke writes οἱ πτωχοί ('the poor') and οἱ πεινῶντες νῦν ('those hungry now') without Matthew 5:3's 'in spirit', and pairs them with four matching woes on the rich (οὐαὶ ὑμῖν τοῖς πλουσίοις) and those full now, anchoring the reversal in literal economic conditions."
    "economics.justice.materialSolidarityAndReversal" (isContested := true),
  synopticReading "R.SE6.LUKE6.HARMONIZING" "SRC.SE6.LUKE.6.20-26"
    "Reading alongside Matthew 5:3 and 6:22, 26 links the woes to discipleship"
    "Because Jesus looks directly at his disciples (6:20) and the fourth pair contrasts persecution for the Son of Man with being flattered like false prophets (6:22, 26), another reading compares Luke with Matthew 5:3 so the blessings and woes address faithful need versus self-satisfied comfort."
    "hermeneutics.economics.covenantalHarmonizingScope" (isContested := true),

  synopticReading "R.SE6.LUKE7.EVIDENTIAL" "SRC.SE6.LUKE.7.36-50"
    "The two-debtors parable makes the woman's love the sign of prior forgiveness"
    "In 7:41-43, debt cancellation comes first and greater love follows; combined with perfect passive ἀφέωνται ('have been forgiven', 7:47) and 'your faith has saved you' (7:50), this supports an evidential reading of ὅτι: her great love shows that her many sins have already been forgiven."
    "soteriology.grace.evidentialLoveFromForgiveness" (isContested := true),
  synopticReading "R.SE6.LUKE7.CAUSAL" "SRC.SE6.LUKE.7.36-50"
    "A causal reading of hoti and an unnamed subject mark distinct interpretive paths"
    "Grammatically, ὅτι in 7:47 can also be read causally ('her many sins are forgiven because she loved much'), a syntax invoked in debates over love and pardon; the text leaves the woman unnamed and never identifies her with Mary Magdalene, who first appears separately in 8:2."
    "hermeneutics.reception.causalHotiAndStigmaCorrection" (isContested := true),

  synopticReading "R.SE6.LUKE8.PATRONS" "SRC.SE6.LUKE.8.1-3"
    "Named Galilean women travel with Jesus and fund the group from their means"
    "Luke lists Mary Magdalene, Joanna wife of Herod's steward Chuza, Susanna, and many other women right beside the Twelve, using imperfect διηκόνουν ('were providing for') with ἐκ τῶν ὑπαρχόντων αὐταῖς ('out of their own resources') to record sustained female travel and financial support."
    "gender.ecclesiology.womenPatronsAndCoDisciples",

  synopticReading "R.SE6.LUKE9.NONVIOLENT" "SRC.SE6.LUKE.9.51-56"
    "Rebuking the call for fire breaks with Elijah's precedent in 2 Kings 1"
    "When James and John echo 2 Kings 1:10-12 by asking to call down fire from heaven to consume (ἀναλῶσαι) an inhospitable Samaritan village, Jesus turns, rebukes them (ἐπετίμησεν αὐτοῖς), and moves on to another village."
    "nonviolence.canon.repudiationOfRetaliatoryFire" (isContested := true),
  synopticReading "R.SE6.LUKE9.TEXTUAL" "SRC.SE6.LUKE.9.51-56"
    "The explanatory 'Son of Man came to save lives' words are a later addition"
    "P45, P75, Sinaiticus, and Vaticanus end 9:55-56 with Jesus' terse rebuke and departure, without 'you do not know what spirit you are of' or 'the Son of Man came not to destroy human lives but to save them'; those clauses enter through Codex Bezae and later manuscripts."
    "text.nonviolence.shortTextVsWesternGloss" (isContested := true),

  synopticReading "R.SE6.LUKE10.STUDENT" "SRC.SE6.LUKE.10.38-42"
    "Jesus protects Mary's place sitting at his feet as a student of his word"
    "Mary takes the posture of a student listening to a teacher (παρακαθεσθεῖσα πρὸς τοὺς πόδας, compare Acts 22:3), and Jesus declines Martha's request to send her back to serving, calling Mary's choice τὴν ἀγαθὴν μερίδα ('the good portion') that will not be taken from her."
    "gender.discipleship.womanStudentDefense" (isContested := true),
  synopticReading "R.SE6.LUKE10.DIAKONIA" "SRC.SE6.LUKE.10.38-42"
    "Martha acts as independent householder while 10:42 has three textual forms"
    "Luke 10:38 names Martha as the householder who welcomes Jesus into her home, and Jesus' reply addresses her anxious distraction (μεριμνᾷς καὶ θορυβάζῃ) rather than condemning service (διακονία) itself; in addition, 10:42 varies across 'few things are needed, or one' (01, 03), 'one thing is needed' (P45, P75, 02), and complete omission (05)."
    "criticism.gender.diakoniaDevaluationAndTextCrux" (isContested := true),

  synopticReading "R.SE6.LUKE11.GATEKEEPING" "SRC.SE6.LUKE.11.37-54"
    "The woes indict piling heavy burdens on others and removing the key of knowledge"
    "Jesus charges the legal experts (νομικοί) with loading people with burdens hard to bear (φορτία δυσβάστακτα) without lifting a finger themselves (11:46) and with taking away τὴν κλεῖδα τῆς γνώσεως ('the key of knowledge', 11:52), blocking entry for those trying to enter."
    "safeguarding.authority.antiGatekeepingBurdenCritique" (isContested := true),
  synopticReading "R.SE6.LUKE11.GENERALIZATION" "SRC.SE6.LUKE.11.37-54"
    "Broad wording against Pharisees and 'this generation' belongs to table conflict"
    "Addressing 'you Pharisees' as a group and declaring that 'this generation' will answer for the blood of all the prophets (11:50-51) uses sweeping speech forged in an intense meal confrontation and subsequent ambush (11:53-54), rather than describing every Pharisee indiscriminately."
    "history.reception.polemicGeneralizationHazard" (isContested := true),

  synopticReading "R.SE6.LUKE12.PLEONEXIA" "SRC.SE6.LUKE.12.13-21"
    "The rich fool parable warns against hoarding surplus for oneself alone"
    "Even a harvest earned without theft earns the address Ἄφρων ('fool', 12:20) when the owner builds bigger barns solely to store up for himself (θησαυρίζων ἑαυτῷ) while forgetting that his life (ψυχήν) can be called back like a loan (ἀπαιτοῦσιν) that very night."
    "economics.ethics.antiHoardingMortalityWisdom",

  synopticReading "R.SE6.LUKE14.INCLUSION" "SRC.SE6.LUKE.14.7-24"
    "Inviting poor and disabled guests breaks reciprocity with persistent welcome"
    "Telling hosts to invite the poor, crippled (ἀναπείρους), lame, and blind explicitly targets guests who cannot repay (οὐκ ἔχουσιν ἀνταποδοῦναι, 14:14), and sending one lone servant to 'press/strongly urge' (ἀνάγκασον) roadside outsiders into the banquet depicts insistent hospitality overcoming reluctance."
    "disability.hospitality.nonReciprocalUrgentWelcome" (isContested := true),
  synopticReading "R.SE6.LUKE14.COMPELLE" "SRC.SE6.LUKE.14.7-24"
    "The verb anankason also means 'compel' and was read coercively in later history"
    "Because ἀναγκάζω (Latin compelle intrare) can denote compulsion as well as strong urging, later interpreters from the fourth century onward cited 14:23 to defend coerced religious conformity, a reading that detaches the verb from the solitary household servant in the parable."
    "history.coercion.compelleIntrareAbuseReception" (isContested := true),

  synopticReading "R.SE6.LUKE16.SHREWD" "SRC.SE6.LUKE.16.1-15"
    "The master praises crisis foresight while 16:13 forbids serving Mammon"
    "Verse 16:8 specifies that the master praised the dishonest manager because he acted shrewdly (ὅτι φρονίμως ἐποίησεν), not for dishonesty; the follow-up sayings urge using tainted wealth (μαμωνᾶ τῆς ἀδικίας) to make friends (16:9) while declaring it impossible to serve both God and Mammon (16:13)."
    "economics.parables.shrewdRedistributionAFortiori" (isContested := true),
  synopticReading "R.SE6.LUKE16.USURY" "SRC.SE6.LUKE.16.1-15"
    "The debt reductions may represent the manager waiving his own commission or interest"
    "Reconstructions of first-century estate agency propose that the steward cut out his own markup or prohibited interest included in the oil and wheat notes, allowing him to win debtors' goodwill while leaving the master unable to protest publicly without exposing illicit interest."
    "history.economics.usuryCancellationTurn" (isContested := true),
  synopticReading "R.SE6.LUKE16.SCANDAL" "SRC.SE6.LUKE.16.1-15"
    "Praising a dishonest steward leaves an unresolved ethical shock across layered sayings"
    "Commending a manager who alters his master's promissory notes to protect himself after wasting property remains morally jarring, and the sequence of loosely joined applications in 16:8b-13 shows multiple sayings gathered around a difficult parable."
    "criticism.parables.moralScandalRedactionTension" (isContested := true),

  synopticReading "R.SE6.LUKE17.OUTSIDER" "SRC.SE6.LUKE.17.11-19"
    "Only the Samaritan foreigner returns to give thanks and hears his faith saved him"
    "All ten lepers are cleansed on the way to the priests (17:14), yet Jesus highlights that only ὁ ἀλλογενὴς οὗτος ('this foreigner', 17:18, using the temple inscription's word for non-Jews) returned praising God and giving thanks, distinguishing physical cure from grateful faith (σέσωκεν)."
    "soteriology.inclusion.outsiderGratitudeReversal",

  synopticReading "R.SE6.LUKE18.JUSTIFIED" "SRC.SE6.LUKE.18.9-14"
    "The tax collector goes home justified on the basis of a plea for mercy"
    "Told to people who trusted in themselves as righteous and despised others (18:9), the parable contrasts the Pharisee's self-comparing thanks with the tax collector's plea ἱλάσθητί μοι τῷ ἁμαρτωλῷ ('be merciful to me, the sinner'), concluding that he went home δεδικαιωμένος ('justified') rather than the other (παρ’ ἐκεῖνον)."
    "soteriology.humility.justificationOverSelfRighteousness" (isContested := true),
  synopticReading "R.SE6.LUKE18.CARICATURE" "SRC.SE6.LUKE.18.9-14"
    "The reversal relied on respected Pharisaic observance rather than a hostile type"
    "Fasting twice a week and tithing all income (18:12) represented admired piety to first-century Jewish hearers, which is why the verdict παρ’ ἐκεῖνον ('rather than that one') was startling; reading 'Pharisee' as a shorthand for bad faith flattens the original surprise."
    "history.reception.phariseeStereotypeCaution" (isContested := true),

  synopticReading "R.SE6.LUKE22.METAPHOR" "SRC.SE6.LUKE.22.35-38"
    "The sword saying warns figuratively of coming hostility, cut off by 'Enough!'"
    "Jesus links buying a sword directly to Isaiah 53:12 ('counted with the lawless', 22:37); when the disciples literally show two blades, ἱκανόν ἐστιν ('Enough of that!', compare LXX Deuteronomy 3:26) breaks off the misunderstanding, and shortly afterward in 22:49-51 Jesus halts the strike and heals the severed ear."
    "nonviolence.hermeneutics.metaphoricalEnoughAndHealing" (isContested := true),
  synopticReading "R.SE6.LUKE22.SELFDEFENSE" "SRC.SE6.LUKE.22.35-38"
    "Reversing the earlier unarmed mission can be read as permitting travel defense"
    "Taking ἀλλὰ νῦν ('but now', 22:36) literally alongside taking a moneybag and knapsack (reversing Luke 9:3 and 10:4), another reading understands Jesus to permit ordinary personal protection on dangerous roads once the protected mission period ends."
    "ethics.selfDefense.prudentProtectionShift" (isContested := true),
  synopticReading "R.SE6.LUKE22.ARMED" "SRC.SE6.LUKE.22.35-38"
    "Two swords already on hand at the table point to armed disciples at arrest"
    "The disciples' immediate reply ἰδοὺ μάχαιραι ὧδε δύο ('Look, here are two swords', 22:38) together with a follower striking the high priest's slave at the arrest (attested in all four Gospels) indicates that some in Jesus' circle carried blades that night."
    "history.violence.armedFollowersGethsemaneTension" (isContested := true),

  synopticReading "R.SE6.LUKE24.LEROS" "SRC.SE6.LUKE.24.1-12"
    "Recording that the apostles dismissed the women's words as lēros cuts against tidy invention"
    "Luke names Mary Magdalene, Joanna, and Mary the mother of James as the first reporters and states that their words seemed like λῆρος ('nonsense / delirious talk') to the apostles, who kept disbelieving (ἠπίστουν, 24:11), a detail unflattering to the male leaders and unlikely to be invented to flatter them."
    "witness.resurrection.embarrassingDisbeliefWomenReport" (isContested := true),
  synopticReading "R.SE6.LUKE24.WESTERN" "SRC.SE6.LUKE.24.1-12"
    "Codex Bezae's omissions and the Galilee shift show textual and narrative differences"
    "Codex Bezae and several Old Latin witnesses omit 24:6a ('He is not here, but has been raised') and all of 24:12 (Peter running to the tomb), while Luke 24:6 changes Mark 16:7's future meeting in Galilee into 'remember how he told you while still in Galilee', illustrating manuscript and narrative variation among the Gospel accounts."
    "text.resurrection.westernOmissionsAndGalileeShift" (isContested := true)
]

/-- Every source ID in `se6SynopticsSources` is non-empty and unique. -/
theorem se6SynopticsSources_valid : sourceIdsValid se6SynopticsSources = true := by decide

/-- Every reading in `se6SynopticsReadings` has a unique non-empty ID and
resolves to a source in `se6SynopticsSources`. -/
theorem se6SynopticsReadings_valid :
    readingsValid se6SynopticsSources se6SynopticsReadings = true := by decide

/-- Exact counts of primary passages and reading options. -/
theorem se6SynopticsSources_count : se6SynopticsSources.length = 52 ∧ se6SynopticsReadings.length = 105 := by decide

end DDF.Sources
