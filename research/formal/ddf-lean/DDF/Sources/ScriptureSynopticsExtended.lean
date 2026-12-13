import DDF.Sources.Schema

/-!
# Synoptic Gospel passages

The citation harvest provides verse leads. The selection also includes the requested
contexts beyond those leads. Matthew 13 pairs the parable with its private explanation.
In Mark 10:42-45 the new anchor covers 10:42-44. The companion registry supplies 10:45.

The Greek excerpts follow Nestle-Aland, Novum Testamentum Graece, 28th ed.
The verse numbers beside a title locate its excerpts in order. An ellipsis marks
omitted words. Single and double brackets retain the edition's textual judgments.
Transliteration uses ē and ō, represents iota subscript with i, marks rough
breathing with h and omits accents.
[Greek edition](https://www.die-bibel.de/bibel/NA28/MAT.1)

Manuscript notes distinguish surviving letters from reconstructed text in damaged
papyri. B denotes Vaticanus (03). Gregory-Aland numbers identify the manuscripts
in the Center for New Testament Restoration transcriptions.
[Manuscript transcriptions](https://github.com/Center-for-New-Testament-Restoration/transcriptions)
-/

namespace DDF.Sources

namespace InternalScriptureSynopticsExtended1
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

end InternalScriptureSynopticsExtended1
open InternalScriptureSynopticsExtended1

/-- Greek excerpts with inflected forms, witnesses and audiences. -/
def synopticsExtendedSources : List SourceRecord := [
  synopticAnchor "SRC.NT.SYN.MATT.1.23" "Matthew" "1:23"
    "Emmanuel in the fulfillment citation"
    "καλέσουσιν τὸ ὄνομα αὐτοῦ Ἐμμανουήλ … μεθ’ ἡμῶν ὁ θεός"
    "kalesousin to onoma autou Emmanouēl … meth’ hēmōn ho theos"
    [⟨"καλέω", "kaleō",
      "καλέσουσιν, future active indicative, third plural. The unnamed callers supply the subject of the \
       naming formula.",
      ["call", "give a name"]⟩,
     ⟨"Ἐμμανουήλ", "Emmanouēl",
      "Indeclinable Semitic proper name. It serves as the predicate accusative in the naming formula. \
       Matthew gives its Greek interpretation.",
      ["Emmanuel", "God with us"]⟩]
    [⟨"NA28 / Vaticanus (03)",
      "The plural verb of naming and the Greek interpretation of Emmanuel both occur in 1:23. B retains \
       the plural.",
      "The naming and its explanation are jointly attested."⟩]
    "Fulfillment citation in an infancy narrative"
    "The angel has addressed Joseph. The narrator explains the cited name to readers of the birth account.",
  synopticAnchor "SRC.NT.SYN.MATT.3.11-12" "Matthew" "3:11-12"
    "Spirit, fire and the winnowing floor"  -- 3:11, 3:12
    "ἐν πνεύματι ἁγίῳ καὶ πυρί … τὸ δὲ ἄχυρον κατακαύσει πυρὶ ἀσβέστῳ"
    "en pneumati hagiōi kai pyri … to de achyron katakausei pyri asbestōi"
    [⟨"ἄχυρον", "achyron",
      "ἄχυρον, accusative neuter singular. Chaff is the object of the second action on the threshing \
       floor.",
      ["chaff", "husks"]⟩,
     ⟨"κατακαίω", "katakaiō",
      "κατακαύσει, future active indicative, third singular. The coming one burns what the winnowing \
       separates.",
      ["burn up", "consume by fire"]⟩,
     ⟨"ἄσβεστος", "asbestos",
      "ἀσβέστῳ, dative neuter singular, modifying the instrumental πυρί.",
      ["unquenchable", "inextinguishable"]⟩]
    [⟨"NA28 / Sinaiticus (01)",
      "The witnesses place the promise of Spirit and fire in 3:11 and the burning of chaff in 3:12. The \
       adjective qualifies the fire.",
      "Both clauses are available for comparison."⟩,
     ⟨"P101",
      "The damaged leaf preserves parts of the Spirit and fire clause and the opening of 3:12. It breaks \
       off before the fate of the chaff.",
      "Fragmentary support limited to the earlier wording."⟩]
    "Prophetic baptismal proclamation with a harvest image"
    "John addresses people coming to the Jordan. The warning follows his direct challenge to Pharisees and \
     Sadducees.",
  synopticAnchor "SRC.NT.SYN.MATT.4.1-11" "Matthew" "4:1-11"
    "Testing God in the wilderness"  -- 4:7
    "γέγραπται· οὐκ ἐκπειράσεις κύριον τὸν θεόν σου"
    "gegraptai, ouk ekpeiraseis kyrion ton theon sou"
    [⟨"γράφω", "graphō",
      "γέγραπται, perfect passive indicative, third singular. The formula presents the quotation as a \
       standing scriptural word.",
      ["write", "set down in writing"]⟩,
     ⟨"ἐκπειράζω", "ekpeirazō",
      "ἐκπειράσεις, future active indicative, second singular. With the negative it voices the prohibition \
       in Deuteronomy 6:16.",
      ["put to the test", "demand proof from"]⟩]
    [⟨"NA28 / Vaticanus (03)",
      "At 4:7 B retains the quotation formula and the negative future in the reply to the tempter's appeal \
       to the psalm.",
      "The two parts of the reply are attested together."⟩]
    "Wilderness testing narrative with competing scriptural citations"
    "Jesus replies to the tempter at the temple. The scene invites readers to evaluate the proposed use of \
     a promise of protection.",
  synopticAnchor "SRC.NT.SYN.MATT.6.9-15" "Matthew" "6:9-15"
    "Shared debts and reciprocal forgiveness"  -- 6:12
    "ἄφες ἡμῖν τὰ ὀφειλήματα ἡμῶν, ὡς καὶ ἡμεῖς ἀφήκαμεν"
    "aphes hēmin ta opheilēmata hēmōn, hōs kai hēmeis aphēkamen"
    [⟨"ἀφίημι", "aphiēmi",
      "ἄφες is a second singular aorist active imperative. ἀφήκαμεν is a first plural aorist active \
       indicative with the petitioners as subject.",
      ["release", "cancel a debt", "forgive"]⟩,
     ⟨"ὀφείλημα", "opheilēma",
      "ὀφειλήματα, accusative neuter plural. The object of release supplies the prayer's debt metaphor.",
      ["amount owed", "debt", "obligation"]⟩]
    [⟨"NA28 / Vaticanus (03)",
      "B has the aorist for the petitioners' forgiveness in 6:12. Its text of 6:13 closes with the \
       petition for deliverance, as in Sinaiticus.",
      "The later liturgical doxology varies independently of the debt petition."⟩]
    "Model prayer and explanatory sayings in the Sermon on the Mount"
    "Jesus gives disciples a communal prayer. The plural petition and the explanation in 6:14-15 concern \
     how the petitioners treat other people.",
  synopticAnchor "SRC.NT.SYN.MATT.7.1-5" "Matthew" "7:1-5"
    "Judgment and the order of correction"  -- 7:1, 7:5
    "Μὴ κρίνετε, ἵνα μὴ κριθῆτε … ἔκβαλε πρῶτον … καὶ τότε διαβλέψεις"
    "Mē krinete, hina mē krithēte … ekbale prōton … kai tote diablepseis"
    [⟨"κρίνω", "krinō",
      "κρίνετε is a present active imperative, second plural. κριθῆτε is an aorist passive subjunctive, \
       second plural, after ἵνα.",
      ["judge", "pass sentence", "evaluate"]⟩,
     ⟨"διαβλέπω", "diablepō",
      "διαβλέψεις, future active indicative, second singular. τότε makes clear sight follow removal of the \
       speaker's own beam.",
      ["see clearly", "recover clear sight"]⟩]
    [⟨"NA28 / Vaticanus (03)",
      "The shift from plural warning to singular instruction and the sequence first, then in 7:5 both \
       appear in B.",
      "The order of the two actions is explicit."⟩]
    "Warning and hyperbolic illustration in the Sermon on the Mount"
    "Jesus addresses his hearers collectively, then singles out the would-be corrector of a fellow \
     disciple.",
  synopticAnchor "SRC.NT.SYN.MATT.7.15-23" "Matthew" "7:15-23"
    "Fruits, profession and doing the Father's will"  -- 7:16, 7:21
    "ἀπὸ τῶν καρπῶν αὐτῶν ἐπιγνώσεσθε αὐτούς … ὁ ποιῶν τὸ θέλημα τοῦ πατρός μου"
    "apo tōn karpōn autōn epignōsesthe autous … ho poiōn to thelēma tou patros mou"
    [⟨"καρπός", "karpos",
      "καρπῶν, genitive masculine plural governed by ἀπό. The tree's fruit supplies the means of \
       recognition.",
      ["fruit", "yield", "result"]⟩,
     ⟨"ἐπιγινώσκω", "epiginōskō",
      "ἐπιγνώσεσθε, future middle indicative, second plural. The hearers are to recognize the prophets.",
      ["recognize", "identify"]⟩,
     ⟨"ποιέω", "poieō",
      "ποιῶν, present active participle, nominative masculine singular. The article identifies the one who \
       does the Father's will.",
      ["do", "carry out"]⟩]
    [⟨"NA28 / Vaticanus (03)",
      "B preserves the recognition formula at 7:16 and Jesus' disavowal at 7:23. The fruit saying first \
       concerns false prophets.",
      "The warning has both communal and eschatological settings."⟩]
    "Prophetic warning and judgment scene in the Sermon on the Mount"
    "Hearers must discern self-presenting prophets. The second scene addresses people appealing to their \
     ministry in Jesus' name.",
  synopticAnchor "SRC.NT.SYN.MATT.10.29-31" "Matthew" "10:29-31"
    "Sparrows and the Father's care"  -- 10:29, 10:30
    "ἄνευ τοῦ πατρὸς ὑμῶν … πᾶσαι ἠριθμημέναι εἰσίν"
    "aneu tou patros hymōn … pasai ērithmēmenai eisin"
    [⟨"ἄνευ", "aneu",
      "Preposition governing the genitive πατρός. The phrase leaves the manner of the Father's relation to \
       the fall unstated.",
      ["without", "apart from"]⟩,
     ⟨"ἀριθμέω", "arithmeō",
      "ἠριθμημέναι, perfect passive participle, nominative feminine plural, agreeing with hairs in a \
       periphrastic perfect.",
      ["number", "count"]⟩]
    [⟨"NA28 / Vaticanus (03)",
      "B, like the printed text, leaves the phrase about the Father without an explicit noun for will or \
       permission. The next saying speaks of counted hairs.",
      "The nature of the relation in 10:29 requires interpretation."⟩]
    "Assurance by comparison in a mission discourse"
    "Jesus addresses the disciples facing threats in their mission. The comparison moves from a sparrow's \
     fall to the worth of those he sends.",
  synopticAnchor "SRC.NT.SYN.MATT.11.28-30" "Matthew" "11:28-30"
    "Rest under the teacher's yoke"  -- 11:28, 11:29
    "κἀγὼ ἀναπαύσω ὑμᾶς … ἄρατε τὸν ζυγόν μου"
    "kagō anapausō hymas … arate ton zygon mou"
    [⟨"ἀναπαύω", "anapauō",
      "ἀναπαύσω, future active indicative, first singular. Jesus promises rest to the people he invites.",
      ["give rest", "refresh"]⟩,
     ⟨"ζυγός", "zygos",
      "ζυγόν, accusative masculine singular, object of the imperative to take up the teacher's yoke.",
      ["yoke", "burden of service"]⟩]
    [⟨"NA28 / Vaticanus (03)",
      "B gives Jesus as the speaker of the first-person promise and retains the possessive on the yoke in \
       11:29.",
      "The speaker both gives rest and invites discipleship."⟩]
    "Wisdom invitation with an agricultural image"
    "Jesus directly invites all who toil and carry burdens. He identifies himself as the teacher from whom \
     they may learn.",
  synopticAnchor "SRC.NT.SYN.MATT.12.28" "Matthew" "12:28"
    "Exorcism and the arrival of the kingdom"
    "ἐν πνεύματι θεοῦ ἐγὼ ἐκβάλλω τὰ δαιμόνια … ἔφθασεν ἐφ’ ὑμᾶς ἡ βασιλεία τοῦ θεοῦ"
    "en pneumati theou egō ekballō ta daimonia … ephthasen eph’ hymas hē basileia tou theou"
    [⟨"ἐκβάλλω", "ekballō",
      "ἐκβάλλω, present active indicative, first singular. The instrumental phrase names God's Spirit in \
       the act of expulsion.",
      ["drive out", "expel"]⟩,
     ⟨"φθάνω", "phthanō",
      "ἔφθασεν, aorist active indicative, third singular. The kingdom is the subject and the hearers are \
       the goal.",
      ["reach", "come upon", "arrive"]⟩]
    [⟨"NA28 / Vaticanus (03)",
      "B has God's Spirit in the conditional premise and the kingdom's arrival in the conclusion. The \
       instrumental wording is distinctive to Matthew in this parallel.",
      "The argument depends on the two clauses together."⟩]
    "Controversy saying in response to an exorcism accusation"
    "Jesus replies to Pharisees who attributed the expulsion of demons to their ruler. The plural pronoun \
     includes his opponents among those the kingdom reaches.",
  synopticAnchor "SRC.NT.SYN.MATT.13.24-30.36-43" "Matthew" "13:24-30, 36-43"
    "The weeds and the interpretation of the harvest"  -- 13:30, 13:40, 13:42, 13:43
    "ἄφετε συναυξάνεσθαι ἀμφότερα … πυρὶ [κατα]καίεται … εἰς τὴν κάμινον τοῦ πυρός … ἐκεῖ ἔσται ὁ κλαυθμὸς … οἱ δίκαιοι ἐκλάμψουσιν"
    "aphete synauxanesthai amphotera … pyri [kata]kaietai … eis tēn kaminon tou pyros … ekei estai ho klauthmos … hoi dikaioi eklampsousin"
    [⟨"συναυξάνομαι", "synauxanomai",
      "συναυξάνεσθαι, present middle/passive infinitive after ἄφετε. Both crops are to grow in the same \
       field.",
      ["grow together", "grow alongside"]⟩,
     ⟨"κάμινος", "kaminos",
      "κάμινον, accusative feminine singular governed by εἰς. The destination in the interpretation \
       corresponds to the burning of the weeds.",
      ["furnace", "kiln"]⟩,
     ⟨"κλαυθμός", "klauthmos",
      "κλαυθμός, nominative masculine singular, subject of the future ἔσται in the saying about lament.",
      ["weeping", "lamentation"]⟩,
     ⟨"ἐκλάμπω", "eklampō",
      "ἐκλάμψουσιν, future active indicative, third plural. The righteous shine in an image recalling \
       Daniel 12:3.",
      ["shine forth", "radiate"]⟩]
    [⟨"NA28",
      "At 13:40 the brackets around κατα mark uncertainty about the prefix of the verb for burning. The \
       furnace and weeping appear together in 13:42.",
      "The variant concerns the verb's form."⟩,
     ⟨"Sinaiticus (01) / Vaticanus (03)",
      "Both codices have the compound verb at 13:40. B also has the instruction to let both crops grow \
       until harvest at 13:30.",
      "The narrative and its explanation can be compared within one Gospel."⟩]
    "Agricultural parable followed by a private allegorical interpretation"
    "The householder addresses servants in the story told to the crowds. In the house Jesus answers the \
     disciples and assigns the gathering at the end of the age to angels.",
  synopticAnchor "SRC.NT.SYN.MATT.16.13-20" "Matthew" "16:13-20"
    "Peter's confession and the rock saying"  -- 16:16, 16:18
    "σὺ εἶ ὁ χριστὸς … σὺ εἶ Πέτρος, καὶ ἐπὶ ταύτῃ τῇ πέτρᾳ"
    "sy ei ho christos … sy ei Petros, kai epi tautēi tēi petrai"
    [⟨"χριστός", "christos",
      "χριστός, nominative masculine singular with the article, predicate of Peter's second-person \
       confession.",
      ["anointed one", "Messiah"]⟩,
     ⟨"πέτρα", "petra",
      "πέτρᾳ, dative feminine singular after ἐπί. The demonstrative and the preceding name Πέτρος generate \
       the rock wordplay.",
      ["rock", "bedrock"]⟩]
    [⟨"NA28 / Vaticanus (03)",
      "B gives Peter's name and the demonstrative with rock in the same sentence at 16:18. Jesus is the \
       first-person subject of the building verb.",
      "The wordplay is present. Its ecclesial referent is disputed."⟩]
    "Confession dialogue, beatitude and commission"
    "Jesus questions the disciples near Caesarea Philippi. Simon answers for the group, and Jesus replies \
     to him in the singular.",
  synopticAnchor "SRC.NT.SYN.MATT.18.1-5" "Matthew" "18:1-5"
    "Greatness and the child in the midst"  -- 18:4
    "ταπεινώσει ἑαυτὸν ὡς τὸ παιδίον τοῦτο"
    "tapeinōsei heauton hōs to paidion touto"
    [⟨"ταπεινόω", "tapeinoō",
      "ταπεινώσει, future active indicative, third singular, with the reflexive object ἑαυτόν.",
      ["lower", "humble"]⟩,
     ⟨"παιδίον", "paidion",
      "παιδίον, neuter singular. The nominative and accusative coincide in form. The demonstrative points \
       to the child Jesus has placed among them.",
      ["child", "young child"]⟩]
    [⟨"NA28 / Sinaiticus (01) / Vaticanus (03)",
      "Both codices retain the reflexive act of humbling oneself and the demonstrative pointing to this \
       child at 18:4.",
      "The comparison has a specific narrative referent."⟩]
    "Enacted teaching within the discourse to the disciples"
    "The disciples ask about greatness in the kingdom. Jesus sets a child among them and turns their \
     question toward humility and welcome.",
  synopticAnchor "SRC.NT.SYN.MATT.18.21-35" "Matthew" "18:21-35"
    "Peter's question and the released debt"  -- 18:22, 18:35
    "ἕως ἑβδομηκοντάκις ἑπτά … ἀφῆτε ἕκαστος τῷ ἀδελφῷ αὐτοῦ ἀπὸ τῶν καρδιῶν ὑμῶν"
    "heōs hebdomēkontakis hepta … aphēte hekastos tōi adelphōi autou apo tōn kardiōn hymōn"
    [⟨"ἑβδομηκοντάκις", "hebdomēkontakis",
      "Indeclinable numerical adverb combined with ἑπτά. The expression recalls the escalation in Genesis \
       4:24 in Greek.",
      ["seventy times"]⟩,
     ⟨"ἀφίημι", "aphiēmi",
      "ἀφῆτε, aorist active subjunctive, second plural. The distributive ἕκαστος assigns forgiveness to \
       each hearer.",
      ["release", "remit", "forgive"]⟩,
     ⟨"καρδία", "kardia",
      "καρδιῶν, genitive feminine plural governed by ἀπό. The heart is the source of the release in the \
       application.",
      ["heart", "seat of intention"]⟩]
    [⟨"NA28 / Vaticanus (03)",
      "B has the compound numerical expression in 18:22 and forgiveness from the heart in 18:35. \
       Interpreters render the number as seventy-seven or as seventy times seven.",
      "The numerical ambiguity survives agreement about the words."⟩]
    "Question about repeated injury, debt parable and direct application"
    "Peter asks about a fellow disciple who sins against him. The closing plural addresses the disciples \
     through a story of a creditor and two fellow servants.",
  synopticAnchor "SRC.NT.SYN.MATT.19.3-9" "Matthew" "19:3-9"
    "Marriage, repudiation and hardness of heart"  -- 19:6, 19:9
    "ὃ οὖν ὁ θεὸς συνέζευξεν ἄνθρωπος μὴ χωριζέτω … μὴ ἐπὶ πορνείᾳ"
    "ho oun ho theos synezeuxen anthrōpos mē chōrizetō … mē epi porneiai"
    [⟨"συζεύγνυμι", "syzeugnymi",
      "συνέζευξεν, aorist active indicative, third singular. God is the subject of the joining.",
      ["yoke together", "join in marriage"]⟩,
     ⟨"χωρίζω", "chōrizō",
      "χωριζέτω, present active imperative, third singular, following μή. The human agent is singular and \
       generic.",
      ["separate", "divide"]⟩,
     ⟨"πορνεία", "porneia",
      "πορνείᾳ, dative feminine singular after ἐπί in the qualification to repudiation.",
      ["sexual immorality", "illicit sexual union"]⟩]
    [⟨"NA28 / Sinaiticus (01)",
      "The qualification in 19:9 uses μή with ἐπί and is followed by the husband's remarriage and \
       adultery. Sinaiticus has this construction.",
      "The qualification is textually attested."⟩,
     ⟨"Vaticanus (03)",
      "B has an alternative formulation at 19:9 resembling Matthew 5:32, including an exceptive phrase and \
       a clause about causing the woman to commit adultery.",
      "The witnesses differ in how they formulate the case."⟩]
    "Legal controversy with an appeal to creation and to Mosaic concession"
    "Pharisees ask whether a man may dismiss his wife on any ground. Jesus addresses those questioning him \
     about the husband's power of repudiation.",
  synopticAnchor "SRC.NT.SYN.MATT.19.16-30" "Matthew" "19:16-30"
    "The wealthy inquirer and divine possibility"  -- 19:21, 19:26
    "δὸς [τοῖς] πτωχοῖς … δεῦρο ἀκολούθει μοι … παρὰ δὲ θεῷ πάντα δυνατά"
    "dos [tois] ptōchois … deuro akolouthei moi … para de theōi panta dynata"
    [⟨"πτωχός", "ptōchos",
      "πτωχοῖς, dative masculine plural used substantivally. The poor are the recipients of the sale \
       proceeds.",
      ["poor", "destitute"]⟩,
     ⟨"ἀκολουθέω", "akoloutheō",
      "ἀκολούθει, present active imperative, second singular. Jesus addresses the wealthy inquirer \
       personally.",
      ["follow", "accompany as a disciple"]⟩,
     ⟨"δυνατός", "dynatos",
      "δυνατά, nominative neuter plural predicate adjective with πάντα and an understood copula.",
      ["possible", "within one's power"]⟩]
    [⟨"NA28 / Vaticanus (03)",
      "NA28 brackets the article before the poor in 19:21. B includes it. In 19:26 B places all things \
       with the predicate of possibility before God.",
      "Variation in the article leaves the recipients identifiable."⟩]
    "Call to discipleship followed by teaching about wealth and reward"
    "Jesus first addresses a wealthy young man. The general question about who can be saved comes from the \
     astonished disciples.",
  synopticAnchor "SRC.NT.SYN.MATT.20.25-28" "Matthew" "20:25-28"
    "The Son of Man serves and gives his life"  -- 20:28
    "διακονῆσαι καὶ δοῦναι τὴν ψυχὴν αὐτοῦ λύτρον ἀντὶ πολλῶν"
    "diakonēsai kai dounai tēn psychēn autou lytron anti pollōn"
    [⟨"διακονέω", "diakoneō",
      "διακονῆσαι, aorist active infinitive, paired with the infinitive of giving to express the purpose \
       of coming.",
      ["serve", "minister"]⟩,
     ⟨"λύτρον", "lytron",
      "λύτρον, accusative neuter singular, predicative to the life that is given. The following ἀντί \
       governs a genitive plural.",
      ["ransom", "price of release"]⟩]
    [⟨"NA28 / Vaticanus (03)",
      "B has the two active infinitives and the ransom expression in 20:28. Matthew introduces the Son of \
       Man's action as the pattern for the disciples.",
      "The service and life-giving clauses belong to one comparison."⟩,
     ⟨"P45",
      "The damaged leaf preserves part of Matthew 20:28, including letters in the ransom expression. \
       Several surrounding words require reconstruction.",
      "Fragmentary support at the end of the saying."⟩]
    "Instruction on rank with a Son of Man saying"
    "Jesus gathers the disciples after a request for places of honor and the indignation of the ten. He \
     answers their dispute over precedence.",
  synopticAnchor "SRC.NT.SYN.MATT.22.34-40" "Matthew" "22:34-40"
    "The two love commands and their interpretive scope"  -- 22:37, 22:39, 22:40
    "ἀγαπήσεις κύριον τὸν θεόν σου … ἀγαπήσεις τὸν πλησίον σου ὡς σεαυτόν … ὅλος ὁ νόμος κρέμαται καὶ οἱ προφῆται"
    "agapēseis kyrion ton theon sou … agapēseis ton plēsion sou hōs seauton … holos ho nomos krematai kai hoi prophētai"
    [⟨"ἀγαπάω", "agapaō",
      "ἀγαπήσεις, future active indicative, second singular in each scriptural citation. Both futures \
       function as commands.",
      ["love", "cherish", "show devotion to"]⟩,
     ⟨"κρεμάννυμι", "kremannymi",
      "κρέμαται, present middle/passive indicative, third singular. The verb depicts the dependence of the \
       law and prophets on the two commands.",
      ["hang", "depend on"]⟩]
    [⟨"NA28 / Vaticanus (03)",
      "B retains the two commands and the image of dependence in 22:40. Its introduction to the second \
       command at 22:39 differs from the printed wording.",
      "The commands themselves have the same objects."⟩]
    "Legal question answered through paired Torah citations"
    "A legal expert among the Pharisees tests Jesus about the greatest command. The answer cites \
     Deuteronomy 6:5 and Leviticus 19:18.",
  synopticAnchor "SRC.NT.SYN.MATT.23.1-12" "Matthew" "23:1-12"
    "Titles, sibling status and service"  -- 23:8, 23:11
    "πάντες δὲ ὑμεῖς ἀδελφοί ἐστε … ὁ δὲ μείζων ὑμῶν ἔσται ὑμῶν διάκονος"
    "pantes de hymeis adelphoi este … ho de meizōn hymōn estai hymōn diakonos"
    [⟨"ἀδελφός", "adelphos",
      "ἀδελφοί, predicate nominative masculine plural. The entire group is described in kinship terms.",
      ["brother", "fellow member of a community"]⟩,
     ⟨"διάκονος", "diakonos",
      "διάκονος, predicate nominative singular after ἔσται. The one of greater standing is assigned \
       service to the others.",
      ["servant", "attendant", "minister"]⟩]
    [⟨"NA28 / Vaticanus (03) / Sinaiticus (01)",
      "B has the noun for teacher in 23:8. Sinaiticus uses a noun for guide in that clause. Both codices \
       retain the sibling predicate.",
      "The title varies while the mutual relationship remains explicit."⟩]
    "Public instruction about honorifics and status reversal"
    "Jesus addresses the crowds and his disciples about scribes and Pharisees, then directs the \
     prohibitions about titles to his hearers.",
  synopticAnchor "SRC.NT.SYN.MATT.24.36" "Matthew" "24:36"
    "Knowledge of the day and hour"
    "οὐδεὶς οἶδεν … οὐδὲ ὁ υἱός, εἰ μὴ ὁ πατὴρ μόνος"
    "oudeis oiden … oude ho huios, ei mē ho patēr monos"
    [⟨"οἶδα", "oida",
      "οἶδεν, perfect active indicative, third singular, with present meaning. Its object is the time \
       named at the beginning of the verse.",
      ["know", "be aware of"]⟩,
     ⟨"μόνος", "monos",
      "μόνος, nominative masculine singular agreeing with πατήρ. It makes the exclusivity of the exception \
       explicit.",
      ["alone", "only"]⟩]
    [⟨"NA28 / Vaticanus (03) / Sinaiticus (01, first hand)",
      "The printed text and these witnesses include the Son in the series of those lacking knowledge of \
       the time. Many other Greek copies omit the Son clause in Matthew.",
      "The Matthean reading must be specified before drawing a Christological inference."⟩]
    "Apocalyptic teaching about the timing of the coming"
    "Jesus answers disciples who questioned him privately on the Mount of Olives. The unknown concerns the \
     day and hour in their question.",
  synopticAnchor "SRC.NT.SYN.MATT.25.14-30" "Matthew" "25:14-30"
    "Entrusted money and the reckoning"  -- 25:15, 25:21
    "ἑκάστῳ κατὰ τὴν ἰδίαν δύναμιν … ἐπὶ ὀλίγα ἦς πιστός"
    "hekastōi kata tēn idian dynamin … epi oliga ēs pistos"
    [⟨"δύναμις", "dynamis",
      "δύναμιν, accusative feminine singular after κατά. The phrase distributes the entrusted property \
       according to each servant's capacity.",
      ["ability", "capacity", "power"]⟩,
     ⟨"πιστός", "pistos",
      "πιστός, predicate nominative masculine singular with the second-person imperfect ἦς. It describes \
       the servant at the reckoning.",
      ["trustworthy", "faithful", "reliable"]⟩]
    [⟨"NA28 / Vaticanus (03)",
      "B retains the unequal allocation in 25:15 and the judgment of faithfulness in 25:21. The same \
       commendation is repeated for the second servant in 25:23.",
      "The parallel speeches permit comparison across unequal amounts."⟩]
    "Eschatological parable about entrusted property"
    "Jesus addresses the disciples. In the story a man entrusts his property to his own servants and calls \
     them to account on his return.",
  synopticAnchor "SRC.NT.SYN.MATT.26.26-29" "Matthew" "26:26-29"
    "Bread, covenant blood and forgiveness"  -- 26:26, 26:28
    "τοῦτό ἐστιν τὸ σῶμά μου … τὸ αἷμά μου τῆς διαθήκης … εἰς ἄφεσιν ἁμαρτιῶν"
    "touto estin to sōma mou … to haima mou tēs diathēkēs … eis aphesin hamartiōn"
    [⟨"διαθήκη", "diathēkē",
      "διαθήκης, genitive feminine singular dependent on blood. The phrase recalls the covenant blood in \
       Exodus 24:8.",
      ["covenant", "disposition"]⟩,
     ⟨"ἄφεσις", "aphesis",
      "ἄφεσιν, accusative feminine singular after εἰς. The following genitive specifies the sins to which \
       release applies.",
      ["release", "remission", "forgiveness"]⟩]
    [⟨"NA28 / P37 / Vaticanus (03)",
      "The papyrus and B support covenant in 26:28 without the adjective new. Copies that supply the \
       adjective bring the wording closer to the Lukan and Pauline formulas.",
      "The release of sins is explicit in Matthew's cup saying."⟩]
    "Interpretive bread and cup sayings at the final meal"
    "Jesus gives bread and a shared cup to the disciples and speaks to them about drinking again in his \
     Father's kingdom.",
  synopticAnchor "SRC.NT.SYN.MATT.26.36-46" "Matthew" "26:36-46"
    "The second petition in Gethsemane"  -- 26:42
    "ἐὰν μὴ αὐτὸ πίω, γενηθήτω τὸ θέλημά σου"
    "ean mē auto piō, genēthētō to thelēma sou"
    [⟨"πίνω", "pinō",
      "πίω, aorist active subjunctive, first singular, after ἐὰν μή. The cup supplies the understood \
       referent of the pronoun.",
      ["drink", "drink from a cup"]⟩,
     ⟨"γίνομαι", "ginomai",
      "γενηθήτω, aorist passive imperative, third singular. The wish concerns the Father's will and echoes \
       the prayer in 6:10.",
      ["come to pass", "happen", "be done"]⟩]
    [⟨"NA28 / P37",
      "The papyrus preserves the closing petition of the second prayer, including the imperative and the \
       Father's will. The petition belongs to Jesus' prayer in 26:42.",
      "The second prayer is directly witnessed."⟩]
    "Passion narrative with repeated prayer"
    "Jesus takes Peter and the two sons of Zebedee aside. His petitions address his Father, and his \
     instructions to keep watch address the disciples.",
  synopticAnchor "SRC.NT.SYN.MATT.27.46" "Matthew" "27:46"
    "The cry of abandonment"
    "θεέ μου θεέ μου, ἱνατί με ἐγκατέλιπες"
    "thee mou thee mou, hinati me enkatelipes"
    [⟨"ἱνατί", "hinati",
      "Interrogative adverb introducing the Greek rendering of the cry. It asks for a reason.",
      ["why", "for what reason"]⟩,
     ⟨"ἐγκαταλείπω", "enkataleipō",
      "ἐγκατέλιπες, second aorist active indicative, second singular. με identifies the speaker as the one \
       left behind.",
      ["forsake", "abandon", "leave behind"]⟩]
    [⟨"NA28 / Sinaiticus (01) / Vaticanus (03)",
      "The spelling of the preceding Semitic cry varies. Both codices transmit Matthew's Greek \
       interpretation with a repeated address to God and a question of abandonment.",
      "The anchor quotes the Greek interpretation."⟩]
    "Crucifixion lament citing the opening of Psalm 22"
    "Jesus addresses God from the cross. Matthew translates the cry for readers and then relates the \
     bystanders' response.",
  synopticAnchor "SRC.NT.SYN.MARK.1.14-15" "Mark" "1:14-15"
    "Fulfilled time and the summons to trust"  -- 1:15
    "πεπλήρωται ὁ καιρὸς καὶ ἤγγικεν ἡ βασιλεία τοῦ θεοῦ … μετανοεῖτε καὶ πιστεύετε"
    "peplērōtai ho kairos kai ēngiken hē basileia tou theou … metanoeite kai pisteuete"
    [⟨"πληρόω", "plēroō",
      "πεπλήρωται, perfect passive indicative, third singular. The appointed time stands fulfilled.",
      ["fill", "bring to fulfillment"]⟩,
     ⟨"ἐγγίζω", "engizō",
      "ἤγγικεν, perfect active indicative, third singular. The kingdom is described as having drawn near.",
      ["approach", "come near"]⟩,
     ⟨"μετανοέω", "metanoeō",
      "μετανοεῖτε, present active imperative, second plural, coordinated with the imperative to believe.",
      ["repent", "change one's mind or direction"]⟩]
    [⟨"NA28 / Vaticanus (03)",
      "B presents the two perfects followed by the two imperatives. It also has the good news of God in \
       1:14, as does Sinaiticus.",
      "The sequence grounds the summons in an announcement."⟩]
    "Narrative summary of proclamation at the opening of the Galilean ministry"
    "Following John's arrest, Jesus proclaims God's good news in Galilee. His plural commands address \
     those hearing this public announcement.",
  synopticAnchor "SRC.NT.SYN.MARK.2.27" "Mark" "2:27"
    "The Sabbath and its human beneficiary"
    "τὸ σάββατον διὰ τὸν ἄνθρωπον ἐγένετο"
    "to sabbaton dia ton anthrōpon egeneto"
    [⟨"σάββατον", "sabbaton",
      "σάββατον, nominative neuter singular, subject of the verb of coming into being.",
      ["Sabbath", "Sabbath day"]⟩,
     ⟨"διά", "dia",
      "With accusative ἄνθρωπον the preposition marks the person for whose sake the Sabbath came to be.",
      ["for the sake of", "on account of"]⟩]
    [⟨"NA28 / Vaticanus (03)",
      "B preserves both halves of the saying in 2:27. Their exchanged nouns make the direction of the \
       relation explicit.",
      "The beneficiary is identifiable within the saying itself."⟩]
    "Aphorism in a Sabbath controversy"
    "Jesus answers Pharisees who object to his disciples plucking grain. The singular human being in the \
     maxim has a generic scope.",
  synopticAnchor "SRC.NT.SYN.MARK.4.26-32" "Mark" "4:26-32"
    "Growth outside the sower's control and the mustard seed"  -- 4:28, 4:32
    "αὐτομάτη ἡ γῆ καρποφορεῖ … καὶ γίνεται μεῖζον πάντων τῶν λαχάνων"
    "automatē hē gē karpophorei … kai ginetai meizon pantōn tōn lachanōn"
    [⟨"αὐτόματος", "automatos",
      "αὐτομάτη, predicate adjective, nominative feminine singular agreeing with the earth. It describes \
       how the crop comes forth.",
      ["of its own accord", "by itself"]⟩,
     ⟨"καρποφορέω", "karpophoreō",
      "καρποφορεῖ, present active indicative, third singular, with the earth as subject.",
      ["bear fruit", "produce a crop"]⟩,
     ⟨"λάχανον", "lachanon",
      "λαχάνων, genitive neuter plural in the comparison of the mustard plant with garden plants.",
      ["garden plant", "vegetable"]⟩]
    [⟨"NA28 / Vaticanus (03) / Sinaiticus (01)",
      "B records the intermediate ear of grain in the growth sequence at 4:28. Sinaiticus passes from the \
       blade to full grain. Both retain the opening statement about the earth.",
      "The differing lists of stages share the same description of growth."⟩]
    "Two agricultural parables of the kingdom"
    "Jesus teaches listeners by the lake. The sower in the first story and the developed mustard plant in \
     the second illustrate separate features of kingdom growth.",
  synopticAnchor "SRC.NT.SYN.MARK.7.1-23" "Mark" "7:1-23"
    "Tradition, food and the source of defilement"  -- 7:8, 7:19, 7:23
    "κρατεῖτε τὴν παράδοσιν τῶν ἀνθρώπων … καθαρίζων πάντα τὰ βρώματα … ἔσωθεν ἐκπορεύεται καὶ κοινοῖ τὸν ἄνθρωπον"
    "krateite tēn paradosin tōn anthrōpōn … katharizōn panta ta brōmata … esōthen ekporeuetai kai koinoi ton anthrōpon"
    [⟨"παράδοσις", "paradosis",
      "παράδοσιν, accusative feminine singular, object of κρατεῖτε. Its genitive names human transmitters.",
      ["tradition", "what is handed down"]⟩,
     ⟨"καθαρίζω", "katharizō",
      "καθαρίζων, present active participle, nominative masculine singular. Its syntactic attachment \
       affects the interpretation of 7:19.",
      ["cleanse", "make clean", "declare clean"]⟩,
     ⟨"κοινόω", "koinoō",
      "κοινοῖ, present active indicative, third singular. In 7:23 the source of defilement is the evil \
       that comes from within.",
      ["defile", "make ritually common"]⟩]
    [⟨"NA28 / Vaticanus (03)",
      "B has the masculine participle at 7:19, the form behind the common reading of a narrator's comment \
       on foods.",
      "The participle's subject requires a syntactic judgment."⟩,
     ⟨"P45",
      "At 7:8 the papyrus reads commandment in the phrase about humans where NA28 reads tradition. Its \
       fragment supplies evidence at a different point from the food saying.",
      "The lexical variant is local to 7:8."⟩]
    "Halakhic controversy followed by a public saying and private exposition"
    "Jesus first answers Pharisees and scribes about unwashed hands. He calls the crowd, then explains the \
     saying to disciples inside the house.",
  synopticAnchor "SRC.NT.SYN.MARK.8.34-38" "Mark" "8:34-38"
    "Taking up the cross"  -- 8:34
    "ἀπαρνησάσθω ἑαυτὸν καὶ ἀράτω τὸν σταυρὸν αὐτοῦ"
    "aparnēsasthō heauton kai aratō ton stauron autou"
    [⟨"ἀπαρνέομαι", "aparneomai",
      "ἀπαρνησάσθω, aorist middle imperative, third singular, with a reflexive object. The prospective \
       follower is the acting subject.",
      ["disown", "deny", "renounce"]⟩,
     ⟨"αἴρω", "airō",
      "ἀράτω, aorist active imperative, third singular. The follower takes up the cross that the \
       possessive calls his own.",
      ["lift", "take up", "carry"]⟩]
    [⟨"NA28 / Vaticanus (03)",
      "B places the two imperatives before the command to follow Jesus. The cross saying in 8:34 precedes \
       the paradox of saving and losing life.",
      "The order links the demands to discipleship."⟩]
    "Public discipleship summons after the first passion prediction"
    "Jesus calls the crowd together with the disciples. The condition addresses anyone wishing to follow \
     him after Peter's objection to the passion prediction.",
  synopticAnchor "SRC.NT.SYN.MARK.10.13-16" "Mark" "10:13-16"
    "Receiving the children and receiving the kingdom"  -- 10:14, 10:15
    "μὴ κωλύετε αὐτά … δέξηται τὴν βασιλείαν τοῦ θεοῦ ὡς παιδίον"
    "mē kōlyete auta … dexētai tēn basileian tou theou hōs paidion"
    [⟨"κωλύω", "kōlyō",
      "κωλύετε, present active imperative, second plural after μή. The pronoun refers to the children \
       brought for touch.",
      ["hinder", "prevent", "forbid"]⟩,
     ⟨"δέχομαι", "dechomai",
      "δέξηται, aorist middle subjunctive, third singular in an indefinite relative construction. The \
       kingdom is the object of reception.",
      ["receive", "welcome", "accept"]⟩]
    [⟨"NA28 / Vaticanus (03) / Sinaiticus (01)",
      "B has the prohibition addressed to the disciples in 10:14. Both codices have the embrace and \
       blessing in 10:16, giving the prohibition a narrated outcome.",
      "The children's reception is enacted as well as commanded."⟩]
    "Encounter with children and a kingdom saying"
    "Jesus rebukes disciples who turn away those bringing children. He addresses the disciples in the \
     plural and then blesses the children themselves.",
  synopticAnchor "SRC.NT.SYN.MARK.10.42-44" "Mark" "10:42-44"
    "Power among the nations and service to all"  -- 10:42, 10:44
    "κατακυριεύουσιν αὐτῶν … ἔσται πάντων δοῦλος"
    "katakyrieuousin autōn … estai pantōn doulos"
    [⟨"κατακυριεύω", "katakyrieuō",
      "κατακυριεύουσιν, present active indicative, third plural, governing a genitive. The reputed rulers \
       exercise dominion over others.",
      ["lord it over", "dominate"]⟩,
     ⟨"δοῦλος", "doulos",
      "δοῦλος, predicate nominative masculine singular. The genitive πάντων defines whom the would-be \
       first must serve.",
      ["slave", "bondservant"]⟩]
    [⟨"NA28 / Vaticanus (03)",
      "B preserves the rulers' domination in 10:42. The slave saying in 10:44 culminates the instruction \
       before the Son of Man saying in 10:45.",
      "The anchor covers the disciples' instruction within Mark 10:42-45."⟩]
    "Correction of rivalry following a request for privileged seats"
    "Jesus calls the Twelve together after James and John's request. The instruction about becoming first \
     applies within their own group.",
  synopticAnchor "SRC.NT.SYN.MARK.12.24-27" "Mark" "12:24-27"
    "Resurrection and the God of the patriarchs"  -- 12:26, 12:27
    "περὶ δὲ τῶν νεκρῶν ὅτι ἐγείρονται … οὐκ ἔστιν θεὸς νεκρῶν ἀλλὰ ζώντων"
    "peri de tōn nekrōn hoti egeirontai … ouk estin theos nekrōn alla zōntōn"
    [⟨"ἐγείρω", "egeirō",
      "ἐγείρονται, present passive indicative, third plural. The resurrection of the dead is the announced \
       subject of the appeal to Moses.",
      ["raise up", "awaken"]⟩,
     ⟨"ζάω", "zaō",
      "ζώντων, present active participle, genitive masculine plural used substantivally in the contrast \
       with the dead.",
      ["live", "be alive"]⟩]
    [⟨"NA28 / Vaticanus (03)",
      "B gives the explicit resurrection heading at 12:26 and the concluding contrast of the dead and the \
       living at 12:27. The citation comes from the bush episode in Exodus.",
      "The heading fixes the question to which the citation responds."⟩]
    "Resurrection controversy argued from the Torah"
    "Sadducees challenge Jesus with a case of successive levirate marriages. He addresses their account of \
     resurrection and their reading of Moses.",
  synopticAnchor "SRC.NT.SYN.MARK.13.32" "Mark" "13:32"
    "The Son and the knowledge reserved to the Father"
    "οὐδεὶς οἶδεν … οὐδὲ ὁ υἱός, εἰ μὴ ὁ πατήρ"
    "oudeis oiden … oude ho huios, ei mē ho patēr"
    [⟨"οἶδα", "oida",
      "οἶδεν, perfect active indicative, third singular with present sense. The day or hour supplies the \
       object of knowledge.",
      ["know", "have knowledge of"]⟩,
     ⟨"υἱός", "huios",
      "υἱός, nominative masculine singular with the article. οὐδέ carries the negation of knowing forward \
       to the Son.",
      ["son", "male offspring"]⟩]
    [⟨"NA28 / Sinaiticus (01) / Vaticanus (03)",
      "Both codices include the Son and the exception for the Father. B has a singular angel where \
       Sinaiticus and the printed text have angels.",
      "The angel variant leaves the Son clause intact."⟩]
    "Apocalyptic discourse leading to an injunction to keep watch"
    "Jesus answers Peter, James, John and Andrew in private. The concluding call to vigilance extends to \
     all in 13:37.",
  synopticAnchor "SRC.NT.SYN.MARK.14.32-42" "Mark" "14:32-42"
    "Abba and the request that the cup pass"  -- 14:36
    "αββα ὁ πατήρ, πάντα δυνατά σοι … παρένεγκε τὸ ποτήριον τοῦτο ἀπ’ ἐμοῦ"
    "abba ho patēr, panta dynata soi … parenenke to potērion touto ap’ emou"
    [⟨"πατήρ", "patēr",
      "πατήρ, nominative masculine singular with the article, functioning as an address beside the \
       transliterated Aramaic invocation.",
      ["father", "parent"]⟩,
     ⟨"παραφέρω", "parapherō",
      "παρένεγκε, second aorist active imperative, second singular. Jesus asks the Father to remove the \
       cup from him.",
      ["carry away", "take away"]⟩]
    [⟨"NA28 / Vaticanus (03)",
      "B transmits the Semitic address followed by its Greek equivalent, the acknowledgment of possibility \
       and the imperative asking for the cup's removal.",
      "The address and the petition appear in the same prayer."⟩]
    "Passion narrative with a bilingual invocation and repeated vigils"
    "Jesus asks Peter, James and John to watch, then speaks directly to his Father. His return to find the \
     disciples asleep frames the prayer.",
  synopticAnchor "SRC.NT.SYN.MARK.16.1-8" "Mark" "16:1-8"
    "The proclamation at the tomb and the women's fear"  -- 16:6, 16:8
    "ἠγέρθη, οὐκ ἔστιν ὧδε … καὶ οὐδενὶ οὐδὲν εἶπαν· ἐφοβοῦντο γάρ"
    "ēgerthē, ouk estin hōde … kai oudeni ouden eipan, ephobounto gar"
    [⟨"ἐγείρω", "egeirō",
      "ἠγέρθη, aorist passive indicative, third singular. The young man announces that the crucified Jesus \
       has been raised.",
      ["raise", "awaken"]⟩,
     ⟨"φοβέομαι", "phobeomai",
      "ἐφοβοῦντο, imperfect middle/passive indicative, third plural. Postpositive γάρ gives fear as the \
       explanation for the women's silence.",
      ["fear", "be afraid"]⟩]
    [⟨"Sinaiticus (01) / Vaticanus (03)",
      "The earliest surviving complete Greek codices of Mark close the Gospel after the explanatory γάρ in \
       16:8. Neither proceeds to a resurrection appearance in Mark.",
      "Direct evidence for a textual ending at 16:8."⟩,
     ⟨"NA28",
      "After 16:8 the edition prints the Shorter Ending and the Longer Ending (16:9-20) in double \
       brackets. The young man's announcement in 16:6 precedes either continuation.",
      "The terminal boundary varies across the manuscript tradition."⟩]
    "Empty-tomb discovery narrative and an interrupted commission"
    "Mary Magdalene, Mary the mother of James and Salome come to anoint Jesus. The young man directs them \
     to tell the disciples and Peter about Galilee.",
  synopticAnchor "SRC.NT.SYN.LUKE.1.46-55" "Luke" "1:46-55"
    "Mary's song of reversal and mercy"  -- 1:46, 1:52, 1:54
    "Καὶ εἶπεν Μαριάμ … καθεῖλεν δυνάστας ἀπὸ θρόνων καὶ ὕψωσεν ταπεινούς … μνησθῆναι ἐλέους"
    "Kai eipen Mariam … katheilen dynastas apo thronōn kai hypsōsen tapeinous … mnēsthēnai eleous"
    [⟨"καθαιρέω", "kathaireō",
      "καθεῖλεν, second aorist active indicative, third singular. The powerful are the object of removal \
       from thrones.",
      ["take down", "depose", "bring low"]⟩,
     ⟨"ὑψόω", "hypsoō",
      "ὕψωσεν, aorist active indicative, third singular. The humble or lowly are the people raised up.",
      ["raise high", "exalt"]⟩,
     ⟨"ἔλεος", "eleos",
      "ἐλέους, genitive neuter singular after the infinitive of remembering. Mercy to Israel frames the \
       reversals.",
      ["mercy", "compassion"]⟩]
    [⟨"NA28 / Sinaiticus (01) / Vaticanus (03)",
      "Both Greek codices name Mary as the speaker in 1:46. Luke places the reversals of 1:52-53 within \
       her song of God's dealings with Israel.",
      "Mary's attribution is explicit in these witnesses."⟩]
    "Scripturally patterned canticle in the infancy narrative"
    "Mary sings during her visit to Elizabeth. Her words move from her own low estate to hungry people, \
     rulers, Israel and the promise to Abraham.",
  synopticAnchor "SRC.NT.SYN.LUKE.6.27-38" "Luke" "6:27-38"
    "Enemy-love and the Father's mercy"  -- 6:27, 6:36
    "ἀγαπᾶτε τοὺς ἐχθροὺς ὑμῶν … Γίνεσθε οἰκτίρμονες"
    "agapate tous echthrous hymōn … Ginesthe oiktirmones"
    [⟨"ἀγαπάω", "agapaō",
      "ἀγαπᾶτε, present active imperative, second plural. The accusative explicitly includes the hearers' \
       enemies.",
      ["love", "show active concern for"]⟩,
     ⟨"οἰκτίρμων", "oiktirmōn",
      "οἰκτίρμονες, predicate nominative plural after the imperative Γίνεσθε. The Father's compassion \
       supplies the comparison.",
      ["merciful", "compassionate"]⟩]
    [⟨"NA28 / P75",
      "P75 witnesses the renewed instruction to love enemies in 6:35. NA28 brackets an additional καί \
       inside the comparison at 6:36.",
      "The commands to love and show mercy stand independently of the small variant."⟩]
    "Ethical instruction in the Sermon on the Plain"
    "Jesus specifies those who are listening. He addresses how they treat people who hate them, those \
     seeking loans and people liable to judgment.",
  synopticAnchor "SRC.NT.SYN.LUKE.7.18-23" "Luke" "7:18-23"
    "What John's messengers see and hear"  -- 7:22
    "ἀπαγγείλατε Ἰωάννῃ ἃ εἴδετε καὶ ἠκούσατε … πτωχοὶ εὐαγγελίζονται"
    "apangeilate Iōannēi ha eidete kai ēkousate … ptōchoi euangelizontai"
    [⟨"ἀπαγγέλλω", "apangellō",
      "ἀπαγγείλατε, aorist active imperative, second plural. John is the dative recipient of a report \
       about what the messengers have observed.",
      ["report", "bring back word"]⟩,
     ⟨"εὐαγγελίζω", "euangelizō",
      "εὐαγγελίζονται, present middle/passive indicative, third plural. In the list of beneficiaries the \
       poor receive good news.",
      ["bring good news", "proclaim good news"]⟩]
    [⟨"NA28 / P75",
      "The papyrus transmits the directive to report to John and the closing proclamation to the poor. \
       These clauses frame a list of healings and raisings.",
      "The report includes both deeds and proclamation."⟩]
    "Inquiry about the coming one answered through reported signs"
    "John sends two disciples to question Jesus. Jesus instructs them to take a report back to John, and \
     adds a beatitude for whoever takes no offense.",
  synopticAnchor "SRC.NT.SYN.LUKE.12.4-5" "Luke" "12:4-5"
    "Threats to the body and authority over Gehenna"  -- 12:4, 12:5
    "τῶν ἀποκτεινόντων τὸ σῶμα … ἔχοντα ἐξουσίαν ἐμβαλεῖν εἰς τὴν γέενναν"
    "tōn apokteinontōn to sōma … echonta exousian embalein eis tēn geennan"
    [⟨"ἐξουσία", "exousia",
      "ἐξουσίαν, accusative feminine singular, object of ἔχοντα. The infinitive specifies the authority in \
       question.",
      ["authority", "right", "power"]⟩,
     ⟨"ἐμβάλλω", "emballō",
      "ἐμβαλεῖν, second aorist active infinitive. Its directional complement names Gehenna.",
      ["throw into", "cast in"]⟩]
    [⟨"NA28 / P75",
      "P75 retains the sequence of killing followed by authority to cast into Gehenna in 12:5. The verse \
       describes the extent of the authority through an infinitive.",
      "The endpoint is named. The duration of the judgment is unspecified."⟩]
    "Admonition about fear under threat"
    "Jesus explicitly addresses his friends amid a crowd. He compares those who can kill the body with the \
     one whose authority reaches beyond killing.",
  synopticAnchor "SRC.NT.SYN.LUKE.13.1-5" "Luke" "13:1-5"
    "The Galileans, the tower and comparative guilt"  -- 13:2, 13:3, 13:5
    "ἁμαρτωλοὶ παρὰ πάντας τοὺς Γαλιλαίους … οὐχί, λέγω ὑμῖν … ἐὰν μὴ μετανοῆτε πάντες ὡσαύτως ἀπολεῖσθε"
    "hamartōloi para pantas tous Galilaious … ouchi, legō hymin … ean mē metanoēte pantes hōsautōs apoleisthe"
    [⟨"ἁμαρτωλός", "hamartōlos",
      "ἁμαρτωλοί, predicate nominative masculine plural. παρά with the accusative sets up the comparison \
       of guilt that Jesus rejects.",
      ["sinful", "a sinner"]⟩,
     ⟨"μετανοέω", "metanoeō",
      "μετανοῆτε, present active subjunctive, second plural after ἐὰν μή in the printed text. The \
       condition addresses the hearers.",
      ["repent", "change one's direction"]⟩,
     ⟨"ἀπόλλυμι", "apollymi",
      "ἀπολεῖσθε, future middle indicative, second plural with intransitive force. It gives the \
       consequence in the warning.",
      ["perish", "be lost"]⟩]
    [⟨"NA28 / P75 / Vaticanus (03)",
      "The negative reply occurs after both disasters. P75 and B support the present subjunctive for \
       repent at 13:5, while Sinaiticus has an aorist at that point.",
      "Under either verb form, Jesus rejects the inference that the victims of these disasters were more guilty than their neighbors."⟩]
    "Paired disaster reports and a repeated prophetic warning"
    "Some people tell Jesus about Pilate's killing of Galileans. Jesus adds the collapse of the tower at \
     Siloam and redirects both comparisons to the living hearers.",
  synopticAnchor "SRC.NT.SYN.LUKE.15.1-32" "Luke" "15:1-32"
    "Seeking the lost and the open invitation"  -- 15:4, 15:8, 15:28
    "ἕως εὕρῃ αὐτό … ζητεῖ ἐπιμελῶς … οὐκ ἤθελεν εἰσελθεῖν … παρεκάλει αὐτόν"
    "heōs heurēi auto … zētei epimelōs … ouk ēthelen eiselthein … parekalei auton"
    [⟨"εὑρίσκω", "heuriskō",
      "εὕρῃ, second aorist active subjunctive, third singular after ἕως. Finding the sheep supplies the \
       endpoint of the search.",
      ["find", "discover", "recover"]⟩,
     ⟨"θέλω", "thelō",
      "ἤθελεν, imperfect active indicative, third singular with a negative. It describes the elder son's \
       unwillingness to enter.",
      ["want", "be willing"]⟩,
     ⟨"παρακαλέω", "parakaleō",
      "παρεκάλει, imperfect active indicative, third singular. The father appeals to the elder son outside \
       the feast.",
      ["appeal to", "urge", "entreat"]⟩]
    [⟨"NA28 / P75",
      "P75 has the woman's diligent search in 15:8 and both the elder son's unwillingness and the father's \
       appeal in 15:28. The story ends with the father's speech.",
      "The text records the invitation and leaves the elder son's response open."⟩]
    "Three parables about loss, recovery and rejoicing"
    "Tax collectors and sinners draw near. Pharisees and scribes complain about Jesus eating with them. \
     The stories address that complaint and invite identification with different characters.",
  synopticAnchor "SRC.NT.SYN.LUKE.18.1-8" "Luke" "18:1-8"
    "The widow's petition and the time of vindication"  -- 18:1, 18:8
    "μὴ ἐγκακεῖν … ποιήσει τὴν ἐκδίκησιν αὐτῶν ἐν τάχει"
    "mē enkakein … poiēsei tēn ekdikēsin autōn en tachei"
    [⟨"ἐγκακέω", "enkakeō",
      "ἐγκακεῖν, present active infinitive governed by the purpose frame in 18:1 and negated by μή.",
      ["lose heart", "grow weary"]⟩,
     ⟨"ἐκδίκησις", "ekdikēsis",
      "ἐκδίκησιν, accusative feminine singular. The petition of a widow before a judge supplies its legal \
       setting.",
      ["vindication", "redress", "administration of justice"]⟩]
    [⟨"NA28 / P75",
      "The papyrus preserves the petition for vindication of those crying day and night in 18:7. Luke \
       places the timing expression in the answer at 18:8.",
      "Waiting and promised redress occur within the same argument."⟩]
    "Lesser-to-greater parable about prayer and judicial redress"
    "Jesus teaches the hearers of the preceding discourse about persistent prayer. Within the story a \
     widow repeatedly seeks justice from an unwilling judge.",
  synopticAnchor "SRC.NT.SYN.LUKE.19.1-10" "Luke" "19:1-10"
    "Zacchaeus, restitution and salvation"  -- 19:8, 19:10
    "τοῖς πτωχοῖς δίδωμι … ἀποδίδωμι τετραπλοῦν … ζητῆσαι καὶ σῶσαι τὸ ἀπολωλός"
    "tois ptōchois didōmi … apodidōmi tetraploun … zētēsai kai sōsai to apolōlos"
    [⟨"ἀποδίδωμι", "apodidōmi",
      "ἀποδίδωμι, present active indicative, first singular. Zacchaeus states a fourfold repayment in the \
       event of extortion.",
      ["repay", "restore", "give back"]⟩,
     ⟨"ἀπόλλυμι", "apollymi",
      "ἀπολωλός, second perfect active participle, accusative neuter singular, used substantivally as the \
       object of seeking and saving.",
      ["be lost", "perish"]⟩]
    [⟨"NA28 / Vaticanus (03)",
      "B retains the present-tense verbs of giving and repaying at 19:8. Both the declarative and \
       promissory interpretations concern their use in this speech.",
      "The tense forms permit a pragmatic question about when the actions occur."⟩]
    "Encounter narrative with a disputed table invitation and public declaration"
    "Zacchaeus speaks to Jesus in Jericho after onlookers complain about his choice of host. Jesus \
     announces salvation for the household and identifies Zacchaeus as a son of Abraham.",
  synopticAnchor "SRC.NT.SYN.LUKE.22.24-30" "Luke" "22:24-30"
    "Service at table and the gift of a kingdom"  -- 22:26, 22:29
    "ὁ ἡγούμενος ὡς ὁ διακονῶν … κἀγὼ διατίθεμαι ὑμῖν … βασιλείαν"
    "ho hēgoumenos hōs ho diakonōn … kagō diatithemai hymin … basileian"
    [⟨"ἡγέομαι", "hēgeomai",
      "ἡγούμενος, present middle participle, nominative masculine singular with the article. It designates \
       the one who leads.",
      ["lead", "guide"]⟩,
     ⟨"διακονέω", "diakoneō",
      "διακονῶν, present active participle, nominative masculine singular with the article. The table \
       scene gives service a concrete referent.",
      ["wait at table", "serve"]⟩,
     ⟨"διατίθεμαι", "diatithemai",
      "διατίθεμαι, present middle indicative, first singular. The disciples receive a kingdom in \
       correspondence with the Father's grant to Jesus.",
      ["confer", "assign", "make a disposition"]⟩]
    [⟨"NA28 / P75",
      "P75 preserves the table comparison in 22:27 and the first-person grant in 22:29. The passages link \
       the speaker's service with his promise to the disciples.",
      "Both movements belong to the meal discourse."⟩]
    "Farewell instruction and promise of participation at table"
    "At the final meal the apostles dispute who ranks greatest. Jesus addresses those who have stayed with \
     him in his trials and promises places in his kingdom.",
  synopticAnchor "SRC.NT.SYN.LUKE.23.34-43" "Luke" "23:34-43"
    "A disputed prayer and the promise of paradise"  -- 23:34, 23:43
    "⟦ὁ δὲ Ἰησοῦς ἔλεγεν· πάτερ, ἄφες αὐτοῖς, οὐ γὰρ οἴδασιν τί ποιοῦσιν.⟧ … ἀμήν σοι λέγω, σήμερον μετ’ ἐμοῦ ἔσῃ ἐν τῷ παραδείσῳ"
    "⟦ho de Iēsous elegen, pater, aphes autois, ou gar oidasin ti poiousin.⟧ … amēn soi legō, sēmeron met’ emou esēi en tōi paradeisōi"
    [⟨"ἀφίημι", "aphiēmi",
      "ἄφες, aorist active imperative, second singular in the prayer at 23:34a. Its presence depends on \
       the textual witness.",
      ["forgive", "release"]⟩,
     ⟨"σήμερον", "sēmeron",
      "Temporal adverb in 23:43. Its attachment to the speaking or the promised presence determines the \
       time indicated.",
      ["today", "this very day"]⟩,
     ⟨"παράδεισος", "paradeisos",
      "παραδείσῳ, dative masculine singular after ἐν. The image specifies where the promised company is \
       enjoyed.",
      ["garden", "paradise"]⟩]
    [⟨"NA28",
      "Double brackets enclose the prayer in 23:34a. At 23:43 the editors punctuate before the adverb \
       today, attaching it to the promise.",
      "The variant in 23:34a and the punctuation in 23:43 are distinct issues."⟩,
     ⟨"P75 / Vaticanus (03)",
      "Both go directly to dividing the garments in 23:34 and both transmit the promise of paradise in \
       23:43.",
      "The absence of the prayer in these witnesses does not extend to the promise."⟩,
     ⟨"Sinaiticus (01, first hand)",
      "The first hand includes the prayer asking the Father to forgive. The prayer therefore has early \
       Greek attestation alongside the early evidence for its omission.",
      "Divided early evidence at 23:34a."⟩]
    "Crucifixion dialogue, intercession and solemn promise"
    "In the disputed prayer Jesus addresses the Father on behalf of others. Later he addresses the \
     condemned man who asks to be remembered when Jesus comes into his kingdom.",
  synopticAnchor "SRC.NT.SYN.LUKE.24.13-35" "Luke" "24:13-35"
    "Scriptural interpretation and recognition at Emmaus"  -- 24:27, 24:31, 24:35
    "διερμήνευσεν αὐτοῖς ἐν πάσαις ταῖς γραφαῖς … αὐτῶν δὲ διηνοίχθησαν οἱ ὀφθαλμοὶ καὶ ἐπέγνωσαν αὐτόν … ἐγνώσθη αὐτοῖς ἐν τῇ κλάσει τοῦ ἄρτου"
    "diermēneusen autois en pasais tais graphais … autōn de diēnoichthēsan hoi ophthalmoi kai epegnōsan auton … egnōsthē autois en tēi klasei tou artou"
    [⟨"διερμηνεύω", "diermēneuō",
      "διερμήνευσεν, aorist active indicative, third singular. The travelers are recipients of an \
       interpretation of the Scriptures.",
      ["interpret", "explain", "translate"]⟩,
     ⟨"κλάσις", "klasis",
      "κλάσει, dative feminine singular after ἐν. The dependent genitive identifies the breaking as that \
       of bread.",
      ["breaking", "act of breaking bread"]⟩]
    [⟨"NA28 / P75 / Vaticanus (03)",
      "P75 and B transmit the retrospective identification of Jesus in the breaking of the bread at 24:35. \
       That report recalls the sequence of blessing, breaking and recognition in 24:30-31.",
      "The closing report identifies the decisive action at the meal."⟩,
     ⟨"Luke 24:31 and LXX Gen 3:7 (literary comparison)",
      "διηνοίχθησαν οἱ ὀφθαλμοὶ τῶν δύο καὶ ἔγνωσαν ὅτι γυμνοὶ ἦσαν. The pair in Genesis know their nakedness. The travelers recognize Jesus. Compare the opening of the mind in Luke 24:45.",
      "Dane C. Ortlund, JETS 53 (2010), 717-728, argues for an allusion. The shared passive and different verbs of knowing allow a comparison without proving dependence."⟩]
    "Recognition narrative and retelling of a resurrection encounter"
    "Jesus addresses Cleopas and a fellow traveler on the road. The two return to Jerusalem and report the \
     encounter to the gathered companions."
]

/-- Interpretive readings with their textual grounds and associated classification tags. -/
def synopticsExtendedReadings : List ReadingOption := [
  synopticReading "R.SYN.MATT.1.23.PRESENCE" "SRC.NT.SYN.MATT.1.23"
    "The name interprets the birth"
    "Matthew supplies a Greek gloss for the name in the Isaiah citation. Its first-person plural locates \
     the child's significance in God's presence with a people."
    "christology.emmanuelPresence",
  synopticReading "R.SYN.MATT.3.11-12.CESSATION" "SRC.NT.SYN.MATT.3.11-12"
    "The fate of the chaff figures cessation"
    "The verb for burning up takes chaff as its object. On this reading, an unstoppable fire completes the \
     destruction of those represented by the chaff."
    "finality.cessation" (isContested := true),
  synopticReading "R.SYN.MATT.3.11-12.PURIFICATION" "SRC.NT.SYN.MATT.3.11-12"
    "The fire removes what is corrupt"
    "The mention of Spirit and fire in 3:11 allows a reading of the winnowing as purification. Applying \
     the chaff image to evil within a person requires a further identification."
    "finality.purification" (isContested := true),
  synopticReading "R.SYN.MATT.4.1-11.TEST" "SRC.NT.SYN.MATT.4.1-11"
    "A promise does not license a demand for a sign"
    "The tempter cites protection in 4:6. Jesus answers with Deuteronomy's prohibition of putting God to \
     the test, placing a limit on using a promise to compel a rescue."
    "providence.demandForSign",
  synopticReading "R.SYN.MATT.6.9-15.DEBTS" "SRC.NT.SYN.MATT.6.9-15"
    "Petitioners name their own practice of release"
    "The imperative asks the Father to remit a shared debt. The aorist describes the petitioners' \
     treatment of their debtors. Verses 14 and 15 apply that relation to trespasses."
    "forgiveness.reciprocity",
  synopticReading "R.SYN.MATT.7.1-5.SELF" "SRC.NT.SYN.MATT.7.1-5"
    "Self-examination precedes correction"
    "The purpose clause places the judge under judgment. The sequence of adverbs in the beam saying leaves \
     room for help after self-correction."
    "discernment.selfExamination",
  synopticReading "R.SYN.MATT.7.15-23.FRUIT" "SRC.NT.SYN.MATT.7.15-23"
    "Conduct tests a profession of authority"
    "Fruit identifies prophets in the simile, and doing the Father's will supplies the criterion in the \
     judgment scene. An appeal to extraordinary works has no independent power to vindicate the speaker."
    "authority.testByConduct",
  synopticReading "R.SYN.MATT.10.29-31.CARE" "SRC.NT.SYN.MATT.10.29-31"
    "The comparison supports confidence under threat"
    "The Father's relation to a sparrow and the numbering of hairs ground the call to courage. More \
     specific accounts of how God causes or permits an event require an additional premise."
    "providence.attentiveCare",
  synopticReading "R.SYN.MATT.11.28-30.YOKE" "SRC.NT.SYN.MATT.11.28-30"
    "Rest takes the form of learning from Jesus"
    "The promise in the first person leads to taking his yoke and learning his gentleness. This supports \
     an account of rest within a sustained relationship of discipleship."
    "discipleship.restAndLearning",
  synopticReading "R.SYN.MATT.12.28.ARRIVAL" "SRC.NT.SYN.MATT.12.28"
    "Exorcism is evidence of a present exercise of rule"
    "The conditional makes the agency of God's Spirit decisive for the inference. On that premise Jesus \
     treats the kingdom as having reached the very people disputing the act."
    "kingdom.presentRule",
  synopticReading "R.SYN.MATT.13.24-30.36-43.DELAY" "SRC.NT.SYN.MATT.13.24-30.36-43"
    "The household waits for the harvest"
    "The servants risk uprooting wheat when they gather weeds. The explanation identifies the field as the \
     world and the reapers as angels, constraining attempts to identify the servants' task with final \
     judgment."
    "judgment.deferredSeparation",
  synopticReading "R.SYN.MATT.13.24-30.36-43.CESSATION" "SRC.NT.SYN.MATT.13.24-30.36-43"
    "Burning the weeds figures final destruction"
    "The explanation explicitly takes the burning of weeds as its analogy in 13:40. Identifying the \
     completed destruction of the crop with the fate of the offenders yields a cessation reading."
    "finality.cessation" (isContested := true),
  synopticReading "R.SYN.MATT.13.24-30.36-43.ECT" "SRC.NT.SYN.MATT.13.24-30.36-43"
    "Lament in the furnace figures eternal conscious torment"
    "The future weeping and gnashing in 13:42 depict conscious distress. The eternal conscious torment \
     reading extends that condition indefinitely by drawing on a larger account of final judgment."
    "finality.eternalConsciousTorment" (isContested := true),
  synopticReading "R.SYN.MATT.13.24-30.36-43.PURIFICATION" "SRC.NT.SYN.MATT.13.24-30.36-43"
    "The furnace figures a purifying judgment"
    "The removal of stumbling blocks in 13:41 can be read as the cleansing of the kingdom. Applying that \
     cleansing to the eventual restoration of the offenders requires a step beyond the agricultural \
     comparison."
    "finality.purification" (isContested := true),
  synopticReading "R.SYN.MATT.16.13-20.PETER" "SRC.NT.SYN.MATT.16.13-20"
    "Peter receives a personal commission"
    "The two second-person declarations answer one another. Peter's name, the rock wordplay and the \
     singular gift of keys give the confessor a foundational role."
    "church.petrineCommission" (isContested := true),
  synopticReading "R.SYN.MATT.16.13-20.CONFESSION" "SRC.NT.SYN.MATT.16.13-20"
    "The confession grounds the community"
    "The confession precedes the rock saying and Jesus attributes its disclosure to the Father. This \
     reading locates the enduring foundation in what Peter confesses about Jesus."
    "church.confessionalFoundation" (isContested := true),
  synopticReading "R.SYN.MATT.18.1-5.HUMILITY" "SRC.NT.SYN.MATT.18.1-5"
    "Greatness entails lowering one's own standing"
    "The reflexive verb makes the status question one of the disciple's own conduct. Receiving such a \
     child in 18:5 gives the comparison a concrete communal expression."
    "discipleship.humilityAndWelcome",
  synopticReading "R.SYN.MATT.18.21-35.PERSONAL" "SRC.NT.SYN.MATT.18.21-35"
    "Personal forgiveness exceeds a tally"
    "Peter asks how often he must forgive a brother who wrongs him. The enlarged number and the appeal to \
     the heart support relinquishing personal retaliation after repeated wrongs."
    "forgiveness.personalRelease" (isContested := true),
  synopticReading "R.SYN.MATT.18.21-35.PROTECTION" "SRC.NT.SYN.MATT.18.21-35"
    "Forgiveness leaves protective access decisions open"
    "The final clause concerns the injured person's disposition. Assigning a church office, \
     restoring access, or exposing an injured person to renewed contact requires a separate judgment about \
     safety and trustworthiness."
    "safeguarding.accessRequiresSafety" (isContested := true),
  synopticReading "R.SYN.MATT.19.3-9.FIDELITY" "SRC.NT.SYN.MATT.19.3-9"
    "The creation appeal grounds fidelity"
    "The verb of joining attributes the bond to God, and the prohibition limits opportunistic repudiation. \
     The qualification in 19:9 remains part of Matthew's account of divorce and remarriage."
    "marriage.covenantFidelity" (isContested := true),
  synopticReading "R.SYN.MATT.19.3-9.SAFETY" "SRC.NT.SYN.MATT.19.3-9"
    "Escape from abuse is a distinct protective decision"
    "The question concerns dismissing a wife and the reply treats remarriage. A protective reading \
     permits an endangered spouse to leave for safety independently of any later decision about dissolution."
    "safeguarding.protectiveSeparation" (isContested := true),
  synopticReading "R.SYN.MATT.19.16-30.WEALTH" "SRC.NT.SYN.MATT.19.16-30"
    "The call makes a material demand on the inquirer"
    "The commands direct resources to poor people and call the speaker's interlocutor to follow. Jesus \
     answers the disciples' ensuing question about salvation by invoking divine possibility."
    "discipleship.wealthAndDependence",
  synopticReading "R.SYN.MATT.20.25-28.RANSOM" "SRC.NT.SYN.MATT.20.25-28"
    "Self-giving sets the terms of leadership"
    "The purpose infinitives interpret the Son of Man's mission as service culminating in a life given for \
     others. The comparison makes that costly service the criterion for greatness among the disciples."
    "leadership.ransomAsPattern",
  synopticReading "R.SYN.MATT.22.34-40.LOVE" "SRC.NT.SYN.MATT.22.34-40"
    "Love of God and neighbor governs the reading of Torah"
    "The verb of dependence makes both commands relevant to interpreting the whole law and the prophets. \
     The repeated future assigns love two distinct objects."
    "ethics.doubleLoveCommand",
  synopticReading "R.SYN.MATT.23.1-12.SIBLINGS" "SRC.NT.SYN.MATT.23.1-12"
    "Sibling standing governs the exercise of leadership"
    "The plural kinship predicate applies to all, and the future assigns service to the greatest. Read \
     together, they make status accountable to those a leader serves."
    "leadership.siblingAccountability",
  synopticReading "R.SYN.MATT.24.36.KENOSIS" "SRC.NT.SYN.MATT.24.36"
    "Kenotic limitation in the incarnate mission"
    "The Son shares ignorance of a specified time while the Father alone knows it. A self-revelation \
     reading treats this as a real limitation accepted in the incarnate mission."
    "hinge3.selfRevelation.kenoticLimitation" (isContested := true),
  synopticReading "R.SYN.MATT.24.36.AGENT" "SRC.NT.SYN.MATT.24.36"
    "Knowledge reserved to the one who commissions"
    "The exception singles out the Father even after naming the Son. A commissioned-agent reading \
     takes that exception as evidence of the envoy's dependence on the sender."
    "hinge3.commissionedAgent.reservedKnowledge" (isContested := true),
  synopticReading "R.SYN.MATT.25.14-30.TRUST" "SRC.NT.SYN.MATT.25.14-30"
    "Accountability is proportionate to the trust received"
    "The allocation depends on individual capacity. The first two servants receive the same commendation \
     despite different sums, making fidelity to the trust the basis of approval."
    "judgment.proportionateStewardship",
  synopticReading "R.SYN.MATT.26.26-29.COVENANT" "SRC.NT.SYN.MATT.26.26-29"
    "The cup interprets the coming death as covenantal forgiveness"
    "The covenant genitive recalls the sealing of a covenant in Exodus. The phrase about release of sins \
     specifies what Matthew's account connects with the pouring out of the blood."
    "atonement.covenantForgiveness",
  synopticReading "R.SYN.MATT.26.36-46.ASSENT" "SRC.NT.SYN.MATT.26.36-46"
    "Assent is expressed within a plea for deliverance"
    "The conditional marks the cost of drinking the cup. The imperative echoes the prayer Jesus taught his \
     disciples and expresses assent while the prospect of suffering remains grievous."
    "christology.voluntaryAssent",
  synopticReading "R.SYN.MATT.27.46.LAMENT" "SRC.NT.SYN.MATT.27.46"
    "The cry gives suffering a voice within prayer"
    "The repeated possessive address preserves the relation to God in the question itself. The opening of \
     Psalm 22 provides a scriptural form for articulating experienced abandonment."
    "suffering.addressedLament",
  synopticReading "R.SYN.MARK.1.14-15.RESPONSE" "SRC.NT.SYN.MARK.1.14-15"
    "The announcement gives grounds for repentance and trust"
    "The two perfect verbs state what has occurred to time and kingdom. The two imperatives then specify \
     the response demanded of those who hear the good news."
    "kingdom.responseToProclamation",
  synopticReading "R.SYN.MARK.2.27.BENEFIT" "SRC.NT.SYN.MARK.2.27"
    "The Sabbath has a human-directed purpose"
    "The preposition with the accusative gives the institution a beneficiary. That purpose bears on the \
     disputed practice of the disciples as they pass through the grainfields."
    "law.sabbathForHumanity",
  synopticReading "R.SYN.MARK.4.26-32.GROWTH" "SRC.NT.SYN.MARK.4.26-32"
    "Growth exceeds what the sower sees or directs"
    "The earth bears fruit while the sower cannot explain the process. The mustard plant's eventual size \
     supplies a second image of a development hidden in a small beginning."
    "kingdom.hiddenGrowth",
  synopticReading "R.SYN.MARK.7.1-23.FOODS" "SRC.NT.SYN.MARK.7.1-23"
    "The narrator extends the teaching to all foods"
    "The masculine participle can refer back to Jesus speaking in 7:18. On that construal Mark comments on \
     the consequence of the saying for the purity of foods."
    "purity.allFoodsClean" (isContested := true),
  synopticReading "R.SYN.MARK.7.1-23.HEART" "SRC.NT.SYN.MARK.7.1-23"
    "The dispute centers on moral agency and handwashing"
    "The initial dispute concerns eating with unwashed hands, and the private explanation locates defiling \
     evils in the heart. A narrower application leaves the status of other dietary practices open."
    "purity.inwardSource" (isContested := true),
  synopticReading "R.SYN.MARK.8.34-38.CROSS" "SRC.NT.SYN.MARK.8.34-38"
    "Discipleship exposes the follower to costly loss"
    "The person who wishes to follow is the subject of both imperatives. The following sayings specify \
     losing one's life for Jesus and the good news as the relevant case."
    "discipleship.costlyAllegiance",
  synopticReading "R.SYN.MARK.10.13-16.WELCOME" "SRC.NT.SYN.MARK.10.13-16"
    "Access for children tests the disciples' response"
    "Jesus redirects the disciples' behavior and enacts welcome by blessing the children. The saying about \
     receiving the kingdom places the gatekeepers among those who must receive."
    "discipleship.accessForChildren",
  synopticReading "R.SYN.MARK.10.42-44.SERVICE" "SRC.NT.SYN.MARK.10.42-44"
    "Precedence creates an obligation of service to all"
    "The verb for domination characterizes the rulers of the nations. The predicate slave of all assigns \
     the aspirant to first place a different relation to everyone. Verse 45 supplies Jesus' own example."
    "leadership.serviceToAll",
  synopticReading "R.SYN.MARK.12.24-27.PATRIARCHS" "SRC.NT.SYN.MARK.12.24-27"
    "God's continuing relation to the patriarchs warrants resurrection hope"
    "Jesus introduces Exodus 3:6 as an answer about the dead being raised. The conclusion about the living \
     treats God's identification with named persons as relevant to their future."
    "resurrection.covenantContinuity",
  synopticReading "R.SYN.MARK.13.32.KENOSIS" "SRC.NT.SYN.MARK.13.32"
    "A real limitation within an incarnate mission"
    "Mark specifies a matter unknown to the Son and links the saying with the disciples' vigilance. A \
     self-emptying reading takes this to be a limitation of the Son's earthly mission."
    "hinge3.selfRevelation.kenoticLimitation" (isContested := true),
  synopticReading "R.SYN.MARK.13.32.AGENT" "SRC.NT.SYN.MARK.13.32"
    "The envoy depends on the Father's knowledge"
    "The ascending series culminates in the exception for the Father. A commissioned-agent reading \
     understands this reservation as evidence of a subordinate relation between sender and envoy."
    "hinge3.commissionedAgent.reservedKnowledge" (isContested := true),
  synopticReading "R.SYN.MARK.14.32-42.PETITION" "SRC.NT.SYN.MARK.14.32-42"
    "A genuine request for relief coexists with obedience"
    "The direct imperative asks for removal of the cup from a Father acknowledged to have power. The \
     closing contrast of wills offers assent while preserving the force of the request."
    "prayer.petitionAndObedience",
  synopticReading "R.SYN.MARK.16.1-8.ABRUPT" "SRC.NT.SYN.MARK.16.1-8"
    "Fear and silence form a deliberate ending"
    "The earliest complete Greek copies close with the explanation of the women's silence. A literary \
     reading takes the unresolved command to tell as a challenge addressed to the reader."
    "text.markEnding.deliberateClosure" (isContested := true),
  synopticReading "R.SYN.MARK.16.1-8.LOST" "SRC.NT.SYN.MARK.16.1-8"
    "The earliest surviving ending may follow a textual loss"
    "The promise of a meeting in Galilee remains outstanding at 16:8. An ending lost before the surviving \
     codices would also fit their common endpoint, though its wording cannot be recovered from them."
    "text.markEnding.lostConclusion" (isContested := true),
  synopticReading "R.SYN.MARK.16.1-8.HISTORICAL" "SRC.NT.SYN.MARK.16.1-8"
    "The story transmits a remembered empty tomb"
    "Named visitors, an identifiable burial place and the invitation to inspect where the body lay give \
     this reading grounds to treat the episode as a report of discovery."
    "history.emptyTomb.rememberedDiscovery" (isContested := true),
  synopticReading "R.SYN.MARK.16.1-8.LITERARY" "SRC.NT.SYN.MARK.16.1-8"
    "The narrative supplies limited independent historical warrant"
    "The absence of the body receives its meaning from a messenger inside the story. The historical weight \
     of that testimony depends on the transmission of the account. An abrupt ending by itself cannot \
     corroborate the discovery."
    "history.emptyTomb.narrativeEvidence" (isContested := true),
  synopticReading "R.SYN.LUKE.1.46-55.REVERSAL" "SRC.NT.SYN.LUKE.1.46-55"
    "God's mercy has social and covenantal scope"
    "The paired aorists describe the lowering of rulers and the raising of the lowly. The song interprets \
     these reversals in light of God's remembered mercy to Israel."
    "justice.covenantalReversal",
  synopticReading "R.SYN.LUKE.6.27-38.ENEMIES" "SRC.NT.SYN.LUKE.6.27-38"
    "Mercy extends beyond expected reciprocity"
    "The imperative names enemies among the objects of love. Lending and doing good give the command \
     practical content, while the comparison with the Father gives mercy its model."
    "ethics.enemyLove",
  synopticReading "R.SYN.LUKE.7.18-23.SIGNS" "SRC.NT.SYN.LUKE.7.18-23"
    "Observed acts acquire messianic significance through Scripture"
    "Seeing and hearing supply the content of the report. Restored sight, movement and hearing, together \
     with good news for the poor, echo Isaiah 35 and 61 and give John grounds to interpret the deeds."
    "christology.messianicSigns",
  synopticReading "R.SYN.LUKE.12.4-5.AUTHORITY" "SRC.NT.SYN.LUKE.12.4-5"
    "Ultimate accountability relativizes fear of persecutors"
    "The contrast between the plural killers and the singular holder of further authority limits the power \
     attributed to human persecutors. The warning identifies a destination for judgment."
    "judgment.beyondHumanCoercion",
  synopticReading "R.SYN.LUKE.13.1-5.VICTIMS" "SRC.NT.SYN.LUKE.13.1-5"
    "The scale of suffering cannot rank the victims' guilt"
    "Jesus answers both comparative questions in the negative. The violence and the collapse \
     supply no warrant for inferring that their victims deserved these outcomes more than their neighbors."
    "hinge2.disasterNoComparativeGuilt" (isContested := true),
  synopticReading "R.SYN.LUKE.13.1-5.HISTORY" "SRC.NT.SYN.LUKE.13.1-5"
    "The warning can concern a common historical peril"
    "The hearers are told that they too may perish. A prophetic reading connects the two disasters with a \
     wider danger facing the living community, including the threatened fate of Jerusalem later in Luke."
    "hinge2.judgment.historicalWarning" (isContested := true),
  synopticReading "R.SYN.LUKE.13.1-5.FINAL" "SRC.NT.SYN.LUKE.13.1-5"
    "The warning can concern ultimate accountability"
    "The repeated summons to repent extends beyond explaining either disaster. An eschatological \
     application takes perishing as a warning of final judgment while retaining Jesus' rejection of greater \
     guilt among the dead."
    "hinge2.judgment.eschatologicalWarning" (isContested := true),
  synopticReading "R.SYN.LUKE.15.1-32.RESTORATION" "SRC.NT.SYN.LUKE.15.1-32"
    "Persistent seeking favors a restorative reading"
    "The sheep and coin are sought until found, and the father takes the initiative toward both sons. \
     This reading treats these actions as evidence for grace that persists in seeking restoration."
    "hinge4.restorativeGrace.persistentSeeking" (isContested := true),
  synopticReading "R.SYN.LUKE.15.1-32.REFUSAL" "SRC.NT.SYN.LUKE.15.1-32"
    "A personal invitation leaves room for free refusal"
    "The elder son is unwilling to enter and the father goes out to plead. His reply is left open. \
     This reading treats the scene as portraying a genuine refusal whose eventual duration remains undecided."
    "hinge4.freeRefusal.openResponse" (isContested := true),
  synopticReading "R.SYN.LUKE.18.1-8.PERSISTENCE" "SRC.NT.SYN.LUKE.18.1-8"
    "Delayed vindication gives the call to prayer its setting"
    "The narrator names persistence as the parable's purpose. The widow's successful petition before an \
     unjust judge grounds the stronger expectation of divine redress for those who cry out."
    "prayer.persistenceForJustice",
  synopticReading "R.SYN.LUKE.19.1-10.PLEDGE" "SRC.NT.SYN.LUKE.19.1-10"
    "The declaration pledges restitution"
    "The present verbs can perform a commitment in direct speech. Fourfold repayment and giving to the \
     poor then embody the change associated with salvation coming today."
    "restitution.promissoryPresent" (isContested := true),
  synopticReading "R.SYN.LUKE.19.1-10.PRACTICE" "SRC.NT.SYN.LUKE.19.1-10"
    "The declaration describes an existing practice"
    "The same present verbs can report habitual conduct in answer to the crowd's accusation. Jesus' \
     recognition of a son of Abraham then publicly restores the host's standing."
    "restitution.habitualPresent" (isContested := true),
  synopticReading "R.SYN.LUKE.22.24-30.TABLE" "SRC.NT.SYN.LUKE.22.24-30"
    "Participation in rule is shaped by service"
    "The leader is compared to the one serving, and Jesus names himself as the one serving at table. The \
     promise of a kingdom is then addressed to companions who endured his trials."
    "leadership.tableService",
  synopticReading "R.SYN.LUKE.23.34-43.PRAYER" "SRC.NT.SYN.LUKE.23.34-43"
    "The transmitted prayer models intercession for perpetrators"
    "Where 23:34a is present, Jesus petitions the Father and cites the perpetrators' ignorance. Its use as \
     evidence for Lukan theology depends on the adopted text."
    "forgiveness.intercessionConditionalOnText" (isContested := true),
  synopticReading "R.SYN.LUKE.23.34-43.TODAY" "SRC.NT.SYN.LUKE.23.34-43"
    "The promise concerns companionship on the day of death"
    "With the punctuation printed in NA28, today modifies being with Jesus in paradise. This supports a \
     conscious intermediate state before the general resurrection, an inference from personal presence in \
     the promise."
    "afterlife.immediateCommunion" (isContested := true),
  synopticReading "R.SYN.LUKE.23.34-43.DEFERRED" "SRC.NT.SYN.LUKE.23.34-43"
    "The time of speaking can be emphasized"
    "Attaching today to the solemn declaration dates the promise while leaving fulfillment open to a \
     future resurrection. This minority reading requires a different punctuation of the same Greek words."
    "afterlife.deferredFulfillment" (isContested := true),
  synopticReading "R.SYN.LUKE.24.13-35.RECOGNITION" "SRC.NT.SYN.LUKE.24.13-35"
    "Interpretation and table recognition belong to one testimony"
    "Jesus interprets Scripture on the road. The travelers' own report then locates recognition in \
     breaking bread, giving the encounter both an interpretive and an enacted component."
    "resurrection.emmausRecognition"
]

theorem synopticsExtendedSources_valid : sourceIdsValid synopticsExtendedSources = true := by decide

theorem synopticsExtendedReadings_valid :
    readingsValid synopticsExtendedSources synopticsExtendedReadings = true := by decide

theorem synopticsExtendedSources_count : 42 ≤ synopticsExtendedSources.length := by decide

end DDF.Sources
