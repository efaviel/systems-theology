import DDF.Sources.Schema
import DDF.Sources.ScriptureAgency

/-!
# Expanded Greek Primary Source Anchors for the Epistles and Revelation

Standalone, original-language (NA28 / SBLGNT Greek) expansion registry and
explicit multi-sided interpretive reading bridges for 58 passages across the
22 books from Romans through Revelation.

All source IDs use the `SRC.SE8.*` prefix and all reading IDs use the `R.SE8.*`
prefix, remaining completely disjoint from `ScriptureEpistlesRev.lean`,
`ScripturePaulineExtended.lean`, and `ScriptureCatholicRevExtended.lean`.

Greek excerpts follow Nestle-Aland, Novum Testamentum Graece, 28th ed. (NA28)
with SBLGNT cross-checks. An ellipsis marks omitted clauses within a pericope,
and square brackets preserve NA28 textual uncertainty. Transliteration marks
long vowels (`ē`, `ō`), writes iota subscript as `i`, marks rough breathing
with `h`, and omits pitch accents. Manuscript notes follow Gregory-Aland sigla
(`P32`, `P46`, `P65`, `P72`, `P87`, Sinaiticus `01`, Alexandrinus `02`,
Vaticanus `03`, Ephraemi `04`, Claromontanus `06`, Augiensis `010`,
Boernerianus `012`) and respect known codex lacunae.

Hard and contested passages carry explicit rival `ReadingOption` bridges with
`isContested := true` so raw Greek text remains separated from interpretive
modeling choices.
-/

namespace DDF.Sources

namespace InternalScriptureExpEpistlesRev

def lex (headword transliteration morphology : String)
    (glossRange : List String) : LexicalTerm :=
  { headword, transliteration, morphology, glossRange }

def wit (editionOrManuscript variantNote stability : String) : TextualWitness :=
  { editionOrManuscript, variantNote, stability }

def ntAnchor (id bookName verses subject originalText transliteration : String)
    (keyTerms : List LexicalTerm) (witnesses : List TextualWitness)
    (genre addresseeScope : String) : SourceRecord :=
  let passage := bookName ++ " " ++ verses
  { id
    title := passage ++ ": " ++ subject
    payload := .scripture
      { testament := "New Testament"
        bookName
        passage
        language := .greek
        originalText
        transliteration
        keyTerms
        witnesses
        genre
        addresseeScope } }

def ntReading (readingId sourceId label originalBasis formalParameterTag : String)
    (isContested : Bool := false) : ReadingOption :=
  { readingId, sourceId, label, originalBasis, formalParameterTag, isContested }

end InternalScriptureExpEpistlesRev

open InternalScriptureExpEpistlesRev

/-- Expanded NA28/SBLGNT Greek Scripture anchors for 58 passages from Romans through Revelation. -/
def se8EpistlesRevSources : List SourceRecord :=
  [
    ntAnchor "SRC.SE8.ROM.8.1-4" "Romans" "8:1-4" "Freedom from condemnation in Christ"
      "Οὐδὲν ἄρα νῦν κατάκριμα τοῖς ἐν Χριστῷ Ἰησοῦ· \
       ὁ γὰρ νόμος τοῦ πνεύματος τῆς ζωῆς ἐν Χριστῷ Ἰησοῦ ἠλευθέρωσέν σε ἀπὸ τοῦ νόμου τῆς ἁμαρτίας καὶ τοῦ θανάτου. \
       τὸ γὰρ ἀδύνατον τοῦ νόμου, ἐν ᾧ ἠσθένει διὰ τῆς σαρκός, ὁ θεὸς τὸν ἑαυτοῦ υἱὸν πέμψας ἐν ὁμοιώματι σαρκὸς ἁμαρτίας καὶ περὶ ἁμαρτίας κατέκρινε τὴν ἁμαρτίαν ἐν τῇ σαρκί, \
       ἵνα τὸ δικαίωμα τοῦ νόμου πληρωθῇ ἐν ἡμῖν τοῖς μὴ κατὰ σάρκα περιπατοῦσιν ἀλλὰ κατὰ πνεῦμα·"
      "ouden ara nyn katakrima tois en christōi iēsou· ho gar nomos tou pneumatos tēs zōēs en christōi iēsou ēleutherōsen se apo tou nomou tēs hamartias kai tou thanatou. to gar adynaton tou nomou, en hōi ēsthenei dia tēs sarkos, ho theos ton heautou hyion pempsas en homoiōmati sarkos hamartias kai peri hamartias katekrine tēn hamartian en tēi sarki, hina to dikaiōma tou nomou plērōthēi en hēmin tois mē kata sarka peripatousin alla kata pneuma·"
      [⟨"κατάκριμα", "katakrima", "Neuter singular noun in the elliptical opening clause.", ["condemnatory sentence"]⟩]
      [⟨"Michael W. Holmes, The Greek New Testament: SBL Edition (SBLGNT, 2010), CC BY 4.0",
          "SBLGNT running text of Romans 8:1-4 with apparatus sigla omitted.",
          "Text of the named edition."⟩]
      "Epistolary discourse"
      "Paul addresses those in Christ and describes the law of the Spirit of life.",

    ntAnchor "SRC.SE8.2COR.7.8-11" "2 Corinthians" "7:8-11" "Grief, repentance and the response to a letter"
      "ὅτι εἰ καὶ ἐλύπησα ὑμᾶς ἐν τῇ ἐπιστολῇ, οὐ μεταμέλομαι· εἰ καὶ μετεμελόμην (βλέπω ὅτι ἡ ἐπιστολὴ ἐκείνη εἰ καὶ πρὸς ὥραν ἐλύπησεν ὑμᾶς), \
       νῦν χαίρω, οὐχ ὅτι ἐλυπήθητε, ἀλλʼ ὅτι ἐλυπήθητε εἰς μετάνοιαν, ἐλυπήθητε γὰρ κατὰ θεόν, ἵνα ἐν μηδενὶ ζημιωθῆτε ἐξ ἡμῶν. \
       ἡ γὰρ κατὰ θεὸν λύπη μετάνοιαν εἰς σωτηρίαν ἀμεταμέλητον ἐργάζεται· ἡ δὲ τοῦ κόσμου λύπη θάνατον κατεργάζεται. \
       ἰδοὺ γὰρ αὐτὸ τοῦτο τὸ κατὰ θεὸν λυπηθῆναι πόσην κατειργάσατο ὑμῖν σπουδήν, ἀλλὰ ἀπολογίαν, ἀλλὰ ἀγανάκτησιν, ἀλλὰ φόβον, ἀλλὰ ἐπιπόθησιν, ἀλλὰ ζῆλον, ἀλλὰ ἐκδίκησιν· ἐν παντὶ συνεστήσατε ἑαυτοὺς ἁγνοὺς εἶναι τῷ πράγματι."
      "hoti ei kai elypēsa hymas en tēi epistolēi, ou metamelomai· ei kai metemelomēn (blepō hoti hē epistolē ekeinē ei kai pros hōran elypēsen hymas), nyn chairō, ouch hoti elypēthēte, allʼ hoti elypēthēte eis metanoian, elypēthēte gar kata theon, hina en mēdeni zēmiōthēte ex hēmōn. hē gar kata theon lypē metanoian eis sōtērian ametamelēton ergazetai· hē de tou kosmou lypē thanaton katergazetai. idou gar auto touto to kata theon lypēthēnai posēn kateirgasato hymin spoudēn, alla apologian, alla aganaktēsin, alla phobon, alla epipothēsin, alla zēlon, alla ekdikēsin· en panti synestēsate heautous hagnous einai tōi pragmati."
      [⟨"μετάνοια", "metanoia", "Accusative singular μετάνοιαν, object of ἐργάζεται in v. 10.", ["change of mind"]⟩]
      [⟨"Michael W. Holmes, The Greek New Testament: SBL Edition (SBLGNT, 2010), CC BY 4.0",
          "SBLGNT running text of 2 Corinthians 7:8-11 with apparatus sigla omitted.",
          "Text of the named edition."⟩]
      "Epistolary discourse"
      "Paul recalls the grief caused by his letter and the Corinthians' subsequent actions.",

    ntAnchor "SRC.SE8.2COR.5.17" "2 Corinthians" "5:17" "New creation in Christ"
      "ὥστε εἴ τις ἐν Χριστῷ, καινὴ κτίσις· τὰ ἀρχαῖα παρῆλθεν, ἰδοὺ γέγονεν καινά·"
      "hōste ei tis en christōi, kainē ktisis· ta archaia parēlthen, idou gegonen kaina·"
      [⟨"κτίσις", "ktisis", "Feminine nominative singular in the verbless clause καινὴ κτίσις.", ["creation"]⟩]
      [⟨"Michael W. Holmes, The Greek New Testament: SBL Edition (SBLGNT, 2010), CC BY 4.0",
          "SBLGNT running text of 2 Corinthians 5:17 with apparatus sigla omitted.",
          "Text of the named edition."⟩]
      "Epistolary discourse"
      "Paul describes the situation of anyone in Christ.",

    ntAnchor "SRC.SE8.1COR.6.1-8" "1 Corinthians" "6:1-8" "Disputes among believers and the judgment of angels"
      "Τολμᾷ τις ὑμῶν πρᾶγμα ἔχων πρὸς τὸν ἕτερον κρίνεσθαι ἐπὶ τῶν ἀδίκων, καὶ οὐχὶ ἐπὶ τῶν ἁγίων; \
       ἢ οὐκ οἴδατε ὅτι οἱ ἅγιοι τὸν κόσμον κρινοῦσιν; καὶ εἰ ἐν ὑμῖν κρίνεται ὁ κόσμος, ἀνάξιοί ἐστε κριτηρίων ἐλαχίστων; \
       οὐκ οἴδατε ὅτι ἀγγέλους κρινοῦμεν, μήτιγε βιωτικά; \
       βιωτικὰ μὲν οὖν κριτήρια ἐὰν ἔχητε, τοὺς ἐξουθενημένους ἐν τῇ ἐκκλησίᾳ, τούτους καθίζετε; \
       πρὸς ἐντροπὴν ὑμῖν λέγω. οὕτως οὐκ ἔνι ἐν ὑμῖν οὐδεὶς σοφὸς ὃς δυνήσεται διακρῖναι ἀνὰ μέσον τοῦ ἀδελφοῦ αὐτοῦ, \
       ἀλλὰ ἀδελφὸς μετὰ ἀδελφοῦ κρίνεται, καὶ τοῦτο ἐπὶ ἀπίστων; \
       ἤδη μὲν οὖν ὅλως ἥττημα ὑμῖν ἐστιν ὅτι κρίματα ἔχετε μεθʼ ἑαυτῶν· διὰ τί οὐχὶ μᾶλλον ἀδικεῖσθε; διὰ τί οὐχὶ μᾶλλον ἀποστερεῖσθε; \
       ἀλλὰ ὑμεῖς ἀδικεῖτε καὶ ἀποστερεῖτε, καὶ τοῦτο ἀδελφούς."
      "tolmai tis hymōn pragma echōn pros ton heteron krinesthai epi tōn adikōn, kai ouchi epi tōn hagiōn; ē ouk oidate hoti hoi hagioi ton kosmon krinousin; kai ei en hymin krinetai ho kosmos, anaxioi este kritēriōn elachistōn; ouk oidate hoti angelous krinoumen, mētige biōtika; biōtika men oun kritēria ean echēte, tous exouthenēmenous en tēi ekklēsiai, toutous kathizete; pros entropēn hymin legō. houtōs ouk eni en hymin oudeis sophos hos dynēsetai diakrinai ana meson tou adelphou autou, alla adelphos meta adelphou krinetai, kai touto epi apistōn; ēdē men oun holōs hēttēma hymin estin hoti krimata echete methʼ heautōn· dia ti ouchi mallon adikeisthe; dia ti ouchi mallon apostereisthe; alla hymeis adikeite kai apostereite, kai touto adelphous."
      [⟨"κρίνω", "krinō", "Future active κρινοῦσιν (third plural) and κρινοῦμεν (first plural).", ["judge"]⟩]
      [⟨"Michael W. Holmes, The Greek New Testament: SBL Edition (SBLGNT, 2010), CC BY 4.0",
          "SBLGNT running text of 1 Corinthians 6:1-8 with apparatus sigla omitted.",
          "Text of the named edition."⟩]
      "Epistolary discourse"
      "Paul addresses members of the Corinthian assembly bringing claims against one another.",

    ntAnchor "SRC.SE8.REV.5.9-10" "Revelation" "5:9-10" "The Lamb's song of purchase, priesthood and reign"
      "καὶ ᾄδουσιν ᾠδὴν καινὴν λέγοντες· Ἄξιος εἶ λαβεῖν τὸ βιβλίον καὶ ἀνοῖξαι τὰς σφραγῖδας αὐτοῦ, ὅτι ἐσφάγης καὶ ἠγόρασας τῷ θεῷ ἐν τῷ αἵματί σου ἐκ πάσης φυλῆς καὶ γλώσσης καὶ λαοῦ καὶ ἔθνους, \
       καὶ ἐποίησας αὐτοὺς τῷ θεῷ ἡμῶν βασιλείαν καὶ ἱερεῖς, καὶ βασιλεύουσιν ἐπὶ τῆς γῆς."
      "kai aidousin ōidēn kainēn legontes· axios ei labein to biblion kai anoixai tas sphragidas autou, hoti esphagēs kai ēgorasas tōi theōi en tōi haimati sou ek pasēs phylēs kai glōssēs kai laou kai ethnous, kai epoiēsas autous tōi theōi hēmōn basileian kai hiereis, kai basileuousin epi tēs gēs."
      [⟨"βασιλεύω", "basileuō", "Third plural indicative with ἐπὶ τῆς γῆς. SBLGNT prints the present βασιλεύουσιν.", ["reign"]⟩]
      [⟨"Michael W. Holmes, The Greek New Testament: SBL Edition (SBLGNT, 2010), CC BY 4.0",
          "SBLGNT running text of Revelation 5:9-10 with apparatus sigla omitted. At 5:10 SBLGNT reads present βασιλεύουσιν. NA28 prints future βασιλεύσουσιν.",
          "Text of the named edition."⟩]
      "Apocalyptic hymn"
      "The four living creatures and the elders sing before the Lamb.",

    ntAnchor "SRC.SE8.1TIM.4.1-5" "1 Timothy" "4:1-5" "Seared conscience and thanksgiving for created foods"
      "Τὸ δὲ πνεῦμα ῥητῶς λέγει ὅτι ἐν ὑστέροις καιροῖς ἀποστήσονταί τινες τῆς πίστεως, προσέχοντες πνεύμασι πλάνοις καὶ διδασκαλίαις δαιμονίων \
       ἐν ὑποκρίσει ψευδολόγων, κεκαυστηριασμένων τὴν ἰδίαν συνείδησιν, \
       κωλυόντων γαμεῖν, ἀπέχεσθαι βρωμάτων ἃ ὁ θεὸς ἔκτισεν εἰς μετάλημψιν μετὰ εὐχαριστίας τοῖς πιστοῖς καὶ ἐπεγνωκόσι τὴν ἀλήθειαν. \
       ὅτι πᾶν κτίσμα θεοῦ καλόν, καὶ οὐδὲν ἀπόβλητον μετὰ εὐχαριστίας λαμβανόμενον, \
       ἁγιάζεται γὰρ διὰ λόγου θεοῦ καὶ ἐντεύξεως."
      "to de pneuma rhētōs legei hoti en hysterois kairois apostēsontai tines tēs pisteōs, prosechontes pneumasi planois kai didaskaliais daimoniōn en hypokrisei pseudologōn, kekaustēriasmenōn tēn idian syneidēsin, kōlyontōn gamein, apechesthai brōmatōn ha ho theos ektisen eis metalēmpsin meta eucharistias tois pistois kai epegnōkosi tēn alētheian. hoti pan ktisma theou kalon, kai ouden apoblēton meta eucharistias lambanomenon, hagiazetai gar dia logou theou kai enteuxeōs."
      [⟨"καυστηριάζω", "kaustēriazō", "Perfect passive participle κεκαυστηριασμένων, genitive masculine plural, with accusative of respect τὴν ἰδίαν συνείδησιν.", ["brand with a hot iron"]⟩]
      [⟨"Michael W. Holmes, The Greek New Testament: SBL Edition (SBLGNT, 2010), CC BY 4.0",
          "SBLGNT running text of 1 Timothy 4:1-5 with apparatus sigla omitted.",
          "Text of the named edition."⟩]
      "Epistolary discourse"
      "Timothy hears a warning about teachings that forbid marriage and restrict food.",

    ntAnchor "SRC.SE8.HEB.10.15-18" "Hebrews" "10:15-18" "Testimony to the covenant and the forgiveness of sins"
      "μαρτυρεῖ δὲ ἡμῖν καὶ τὸ πνεῦμα τὸ ἅγιον, μετὰ γὰρ τὸ εἰρηκέναι· \
       Αὕτη ἡ διαθήκη ἣν διαθήσομαι πρὸς αὐτοὺς μετὰ τὰς ἡμέρας ἐκείνας, λέγει κύριος, διδοὺς νόμους μου ἐπὶ καρδίας αὐτῶν, καὶ ἐπὶ τὴν διάνοιαν αὐτῶν ἐπιγράψω αὐτούς, \
       καὶ τῶν ἁμαρτιῶν αὐτῶν καὶ τῶν ἀνομιῶν αὐτῶν οὐ μὴ μνησθήσομαι ἔτι· \
       ὅπου δὲ ἄφεσις τούτων, οὐκέτι προσφορὰ περὶ ἁμαρτίας."
      "martyrei de hēmin kai to pneuma to hagion, meta gar to eirēkenai· hautē hē diathēkē hēn diathēsomai pros autous meta tas hēmeras ekeinas, legei kyrios, didous nomous mou epi kardias autōn, kai epi tēn dianoian autōn epigrapsō autous, kai tōn hamartiōn autōn kai tōn anomiōn autōn ou mē mnēsthēsomai eti· hopou de aphesis toutōn, ouketi prosphora peri hamartias."
      [⟨"δίδωμι", "didōmi", "Present active participle διδοὺς with νόμους as object and ἐπὶ καρδίας as complement.", ["give"]⟩]
      [⟨"Michael W. Holmes, The Greek New Testament: SBL Edition (SBLGNT, 2010), CC BY 4.0",
          "SBLGNT running text of Hebrews 10:15-18 with apparatus sigla omitted.",
          "Text of the named edition."⟩]
      "Epistolary discourse"
      "The writer introduces the Spirit's testimony in a citation of Jeremiah.",
 -- ==========================================================================
    -- 1. Romans (4)
    -- ==========================================================================
    ntAnchor "SRC.SE8.ROM.1.26-32" "Romans" "1:26-32"
      "God handing them over, exchange contrary to nature, and an unapproved mind"
      "Διὰ τοῦτο παρέδωκεν αὐτοὺς ὁ θεὸς εἰς πάθη ἀτιμίας· αἵ τε γὰρ θήλειαι αὐτῶν μετήλλαξαν τὴν φυσικὴν χρῆσιν εἰς τὴν παρὰ φύσιν … παρέδωκεν αὐτοὺς ὁ θεὸς εἰς ἀδόκιμον νοῦν, ποιεῖν τὰ μὴ καθήκοντα … οὐ μόνον αὐτὰ ποιοῦσιν ἀλλὰ καὶ συνευδοκοῦσιν τοῖς πράσσουσιν."
      "Dia touto paredōken autous ho theos eis pathē atimias; hai te gar thēleiai autōn metēllaxan tēn physikēn chrēsin eis tēn para physin … paredōken autous ho theos eis adokimon noun, poiein ta mē kathēkonta … ou monon auta poiousin alla kai syneudokousin tois prassousin."
      [ lex "παραδίδωμι" "paradidōmi"
          "aor. act. ind. 3rd sg. (παρέδωκεν), repeated three times across 1:24, 26, 28"
          ["hand over", "give up", "release to consequences"],
        lex "παρὰ φύσιν" "para physin"
          "preposition παρά + fem. sg. acc. (φύσιν), contrasted with φυσικὴν χρῆσιν"
          ["contrary to nature", "beyond conventional or created order", "unnatural"],
        lex "ἀδόκιμος" "adokimos"
          "masc. sg. acc. (ἀδόκιμον), modifying νοῦν ('mind'), forming a wordplay with οὐκ ἐδοκίμασαν in v. 28"
          ["disqualified", "untested and failing", "debased"] ]
      [ wit "NA28 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03) / Claromontanus (06)"
          "Quoted from 1:26, 1:28, 1:32. All four major uncials attest the threefold παρέδωκεν and vice catalogue (P46 begins at Romans 5:17). In v. 32 Vaticanus (03) and Claromontanus (06*) insert οὐκ ἐνόησαν before οὐ μόνον; NA28 prints the shorter text of 01, 02, and 04."
          "High stability across vv. 26-31; minor participial variation in v. 32" ]
      "Letter indictment and list of wrongs leading into the direct address of Romans 2"
      "Paul writes to believers in Rome about people who exchanged worship of God for images, then turns in 2:1 to address anyone who sits in judgment on them.",

    ntAnchor "SRC.SE8.ROM.3.9-20" "Romans" "3:9-20"
      "Scriptural quotations placing Jews and Greeks alike under sin"
      "προῃτιασάμεθα γὰρ Ἰουδαίους τε καὶ Ἕλληνας πάντας ὑφ᾽ ἁμαρτίαν εἶναι, καθὼς γέγραπται ὅτι Οὐκ ἔστιν δίκαιος οὐδὲ εἷς … ἵνα πᾶν στόμα φραγῇ καὶ ὑπόδικος γένηται πᾶς ὁ κόσμος τῷ θεῷ· διότι ἐξ ἔργων νόμου οὐ δικαιωθήσεται πᾶσα σὰρξ ἐνώπιον αὐτοῦ, διὰ γὰρ νόμου ἐπίγνωσις ἁμαρτίας."
      "proēitiasametha gar Ioudaious te kai Hellēnas pantas hyph' hamartian einai, kathōs gegraptai hoti Ouk estin dikaios oude heis … hina pan stoma phragēi kai hypodikos genētai pas ho kosmos tōi theōi; dioti ex ergōn nomou ou dikaiōthēsetai pasa sarx enōpion autou, dia gar nomou epignōsis hamartias."
      [ lex "προαιτιάομαι" "proaitiaomai"
          "aor. mid. ind. 1st pl. (προῃτιασάμεθα), NT hapax legomenon summarizing Romans 1-2"
          ["charge previously", "indict already", "bring an earlier accusation"],
        lex "ὑπόδικος" "hypodikos"
          "masc. sg. nom. (ὑπόδικος), NT hapax legomenon predicate before τῷ θεῷ"
          ["accountable to judgment", "answerable before a court", "liable to verdict"],
        lex "ἐπίγνωσις" "epignōsis"
          "fem. sg. nom. (ἐπίγνωσις), paired with διὰ νόμου in v. 20"
          ["recognition", "clear knowledge", "full awareness"] ]
      [ wit "NA28 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03) / Claromontanus (06)"
          "Quoted from 3:9-10, 3:19-20. The composite catena weaves LXX Psalms 13, 5, 139, 9, 35 and Isaiah 59 (P46 lacks Romans 3). The opening verb προεχόμεθα in v. 9 bears a famous middle-versus-passive grammatical ambiguity."
          "High textual stability; syntactic ambiguity localized in v. 9" ]
      "Chain of Greek Scripture quotations concluding a charge against Jew and Greek"
      "Paul addresses Jewish and gentile believers in Rome, concluding the accusation of Romans 1-2 before turning in 3:21 to righteousness disclosed apart from law.",

    ntAnchor "SRC.SE8.ROM.15.1-13" "Romans" "15:1-13"
      "The strong bearing the weaknesses of the weak and mutual welcome"
      "Ὀφείλομεν δὲ ἡμεῖς οἱ δυνατοὶ τὰ ἀσθενήματα τῶν ἀδυνάτων βαστάζειν καὶ μὴ ἑαυτοῖς ἀρέσκειν … Διὸ προσλαμβάνεσθε ἀλλήλους, καθὼς καὶ ὁ Χριστὸς προσελάβετο ὑμᾶς εἰς δόξαν τοῦ θεοῦ … ὁ δὲ θεὸς τῆς ἐλπίδος πληρώσαι ὑμᾶς πάσης χαρᾶς καὶ εἰρήνης ἐν τῷ πιστεύειν"
      "Opheilomen de hēmeis hoi dynatoi ta asthenēmata tōn adynatōn bastazein kai mē heautois areskein … Dio proslambanesthe allēlous, kathōs kai ho Christos proselabeto hymas eis doxan tou theou … ho de theos tēs elpidos plērōsai hymas pasēs charas kai eirēnēs en tōi pisteuein"
      [ lex "βαστάζω" "bastazō"
          "pres. act. inf. (βαστάζειν), governed by ὀφείλομεν ('we are obligated')"
          ["bear", "carry as a burden", "support patiently"],
        lex "προσλαμβάνω" "proslambanō"
          "pres. mid. impv. 2nd pl. (προσλαμβάνεσθε) and aor. mid. ind. 3rd sg. (προσελάβετο)"
          ["welcome warmly", "receive into fellowship", "accept as one's own"],
        lex "πληρόω" "plēroō"
          "aor. act. opt. 3rd sg. (πληρώσαι), wish-prayer optative"
          ["fill completely", "cause to abound", "fulfill"] ]
      [ wit "NA28 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03) / Claromontanus (06)"
          "Quoted from 15:1, 15:7, 15:13. In v. 7 NA28 prints ὑμᾶς ('you', 01, 02, 04, 06^2), while 03 and 06* read ἡμᾶς ('us')."
          "High stability; minor pronoun variation in v. 7",
        wit "P46 (c. 200 CE)"
          "Extant from 15:11 onward, P46 attests the optative wish-prayer in 15:13 and places the closing doxology (16:25-27) immediately after 15:33."
          "Early papyrus attestation for v. 13; broader structural variation at the end of Romans 15" ]
      "Closing letter exhortation with Christ's example, Scripture quotations, and wish-prayer"
      "Paul writes to believers in Rome divided over food and observance of days, urging the strong to bear with the weak and both groups to welcome one another.",

    ntAnchor "SRC.SE8.ROM.16.1-16" "Romans" "16:1-16"
      "Commendation of Phoebe of Cenchreae and greetings to Andronicus and Junia"
      "Συνίστημι δὲ ὑμῖν Φοίβην τὴν ἀδελφὴν ἡμῶν, οὖσαν [καὶ] διάκονον τῆς ἐκκλησίας τῆς ἐν Κεγχρεαῖς … καὶ γὰρ αὐτὴ προστάτις πολλῶν ἐγενήθη καὶ ἐμοῦ αὐτοῦ … ἀσπάσασθε Ἀνδρόνικον καὶ Ἰουνιᾶν τοὺς συγγενεῖς μου καὶ συναιχμαλώτους μου, οἵτινές εἰσιν ἐπίσημοι ἐν τοῖς ἀποστόλοις, οἳ καὶ πρὸ ἐμοῦ γέγοναν ἐν Χριστῷ."
      "Synistēmi de hymin Phoibēn tēn adelphēn hēmōn, ousan [kai] diakonon tēs ekklēsias tēs en Kenchreais … kai gar autē prostatis pollōn egenēthē kai emou autou … aspasasthe Andronikon kai Iounian tous syngeneis mou kai synaichmalōtous mou, hoitines eisin episēmoi en tois apostolois, hoi kai pro emou gegonan en Christōi."
      [ lex "διάκονος" "diakonos"
          "fem. sg. acc. (διάκονον), governing τῆς ἐκκλησίας τῆς ἐν Κεγχρεαῖς"
          ["deacon", "minister", "commissioned agent or envoy"],
        lex "προστάτις" "prostatis"
          "fem. sg. nom. (προστάτις), NT hapax legomenon describing Phoebe"
          ["benefactor", "patroness", "protector or leader"],
        lex "ἐπίσημος" "episēmos"
          "masc. pl. nom. (ἐπίσημοι), paired with ἐν τοῖς ἀποστόλοις"
          ["prominent", "distinguished", "outstanding"] ]
      [ wit "NA28 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03) / Claromontanus (06)"
          "Quoted from 16:1-2, 16:7. Earliest uncials lack accents on ΙΟΥΝΙΑΝ; patristic readers beginning with John Chrysostom recognized the Latin feminine name Junia (Iunia), whereas masculine Junias is unattested in Greco-Roman epigraphy. NA28 prints Ἰουνιᾶν (recognized as feminine in contemporary lexica; compare paroxytone Ἰουνίαν)."
          "Uncontested letters in uncials; accentuation and gender interpretation historically contested",
        wit "P46 (c. 200 CE)"
          "P46 attests Romans 16:1-23 after the doxology and reads the feminine name Ἰουλίαν ('Julia') in v. 7, confirming early scribes took the partner of Andronicus to be a woman."
          "Early papyrus support for a feminine personal name in v. 7" ]
      "Letter of commendation and personal greetings"
      "Paul commends Phoebe, servant of the assembly at Cenchreae, to the believers in Rome and sends greetings by name to coworkers including Andronicus and Junia.",

    -- ==========================================================================
    -- 2. 1 Corinthians (4)
    -- ==========================================================================
    ntAnchor "SRC.SE8.1COR.7.1-16.20-24" "1 Corinthians" "7:1-16, 20-24"
      "Mutual bodily authority in marriage, mixed marriages, and enslaved believers"
      "ἡ γυνὴ τοῦ ἰδίου σώματος οὐκ ἐξουσιάζει ἀλλὰ ὁ ἀνήρ, ὁμοίως δὲ καὶ ὁ ἀνὴρ τοῦ ἰδίου σώματος οὐκ ἐξουσιάζει ἀλλὰ ἡ γυνή … ἐν δὲ εἰρήνῃ κέκληκεν ὑμᾶς ὁ θεός … δοῦλος ἐκλήθης, μή σοι μελέτω· ἀλλ᾽ εἰ καὶ δύνασαι ἐλεύθερος γενέσθαι, μᾶλλον χρῆσαι. ὁ γὰρ ἐν κυρίῳ κληθεὶς δοῦλος ἀπελεύθερος κυρίου ἐστίν"
      "hē gynē tou idiou sōmatos ouk exousiazei alla ho anēr, homoiōs de kai ho anēr tou idiou sōmatos ouk exousiazei alla hē gynē … en de eirēnēi keklēken hymas ho theos … doulos eklēthēs, mē soi meletō; all' ei kai dynasai eleutheros genesthai, mallon chrēsai. ho gar en kyriōi klētheis doulos apeleutheros kyriou estin"
      [ lex "ἐξουσιάζω" "exousiazō"
          "pres. act. ind. 3rd sg. (ἐξουσιάζει), applied with exact verbal symmetry to both wife and husband in v. 4"
          ["exercise authority over", "have disposal over", "hold right over"],
        lex "χράομαι" "chraomai"
          "aor. mid. impv. 2nd sg. (χρῆσαι) in v. 21 with an unexpressed object ('freedom' versus 'present status')"
          ["make use of", "avail oneself of", "live within"],
        lex "ἀπελεύθερος" "apeleutheros"
          "masc. sg. nom. (ἀπελεύθερος), NT hapax legomenon legal status term in v. 22"
          ["freedperson", "emancipated former slave", "one set free"] ]
      [ wit "NA28 / P46 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)"
          "Quoted from 7:4, 7:15, 7:21-22. The text of vv. 4 and 21-22 is solidly attested across P46 and the major uncials. In v. 15 NA28 prints ὑμᾶς (P46, 01*, 02, 04) against ἡμᾶς (03, 06)."
          "High textual stability; major interpretive crux rests on the ellipsed object of χρῆσαι in v. 21" ]
      "Letter replies to specific written questions from the congregation"
      "Paul answers written questions from believers in Corinth concerning marriage, unbelieving spouses, and whether those called while enslaved should change status.",

    ntAnchor "SRC.SE8.1COR.9.19-27" "1 Corinthians" "9:19-27"
      "Making oneself slave to all under Christ's law and training for the race"
      "Ἐλεύθερος γὰρ ὢν ἐκ πάντων πᾶσιν ἐμαυτὸν ἐδούλωσα, ἵνα τοὺς πλείονας κερδήσω … μὴ ὢν ἄνομος θεοῦ ἀλλ᾽ ἔννομος Χριστοῦ … τοῖς πᾶσιν γέγονα πάντα, ἵνα πάντως τινὰς σώσω … ἀλλὰ ὑπωπιάζω μου τὸ σῶμα καὶ δουλαγωγῶ, μή πως ἄλλοις κηρύξας αὐτὸς ἀδόκιμος γένωμαι."
      "Eleutheros gar ōn ek pantōn pasin emauton edoulōsa, hina tous pleionas kerdēsō … mē ōn anomos theou all' ennomos Christou … tois pasin gegona panta, hina pantōs tinas sōsō … alla hypōpiazō mou to sōma kai doulagōgō, mē pōs allois kēryxas autos adokimos genōmai."
      [ lex "ἔννομος" "ennomos"
          "masc. sg. nom. (ἔννομος), governing genitive Χριστοῦ in v. 21"
          ["within the law of", "bound to Christ's law", "law-ordered"],
        lex "δουλαγωγέω" "doulagōgeō"
          "pres. act. ind. 1st sg. (δουλαγωγῶ), NT hapax legomenon paired with ὑπωπιάζω in v. 27"
          ["bring into disciplined control", "subdue", "lead as a servant"],
        lex "ἀδόκιμος" "adokimos"
          "masc. sg. nom. (ἀδόκιμος), predicate in the athletic metaphor of vv. 24-27"
          ["disqualified", "failing the test", "unapproved"] ]
      [ wit "NA28 / P46 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)"
          "Quoted from 9:19, 9:21, 9:22, 9:27. In v. 21 NA28 prints the genitives θεοῦ and Χριστοῦ (P46, 01, 02, 03, 04, 06*) rather than the later Majority datives θεῷ and Χριστῷ."
          "High stability across early papyrus and uncial witnesses" ]
      "First-person defense and footrace comparison within the idol-food discussion"
      "Paul addresses believers in Corinth who insist on their own rights regarding food offered to idols, citing his own restraint to win others.",

    ntAnchor "SRC.SE8.1COR.11.2-16" "1 Corinthians" "11:2-16"
      "Head covering, women praying and prophesying, and interdependence in the Lord"
      "Θέλω δὲ ὑμᾶς εἰδέναι ὅτι παντὸς ἀνδρὸς ἡ κεφαλὴ ὁ Χριστός ἐστιν, κεφαλὴ δὲ γυναικὸς ὁ ἀνήρ, κεφαλὴ δὲ τοῦ Χριστοῦ ὁ θεός … πᾶσα δὲ γυνὴ προσευχομένη ἢ προφητεύουσα ἀκατακαλύπτῳ τῇ κεφαλῇ καταισχύνει τὴν κεφαλὴν αὐτῆς … διὰ τοῦτο ὀφείλει ἡ γυνὴ ἐξουσίαν ἔχειν ἐπὶ τῆς κεφαλῆς διὰ τοὺς ἀγγέλους. πλὴν οὔτε γυνὴ χωρὶς ἀνδρὸς οὔτε ἀνὴρ χωρὶς γυναικὸς ἐν κυρίῳ· ὥσπερ γὰρ ἡ γυνὴ ἐκ τοῦ ἀνδρός, οὕτως καὶ ὁ ἀνὴρ διὰ τῆς γυναικός· τὰ δὲ πάντα ἐκ τοῦ θεοῦ."
      "Thelō de hymas eidenai hoti pantos andros hē kephalē ho Christos estin, kephalē de gynaikos ho anēr, kephalē de tou Christou ho theos … pasa de gynē proseuchomenē ē prophēteuousa akatakalyptōi tēi kephalēi kataischynei tēn kephalēn autēs … dia touto opheilei hē gynē exousian echein epi tēs kephalēs dia tous angelous. plēn oute gynē chōris andros oute anēr chōris gynaikos en kyriōi; hōsper gar hē gynē ek tou andros, houtōs kai ho anēr dia tēs gynaikos; ta de panta ek tou theou."
      [ lex "κεφαλή" "kephalē"
          "fem. sg. nom. (κεφαλή), used metaphorically in v. 3 and literally in vv. 4-5, 10"
          ["head", "source or origin", "preeminent authority or representative"],
        lex "προφητεύω" "prophēteuō"
          "pres. act. ptcp. fem. sg. nom. (προφητεύουσα), presupposing women's public prophetic speech in assembly (v. 5)"
          ["prophesy", "speak inspired proclamation", "address the congregation"],
        lex "ἐξουσία" "exousia"
          "fem. sg. acc. (ἐξουσίαν) in v. 10 without any Greek noun for 'symbol'"
          ["authority", "right of agency", "control or emblem of status"] ]
      [ wit "NA28 / P46 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03) / Claromontanus (06)"
          "Quoted from 11:3, 11:5, 11:10-12. All Greek manuscripts read ἐξουσίαν in v. 10 (only scattered Latin and Coptic witnesses gloss it as 'veil')."
          "High textual stability; major lexical debates over κεφαλή, ἐξουσία, and διὰ τοὺς ἀγγέλους" ]
      "Assembly instruction drawing on Genesis 2, custom, and mutual dependence of woman and man"
      "Paul instructs men and women who pray and prophesy aloud in the gathered Corinthian assembly about headship, head covering, and mutual dependence.",

    ntAnchor "SRC.SE8.1COR.14.33B-36" "1 Corinthians" "14:33b-36"
      "Women keeping silent in the assemblies and the sharp questions of verse 36"
      "Ὡς ἐν πάσαις ταῖς ἐκκλησίαις τῶν ἁγίων, αἱ γυναῖκες ἐν ταῖς ἐκκλησίαις σιγάτωσαν· οὐ γὰρ ἐπιτρέπεται αὐταῖς λαλεῖν, ἀλλὰ ὑποτασσέσθωσαν, καθὼς καὶ ὁ νόμος λέγει. εἰ δέ τι μαθεῖν θέλουσιν, ἐν οἴκῳ τοὺς ἰδίους ἄνδρας ἐπερωτάτωσαν· αἰσχρὸν γάρ ἐστιν γυναικὶ λαλεῖν ἐν ἐκκλησίᾳ. ἢ ἀφ᾽ ὑμῶν ὁ λόγος τοῦ θεοῦ ἐξῆλθεν, ἢ εἰς ὑμᾶς μόνους κατήντησεν;"
      "Hōs en pasais tais ekklēsiais tōn hagiōn, hai gynaikes en tais ekklēsiais sigatōsan; ou gar epitrepetai autais lalein, alla hypotassesthōsan, kathōs kai ho nomos legei. ei de ti mathein thelousin, en oikōi tous idious andras eperōtatōsan; aischron gar estin gynaiki lalein en ekklēsiai. ē aph' hymōn ho logos tou theou exēlthen, ē eis hymas monous katēntēsen?"
      [ lex "σιγάω" "sigaō"
          "pres. act. impv. 3rd pl. (σιγάτωσαν), same verb applied to uninterpreted tongue-speakers (14:28) and prophets yielding the floor (14:30)"
          ["be silent", "hold peace", "refrain from speaking"],
        lex "ὑποτάσσω" "hypotassō"
          "pres. mid./pass. impv. 3rd pl. (ὑποτασσέσθωσαν) with no explicit dative object"
          ["be orderly", "submit", "arrange oneself under"],
        lex "ἤ" "ē"
          "disjunctive/rebuttal particle repeated twice in v. 36 (ἢ ... ἢ) with masculine plural μόνους"
          ["or", "what!?", "surely not"] ]
      [ wit "NA28 / P46 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)"
          "Quoted from 14:33b-36. P46 and the Alexandrian uncials place vv. 34-35 after v. 33 (NA28 attaches v. 33b to v. 34, whereas other punctuation attaches v. 33b to v. 33a). Codex Vaticanus (03) bears a marginal bar-umlaut (distigme) at the end of v. 33 marking scribal awareness of textual variation."
          "Alexandrian placement after v. 33, with Vaticanus marginal variant marker",
        wit "Codex Claromontanus (06) / Augiensis (010) / Boernerianus (012) / Old Latin"
          "The Western bilingual tradition (06, 010, 012, Old Latin d, f, g, Ambrosiaster) transposes vv. 34-35 to follow v. 40, creating a major block-transposition crux."
          "Contested verse location between Alexandrian (after v. 33) and Western (after v. 40) witnesses" ]
      "Assembly directive and rhetorical questions within instructions on orderly speech"
      "Paul addresses the Corinthian assembly on orderly speech in tongues and prophecy, following 11:5 where women pray and prophesy in public.",

    -- ==========================================================================
    -- 3. 2 Corinthians (2)
    -- ==========================================================================
    ntAnchor "SRC.SE8.2COR.2.5-11" "2 Corinthians" "2:5-11"
      "Sufficiency of the majority rebuke and forgiving the offender"
      "ἱκανὸν τῷ τοιούτῳ ἡ ἐπιτιμία αὕτη ἡ ὑπὸ τῶν πλειόνων, ὥστε τοὐναντίον μᾶλλον ὑμᾶς χαρίσασθαι καὶ παρακαλέσαι, μή πως τῇ περισσοτέρᾳ λύπῃ καταποθῇ ὁ τοιοῦτος. διὸ παρακαλῶ ὑμᾶς κυρῶσαι εἰς αὐτὸν ἀγάπην … ἵνα μὴ πλεονεκτηθῶμεν ὑπὸ τοῦ Σατανᾶ· οὐ γὰρ αὐτοῦ τὰ νοήματα ἀγνοοῦμεν."
      "hikanon tōi toioutōi hē epitimia hautē hē hypo tōn pleionōn, hōste tounantion mallon hymas charisasthai kai parakalesai, mē pōs tēi perissoterai lypēi katapothēi ho toioutos. dio parakalō hymas kyrōsai eis auton agapēn … hina mē pleonektēthōmen hypo tou Satana; ou gar autou ta noēmata agnooumen."
      [ lex "ἐπιτιμία" "epitimia"
          "fem. sg. nom. (ἐπιτιμία), NT hapax legomenon denoting communal censure"
          ["punishment", "formal censure", "disciplinary penalty"],
        lex "κυρόω" "kyroō"
          "aor. act. inf. (κυρῶσαι), legal verb for ratifying a formal resolution"
          ["ratify", "confirm publicly", "reaffirm by communal act"],
        lex "πλεονεκτέω" "pleonekteō"
          "aor. pass. subj. 1st pl. (πλεονεκτηθῶμεν)"
          ["be outwitted", "be exploited", "be taken advantage of"] ]
      [ wit "NA28 / P46 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)"
          "Quoted from 2:6-8, 2:11. Alexandrinus (02) is extant here (its lacuna begins at 2 Corinthians 4:13) and agrees with P46, 01, and 03 on the restorative directives."
          "High stability across early papyrus and uncial witnesses" ]
      "Letter instruction on ending a communal penalty and restoring an offender"
      "Paul writes to the believers in Corinth, urging them to forgive, console, and confirm love toward a member already censured by the majority.",

    ntAnchor "SRC.SE8.2COR.9.6-15" "2 Corinthians" "9:6-15"
      "Sowing generously, cheerful giving without compulsion, and thanksgiving"
      "ὁ σπείρων φειδομένως φειδομένως καὶ θερίσει, καὶ ὁ σπείρων ἐπ᾽ εὐλογίαις ἐπ᾽ εὐλογίαις καὶ θερίσει. ἕκαστος καθὼς προῄρηται τῇ καρδίᾳ, μὴ ἐκ λύπης ἢ ἐξ ἀνάγκης· ἱλαρὸν γὰρ δότην ἀγαπᾷ ὁ θεός … ἐν παντὶ πλουτιζόμενοι εἰς πᾶσαν ἁπλότητα, ἥτις κατεργάζεται δι᾽ ἡμῶν εὐχαριστίαν τῷ θεῷ … χάρις τῷ θεῷ ἐπὶ τῇ ἀνεκδιηγήτῳ αὐτοῦ δωρεᾷ."
      "ho speirōn pheidomenōs pheidomenōs kai therisei, kai ho speirōn ep' eulogiais ep' eulogiais kai therisei. hekastos kathōs proēirētai tēi kardiai, mē ek lypēs ē ex anankēs; hilaron gar dotēn agapai ho theos … en panti ploutizomenoi eis pasan haplotēta, hētis katergazetai di' hēmōn eucharistian tōi theōi … charis tōi theōi epi tēi anekdiēgētōi autou dōreai."
      [ lex "προαιρέω" "proaireō"
          "perf. mid. ind. 3rd sg. (προῄρηται), NT hapax legomenon denoting settled voluntary choice"
          ["decide freely", "resolve beforehand", "choose deliberately"],
        lex "ἁπλότης" "haplotēs"
          "fem. sg. acc. (ἁπλότητα), goal of enrichment in v. 11"
          ["generosity", "single-minded liberality", "openhandedness"],
        lex "ἀνεκδιήγητος" "anekdiēgētos"
          "fem. sg. dat. (ἀνεκδιηγήτῳ), NT hapax legomenon closing the collection appeal"
          ["indescribable", "beyond full telling", "inexpressible"] ]
      [ wit "NA28 / P46 / Sinaiticus (01) / Vaticanus (03) / Claromontanus (06)"
          "Quoted from 9:6-7, 9:11, 9:15. Alexandrinus (02) is lacunose across 2 Corinthians 4:13-12:6. Early witnesses strongly support perfect προῄρηται in v. 7 against later present προαιρεῖται."
          "High stability across P46 and early uncials" ]
      "Appeal for the Jerusalem relief collection quoting LXX Proverbs 22:8a and Psalm 111:9"
      "Paul urges believers in Corinth and Achaia to prepare their pledged relief gift for the believers in Jerusalem freely rather than from grief or compulsion.",

    -- ==========================================================================
    -- 4. Galatians (2)
    -- ==========================================================================
    ntAnchor "SRC.SE8.GAL.1.6-17" "Galatians" "1:6-17"
      "Desertion to another gospel, curse on alteration, and Paul's call to the nations"
      "Θαυμάζω ὅτι οὕτως ταχέως μετατίθεσθε ἀπὸ τοῦ καλέσαντος ὑμᾶς ἐν χάριτι [Χριστοῦ] εἰς ἕτερον εὐαγγέλιον, ὃ οὐκ ἔστιν ἄλλο … ἀλλὰ καὶ ἐὰν ἡμεῖς ἢ ἄγγελος ἐξ οὐρανοῦ εὐαγγελίζηται [ὑμῖν] παρ᾽ ὃ εὐηγγελισάμεθα ὑμῖν, ἀνάθεμα ἔστω … Ὅτε δὲ εὐδόκησεν [ὁ θεὸς] ὁ ἀφορίσας με ἐκ κοιλίας μητρός μου καὶ καλέσας διὰ τῆς χάριτος αὐτοῦ ἀποκαλύψαι τὸν υἱὸν αὐτοῦ ἐν ἐμοί, ἵνα εὐαγγελίζωμαι αὐτὸν ἐν τοῖς ἔθνεσιν, εὐθέως οὐ προσανεθέμην σαρκὶ καὶ αἵματι … ἀλλὰ ἀπῆλθον εἰς Ἀραβίαν καὶ πάλιν ὑπέστρεψα εἰς Δαμασκόν."
      "Thaumazō hoti houtōs tacheōs metatithesthe apo tou kalesantos hymas en chariti [Christou] eis heteron euangelion, ho ouk estin allo … alla kai ean hēmeis ē angelos ex ouranou euangelizētai [hymin] par' ho euēngelisametha hymin, anathema estō … Hote de eudokēsen [ho theos] ho aphorisas me ek koilias mētros mou kai kalesas dia tēs charitos autou apokalypsai ton huion autou en emoi, hina euangelizōmai auton en tois ethnesin, eutheōs ou prosanethemēn sarki kai haimati … alla apēlthon eis Arabian kai palin hypestrepsa eis Damaskon."
      [ lex "μετατίθημι" "metatithēmi"
          "pres. mid. ind. 2nd pl. (μετατίθεσθε), expressing active desertion in progress"
          ["desert", "transfer allegiance", "turn away quickly"],
        lex "ἀνάθεμα" "anathema"
          "neut. sg. nom. (ἀνάθεμα), covenantal curse formula applied even to Paul or an angel"
          ["accursed", "devoted to divine judgment", "under ban"],
        lex "προσανατίθεμαι" "prosanatithemai"
          "aor. mid. ind. 1st sg. (προσανεθέμην), denying human authorization in v. 16"
          ["consult with", "confer for approval", "lay a matter before"] ]
      [ wit "NA28 / P46 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)"
          "Quoted from 1:6-8, 1:15-17. NA28 brackets [Χριστοῦ] in v. 6 (omitted by P46, 010, 012), [ὑμῖν] in v. 8, and [ὁ θεὸς] in v. 15 (omitted by P46 and 03); none alters the argument's grammar or timeline."
          "High structural stability; minor bracketed expansions in NA28" ]
      "Letter rebuke and first-person account of Paul's call and early travels"
      "Paul writes to gentile assemblies in Galatia who are turning toward teachers requiring circumcision, recounting his own call and journey to Arabia and Damascus.",

    ntAnchor "SRC.SE8.GAL.4.21-31" "Galatians" "4:21-31"
      "Hagar and Sarah, two covenants, and the Genesis 21:10 quotation"
      "ἅτινά ἐστιν ἀλληγορούμενα· αὗται γάρ εἰσιν δύο διαθῆκαι, μία μὲν ἀπὸ ὄρους Σινᾶ εἰς δουλείαν γεννῶσα, ἥτις ἐστὶν Ἁγάρ … συστοιχεῖ δὲ τῇ νῦν Ἰερουσαλήμ, δουλεύει γὰρ μετὰ τῶν τέκνων αὐτῆς. ἡ δὲ ἄνω Ἰερουσαλὴμ ἐλευθέρα ἐστίν, ἥτις ἐστὶν μήτηρ ἡμῶν … ἀλλὰ τί λέγει ἡ γραφή; Ἔκβαλε τὴν παιδίσκην καὶ τὸν υἱὸν αὐτῆς· οὐ γὰρ μὴ κληρονομήσει ὁ υἱὸς τῆς παιδίσκης μετὰ τοῦ υἱοῦ τῆς ἐλευθέρας. διό, ἀδελφοί, οὐκ ἐσμὲν παιδίσκης τέκνα ἀλλὰ τῆς ἐλευθέρας."
      "hatina estin allēgoroumena; hautai gar eisin dyo diathēkai, mia men apo orous Sina eis douleian gennōsa, hētis estin Hagar … systoichei de tēi nyn Ierousalēm, douleuei gar meta tōn teknōn autēs. hē de anō Ierousalēm eleuthera estin, hētis estin mētēr hēmōn … alla ti legei hē graphē? Ekbale tēn paidiskēn kai ton huion autēs; ou gar mē klēronomēsei ho huios tēs paidiskēs meta tou huiou tēs eleutheras. dio, adelphoi, ouk esmen paidiskēs tekna alla tēs eleutheras."
      [ lex "ἀλληγορέω" "allēgoreō"
          "pres. pass. ptcp. neut. pl. nom. (ἀλληγορούμενα), NT hapax legomenon"
          ["speak allegorically", "interpret figuratively", "read typologically"],
        lex "συστοιχέω" "systoicheō"
          "pres. act. ind. 3rd sg. (συστοιχεῖ), NT hapax legomenon from rhetorical/philosophical parallel columns"
          ["correspond to", "stand in the same column with", "align with"],
        lex "παιδίσκη" "paidiskē"
          "fem. sg. acc./gen. (παιδίσκην / παιδίσκης), echoing LXX Genesis 21:10"
          ["enslaved woman", "bondwoman", "female servant"] ]
      [ wit "NA28 / P46 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03) / Claromontanus (06)"
          "Quoted from 4:24-26, 4:30-31. In v. 26 NA28 prints μήτηρ ἡμῶν (P46, 01*, 03, 04*, 06*) over later πάντων ἡμῶν (02, 01^2). In v. 30 NA28 prints future indicative κληρονομήσει (03, 06, 010, 012) while P46, 01, and 02 read subjunctive κληρονομήσῃ."
          "Strong agreement on the allegory and Genesis 21 citation; minor stylistic variants" ]
      "Allegorical reading of Genesis 16 and 21 contrasting two covenants"
      "Paul addresses gentile believers in Galatia who want to be under the Mosaic law, opposing teachers who urge circumcision on them.",

    -- ==========================================================================
    -- 5. Ephesians (2)
    -- ==========================================================================
    ntAnchor "SRC.SE8.EPH.1.3-8.11-14" "Ephesians" "1:3-8, 11-14"
      "Chosen in Christ, marked out for adoption, and sealed with the promised Spirit"
      "καθὼς ἐξελέξατο ἡμᾶς ἐν αὐτῷ πρὸ καταβολῆς κόσμου εἶναι ἡμᾶς ἁγίους καὶ ἀμώμους κατενώπιον αὐτοῦ ἐν ἀγάπῃ, προορίσας ἡμᾶς εἰς υἱοθεσίαν διὰ Ἰησοῦ Χριστοῦ εἰς αὐτόν, κατὰ τὴν εὐδοκίαν τοῦ θελήματος αὐτοῦ … προορισθέντες κατὰ πρόθεσιν τοῦ τὰ πάντα ἐνεργοῦντος κατὰ τὴν βουλὴν τοῦ θελήματος αὐτοῦ … ἐν ᾧ καὶ πιστεύσαντες ἐσφραγίσθητε τῷ πνεύματι τῆς ἐπαγγελίας τῷ ἁγίῳ, ὅ ἐστιν ἀρραβὼν τῆς κληρονομίας ἡμῶν"
      "kathōs exelexato hēmas en autōi pro katabolēs kosmou einai hēmas hagious kai amōmous katenōpion autou en agapēi, proorisas hēmas eis huiothesian dia Iēsou Christou eis auton, kata tēn eudokian tou thelēmatos autou … prooristhentes kata prothesin tou ta panta energountos kata tēn boulēn tou thelēmatos autou … en hōi kai pisteusantes esphragisthēte tōi pneumati tēs epangelias tōi hagiōi, ho estin arrabōn tēs klēronomias hēmōn"
      [ lex "ἐκλέγομαι" "eklegomai"
          "aor. mid. ind. 3rd sg. (ἐξελέξατο), modified immediately by locative/instrumental ἐν αὐτῷ ('in him')"
          ["choose", "elect", "select for vocation"],
        lex "προορίζω" "proorizō"
          "aor. act. ptcp. (προορίσας, v. 5) and aor. pass. ptcp. (προορισθέντες, v. 11)"
          ["mark out beforehand", "predestine", "destine in advance"],
        lex "ἀρραβών" "arrabōn"
          "masc. sg. nom. (ἀρραβών), commercial Semitic loanword for a binding first installment"
          ["down payment", "pledge", "guaranteeing first installment"] ]
      [ wit "NA28 / P46 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)"
          "Quoted from 1:4-5, 1:11, 1:13-14. In v. 4-5 punctuation of ἐν ἀγάπῃ is syntactically open (backward with 'holy and blameless' or forward with 'having predestined'). In v. 14 NA28 prints neuter ὅ (P46, 02, 03) over masculine ὅς (01, 06*)."
          "High stability; circular-letter status reflected by absence of ἐν Ἐφέσῳ in 1:1 in P46, 01*, and 03*" ]
      "Opening blessing prayer praising God in one extended Greek sentence"
      "The letter addresses congregations in Roman Asia (including Ephesus), shifting from first-person plural ('we') to second-person plural ('you also') in verse 13.",

    ntAnchor "SRC.SE8.EPH.4.26-32" "Ephesians" "4:26-32"
      "Limiting anger, working to share with the needy, speech that builds up, and forgiveness"
      "ὀργίζεσθε καὶ μὴ ἁμαρτάνετε· ὁ ἥλιος μὴ ἐπιδυέτω ἐπὶ [τῷ] παροργισμῷ ὑμῶν … ὁ κλέπτων μηκέτι κλεπτέτω, μᾶλλον δὲ κοπιάτω ἐργαζόμενος ταῖς [ἰδίαις] χερσὶν τὸ ἀγαθόν, ἵνα ἔχῃ μεταδιδόναι τῷ χρείαν ἔχοντι. πᾶς λόγος σαπρὸς ἐκ τοῦ στόματος ὑμῶν μὴ ἐκπορευέσθω, ἀλλὰ εἴ τις ἀγαθὸς πρὸς οἰκοδομὴν τῆς χρείας … γίνεσθε [δὲ] εἰς ἀλλήλους χρηστοί, εὔσπλαγχνοι, χαριζόμενοι ἑαυτοῖς καθὼς καὶ ὁ θεὸς ἐν Χριστῷ ἐχαρίσατο ὑμῖν."
      "orgizesthe kai mē hamartanete; ho hēlios mē epiduetō epi [tōi] parorgismōi hymōn … ho kleptōn mēketi kleptetō, mallon de kopiatō ergazomenos tais [idiais] chersin to agathon, hina echēi metadidonai tōi chreian echonti. pas logos sapros ek tou stomatos hymōn mē ekporeuesthō, alla ei tis agathos pros oikodomēn tēs chreias … ginesthe [de] eis allēlous chrēstoi, eusplanchnoi, charizomenoi heautois kathōs kai ho theos en Christōi echarisato hymin."
      [ lex "παροργισμός" "parorgismos"
          "masc. sg. dat. (παροργισμῷ), NT hapax legomenon following the LXX Psalm 4:5 echo in v. 26"
          ["provoked anger", "exasperation", "resentful wrath"],
        lex "μεταδίδωμι" "metadidōmi"
          "pres. act. inf. (μεταδιδόναι), stating the ethical aim of honest work in v. 28"
          ["share with", "impart", "give a share to one in need"],
        lex "εὔσπλαγχνος" "eusplanchnos"
          "masc. pl. nom. (εὔσπλαγχνοι), rare NT adjective paired with χρηστοί and χαριζόμενοι"
          ["tenderhearted", "compassionate", "deeply merciful"] ]
      [ wit "NA28 / P46 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)"
          "Quoted from 4:26, 4:28-29, 4:32. In v. 32 NA28 prints ὑμῖν (01, 02, 06*) over ἡμῖν (P46, 03). Minor bracketed words ([τῷ], [ἰδίαις], [δὲ]) leave the moral imperatives unaffected."
          "High stability across early papyrus and uncial witnesses" ]
      "Paired prohibitions and positive commands for communal conduct"
      "The letter addresses believers from Jewish and gentile backgrounds on anger, honest work, speech, and forgiving one another as God forgave them.",

    -- ==========================================================================
    -- 6. Philippians (2)
    -- ==========================================================================
    ntAnchor "SRC.SE8.PHIL.1.12-20" "Philippians" "1:12-20"
      "Paul's chains advancing the gospel and Christ proclaimed from envy or goodwill"
      "Γινώσκειν δὲ ὑμᾶς βούλομαι, ἀδελφοί, ὅτι τὰ κατ᾽ ἐμὲ μᾶλλον εἰς προκοπὴν τοῦ εὐαγγελίου ἐλήλυθεν … τινὲς μὲν καὶ διὰ φθόνον καὶ ἔριν, τινὲς δὲ καὶ δι᾽ εὐδοκίαν τὸν Χριστὸν κηρύσσουσιν … τί γάρ; πλὴν ὅτι παντὶ τρόπῳ, εἴτε προφάσει εἴτε ἀληθείᾳ, Χριστὸς καταγγέλλεται, καὶ ἐν τούτῳ χαίρω … μεγαλυνθήσεται Χριστὸς ἐν τῷ σώματί μου, εἴτε διὰ ζωῆς εἴτε διὰ θανάτου."
      "Ginōskein de hymas boulomai, adelphoi, hoti ta kat' eme mallon eis prokopēn tou euangeliou elēlythen … tines men kai dia phthonon kai erin, tines de kai di' eudokian ton Christon kēryssousin … ti gar? plēn hoti panti tropōi, eite prophasei eite alētheiai, Christos katangelletai, kai en toutōi chairō … megalynthēsetai Christos en tōi sōmati mou, eite dia zōēs eite dia thanatou."
      [ lex "προκοπή" "prokopē"
          "fem. sg. acc. (προκοπήν), term from Stoic moral progress redeployed for gospel spread"
          ["advance", "progress", "furtherance"],
        lex "πρόφασις" "prophasis"
          "fem. sg. dat. (προφάσει), contrasted with ἀληθείᾳ in v. 18"
          ["pretense", "ulterior motive", "self-serving pretext"],
        lex "μεγαλύνω" "megalynō"
          "fut. pass. ind. 3rd sg. (μεγαλυνθήσεται), divine passive in v. 20"
          ["magnify", "honor publicly", "exalt"] ]
      [ wit "NA28 / P46 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)"
          "Quoted from 1:12, 1:15, 1:18, 1:20. Consistent agreement across P46 and the fourth/fifth-century uncials on the imprisonment report and rejoicing clause."
          "High textual stability" ]
      "Prison letter report on Paul's custody and the spread of the message"
      "Paul writes from custody to the believers in Philippi, reporting how his imprisonment has emboldened others and how rival preachers proclaim Christ from mixed motives.",

    ntAnchor "SRC.SE8.PHIL.2.1-4.12-16" "Philippians" "2:1-4, 12-16"
      "Counting others above oneself and working out salvation as God works within"
      "μηδὲν κατ᾽ ἐριθείαν μηδὲ κατὰ κενοδοξίαν ἀλλὰ τῇ ταπεινοφροσύνῃ ἀλλήλους ἡγούμενοι ὑπερέχοντας ἑαυτῶν, μὴ τὰ ἑαυτῶν ἕκαστος σκοποῦντες ἀλλὰ [καὶ] τὰ ἑτέρων ἕκαστοι … μετὰ φόβου καὶ τρόμου τὴν ἑαυτῶν σωτηρίαν κατεργάζεσθε· θεὸς γάρ ἐστιν ὁ ἐνεργῶν ἐν ὑμῖν καὶ τὸ θέλειν καὶ τὸ ἐνεργεῖν ὑπὲρ τῆς εὐδοκίας … φαίνεσθε ὡς φωστῆρες ἐν κόσμῳ"
      "mēden kat' eritheian mēde kata kenodoxian alla tēi tapeinophrosynēi allēlous hēgoumenoi hyperechontas heautōn, mē ta heautōn hekastos skopountes alla [kai] ta heterōn hekastoi … meta phobou kai tromou tēn heautōn sōtērian katergazesthe; theos gar estin ho energōn en hymin kai to thelein kai to energein hyper tēs eudokias … phainesthe hōs phōstēres en kosmōi"
      [ lex "ταπεινοφροσύνη" "tapeinophrosynē"
          "fem. sg. dat. (ταπεινοφροσύνῃ), rare civic term reclaimed as a core Christian virtue in v. 3"
          ["humility", "lowliness of mind", "refusal of status-boasting"],
        lex "κατεργάζομαι" "katergazomai"
          "pres. mid. impv. 2nd pl. (κατεργάζεσθε), paired immediately with divine ἐνεργῶν in v. 13"
          ["work out", "carry into practice", "bring to full realization"],
        lex "ἐνεργέω" "energeō"
          "pres. act. ptcp. (ἐνεργῶν) and substantival inf. (τὸ ἐνεργεῖν) in v. 13"
          ["work effectively", "energize", "bring about action"] ]
      [ wit "NA28 / P46 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)"
          "Quoted from 2:3-4, 2:12-13, 2:15. Framing the Christ-hymn of 2:5-11, vv. 1-4 and 12-16 are uniformly attested across P46 and the major uncials, with only minor singular/plural variation on ἕκαστος / ἕκαστοι in v. 4."
          "High stability across early witnesses" ]
      "Communal exhortation framing the poem about Christ in Philippians 2:5-11"
      "Paul writes to the assembly in the Roman colony of Philippi, urging unity without rivalry and steady obedience in his absence.",

    -- ==========================================================================
    -- 7. Colossians (2)
    -- ==========================================================================
    ntAnchor "SRC.SE8.COL.3.18-4.1" "Colossians" "3:18-4:1"
      "Household instructions to wives, husbands, fathers, enslaved workers, and masters"
      "Αἱ γυναῖκες, ὑποτάσσεσθε τοῖς ἀνδράσιν, ὡς ἀνῆκεν ἐν κυρίῳ. Οἱ ἄνδρες, ἀγαπᾶτε τὰς γυναῖκας καὶ μὴ πικραίνεσθε πρὸς αὐτάς … Οἱ πατέρες, μὴ ἐρεθίζετε τὰ τέκνα ὑμῶν, ἵνα μὴ ἀθυμῶσιν. Οἱ δοῦλοι, ὑπακούετε κατὰ πάντα τοῖς κατὰ σάρκα κυρίοις … Οἱ κύριοι, τὸ δίκαιον καὶ τὴν ἰσότητα τοῖς δούλοις παρέχεσθε, εἰδότες ὅτι καὶ ὑμεῖς ἔχετε κύριον ἐν οὐρανῷ."
      "Hai gynaikes, hypotassesthe tois andrasin, hōs anēken en kyriōi. Hoi andres, agapate tas gynaikas kai mē pikrainesthe pros autas … Hoi pateres, mē erethizete ta tekna hymōn, hina mē athymōsin. Hoi douloi, hypakouete kata panta tois kata sarka kyriois … Hoi kyrioi, to dikaion kai tēn isotēta tois doulois parechesthe, eidotes hoti kai hymeis echete kyrion en ouranōi."
      [ lex "ὑποτάσσω" "hypotassō"
          "pres. mid./pass. impv. 2nd pl. (ὑποτάσσεσθε), qualified by ὡς ἀνῆκεν ἐν κυρίῳ in 3:18"
          ["submit", "order oneself willingly", "align in household structure"],
        lex "ἰσότης" "isotēs"
          "fem. sg. acc. (ἰσότητα), paired with τὸ δίκαιον in 4:1 commanding slaveholders"
          ["fairness", "equity", "equality"],
        lex "πικραίνω" "pikrainō"
          "pres. pass./mid. impv. 2nd pl. (πικραίνεσθε), prohibiting harshness by husbands in 3:19"
          ["become bitter", "act harshly toward", "treat resentfully"] ]
      [ wit "NA28 / P46 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03) / Claromontanus (06)"
          "Quoted from 3:18-19, 3:21-22, 4:1. In 4:1 NA28 prints singular οὐρανῷ (P46, 01, 02, 03, 04) against plural οὐρανοῖς (06, Majority). All witnesses retain the direct address to enslaved persons and masters."
          "High textual stability across early papyrus and uncial witnesses" ]
      "Paired household instructions addressed to domestic groups under the Lord in heaven"
      "The letter addresses wives, husbands, children, fathers, enslaved persons, and slaveholders gathered in Colossian households.",

    ntAnchor "SRC.SE8.COL.4.2-6" "Colossians" "4:2-6"
      "Steadfast prayer and wise, salt-seasoned speech toward outsiders"
      "Τῇ προσευχῇ προσκαρτερεῖτε, γρηγοροῦντες ἐν αὐτῇ ἐν εὐχαριστίᾳ … Ἐν σοφίᾳ περιπατεῖτε πρὸς τοὺς ἔξω, τὸν καιρὸν ἐξαγοραζόμενοι. ὁ λόγος ὑμῶν πάντοτε ἐν χάριτι, ἅλατι ἠρτυμένος, εἰδέναι πῶς δεῖ ὑμᾶς ἑνὶ ἑκάστῳ ἀποκρίνεσθαι."
      "Tēi proseuchēi proskartereite, grēgorountes en autēi en eucharistiai … En sophiai peripateite pros tous exō, ton kairon exagorazomenoi. ho logos hymōn pantote en chariti, halati ērtymenos, eidenai pōs dei hymas heni hekastōi apokrinesthai."
      [ lex "προσκαρτερέω" "proskartereō"
          "pres. act. impv. 2nd pl. (προσκαρτερεῖτε), governing dative τῇ προσευχῇ"
          ["persist steadfastly in", "devote oneself to", "keep alert in"],
        lex "ἀρτύω" "artyō"
          "perf. pass. ptcp. masc. sg. nom. (ἠρτυμένος), paired with instrumental ἅλατι ('with salt')"
          ["season", "make winsome and discerning", "preserve from insipidity"],
        lex "οἱ ἔξω" "hoi exō"
          "substantival adverbial phrase (τοὺς ἔξω), denoting non-believing neighbors"
          ["outsiders", "those outside the assembly", "civic neighbors"] ]
      [ wit "NA28 / P46 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)"
          "Quoted from 4:2, 4:5-6. Uniformly attested across P46 and the major uncials with no significant textual variants."
          "High textual stability" ]
      "Closing letter instructions on prayer and speaking with outsiders"
      "The letter instructs believers in Colossae on prayer, wise conduct, and how to answer individual outsiders in daily life.",

    -- ==========================================================================
    -- 8. 1 Thessalonians (3)
    -- ==========================================================================
    ntAnchor "SRC.SE8.1THESS.1.2-10" "1 Thessalonians" "1:2-10"
      "Work of faith, labor of love, endurance of hope, and turning from idols"
      "μνημονεύοντες ὑμῶν τοῦ ἔργου τῆς πίστεως καὶ τοῦ κόπου τῆς ἀγάπης καὶ τῆς ὑπομονῆς τῆς ἐλπίδος τοῦ κυρίου ἡμῶν Ἰησοῦ Χριστοῦ … πῶς ἐπεστρέψατε πρὸς τὸν θεὸν ἀπὸ τῶν εἰδώλων δουλεύειν θεῷ ζῶντι καὶ ἀληθινῷ καὶ ἀναμένειν τὸν υἱὸν αὐτοῦ ἐκ τῶν οὐρανῶν, ὃν ἤγειρεν ἐκ [τῶν] νεκρῶν, Ἰησοῦν τὸν ῥυόμενον ἡμᾶς ἐκ τῆς ὀργῆς τῆς ἐρχομένης."
      "mnēmoneuontes hymōn tou ergou tēs pisteōs kai tou kopou tēs agapēs kai tēs hypomonēs tēs elpidos tou kyriou hēmōn Iēsou Christou … pōs epestrepsate pros ton theon apo tōn eidōlōn douleuein theōi zōnti kai alēthinōi kai anamenein ton huion autou ek tōn ouranōn, hon ēgeiren ek [tōn] nekrōn, Iēsoun ton rhyomenon hēmas ek tēs orgēs tēs erchomenēs."
      [ lex "ἐπιστρέφω" "epistrephō"
          "aor. act. ind. 2nd pl. (ἐπεστρέψατε), describing gentile conversion from Greco-Roman cults"
          ["turn around", "convert", "turn toward the living God"],
        lex "ἀναμένω" "anamenō"
          "pres. act. inf. (ἀναμένειν), NT hapax legomenon expressing expectant waiting for the Son"
          ["wait expectantly for", "await patiently", "look for"],
        lex "ῥύομαι" "rhyomai"
          "pres. mid. ptcp. masc. sg. acc. (ῥυόμενον), substantival title for the risen Jesus"
          ["deliver", "rescue", "save from coming judgment"] ]
      [ wit "NA28 / P46 (c. 200 CE) / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)"
          "Quoted from 1:3, 1:9-10. P46 is fragmentary in 1 Thessalonians 1 but preserves 1:9-10; NA28 brackets [τῶν] before νεκρῶν in v. 10 (included by P46, 01, 02, 04; omitted by 03, 06)."
          "High stability across early papyrus and uncial witnesses (letter dated c. 50-51 CE)" ]
      "Opening letter thanksgiving recalling the message first preached in Thessalonica"
      "Paul, Silvanus, and Timothy write to newly converted believers in Thessalonica who turned from idols and face local opposition.",

    ntAnchor "SRC.SE8.1THESS.2.1-12" "1 Thessalonians" "2:1-12"
      "No flattery or greed, gentle care, and working night and day without burdening others"
      "οὔτε γάρ ποτε ἐν λόγῳ κολακείας ἐγενήθημεν, καθὼς οἴδατε, οὔτε ἐν προφάσει πλεονεξίας, θεὸς μάρτυς … ἀλλὰ ἐγενήθημεν νήπιοι ἐν μέσῳ ὑμῶν, ὡς ἐὰν τροφὸς θάλπῃ τὰ ἑαυτῆς τέκνα … νυκτὸς καὶ ἡμέρας ἐργαζόμενοι πρὸς τὸ μὴ ἐπιβαρῆσαί τινα ὑμῶν ἐκηρύξαμεν εἰς ὑμᾶς τὸ εὐαγγέλιον τοῦ θεοῦ."
      "oute gar pote en logōi kolakeias egenēthēmen, kathōs oidate, oute en prophasei pleonexias, theos martys … alla egenēthēmen nēpioi en mesōi hymōn, hōs ean trophos thalpēi ta heautēs tekna … nyktos kai hēmeras ergazomenoi pros to mē epibarēsai tina hymōn ekēryxamen eis hymas to euangelion tou theou."
      [ lex "κολακεία" "kolakeia"
          "fem. sg. gen. (κολακείας), NT hapax legomenon contrasted with candid ministry"
          ["flattery", "manipulative praise", "sycophancy"],
        lex "νήπιος / ἤπιος" "nēpios / ēpios"
          "masc. pl. nom. (νήπιοι NA28 versus variant ἤπιοι) in v. 7"
          ["infants or guileless little ones (νήπιοι)", "gentle or mild (ἤπιοι)"],
        lex "ἐπιβαρέω" "epibareō"
          "aor. act. inf. (ἐπιβαρῆσαι), expressing Paul's refusal to extract financial support"
          ["burden financially", "weigh down", "impose economic cost upon"] ]
      [ wit "NA28 / P65 (3rd c.) / Sinaiticus (01*) / Vaticanus (03) / Claromontanus (06*)"
          "Quoted from 2:5, 2:7, 2:9. Early uncials and P65 attest νήπιοι ('infants', printed by NA28), reflecting either deliberate metaphor of guileless vulnerability or dittography of the final nu in ἐγενήθημεν."
          "Famous single-letter textual crux in v. 7",
        wit "Alexandrinus (02) / Sinaiticus corrector (01^2) / Claromontanus corrector (06^2)"
          "Reads ἤπιοι ('gentle') in v. 7, harmonizing smoothly with the nursing-mother simile (τροφός) in the same sentence."
          "Widely attested smoothing alternative in v. 7" ]
      "First-person reminder of the senders' conduct and manual labor during their founding visit"
      "Paul, Silvanus, and Timothy appeal to what the Thessalonian believers themselves witnessed of their speech, gentle care, and night-and-day manual labor.",

    ntAnchor "SRC.SE8.1THESS.4.9-12.5.12-18" "1 Thessalonians" "4:9-12, 5:12-18"
      "Working with one's own hands, varied communal care, and not repaying evil for evil"
      "αὐτοὶ γὰρ ὑμεῖς θεοδίδακτοί ἐστε εἰς τὸ ἀγαπᾶν ἀλλήλους … φιλοτιμεῖσθαι ἡσυχάζειν καὶ πράσσειν τὰ ἴδια καὶ ἐργάζεσθαι ταῖς [ἰδίαις] χερσὶν ὑμῶν … ἵνα περιπατῆτε εὐσχημόνως πρὸς τοὺς ἔξω καὶ μηδενὸς χρείαν ἔχητε … νουθετεῖτε τοὺς ἀτάκτους, παραμυθεῖσθε τοὺς ὀλιγοψύχους, ἀντέχεσθε τῶν ἀσθενῶν, μακροθυμεῖτε πρὸς πάντας. ὁρᾶτε μή τις κακὸν ἀντὶ κακοῦ τινι ἀποδῷ, ἀλλὰ πάντοτε τὸ ἀγαθὸν διώκετε [καὶ] εἰς ἀλλήλους καὶ εἰς πάντας … ἐν παντὶ εὐχαριστεῖτε."
      "autoi gar hymeis theodidaktoi este eis to agapan allēlous … philotimeisthai hēsychazein kai prassein ta idia kai ergazesthai tais [idiais] chersin hymōn … hina peripatēte euschēmonōs pros tous exō kai mēdenos chreian echēte … noutheteite tous ataktous, paramytheisthe tous oligopsychous, antechesthe tōn asthenōn, makrothymeite pros pantas. horate mē tis kakon anti kakou tini apodōi, alla pantote to agathon diōkete [kai] eis allēlous kai eis pantas … en panti eucharisteite."
      [ lex "θεοδίδακτος" "theodidaktos"
          "masc. pl. nom. (θεοδίδακτοί), NT hapax legomenon in 4:9"
          ["taught by God", "divinely instructed", "inwardly formed in love"],
        lex "ἄτακτος" "ataktos"
          "masc. pl. acc. (ἀτάκτους), NT hapax legomenon adjective in 5:14"
          ["disorderly", "undisciplined", "shirking responsibility"],
        lex "ὀλιγόψυχος" "oligopsychos"
          "masc. pl. acc. (ὀλιγοψύχους), NT hapax legomenon in 5:14"
          ["fainthearted", "discouraged", "anxious in spirit"] ]
      [ wit "NA28 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03) / Claromontanus (06)"
          "Quoted from 4:9, 4:11-12, 5:14-15, 5:18. P46 is lacunose across these verses; the major uncials agree stably aside from bracketed [ἰδίαις] in 4:11 and [καὶ] in 5:15."
          "High textual stability across major uncials" ]
      "Closing letter instructions on daily manual work, varied mutual correction, and non-retaliation"
      "Paul, Silvanus, and Timothy address the whole Thessalonian assembly on manual work, living quietly before outsiders, warning the disorderly, encouraging the fainthearted, helping the weak, and refusing retaliation.",

    -- ==========================================================================
    -- 9. 2 Thessalonians (3)
    -- ==========================================================================
    ntAnchor "SRC.SE8.2THESS.1.3-6" "2 Thessalonians" "1:3-6"
      "Growing faith and love under affliction and God's righteous repayment"
      "Εὐχαριστεῖν ὀφείλομεν τῷ θεῷ πάντοτε περὶ ὑμῶν, ἀδελφοί, καθὼς ἄξιόν ἐστιν, ὅτι ὑπεραυξάνει ἡ πίστις ὑμῶν καὶ πλεονάζει ἡ ἀγάπη ἑνὸς ἑκάστου πάντων ὑμῶν εἰς ἀλλήλους … ἔνδειγμα τῆς δικαίας κρίσεως τοῦ θεοῦ εἰς τὸ καταξιωθῆναι ὑμᾶς τῆς βασιλείας τοῦ θεοῦ, ὑπὲρ ἧς καὶ πάσχετε, εἴπερ δίκαιον παρὰ θεῷ ἀνταποδοῦναι τοῖς θλίβουσιν ὑμᾶς θλῖψιν"
      "Eucharistein opheilomen tōi theōi pantote peri hymōn, adelphoi, kathōs axion estin, hoti hyperauxanei hē pistis hymōn kai pleonazei hē agapē henos hekastou pantōn hymōn eis allēlous … endeigma tēs dikaias kriseōs tou theou eis to kataxiōthēnai hymas tēs basileias tou theou, hyper hēs kai paschete, eiper dikaion para theōi antapodounai tois thlibousin hymas thlipsin"
      [ lex "ὑπεραυξάνω" "hyperauxanō"
          "pres. act. ind. 3rd sg. (ὑπεραυξάνει), NT hapax legomenon in v. 3"
          ["grow exceedingly", "flourish beyond expectation", "increase abundantly"],
        lex "ἔνδειγμα" "endeigma"
          "neut. sg. nom. (ἔνδειγμα), NT hapax legomenon forensic noun in v. 5"
          ["plain indication", "evidence", "sign"],
        lex "ἀνταποδίδωμι" "antapodidōmi"
          "aor. act. inf. (ἀνταποδοῦναι), paired with δίκαιον παρὰ θεῷ in v. 6"
          ["repay in kind", "render just requital", "recompense"] ]
      [ wit "NA28 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03) / Claromontanus (06)"
          "Quoted from 1:3, 1:5-6. P46 and Ephraemi (04) do not contain 2 Thessalonians; the four principal uncials exhibit complete agreement across vv. 3-6."
          "High textual stability" ]
      "Opening letter thanksgiving and promise of divine judgment for afflicted believers"
      "The letter addresses believers in Thessalonica enduring afflictions, assuring them that God considers it right to repay affliction to those afflicting them.",

    ntAnchor "SRC.SE8.2THESS.2.1-12" "2 Thessalonians" "2:1-12"
      "The rebellion, the man of lawlessness, the restrainer, and the working of error"
      "ἐὰν μὴ ἔλθῃ ἡ ἀποστασία πρῶτον καὶ ἀποκαλυφθῇ ὁ ἄνθρωπος τῆς ἀνομίας, ὁ υἱὸς τῆς ἀπωλείας, ὁ ἀντικείμενος καὶ ὑπεραιρόμενος ἐπὶ πάντα λεγόμενον θεὸν ἢ σέβασμα … καὶ νῦν τὸ κατέχον οἴδατε εἰς τὸ ἀποκαλυφθῆναι αὐτὸν ἐν τῷ ἑαυτοῦ καιρῷ … μόνον ὁ κατέχων ἄρτι ἕως ἐκ μέσου γένηται … ἀνθ᾽ ὧν τὴν ἀγάπην τῆς ἀληθείας οὐκ ἐδέξαντο εἰς τὸ σωθῆναι αὐτούς. καὶ διὰ τοῦτο πέμπει αὐτοῖς ὁ θεὸς ἐνέργειαν πλάνης εἰς τὸ πιστεῦσαι αὐτοὺς τῷ ψεύδει"
      "ean mē elthēi hē apostasia prōton kai apokalyphthēi ho anthrōpos tēs anomias, ho huios tēs apōleias, ho antikeimenos kai hyperairomenos epi panta legomenon theon ē sebasma … kai nyn to katechon oidate eis to apokalyphthēnai auton en tōi heautou kairōi … monon ho katechōn arti heōs ek mesou genētai … anth' hōn tēn agapēn tēs alētheias ouk edexanto eis to sōthēnai autous. kai dia touto pempei autois ho theos energeian planēs eis to pisteusai autous tōi pseudei"
      [ lex "ἀνομία" "anomia"
          "fem. sg. gen. (ἀνομίας, NA28) in v. 3, paired with ἀποστασία ('rebellion')"
          ["lawlessness", "rebellious defiance of divine order", "iniquity"],
        lex "κατέχω" "katechō"
          "pres. act. ptcp. neut. sg. (τὸ κατέχον, v. 6) and masc. sg. (ὁ κατέχων, v. 7)"
          ["restrain", "hold back", "keep in check"],
        lex "ἐνέργεια πλάνης" "energeia planēs"
          "fem. sg. acc. + fem. sg. gen. (ἐνέργειαν πλάνης), object of πέμπει ὁ θεός in v. 11"
          ["working of delusion", "active deception", "power of error"] ]
      [ wit "NA28 / Sinaiticus (01) / Vaticanus (03)"
          "Quoted from 2:3-4, 2:6-7, 2:10-12. Both 01 and 03 attest ἀνομίας ('lawlessness') in v. 3, κυρίου ('of the Lord') in v. 2, and present tense πέμπει in v. 11 (all adopted by NA28)."
          "Strong Alexandrian attestation",
        wit "Alexandrinus (02) / Claromontanus (06)"
          "In v. 3 both 02 and 06 read ἁμαρτίας ('of sin') instead of ἀνομίας; later Byzantine witnesses also change v. 11 from present πέμπει to future πέμψει."
          "Secondary lexical and tense variants; core apocalyptic sequence intact" ]
      "Apocalyptic instruction answering reports that the Day of the Lord had already arrived"
      "The senders write to Thessalonian believers shaken by reports or a purported letter asserting that the Day of the Lord is already present.",

    ntAnchor "SRC.SE8.2THESS.3.6-15" "2 Thessalonians" "3:6-15"
      "Keeping away from the disorderly, refusal to work, and warning as a brother"
      "στέλλεσθαι ὑμᾶς ἀπὸ παντὸς ἀδελφοῦ ἀτάκτως περιπατοῦντος καὶ μὴ κατὰ τὴν παράδοσιν ἣν παρελάβοσαν παρ᾽ ἡμῶν … εἴ τις οὐ θέλει ἐργάζεσθαι μηδὲ ἐσθιέτω … Ὑμεῖς δέ, ἀδελφοί, μὴ ἐγκακήσητε καλοποιοῦντες. εἰ δέ τις οὐχ ὑπακούει τῷ λόγῳ ἡμῶν διὰ τῆς ἐπιστολῆς, τοῦτον σημειοῦσθε, μὴ συναναμίγνυσθαι αὐτῷ, ἵνα ἐντραπῇ· καὶ μὴ ὡς ἐχθρὸν ἡγεῖσθε, ἀλλὰ νουθετεῖτε ὡς ἀδελφόν."
      "stellesthai hymas apo pantos adelphou ataktōs peripatountos kai mē kata tēn paradosin hēn parelabosan par' hēmōn … ei tis ou thelei ergazesthai mēde esthietō … Hymeis de, adelphoi, mē enkakēsēte kalopoiountes. ei de tis ouch hypakouei tōi logōi hēmōn dia tēs epistolēs, touton sēmeiousthe, mē synanamignysthai autōi, hina entrapēi; kai mē hōs echthron hēgeisthe, alla noutheteite hōs adelphon."
      [ lex "ἀτάκτως" "ataktōs"
          "adverb (ἀτάκτως), describing disruptive refusal to share communal labor in vv. 6, 11"
          ["disorderly", "out of step", "idly or irresponsibly"],
        lex "θέλω" "thelō"
          "pres. act. ind. 3rd sg. negated (οὐ θέλει), specifying willful refusal rather than inability in v. 10"
          ["be willing", "choose to", "desire"],
        lex "νουθετέω" "noutheteō"
          "pres. act. impv. 2nd pl. (νουθετεῖτε), contrasted with treating someone ὡς ἐχθρόν in v. 15"
          ["admonish", "warn constructively", "counsel as family"] ]
      [ wit "NA28 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03) / Claromontanus (06)"
          "Quoted from 3:6, 3:10, 3:13-15. In v. 6 NA28 prints Hellenistic third-plural aorist παρελάβοσαν (01*, 02, 06*) over classical παρέλαβον (03) and second-plural παρελάβετε (01^2)."
          "High stability on vv. 10 and 13-15; minor verbal ending variation in v. 6" ]
      "Letter command citing the senders' own labor, a work maxim, and limits on communal withdrawal"
      "The senders instruct the Thessalonian assembly how to handle members who walk disorderly and are unwilling to work, while still admonishing them as family.",

    -- ==========================================================================
    -- 10. 1 Timothy (3)
    -- ==========================================================================
    ntAnchor "SRC.SE8.1TIM.2.8-15" "1 Timothy" "2:8-15"
      "Men praying without anger, women learning in quietness, authentein, and childbearing"
      "Βούλομαι οὖν προσεύχεσθαι τοὺς ἄνδρας ἐν παντὶ τόπῳ ἐπαίροντας ὁσίους χεῖρας χωρὶς ὀργῆς καὶ διαλογισμοῦ … γυνὴ ἐν ἡσυχίᾳ μανθανέτω ἐν πάσῃ ὑποταγῇ· διδάσκειν δὲ γυναικὶ οὐκ ἐπιτρέπω οὐδὲ αὐθεντεῖν ἀνδρός, ἀλλ᾽ εἶναι ἐν ἡσυχίᾳ. Ἀδὰμ γὰρ πρῶτος ἐπλάσθη, εἶτα Εὕα. καὶ Ἀδὰμ οὐκ ἠπατήθη, ἡ δὲ γυνὴ ἐξαπατηθεῖσα ἐν παραβάσει γέγονεν· σωθήσεται δὲ διὰ τῆς τεκνογονίας, ἐὰν μείνωσιν ἐν πίστει καὶ ἀγάπῃ καὶ ἁγιασμῷ μετὰ σωφροσύνης."
      "Boulomai oun proseuchesthai tous andras en panti topōi epairontas hosious cheiras chōris orgēs kai dialogismou … gynē en hēsychiai manthanetō en pasēi hypotagēi; didaskein de gynaiki ouk epitrepō oude authentein andros, all' einai en hēsychiai. Adam gar prōtos eplasthē, eita Heua. kai Adam ouk ēpatēthē, hē de gynē exapatētheisa en parabasei gegonen; sōthēsetai de dia tēs teknogonias, ean meinōsin en pistei kai agapēi kai hagiasmōi meta sōphrosynēs."
      [ lex "αὐθεντέω" "authenteō"
          "pres. act. inf. (αὐθεντεῖν), NT hapax legomenon governing genitive ἀνδρός in v. 12"
          ["exercise authority over", "domineer or act unilaterally over", "assume authority over"],
        lex "μανθάνω" "manthanō"
          "pres. act. impv. 3rd sg. (μανθανέτω), affirming women's instruction in v. 11 alongside ἐν ἡσυχίᾳ"
          ["learn", "receive instruction", "study as a disciple"],
        lex "τεκνογονία" "teknogonia"
          "fem. sg. gen. (τεκνογονίας), NT hapax legomenon governed by διὰ τῆς in v. 15"
          ["childbearing", "giving birth to children", "the Birth of the promised child"] ]
      [ wit "NA28 / Sinaiticus (01) / Alexandrinus (02) / Ephraemi (04) / Claromontanus (06)"
          "Quoted from 2:8, 2:11-15. Codex Vaticanus (03) and P46 do not contain the Pastoral Epistles. All four primary uncials stably attest vv. 11-15, including compound ἐξαπατηθεῖσα in v. 14 (01, 02, 04, 06* against simplex ἀπατηθεῖσα in later witnesses) and the number shift from singular σωθήσεται to plural μείνωσιν in v. 15."
          "High textual stability; lexical and syntactic debate centers on αὐθεντεῖν (v. 12) and τεκνογονίας / number shift (v. 15)" ]
      "Assembly instructions on prayer and teaching citing Genesis 2-3"
      "Paul writes to Timothy in Ephesus regarding public prayer, learning, teaching, and order in the assembly.",

    ntAnchor "SRC.SE8.1TIM.6.1-2" "1 Timothy" "6:1-2"
      "Enslaved believers under a yoke and service toward believing masters"
      "Ὅσοι εἰσὶν ὑπὸ ζυγὸν δοῦλοι, τοὺς ἰδίους δεσπότας πάσης τιμῆς ἀξίους ἡγείσθωσαν, ἵνα μὴ τὸ ὄνομα τοῦ θεοῦ καὶ ἡ διδασκαλία βλασφημῆται. οἱ δὲ πιστοὺς ἔχοντες δεσπότας μὴ καταφρονείτωσαν, ὅτι ἀδελφοί εἰσιν, ἀλλὰ μᾶλλον δουλευέτωσαν, ὅτι πιστοί εἰσιν καὶ ἀγαπητοὶ οἱ τῆς εὐεργεσίας ἀντιλαμβανόμενοι."
      "Hosoi eisin hypo zygon douloi, tous idious despotas pasēs timēs axious hēgeisthōsan, hina mē to onoma tou theou kai hē didaskalia blasphēmētai. hoi de pistous echontes despotas mē kataphroneitōsan, hoti adelphoi eisin, alla mallon douleuetōsan, hoti pistoi eisin kai agapētoi hoi tēs euergesias antilambanomenoi."
      [ lex "δεσπότης" "despotēs"
          "masc. pl. acc. (δεσπότας), legal term for slave owners paired with ἀδελφοί ('brothers') in v. 2"
          ["master", "slaveholder", "household owner"],
        lex "καταφρονέω" "kataphroneō"
          "pres. act. impv. 3rd pl. negated (μὴ καταφρονείτωσαν) in v. 2"
          ["disrespect", "look down on", "treat lightly"],
        lex "ἀντιλαμβάνομαι" "antilambanomai"
          "pres. mid. ptcp. masc. pl. nom. (ἀντιλαμβανόμενοι), governing genitive τῆς εὐεργεσίας"
          ["benefit from", "partake of good service", "devote oneself to benefaction"] ]
      [ wit "NA28 / Sinaiticus (01) / Alexandrinus (02) / Claromontanus (06)"
          "Quoted from 6:1-2. Vaticanus (03) lacks the Pastoral Epistles and Ephraemi (04) is lacunose in 1 Timothy 6. Sinaiticus, Alexandrinus, and Claromontanus agree closely across both verses."
          "High textual stability; grammatical subject ambiguity in the final clause of v. 2" ]
      "Letter instructions concerning enslaved believers serving unbelieving and believing masters"
      "Paul instructs Timothy on what to teach enslaved believers in Ephesus regarding both non-believing and believing masters.",

    ntAnchor "SRC.SE8.1TIM.6.6-19" "1 Timothy" "6:6-19"
      "Godliness with contentment, love of money, and charging the rich to share"
      "ἔστιν δὲ πορισμὸς μέγας ἡ εὐσέβεια μετὰ αὐταρκείας … ῥίζα γὰρ πάντων τῶν κακῶν ἐστιν ἡ φιλαργυρία, ἧς τινες ὀρεγόμενοι ἀπεπλανήθησαν ἀπὸ τῆς πίστεως … Τοῖς πλουσίοις ἐν τῷ νῦν αἰῶνι παράγγελλε μὴ ὑψηλοφρονεῖν μηδὲ ἠλπικέναι ἐπὶ πλούτου ἀδηλότητι ἀλλ᾽ ἐπὶ θεῷ τῷ παρέχοντι ἡμῖν πάντα πλουσίως εἰς ἀπόλαυσιν, ἀγαθοεργεῖν, πλουτεῖν ἐν ἔργοις καλοῖς, εὐμεταδότους εἶναι, κοινωνικούς"
      "estin de porismos megas hē eusebeia meta autarkeias … rhiza gar pantōn tōn kakōn estin hē philargyria, hēs tines oregomenoi apeplanēthēsan apo tēs pisteōs … Tois plousiois en tōi nyn aiōni parangelle mē hypsēlophronein mēde ēlpikenai epi ploutou adēlotēti all' epi theōi tōi parechonti hēmin panta plousiōs eis apolausin, agathoergein, ploutein en ergois kalois, eumetadotous einai, koinōnikous"
      [ lex "αὐτάρκεια" "autarkeia"
          "fem. sg. gen. (αὐταρκείας), Stoic sufficiency term recast around godliness in v. 6"
          ["contentment", "sufficiency", "freedom from acquisitive anxiety"],
        lex "φιλαργυρία" "philargyria"
          "fem. sg. nom. (φιλαργυρία), NT hapax legomenon with anarthrous predicate ῥίζα in v. 10"
          ["love of money", "greed", "avarice"],
        lex "εὐμετάδοτος" "eumetadotos"
          "masc. pl. acc. (εὐμεταδότους), NT hapax legomenon paired with κοινωνικούς in v. 18"
          ["generous", "ready to share", "openhanded"] ]
      [ wit "NA28 / Sinaiticus (01) / Alexandrinus (02) / Claromontanus (06)"
          "Quoted from 6:6, 6:10, 6:17-18. Early uncials agree stably; in v. 17 NA28 prints bare ἐπὶ θεῷ (01*, 02, 06*) without the later expansion τῷ ζῶντι."
          "High textual stability" ]
      "Warning against greed for gain and direct instructions to wealthy members"
      "Paul writes to Timothy in Ephesus, contrasting contentment with love of money and telling him what to command the rich in the assembly.",

    -- ==========================================================================
    -- 11. 2 Timothy (3)
    -- ==========================================================================
    ntAnchor "SRC.SE8.2TIM.1.6-14" "2 Timothy" "1:6-14"
      "Rekindling the gift, a spirit of power, love, and restraint, and guarding the deposit"
      "ἀναμιμνῄσκω σε ἀναζωπυρεῖν τὸ χάρισμα τοῦ θεοῦ, ὅ ἐστιν ἐν σοὶ διὰ τῆς ἐπιθέσεως τῶν χειρῶν μου. οὐ γὰρ ἔδωκεν ἡμῖν ὁ θεὸς πνεῦμα δειλίας ἀλλὰ δυνάμεως καὶ ἀγάπης καὶ σωφρονισμοῦ … καταργήσαντος μὲν τὸν θάνατον φωτίσαντος δὲ ζωὴν καὶ ἀφθαρσίαν διὰ τοῦ εὐαγγελίου … τὴν καλὴν παραθήκην φύλαξον διὰ πνεύματος ἁγίου τοῦ ἐνοικοῦντος ἐν ἡμῖν."
      "anamimnēiskō se anazōpyrein to charisma tou theou, ho estin en soi dia tēs epitheseōs tōn cheirōn mou. ou gar edōken hēmin ho theos pneuma deilias alla dynameōs kai agapēs kai sōphronismou … katargēsantos men ton thanaton phōtisantos de zōēn kai aphtharsian dia tou euangeliou … tēn kalēn parathēkēn phylaxon dia pneumatos hagiou tou enoikountos en hēmin."
      [ lex "δειλία" "deilia"
          "fem. sg. gen. (δειλίας), NT hapax legomenon contrasted with the Spirit's gifts in v. 7"
          ["cowardice", "timidity", "shrinking fear"],
        lex "σωφρονισμός" "sōphronismos"
          "masc. sg. gen. (σωφρονισμοῦ), NT hapax legomenon paired with power and love in v. 7"
          ["self-discipline", "sound judgment", "sober restraint"],
        lex "παραθήκη" "parathēkē"
          "fem. sg. acc. (παραθήκην), legal trust-deposit term in vv. 12, 14"
          ["entrusted deposit", "trust committed for safekeeping", "apostolic charge"] ]
      [ wit "NA28 / Sinaiticus (01) / Alexandrinus (02) / Claromontanus (06)"
          "Quoted from 1:6-7, 1:10, 1:14. Early uncials support shorter παραθήκην in v. 14 against later Byzantine παρακαταθήκην (Vaticanus 03 lacks 2 Timothy)."
          "High textual stability" ]
      "Prison letter urging courage, recalling Christ's abolition of death, and guarding the entrusted message"
      "Writing as a prisoner, Paul urges Timothy not to be ashamed of the testimony or of Paul in chains, and to guard the good deposit through the Spirit.",

    ntAnchor "SRC.SE8.2TIM.2.11-19" "2 Timothy" "2:11-19"
      "Trustworthy saying on dying, enduring, denying, and faithfulness, and cutting the word straight"
      "Πιστὸς ὁ λόγος· εἰ γὰρ συναπεθάνομεν, καὶ συζήσομεν· εἰ ὑπομένομεν, καὶ συμβασιλεύσομεν· εἰ ἀρνησόμεθα, κἀκεῖνος ἀρνήσεται ἡμᾶς· εἰ ἀπιστοῦμεν, ἐκεῖνος πιστὸς μένει, ἀρνήσασθαι γὰρ ἑαυτὸν οὐ δύναται … σπούδασον σεαυτὸν δόκιμον παραστῆσαι τῷ θεῷ, ἐργάτην ἀνεπαίσχυντον, ὀρθοτομοῦντα τὸν λόγον τῆς ἀληθείας."
      "Pistos ho logos; ei gar synapethanomen, kai syzēsomen; ei hypomenomen, kai symbasileusomen; ei arnēsometha, kakeinos arnēsetai hēmas; ei apistoumen, ekeinos pistos menei, arnēsasthai gar heauton ou dynatai … spoudason seauton dokimon parastēsai tōi theōi, ergatēn anepaischynton, orthotomounta ton logon tēs alētheias."
      [ lex "ἀπιστέω" "apisteō"
          "pres. act. ind. 1st pl. (ἀπιστοῦμεν) in v. 13, contrasted with future ἀρνησόμεθα in v. 12"
          ["be unfaithful", "falter in trust", "disbelieve"],
        lex "ὀρθοτομέω" "orthotomeō"
          "pres. act. ptcp. masc. sg. acc. (ὀρθοτομοῦντα), NT hapax legomenon echoing LXX Proverbs 3:6 and 11:5"
          ["cut straight", "handle rightly", "expound accurately"],
        lex "ἀνεπαίσχυντος" "anepaischyntos"
          "masc. sg. acc. (ἀνεπαίσχυντον), NT hapax legomenon in v. 15"
          ["having no cause for shame", "unashamed", "irreproachable"] ]
      [ wit "NA28 / Sinaiticus (01) / Alexandrinus (02) / Ephraemi (04) / Claromontanus (06)"
          "Quoted from 2:11-13, 2:15. Early uncials attest future ἀρνησόμεθα in v. 12 (NA28) over later present ἀρνούμεθα, and omit γάρ in some manuscripts at v. 13 while preserving the causal clause."
          "High stability across the early uncials" ]
      "Four-line conditional saying followed by instructions on handling the word of truth"
      "Paul writes to Timothy, quoting a conditional saying on endurance and denial and urging him to avoid word-battles and cut straight the word of truth.",

    ntAnchor "SRC.SE8.2TIM.4.1-8" "2 Timothy" "4:1-8"
      "Charge to proclaim the word with patience and Paul already poured out as a libation"
      "κήρυξον τὸν λόγον, ἐπίστηθι εὐκαίρως ἀκαίρως, ἔλεγξον, ἐπιτίμησον, παρακάλεσον, ἐν πάσῃ μακροθυμίᾳ καὶ διδαχῇ. ἔσται γὰρ καιρὸς ὅτε τῆς ὑγιαινούσης διδασκαλίας οὐκ ἀνέξονται ἀλλὰ κατὰ τὰς ἰδίας ἐπιθυμίας ἑαυτοῖς ἐπισωρεύσουσιν διδασκάλους κνηθόμενοι τὴν ἀκοήν … Ἐγὼ γὰρ ἤδη σπένδομαι, καὶ ὁ καιρὸς τῆς ἀναλύσεώς μου ἐφέστηκεν. τὸν καλὸν ἀγῶνα ἠγώνισμαι, τὸν δρόμον τετέλεκα, τὴν πίστιν τετήρηκα"
      "kēryxon ton logon, epistēthi eukairōs akairōs, elenxon, epitimēson, parakaleson, en pasēi makrothymiai kai didachēi. estai gar kairos hote tēs hygiainousēs didaskalias ouk anexontai alla kata tas idias epithymias heautois episōreusousin didaskalous knēthomenoi tēn akoēn … Egō gar ēdē spendomai, kai ho kairos tēs analyseōs mou ephestēken. ton kalon agōna ēgōnismai, ton dromon teteleka, tēn pistin tetērēka"
      [ lex "μακροθυμία" "makrothymia"
          "fem. sg. dat. (μακροθυμίᾳ), qualifying every imperative of correction in v. 2"
          ["patience", "long-suffering restraint", "steadfast forbearance"],
        lex "σπένδομαι" "spendomai"
          "pres. pass. ind. 1st sg. (σπένδομαι), cultic libation metaphor in v. 6"
          ["be poured out as a drink offering", "offer one's life as a libation"],
        lex "ἀνάλυσις" "analysis"
          "fem. sg. gen. (ἀναλύσεως), NT hapax legomenon nautical/encampment metaphor for death in v. 6"
          ["departure", "unmooring a ship", "striking camp"] ]
      [ wit "NA28 / Sinaiticus (01) / Alexandrinus (02) / Claromontanus (06)"
          "Quoted from 4:2-3, 4:6-7. All major extant uncials attest the five-imperative charge, the patience qualifier, and the libation farewell."
          "High textual stability" ]
      "Solemn charge to proclaim and correct, followed by a farewell review of Paul's course"
      "Anticipating imminent death, Paul charges Timothy to proclaim, reprove, rebuke, and exhort with complete patience even when hearers seek teachers for their own desires.",

    -- ==========================================================================
    -- 12. Titus (3)
    -- ==========================================================================
    ntAnchor "SRC.SE8.TITUS.1.5-16" "Titus" "1:5-16"
      "Qualifications for elder-overseers and the Cretan poet quotation"
      "δεῖ γὰρ τὸν ἐπίσκοπον ἀνέγκλητον εἶναι ὡς θεοῦ οἰκονόμον, μὴ αὐθάδη, μὴ ὀργίλον, μὴ πάροινον, μὴ πλήκτην, μὴ αἰσχροκερδῆ … ἀντεχόμενον τοῦ κατὰ τὴν διδαχὴν πιστοῦ λόγου … εἶπέν τις ἐξ αὐτῶν, ἴδιος αὐτῶν προφήτης· Κρῆτες ἀεὶ ψεῦσται, κακὰ θηρία, γαστέρες ἀργαί. ἡ μαρτυρία αὕτη ἐστὶν ἀληθής. δι᾽ ἣν αἰτίαν ἔλεγχε αὐτοὺς ἀποτόμως, ἵνα ὑγιαίνωσιν ἐν τῇ πίστει … πάντα καθαρὰ τοῖς καθαροῖς"
      "dei gar ton episkopon anenklēton einai hōs theou oikonomon, mē authadē, mē orgilon, mē paroinon, mē plēktēn, mē aischrokerdē … antechomenon tou kata tēn didachēn pistou logou … eipen tis ex autōn, idios autōn prophētēs; Krētes aei pseustai, kaka thēria, gasteres argai. hē martyria hautē estin alēthēs. di' hēn aitian elenche autous apotomōs, hina hygiainōsin en tēi pistei … panta kathara tois katharois"
      [ lex "ἐπίσκοπος" "episkopos"
          "masc. sg. acc. (ἐπίσκοπον), interchangeable here with πρεσβυτέρους in v. 5"
          ["overseer", "steward of the household", "elder-supervisor"],
        lex "πλήκτης" "plēktēs"
          "masc. sg. acc. negated (μὴ πλήκτην), disqualifying violent behavior in v. 7"
          ["violent person", "striker", "bully"],
        lex "ἀποτόμως" "apotomōs"
          "adverb (ἀποτόμως), paired with restorative purpose clause ἵνα ὑγιαίνωσιν in v. 13"
          ["sharply", "severely", "decisively"] ]
      [ wit "NA28 / P32 (c. 200 CE)"
          "Quoted from 1:7, 1:9, 1:12-13, 1:15. P32 (P.Ryl. 5), the earliest surviving papyrus of Titus, preserves 1:11-15 including the hexameter attributed to Epimenides of Knossos and the anarthrous maxim πάντα καθαρὰ τοῖς καθαροῖς."
          "Early third-century papyrus attestation for the Epimenides crux",
        wit "Sinaiticus (01) / Alexandrinus (02) / Claromontanus (06)"
          "Uncial witnesses confirm vv. 5-16 continuously (Vaticanus 03 lacks Titus); 01*, 02, 04, 06*, and P32 omit μέν in v. 15 (adopted by NA28)."
          "High textual stability across P32 and early uncials" ]
      "Instructions for appointing elders and rebuking opponents, quoting a Cretan hexameter"
      "Paul instructs Titus in Crete to appoint blameless elder-overseers in each city and to rebuke rebellious teachers who are upsetting whole households.",

    ntAnchor "SRC.SE8.TITUS.2.1-10" "Titus" "2:1-10"
      "Instructions for younger women and enslaved believers so the teaching is not reviled"
      "ἵνα σωφρονίζωσιν τὰς νέας φιλάνδρους εἶναι, φιλοτέκνους, σώφρονας, ἁγνάς, οἰκουργούς, ἀγαθάς, ὑποτασσομένας τοῖς ἰδίοις ἀνδράσιν, ἵνα μὴ ὁ λόγος τοῦ θεοῦ βλασφημῆται … δούλους ἰδίοις δεσπόταις ὑποτάσσεσθαι ἐν πᾶσιν, εὐαρέστους εἶναι, μὴ ἀντιλέγοντας, μὴ νοσφιζομένους, ἀλλὰ πᾶσαν πίστιν ἐνδεικνυμένους ἀγαθήν, ἵνα τὴν διδασκαλίαν τὴν τοῦ σωτῆρος ἡμῶν θεοῦ κοσμῶσιν ἐν πᾶσιν."
      "hina sōphronizōsin tas neas philandrous einai, philoteknous, sōphronas, hagnas, oikourgous, agathas, hypotassomenas tois idiois andrasin, hina mē ho logos tou theou blasphēmētai … doulous idiois despotais hypotassesthai en pasin, euarestous einai, mē antilegontas, mē nosphizomenous, alla pasan pistin endeiknymenous agathēn, hina tēn didaskalian tēn tou sōtēros hēmōn theou kosmōsin en pasin."
      [ lex "οἰκουργός" "oikourgos"
          "fem. pl. acc. (οἰκουργούς, NA28), NT hapax legomenon in v. 5"
          ["working at home", "managing household affairs", "domestic worker"],
        lex "νοσφίζομαι" "nosphizomai"
          "pres. mid. ptcp. masc. pl. acc. (νοσφιζομένους) in v. 10"
          ["pilfer", "embezzle", "keep back for oneself"],
        lex "κοσμέω" "kosmeō"
          "pres. act. subj. 3rd pl. (κοσμῶσιν), framing enslaved believers' conduct as adorning God's teaching in v. 10"
          ["adorn", "make attractive", "commend publicly"] ]
      [ wit "NA28 / P32 (c. 200 CE)"
          "Quoted from 2:4-5, 2:9-10. P32 preserves 2:3-8 alongside Sinaiticus (01), Alexandrinus (02), and Claromontanus (06)."
          "Early papyrus attestation for vv. 4-5",
        wit "Sinaiticus (01) / Alexandrinus (02) / Claromontanus (06)"
          "In v. 5 the first hands of 01*, 02, 04*, and 06* read οἰκουργούς ('working at home', printed by NA28), while later correctors (01^2, 06^2, Majority) alter it to οἰκουρούς ('guarding/keeping the home')."
          "Single-letter lexical variant in v. 5; household subordination wording stable across witnesses" ]
      "Household instructions arranged by age, sex, and slave status"
      "Paul tells Titus what to teach older and younger women and enslaved believers in Crete so that outsiders will not revile God's word or teaching.",

    ntAnchor "SRC.SE8.TITUS.3.1-8" "Titus" "3:1-8"
      "Gentleness toward all people, mercy in washing and Spirit renewal, and devotion to good works"
      "Ὑπομίμνῃσκε αὐτοὺς ἀρχαῖς ἐξουσίαις ὑποτάσσεσθαι, πειθαρχεῖν, πρὸς πᾶν ἔργον ἀγαθὸν ἑτοίμους εἶναι, μηδένα βλασφημεῖν, ἀμάχους εἶναι, ἐπιεικεῖς, πᾶσαν ἐνδεικνυμένους πραΰτητα πρὸς πάντας ἀνθρώπους … ὅτε δὲ ἡ χρηστότης καὶ ἡ φιλανθρωπία ἐπεφάνη τοῦ σωτῆρος ἡμῶν θεοῦ, οὐκ ἐξ ἔργων τῶν ἐν δικαιοσύνῃ ἃ ἐποιήσαμεν ἡμεῖς ἀλλὰ κατὰ τὸ αὐτοῦ ἔλεος ἔσωσεν ἡμᾶς διὰ λουτροῦ παλιγγενεσίας καὶ ἀνακαινώσεως πνεύματος ἁγίου … ἵνα φροντίζωσιν καλῶν ἔργων προΐστασθαι οἱ πεπιστευκότες θεῷ."
      "Hypomimnēiske autous archais exousiais hypotassesthai, peitharchein, pros pan ergon agathon hetoimous einai, mēdena blasphēmein, amachous einai, epieikeis, pasan endeiknymenous praytēta pros pantas anthrōpous … hote de hē chrēstotēs kai hē philanthrōpia epephanē tou sōtēros hēmōn theou, ouk ex ergōn tōn en dikaiosynēi ha epoiēsamen hēmeis alla kata to autou eleos esōsen hēmas dia loutrou palingenesias kai anakainōseōs pneumatos hagiou … hina phrontizōsin kalōn ergōn proistasthai hoi pepisteukotes theōi."
      [ lex "φιλανθρωπία" "philanthrōpia"
          "fem. sg. nom. (φιλανθρωπία), Greco-Roman civic virtue attributed to God in v. 4"
          ["love for humanity", "divine kindness", "benevolence"],
        lex "παλιγγενεσία" "palingenesia"
          "fem. sg. gen. (παλιγγενεσίας), paired with λουτροῦ ('washing') and ἀνακαινώσεως ('renewal') in v. 5"
          ["rebirth", "regeneration", "new beginning"],
        lex "προΐστημι" "proistēmi"
          "pres. mid. inf. (προΐστασθαι), governing genitive καλῶν ἔργων in v. 8"
          ["devote oneself to", "take the lead in", "practice diligently"] ]
      [ wit "NA28 / Sinaiticus (01) / Alexandrinus (02) / Claromontanus (06)"
          "Quoted from 3:1-2, 3:4-5, 3:8. Early uncials agree cleanly on the gentleness imperatives and statement of rescue by mercy (Vaticanus 03 lacks Titus)."
          "High textual stability" ]
      "Public-conduct instructions grounded in a statement of rescue by mercy and renewal"
      "Paul tells Titus to remind believers in Crete to obey rulers, avoid quarreling, show gentleness to all people, and devote themselves to good works because they themselves were rescued by mercy.",

    -- ==========================================================================
    -- 13. Philemon (2)
    -- ==========================================================================
    ntAnchor "SRC.SE8.PHLM.1-7" "Philemon" "1-7"
      "Address to Philemon, Apphia, Archippus, and the house assembly, with thanksgiving"
      "Παῦλος δέσμιος Χριστοῦ Ἰησοῦ καὶ Τιμόθεος ὁ ἀδελφὸς Φιλήμονι τῷ ἀγαπητῷ καὶ συνεργῷ ἡμῶν καὶ Ἀπφίᾳ τῇ ἀδελφῇ καὶ Ἀρχίππῳ τῷ συστρατιώτῃ ἡμῶν καὶ τῇ κατ᾽ οἶκόν σου ἐκκλησίᾳ … ὅπως ἡ κοινωνία τῆς πίστεώς σου ἐνεργὴς γένηται ἐν ἐπιγνώσει παντὸς ἀγαθοῦ τοῦ ἐν ἡμῖν εἰς Χριστόν … τὰ σπλάγχνα τῶν ἁγίων ἀναπέπαυται διὰ σοῦ, ἀδελφέ."
      "Paulos desmios Christou Iēsou kai Timotheos ho adelphos Philēmoni tōi agapētōi kai synergōi hēmōn kai Apphiai tēi adelphēi kai Archippōi tōi systratiōtēi hēmōn kai tēi kat' oikon sou ekklēsiai … hopōs hē koinōnia tēs pisteōs sou energēs genētai en epignōsei pantos agathou tou en hēmin eis Christon … ta splanchna tōn hagiōn anapepautai dia sou, adelphe."
      [ lex "κοινωνία" "koinōnia"
          "fem. sg. nom. (κοινωνία), modified by τῆς πίστεώς σου in v. 6"
          ["sharing", "partnership", "active fellowship"],
        lex "συστρατιώτης" "systratiōtēs"
          "masc. sg. dat. (συστρατιώτῃ), rare Pauline co-worker title applied to Archippus alongside Apphia in v. 2"
          ["fellow soldier", "comrade in struggle", "co-laborer"],
        lex "σπλάγχνα" "splanchna"
          "neut. pl. nom. (σπλάγχνα), recurring emotional anchor in Philemon (vv. 7, 12, 20)"
          ["hearts", "deepest affections", "inmost being"] ]
      [ wit "NA28 / Sinaiticus (01) / Alexandrinus (02) / Claromontanus (06)"
          "Quoted from vv. 1-2, 6-7. Vaticanus (03) lacks Philemon. Early uncials support Ἀπφίᾳ τῇ ἀδελφῇ in v. 2 (against later τῇ ἀγαπητῇ) and ἐν ἡμῖν in v. 6 (01, 06* against 02, 04 ἐν ὑμῖν)."
          "High stability on the public house-church salutation" ]
      "Letter greeting and thanksgiving addressed to named individuals and a house assembly"
      "Paul and Timothy write from custody to Philemon, Apphia the sister, Archippus, and the assembly meeting in Philemon's house.",

    ntAnchor "SRC.SE8.PHLM.22-25" "Philemon" "22-25"
      "Request for a guest room, coworker greetings, and closing grace"
      "ἅμα δὲ καὶ ἑτοίμαζέ μοι ξενίαν· ἐλπίζω γὰρ ὅτι διὰ τῶν προσευχῶν ὑμῶν χαρισθήσομαι ὑμῖν. Ἀσπάζεταί σε Ἐπαφρᾶς ὁ συναιχμάλωτός μου ἐν Χριστῷ Ἰησοῦ, Μᾶρκος, Ἀρίσταρχος, Δημᾶς, Λουκᾶς, οἱ συνεργοί μου. Ἡ χάρις τοῦ κυρίου Ἰησοῦ Χριστοῦ μετὰ τοῦ πνεύματος ὑμῶν."
      "hama de kai hetoimaze moi xenian; elpizō gar hoti dia tōn proseuchōn hymōn charisthēsomai hymin. Aspazetai se Epaphras ho synaichmalōtos mou en Christōi Iēsou, Markos, Aristarchos, Dēmas, Loukas, hoi synergoi mou. Hē charis tou kyriou Iēsou Christou meta tou pneumatos hymōn."
      [ lex "ξενία" "xenia"
          "fem. sg. acc. (ξενίαν), requesting hospitality in v. 22 right after the appeal for Onesimus"
          ["guest room", "lodging", "hospitality"],
        lex "χαρίζομαι" "charizomai"
          "fut. pass. ind. 1st sg. (χαρισθήσομαι), divine passive in v. 22"
          ["be graciously restored", "be granted as a favor", "be given back"],
        lex "συναιχμάλωτος" "synaichmalōtos"
          "masc. sg. nom. (συναιχμάλωτός), applied to Epaphras in v. 23"
          ["fellow prisoner", "fellow captive", "companion in chains"] ]
      [ wit "NA28 / P87 (3rd c.) / Sinaiticus (01) / Alexandrinus (02) / Claromontanus (06)"
          "Quoted from vv. 22-25. P87 preserves fragments of vv. 13-15 and 24-25; 01, 02, and 06 attest vv. 22-25 in full (02 adds ἡμῶν after κυρίου in v. 25)."
          "Early papyrus and uncial attestation across the closing" ]
      "Travel request, personal greetings from coworkers, and closing blessing"
      "Paul asks Philemon (singular) to prepare lodging while addressing the whole house assembly (plural ὑμῶν, ὑμῖν) in his hope to be restored through their prayers.",

    -- ==========================================================================
    -- 14. Hebrews (3)
    -- ==========================================================================
    ntAnchor "SRC.SE8.HEB.1.5-14" "Hebrews" "1:5-14"
      "The Son's throne and the Lord who founded the earth"
      "πρὸς δὲ τὸν υἱόν· ὁ θρόνος σου ὁ θεός … καί· σὺ κατ' ἀρχάς, κύριε, τὴν γῆν ἐθεμελίωσας … σὺ δὲ ὁ αὐτὸς εἶ"
      "pros de ton huion: ho thronos sou ho theos … kai: sy kat' archas, kyrie, tēn gēn ethemeliōsas … sy de ho autos ei"
      [ lex "θρόνος" "thronos"
          "Nominative masculine singular with the possessive σου in the royal psalm cited in v. 8."
          ["throne", "royal seat"],
        lex "θεός" "theos"
          "Articular nominative singular in v. 8. The form can serve as direct address or as a constituent of a verbless nominal clause."
          ["God", "O God (in address)"],
        lex "θεμελιόω" "themelioō"
          "Aorist active indicative second singular in v. 10, with the earth as object and κύριε as direct address."
          ["lay a foundation", "found"] ]
      [ wit "NA28 / P46 / Sinaiticus (ℵ, 01) / Vaticanus (B, 03)"
          "Hebrews 1:8-9 quotes Psalm 45:6-7 (LXX 44:7-8), and 1:10-12 quotes Psalm 102:25-27 (LXX 101:26-28). P46, ℵ, and B read αὐτοῦ for σου after βασιλείας at the end of v. 8."
          "The variation concerns the possessive after 'kingdom'. The throne clause and the vocative κύριε in the second quotation are attested." ]
      "Chain of scriptural quotations distinguishing the Son and the angels"
      "The writer asks which angel ever received the words spoken to the Son. The closing question describes the angels as spirits sent to serve.",

    ntAnchor "SRC.SE8.HEB.3.7-19" "Hebrews" "3:7-19"
      "Psalm 95 'Today', daily mutual exhortation, and exclusion through unbelief"
      "Σήμερον ἐὰν τῆς φωνῆς αὐτοῦ ἀκούσητε, μὴ σκληρύνητε τὰς καρδίας ὑμῶν ὡς ἐν τῷ παραπικρασμῷ … Βλέπετε, ἀδελφοί, μήποτε ἔσται ἔν τινι ὑμῶν καρδία πονηρὰ ἀπιστίας ἐν τῷ ἀποστῆναι ἀπὸ θεοῦ ζῶντος, ἀλλὰ παρακαλεῖτε ἑαυτοὺς καθ᾽ ἑκάστην ἡμέραν, ἄχρις οὗ τὸ Σήμερον καλεῖται, ἵνα μὴ σκληρυνθῇ τις ἐξ ὑμῶν ἀπάτῃ τῆς ἁμαρτίας· μέτοχοι γὰρ τοῦ Χριστοῦ γεγόναμεν, ἐάνπερ τὴν ἀρχὴν τῆς ὑποστάσεως μέχρι τέλους βεβαίαν κατάσχωμεν … καὶ βλέπομεν ὅτι οὐκ ἠδυνήθησαν εἰσελθεῖν δι᾽ ἀπιστίαν."
      "Sēmeron ean tēs phōnēs autou akousēte, mē sklērynēte tas kardias hymōn hōs en tōi parapikrasmōi … Blepete, adelphoi, mēpote estai en tini hymōn kardia ponēra apistias en tōi apostēnai apo theou zōntos, alla parakaleite heautous kath' hekastēn hēmeran, achris hou to Sēmeron kaleitai, hina mē sklērynthēi tis ex hymōn apatēi tēs hamartias; metochoi gar tou Christou gegonamen, eanper tēn archēn tēs hypostaseōs mechri telous bebaian kataschōmen … kai blepomen hoti ouk ēdynēthēsan eiselthein di' apistian."
      [ lex "σκληρύνω" "sklērynō"
          "aor. act. subj. (σκληρύνητε, v. 8) and aor. pass. subj. (σκληρυνθῇ, v. 13)"
          ["harden", "render unresponsive", "become calloused"],
        lex "ἀπιστία" "apistia"
          "fem. sg. gen. (ἀπιστίας, v. 12) and acc. (ἀπιστίαν, v. 19)"
          ["unbelief", "unfaithfulness", "breach of trust"],
        lex "ὑπόστασις" "hypostasis"
          "fem. sg. gen. (ὑποστάσεως), conditioned by ἐάνπερ ... κατάσχωμεν in v. 14"
          ["confidence", "steadfast assurance", "grounding reality"] ]
      [ wit "NA28 / P46 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)"
          "Quoted from 3:7-8, 3:12-14, 3:19. P46 and all three fourth/fifth-century uncials (including Vaticanus 03, extant through Hebrews 9:14) closely attest the LXX Psalm 94:7-11 quotation and pastoral warning."
          "High stability across P46 and major uncials" ]
      "Exposition of LXX Psalm 94:7-11 applying the wilderness generation's unbelief to present hearers"
      "The author addresses believers as 'brothers', warning them against a hardened heart of unbelief and urging daily mutual exhortation while 'Today' still stands.",

    ntAnchor "SRC.SE8.HEB.8.6-13" "Hebrews" "8:6-13"
      "Mediator of a better covenant, the Jeremiah 31 quotation, and the first growing old"
      "νυνὶ δὲ διαφορωτέρας τέτυχεν λειτουργίας, ὅσῳ καὶ κρείττονός ἐστιν διαθήκης μεσίτης, ἥτις ἐπὶ κρείττοσιν ἐπαγγελίαις νενομοθέτηται … Ἰδοὺ ἡμέραι ἔρχονται, λέγει κύριος, καὶ συντελέσω ἐπὶ τὸν οἶκον Ἰσραὴλ καὶ ἐπὶ τὸν οἶκον Ἰούδα διαθήκην καινήν … διδοὺς νόμους μου εἰς τὴν διάνοιαν αὐτῶν, καὶ ἐπὶ καρδίας αὐτῶν ἐπιγράψω αὐτούς … ἐν τῷ λέγειν Καινήν πεπαλαίωκεν τὴν πρώτην· τὸ δὲ παλαιούμενον καὶ γηράσκον ἐγγὺς ἀφανισμοῦ."
      "nyni de diaphorōteras tetychen leitourgias, hosōi kai kreittonos estin diathēkēs mesitēs, hētis epi kreittosin epangeliais nenomothetētai … Idou hēmerai erchontai, legei kyrios, kai syntelesō epi ton oikon Israēl kai epi ton oikon Iouda diathēkēn kainēn … didous nomous mou eis tēn dianoian autōn, kai epi kardias autōn epigrapsō autous … en tōi legein Kainēn pepalaiōken tēn prōtēn; to de palaioumenon kai gēraskon engys aphanismou."
      [ lex "μεσίτης" "mesitēs"
          "masc. sg. nom. (μεσίτης), applied to Christ's priestly ministry (λειτουργία) in v. 6"
          ["mediator", "covenant intermediary", "guarantor"],
        lex "παλαιόω" "palaioō"
          "perf. act. ind. 3rd sg. (πεπαλαίωκεν) and pres. pass. ptcp. (παλαιούμενον) in v. 13"
          ["declare obsolete", "render old", "grow antiquated"],
        lex "ἀφανισμός" "aphanismos"
          "masc. sg. gen. (ἀφανισμοῦ), NT hapax legomenon governed by ἐγγύς in v. 13"
          ["vanishing", "disappearance", "passing out of sight"] ]
      [ wit "NA28 / P46 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03) / Claromontanus (06)"
          "Quoted from 8:6, 8:8, 8:10, 8:13. Extant in P46 and Vaticanus (03) prior to the latter's break at 9:14; quotes LXX Jeremiah 38:31-34 (MT 31:31-34) verbatim. In v. 6 NA28 prints τέτυχεν (P46, 01^2, 03) over τέτευχεν (01*, 02, 06*)."
          "High stability across early papyrus and uncial witnesses" ]
      "Priestly exposition quoting LXX Jeremiah 38:31-34 verbatim"
      "The author compares Christ's heavenly priestly service with the earthly sanctuary and quotes Jeremiah's promise of a new covenant with Israel and Judah.",

    -- ==========================================================================
    -- 15. James (2)
    -- ==========================================================================
    ntAnchor "SRC.SE8.JAS.4.1-12" "James" "4:1-12"
      "Cravings warring within as the source of fights, humility before God, and one Lawgiver"
      "Πόθεν πόλεμοι καὶ πόθεν μάχαι ἐν ὑμῖν; οὐκ ἐντεῦθεν, ἐκ τῶν ἡδονῶν ὑμῶν τῶν στρατευομένων ἐν τοῖς μέλεσιν ὑμῶν; ἐπιθυμεῖτε καὶ οὐκ ἔχετε· φονεύετε καὶ ζηλοῦτε καὶ οὐ δύνασθε ἐπιτυχεῖν … Ὁ θεὸς ὑπερηφάνοις ἀντιτάσσεται, ταπεινοῖς δὲ δίδωσιν χάριν. ὑποτάγητε οὖν τῷ θεῷ, ἀντίστητε δὲ τῷ διαβόλῳ, καὶ φεύξεται ἀφ᾽ ὑμῶν … εἷς ἐστιν [ὁ] νομοθέτης καὶ κριτὴς ὁ δυνάμενος σῶσαι καὶ ἀπολέσαι· σὺ δὲ τίς εἶ, ὁ κρίνων τὸν πλησίον;"
      "Pothen polemoi kai pothen machai en hymin? ouk enteuthen, ek tōn hēdonōn hymōn tōn strateuomenōn en tois melesin hymōn? epithymeite kai ouk echete; phoneuete kai zēloute kai ou dynasthe epitychein … Ho theos hyperēphanois antitassetai, tapeinois de didōsin charin. hypotagēte oun tōi theōi, antistēte de tōi diabolōi, kai pheuxetai aph' hymōn … heis estin [ho] nomothetēs kai kritēs ho dynamenos sōsai kai apolesai; sy de tis ei, ho krinōn ton plēsion?"
      [ lex "ἡδονή" "hēdonē"
          "fem. pl. gen. (ἡδονῶν), modified by στρατευομένων ('waging war') in v. 1"
          ["craving", "self-indulgent desire", "pleasure-seeking impulse"],
        lex "νομοθέτης" "nomothetēs"
          "masc. sg. nom. (νομοθέτης), NT hapax legomenon paired with κριτής in v. 12"
          ["lawgiver", "sole legislator", "moral sovereign"],
        lex "πλησίον" "plēsion"
          "substantival adverb (τὸν πλησίον), echoing Leviticus 19:18 in v. 12"
          ["neighbor", "fellow community member", "one near"] ]
      [ wit "NA28 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)"
          "Quoted from 4:1-2, 4:6-7, 4:12. Major uncials (and P100 for vv. 1-4, 9-12) support πλησίον in v. 12 (NA28) against later Byzantine ἕτερον, and bracket [ὁ] before νομοθέτης."
          "High textual stability across early witnesses" ]
      "Direct questioning and wisdom rebuke citing LXX Proverbs 3:34"
      "James addresses believers experiencing fights, envy, and mutual judgment, tracing disputes to inner desires and pointing to one Lawgiver and Judge.",

    ntAnchor "SRC.SE8.JAS.5.13-20" "James" "5:13-20"
      "Elders anointing the sick with oil, mutual confession, and turning back a wanderer"
      "ἀσθενεῖ τις ἐν ὑμῖν; προσκαλεσάσθω τοὺς πρεσβυτέρους τῆς ἐκκλησίας καὶ προσευξάσθωσαν ἐπ᾽ αὐτὸν ἀλείψαντες [αὐτὸν] ἐλαίῳ ἐν τῷ ὀνόματι τοῦ κυρίου. καὶ ἡ εὐχὴ τῆς πίστεως σώσει τὸν κάμνοντα … ἐξομολογεῖσθε οὖν ἀλλήλοις τὰς ἁμαρτίας καὶ εὔχεσθε ὑπὲρ ἀλλήλων, ὅπως ἰαθῆτε … γινωσκέτω ὅτι ὁ ἐπιστρέψας ἁμαρτωλὸν ἐκ πλάνης ὁδοῦ αὐτοῦ σώσει ψυχὴν αὐτοῦ ἐκ θανάτου καὶ καλύψει πλῆθος ἁμαρτιῶν."
      "asthenei tis en hymin? proskalesasthō tous presbyterous tēs ekklēsias kai proseuxasthōsan ep' auton aleipsantes [auton] elaiōi en tōi onomati tou kyriou. kai hē euchē tēs pisteōs sōsei ton kamnonta … exomologeisthe oun allēlois tas hamartias kai euchesthe hyper allēlōn, hopōs iathēte … ginōsketō hoti ho epistrepsas hamartōlon ek planēs hodou autou sōsei psychēn autou ek thanatou kai kalypsei plēthos hamartiōn."
      [ lex "ἀλείφω" "aleiphō"
          "aor. act. ptcp. masc. pl. nom. (ἀλείψαντες), paired with ἐλαίῳ ('with oil') in v. 14"
          ["anoint", "rub with oil", "apply oil medicinally or ritually"],
        lex "ἐξομολογέω" "exomologeō"
          "pres. mid. impv. 2nd pl. (ἐξομολογεῖσθε), governing reciprocal ἀλλήλοις in v. 16"
          ["confess openly", "acknowledge sins to one another", "speak candidly"],
        lex "ἐπιστρέφω" "epistrephō"
          "aor. act. ptcp. masc. sg. nom. (ἐπιστρέψας), framing restoration in v. 20"
          ["turn back", "bring back from wandering", "restore"] ]
      [ wit "NA28 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)"
          "Quoted from 5:14-16, 5:20. In v. 14 NA28 brackets [αὐτὸν] (omitted by Vaticanus 03); in v. 20 NA28 prints ψυχὴν αὐτοῦ (01, 02) over Vaticanus's shorter ψυχὴν ἐκ θανάτου."
          "High stability across major uncials" ]
      "Closing communal instructions on prayer, care for the sick, confession, and turning back wanderers"
      "James instructs assemblies and their elders how to pray for and anoint the sick, confess sins to one another, and turn back any member who wanders from the truth.",

    -- ==========================================================================
    -- 16. 1 Peter (2)
    -- ==========================================================================
    ntAnchor "SRC.SE8.1PET.2.18-20" "1 Peter" "2:18-20"
      "Household servants submitting to both good and crooked masters while suffering unjustly"
      "Οἱ οἰκέται ὑποτασσόμενοι ἐν παντὶ φόβῳ τοῖς δεσπόταις, οὐ μόνον τοῖς ἀγαθοῖς καὶ ἐπιεικέσιν ἀλλὰ καὶ τοῖς σκολιοῖς. τοῦτο γὰρ χάρις, εἰ διὰ συνείδησιν θεοῦ ὑποφέρει τις λύπας πάσχων ἀδίκως. ποῖον γὰρ κλέος, εἰ ἁμαρτάνοντες καὶ κολαφιζόμενοι ὑπομενεῖτε; ἀλλ᾽ εἰ ἀγαθοποιοῦντες καὶ πάσχοντες ὑπομενεῖτε, τοῦτο χάρις παρὰ θεῷ."
      "Hoi oiketai hypotassomenoi en panti phobōi tois despotais, ou monon tois agathois kai epieikesin alla kai tois skoliois. touto gar charis, ei dia syneidēsin theou hypopherei tis lypas paschōn adikōs. poion gar kleos, ei hamartanontes kai kolaphizomenoi hypomeneite? all' ei agathopoiountes kai paschontes hypomeneite, touto charis para theōi."
      [ lex "οἰκέτης" "oiketēs"
          "masc. pl. nom. (οἰκέται), household enslaved workers addressed directly as moral subjects in v. 18"
          ["household slave", "domestic servant", "enslaved household member"],
        lex "σκολιός" "skolios"
          "masc. pl. dat. (σκολιοῖς), describing abusive or unjust slaveholders in v. 18"
          ["crooked", "harsh", "unjust or perverse"],
        lex "συνείδησις θεοῦ" "syneidēsis theou"
          "fem. sg. acc. + objective gen. (συνείδησιν θεοῦ) in v. 19"
          ["consciousness of God", "reverent awareness before God", "conscience oriented to God"] ]
      [ wit "NA28 / P72 (3rd/4th c.) / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)"
          "Quoted from 2:18-20. P72 (Bodmer VIII) and the three principal uncials solidly attest the entire pericope; 02 inserts ἀγαθήν after συνείδησιν in v. 19, while P72, 01, and 03 support NA28's shorter συνείδησιν θεοῦ."
          "High textual stability across P72 and early uncials" ]
      "Household instruction to domestic servants immediately preceding the example of Christ's suffering (2:21-25)"
      "The letter addresses household servants (οἰκέται) in assemblies across Roman Asia Minor, including those serving crooked masters and suffering unjustly.",

    ntAnchor "SRC.SE8.1PET.3.1-7" "1 Peter" "3:1-7"
      "Wives submitting to unbelieving husbands and husbands honoring co-heirs of life"
      "Ὁμοίως [αἱ] γυναῖκες ὑποτασσόμεναι τοῖς ἰδίοις ἀνδράσιν, ἵνα καὶ εἴ τινες ἀπειθοῦσιν τῷ λόγῳ, διὰ τῆς τῶν γυναικῶν ἀναστροφῆς ἄνευ λόγου κερδηθήσονται … ὡς Σάρρα ὑπήκουσεν τῷ Ἀβραὰμ κύριον αὐτὸν καλοῦσα … Οἱ ἄνδρες ὁμοίως συνοικοῦντες κατὰ γνῶσιν, ὡς ἀσθενεστέρῳ σκεύει τῷ γυναικείῳ ἀπονέμοντες τιμήν, ὡς καὶ συγκληρονόμοις χάριτος ζωῆς εἰς τὸ μὴ ἐγκόπτεσθαι τὰς προσευχὰς ὑμῶν."
      "Homoiōs [hai] gynaikes hypotassomenai tois idiois andrasin, hina kai ei tines apeithousin tōi logōi, dia tēs tōn gynaikōn anastrophēs aneu logou kerdēthēsontai … hōs Sarra hypēkousen tōi Abraam kyrion auton kalousa … Hoi andres homoiōs synoikountes kata gnōsin, hōs asthenesterōi skeuei tōi gynaikeiōi aponemontes timēn, hōs kai synklēronomois charitos zōēs eis to mē enkoptesthai tas proseuchas hymōn."
      [ lex "συγκληρονόμος" "synklēronomos"
          "dat. pl. (συγκληρονόμοις, NA28) or nom. pl. variant (συγκληρονόμοι) in v. 7"
          ["co-heir", "joint inheritor", "equal sharer in the grace of life"],
        lex "ἀπονέμω" "aponemō"
          "pres. act. ptcp. masc. pl. nom. (ἀπονέμοντες), NT hapax legomenon governing τιμήν in v. 7"
          ["bestow", "assign honor", "render due respect"],
        lex "ἐγκόπτω" "enkoptō"
          "pres. pass. inf. (ἐγκόπτεσθαι), warning that husbands' dishonor hinders prayer in v. 7"
          ["hinder", "cut off", "impede"] ]
      [ wit "NA28 / P72 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)"
          "Quoted from 3:1, 3:6-7. In v. 7 Sinaiticus and Vaticanus read dative συγκληρονόμοις (printed by NA28, 'as to co-heirs'), whereas P72 and Alexandrinus read nominative συγκληρονόμοι ('as being co-heirs together'); both affirm shared spiritual inheritance."
          "High stability; case variant in v. 7 preserves equal co-heir status" ]
      "Household instructions addressed first to wives (vv. 1-6) and then to husbands (v. 7)"
      "The letter addresses believing wives, including those whose husbands disobey the word, and believing husbands instructed to live with their wives according to knowledge and bestow honor.",

    -- ==========================================================================
    -- 17. 2 Peter (1)
    -- ==========================================================================
    ntAnchor "SRC.SE8.2PET.3.14-18" "2 Peter" "3:14-18"
      "Counting the Lord's patience as salvation and Paul's hard-to-understand letters"
      "καὶ τὴν τοῦ κυρίου ἡμῶν μακροθυμίαν σωτηρίαν ἡγεῖσθε, καθὼς καὶ ὁ ἀγαπητὸς ἡμῶν ἀδελφὸς Παῦλος κατὰ τὴν δοθεῖσαν αὐτῷ σοφίαν ἔγραψεν ὑμῖν, ὡς καὶ ἐν πάσαις ἐπιστολαῖς λαλῶν ἐν αὐταῖς περὶ τούτων, ἐν αἷς ἐστιν δυσνόητά τινα, ἃ οἱ ἀμαθεῖς καὶ ἀστήρικτοι στρεβλοῦσιν ὡς καὶ τὰς λοιπὰς γραφὰς πρὸς τὴν ἰδίαν αὐτῶν ἀπώλειαν … αὐξάνετε δὲ ἐν χάριτι καὶ γνώσει τοῦ κυρίου ἡμῶν καὶ σωτῆρος Ἰησοῦ Χριστοῦ."
      "kai tēn tou kyriou hēmōn makrothymian sōtērian hēgeisthe, kathōs kai ho agapētos hēmōn adelphos Paulos kata tēn dotheisan autōi sophian egrapsen hymin, hōs kai en pasais epistolais lalōn en autais peri toutōn, en hais estin dysnoēta tina, ha hoi amatheis kai astēriktoi streblousin hōs kai tas loipas graphas pros tēn idian autōn apōleian … auxanete de en chariti kai gnōsei tou kyriou hēmōn kai sōtēros Iēsou Christou."
      [ lex "δυσνόητος" "dysnoētos"
          "neut. pl. nom. (δυσνόητά), NT hapax legomenon describing passages in Paul's letters in v. 16"
          ["hard to understand", "difficult to interpret", "requiring careful study"],
        lex "στρεβλόω" "strebloō"
          "pres. act. ind. 3rd pl. (στρεβλοῦσιν), NT hapax legomenon metaphor from the torture rack in v. 16"
          ["twist", "distort", "wrench out of shape"],
        lex "λοιπαὶ γραφαί" "loipai graphai"
          "fem. pl. acc. (τὰς λοιπὰς γραφάς), grouping Paul's letters alongside recognized Scriptures in v. 16"
          ["the other Scriptures", "the rest of the sacred writings"] ]
      [ wit "NA28 / P72 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)"
          "Quoted from 3:15-16, 3:18. In v. 16 NA28 prints feminine ἐν αἷς ('in which [letters]', 02, 03, 04), while P72 and Sinaiticus read neuter ἐν οἷς ('in which [matters]'). All early witnesses retain ὡς καὶ τὰς λοιπὰς γραφάς."
          "High stability on the reference to Paul's letters alongside other Scriptures; minor relative-pronoun gender variant" ]
      "Closing letter exhortation, warning against distorting letters and Scriptures, and doxology"
      "The author writes to believers facing scoffers over the Lord's delayed coming, referring to Paul's letters and warning against unlearned people who twist them like the other Scriptures.",

    -- ==========================================================================
    -- 18. 1 John (1)
    -- ==========================================================================
    ntAnchor "SRC.SE8.1JOHN.2.15-23" "1 John" "2:15-23"
      "Not loving the world, departures from the community, and denying or confessing the Son"
      "Μὴ ἀγαπᾶτε τὸν κόσμον μηδὲ τὰ ἐν τῷ κόσμῳ … ὅτι πᾶν τὸ ἐν τῷ κόσμῳ, ἡ ἐπιθυμία τῆς σαρκὸς καὶ ἡ ἐπιθυμία τῶν ὀφθαλμῶν καὶ ἡ ἀλαζονεία τοῦ βίου, οὐκ ἔστιν ἐκ τοῦ πατρὸς ἀλλ᾽ ἐκ τοῦ κόσμου ἐστίν … ἐξ ἡμῶν ἐξῆλθαν, ἀλλ᾽ οὐκ ἦσαν ἐξ ἡμῶν … οὗτός ἐστιν ὁ ἀντίχριστος, ὁ ἀρνούμενος τὸν πατέρα καὶ τὸν υἱόν. πᾶς ὁ ἀρνούμενος τὸν υἱὸν οὐδὲ τὸν πατέρα ἔχει· ὁ ὁμολογῶν τὸν υἱὸν καὶ τὸν πατέρα ἔχει."
      "Mē agapate ton kosmon mēde ta en tōi kosmōi … hoti pan to en tōi kosmōi, hē epithymia tēs sarkos kai hē epithymia tōn ophthalmōn kai hē alazoneia tou biou, ouk estin ek tou patros all' ek tou kosmou estin … ex hēmōn exēlthan, all' ouk ēsan ex hēmōn … houtos estin ho antichristos, ho arnoumenos ton patera kai ton huion. pas ho arnoumenos ton huion oude ton patera echei; ho homologōn ton huion kai ton patera echei."
      [ lex "ἀλαζονεία" "alazoneia"
          "fem. sg. nom. (ἀλαζονεία), paired with τοῦ βίου ('livelihood/possessions') in v. 16"
          ["arrogant boastfulness", "pretentious pride in possessions", "ostentation"],
        lex "ἀντίχριστος" "antichristos"
          "masc. sg. nom. (ἀντίχριστος), first attested occurrence in Christian literature (vv. 18, 22)"
          ["antichrist", "opponent or counterfeit of the Messiah", "Christ-denying teacher"],
        lex "ὁμολογέω" "homologeō"
          "pres. act. ptcp. masc. sg. nom. (ὁμολογῶν), contrasted with ἀρνούμενος in v. 23"
          ["confess", "acknowledge publicly", "affirm faithfulness to"] ]
      [ wit "NA28 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03) / Ephraemi (04)"
          "Quoted from 2:15-16, 2:19, 2:22-23. The closing affirmation ὁ ὁμολογῶν τὸν υἱὸν καὶ τὸν πατέρα ἔχει in v. 23 is strongly attested by 01, 02, 03, and 04, though lost in late Byzantine minuscules through homoioteleuton on τὸν πατέρα ἔχει."
          "Strong early uncial consensus for the full antithesis in v. 23" ]
      "Warning against love of the world and against former members who deny the Son"
      "The author warns believers not to love the world's cravings or ostentation, and addresses the departure of former members who deny that Jesus is the Christ.",

    -- ==========================================================================
    -- 19. 2 John (2)
    -- ==========================================================================
    ntAnchor "SRC.SE8.2JOHN.1.1-3" "2 John" "1:1-3"
      "The elder to the elect lady and her children in abiding truth and love"
      "Ὁ πρεσβύτερος ἐκλεκτῇ κυρίᾳ καὶ τοῖς τέκνοις αὐτῆς, οὓς ἐγὼ ἀγαπῶ ἐν ἀληθείᾳ, καὶ οὐκ ἐγὼ μόνος ἀλλὰ καὶ πάντες οἱ ἐγνωκότες τὴν ἀλήθειαν, διὰ τὴν ἀλήθειαν τὴν μένουσαν ἐν ἡμῖν καὶ μεθ᾽ ἡμῶν ἔσται εἰς τὸν αἰῶνα. ἔσται μεθ᾽ ἡμῶν χάρις ἔλεος εἰρήνη παρὰ θεοῦ πατρὸς καὶ παρὰ Ἰησοῦ Χριστοῦ τοῦ υἱοῦ τοῦ πατρὸς ἐν ἀληθείᾳ καὶ ἀγάπῃ."
      "Ho presbyteros eklektēi kyriai kai tois teknois autēs, hous egō agapō en alētheiai, kai ouk egō monos alla kai pantes hoi egnōkotes tēn alētheian, dia tēn alētheian tēn menousan en hēmin kai meth' hēmōn estai eis ton aiōna. estai meth' hēmōn charis eleos eirēnē para theou patros kai para Iēsou Christou tou huiou tou patros en alētheiai kai agapēi."
      [ lex "πρεσβύτερος" "presbyteros"
          "masc. sg. nom. (ὁ πρεσβύτερος), self-designation of the author in 2 John 1 and 3 John 1"
          ["the elder", "senior authoritative witness", "presbyter"],
        lex "ἐκλεκτὴ κυρία" "eklektē kyria"
          "fem. sg. dat. (ἐκλεκτῇ κυρίᾳ), followed by masculine plural relative οὓς in v. 1"
          ["elect lady", "chosen congregation (metaphor)", "chosen patroness"],
        lex "ἀλήθεια" "alētheia"
          "fem. sg. dat./acc. (ἀληθείᾳ / ἀλήθειαν), repeated four times in vv. 1-3"
          ["truth", "embodied gospel faithfulness", "reality revealed in Christ"] ]
      [ wit "NA28 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)"
          "Quoted from 1:1-3. Ephraemi (04) lacks 2 John. In v. 3 NA28 prints μεθ᾽ ἡμῶν ('with us', 01, 03) over Alexandrinus's μεθ᾽ ὑμῶν ('with you')."
          "High stability across the three great fourth/fifth-century uncials" ]
      "Letter greeting and grace-mercy-peace opening"
      "The elder writes to the 'elect lady and her children' (either a local congregation or a woman heading a household assembly), grounding his love in the truth abiding in them.",

    ntAnchor "SRC.SE8.2JOHN.1.10-13" "2 John" "1:10-13"
      "Not receiving travelers who lack this teaching into the house and hoping to speak face to face"
      "εἴ τις ἔρχεται πρὸς ὑμᾶς καὶ ταύτην τὴν διδαχὴν οὐ φέρει, μὴ λαμβάνετε αὐτὸν εἰς οἰκίαν καὶ χαίρειν αὐτῷ μὴ λέγετε· ὁ λέγων γὰρ αὐτῷ χαίρειν κοινωνεῖ τοῖς ἔργοις αὐτοῦ τοῖς πονηροῖς. Πολλὰ ἔχων ὑμῖν γράφειν οὐκ ἐβουλήθην διὰ χάρτου καὶ μέλανος, ἀλλὰ ἐλπίζω γενέσθαι πρὸς ὑμᾶς καὶ στόμα πρὸς στόμα λαλῆσαι, ἵνα ἡ χαρὰ ἡμῶν πεπληρωμένη ᾖ."
      "ei tis erchetai pros hymas kai tautēn tēn didachēn ou pherei, mē lambanete auton eis oikian kai chairein autōi mē legete; ho legōn gar autōi chairein koinōnei tois ergois autou tois ponērois. Polla echōn hymin graphein ouk eboulēthēn dia chartou kai melanos, alla elpizō genesthai pros hymas kai stoma pros stoma lalēsai, hina hē chara hēmōn peplērōmenē ēi."
      [ lex "οἰκία" "oikia"
          "fem. sg. acc. anarthrous (εἰς οἰκίαν), denoting a house-church venue or host home in v. 10"
          ["house", "household gathering place", "host home"],
        lex "χαίρειν" "chairein"
          "pres. act. inf. (χαίρειν), standard Greek epistolary and welcoming salutation in vv. 10-11"
          ["greeting", "warm welcome", "Godspeed or endorsement"],
        lex "κοινωνέω" "koinōneō"
          "pres. act. ind. 3rd sg. (κοινωνεῖ), governing dative τοῖς ἔργοις in v. 11"
          ["share in", "become complicit with", "partner in"] ]
      [ wit "NA28 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)"
          "Quoted from 1:10-12. All three primary uncials preserve the hospitality boundary and face-to-face closing; in v. 12 NA28 prints ἡμῶν ('our joy', 01, 03) against Alexandrinus's ὑμῶν ('your joy')."
          "High textual stability across early uncials" ]
      "Letter command restricting house reception and closing travel notice"
      "The elder warns the recipients not to take into the house or greet travelers who arrive without the teaching of Christ come in the flesh, hoping soon to speak mouth to mouth.",

    -- ==========================================================================
    -- 20. 3 John (2)
    -- ==========================================================================
    ntAnchor "SRC.SE8.3JOHN.1-8" "3 John" "1-8"
      "Gaius walking in truth and supporting travelers who took nothing from outsiders"
      "ἐχάρην γὰρ λίαν ἐρχομένων ἀδελφῶν καὶ μαρτυρούντων σου τῇ ἀληθείᾳ, καθὼς σὺ ἐν ἀληθείᾳ περιπατεῖς. μειζοτέραν τούτων οὐκ ἔχω χαράν, ἵνα ἀκούω τὰ ἐμὰ τέκνα ἐν τῇ ἀληθείᾳ περιπατοῦντα … ὑπὲρ γὰρ τοῦ ὀνόματος ἐξῆλθον μηδὲν λαμβάνοντες ἀπὸ τῶν ἐθνικῶν. ἡμεῖς οὖν ὀφείλομεν ὑπολαμβάνειν τοὺς τοιούτους, ἵνα συνεργοὶ γινώμεθα τῇ ἀληθείᾳ."
      "echarēn gar lian erchomenōn adelphōn kai martyrountōn sou tēi alētheiai, kathōs sy en alētheiai peripateis. meizoteran toutōn ouk echō charan, hina akouō ta ema tekna en tēi alētheiai peripatounta … hyper gar tou onomatos exēlthon mēden lambanontes apo tōn ethnikōn. hēmeis oun opheilomen hypolambanein tous toioutous, hina synergoi ginōmetha tēi alētheiai."
      [ lex "μειζότερος" "meizoteros"
          "fem. sg. acc. (μειζοτέραν), NT hapax legomenon double comparative in v. 4"
          ["greater", "surpassing", "no greater joy"],
        lex "ὑπολαμβάνω" "hypolambanō"
          "pres. act. inf. (ὑπολαμβάνειν), governed by ὀφείλομεν ('we ought') in v. 8"
          ["support", "welcome and provision", "take under one's care"],
        lex "συνεργός" "synergos"
          "masc. pl. nom. (συνεργοί), paired with τῇ ἀληθείᾳ in v. 8"
          ["fellow worker", "co-laborer", "partner for the truth"] ]
      [ wit "NA28 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)"
          "Quoted from vv. 3-4, 7-8. Early uncials uniformly support ἐθνικῶν ('Gentiles/outsiders', v. 7) and ὑπολαμβάνειν ('support', v. 8), against later Byzantine ἐθνῶν and ἀπολαμβάνειν."
          "High stability across early uncials" ]
      "Personal letter commending hospitality toward traveling workers"
      "The elder writes to Gaius, praising reports that he walks in truth and urging support for traveling brothers who went out for the Name taking nothing from Gentiles.",

    ntAnchor "SRC.SE8.3JOHN.12-15" "3 John" "12-15"
      "Witness borne to Demetrius by all, hoping to speak face to face, and greetings by name"
      "Δημητρίῳ μεμαρτύρηται ὑπὸ πάντων καὶ ὑπὸ αὐτῆς τῆς ἀληθείας· καὶ ἡμεῖς δὲ μαρτυροῦμεν, καὶ οἶδας ὅτι ἡ μαρτυρία ἡμῶν ἀληθής ἐστιν … ἐλπίζω δὲ εὐθέως σε ἰδεῖν, καὶ στόμα πρὸς στόμα λαλήσομεν. Εἰρήνη σοι. ἀσπάζονταί σε οἱ φίλοι. ἀσπάζου τοὺς φίλους κατ᾽ ὄνομα."
      "Dēmētriōi memartyrētai hypo pantōn kai hypo autēs tēs alētheias; kai hēmeis de martyroumen, kai oidas hoti hē martyria hēmōn alēthēs estin … elpizō de eutheōs se idein, kai stoma pros stoma lalēsomen. Eirēnē soi. aspazontai se hoi philoi. aspazou tous philous kat' onoma."
      [ lex "μαρτυρέω" "martyreō"
          "perf. pass. ind. 3rd sg. (μεμαρτύρηται) and pres. act. ind. 1st pl. (μαρτυροῦμεν) in v. 12"
          ["bear witness", "attest good character", "testify"],
        lex "στόμα πρὸς στόμα" "stoma pros stoma"
          "idiomatic prepositional phrase echoing LXX Numbers 12:8 in v. 14"
          ["face to face", "mouth to mouth", "in direct personal dialogue"],
        lex "κατ᾽ ὄνομα" "kat' onoma"
          "distributive prepositional phrase closing v. 15"
          ["by name", "individually", "personally"] ]
      [ wit "NA28 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)"
          "Quoted from vv. 12, 14-15. All three primary uncials attest the threefold commendation of Demetrius and closing peace greeting."
          "High textual stability" ]
      "Commendation of Demetrius, travel hope, and closing greetings by name"
      "The elder commends Demetrius to Gaius with the testimony of all, of the truth itself, and of his own circle, and asks Gaius to greet the friends by name.",

    -- ==========================================================================
    -- 21. Jude (2)
    -- ==========================================================================
    ntAnchor "SRC.SE8.JUDE.1-6.8-16" "Jude" "1-6, 8-16"
      "Contending for the faith, the Exodus deliverance variant, Michael, and the 1 Enoch quotation"
      "ἀνάγκην ἔσχον γράψαι ὑμῖν παρακαλῶν ἐπαγωνίζεσθαι τῇ ἅπαξ παραδοθείσῃ τοῖς ἁγίοις πίστει … Ἰησοῦς λαὸν ἐκ γῆς Αἰγύπτου σώσας τὸ δεύτερον τοὺς μὴ πιστεύσαντας ἀπώλεσεν … ὁ δὲ Μιχαὴλ ὁ ἀρχάγγελος, ὅτε τῷ διαβόλῳ διακρινόμενος διελέγετο περὶ τοῦ Μωϋσέως σώματος … Προεφήτευσεν δὲ καὶ τούτοις ἕβδομος ἀπὸ Ἀδὰμ Ἑνὼχ λέγων· Ἰδοὺ ἦλθεν κύριος ἐν ἁγίαις μυριάσιν αὐτοῦ ποιῆσαι κρίσιν κατὰ πάντων"
      "anankēn eschon grapsai hymin parakalōn epagōnizesthai tēi hapax paradotheisēi tois hagiois pistei … Iēsous laon ek gēs Aigyptou sōsas to deuteron tous mē pisteusantas apōlesen … ho de Michaēl ho archangelos, hote tōi diabolōi diakrinomenos dielegeto peri tou Mōyseōs sōmatos … Proephēteusen de kai toutois hebdomos apo Adam Henōch legōn; Idou ēlthen kyrios en hagiais myriasin autou poiēsai krisin kata pantōn"
      [ lex "ἐπαγωνίζομαι" "epagōnizomai"
          "pres. mid. inf. (ἐπαγωνίζεσθαι), NT hapax legomenon in v. 3"
          ["contend earnestly for", "struggle on behalf of", "defend vigorously"],
        lex "Ἰησοῦς / κύριος" "Iēsous / kyrios"
          "masc. sg. nom. textual variant in v. 5 (NA28 prints Ἰησοῦς from 02, 03)"
          ["Jesus (pre-existent deliverer from Egypt)", "Lord (01)", "God Christ (P72)"],
        lex "προφητεύω" "prophēteuō"
          "aor. act. ind. 3rd sg. (Προεφήτευσεν), introducing a direct quotation of 1 Enoch 1:9 in vv. 14-15"
          ["prophesy", "speak a prophetic oracle", "foretell judgment"] ]
      [ wit "NA28 / Alexandrinus (02) / Vaticanus (03)"
          "Quoted from vv. 3, 5, 9, 14-15. Both 02 and 03 (alongside 33, 81, 1739) attest the harder reading Ἰησοῦς in v. 5 (adopted by NA28) as well as the Michael-Moses tradition (v. 9) and explicit 1 Enoch 1:9 quotation (vv. 14-15)."
          "Major textual variant in v. 5; unanimous attestation of 1 Enoch 1:9 quotation",
        wit "P72 (3rd/4th c.) / Sinaiticus (01)"
          "At v. 5 Sinaiticus reads κύριος ('Lord') while P72 reads the conflation θεὸς Χριστός ('God Christ'); both early witnesses corroborate the Michael reference in v. 9 and the Enoch quotation in vv. 14-15."
          "Confirms early textual flux on the divine title in v. 5 and full stability of vv. 9, 14-15" ]
      "Warning letter using Exodus examples, the Michael-Moses tradition, and a direct quotation of 1 Enoch 1:9"
      "Jude urges his hearers to contend for the faith handed down once for all, warning them against people who slipped in unnoticed, turn grace into licentiousness, and disrupt communal meals.",

    ntAnchor "SRC.SE8.JUDE.17-21.24-25" "Jude" "17-21, 24-25"
      "Keeping yourselves in God's love and doxology to the one able to guard you from stumbling"
      "Ὑμεῖς δέ, ἀγαπητοί, ἐποικοδομοῦντες ἑαυτοὺς τῇ ἁγιωτάτῃ ὑμῶν πίστει, ἐν πνεύματι ἁγίῳ προσευχόμενοι, ἑαυτοὺς ἐν ἀγάπῃ θεοῦ τηρήσατε προσδεχόμενοι τὸ ἔλεος τοῦ κυρίου ἡμῶν Ἰησοῦ Χριστοῦ εἰς ζωὴν αἰώνιον … Τῷ δὲ δυναμένῳ φυλάξαι ὑμᾶς ἀπταίστους καὶ στῆσαι κατενώπιον τῆς δόξης αὐτοῦ ἀμώμους ἐν ἀγαλλιάσει, μόνῳ θεῷ σωτῆρι ἡμῶν διὰ Ἰησοῦ Χριστοῦ τοῦ κυρίου ἡμῶν δόξα μεγαλωσύνη κράτος καὶ ἐξουσία πρὸ παντὸς τοῦ αἰῶνος καὶ νῦν καὶ εἰς πάντας τοὺς αἰῶνας, ἀμήν."
      "Hymeis de, agapētoi, epoikodomountes heautous tēi hagiōtatēi hymōn pistei, en pneumati hagiōi proseuchomenoi, heautous en agapēi theou tērēsate prosdechomenoi to eleos tou kyriou hēmōn Iēsou Christou eis zōēn aiōnion … Tōi de dynamenōi phylaxai hymas aptaistous kai stēsai katenōpion tēs doxēs autou amōmous en agalliasei, monōi theōi sōtēri hēmōn dia Iēsou Christou tou kyriou hēmōn doxa megalōsynē kratos kai exousia pro pantos tou aiōnos kai nyn kai eis pantas tous aiōnas, amēn."
      [ lex "τηρέω" "tēreō"
          "aor. act. impv. 2nd pl. (τηρήσατε), central imperative of vv. 20-21 framed by three participles"
          ["keep", "guard", "remain steadfast in"],
        lex "ἄπταιστος" "aptaistos"
          "masc. pl. acc. (ἀπταίστους), NT hapax legomenon predicate in v. 24"
          ["without stumbling", "sure-footed", "kept from falling"],
        lex "ἀγαλλίασις" "agalliasis"
          "fem. sg. dat. (ἀγαλλιάσει), paired with ἀμώμους ('blameless') in v. 24"
          ["exultant joy", "gladness", "rejoicing"] ]
      [ wit "NA28 / P72 / Sinaiticus (01) / Alexandrinus (02) / Vaticanus (03)"
          "Quoted from vv. 20-21, 24-25. P72 and all three great uncials attest the triadic phrasing of vv. 20-21 and the mediation clause διὰ Ἰησοῦ Χριστοῦ τοῦ κυρίου ἡμῶν in v. 25 (omitted in later Byzantine texts)."
          "High stability across early papyrus and uncial witnesses" ]
      "Closing exhortation followed by a doxology"
      "Jude exhorts his hearers to build themselves up in faith, pray in the Holy Spirit, and keep themselves in God's love, closing with praise to God who can guard them without stumbling.",

    -- ==========================================================================
    -- 22. Revelation (1)
    -- ==========================================================================
    ntAnchor "SRC.SE8.REV.6.9-11" "Revelation" "6:9-11"
      "Fifth seal: souls of the slaughtered beneath the altar crying how long"
      "εἶδον ὑποκάτω τοῦ θυσιαστηρίου τὰς ψυχὰς τῶν ἐσφαγμένων διὰ τὸν λόγον τοῦ θεοῦ καὶ διὰ τὴν μαρτυρίαν ἣν εἶχον. καὶ ἔκραξαν φωνῇ μεγάλῃ λέγοντες· Ἕως πότε, ὁ δεσπότης ὁ ἅγιος καὶ ἀληθινός, οὐ κρίνεις καὶ ἐκδικεῖς τὸ αἷμα ἡμῶν ἐκ τῶν κατοικούντων ἐπὶ τῆς γῆς; καὶ ἐδόθη αὐτοῖς ἑκάστῳ στολὴ λευκὴ καὶ ἐρρέθη αὐτοῖς ἵνα ἀναπαύσονται ἔτι χρόνον μικρόν, ἕως πληρωθῶσιν καὶ οἱ σύνδουλοι αὐτῶν καὶ οἱ ἀδελφοὶ αὐτῶν οἱ μέλλοντες ἀποκτέννεσθαι ὡς καὶ αὐτοί."
      "eidon hypokatō tou thysiastēriou tas psychas tōn esphagmenōn dia ton logon tou theou kai dia tēn martyrian hēn eichon. kai ekraxan phōnēi megalēi legontes; Heōs pote, ho despotēs ho hagios kai alēthinos, ou krineis kai ekdikeis to haima hēmōn ek tōn katoikountōn epi tēs gēs? kai edothē autois hekastōi stolē leukē kai errethē autois hina anapausontai eti chronon mikron, heōs plērōthōsin kai hoi syndouloi autōn kai hoi adelphoi autōn hoi mellontes apoktennesthai hōs kai autoi."
      [ lex "σφάζω" "sphazō"
          "perf. pass. ptcp. masc. pl. gen. (ἐσφαγμένων), linking slain witnesses to the slain Lamb (5:6)"
          ["slaughter", "slay violently", "sacrifice"],
        lex "ἐκδικέω" "ekdikeō"
          "pres. act. ind. 2nd sg. (ἐκδικεῖς), paired with κρίνεις in the lament cry of v. 10"
          ["vindicate", "execute justice for", "avenge"],
        lex "ἀναπαύω" "anapauō"
          "fut. mid. ind. 3rd pl. (ἀναπαύσονται, NA28) after ἵνα in v. 11"
          ["rest", "wait in peace", "find repose"] ]
      [ wit "NA28 / Alexandrinus (02) / Sinaiticus (01) / Ephraemi (04)"
          "Quoted from 6:9-11. Codex Vaticanus (03) lacks Revelation and P47 begins at 9:10. Alexandrinus (02, primary uncial for Revelation), Sinaiticus (01), and Ephraemi (04) solidly attest the fifth-seal lament, future ἀναπαύσονται, and Koine spelling ἀποκτέννεσθαι; 01 and 02 read passive πληρωθῶσιν (NA28) over 04 active πληρώσωσιν."
          "High stability across the principal uncial witnesses of Revelation" ]
      "Apocalyptic vision echoing Genesis 4:10 and Psalm 79:5, 10"
      "John reports to the seven assemblies of Roman Asia a vision of souls slaughtered for God's word and their witness, crying out beneath the altar and told to rest a little longer."
  ] ++ scriptureAgency

/-- Explicit multi-sided interpretive reading bridges for `se8EpistlesRevSources`. -/
def se8EpistlesRevReadings : List ReadingOption :=
  [
    { readingId := "R.SE8.ROM.8.1-4.NO_CONDEMNATION"
      sourceId := "SRC.SE8.ROM.8.1-4"
      label := "Freedom from condemnation in Christ"
      originalBasis := "Οὐδὲν ἄρα νῦν κατάκριμα opens the declaration. Verse 3 makes sin the object of κατέκρινεν."
      formalParameterTag := "formation.no_condemnation"
      isContested := false },

    { readingId := "R.SE8.2COR.7.8-11.GRIEF_AND_REPENTANCE"
      sourceId := "SRC.SE8.2COR.7.8-11"
      label := "Grief, repentance and the response to a letter"
      originalBasis := "Paul distinguishes two kinds of λύπη by their effects and enumerates the Corinthians' response in v. 11."
      formalParameterTag := "formation.grief_and_repentance"
      isContested := false },

    { readingId := "R.SE8.2COR.5.17.NEW_CREATION"
      sourceId := "SRC.SE8.2COR.5.17"
      label := "New creation in Christ"
      originalBasis := "The indefinite τις occurs in the protasis. Καινὴ κτίσις stands without an expressed verb."
      formalParameterTag := "formation.new_creation"
      isContested := false },

    { readingId := "R.SE8.1COR.6.1-8.SAINTS_JUDGE"
      sourceId := "SRC.SE8.1COR.6.1-8"
      label := "Disputes among believers and the judgment of angels"
      originalBasis := "κόσμον and ἀγγέλους are the respective objects of the two future verbs. Paul applies the comparison to disputes over ordinary matters."
      formalParameterTag := "formation.saints_judge"
      isContested := false },

    { readingId := "R.SE8.REV.5.9-10.KINGDOM_AND_PRIESTS"
      sourceId := "SRC.SE8.REV.5.9-10"
      label := "The Lamb's song of purchase, priesthood and reign"
      originalBasis := "The singers address the Lamb in the second person. The purchased people are referred to in the third person in v. 10."
      formalParameterTag := "formation.kingdom_and_priests"
      isContested := false },

    { readingId := "R.SE8.1TIM.4.1-5.SEARED_CONSCIENCE"
      sourceId := "SRC.SE8.1TIM.4.1-5"
      label := "Seared conscience and thanksgiving for created foods"
      originalBasis := "The participle qualifies the lying speakers in v. 2. The following verses name marriage and foods."
      formalParameterTag := "formation.seared_conscience"
      isContested := false },

    { readingId := "R.SE8.HEB.10.15-18.LAWS_ON_HEARTS"
      sourceId := "SRC.SE8.HEB.10.15-18"
      label := "Testimony to the covenant and the forgiveness of sins"
      originalBasis := "The covenant citation pairs laws on hearts with inscription on the mind, followed by the promise concerning sins."
      formalParameterTag := "formation.laws_on_hearts"
      isContested := false },
 -- ==========================================================================
    -- 1. Romans
    -- ==========================================================================
    ntReading "R.SE8.ROM1.CREATION_NORM" "SRC.SE8.ROM.1.26-32"
      "Para physin addresses same-sex acts as a departure from the created order of Genesis"
      "The nouns θήλειαι ('females') and ἄρσενες ('males') recall LXX Genesis 1:27, and the contrast between φυσικὴν χρῆσιν and παρὰ φύσιν ('contrary to nature') follows the creator-creature exchange in 1:23-25."
      "ethics.sexuality.rom1_creation_order_norm" (isContested := true),
    ntReading "R.SE8.ROM1.CONTEXTUAL_EXCESS" "SRC.SE8.ROM.1.26-32"
      "Romans 1:26-27 condemns idolatrous excess and dishonorable passions in its immediate pagan setting"
      "The passage links πάθη ἀτιμίας ('dishonorable passions') and inflamed craving (ὄρεξις, v. 27) directly to the idolatry sequence of 1:21-25, describing unrestrained cultic and Greco-Roman excess rather than every same-sex relation."
      "ethics.sexuality.rom1_contextual_exploitative_scope" (isContested := true),
    ntReading "R.SE8.ROM1.JUDICIAL_HANDOVER" "SRC.SE8.ROM.1.26-32"
      "Threefold paredoken describes God releasing people to the consequences of their own refusal"
      "The verb παρέδωκεν repeats in 1:24, 26, and 28 after human refusal (οὐκ ἐδοκίμασαν -> ἀδόκιμον νοῦν, v. 28), and Paul turns immediately in 2:1 to indict the person who judges others while doing the same things."
      "theodicy.agency.rom1_judicial_release" (isContested := true),

    ntReading "R.SE8.ROM3.UNIVERSAL_ACCOUNTABILITY" "SRC.SE8.ROM.3.9-20"
      "Jew and Greek stand equally under sin and answerable before God"
      "Paul groups Ἰουδαίους τε καὶ Ἕλληνας πάντας ὑφ᾽ ἁμαρτίαν (v. 9), concludes that every mouth is stopped and πᾶς ὁ κόσμος is ὑπόδικος ('answerable') to God (v. 19), and assigns the law the role of bringing recognition of sin (ἐπίγνωσις ἁμαρτίας, v. 20)."
      "soteriology.sin.rom3_universal_accountability",
    ntReading "R.SE8.ROM3.TOTAL_INABILITY" "SRC.SE8.ROM.3.9-20"
      "The quoted negations deny that any individual seeks God or does good on their own"
      "Reading οὐκ ἔστιν δίκαιος οὐδὲ εἷς (v. 10) and οὐκ ἔστιν ὁ ἐκζητῶν τὸν θεόν (v. 11) as literal statements about every human being treats the chain of quotations as an account of universal individual inability."
      "anthropology.sin.rom3_total_inability" (isContested := true),
    ntReading "R.SE8.ROM3.CORPORATE_LEVELING" "SRC.SE8.ROM.3.9-20"
      "The Psalm quotations level group privilege rather than denying all human moral capacity"
      "In their own contexts, Psalms 14, 53, 5, and 10 contrast wrongdoers with the afflicted righteous, supporting a reading in which Paul cites them to strip away group exemption under sin rather than to deny every human capacity for good."
      "anthropology.sin.rom3_corporate_covenant_leveling" (isContested := true),

    ntReading "R.SE8.ROM15.CRUCIFORM_WELCOME" "SRC.SE8.ROM.15.1-13"
      "The strong bear the weaknesses of the weak and welcome one another as Christ welcomed them"
      "Paul binds the strong with ὀφείλομεν ... βαστάζειν (v. 1), commands προσλαμβάνεσθε ἀλλήλους on the pattern of Christ's reception (v. 7), and cites four Greek Scripture passages uniting Gentiles with Israel in praise (vv. 9-12)."
      "ethics.community.rom15_cruciform_mutual_welcome",

    ntReading "R.SE8.ROM16.WOMEN_MINISTRY" "SRC.SE8.ROM.16.1-16"
      "Phoebe holds recognized ministry and patronage, and Junia is numbered among the apostles"
      "In v. 1 Phoebe is called διάκονον τῆς ἐκκλησίας τῆς ἐν Κεγχρεαῖς and in v. 2 προστάτις ('patroness/protector'); in v. 7 feminine Ἰουνιᾶν (compare P46 Ἰουλίαν) with ἐπίσημοι ἐν τοῖς ἀποστόλοις is read inclusively as 'outstanding among the apostles'."
      "ecclesiology.gender.rom16_phoebe_junia_inclusive" (isContested := true),
    ntReading "R.SE8.ROM16.EXCLUSIVE_APOSTLES" "SRC.SE8.ROM.16.1-16"
      "Junia is well known to the apostles rather than one of them, and Phoebe's service is non-official"
      "This reading construes ἐν τοῖς ἀποστόλοις in v. 7 exclusively as 'well regarded by the apostles' and takes διάκονον in v. 1 in the general sense of practical helper rather than an appointed office."
      "ecclesiology.gender.rom16_phoebe_junia_restrictive" (isContested := true),

    -- ==========================================================================
    -- 2. 1 Corinthians
    -- ==========================================================================
    ntReading "R.SE8.1COR7.MARITAL_SYMMETRY" "SRC.SE8.1COR.7.1-16.20-24"
      "Matched clauses assign equal authority over the body to both wife and husband"
      "In v. 4 Paul uses the exact same verb ἐξουσιάζει in mirror order for wife and husband, denying unilateral disposal of one's own body to either spouse."
      "ethics.marriage.1cor7_symmetrical_mutuality",
    ntReading "R.SE8.1COR7.SEIZE_FREEDOM" "SRC.SE8.1COR.7.1-16.20-24"
      "In 7:21 Paul advises enslaved believers to make use of legal freedom if they can gain it"
      "The aorist imperative μᾶλλον χρῆσαι lacks an explicit object; supplying 'freedom' (ἐλευθερία) from the immediately preceding clause ἐλεύθερος γενέσθαι aligns with v. 23 ('do not become slaves of human beings')."
      "ethics.slavery.1cor7_seize_freedom" (isContested := true),
    ntReading "R.SE8.1COR7.REMAIN_IN_CALLING" "SRC.SE8.1COR.7.1-16.20-24"
      "In 7:21 Paul advises enslaved believers to make use of their present status rather than seek change"
      "Supplying 'your present calling in slavery' as the unexpressed object of μᾶλλον χρῆσαι aligns v. 21 with the surrounding refrain in vv. 17, 20, and 24 that each person remain in the condition in which God called them."
      "ethics.slavery.1cor7_remain_in_status" (isContested := true),

    ntReading "R.SE8.1COR9.MISSIONAL_ACCOMMODATION" "SRC.SE8.1COR.9.19-27"
      "Paul adapts his customs to win different hearers while remaining bound to Christ's law"
      "Paul pairs τοῖς πᾶσιν γέγονα πάντα (v. 22) with the explicit boundary μὴ ὢν ἄνομος θεοῦ ἀλλ᾽ ἔννομος Χριστοῦ (v. 21), limiting cultural flexibility by loyalty to Christ."
      "ethics.mission.1cor9_christ_law_accommodation",
    ntReading "R.SE8.1COR9.PRIZE_DISQUALIFICATION" "SRC.SE8.1COR.9.19-27"
      "Adokimos in 9:27 warns of losing the runner's prize rather than final salvation"
      "The image draws on the footrace and wreath of vv. 24-25 (βραβεῖον, στέφανον), reading ἀδόκιμος ('disqualified') as forfeiture of ministerial reward rather than exclusion from salvation."
      "soteriology.perseverance.1cor9_reward_loss" (isContested := true),
    ntReading "R.SE8.1COR9.SALVIFIC_FORFEITURE" "SRC.SE8.1COR.9.19-27"
      "Adokimos in 9:27 warns that lack of self-control risks final rejection"
      "Paul immediately links 9:27 to the wilderness warnings of 1 Corinthians 10:1-12, where Israelites who shared spiritual privileges fell in the desert, reading ἀδόκιμος as a warning of final loss."
      "soteriology.perseverance.1cor9_final_warning" (isContested := true),

    ntReading "R.SE8.1COR11.SOURCE_MUTUALITY" "SRC.SE8.1COR.11.2-16"
      "Kephale denotes origin, v. 5 presupposes women prophesying, and v. 10 affirms a woman's own authority"
      "This reading takes κεφαλή (v. 3) as source or origin (matching ἐκ in vv. 8 and 12), notes that προφητεύουσα in v. 5 assumes women speak publicly in assembly, reads ἐξουσίαν ἔχειν in v. 10 literally as her own authority, and treats vv. 11-12 as mutual dependence."
      "ecclesiology.gender.1cor11_source_mutuality" (isContested := true),
    ntReading "R.SE8.1COR11.ORDERED_HEADSHIP" "SRC.SE8.1COR.11.2-16"
      "Kephale signals ordered authority rooted in Genesis 2 and marked by head covering in assembly"
      "This reading links the three clauses of v. 3 with creation order and purpose in vv. 8-9, taking κεφαλή as authority and ἐξουσίαν in v. 10 as a sign of authority on the woman's head during prayer and prophecy."
      "ecclesiology.gender.1cor11_ordered_headship" (isContested := true),

    ntReading "R.SE8.1COR14.INTERPOLATION_HYPOTHESIS" "SRC.SE8.1COR.14.33B-36"
      "Western manuscript transposition and tension with 11:5 point to an early scribal insertion"
      "Codices Claromontanus (06), 010, and 012 place vv. 34-35 after v. 40, Vaticanus (03) marks the end of v. 33 with a marginal distigme, and a blanket ban on women speaking conflicts with women praying and prophesying in 11:5."
      "ecclesiology.gender.1cor14_interpolation_hypothesis" (isContested := true),
    ntReading "R.SE8.1COR14.QUOTATION_OR_DISRUPTION" "SRC.SE8.1COR.14.33B-36"
      "Verses 34-35 either quote a Corinthian slogan answered in v. 36 or restrain disruptive questioning"
      "Verse 36 opens with the emphatic double question ἢ ἀφ᾽ ὑμῶν ... ἢ εἰς ὑμᾶς μόνους (masculine plural), and v. 35 specifically names asking questions (ἐπερωτάτωσαν) within the surrounding section on orderly weighing of prophecies."
      "ecclesiology.gender.1cor14_quotation_or_situational" (isContested := true),
    ntReading "R.SE8.1COR14.PERMANENT_SILENCE_RULE" "SRC.SE8.1COR.14.33B-36"
      "Verses 34-35 preserve an authentic restriction on women judging prophecies in assembly"
      "No surviving Greek manuscript omits vv. 34-35; this reading keeps NA28's placement after v. 33 and reconciles it with 11:5 by limiting σιγάτωσαν to the public weighing of prophets mentioned in 14:29."
      "ecclesiology.gender.1cor14_permanent_restriction" (isContested := true),

    -- ==========================================================================
    -- 3. 2 Corinthians
    -- ==========================================================================
    ntReading "R.SE8.2COR2.RESTORATIVE_BOUND" "SRC.SE8.2COR.2.5-11"
      "Once majority censure is enough, the assembly must forgive and publicly reaffirm love"
      "Paul declares the rebuke ἱκανόν ('sufficient', v. 6) and tells the assembly to forgive, console, and ratify love (χαρίσασθαι, παρακαλέσαι, κυρῶσαι ἀγάπην, vv. 7-8) so the offender is not swallowed by grief and Satan does not outwit them (v. 11)."
      "ecclesiology.discipline.2cor2_restorative_sufficiency",

    ntReading "R.SE8.2COR9.GENEROSITY_NOT_PROSPERITY" "SRC.SE8.2COR.9.6-15"
      "Giving must be free from compulsion, and God enriches givers so they can share openly"
      "Verse 7 rules out reluctant or pressured gifts (μὴ ἐκ λύπης ἢ ἐξ ἀνάγκης), and v. 11 states the purpose of enrichment explicitly as εἰς πᾶσαν ἁπλότητα ('for all generosity') producing thanksgiving to God."
      "ethics.economics.2cor9_anti_prosperity_generosity" (isContested := true),
    ntReading "R.SE8.2COR9.RECIPROCAL_PROVISION" "SRC.SE8.2COR.9.6-15"
      "The harvest proverb promises real material and spiritual increase in proportion to generous sowing"
      "Verse 6 pairs sparing or bountiful sowing directly with sparing or bountiful reaping (φειδομένως / ἐπ᾽ εὐλογίαις), and vv. 8-10 promise multiplied seed and sufficiency in every way to the giver."
      "ethics.economics.2cor9_reciprocal_provision" (isContested := true),

    -- ==========================================================================
    -- 4. Galatians
    -- ==========================================================================
    ntReading "R.SE8.GAL1.APOSTOLIC_TIMELINE" "SRC.SE8.GAL.1.6-17"
      "Paul grounds his message in divine revelation and an independent post-call timeline"
      "Paul places even himself or an angel under ἀνάθεμα for altering the message (v. 8), states he did not consult flesh and blood (οὐ προσανεθέμην, v. 16), and records going to Arabia and Damascus before visiting Jerusalem (1:17-18)."
      "history.paul.gal1_independent_revelation_timeline",

    ntReading "R.SE8.GAL4.INTRA_JEWISH_POLEMIC" "SRC.SE8.GAL.4.21-31"
      "The Hagar and Sarah allegory targets rival teachers compelling gentile circumcision, not ethnic Israel"
      "Paul addresses gentiles tempted to adopt Mosaic law (4:21) and uses allegorical reasoning on Genesis 16 and 21 so that ἔκβαλε τὴν παιδίσκην (v. 30) aims at the Galatian agitators rather than revoking the promises to Israel affirmed in Romans 11."
      "hermeneutics.israel.gal4_intra_jewish_polemic" (isContested := true),
    ntReading "R.SE8.GAL4.SUPERSESSIONIST_TENSION" "SRC.SE8.GAL.4.21-31"
      "Aligning present Jerusalem with Hagar and slavery places the Sinai covenant under bondage and expulsion"
      "Verse 25 places τῇ νῦν Ἰερουσαλήμ in the same column (συστοιχεῖ) as Hagar and Mount Sinai bearing children for slavery, and v. 30 quotes Genesis 21:10 commanding expulsion of the enslaved woman and her son, diverging sharply from Romans 9-11."
      "hermeneutics.israel.gal4_supersessionist_risk" (isContested := true),

    -- ==========================================================================
    -- 5. Ephesians
    -- ==========================================================================
    ntReading "R.SE8.EPH1.CORPORATE_ELECTION" "SRC.SE8.EPH.1.3-8.11-14"
      "Election is located in Christ as a corporate body entered through hearing and believing"
      "The recurring phrase ἐν αὐτῷ / ἐν ᾧ (vv. 4, 7, 11, 13) frames choosing around Christ as the chosen sphere, and v. 13 states the sequence of hearing the word, believing (πιστεύσαντες), and being sealed with the Spirit."
      "soteriology.election.eph1_corporate_in_christ" (isContested := true),
    ntReading "R.SE8.EPH1.INDIVIDUAL_PREDESTINATION" "SRC.SE8.EPH.1.3-8.11-14"
      "God chose and marked out specific individuals before creation according to his own will"
      "Verse 4 places ἐξελέξατο ἡμᾶς before the world's foundation (πρὸ καταβολῆς κόσμου), and v. 11 ties προορισθέντες ('having been marked out beforehand') directly to the one who works all things according to the counsel of his will."
      "soteriology.election.eph1_unconditional_individual" (isContested := true),

    ntReading "R.SE8.EPH4.MORAL_REPAIR" "SRC.SE8.EPH.4.26-32"
      "Each prohibition is paired with an active habit of restraint, sharing, building up, and forgiving"
      "The imperatives set a sundown limit on anger (v. 26), replace stealing with manual work aimed at sharing with the needy (μεταδιδόναι, v. 28), replace rotten words with speech that builds up (v. 29), and ground mutual forgiveness in God's forgiving act in Christ (v. 32)."
      "ethics.formation.eph4_constructive_repair",

    -- ==========================================================================
    -- 6. Philippians
    -- ==========================================================================
    ntReading "R.SE8.PHIL1.GOSPEL_OVER_EGO" "SRC.SE8.PHIL.1.12-20"
      "Paul rejoices that Christ is proclaimed even when rival preachers act from envy and pretense"
      "Paul acknowledges impure motives (φθόνον, ἔριν, προφάσει, vv. 15, 18) yet isolates the public proclamation itself (Χριστὸς καταγγέλλεται, v. 18) as the ground of his joy."
      "ethics.leadership.phil1_gospel_over_ego",

    ntReading "R.SE8.PHIL2.NON_COMPETITIVE_SYNERGY" "SRC.SE8.PHIL.2.1-4.12-16"
      "God's inward working enables genuine human willing and communal obedience rather than replacing them"
      "The second-person plural imperative κατεργάζεσθε ('work out', v. 12) is immediately grounded by γάρ in God's active presence (θεὸς γάρ ἐστιν ὁ ἐνεργῶν ἐν ὑμῖν, v. 13) within the call to humble unity in vv. 3-4."
      "theology.agency.phil2_non_competitive_synergy" (isContested := true),
    ntReading "R.SE8.PHIL2.MONERGISTIC_CAUSATION" "SRC.SE8.PHIL.2.1-4.12-16"
      "God directly produces both the willing and the acting of believers according to his good pleasure"
      "In v. 13 both articular infinitives (καὶ τὸ θέλειν καὶ τὸ ἐνεργεῖν) stand as direct objects of ὁ ἐνεργῶν, attributing both desire and execution to God's operative action."
      "theology.agency.phil2_monergistic_causation" (isContested := true),

    -- ==========================================================================
    -- 7. Colossians
    -- ==========================================================================
    ntReading "R.SE8.COL3.SUBVERSIVE_ACCOUNTABILITY" "SRC.SE8.COL.3.18-4.1"
      "Addressing dependents directly and binding masters to justice and fairness limits Roman household power"
      "The code speaks directly to wives, children, and enslaved workers as responsible agents, restrains husbands and fathers (3:19, 21), and commands masters to grant τὸ δίκαιον καὶ τὴν ἰσότητα ('what is right and fair', 4:1) under a heavenly Master."
      "ethics.household.col3_subversive_accountability" (isContested := true),
    ntReading "R.SE8.COL3.PATRIARCHAL_ACCOMMODATION" "SRC.SE8.COL.3.18-4.1"
      "Commanding wives to submit and enslaved workers to obey retains existing Roman household hierarchy"
      "Four verses direct enslaved workers to obey their earthly masters in everything (3:22-25) while only one verse addresses masters (4:1), and neither passage commands manumission or removes the subordinate roles of wives and slaves."
      "ethics.household.col3_patriarchal_accommodation" (isContested := true),

    ntReading "R.SE8.COL4.GRACIOUS_OUTSIDER_SPEECH" "SRC.SE8.COL.4.2-6"
      "Steadfast prayer is paired with wise conduct and gracious, discerning answers to outsiders"
      "The imperatives pair devotion to prayer (v. 2) with walking in wisdom toward outsiders (πρὸς τοὺς ἔξω, v. 5) and keeping speech always gracious and seasoned with salt (ἐν χάριτι, ἅλατι ἠρτυμένος, v. 6) so believers know how to answer each individual."
      "ethics.apologetics.col4_gracious_speech",

    -- ==========================================================================
    -- 8. 1 Thessalonians
    -- ==========================================================================
    ntReading "R.SE8.1THESS1.EARLY_KERYGMA" "SRC.SE8.1THESS.1.2-10"
      "The earliest surviving letter already attests turning from idols, resurrection, and expectation of Jesus from heaven"
      "Written c. 50-51 CE, 1:3 pairs work of faith, labor of love, and endurance of hope, and 1:9-10 summarizes the founding proclamation as turning from idols to serve the living God and waiting for the risen Son."
      "history.early_christianity.1thess1_c50_kerygma",

    ntReading "R.SE8.1THESS2.ANTI_EXPLOITATION" "SRC.SE8.1THESS.2.1-12"
      "The senders appeal to public memory of candid speech and night-and-day manual labor without financial demands"
      "Paul denies flattery and greed (κολακείας, πλεονεξίας, v. 5) with 'as you know' (καθὼς οἴδατε) and recalls working night and day so as not to burden anyone financially (πρὸς τὸ μὴ ἐπιβαρῆσαί τινα ὑμῶν, v. 9)."
      "ethics.leadership.1thess2_non_exploitative_ministry",
    ntReading "R.SE8.1THESS2.NEPIOI_INFANTS" "SRC.SE8.1THESS.2.1-12"
      "External manuscript evidence supports nepioi ('infants') as an image of guilelessness"
      "P65, Sinaiticus (01*), Vaticanus (03), Ephraemi (04*), and Claromontanus (06*) read νήπιοι ('infants') in v. 7, printed by NA28 as the harder, better-attested text expressing guileless innocence before the nursing-mother simile."
      "textual.1thess2.nepioi_infants" (isContested := true),
    ntReading "R.SE8.1THESS2.EPIOI_GENTLE" "SRC.SE8.1THESS.2.1-12"
      "Metaphor coherence and secondary witnesses support epioi ('gentle') matching the nursing mother"
      "Alexandrinus (02) and later correctors (01^2, 06^2) read ἤπιοι ('gentle'), fitting the nursing-mother simile (τροφός) in the same clause and explaining νήπιοι as accidental doubling of the final nu of ἐγενήθημεν."
      "textual.1thess2.epioi_gentle" (isContested := true),

    ntReading "R.SE8.1THESS4.DIFFERENTIATED_CARE" "SRC.SE8.1THESS.4.9-12.5.12-18"
      "Quiet manual work accompanies distinct responses to the disorderly, fainthearted, and weak without retaliation"
      "In 4:11-12 Paul urges quiet self-supporting work, in 5:14 he matches three different verbs to three groups (νουθετεῖτε the disorderly, παραμυθεῖσθε the fainthearted, ἀντέχεσθε the weak), and in 5:15 he forbids repaying evil for evil (μὴ ... κακὸν ἀντὶ κακοῦ)."
      "ethics.community.1thess4_5_differentiated_care",

    -- ==========================================================================
    -- 9. 2 Thessalonians
    -- ==========================================================================
    ntReading "R.SE8.2THESS1.RIGHTEOUS_REQUITAL" "SRC.SE8.2THESS.1.3-6"
      "Endurance under affliction serves as a sign of God's righteous judgment repaying oppressors"
      "Growing faith and love under persecution (vv. 3-4) are called an ἔνδειγμα ('indication') of God's righteous judgment (v. 5), assigning repayment (ἀνταποδοῦναι) to God rather than to human retaliation (v. 6)."
      "theodicy.justice.2thess1_divine_vindication",

    ntReading "R.SE8.2THESS2.JUDICIAL_DELUSION" "SRC.SE8.2THESS.2.1-12"
      "God's sending of error in v. 11 responds causally to prior refusal to welcome love of the truth"
      "The phrase καὶ διὰ τοῦτο πέμπει ('and for this reason God sends', v. 11) connects directly to ἀνθ᾽ ὧν τὴν ἀγάπην τῆς ἀληθείας οὐκ ἐδέξαντο ('because they did not receive love of the truth', v. 10), paralleling the causal sequence of Romans 1:24-28."
      "theodicy.epistemology.2thess2_judicial_delusion" (isContested := true),
    ntReading "R.SE8.2THESS2.APOCALYPTIC_TENSION" "SRC.SE8.2THESS.2.1-12"
      "Active divine sending of error exceeds mere permission, and the restrainer remains unidentified in the text"
      "The active verb πέμπει αὐτοῖς ὁ θεὸς ἐνέργειαν πλάνης (v. 11) attributes an active sending of delusion to God, while the neuter and masculine participles τὸ κατέχον (v. 6) and ὁ κατέχων (v. 7) refer to knowledge the original hearers already had ('you know') without naming the restrainer."
      "theodicy.epistemology.2thess2_active_delusion_katechon" (isContested := true),

    ntReading "R.SE8.2THESS3.ANTI_PARASITISM_CARE" "SRC.SE8.2THESS.3.6-15"
      "The work maxim targets willful refusal to work and forbids treating the member as an enemy"
      "Verse 10 uses the volitional verb οὐ θέλει ('is not willing to work') rather than inability, v. 13 warns against growing weary in doing good, and v. 15 explicitly limits communal withdrawal with μὴ ὡς ἐχθρὸν ἡγεῖσθε, ἀλλὰ νουθετεῖτε ὡς ἀδελφόν."
      "ethics.economics.2thess3_willful_refusal_non_hostile" (isContested := true),
    ntReading "R.SE8.2THESS3.WELFARE_DENIAL_MISUSE" "SRC.SE8.2THESS.3.6-15"
      "Isolating v. 10 from its immediate clauses turns a warning against willful idleness into a blanket denial of food"
      "Detaching εἴ τις οὐ θέλει ἐργάζεσθαι μηδὲ ἐσθιέτω (v. 10) from its volitional verb θέλει, from the disorderly refusal described in vv. 6 and 11, and from vv. 13-15 stretches the maxim beyond those who are able but unwilling to work."
      "ethics.economics.2thess3_punitive_work_misuse" (isContested := true),

    -- ==========================================================================
    -- 10. 1 Timothy
    -- ==========================================================================
    ntReading "R.SE8.1TIM2.COMPLEMENTARIAN" "SRC.SE8.1TIM.2.8-15"
      "Verses 12-14 ground a standing restriction on women teaching or exercising authority over men in Genesis 2-3"
      "The prohibition διδάσκειν δὲ γυναικὶ οὐκ ἐπιτρέπω οὐδὲ αὐθεντεῖν ἀνδρός (v. 12) is followed by γάρ ('for') citing the sequence of Adam's creation and Eve's deception (vv. 13-14) rather than a named local dispute."
      "ecclesiology.gender.1tim2_complementarian_norm" (isContested := true),
    ntReading "R.SE8.1TIM2.SITUATIONAL_EPHESUS" "SRC.SE8.1TIM.2.8-15"
      "Present-tense ouk epitrepo and rare authentein address domineering or uninstructed teaching in Ephesus while commanding women to learn"
      "Verse 11 uses the active command μανθανέτω ('let her learn'), v. 12 uses present indicative οὐκ ἐπιτρέπω ('I am not permitting') with the rare verb αὐθεντεῖν (which can denote domineering or acting unilaterally), and the letter addresses false teachers active in Ephesus (1:3-7; 5:13)."
      "ecclesiology.gender.1tim2_situational_ephesian" (isContested := true),
    ntReading "R.SE8.1TIM2.TEKNOGONIA_CRUX" "SRC.SE8.1TIM.2.8-15"
      "Verse 15's phrase dia tes teknogonias permits three distinct grammatical and lexical readings"
      "The definite article in διὰ τῆς τεκνογονίας ('through the childbearing') and the sudden shift from singular σωθήσεται ('she will be saved') to plural ἐὰν μείνωσιν ('if they remain in faith, love, and holiness') leave open whether the phrase refers to maternal calling, safe passage through childbirth, or the birth of the promised child in Genesis 3:15."
      "soteriology.gender.1tim2_teknogonia_crux" (isContested := true),

    ntReading "R.SE8.1TIM6.SLAVERY_ACCOMMODATION" "SRC.SE8.1TIM.6.1-2"
      "Instructions to enslaved believers preserve master-slave service so God's name and teaching are not reviled"
      "Verse 1 directs those under a yoke (ὑπὸ ζυγὸν δοῦλοι) to count masters worthy of all honor lest God's name be reviled, and v. 2 commands those with believing masters to serve all the more (μᾶλλον δουλευέτωσαν) without requesting emancipation."
      "ethics.slavery.1tim6_institutional_accommodation" (isContested := true),
    ntReading "R.SE8.1TIM6.FRATERNAL_TENSION" "SRC.SE8.1TIM.6.1-2"
      "Calling believing masters brothers and the ambiguous final clause create tension within slaveholding relations"
      "Verse 2 calls slaveholders ἀδελφοί ('brothers') alongside the enslaved, and the closing participial clause οἱ τῆς εὐεργεσίας ἀντιλαμβανόμενοι is syntactically ambiguous between masters receiving good service and enslaved believers receiving benefaction from believing masters."
      "ethics.slavery.1tim6_fraternal_benefaction_tension" (isContested := true),

    ntReading "R.SE8.1TIM6.WEALTH_ACCOUNTABILITY" "SRC.SE8.1TIM.6.6-19"
      "Godliness with contentment opposes love of money, and the rich are commanded to share generously"
      "Verse 6 pairs godliness with αὐτάρκεια ('contentment'), v. 10 calls φιλαργυρία ('love of money') a root of all kinds of evils (anarthrous ῥίζα), and vv. 17-18 charge the rich not to be arrogant or trust uncertain wealth but to do good and be ready to share (εὐμεταδότους, κοινωνικούς)."
      "ethics.economics.1tim6_wealth_accountability",

    -- ==========================================================================
    -- 11. 2 Timothy
    -- ==========================================================================
    ntReading "R.SE8.2TIM1.NON_FEARFUL_SPIRIT" "SRC.SE8.2TIM.1.6-14"
      "God gave a spirit of power, love, and self-restraint rather than cowardice to guard the entrusted deposit"
      "Verse 7 contrasts πνεῦμα δειλίας ('spirit of cowardice') with δυνάμεως καὶ ἀγάπης καὶ σωφρονισμοῦ, grounding the command in v. 14 to guard τὴν καλὴν παραθήκην ('the good deposit') through the indwelling Holy Spirit."
      "formation.courage.2tim1_power_love_discipline",

    ntReading "R.SE8.2TIM2.COVENANT_REASSURANCE" "SRC.SE8.2TIM.2.11-19"
      "In v. 13 Christ's enduring faithfulness reassures believers who falter in trust"
      "This reading distinguishes the future deliberate denial of v. 12 (εἰ ἀρνησόμεθα, answered by denial) from human faltering in v. 13 (εἰ ἀπιστοῦμεν), taking ἐκεῖνος πιστὸς μένει ('he remains faithful') as promise despite weakness."
      "soteriology.faithfulness.2tim2_covenant_reassurance" (isContested := true),
    ntReading "R.SE8.2TIM2.FAITHFUL_TO_WARNING" "SRC.SE8.2TIM.2.11-19"
      "In v. 13 Christ's faithfulness means he reliably carries out his warning against unfaithfulness"
      "Reading v. 13 in strict parallel with v. 12b (κἀκεῖνος ἀρνήσεται ἡμᾶς), the clause 'he cannot deny himself' confirms that Christ remains faithful to his own word in both reward and judgment."
      "soteriology.faithfulness.2tim2_judicial_consistency" (isContested := true),
    ntReading "R.SE8.2TIM2.DISCIPLINED_EXPOSITION" "SRC.SE8.2TIM.2.11-19"
      "An approved worker cuts straight the word of truth instead of engaging in harmful word-battles"
      "Verse 15 commands Timothy to present himself δόκιμον ('approved') and ὀρθοτομοῦντα τὸν λόγον τῆς ἀληθείας ('cutting straight the word of truth'), set directly against fruitless disputes about words (v. 14) and spreading error (vv. 16-18)."
      "hermeneutics.integrity.2tim2_straight_exposition",

    ntReading "R.SE8.2TIM4.PATIENT_PREACHING" "SRC.SE8.2TIM.4.1-8"
      "Proclamation and rebuke must be carried out with complete patience rather than shaped to hearers' desires"
      "Verse 2 binds the imperatives ἔλεγξον, ἐπιτίμησον, and παρακάλεσον to the phrase ἐν πάσῃ μακροθυμίᾳ καὶ διδαχῇ ('with all patience and teaching'), contrasting this with hearers accumulating teachers to suit their own desires (v. 3)."
      "ethics.ministry.2tim4_patient_accountability",

    -- ==========================================================================
    -- 12. Titus
    -- ==========================================================================
    ntReading "R.SE8.TITUS1.NON_ABUSIVE_ELDERS" "SRC.SE8.TITUS.1.5-16"
      "Qualifications for elder-overseers disqualify arrogance, quick anger, violence, and greed for dishonest gain"
      "The passage shifts interchangeably from πρεσβυτέρους (v. 5) to τὸν ἐπίσκοπον (v. 7) as God's steward and lists five negated disqualifications: μὴ αὐθάδη, μὴ ὀργίλον, μὴ πάροινον, μὴ πλήκτην, μὴ αἰσχροκερδῆ."
      "ecclesiology.leadership.titus1_non_abusive_elders",
    ntReading "R.SE8.TITUS1.RHETORICAL_INSIDER_POLEMIC" "SRC.SE8.TITUS.1.5-16"
      "Quoting a Cretan poet targets specific local deceptive teachers with the aim of restoring them in faith"
      "Verses 10-11 identify the target as rebellious talkers upsetting households for dishonest gain, and v. 13 pairs the sharp rebuke (ἔλεγχε αὐτοὺς ἀποτόμως) with the stated purpose ἵνα ὑγιαίνωσιν ἐν τῇ πίστει ('so that they may be sound in the faith')."
      "hermeneutics.rhetoric.titus1_insider_polemic" (isContested := true),
    ntReading "R.SE8.TITUS1.ETHNIC_STEREOTYPE_RISK" "SRC.SE8.TITUS.1.5-16"
      "Endorsing Epimenides's sweeping line about Cretans introduces a broad ethnic generalization into the letter"
      "Verse 12 quotes the hexameter Κρῆτες ἀεὶ ψεῦσται, κακὰ θηρία, γαστέρες ἀργαί ('Cretans are always liars, evil beasts, lazy bellies') and v. 13 follows it directly with ἡ μαρτυρία αὕτη ἐστὶν ἀληθής ('this testimony is true'), making the wording sweep across all Cretans."
      "ethics.prejudice.titus1_ethnic_stereotype_hazard" (isContested := true),

    ntReading "R.SE8.TITUS2.CIVIC_CREDIBILITY" "SRC.SE8.TITUS.2.1-10"
      "Household directives for younger women and enslaved believers aim to prevent outsiders from reviling God's word"
      "Both sections end with explicit purpose clauses concerning outside observers: ἵνα μὴ ὁ λόγος τοῦ θεοῦ βλασφημῆται (v. 5) and ἵνα τὴν διδασκαλίαν τὴν τοῦ σωτῆρος ἡμῶν θεοῦ κοσμῶσιν (v. 10)."
      "ethics.household.titus2_civic_credibility" (isContested := true),
    ntReading "R.SE8.TITUS2.DOMESTIC_SUBORDINATION_CRITIQUE" "SRC.SE8.TITUS.2.1-10"
      "Directing younger women to home work and submission and enslaved workers to compliance keeps Roman domestic hierarchy intact"
      "Verse 5 assigns younger women to be οἰκουργούς ('working at home') and ὑποτασσομένας τοῖς ἰδίοις ἀνδράσιν, and v. 9 directs enslaved believers to submit in everything without talking back (μὴ ἀντιλέγοντας), standing in tension with Galatians 3:28."
      "ethics.household.titus2_subordination_tension" (isContested := true),

    ntReading "R.SE8.TITUS3.MERCY_CIVIC_GENTLENESS" "SRC.SE8.TITUS.3.1-8"
      "Gentleness toward all people follows from remembering that believers themselves were rescued by mercy, not righteous deeds"
      "Verse 2 commands showing all gentleness toward all people (πᾶσαν ἐνδεικνυμένους πραΰτητα πρὸς πάντας ἀνθρώπους), and vv. 3-5 ground this in their own former disobedience and rescue κατὰ τὸ αὐτοῦ ἔλεος ('according to his mercy') rather than works."
      "ethics.civic.titus3_mercy_grounded_gentleness",

    -- ==========================================================================
    -- 13. Philemon
    -- ==========================================================================
    ntReading "R.SE8.PHLM1.PUBLIC_ACCOUNTABILITY" "SRC.SE8.PHLM.1-7"
      "Addressing Apphia, Archippus, and the house assembly places the request for Onesimus before the whole congregation"
      "The opening address names Apphia the sister, Archippus, and τῇ κατ᾽ οἶκόν σου ἐκκλησίᾳ ('the assembly in your house', v. 2), making Philemon's response a matter heard aloud by the entire gathered church."
      "ecclesiology.accountability.phlm1_public_house_church",

    ntReading "R.SE8.PHLM22.RELATIONAL_FOLLOWTHROUGH" "SRC.SE8.PHLM.22-25"
      "Asking Philemon to prepare lodging ties the appeal for Onesimus to Paul's expected personal visit"
      "Immediately after appealing for Onesimus, Paul issues the singular imperative ἑτοίμαζέ μοι ξενίαν ('prepare a guest room for me', v. 22) and expresses hope to be granted back through the plural assembly's prayers (ὑμῶν, ὑμῖν)."
      "ethics.accountability.phlm22_imminent_visit",

    -- ==========================================================================
    -- 14. Hebrews
    -- ==========================================================================
    ntReading "R.SE8.HEB1.PS45_AND_PS102_APPLIED_TO_SON" "SRC.SE8.HEB.1.5-14"
      "The writer applies the royal throne and the founding of the earth to the Son"
      "The introduction πρὸς δὲ τὸν υἱόν governs the royal psalm in vv. 8-9. The coordinating καί in v. 10 adds Psalm 102 under that introduction. The next question about an angel begins in v. 13."
      "christology.heb1.royal_and_creator_psalms",
    ntReading "R.SE8.HEB1.ROYAL_NOMINATIVE_VS_VOCATIVE_PARSE" "SRC.SE8.HEB.1.5-14"
      "The opening throne clause permits competing grammatical readings"
      "Taking ὁ θεός as a nominative used in address yields 'Your throne, O God'. Taking it as the subject of a verbless clause yields 'God is your throne'. In both readings the royal figure remains the addressee of the psalm."
      "philology.heb1.throne_clause_syntax" (isContested := true),

    ntReading "R.SE8.HEB3.COMMUNAL_GUARD" "SRC.SE8.HEB.3.7-19"
      "Daily mutual exhortation protects members from being hardened by sin's deceit"
      "Verse 13 commands παρακαλεῖτε ἑαυτοὺς καθ᾽ ἑκάστην ἡμέραν ('exhort one another each day') specifically ἵνα μὴ σκληρυνθῇ τις ἐξ ὑμῶν ἀπάτῃ τῆς ἁμαρτίας ('so that none of you may be hardened by the deceit of sin'), answering the warning of turning away from the living God in v. 12."
      "ecclesiology.formation.heb3_daily_mutual_exhortation",
    ntReading "R.SE8.HEB3.REAL_APOSTASY_WARNING" "SRC.SE8.HEB.3.7-19"
      "The conditional clause and wilderness example warn believers that unbelief can forfeit promised rest"
      "Verse 14 qualifies participation in Christ with ἐάνπερ ... μέχρι τέλους βεβαίαν κατάσχωμεν ('if indeed we hold firm to the end'), and v. 19 concludes from Psalm 95 that the wilderness generation could not enter δι᾽ ἀπιστίαν ('because of unbelief')."
      "soteriology.perseverance.heb3_real_apostasy_risk" (isContested := true),
    ntReading "R.SE8.HEB3.AUTHENTICITY_TEST" "SRC.SE8.HEB.3.7-19"
      "Holding firm to the end demonstrates who has genuinely become a sharer in Christ"
      "Verse 14 uses the perfect indicative μέτοχοι γὰρ τοῦ Χριστοῦ γεγόναμεν ('for we have become sharers in Christ'), supporting a reading of the ἐάνπερ clause as the visible evidence of an already completed standing rather than its reversal."
      "soteriology.perseverance.heb3_evidential_test" (isContested := true),

    ntReading "R.SE8.HEB8.CULTIC_OBSOLESCENCE" "SRC.SE8.HEB.8.6-13"
      "Growing old and near vanishing refers to the earthly priestly sanctuary while Jeremiah's covenant stays addressed to Israel and Judah"
      "Verse 6 frames the comparison around priestly service (λειτουργία) and the earthly tent (8:1-5), while v. 8 quotes Jeremiah 31:31 verbatim promising the new covenant explicitly ἐπὶ τὸν οἶκον Ἰσραὴλ καὶ ἐπὶ τὸν οἶκον Ἰούδα."
      "hermeneutics.israel.heb8_cultic_priesthood_scope" (isContested := true),
    ntReading "R.SE8.HEB8.SUPERSESSIONIST_TENSION" "SRC.SE8.HEB.8.6-13"
      "Calling the first covenant obsolete and near vanishing stands in tension with Romans 11's irrevocable gifts"
      "Verse 13 states that by saying 'new' God πεπαλαίωκεν τὴν πρώτην ('has made the first obsolete') and calls what is growing old and aging ἐγγὺς ἀφανισμοῦ ('near vanishing'), phrasing broader than ritual details alone and in tension with Romans 11:29."
      "hermeneutics.israel.heb8_supersessionist_tension" (isContested := true),

    -- ==========================================================================
    -- 15. James
    -- ==========================================================================
    ntReading "R.SE8.JAS4.DESIRE_CONFLICT_DIAGNOSIS" "SRC.SE8.JAS.4.1-12"
      "Community fights arise from warring inner cravings, and judging a neighbor usurps the one Lawgiver"
      "Verse 1 traces πόλεμοι and μάχαι directly to ἡδονῶν ὑμῶν τῶν στρατευομένων ἐν τοῖς μέλεσιν ὑμῶν ('your cravings waging war in your members'), vv. 6-7 call for humility before God, and v. 12 challenges the judge with εἷς ἐστιν [ὁ] νομοθέτης καὶ κριτής ... σὺ δὲ τίς εἶ, ὁ κρίνων τὸν πλησίον;"
      "ethics.conflict.jas4_desire_and_non_judgment",

    ntReading "R.SE8.JAS5.SACRAMENTAL_HEALING" "SRC.SE8.JAS.5.13-20"
      "Elders anointing with oil in the Lord's name functions as an appointed healing rite"
      "Verse 14 directs the sick person to summon τοὺς πρεσβυτέρους τῆς ἐκκλησίας to pray and anoint with oil ἐν τῷ ὀνόματι τοῦ κυρίου, and v. 15 links that act to ἡ εὐχὴ τῆς πίστεως σώσει τὸν κάμνοντα ('the prayer of faith will save or heal the sick person')."
      "ecclesiology.healing.jas5_sacramental_anointing" (isContested := true),
    ntReading "R.SE8.JAS5.MEDICINAL_PASTORAL_CARE" "SRC.SE8.JAS.5.13-20"
      "Applying oil reflects ordinary medicinal care paired with communal prayer and mutual confession"
      "The verb ἀλείφω ('rub or anoint with oil') was commonly used for everyday olive-oil treatment in first-century care, and v. 16 widens the practice to the whole assembly through ἐξομολογεῖσθε οὖν ἀλλήλοις τὰς ἁμαρτίας καὶ εὔχεσθε ὑπὲρ ἀλλήλων."
      "ecclesiology.healing.jas5_medicinal_pastoral_care" (isContested := true),
    ntReading "R.SE8.JAS5.RESTORATIVE_RESCUE" "SRC.SE8.JAS.5.13-20"
      "Turning a wandering member back aims at saving a life from death rather than permanent exclusion"
      "The letter closes in v. 20 by promising that ὁ ἐπιστρέψας ἁμαρτωλὸν ἐκ πλάνης ὁδοῦ αὐτοῦ ('the one who turns back a sinner from the error of his way') will save a soul from death and cover a multitude of sins."
      "ecclesiology.discipline.jas5_restorative_turning",

    -- ==========================================================================
    -- 16. 1 Peter
    -- ==========================================================================
    ntReading "R.SE8.1PET2.NON_RETALIATORY_SURVIVAL" "SRC.SE8.1PET.2.18-20"
      "Addressing household servants directly grants them moral standing before God while naming masters' violence as unjust"
      "Verse 18 speaks directly to οἰκέται ('household servants') as accountable hearers acting διὰ συνείδησιν θεοῦ ('because of consciousness of God', v. 19), while calling harsh masters σκολιοῖς ('crooked') and the beating πάσχων ἀδίκως ('suffering unjustly')."
      "ethics.slavery.1pet2_non_retaliatory_agency" (isContested := true),
    ntReading "R.SE8.1PET2.ABUSE_COERCION_HAZARD" "SRC.SE8.1PET.2.18-20"
      "Calling endurance of unjust beatings charis para theoi can press vulnerable people to remain under violence"
      "In vv. 18 and 20 the text commands submission even τοῖς σκολιοῖς ('to the crooked') and calls enduring beatings while doing good τοῦτο χάρις παρὰ θεῷ ('this is favor/credit with God'), offering no exit instruction for abused household servants."
      "ethics.slavery.1pet2_redemptive_suffering_hazard" (isContested := true),

    ntReading "R.SE8.1PET3.COHEIR_DIGNITY" "SRC.SE8.1PET.3.1-7"
      "Husbands are bound to live with wives according to knowledge and honor them as co-heirs lest prayer be hindered"
      "Verse 7 instructs husbands συνοικοῦντες κατὰ γνῶσιν ('living together according to knowledge'), ἀπονέμοντες τιμήν ('bestowing honor'), naming wives συγκληρονόμοις χάριτος ζωῆς ('co-heirs of the grace of life'), and warning εἰς τὸ μὴ ἐγκόπτεσθαι τὰς προσευχὰς ὑμῶν."
      "ethics.marriage.1pet3_coheir_accountability" (isContested := true),
    ntReading "R.SE8.1PET3.PATRIARCHAL_TENSION" "SRC.SE8.1PET.3.1-7"
      "Citing Sarah calling Abraham lord and calling the wife a weaker vessel preserves unequal household roles"
      "Verse 1 instructs wives to submit to their own husbands, v. 6 cites Sarah's obedience κύριον αὐτὸν καλοῦσα ('calling him lord'), and v. 7 describes the woman as ἀσθενεστέρῳ σκεύει ('a weaker vessel'), retaining asymmetric status terms."
      "ethics.marriage.1pet3_patriarchal_tension" (isContested := true),

    -- ==========================================================================
    -- 17. 2 Peter
    -- ==========================================================================
    ntReading "R.SE8.2PET3.PATIENCE_SALVATION" "SRC.SE8.2PET.3.14-18"
      "Delay in the Lord's coming is interpreted as patience giving time for salvation"
      "The imperative τὴν τοῦ κυρίου ἡμῶν μακροθυμίαν σωτηρίαν ἡγεῖσθε ('count the patience of our Lord as salvation', v. 15) directly answers the scoffers' question about the delayed promise in 3:4 and 3:9."
      "theodicy.eschatology.2pet3_patience_as_salvation",
    ntReading "R.SE8.2PET3.EARLY_PAULINE_CANON" "SRC.SE8.2PET.3.14-18"
      "Verse 16 testifies that a group of Paul's letters was already read alongside other Scriptures while prone to distortion"
      "The author writes ἐν πάσαις ἐπιστολαῖς ('in all his letters'), notes that some matters in them are δυσνόητά τινα ('hard to understand'), and states that unlearned and unstable people twist them ὡς καὶ τὰς λοιπὰς γραφάς ('as also the other Scriptures')."
      "canon.scripture.2pet3_early_pauline_status" (isContested := true),
    ntReading "R.SE8.2PET3.LATER_CANON_DEVELOPMENT" "SRC.SE8.2PET.3.14-18"
      "Referring to all of Paul's letters as a known collection alongside Scripture suggests composition after Peter's lifetime"
      "Grouping ἐν πάσαις ἐπιστολαῖς ('all his letters') together with τὰς λοιπὰς γραφάς ('the other Scriptures', v. 16) presupposes a circulated Pauline collection that many historians place in the late first or early second century rather than the 60s CE."
      "canon.scripture.2pet3_later_pseudepigraphy_hypothesis" (isContested := true),

    -- ==========================================================================
    -- 18. 1 John
    -- ==========================================================================
    ntReading "R.SE8.1JOHN2.WORLD_DISORDERED_SYSTEM" "SRC.SE8.1JOHN.2.15-23"
      "The world that believers must not love is defined by craving and boastful pride, not material creation"
      "Verse 16 immediately specifies πᾶν τὸ ἐν τῷ κόσμῳ ('all that is in the world') as ἡ ἐπιθυμία τῆς σαρκός, ἡ ἐπιθυμία τῶν ὀφθαλμῶν, and ἡ ἀλαζονεία τοῦ βίου ('craving of the flesh, craving of the eyes, and boastfulness about possessions')."
      "ethics.world.1john2_disordered_system",
    ntReading "R.SE8.1JOHN2.SECESSIONIST_ANTICHRISTS" "SRC.SE8.1JOHN.2.15-23"
      "Antichrist in 1 John names former community members who departed and denied Jesus as the Christ"
      "Verse 19 links the present antichrists to ἐξ ἡμῶν ἐξῆλθαν ('they went out from us'), and v. 22 defines ὁ ἀντίχριστος directly as ὁ ἀρνούμενος τὸν πατέρα καὶ τὸν υἱόν ('the one who denies the Father and the Son')."
      "christology.heresy.1john2_secessionist_antichrists" (isContested := true),
    ntReading "R.SE8.1JOHN2.ESCHATOLOGICAL_TYPOLOGY" "SRC.SE8.1JOHN.2.15-23"
      "Present false teachers foreshadow a coming singular antichrist already known to the hearers"
      "Verse 18 distinguishes what the hearers heard about a singular figure ('antichrist is coming', ἀντίχριστος ἔρχεται) from the many antichrists who have now appeared as a sign of the 'last hour'."
      "eschatology.antichrist.1john2_typological_forerunners" (isContested := true),

    -- ==========================================================================
    -- 19. 2 John
    -- ==========================================================================
    ntReading "R.SE8.2JOHN1.TRUTH_GROUNDED_LOVE" "SRC.SE8.2JOHN.1.1-3"
      "The elder binds mutual love directly to the truth that abides in the community"
      "Four repetitions of ἀλήθεια in vv. 1-3 frame affection explicitly as ἀγαπῶ ἐν ἀληθείᾳ (v. 1), grounded διὰ τὴν ἀλήθειαν τὴν μένουσαν ἐν ἡμῖν (v. 2), and closed with ἐν ἀληθείᾳ καὶ ἀγάπῃ (v. 3)."
      "ecclesiology.fellowship.2john1_truth_and_love",
    ntReading "R.SE8.2JOHN1.CORPORATE_CHURCH" "SRC.SE8.2JOHN.1.1-3"
      "Elect lady and her children personifies a local congregation and its members"
      "Immediately after feminine ἐκλεκτῇ κυρίᾳ (v. 1) the sentence shifts to masculine plural οὓς ('whom'), uses plural verbs throughout vv. 6-12, and ends with greetings from the children of 'your elect sister' in v. 13."
      "ecclesiology.addressee.2john1_corporate_church" (isContested := true),
    ntReading "R.SE8.2JOHN1.INDIVIDUAL_PATRONESS" "SRC.SE8.2JOHN.1.1-3"
      "Elect lady addresses a specific woman hosting a household assembly together with her children"
      "The noun κυρία was a standard polite address to a woman (or a personal name, like Eklekte), giving 2 John a named individual recipient parallel to Gaius in 3 John 1."
      "ecclesiology.addressee.2john1_individual_patroness" (isContested := true),

    ntReading "R.SE8.2JOHN10.PLATFORM_BOUNDARY" "SRC.SE8.2JOHN.1.10-13"
      "Refusing house entry and greeting denies hosting and congregational sponsorship to traveling teachers who reject this teaching"
      "In a house-church setting where hosting traveling teachers and sending them onward (compare 3 John 5-8) funded and endorsed their work, refusing εἰς οἰκίαν and χαίρειν (v. 10) avoids sharing in their deeds (κοινωνεῖ τοῖς ἔργοις αὐτοῦ τοῖς πονηροῖς, v. 11)."
      "ecclesiology.boundaries.2john10_platform_sponsorship" (isContested := true),
    ntReading "R.SE8.2JOHN10.SHUNNING_HAZARD" "SRC.SE8.2JOHN.1.10-13"
      "Forbidding even a greeting sets a stark personal boundary in tension with commands to love enemies"
      "The clause καὶ χαίρειν αὐτῷ μὴ λέγετε ('and do not say greeting to him', v. 10) uses the ordinary Greek word for greeting without an explicit qualifier limiting it to formal commissioning, creating tension with Matthew 5:44-47."
      "ethics.boundaries.2john10_sectarian_shunning_hazard" (isContested := true),

    -- ==========================================================================
    -- 20. 3 John
    -- ==========================================================================
    ntReading "R.SE8.3JOHN1.NON_EXPLOITATIVE_MISSION" "SRC.SE8.3JOHN.1-8"
      "Believers ought to support traveling workers precisely because they took nothing from outsiders"
      "Verse 7 explains that the travelers went out for the Name μηδὲν λαμβάνοντες ἀπὸ τῶν ἐθνικῶν ('taking nothing from Gentiles'), grounding the obligation in v. 8: ἡμεῖς οὖν ὀφείλομεν ὑπολαμβάνειν τοὺς τοιούτους so as to become fellow workers for the truth."
      "ethics.mission.3john1_non_exploitative_support",

    ntReading "R.SE8.3JOHN12.MULTI_WITNESS_TRUST" "SRC.SE8.3JOHN.12-15"
      "Demetrius is commended by multiple witnesses, and the elder prefers face-to-face speech and greetings by name"
      "Verse 12 joins three testimonies for Demetrius (ὑπὸ πάντων, ὑπὸ αὐτῆς τῆς ἀληθείας, and ἡμεῖς δὲ μαρτυροῦμεν), followed by the hope to speak στόμα πρὸς στόμα (v. 14) and greet the friends κατ᾽ ὄνομα (v. 15) in contrast to Diotrephes's exclusions (vv. 9-10)."
      "ecclesiology.accountability.3john12_multi_witness_trust",

    -- ==========================================================================
    -- 21. Jude
    -- ==========================================================================
    ntReading "R.SE8.JUDE1.NON_CANONICAL_TRUTH_CITATION" "SRC.SE8.JUDE.1-6.8-16"
      "Jude quotes 1 Enoch 1:9 and alludes to the Moses-body tradition as known true statements without canonizing the whole book"
      "Quoting 1 Enoch 1:9 in vv. 14-15 and mentioning Michael's dispute over Moses's body in v. 9 resembles New Testament citations of Greek poets (Acts 17:28; 1 Corinthians 15:33; Titus 1:12), endorsing the quoted statement rather than an entire source work."
      "canon.scripture.jude_non_canonical_citation" (isContested := true),
    ntReading "R.SE8.JUDE1.CANON_BOUNDARY_AND_IESOUS_CRUX" "SRC.SE8.JUDE.1-6.8-16"
      "Calling Enoch's words prophecy raises canon questions, while v. 5's Iesous variant names Jesus as the Exodus deliverer"
      "Verse 14 introduces 1 Enoch 1:9 with the verb προεφήτευσεν ('prophesied'), and in v. 5 Alexandrinus (02) and Vaticanus (03) read Ἰησοῦς ('Jesus saved a people out of Egypt', printed by NA28) against κύριος (01) and θεὸς Χριστός (P72)."
      "canon.christology.jude_enoch_and_iesous_crux" (isContested := true),

    ntReading "R.SE8.JUDE17.KEEPING_AND_BEING_KEPT" "SRC.SE8.JUDE.17-21.24-25"
      "The closing links the command to keep oneself in God's love with praise to God who can guard believers without stumbling"
      "Verse 21 centers on the imperative ἑαυτοὺς ἐν ἀγάπῃ θεοῦ τηρήσατε ('keep yourselves in the love of God'), framed by building up in faith, praying in the Spirit, and waiting for mercy, while v. 24 praises τῷ δὲ δυναμένῳ φυλάξαι ὑμᾶς ἀπταίστους."
      "soteriology.perseverance.jude_keeping_and_kept",

    -- ==========================================================================
    -- 22. Revelation
    -- ==========================================================================
    ntReading "R.SE8.REV6.DEFERRED_DIVINE_VINDICATION" "SRC.SE8.REV.6.9-11"
      "The slaughtered witnesses' cry echoes lament psalms and leaves judgment to the sovereign Lord's timing"
      "The question Ἕως πότε, ὁ δεσπότης ... οὐ κρίνεις καὶ ἐκδικεῖς τὸ αἷμα ἡμῶν (v. 10) echoes Genesis 4:10 and Psalm 79:5, 10, addressing God as judge rather than calling for human retaliation, and v. 11 tells them to rest (ἀναπαύσονται) until the number of slain fellow servants is complete."
      "theodicy.justice.rev6_deferred_divine_vindication" (isContested := true),
    ntReading "R.SE8.REV6.IMPRECATORY_AND_SOUL_TENSION" "SRC.SE8.REV.6.9-11"
      "Calling for blood to be avenged contrasts with prayers of forgiveness, and 'souls beneath the altar' admits literal or sacrificial readings"
      "The plea ἐκδικεῖς τὸ αἷμα ἡμῶν (v. 10) contrasts with Jesus's and Stephen's prayers for their killers (Luke 23:34; Acts 7:60), while τὰς ψυχὰς ... ὑποκάτω τοῦ θυσιαστηρίου (v. 9) is read either as conscious disembodied persons or as sacrificial imagery of life-blood poured at the altar base (Leviticus 4:7)."
      "theodicy.eschatology.rev6_imprecation_and_intermediate_state" (isContested := true)
  ]

/-- Every source ID in `se8EpistlesRevSources` is non-empty and unique. -/
theorem se8EpistlesRevSources_valid : sourceIdsValid se8EpistlesRevSources = true := by decide

/-- Every reading in `se8EpistlesRevReadings` has a unique non-empty ID and resolves to a source in `se8EpistlesRevSources`. -/
theorem se8EpistlesRevReadings_valid :
    readingsValid se8EpistlesRevSources se8EpistlesRevReadings = true := by decide

/-- Exact counts of primary passages and reading options. -/
theorem se8EpistlesRevSources_count : se8EpistlesRevSources.length = 72 ∧ se8EpistlesRevReadings.length = 104 := by decide

end DDF.Sources
