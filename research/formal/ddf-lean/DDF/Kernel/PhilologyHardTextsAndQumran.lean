import DDF.Kernel.PhilologySchema

/-!
# Original-Language Philological Dossiers: Hard Texts, Qumran, and Epigraphic Anchors

Twenty Stage 1 dossiers (`PHIL.HTQ.001` through `PHIL.HTQ.020`) examine the wording of
biblical and historical texts alongside manuscript, inscriptional, and archaeological evidence.

1. Song of Moses across `4QDeut^j`, `4QDeut^q`, MT, and Old Greek (Deuteronomy 32:8-9, 32:43).
2. Escaped-slave anti-extradition asylum law (Deuteronomy 23:15-16; 15:1-11).
3. Condemnation of slave-traders (`andrapodistais`, 1 Timothy 1:8-11) and Philemon 8-21.
4. Sacred ban (`herem`) warfare rhetoric vs. literal conquest tension (Deuteronomy 7:1-9).
5. Constitutional monarchy limits and royal extraction inventory (Deuteronomy 17:14-20; 1 Samuel 8:6-18).
6. Independent prophetic confrontation and written-Torah institutional audit (2 Samuel 12:1-14; 2 Kings 22:8-13).
7. Talionic proportionality ceiling and c. 600 BCE Ketef Hinnom Priestly Blessing (Exodus 21:22-25; Numbers 6:24-26).
8. Democratization of the prophetic Spirit across gender and servile status (Joel 2:28-32; Acts 2:22-36).
9. Canonical repudiation of mechanical prosperity retribution (Psalm 73; Ecclesiastes 9:11-12).
10. Bounded civil obedience, public persuasion, and the Gallio Delphi Inscription (Acts 5:29; 17:22-31).
11. Western transposition of 1 Corinthians 14:34-35 (vs. 11:5) and table equity (1 Corinthians 11:17-34).
12. Incarnational truth boundary (2 John 7-11), Diotrephes' gatekeeping (3 John 9-11), and Melito's Peri Pascha.
13. Siege surrender, the ban, and the protection of fruit trees in Deuteronomy 20:10-20.
14. The Amalek command and obedience in 1 Samuel 15:1-23.
15. Moses' orders concerning the Midianite captives in Numbers 31:7-18.
16. El Shaddai and YHWH in Genesis 17 and Exodus 6 alongside Deir 'Alla and Soleb.
17. Incomparability in Exodus 15, the Decalogue prologue, and the blessings at Kuntillet Ajrud.
18. The Jerusalem visit to Cephas and James in Galatians 1:18-24.
19. Ananus and the execution of James in Josephus, Antiquities 20.200.
20. The scope of the Merneptah, Elephantine, Yehohanan, Magdala, Epidaurus, and Athanasius witnesses.

Hebrew citations follow the Leningrad Codex (BHS/WLC 4.20) alongside the cited Qumran and
epigraphic editions. New Testament Greek citations follow NA28/SBLGNT. In the mixed-source
dossier `PHIL.HTQ.020`, `.greek` identifies the Epidaurus inscriptions and the festal letter.
The stele is Egyptian and the papyri are Aramaic. Each `formalWitnessTheorem` names a proved
theorem in a `DDF` module.
-/

namespace DDF.Kernel

open DDF.Sources

private def songOfMosesQumranVariants : PhilologicalDossier where
  dossierId := "PHIL.HTQ.001"
  hingeOrDomain := "Qumran textual criticism of the Song of Moses and divine-council vs. monotheism"
  title := "Deuteronomy 32:8-9 and 32:43 across 4QDeut^j (bny elohim), 4QDeut^q, MT, and Old Greek"
  sourceIds :=
    [ "SRC.OT.TH.DEUT.32.4-39"
    , "SRC.HISC.4QDEUTJ.32.8"
    , "SRC.HISC.4QDEUTQ.32.43"
    ]
  language := .hebrew
  originalPhrase :=
    "בְּהַנְחֵל עֶלְיוֹן גּוֹיִם ... יַצֵּב גְּבֻלֹת עַמִּים לְמִסְפַּר בְּנֵי אֱלוֹהִים [4Q37] / בְּנֵי יִשְׂרָאֵל [MT] ... הַרְנִינוּ שָׁמַיִם עִמּוֹ וְהִשְׁתַּחֲווּ לוֹ כָּל־אֱלֹהִים [4Q44]"
  transliteration :=
    "bəhanḥēl ʿelyôn gôyim ... yaṣṣēb gəbūlōt ʿammîm ləmispar bənê ʾĕlōhîm [4Q37] / bənê yiśrāʾēl [MT] ... harnînû šāmayim ʿimmô wəhištaḥăwû lô kol-ʾĕlōhîm [4Q44]"
  morphologicalAndSyntacticAnalysis :=
    "In Deuteronomy 32:8, the Hiphil infinitive construct בְּהַנְחֵל ('when Elyon gave the \
    nations their inheritance') governs Hiphil imperfect יַצֵּב ('he fixed the boundaries of \
    peoples') modified by prepositional construct לְמִסְפַּר ('according to the number of'). \
    Here Qumran scroll 4QDeut^j (4Q37, Col. XII frag. 34 line 14) preserves plene בני אלוהים \
    ('sons of God'), whereas the Masoretic Text reads בְּנֵי יִשְׂרָאֵל ('sons of Israel'). \
    Verse 9 immediately declares כִּי חֵלֶק יְהוָה עַמּוֹ ('for YHWH's portion is his people'): \
    syntactically, עֶלְיוֹן ('Most High') and יְהוָה can stand in synonymous poetic parallelism \
    for the single supreme God (compare Gen 14:22; Num 24:16; Ps 7:18; 47:3; 83:19), framed \
    inside a song that opens with the Rock's blameless justice (הַצּוּר תָּמִים פָּעֳלוֹ, 32:4) \
    and climaxes in explicit monotheistic exclusivity (אֲנִי אֲנִי הוּא וְאֵין אֱלֹהִים עִמָּדִי, \
    'there is no god beside me', 32:39). Alternatively, historical-critical scholars debate \
    whether 32:8-9 reflects an older West Semitic tiered pantheon stratum subsequently integrated \
    into Yahwistic monotheism. At 32:43, Qumran scroll 4QDeut^q (4Q44, frag. 5 ii lines 6-7) \
    pairs Hiphil imperative הרנינו שמים עמו ('rejoice, O heavens, with him', line 6) with \
    Hishtaphel imperative והשתחוו לו כל אלהים ('and bow down to him, all gods / divine beings', \
    line 7), producing a six-colon conclusion intermediate between four-colon MT and eight-colon LXX."
  secondTempleAndManuscriptEvidence :=
    "Strict scroll attribution and version collation are mandatory: the Qumran Hebrew witness to \
    Deuteronomy 32:8 is 4QDeut^j (4Q37, ca. 50 CE Herodian script, DJD XIV pp. 75-91), NOT \
    4QDeut^q (4Q44, late 1st c. BCE to early 1st c. CE, DJD XIV pp. 137-142), which preserves \
    only Deuteronomy 32:37-43. At 32:8, 4Q37's בני אלוהים agrees independently with the \
    first-century BCE Old Greek papyrus Rahlfs 848 (P.Fouad 266b, reading υἱῶν θεοῦ, adopted by \
    Wevers in the Gottingen Septuagint), whereas later LXX codices (B, A) harmonize to ἀγγέλων \
    θεοῦ ('angels of God') and MT/Samaritan Pentateuch read 'sons of Israel' (linking the 70 \
    nations of Genesis 10 to the 70 descendants of Jacob in Genesis 46:27, echoed in Targum \
    Pseudo-Jonathan). At 32:43, three textual forms must be collated separately: (1) 4Q44 frag. \
    5 ii preserves the opening colon on line 6 (הרנינו שמים עמו) and the heavenly-worship colon \
    on line 7 (והשתחוו לו כל אלהים) inside a six-colon Hebrew text; (2) Old Greek LXX Deut 32:43 \
    (Gottingen critical text) expands to eight cola and distinguishes υἱοὶ θεοῦ in the worship \
    clause (καὶ προσκυνησάτωσαν αὐτῷ πάντες υἱοὶ θεοῦ) from ἄγγελοι θεοῦ in the adjacent \
    exhortation (καὶ ἐνισχυσάτωσαν αὐτῷ πάντες ἄγγελοι θεοῦ); and (3) Hebrews 1:6 separately \
    quotes καὶ προσκυνησάτωσαν αὐτῷ πάντες ἄγγελοι θεοῦ (aligning with the ἄγγελοι θεοῦ wording \
    attested in Odes 2:43 and a branch of Greek manuscripts). Together these witnesses prove a \
    pre-Christian Hebrew Vorlage behind the heavenly-worship colon while documenting pluriform \
    Second-Temple Hebrew and Greek transmission."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.HTQ001.R1"
        readingLabel := "4QDeut^q (4Q44) is the Qumran manuscript that attests 'sons of God' in Deuteronomy 32:8"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "4QDeut^q (4Q44) preserves only Deuteronomy 32:37-43 and does not contain verse 8; \
          Deuteronomy 32:8's בני אלוהים is attested by 4QDeut^j (4Q37) alongside Old Greek \
          papyrus Rahlfs 848." }
    , { readingId? := some "R.PHIL.HTQ001.R2"
        readingLabel := "The heavenly-worship colon of LXX Deuteronomy 32:43 cited in Hebrews 1:6 was a Christian Greek invention with no Hebrew basis"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Pre-Christian Qumran Hebrew manuscript 4QDeut^q (4Q44, frag. 5 ii line 7, following \
          line 6's opening colon) explicitly preserves והשתחוו לו כל אלהים ('and bow down to him, \
          all divine beings'), providing a pre-Christian Hebrew Vorlage behind LXX Deut 32:43 \
          (υἱοὶ θεοῦ in the worship colon beside ἄγγελοι θεοῦ in the adjacent exhortation) and \
          the separately collated citation in Hebrews 1:6 (ἄγγελοι θεοῦ)." }
    , { readingId? := some "R.HISC.4QDEUTJ.SONS_OF_GOD_PRIORITY"
        readingLabel := "4QDeut^j and Old Greek Rahlfs 848 support 'sons of God' as the earlier Deuteronomy 32:8 text"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Independent Hebrew (4Q37) and first-century BCE Greek (P.Fouad 266b υἱῶν θεοῦ) \
          agreement explains MT 'sons of Israel' and later LXX 'angels of God' as twin scribal \
          guardrails against polytheistic misreading." }
    , { readingId? := some "R.HISC.4QDEUTJ.DIVINE_COUNCIL_VS_MONO"
        readingLabel := "Theological import of 'sons of God' remains contested between subordinate heavenly council and archaic polytheism"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Both readings remain textually open: synonymous Elyon/YHWH parallelism with a \
          subordinate council coheres with Deuteronomy 32:39 and Psalm 82, while historical-critical \
          reconstructions of an earlier West Semitic stratum remain a live scholarly debate." }
    , { readingId? := some "R.HISC.4QDEUTQ.HEBREW_VORLAGE_FOR_HEB1"
        readingLabel := "4QDeut^q supplies a pre-Christian Hebrew Vorlage for LXX Deuteronomy 32:43 echoed in Hebrews 1:6"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly attested in 4Q44 frag. 5 ii lines 6-7 (והשתחוו לו כל אלהים on line 7) \
          predating the composition of Hebrews, while collating LXX Deut 32:43 (υἱοὶ θεοῦ vs. \
          adjacent ἄγγελοι θεοῦ) and Heb 1:6 (ἄγγελοι θεοῦ) separately." }
    , { readingId? := some "R.HISC.4QDEUTQ.SCOPE_AND_EXPANSION_LIMIT"
        readingLabel := "4QDeut^q covers only Deuteronomy 32:37-43 and preserves six cola rather than the eight-colon LXX"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly verified by the physical extent of 4Q44 and its intermediate six-colon \
          structure between four-colon MT and eight-colon LXX." }
    , { readingId? := some "R.OTTH.DEUT.32.4-39.JUSTICE"
        readingLabel := "The Song frames divine governance around the Rock's blameless work and justice (mishpat)"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in Deuteronomy 32:4 (הַצּוּר תָּמִים פָּעֳלוֹ כִּי כָל־דְּרָכָיו מִשְׁפָּט)." }
    , { readingId? := some "R.OTTH.DEUT.32.4-39.SOVEREIGNTY"
        readingLabel := "Deuteronomy 32:39 assigns sole sovereign power to wound, heal, kill, and make alive to YHWH alone"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by the emphatic first-person declaration אֲנִי אָמִית וַאֲחַיֶּה \
          מָחַצְתִּי וַאֲנִי אֶרְפָּא alongside 'there is no god beside me'." }
    ]
  frictionResolutionSummary :=
    "Exact Qumran collation rules out conflating 4QDeut^q with 4QDeut^j and disproves the charge \
    that Hebrews 1:6 rested on a post-Christian Greek fabrication, while keeping the historical \
    debate between subordinate heavenly council and archaic polytheism honestly open. Under the \
    formal stemmatic transmission theorem, intersecting indicative variant profiles across \
    branching witnesses uniquely recovers the latest common ancestor's reading profile including \
    ancestral absences."
  formalWitnessTheorem :=
    `DDF.History.CanonFormationAndTextualTransmission.recover_archetypal_readings

private def escapedSlaveSanctuaryLaw : PhilologicalDossier where
  dossierId := "PHIL.HTQ.002"
  hingeOrDomain := "Escaped-slave anti-extradition asylum law and ANE legal inversion"
  title := "Anti-extradition sanctuary statute (lo tasgir eved) in Deuteronomy 23:15-16 (MT 23:16-17)"
  sourceIds :=
    [ "SRC.CC.DEUT.23.15-16"
    , "SRC.OT.TH.DEUT.15.1-11"
    ]
  language := .hebrew
  originalPhrase :=
    "לֹא־תַסְגִּיר עֶבֶד אֶל־אֲדֹנָיו אֲשֶׁר־יִנָּצֵל אֵלֶיךָ מֵעִם אֲדֹנָיו עִמְּךָ יֵשֵׁב בְּקִרְבְּךָ בַּמָּקוֹם אֲשֶׁר־יִבְחַר בְּאַחַד שְׁעָרֶיךָ בַּטּוֹב לוֹ לֹא תוֹנֶנּוּ"
  transliteration :=
    "lōʾ-tasgîr ʿebed ʾel-ʾădōnāyw ʾăšer-yinnāṣēl ʾēlêkā mēʿim ʾădōnāyw ʿimməkā yēšēb bəqirbəkā bammāqôm ʾăšer-yibḥar bəʾaḥad šəʿārêkā baṭṭôb lô lōʾ tônennû"
  morphologicalAndSyntacticAnalysis :=
    "Deuteronomy 23:15-16 (MT 23:16-17) opens with an unqualified apodictic negation, \
    לֹא־תַסְגִּיר (lōʾ plus Hiphil imperfect 2ms of סָגַר, 'you shall not hand over / extradite'), \
    taking the indefinite noun עֶבֶד ('a slave/servant', carrying no gentilic restriction in the \
    clause itself) and אֶל־אֲדֹנָיו ('to his master', plural of majesty). The relative clause \
    אֲשֶׁר־יִנָּצֵל אֵלֶיךָ מֵעִם אֲדֹנָיו uses Niphal imperfect 3ms of נָצַל ('who escapes / finds \
    rescue to you from his master'). The following verse guarantees active asylum and residential \
    autonomy: עִמְּךָ יֵשֵׁב בְּקִרְבְּךָ ('with you he shall dwell in your midst'), בַּמָּקוֹם \
    אֲשֶׁר־יִבְחַר (Qal imperfect 3ms of בָּחַר, 'in the place that he chooses'), בְּאַחַד שְׁעָרֶיךָ \
    ('in one of your towns/gates'), בַּטּוֹב לוֹ ('where it is good for him'). The statute closes \
    with a second apodictic ban, לֹא תוֹנֶנּוּ (Hiphil imperfect 2ms of יָנָה with energic 3ms \
    suffix, 'you shall not oppress/exploit him'), identical to the protective verb shielding \
    resident aliens in Exodus 22:20 and Leviticus 19:33. Paired with Deuteronomy 15:1-11's \
    seventh-year שְׁמִטָּה debt release and emphatic open-hand mandate (פָּתֹחַ תִּפְתַּח אֶת־יָדְךָ \
    לוֹ), Deuteronomy embeds structural protections against coercive perpetual capture."
  secondTempleAndManuscriptEvidence :=
    "Consonantal and vocalized Hebrew are stable in Codex Leningradensis (MT 23:16-17; English \
    23:15-16) and the Samaritan Pentateuch (which reads singular suffix אדנו for MT's \
    plural-of-majesty אֲדֹנָיו). Old Greek LXX Deuteronomy 23:16-17 (Codices Vaticanus and \
    Alexandrinus) translates directly: οὐ παραδώσεις παῖδα τῷ κυρίῳ αὐτοῦ ... οὐ θλίψεις αὐτόν \
    ('you shall not hand over a slave to his master ... you shall not afflict him'). Against \
    surrounding Ancient Near Eastern legal codes, this statute is an astonishing inversion: Laws \
    of Hammurabi §§15-20 prescribe the death penalty for harboring or assisting a fugitive slave \
    and offer silver bounties for capture, while Middle Assyrian, Hittite, and Ugaritic \
    international treaties routinely enforce reciprocal fugitive-slave extradition (compare the \
    royal extradition practice visible in 1 Kings 2:39-40). Classical rabbinic exegesis (Sifre \
    Deuteronomy §259; b. Gittin 45a; Targum Onqelos) and many legal historians narrow the \
    statute to foreign slaves fleeing into Israel from external territories in order to harmonize \
    it with domestic servitude rules in Exodus 21:2-11 and Leviticus 25:44-46, whereas other \
    interpreters stress that the Hebrew text omits any foreign qualifier and functionally \
    subverts coercive mastership."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.HTQ002.R1"
        readingLabel := "Deuteronomy 23:15-16 mandates returning runaway slaves to their masters or permits exploiting them once sheltered"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Directly contradicts both apodictic imperatives לֹא־תַסְגִּיר ('you shall not hand \
          over') and לֹא תוֹנֶנּוּ ('you shall not oppress him') as well as the affirmative grant \
          of self-chosen town residence (בַּמָּקוֹם אֲשֶׁר־יִבְחַר)." }
    , { readingId? := some "R.PHIL.HTQ002.R2"
        readingLabel := "Deuteronomy 23:15-16 merely reproduces standard Ancient Near Eastern fugitive-slave legislation such as Hammurabi §§15-20"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Hammurabi §§15-20 impose capital punishment for harboring escaped slaves and reward \
          extradition; Deuteronomy 23:15-16 reverses that Ancient Near Eastern property regime \
          diametrically." }
    , { readingId? := some "R.CC.DEUT23.ANTI_EXTRADITION_SANCTUARY_LAW"
        readingLabel := "Counter-cultural sanctuary law forbidding extradition and protecting self-chosen residence without oppression"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in unqualified עֶבֶד, categorical לֹא־תַסְגִּיר, self-determined \
          residence אֲשֶׁר־יִבְחַר, and protective floor לֹא תוֹנֶנּוּ." }
    , { readingId? := some "R.CC.DEUT23.FOREIGN_FUGITIVE_LIMITED_SCOPE"
        readingLabel := "Restricted foreign-fugitive scope reading reconciling Deuteronomy 23:15-16 with domestic servitude statutes"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "A respected classical rabbinic and historical-critical reading grounded in cross-statutory \
          harmonization with Exodus 21 and Leviticus 25 and the phrase 'escapes to you from his \
          master', yet linguistically constrained because the Hebrew verse itself inserts no \
          gentilic qualifier limiting עֶבֶד to foreign runaways." }
    , { readingId? := some "R.OTTH.DEUT.15.1-11.RELEASE"
        readingLabel := "Sabbatical debt release pairs periodic remission with an affirmative duty to lend as the seventh year nears"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in Deuteronomy 15:1-11's שְׁמִטָּה release and emphatic infinitive \
          absolute פָּתֹחַ תִּפְתַּח אֶת־יָדְךָ לוֹ." }
    ]
  frictionResolutionSummary :=
    "Deuteronomy 23:15-16 grammatically excludes fugitive-return regimes and reverses surrounding \
    ANE property codes, while keeping the domestic-versus-foreign statutory scope debate open \
    through cross-canonical analysis. In the formal non-derogable floor framework, a policy can \
    be lawfully selected under any preference ordering if and only if it belongs to the feasible \
    menu and respects every person's non-derogable dignity floor."
  formalWitnessTheorem :=
    `DDF.LawAndEthics.HumanDignityRightsAndNonDerogableFloors.FloorSystem.selectable_iff

private def slaveTradersAndVoluntaryKinship : PhilologicalDossier where
  dossierId := "PHIL.HTQ.003"
  hingeOrDomain := "Condemnation of slave-traders (andrapodistais) and anti-coercive Christian kinship"
  title := "Slave-traders condemned (andrapodistais, 1 Timothy 1:8-11) and voluntary brotherhood (Philemon 8-21)"
  sourceIds :=
    [ "SRC.CC.1TIM.1.8-11"
    , "SRC.NT.PAUL.PHLM.8-21"
    ]
  language := .greek
  originalPhrase :=
    "ἀνδροφόνοις, πόρνοις, ἀρσενοκοίταις, ἀνδραποδισταῖς, ψεύσταις, ἐπιόρκοις ... τῇ ὑγιαινούσῃ διδασκαλίᾳ ἀντίκειται / οὐκέτι ὡς δοῦλον ἀλλ᾽ ὑπὲρ δοῦλον, ἀδελφὸν ἀγαπητόν ... κατὰ ἑκούσιον"
  transliteration :=
    "androphonois, pornois, arsenokoitais, andrapodistais, pseustais, epiorkois ... tēi hygiainousēi didaskaliai antikeitai / ouketi hōs doulon all' hyper doulon, adelphon agapēton ... kata hekousion"
  morphologicalAndSyntacticAnalysis :=
    "In 1 Timothy 1:8-11, the lawful function of Torah (καλὸς ὁ νόμος, ἐάν τις αὐτῷ νομίμως \
    χρῆται) is protective restraint against grave violators (ἀνόμοις δὲ καὶ ἀνυποτάκτοις, v. 9). \
    The dative plural vice list tracks Commandments 5 through 9 of the Decalogue sequentially: \
    striking parents (πατρολῴαις καὶ μητρολῴαις), homicide (ἀνδροφόνοις), sexual violation \
    (πόρνοις, ἀρσενοκοίταις), enslaving human beings (ἀνδραποδισταῖς, dative masculine plural \
    of NT hapax ἀνδραποδιστής, occupying the Eighth Commandment theft slot via Exodus 21:16 / \
    Deuteronomy 24:7), and lying/perjury (ψεύσταις, ἐπιόρκοις). Lexically, ἀνδραποδιστής \
    (from ἀνδράποδον, 'human chattel', and ἀνδραποδίζω, 'reduce to slavery') designates \
    enslavers, kidnappers, and traffickers who turn persons into merchandise (so Xenophon, \
    Demosthenes, Philo Spec. Laws 4.13-19, and Pollux Onomasticon 3.78). Verse 10-11 explicitly \
    classifies this entire list as opposed (ἀντίκειται) to sound teaching (τῇ ὑγιαινούσῃ \
    διδασκαλίᾳ) in accordance with the gospel (κατὰ τὸ εὐαγγέλιον). In Philemon 8-21, Paul \
    renounces coercion (μὴ ὡς κατὰ ἀνάγκην ... ἀλλὰ κατὰ ἑκούσιον, v. 14), returns Onesimus \
    οὐκέτι ὡς δοῦλον ἀλλ᾽ ὑπὲρ δοῦλον, ἀδελφὸν ἀγαπητόν ('no longer as a slave, but more than \
    a slave, a beloved brother', v. 16), urges reception ὡς ἐμέ ('as myself', v. 17), absorbs \
    any debt (v. 18), and anticipates Philemon doing ὑπὲρ ὃ λέγω ('even more than I say', v. 21)."
  secondTempleAndManuscriptEvidence :=
    "At 1 Timothy 1:10, ἀνδραποδισταῖς stands unanimously without substantive variation across \
    every extant early Greek witness: Codex Sinaiticus (א, 01), Codex Alexandrinus (A, 02), \
    Codex Claromontanus (D, 06), F, G, I, Ψ, 1739, Old Latin (plagiariis), Vulgate, and Syriac \
    Peshitta (P46, Codex Vaticanus 03, and Codex Ephraemi 04 are lacunose for 1 Timothy 1). \
    Philemon 14-21 is stably attested across א, A, C, D, F, G, and 1739 (with P87 preserving \
    parts of vv. 13-15, 24-25). Legal historians properly register an ancient scope distinction: \
    in Greco-Roman statutory usage (Roman lex Fabia de plagiariis) and Philo (Spec. Laws \
    4.13-19), ἀνδραποδιστής targeted unlawful kidnappers and illicit slave-traders rather than \
    issuing an imperial emancipation decree for Roman household masters (who remain addressed in \
    1 Timothy 6:1-2). Yet placing ἀνδραποδισταῖς beside murderers as opposed to the gospel \
    categorically bars chattel slave-trading and, combined with Philemon's fraternal appeal, \
    supplied a direct textual anchor for patristic and modern abolitionist ethics."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.HTQ003.R1"
        readingLabel := "1 Timothy 1:10's ἀνδραποδισταῖς permits chattel slave-trading as morally compatible with the gospel"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "ἀνδραποδισταῖς explicitly names enslavers and human traffickers in the Decalogue \
          vice catalogue and is expressly declared contrary (ἀντίκειται) to sound teaching and \
          the gospel of the blessed God." }
    , { readingId? := some "R.PHIL.HTQ003.R2"
        readingLabel := "Philemon 14-17 endorses coercive ownership and directs Philemon to reassert punitive mastery over Onesimus"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Paul explicitly rejects compulsion (μὴ ὡς κατὰ ἀνάγκην ἀλλὰ κατὰ ἑκούσιον) and urges \
          Philemon to welcome Onesimus οὐκέτι ὡς δοῦλον ἀλλ᾽ ὑπὲρ δοῦλον, ἀδελφὸν ἀγαπητόν and \
          ὡς ἐμέ." }
    , { readingId? := some "R.CC.1TIM1.CATEGORICAL_CONDEMNATION_OF_SLAVE_TRADING"
        readingLabel := "Categorical gospel condemnation of enslavers and human traffickers alongside murderers and perjurers"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in ἀνδραποδισταῖς occupying the Eighth Commandment slot and declared \
          incompatible with τῇ ὑγιαινούσῃ διδασκαλίᾳ ... κατὰ τὸ εὐαγγέλιον." }
    , { readingId? := some "R.CC.1TIM1.ILLEGAL_KIDNAPPING_NOT_SYSTEMIC_ABOLITION"
        readingLabel := "Ancient-legal kidnapping scope targeting unlawful enslavers without issuing a Roman civic abolition decree"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Historically sustained by technical Greco-Roman legal usage of ἀνδραποδιστής / \
          plagiarius, the Exodus 21:16 parallel, and household instructions in 1 Timothy 6:1-2." }
    , { readingId? := some "R.PAUL.PHLM.8-21.MANUMISSIVE_APPEAL"
        readingLabel := "Voluntary manumission as the implied practical end of Paul's appeal for Onesimus"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Strongly supported by οὐκέτι ὡς δοῦλον, προσλαβοῦ αὐτὸν ὡς ἐμέ, Paul's financial \
          indemnity, and confident expectation of Philemon doing ὑπὲρ ὃ λέγω (v. 21)." }
    , { readingId? := some "R.PAUL.PHLM.8-21.KINSHIP_WITHIN_STATUS"
        readingLabel := "Fraternal reception transforming household kinship without specifying a formal legal act"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Textually sustainable because Paul deliberately avoids explicit legal manumission \
          verbs (such as ἐλευθερόω), foregrounding voluntary brotherhood while leaving legal \
          action to Philemon's uncoerced choice." }
    ]
  frictionResolutionSummary :=
    "Greek lexical evidence decisively rules out any gospel sanction for slave-trading or coercive \
    mastery, while honestly keeping open the historical distinction between targeting illegal \
    enslavers and legislating immediate Roman civic abolition. Under the formal contract-duress \
    theorem, even when outward terms appear formally free, exploited control or improper demand \
    imposed on a single party constitutes duress and voids any binding agreement."
  formalWitnessTheorem :=
    `DDF.LawAndEthics.ContractConsentCoercionAndDuress.authority_exploitation_voids_two_party_contract

private def deuteronomyHeremTension : PhilologicalDossier where
  dossierId := "PHIL.HTQ.004"
  hingeOrDomain := "Hard ethical texts: sacred ban (herem) warfare rhetoric vs. literal conquest tension"
  title := "Devotion to destruction (haharem taharim) in Deuteronomy 7:1-6 and covenant election in 7:6-9"
  sourceIds :=
    [ "SRC.CC.DEUT.7.1-6"
    , "SRC.OT.TH.DEUT.7.6-9"
    ]
  language := .hebrew
  originalPhrase :=
    "הַחֲרֵם תַּחֲרִים אֹתָם לֹא־תִכְרֹת לָהֶם בְּרִית וְלֹא תְחָנֵּם וְלֹא תִתְחַתֵּן בָּם ... כִּי עַם קָדוֹשׁ אַתָּה לַיהוָה אֱלֹהֶיךָ"
  transliteration :=
    "haḥărēm taḥărîm ʾōtām lōʾ-tikrōt lāhem bərît wəlōʾ təḥonnēm wəlōʾ titḥattēn bām ... kî ʿam qādôš ʾattâ laYHWH ʾĕlōhêkā"
  morphologicalAndSyntacticAnalysis :=
    "Deuteronomy 7:2 pairs the Hiphil infinitive absolute הַחֲרֵם with Hiphil imperfect 2ms \
    תַּחֲרִים (from חָרַם, 'utterly devote to destruction / place irrevocably under the sacred \
    ban') governing third masculine plural object אֹתָם, followed immediately by two prohibitive \
    clauses: לֹא־תִכְרֹת לָהֶם בְּרִית ('you shall not cut a covenant/treaty with them') and \
    וְלֹא תְחָנֵּם (Qal imperfect of חָנַן with 3mp suffix, 'nor show them favor/clemency'). \
    Crucially, however, vv. 3-5 pivot without break to ongoing co-presence and religious-boundary \
    protection: וְלֹא תִתְחַתֵּן בָּם (Hithpael imperfect of חָתַן, 'nor intermarry with them'), \
    warning that marriage alliances will turn Israel's children toward rival cults (v. 4), \
    commanding demolition of altars, pillars, sacred poles (אֲשֵׁירֵהֶם), and carved images \
    (v. 5), and foreseeing gradual displacement (מְעַט מְעָט, 'little by little', v. 22). \
    Verses 6-9 then explicitly deny ethnic or numerical superiority as the ground of Israel's \
    election (לֹא מֵרֻבְּכֶם, v. 7), locating it solely in YHWH's love and sworn covenant fidelity \
    (הָאֵל הַנֶּאֱמָן שֹׁמֵר הַבְּרִית וְהַחֶסֶד, v. 9). Notice also that v. 1 limits the target \
    explicitly to seven named Iron Age Canaanite polities at land entry, not a perpetual mandate."
  secondTempleAndManuscriptEvidence :=
    "Consonantal and vocalized Hebrew are stable across Codex Leningradensis (MT) and the \
    Samaritan Pentateuch, corroborated in fragmentary Qumran Deuteronomy scrolls (4QDeut^e, \
    4QDeut^f, 5QDeut). Old Greek LXX Deuteronomy 7:2 (Codices Vaticanus and Alexandrinus) renders \
    הַחֲרֵם תַּחֲרִים literally as ἀφανισμῷ ἀφανιεῖς ('with utter wiping out you shall wipe out') \
    and וְלֹא תְחָנֵּם as οὐδὲ μὴ ἐλεήσητε αὐτούς ('nor shall you show them mercy'), confirming \
    the stark plain force of the wording in early Hellenistic translation. In comparative West \
    Semitic epigraphy, the Moabite Mesha Stele (KAI 181, ca. 840 BCE, line 17) uses the exact \
    cognate verb (hḥrmth, dedicating Nebo's inhabitants to Ashtar-Chemosh) alongside stereotyped \
    royal hyperbole ('Israel has utterly perished forever', line 7) where conquered populations \
    manifestly survived. Honest philological adjudication therefore refuses to collapse either \
    side: the immediate transition to intermarriage bans (v. 3), cultic demolition (v. 5), \
    gradual displacement (v. 22), and ANE rhetorical parallels genuinely sustain a hyperbolic \
    expulsion-and-cultic-dismantling reading, while the emphatic infinitive absolute, 'show no \
    mercy', and literal slaughter narratives in Joshua and 1 Samuel 15 sustain a severe plain-sense \
    moral tension."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.HTQ004.R1"
        readingLabel := "Deuteronomy 7:1-6 issues an ongoing, timeless authorization for religious warfare or ethnic cleansing against modern peoples"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Verse 1 expressly delimits the addressee and scope to Israel's one-time entry against \
          seven named Canaanite polities; extracting a perpetual or trans-historical mandate \
          violates the explicit textual boundary." }
    , { readingId? := some "R.PHIL.HTQ004.R2"
        readingLabel := "Hebrew הַחֲרֵם תַּחֲרִים lexically means mere polite social distancing with no connotation of destruction or sacred ban"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Biblical Hebrew Hiphil חָרַם paired with לֹא תְחָנֵּם, LXX ἀφανισμῷ ἀφανιεῖς, and \
          Moabite hḥrmth (KAI 181) carry unmistakable lethal/irrevocable ban force; any hyperbolic \
          or rhetorical reading must argue from genre and vv. 3-5,22 rather than erasing the lexeme." }
    , { readingId? := some "R.CC.DEUT7.ANE_HYPERBOLE_AND_EXPULSION_IDIOM"
        readingLabel := "ANE warfare hyperbole and cultic-dismantling idiom rather than literal biological extermination"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Genuinely sustained by the unbroken sequence from v. 2 to intermarriage bans (v. 3), \
          altar demolition (v. 5), gradual displacement (v. 22), and attested Iron Age Levantine \
          total-victory rhetoric." }
    , { readingId? := some "R.CC.DEUT7.LITERAL_CONQUEST_MORAL_TENSION"
        readingLabel := "Plain-sense conquest command generating an unresolved ethical tension with universal compassion"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Equally sustained by the emphatic infinitive absolute הַחֲרֵם תַּחֲרִים, prohibitive \
          וְלֹא תְחָנֵּם, LXX ἀφανισμῷ ἀφανιεῖς, and corroborating slaughter narratives in Joshua \
          and 1 Samuel 15; kept honestly open without artificial smoothing." }
    , { readingId? := some "R.OTTH.DEUT.7.6-9.ELECTION"
        readingLabel := "Israel's election rests on divine love and ancestral oath fidelity rather than ethnic merit or power"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in Deuteronomy 7:6-9's explicit negation לֹא מֵרֻבְּכֶם and appeal \
          to YHWH's love and covenant faithfulness." }
    ]
  frictionResolutionSummary :=
    "Hebrew syntax rules out turning Deuteronomy 7 into a timeless war license and equally rules \
    out pretending חָרַם lacks lethal ban meaning, keeping both ANE warfare hyperbole and \
    plain-sense moral tension honestly open. The formal just-war theorem proves that targeting \
    distinction and micro-proportionality are mutually non-substitutable: no arbitrarily large \
    strategic advantage ever overrides a violation of noncombatant immunity."
  formalWitnessTheorem :=
    `DDF.LawAndEthics.JustWarNoncombatantImmunityAndLimits.Witness.neither_conduct_limit_substitutes_for_the_other

private def constitutionalMonarchyAndExtraction : PhilologicalDossier where
  dossierId := "PHIL.HTQ.005"
  hingeOrDomain := "Constitutional limits on monarchy and public audit of royal extraction"
  title := "Constitutional royal caps (lo yarbeh lo, Deuteronomy 17:14-20) and Samuel's extraction inventory (yiqqah, 1 Samuel 8:6-18)"
  sourceIds :=
    [ "SRC.OT.TH.DEUT.17.14-20"
    , "SRC.OT.TH.1SAM.8.6-18"
    ]
  language := .hebrew
  originalPhrase :=
    "רַק לֹא־יַרְבֶּה־לּוֹ סוּסִים ... וְלֹא יַרְבֶּה־לּוֹ נָשִׁים ... וְכֶסֶף וְזָהָב לֹא יַרְבֶּה־לּוֹ מְאֹד ... וְכָתַב לוֹ אֶת־מִשְׁנֵה הַתּוֹרָה הַזֹּאת ... לְבִלְתִּי רוּם־לְבָבוֹ מֵאֶחָיו / מִשְׁפַּט הַמֶּלֶךְ ... אֶת־בְּנֵיכֶם יִקָּח ... וְאַתֶּם תִּהְיוּ־לוֹ לַעֲבָדִים"
  transliteration :=
    "raq lōʾ-yarbeh-llô sûsîm ... wəlōʾ yarbeh-llô nāšîm ... wəkesep wəzāhāb lōʾ yarbeh-llô məʾōd ... wəkātab lô ʾet-mišnēh hattôrâ hazzōʾt ... ləbiltî rûm-ləbābô mēʾeḥāyw / mišpaṭ hammelek ... ʾet-bənêkem yiqqāḥ ... wəʾattem tihyû-lô laʿăbādîm"
  morphologicalAndSyntacticAnalysis :=
    "Deuteronomy 17:14-20 frames kingship as a conditional concession ('I will set a king over me \
    like all the nations', v. 14) and immediately hedges the throne with a triple Hiphil \
    prohibition bearing the reflexive dative לֹא־יַרְבֶּה־לּוֹ ('he shall not multiply for \
    himself', vv. 16-17): capping military horses (preventing return to Egypt), royal diplomatic \
    wives, and personal silver and gold. Verse 18 places the crown under an external written \
    charter: וְכָתַב לוֹ אֶת־מִשְׁנֵה הַתּוֹרָה הַזֹּאת ('he shall write for himself a copy of \
    this instruction/law') transcribed from the master text held in independent custody \
    מִלִּפְנֵי הַכֹּהֲנִים הַלְוִיִּם ('before the Levitical priests'), read daily for a stated \
    anti-elitist end expressed by negative purpose infinitive לְבִלְתִּי רוּם־לְבָבוֹ מֵאֶחָיו \
    ('so that his heart may not be lifted up above his kin', v. 20). In 1 Samuel 8:6-18, the \
    construct מִשְׁפַּט הַמֶּלֶךְ ('the custom / predictable exaction-practice of the king', vv. \
    9, 11) is delivered explicitly as a solemn warning (הָעֵד תָּעִיד בָּהֶם, v. 9), hammering \
    six iterations of Qal imperfect יִקָּח ('he will take/seize', vv. 11, 13, 14, 16) plus \
    יַעְשֹׂר ('he will tithe/tax', vv. 15, 17) across sons, daughters, prime fields, grain, \
    servants, and flocks, climaxing in an ominous Exodus inversion: וְאַתֶּם תִּהְיוּ־לוֹ \
    לַעֲבָדִים ('and you yourselves shall become his slaves', v. 17)."
  secondTempleAndManuscriptEvidence :=
    "Deuteronomy 17:14-20 is stably transmitted across Codex Leningradensis and the Samaritan \
    Pentateuch. Notably, Old Greek LXX Deuteronomy 17:18 rendered מִשְׁנֵה הַתּוֹרָה literally as \
    τὸ δευτερονόμιον τοῦτο ('this second law / duplicate law'), giving the book of Deuteronomy \
    its Greek title. At Qumran, the Temple Scroll (11Q19 = 11QT^a cols. 56-59) expands \
    Deuteronomy 17 into an explicit anti-absolutist constitutional code requiring a 36-member \
    judicial council of priests, Levites, and laity so the king cannot decide cases unilaterally. \
    In 1 Samuel 8:6-18, Qumran scroll 4QSam^a (4Q51) and LXX (1 Kingdoms 8, Codices Vaticanus \
    and Alexandrinus) corroborate MT's relentless 'he will take' (λήμψεται) extraction catalog \
    and concluding servitude warning (ἔσεσθε αὐτῷ εἰς δούλους). Josephus (Ant. 4.223-224; \
    6.35-42) likewise reads both passages as subjecting Israelite monarchy to written law and \
    warning citizens against autocratic taxation and conscription."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.HTQ005.R1"
        readingLabel := "Deuteronomy 17:14-20 and 1 Samuel 8:6-18 establish unconstrained divine-right absolutism placing the king above written law"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Deuteronomy 17:16-20 imposes triple לֹא־יַרְבֶּה־לּוֹ caps, mandates daily adherence to \
          an externally custodied Torah copy, and forbids elevating the monarch above his kin, \
          while 1 Samuel 8:9-18 explicitly warns against royal extraction." }
    , { readingId? := some "R.PHIL.HTQ005.R2"
        readingLabel := "In 1 Samuel 8:9-11, מִשְׁפַּט הַמֶּלֶךְ confers divine moral approval for the king to confiscate fields and enslave citizens"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Verse 9 commands Samuel הָעֵד תָּעִיד בָּהֶם ('solemnly warn them') and v. 18 predicts \
          bitter cries of distress because of the chosen king; מִשְׁפַּט here denotes predictable \
          autocratic custom, not normative sanction." }
    , { readingId? := some "R.OTTH.DEUT.17.14-20.LIMIT"
        readingLabel := "A written covenant law held outside royal custody limits even a legitimate Israelite king"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in מִשְׁנֵה הַתּוֹרָה copied from the Levitical priests' text, \
          triple accumulation caps, and לְבִלְתִּי רוּם־לְבָבוֹ מֵאֶחָיו." }
    , { readingId? := some "R.OTTH.DEUT.17.14-20.CONCESSION"
        readingLabel := "The constitutional restrictions hedge the structural risks of a conditionally conceded office"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by the conditional popular demand 'like all the nations' (v. 14) \
          paired with protective constraints throughout vv. 15-20." }
    , { readingId? := some "R.OTTH.1SAM.8.6-18.LIMIT"
        readingLabel := "Samuel's sixfold extraction inventory exposes royal taking to public scrutiny and judgment"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in the repeated יִקָּח catalog warning citizens beforehand of the \
          human and economic costs of centralized monarchy." }
    , { readingId? := some "R.OTTH.1SAM.8.6-18.REJECTION"
        readingLabel := "The demand for a king like surrounding nations can itself displace divine kingship"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Explicitly stated in YHWH's reply in 1 Samuel 8:7 (כִּי אֹתִי מָאֲסוּ מִמְּלֹךְ עֲלֵיהֶם, \
          'for they have rejected me from reigning over them')." }
    ]
  frictionResolutionSummary :=
    "Hebrew constitutional syntax in Deuteronomy 17 and Samuel's warning inventory in 1 Samuel 8 \
    rule out royal absolutism while leaving open the balance between legitimate bounded kingship \
    and anti-monarchic critique. The formal civic-judgments theorem proves that legal office \
    authorization, popular majority demand, and substantive justice are mutually independent: a \
    lawfully installed and popularly demanded ruler can still violate substantive justice unless \
    held to an external standard."
  formalWitnessTheorem :=
    `DDF.Reality.InstitutionsPowerAndAccountability.civic_judgments_jointly_independent

private def propheticAuditAndTorahScroll : PhilologicalDossier where
  dossierId := "PHIL.HTQ.006"
  hingeOrDomain := "Independent prophetic confrontation of royal abuse and external written-Torah audit"
  title := "Nathan's indictment (attah ha-ish, 2 Samuel 12:1-14) and Josiah's Torah-scroll audit (sefer ha-torah, 2 Kings 22:8-13)"
  sourceIds :=
    [ "SRC.OT.TH.2SAM.12.1-14"
    , "SRC.CC.2KGS.22.8-13"
    ]
  language := .hebrew
  originalPhrase :=
    "וַיִּשְׁלַח יְהוָה אֶת־נָתָן אֶל־דָּוִד ... אַתָּה הָאִישׁ ... אֵת אוּרִיָּה הַחִתִּי הִכִּיתָ בַחֶרֶב ... חָטָאתִי לַיהוָה / סֵפֶר הַתּוֹרָה מָצָאתִי בְּבֵית יְהוָה ... לְכוּ דִרְשׁוּ אֶת־יְהוָה ... עַל־דִּבְרֵי הַסֵּפֶר הַנִּמְצָא הַזֶּה"
  transliteration :=
    "wayyišlaḥ YHWH ʾet-nātān ʾel-dāwid ... ʾattāh hāʾîš ... ʾēt ʾûriyyâ haḥittî hikkîtā baḥereb ... ḥāṭāʾtî laYHWH / sēper hattôrâ māṣāʾtî bəbêt YHWH ... ləkû diršû ʾet-YHWH ... ʿal-dibrê hassēper hannimṣāʾ hazzeh"
  morphologicalAndSyntacticAnalysis :=
    "In 2 Samuel 12:1-14, the narrative anchors prophetic independence in the opening wayyiqtol \
    clause וַיִּשְׁלַח יְהוָה אֶת־נָתָן אֶל־דָּוִד ('and YHWH sent Nathan to David', v. 1). \
    Nathan uses a judicial ewe-lamb parable to elicit David's own unbiased moral judgment \
    (בֶן־מָוֶת הָאִישׁ הָעֹשֶׂה זֹאת, v. 5) before stripping away royal insulation with the \
    terse two-word nominal clause אַתָּה הָאִישׁ ('You are the man!', v. 7). Crucially, v. 9 \
    dismantles proxy-delegation excuses by deploying direct Hiphil 2ms causation, אֵת אוּרִיָּה \
    הַחִתִּי הִכִּיתָ בַחֶרֶב ('Uriah the Hittite you struck down with the sword'), assigning \
    culpability directly to the commander who engineered the battlefield coverup; David's \
    unqualified confession חָטָאתִי לַיהוָה (Qal perfect 1cs, v. 13) receives pardon without \
    suspending public consequences (vv. 10-14). In 2 Kings 22:8-13, High Priest Hilkiah tells \
    scribe Shaphan סֵפֶר הַתּוֹרָה מָצָאתִי בְּבֵית יְהוָה (construct noun phrase 'the scroll \
    of the law' plus Qal perfect 1cs 'I have found in the house of YHWH', v. 8). Rather than \
    burying an incriminating temple audit, King Josiah tears his garments upon hearing the scroll \
    read (v. 11) and issues plural imperative לְכוּ דִרְשׁוּ אֶת־יְהוָה ... עַל־דִּבְרֵי \
    הַסֵּפֶר הַנִּמְצָא הַזֶּה (Niphal participle הַנִּמְצָא, 'this found scroll', v. 13), \
    routing external prophetic authentication through the prophetess Huldah (vv. 14-20)."
  secondTempleAndManuscriptEvidence :=
    "At 2 Samuel 12:1-14, Codex Leningradensis (MT) is corroborated by Qumran scroll 4QSam^a \
    (4Q51, preserving substantial text of 2 Samuel 12 confirming Nathan's rebuke and David's \
    judgment, with a minor variant at v. 14 concerning contempt toward YHWH's word/enemies) and \
    Old Greek LXX (2 Kingdoms 12, kaige section in Vaticanus alongside Antiochene witnesses: \
    σὺ εἶ ὁ ἀνήρ). At 2 Kings 22:8-13, MT is tightly corroborated by LXX (4 Kingdoms 22:8-13, \
    Vaticanus and Alexandrinus: βιβλίον τοῦ νόμου εὗρον ἐν οἴκῳ κυρίου); the parallel in \
    2 Chronicles 34:14-21 expands the title to 'the scroll of the law of YHWH by the hand of \
    Moses'. Since W. M. L. de Wette (1805), historical-critical scholarship has actively debated \
    whether Hilkiah's scroll was a genuinely neglected earlier covenant document rediscovered \
    during temple renovation or a seventh-century BCE Deuteronomic legal program newly composed \
    or adapted under Josiah to underwrite centralization reforms in 2 Kings 23; both perspectives \
    recognize the text's institutional anatomy of an external written norm authenticated by an \
    independent prophetess auditing royal and priestly drift."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.HTQ006.R1"
        readingLabel := "2 Samuel 12:9 absolves King David of Uriah's death because Ammonite soldiers physically delivered the fatal blow"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Nathan indicts David with direct Hiphil 2ms causation (אֵת אוּרִיָּה הַחִתִּי הִכִּיתָ \
          בַחֶרֶב) and explicitly names killing him 'by the sword of the Ammonites' as David's \
          own guilty act, rejecting proxy-delegation evasion." }
    , { readingId? := some "R.PHIL.HTQ006.R2"
        readingLabel := "2 Kings 22:8-13 portrays King Josiah concealing the temple scroll or unilaterally suppressing prophetic verification"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Josiah responds to public reading of סֵפֶר הַתּוֹרָה by tearing his royal robes \
          (v. 11) and commanding plural delegation לְכוּ דִרְשׁוּ אֶת־יְהוָה, executed via the \
          independent prophetess Huldah (vv. 14-20)." }
    , { readingId? := some "R.OTTH.2SAM.12.1-14.ACCOUNTABILITY"
        readingLabel := "A ruler's lethal abuse and coverup warrant direct, independent prophetic confrontation"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in YHWH dispatching Nathan outside royal patronage, the disarming \
          parable, אַתָּה הָאִישׁ, and direct attribution of proxy murder." }
    , { readingId? := some "R.OTTH.2SAM.12.1-14.COMMISSION"
        readingLabel := "The narrative grounds Nathan's standing specifically in an individual divine commission"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Faithful to v. 1 (וַיִּשְׁלַח יְהוָה אֶת־נָתָן), showing that formalizing recurring \
          institutional audit rules draws on wider canonical synthesis beyond this single episode." }
    , { readingId? := some "R.CC.2KGS22.INSTITUTIONAL_REDISCOVERY_AUDIT"
        readingLabel := "Rediscovery of a neglected covenant scroll exposes generational drift and triggers transparent verification"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly mirrors the Hebrew narrative sequence מָצָאתִי (v. 8), public reading and \
          repentance (vv. 10-11), and prophetic inquiry through Huldah (vv. 13-20)." }
    , { readingId? := some "R.CC.2KGS22.DEUTERONOMIC_COMPOSITION_REFORM"
        readingLabel := "Historical-critical composition hypothesis viewing the scroll as a seventh-century Deuteronomic reform text"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "A live historical-critical reconstruction supported by tight thematic alignment with \
          Deuteronomy and Josiah's centralization in 2 Kings 23, yet constrained linguistically \
          because the Hebrew text explicitly narrates finding (מָצָאתִי / הַנִּמְצָא) an existing \
          scroll, requiring an additional source-critical premise." }
    ]
  frictionResolutionSummary :=
    "Both narratives rule out royal immunity and coverup while leaving source-critical debates \
    over the prehistory of Josiah's scroll honestly open. The formal institutional-capture \
    theorem proves that an independent charter combining immediate first-notice protection, \
    direct document access, independent funding and authority, and mandatory external referral \
    breaks capture, whereas omitting even a single safeguard enables suppression."
  formalWitnessTheorem :=
    `DDF.CorruptionAndFormation.InstitutionalSinAndStructuralCapture.independent_charter_and_minimal_failures

private def talionCeilingAndKetefHinnom : PhilologicalDossier where
  dossierId := "PHIL.HTQ.007"
  hingeOrDomain := "Talionic proportionality ceiling, fetal-harm syntax crux, and pre-exilic epigraphy"
  title := "Proportionality ceiling (Exodus 21:22-25) and c. 600 BCE Ketef Hinnom Priestly Blessing (Numbers 6:24-26)"
  sourceIds :=
    [ "SRC.OT.TH.EXOD.21.22-25"
    , "SRC.OT.TH.NUM.6.24-26"
    , "SRC.HISC.KETEF.HINNOM"
    ]
  language := .hebrew
  originalPhrase :=
    "וְיָצְאוּ יְלָדֶיהָ וְלֹא יִהְיֶה אָסוֹן עָנוֹשׁ יֵעָנֵשׁ ... וְאִם־אָסוֹן יִהְיֶה וְנָתַתָּה נֶפֶשׁ תַּחַת נָפֶשׁ / יְבָרֶכְךָ יְהוָה וְיִשְׁמְרֶךָ ... וְיָשֵׂם לְךָ שָׁלוֹם / [י]ברך [יה]וה [ו]ישמרך ... וישם [לך] של[ו]ם [KH1/KH2]"
  transliteration :=
    "wəyāṣəʾû yəlādêhā wəlōʾ yihyeh ʾāsôn ʿānôš yēʿānēš ... wəʾim-ʾāsôn yihyeh wənātattâ nepeš taḥat nāpeš / yəbārekəkā YHWH wəyišmərekā ... wəyāśēm ləkā šālôm / [y]brk [yh]wh [w]ysmrk ... wyśm [lk] šl[w]m [KH1/KH2]"
  morphologicalAndSyntacticAnalysis :=
    "In Exodus 21:22-25, when brawling men strike a pregnant woman so that וְיָצְאוּ יְלָדֶיהָ \
    (Qal weqatal 3cp of יָצָא plus plural יְלָדֶיהָ, 'her child/children come out'), the legal \
    fork turns on the rare masculine noun אָסוֹן ('serious injury / fatal calamity', elsewhere \
    only Genesis 42:4, 38; 44:29). If לֹא יִהְיֶה אָסוֹן, the offender pays a court-assessed fine \
    (עָנוֹשׁ יֵעָנֵשׁ, Qal infinitive absolute plus Niphal imperfect); if אָסוֹן יִהְיֶה, the \
    statute prescribes נֶפֶשׁ תַּחַת נָפֶשׁ עַיִן תַּחַת עַיִן ('life in place of life, eye in \
    place of eye', vv. 23-25). Preposition תַּחַת ('in exchange for / equivalent to', used for \
    monetary substitution and slave emancipation in 21:26-27, 36 and Leviticus 24:18) imposes a \
    strict upper judicial ceiling against Lamech-style escalating clan vengeance (Genesis 4:23-24) \
    and class-stratified ANE penalties (Hammurabi §§196-205). Because the sufferer of אָסוֹן is \
    syntactically unexpressed in Hebrew and יָצָא is the ordinary birth verb rather than technical \
    miscarriage verb שָׁכַל (Exodus 23:26), interpreters genuinely divide over whether vv. 22-23 \
    describe miscarriage with אָסוֹן referring strictly to the mother, or premature birth with \
    אָסוֹן reaching either mother or child. In Numbers 6:24-26, the Aaronic Priestly Blessing \
    builds a 3-5-7 word crescendo of third-person jussives (יְבָרֶכְךָ ... וְיִשְׁמְרֶךָ; \
    יָאֵר ... וִיחֻנֶּךָּ; יִשָּׂא ... וְיָשֵׂם לְךָ שָׁלוֹם) invoking YHWH as sole agent of \
    protection, favor, and wholeness."
  secondTempleAndManuscriptEvidence :=
    "At Exodus 21:22-23, Old Greek LXX diverges strikingly from MT's אָסוֹן criterion by \
    substituting a developmental distinction: μὴ ἐξεικονισμένον ('not yet formed', yielding a \
    fine) versus ἐξεικονισμένον ('formed', yielding ψυχὴν ἀντὶ ψυχῆς), echoed in Philo (Spec. \
    Laws 3.108-109). Reception of Exod 21:22-25 must distinguish each passage separately: \
    Josephus, Antiquities 4.278 treats the pregnant-woman assault statute (assessing a fine for \
    miscarriage and capital penalty if the woman dies), whereas Josephus, Antiquities 4.280 \
    treats general maiming/talion and states that the offender suffers like injury UNLESS the \
    injured party consents to accept monetary compensation (giving the victim an optional \
    monetary buyout rather than mandating financial-only redress). By contrast, Targum Onqelos \
    and Rabbinic halakhah (Mekhilta de-Rabbi Ishmael; b. Bava Qamma 83b-84a) interpret 'eye for \
    eye' as mandatory financial restitution capped by proportionality rather than literal \
    mutilation. For Numbers 6:24-26, two rolled Paleo-Hebrew silver amulet plaques excavated by \
    Gabriel Barkay from Tomb 24 at Ketef Hinnom in Jerusalem (KH1 lines 14-18 and KH2 lines 5-12; \
    Israel Museum IAA 1979-1010, 1979-1011; definitive high-resolution West Semitic Research \
    publication by Barkay, Vaughn, Lundberg, and Zuckerman, BASOR 334, 2004, pp. 41-71) securely \
    dated ca. 600 BCE (late pre-exilic Iron Age II palaeography and pottery horizon) preserve \
    the Tetragrammaton (יהוה) and verbatim Priestly Blessing clauses ([י]ברך [יה]וה [ו]ישמרך \
    יאר יה[וה] פניו א[ליך] ... וישם [לך] של[ו]ם) four centuries before the Dead Sea Scrolls. \
    KH1 also preserves covenant-and-mercy diction echoing Deuteronomy 7:9, while KH2 condenses \
    the blessing in an apotropaic amuletic sequence, confirming pre-exilic liturgical circulation \
    without settling the redactional completion date of the whole Book of Numbers."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.HTQ007.R1"
        readingLabel := "Exodus 21:23-25 authorizes escalating private blood-vengeance rather than a judicial proportionality ceiling"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "The equivalence preposition תַּחַת inside the court-adjudicated מִשְׁפָּטִים code caps \
          redress strictly at parity, outlawing disproportionate vendetta and status-graded \
          retaliation." }
    , { readingId? := some "R.PHIL.HTQ007.R2"
        readingLabel := "No pre-exilic Hebrew inscription preserves wording matching the Priestly Blessing before the Babylonian exile"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Ketef Hinnom silver plaques KH1 and KH2, dated palaeographically and archaeologically \
          to ca. 600 BCE, directly preserve YHWH and verbatim clauses of Numbers 6:24-26 in \
          pre-exilic Paleo-Hebrew." }
    , { readingId? := some "R.PHIL.HTQ007.R3"
        readingLabel := "Ketef Hinnom silver plaques KH1 and KH2 preserve a complete verbatim manuscript of the entire Book of Numbers"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "KH1 and KH2 are tiny rolled protective plaques preserving condensed liturgical blessing \
          clauses (and an echo of Deuteronomy 7:9 in KH1), not a full Pentateuchal book scroll." }
    , { readingId? := some "R.OTTH.EXOD.21.22-25.MOTHER"
        readingLabel := "The monetary fine covers fetal loss while the talionic harm clause applies to further injury to the mother"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Well-attested in classical Jewish exegesis and modern scholarship taking וְיָצְאוּ \
          יְלָדֶיהָ idiomatically as miscarriage and restricting אָסוֹן to the mother." }
    , { readingId? := some "R.OTTH.EXOD.21.22-25.EITHER"
        readingLabel := "The unspecified harm condition (ason) can reach either the mother or the prematurely delivered child"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly supported by the syntactically unexpressed sufferer of אָסוֹן and the \
          ordinary birth verb יָצָא rather than miscarriage verb שָׁכַל." }
    , { readingId? := some "R.OTTH.NUM.6.24-26.BLESSING"
        readingLabel := "The priests pronounce jussive benedictions invoking protection, grace, and shalom directly from YHWH"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly reflects the third-person jussive chain placing YHWH as active subject of \
          every blessing verb." }
    , { readingId? := some "R.HISC.KETEF.PREEXILIC_BLESSING"
        readingLabel := "Pre-exilic Paleo-Hebrew plaques attest the Priestly Blessing formula ca. 600 BCE"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly verified by the BASOR 334 high-resolution readings of KH1 and KH2 in Tomb 24." }
    , { readingId? := some "R.HISC.KETEF.APOTROPAIC_NOT_FULL_TORAH"
        readingLabel := "Amulet witness confirms early liturgical circulation without dating final Pentateuchal redaction"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Accurate epigraphic discipline recognizing KH2's condensed amuletic genre and avoiding \
          overclaiming full book redaction dates from a brief blessing inscription." }
    ]
  frictionResolutionSummary :=
    "Exodus 21:22-25 rules out escalating vengeance while leaving the exact grammatical referent \
    of אָסוֹן honestly open, and Ketef Hinnom ca. 600 BCE decisively refutes late-invention \
    denials of the Priestly Blessing while observing careful epigraphic scope limits. The formal \
    defensive-force theorem proves that every safeguard condition, including proportionality, is \
    independent: omitting proportionality strictly enlarges permitted force into unlawful excess."
  formalWitnessTheorem :=
    `DDF.LawAndEthics.ProportionalityNecessityAndSelfDefense.each_safeguard_independent

private def spiritDemocratizationJoelActs : PhilologicalDossier where
  dossierId := "PHIL.HTQ.008"
  hingeOrDomain := "Democratization of the prophetic Spirit across gender, age, and servile status"
  title := "Spirit outpouring on all flesh (al-kol-basar, Joel 2:28-32 / MT 3:1-5) and Pentecost witness (Acts 2:22-36)"
  sourceIds :=
    [ "SRC.CC.JOEL.2.28-32"
    , "SRC.NT.ACTS.2.22-36"
    ]
  language := .hebrew
  originalPhrase :=
    "אֶשְׁפּוֹךְ אֶת־רוּחִי עַל־כָּל־בָּשָׂר וְנִבְּאוּ בְּנֵיכֶם וּבְנוֹתֵיכֶם ... וְגַם עַל־הָעֲבָדִים וְעַל־הַשְּׁפָחוֹת ... כֹּל אֲשֶׁר־יִקְרָא בְּשֵׁם יְהוָה יִמָּלֵט / τοῦτον τὸν Ἰησοῦν ἀνέστησεν ὁ θεός, οὗ πάντες ἡμεῖς ἐσμεν μάρτυρες"
  transliteration :=
    "ʾešpôk ʾet-rûḥî ʿal-kol-bāśār wənibbəʾû bənêkem ûbənôtêkem ... wəgam ʿal-hāʿăbādîm wəʿal-haššəpāḥôt ... kōl ʾăšer-yiqrāʾ bəšēm YHWH yimmālēṭ / touton ton Iēsoun anestēsen ho theos, hou pantes hēmeis esmen martyres"
  morphologicalAndSyntacticAnalysis :=
    "In Joel 2:28-32 (MT 3:1-5), Qal imperfect 1cs אֶשְׁפּוֹךְ אֶת־רוּחִי ('I will pour out my \
    Spirit') governs the inclusive construct phrase עַל־כָּל־בָּשָׂר ('upon all flesh'), which \
    the oracle explicitly unpacks across three hierarchies that ancient societies stratified: \
    gender (בְּנֵיכֶם וּבְנוֹתֵיכֶם, 'your sons and your daughters', joint subjects of Niphal \
    weqatal וְנִבְּאוּ, 'shall prophesy'), generation (זִקְנֵיכֶם elders and בַּחוּרֵיכֶם youths), \
    and servile status introduced by emphatic additive וְגַם ('and even upon', עַל־הָעֲבָדִים \
    וְעַל־הַשְּׁפָחוֹת, male and female enslaved persons, MT 3:2). Verse 32 (MT 3:5) crowns the \
    promise with universalized invocation: כֹּל אֲשֶׁר־יִקְרָא בְּשֵׁם יְהוָה יִמָּלֵט ('everyone \
    who calls on the name of YHWH shall be delivered', Niphal imperfect of מָלַט). In Acts 2, \
    Peter quotes LXX Joel 3:1-5 at Pentecost (Acts 2:17-21, repeating καὶ προφητεύσουσιν after \
    enslaved men and women, τοὺς δούλους μου καὶ ... τὰς δούλας μου) and transitions immediately \
    to resurrection testimony in 2:22-36: transitive aorist τοῦτον τὸν Ἰησοῦν ἀνέστησεν ὁ θεός, \
    οὗ πάντες ἡμεῖς ἐσμεν μάρτυρες ('this Jesus God raised up, of which/whom all of us are \
    witnesses', v. 32), identifying the exalted Jesus as agent of the Spirit's outpouring \
    (ἐξέχεεν, v. 33) and Kyrios (v. 36) upon whose name hearers call for salvation."
  secondTempleAndManuscriptEvidence :=
    "MT Joel 3:1-5 (numbered 2:28-32 in English versions following the Vulgate) is stably \
    transmitted in Codex Leningradensis and corroborated at Qumran in 4QXII^c (4Q78). Old Greek \
    LXX Joel 3:1-5 (Codices Sinaiticus, Vaticanus, Alexandrinus) translates עַל־כָּל־בָּשָׂר as \
    ἐπὶ πᾶσαν σάρκα, הָעֲבָדִים / הַשְּׁפָחוֹת as τοὺς δούλους / τὰς δούλας, and יִמָּלֵט as \
    σωθήσεται ('shall be saved'), supplying the direct Greek bridge echoed in Acts 2:17-21 and \
    Romans 10:13. In Acts 2:22-36, Codices Sinaiticus (א, 01), Vaticanus (B, 03), Alexandrinus \
    (A, 02), and P74 solidly attest Peter's witness formula (οὗ πάντες ἡμεῖς ἐσμεν μάρτυρες); \
    Codex Bezae (D, 05) exhibits Western stylistic edits in the preceding Joel quotation (such as \
    αὐτῶν for ὑμῶν and omitting the repeated καὶ προφητεύσουσιν at v. 18) without altering the \
    inclusion of daughters and servants or the resurrection witness of v. 32. Exegetes honestly \
    distinguish Joel's immediate Judean covenant scope (2mp suffixes 'your sons and daughters' \
    localized to Mount Zion and Jerusalem in MT 3:5 preceding judgment on the nations in MT 4) \
    from Acts 2's expansive Pentecost reception extending the promise to 'all who are far off' \
    (Acts 2:39; compare Romans 10:12-13)."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.HTQ008.R1"
        readingLabel := "Joel 2:28-29 confines prophetic Spirit endowment to free elite males while excluding daughters and enslaved persons"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "The Hebrew text explicitly coordinates וּבְנוֹתֵיכֶם ('and your daughters') with \
          בְּנֵיכֶם under וְנִבְּאוּ and adds emphatic וְגַם extending the Spirit directly to \
          הָעֲבָדִים and הַשְּׁפָחוֹת." }
    , { readingId? := some "R.PHIL.HTQ008.R2"
        readingLabel := "Acts 2:32 omits God as the raising agent or lacks a named collective witness assertion"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Transitive aorist ἀνέστησεν takes nominative ὁ θεός as subject and τοῦτον τὸν \
          Ἰησοῦν as direct object, immediately followed by emphatic plural predicate πάντες \
          ἡμεῖς ἐσμεν μάρτυρες." }
    , { readingId? := some "R.CC.JOEL2.UNIVERSAL_SPIRIT_DEMOCRATIZATION"
        readingLabel := "Egalitarian Spirit outpouring dismantling age, gender, and servile barriers and opening salvation to all who call on the Lord"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in עַל־כָּל־בָּשָׂר, inclusive pairings across gender, age, and \
          servile rank, and כֹּל אֲשֶׁר־יִקְרָא בְּשֵׁם יְהוָה received in Acts 2 and Romans 10:13." }
    , { readingId? := some "R.CC.JOEL2.COVENANTAL_ZION_SCOPE"
        readingLabel := "Immediate Judean-covenant scope addressing every demographic class within restored Judah and Mount Zion"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Genuinely sustained in Joel's native post-locust horizon by 2mp Judean suffixes, \
          Mount Zion localization (MT 3:5), and the adjoining oracle against surrounding nations." }
    , { readingId? := some "R.GA.ACTS2.32.APOSTOLIC_WITNESS"
        readingLabel := "Peter appeals to a named corporate witness group publicly attesting the risen Jesus"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in οὗ πάντες ἡμεῖς ἐσμεν μάρτυρες spoken in Jerusalem alongside \
          the eleven." }
    , { readingId? := some "R.GA.ACTS2.32.NARRATED_KERYGMA"
        readingLabel := "The Pentecost speech attests early Christian proclamation as composed and transmitted in Acts"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Methodologically open historical reading treating the speech built from Joel 3 and \
          Psalms 16 and 110 as Lukan-framed kerygmatic testimony." }
    ]
  frictionResolutionSummary :=
    "Joel 2 and Acts 2 linguistically exclude restricting prophetic Spirit standing to privileged \
    males while keeping the immediate Judean horizon vs. universalized Pentecost expansion open \
    as complementary stages of reception. Under the formal community standing theorem, every \
    distinct vocation can be jointly represented with identically full standing across time."
  formalWitnessTheorem :=
    `DDF.HouseholdsAndEducation.Household.all_vocations_represented_with_full_standing

private def antiProsperityLamentAndQoheleth : PhilologicalDossier where
  dossierId := "PHIL.HTQ.009"
  hingeOrDomain := "Canonical repudiation of mechanical prosperity-retribution theology and empirical lament"
  title := "Empirical lament over wicked prosperity (Psalm 73) and stochastic contingency (et wa-fega, Ecclesiastes 9:11-12)"
  sourceIds :=
    [ "SRC.OT.WP.PS.73.1-28"
    , "SRC.CC.PS.73.1-17"
    , "SRC.CC.ECCL.9.11-12"
    ]
  language := .hebrew
  originalPhrase :=
    "שְׁלוֹם רְשָׁעִים אֶרְאֶה ... אַךְ־רִיק זִכִּיתִי לְבָבִי ... עַד־אָבוֹא אֶל־מִקְדְּשֵׁי־אֵל אָבִינָה לְאַחֲרִיתָם ... צוּר־לְבָבִי וְחֶלְקִי אֱלֹהִים לְעוֹלָם / כִּי־עֵת וָפֶגַע יִקְרֶה אֶת־כֻּלָּם"
  transliteration :=
    "šəlôm rəšāʿîm ʾerʾeh ... ʾak-rîq zikkîtî ləbābî ... ʿad-ʾābôʾ ʾel-miqdəšê-ʾēl ʾābînâ ləʾaḥărîtām ... ṣûr-ləbābî wəḥelqî ʾĕlōhîm ləʿôlām / kî-ʿēt wāpegaʿ yiqreh ʾet-kullām"
  morphologicalAndSyntacticAnalysis :=
    "In Psalm 73, Asaph opens by confessing near-collapse of faith (כִּמְעַט נָטָיוּ רַגְלָי, v. 2) \
    provoked by stark empirical observation: שְׁלוֹם רְשָׁעִים אֶרְאֶה ('I saw the flourishing \
    well-being of the wicked', v. 3). Verses 4-14 catalog their untroubled ease, sleek health, \
    violence, and growing wealth, driving the psalmist to bitter lament, אַךְ־רִיק זִכִּיתִי \
    לְבָבִי ('surely in vain have I kept my heart pure', v. 13), and agonizing perplexity \
    (עָמָל הִיא בְעֵינָי, v. 16). The sanctuary pivot in v. 17 (עַד־אָבוֹא אֶל־מִקְדְּשֵׁי־אֵל \
    אָבִינָה לְאַחֲרִיתָם, 'until I entered the sanctuaries of God; then I discerned their \
    ultimate end') never retracts the present empirical observation; instead, vv. 23-28 relocate \
    the supreme good from visible prosperity to enduring communion with God (צוּר־לְבָבִי \
    וְחֶלְקִי אֱלֹהִים לְעוֹלָם, 'rock of my heart and my portion forever', v. 26; compare v. 24 \
    וְאַחַר כָּבוֹד תִּקָּחֵנִי). In Ecclesiastes 9:11-12, Qoheleth uses the distinctive Late \
    Biblical Hebrew finite verb plus infinitive absolute (שַׁבְתִּי וְרָאֹה תַחַת־הַשֶּׁמֶשׁ, \
    'again I saw under the sun') to negate five classic merit-to-reward axioms in rapid \
    succession (swift/race, mighty/battle, wise/bread, discerning/wealth, knowledgeable/favor). \
    The causal clause כִּי־עֵת וָפֶגַע יִקְרֶה אֶת־כֻּלָּם joins עֵת ('time/juncture') and פֶגַע \
    ('unforeseen occurrence / chance collision') with Qal imperfect 3ms יִקְרֶה ('overtakes / \
    befalls unexpectedly') leveling every class alike (אֶת־כֻּלָּם), sealed by v. 12's stark \
    human epistemic finitude (לֹא־יֵדַע הָאָדָם אֶת־עִתּוֹ, snared suddenly like fish in a net)."
  secondTempleAndManuscriptEvidence :=
    "Psalm 73 (LXX Psalm 72) is transmitted stably in Codex Leningradensis, with only minor \
    orthographic Ketiv/Qere notations in v. 2 (nṭwy/nṭyw; špkh/špkw) and v. 16 (hwʾ/hyʾ) that \
    do not alter sense, corroborated by early Greek uncials (א, B, A: εἰρήνην ἁμαρτωλῶν v. 3; \
    εἰς τὰ ἔσχατα αὐτῶν v. 17; μετὰ δόξης προσελάβου με v. 24). Verse 24's verb לָקַח \
    ('receive/take', echoing Genesis 5:24 and 2 Kings 2:3-5) alongside v. 26 ('my flesh and my \
    heart may fail') genuinely sustains debate between temporal deliverance and post-mortem \
    communion. Ecclesiastes 9:11-12 is stably preserved in MT and rendered with exact fidelity in \
    LXX (ὅτι καιρὸς καὶ ἀπάντημα συναντήσεται τοῖς πᾶσιν αὐτοῖς, Codices Sinaiticus, Vaticanus, \
    Alexandrinus). Qumran scrolls 4QQoh^a (4Q109, mid-2nd c. BCE) and 4QQoh^b (4Q110) confirm \
    early Hebrew circulation of Qoheleth, and rabbinic canon discussions (m. Yadayim 3:5; \
    b. Shabbat 30b) explicitly retained Ecclesiastes inside the Writings rather than suppressing \
    its anti-retribution realism."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.HTQ009.R1"
        readingLabel := "Ecclesiastes 9:11-12 teaches mechanical prosperity retribution guaranteeing wealth and bread to the wise and righteous"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Qoheleth explicitly negates five merit-outcome pairings with fivefold לֹא and states \
          that unpredictable timing and chance (עֵת וָפֶגַע) overtake all alike under the sun." }
    , { readingId? := some "R.PHIL.HTQ009.R2"
        readingLabel := "Psalm 73:1-17 denies that wrongdoers visibly flourish or forbids honest lament over empirical injustice"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Asaph canonically voices שְׁלוֹם רְשָׁעִים אֶרְאֶה and אַךְ־רִיק זִכִּיתִי לְבָבִי \
          inside Israel's liturgical psalter without retracting the observable fact of wicked \
          prosperity." }
    , { readingId? := some "R.OTWP.PS73.SANCTUARY_PERSPECTIVE_TEMPORAL"
        readingLabel := "Sanctuary worship recalibrates envy by locating supreme good in present nearness to God"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in vv. 17 and 23-28 contrasting transient wealth with enduring \
          closeness to God ('for me, nearness to God is good', v. 28)." }
    , { readingId? := some "R.OTWP.PS73.ETERNAL_COMMUNION_BEYOND_DEATH"
        readingLabel := "Communion with God endures even when flesh and heart fail, anticipating reception into glory"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Textually sustained by כָּלָה שְׁאֵרִי וּלְבָבִי (v. 26) paired with לְעוֹלָם and \
          וְאַחַר כָּבוֹד תִּקָּחֵנִי (v. 24, echoing לָקַח in Genesis 5:24)." }
    , { readingId? := some "R.CC.PS73.HONEST_EMPIRICAL_LAMENT_AND_HORIZON"
        readingLabel := "Canonical worship validates candid empirical lament and reorients judgment toward long-horizon outcome"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by vv. 2-17's honest record of near-apostasy pivoting on \
          לְאַחֲרִיתָם in the sanctuary." }
    , { readingId? := some "R.CC.PS73.DEFERRED_RETRIBUTION_THEODICY_TENSION"
        readingLabel := "Deferred-retribution theodicy critique noting that present observable injustice remains unresolved in this life"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Honest critical observation reflecting the genuine structural gap between observable \
          wicked flourishing (vv. 3-14) and an unseen ultimate horizon (v. 17)." }
    , { readingId? := some "R.CC.ECCL9.ANTI_PROSPERITY_EMPIRICAL_REALISM"
        readingLabel := "Canonical refutation of naive prosperity-retribution theology acknowledging stochastic contingency under the sun"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in fivefold negation, כִּי־עֵת וָפֶגַע יִקְרֶה אֶת־כֻּלָּם, and \
          the explicit empirical scope qualifier תַּחַת־הַשֶּׁמֶשׁ." }
    , { readingId? := some "R.CC.ECCL9.RADICAL_SKEPTICAL_CONTINGENCY"
        readingLabel := "Skeptical-contingency reading highlighting resistance to smooth harmonization with mechanical retribution"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly supported by universal leveling verb יִקְרֶה אֶת־כֻּלָּם and v. 12's simile \
          of mortals suddenly trapped like fish in a cruel net." }
    ]
  frictionResolutionSummary :=
    "Psalm 73 and Ecclesiastes 9:11-12 canonically rule out mechanical prosperity formulas while \
    leaving both hopeful long-horizon communion and skeptical deferred-redress tension genuinely \
    open. The formal suffering-evidence theorem proves that an observed, uncompensated rise in \
    distress remains consistent with a redemptive forecast yet imposes a strict negative \
    log-likelihood-ratio evidential cost on every interior prior."
  formalWitnessTheorem :=
    `DDF.Reality.GoodPrivationAndSuffering.honestEvidentialCost

private def boundedCivilObedienceAndGallio : PhilologicalDossier where
  dossierId := "PHIL.HTQ.010"
  hingeOrDomain := "Bounded civil obedience, public philosophical warrant, and Roman epigraphic chronology"
  title := "Limits of civic obedience (Acts 5:29), Areopagus warrant (Acts 17:22-31), and the Gallio Delphi Inscription (51-52 CE)"
  sourceIds :=
    [ "SRC.NT.JA.ACTS.5.29"
    , "SRC.NT.ACTS.17.22-31"
    , "SRC.HISC.GALLIO.DELPHI"
    ]
  language := .greek
  originalPhrase :=
    "πειθαρχεῖν δεῖ θεῷ μᾶλλον ἢ ἀνθρώποις / πίστιν παρασχὼν πᾶσιν ἀναστήσας αὐτὸν ἐκ νεκρῶν / [Λ(ούκιος) Ἰού]νιος Γαλλίων ὁ φ[ίλος] μου κα[ὶ ἀνθύ]πατος [FD III 4, 286]"
  transliteration :=
    "peitharchein dei theōi mallon ē anthrōpois / pistin paraschōn pasin anastēsas auton ek nekrōn / [L(oukios) Iou]nios Galliōn ho ph[ilos] mou ka[i anthy]patos [FD III 4, 286]"
  morphologicalAndSyntacticAnalysis :=
    "In Acts 5:29, Peter and the apostles answer the council's prohibition on public speech with \
    impersonal necessity δεῖ governing present active infinitive πειθαρχεῖν (compound of πείθομαι \
    and ἀρχή, 'obey rightful governing authority', the same civic verb used in Titus 3:1) plus \
    comparative θεῷ μᾶλλον ἢ ἀνθρώποις ('God rather than human beings'). Applying the political \
    authority verb directly to God establishes a strict jurisdictional ceiling: civic compliance \
    terminates immediately whenever human rulers forbid truth-telling or command breach of divine \
    obligation. In Acts 17:22-31, Paul engages Stoic and Epicurean listeners at the Areopagus \
    through shared non-coercive reasoning, concluding in v. 31 with an aorist participial chain, \
    πίστιν παρασχὼν πᾶσιν ἀναστήσας αὐτὸν ἐκ νεκρῶν ('having furnished assurance/warrant to all \
    by raising him from the dead'). In Classical and Hellenistic forensic prose (Aristotle Rhet. \
    1.2; Polybius; Josephus), πίστιν παρέχω idiomatically denotes supplying credible proof or \
    public evidential assurance, while the surrounding judgment clause also allows taking πίστις \
    as God's solemn pledge of the appointed day; dative πᾶσιν explicitly opens the warrant to \
    public scrutiny. In the Delphi Inscription (FD III 4, 286), Claudius's letter preserves \
    imperial acclamation numeral τ]ὸ κϛʹ (26th, January to August 52 CE) and titles Gallio \
    ὁ φ[ίλος] μου κα[ὶ ἀνθύ]πατος ('my friend and proconsul'), directly matching Luke's rare \
    senatorial title ἀνθύπατος in Acts 18:12."
  secondTempleAndManuscriptEvidence :=
    "Acts 5:29 and 17:31 are firmly attested across Codices Sinaiticus (א, 01), Alexandrinus \
    (A, 02), Vaticanus (B, 03), Laudianus (E, 08), Ψ, 1739, and NA28 (Codex Bezae D 05 shows \
    minor Western phrasing variants at 17:31 without affecting πίστιν παρασχὼν or the raising \
    clause). Acts 5:29 also resonates with a widely recognized Greco-Roman and Jewish conscience \
    topos (compare Socrates in Plato Apology 29d, πείσομαι δὲ μᾶλλον τῷ θεῷ ἢ ὑμῖν, alongside \
    Daniel 3:16-18 and 2 Maccabees 7). The Gallio Inscription survives on nine limestone \
    fragments from the Temple of Apollo at Delphi (edited definitively by Andre Plassart, \
    Fouilles de Delphes III 4, 286, 1970; J. H. Oliver, 1989 no. 31). Strict epigraphic accuracy \
    records two boundaries: Plassart's revised join omits the older conjectural restoration 'of \
    Achaia' after ἀνθύπατος (though Delphi stood in senatorial Achaia, securing Gallio's \
    province), and the inscription addresses Delphic depopulation rather than mentioning Paul's \
    Corinthian hearing. It anchors Gallio's proconsulship to 51-52 CE (with minor debate over \
    52-53 CE), serving as the primary external chronological anchor for Pauline history."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.HTQ010.R1"
        readingLabel := "Acts 5:29 enjoins unconditional obedience to human authorities even when rulers forbid truthful testimony or command disobedience to God"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Comparative πειθαρχεῖν δεῖ θεῷ μᾶλλον ἢ ἀνθρώποις states the exact reverse: divine \
          duty overrides human decrees whenever rulers contradict moral or truthful obligation." }
    , { readingId? := some "R.PHIL.HTQ010.R2"
        readingLabel := "The Gallio Delphi Inscription explicitly names the apostle Paul and records his Corinthian judicial hearing"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "FD III 4, 286 is Claudius's imperial letter regarding Delphic depopulation naming \
          Lucius Junius Gallio as proconsul during Claudius's 26th acclamation in 52 CE; it \
          anchors Pauline chronology externally without naming Paul." }
    , { readingId? := some "R.JA.ACTS5.BOUNDED_CIVIL_OBEDIENCE"
        readingLabel := "Explicit moral limit on human institutional authority whenever rulers forbid truthfulness or command violation of divine duty"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly translates πειθαρχεῖν δεῖ θεῷ μᾶλλον ἢ ἀνθρώποις in Acts 5:29." }
    , { readingId? := some "R.GA.ACTS17.31.PUBLIC_ASSURANCE"
        readingLabel := "The reported resurrection supplies a public evidential warrant open to scrutiny by all"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by Hellenistic forensic idiom πίστιν παρασχὼν paired with \
          universal recipient dative πᾶσιν." }
    , { readingId? := some "R.GA.ACTS17.31.DIVINE_PLEDGE"
        readingLabel := "The raising primarily functions as God's solemn pledge of the appointed future judgment"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Equally sustained by the preceding clauses naming a fixed judgment day and appointed \
          judge, reading πίστις as divine assurance/pledge." }
    , { readingId? := some "R.HISC.GALLIO.PAULINE_CHRONOLOGY_ANCHOR"
        readingLabel := "Delphi inscription fixes Gallio's Achaian proconsulship to 51-52 CE as the primary external Pauline anchor"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly anchored by Claudius's preserved 26th imperatorial acclamation (κϛʹ, early \
          to mid 52 CE) naming Gallio as proconsul governing Delphi's province." }
    , { readingId? := some "R.HISC.GALLIO.CHRONOLOGICAL_RANGE_LIMIT"
        readingLabel := "Epigraphic date fixes Gallio's office tenure without independently documenting Paul's Corinthian hearing"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Accurate epigraphic scope discipline honoring fragment lacunae, the 51-52 vs. 52-53 \
          CE scholarly range, and the inscription's civic Delphic subject matter." }
    ]
  frictionResolutionSummary :=
    "Acts 5:29 rules out unconditional state absolutism, Acts 17:31 grounds persuasion in public \
    warrant rather than coercion, and the Delphi Inscription fixes Gallio's 51-52 CE window while \
    keeping epigraphic scope honest. The formal civic-pluralism theorem proves that a neutral \
    harm-floor law simultaneously allows opposed declarations without penalty, sanctions actual \
    harm overruns, and rejects every coerced ideological oath."
  formalWitnessTheorem :=
    `DDF.LawAndEthics.FreedomOfConscienceAndCivicPluralism.DividedCouncil.neutral_harm_floor_pluralism

private def corinthianAssemblyOrderAndTableEquity : PhilologicalDossier where
  dossierId := "PHIL.HTQ.011"
  hingeOrDomain := "Textual criticism of 1 Corinthians 14:34-35 (Western transposition) vs. 11:5 and table equity"
  title := "Western transposition of 1 Corinthians 14:34-35 (vs. 11:5) and socio-economic shaming in 1 Corinthians 11:17-34"
  sourceIds :=
    [ "SRC.NT.PAUL.1COR.14.26-40"
    , "SRC.NT.PAUL.1COR.11.17-34"
    ]
  language := .greek
  originalPhrase :=
    "οἱ ἄλλοι διακρινέτωσαν ... αἱ γυναῖκες ἐν ταῖς ἐκκλησίαις σιγάτωσαν ... πάντα δὲ εὐσχημόνως καὶ κατὰ τάξιν γινέσθω / καταισχύνετε τοὺς μὴ ἔχοντας ... μὴ διακρίνων τὸ σῶμα ... ἀλλήλους ἐκδέχεσθε"
  transliteration :=
    "hoi alloi diakrinetōsan ... hai gynaikes en tais ekklēsiais sigatōsan ... panta de euschēmonōs kai kata taxin ginesthō / kataischynete tous mē echontas ... mē diakrinōn to sōma ... allēlous ekdechesthe"
  morphologicalAndSyntacticAnalysis :=
    "In 1 Corinthians 14:26-40, Paul orders chaotic Corinthian worship around intelligibility and \
    turn-taking (πάντα δὲ εὐσχημόνως καὶ κατὰ τάξιν γινέσθω, v. 40), using the identical present \
    imperative verb σιγάω ('keep silent / yield the floor in turn') three times in one sequence: \
    for an uninterpreted tongue-speaker (σιγάτω, v. 28), for a seated prophet when another \
    receives a revelation (ὁ πρῶτος σιγάτω, v. 30), and for women (αἱ γυναῖκες ἐν ταῖς \
    ἐκκλησίαις σιγάτωσαν, v. 34, immediately followed by εἰ δέ τι μαθεῖν θέλουσιν, ἐν οἴκῳ τοὺς \
    ἰδίους ἄνδρας ἐπερωτάτωσαν, 'if they wish to learn something, let them ask their own husbands \
    at home', v. 35). Critically, in 1 Corinthians 11:5 of the exact same epistle, Paul \
    explicitly presupposes women praying and prophesying aloud in the assembled congregation \
    (πᾶσα δὲ γυνὴ προσευχομένη ἢ προφητεύουσα), generating acute intra-letter tension against \
    taking 14:34-35 as an absolute gag on all female worship speech. Two additional syntactic \
    cruxes govern 14:33b-36: first, unpunctuated early Greek leaves 14:33b (ὡς ἐν πάσαις ταῖς \
    ἐκκλησίαις τῶν ἁγίων, 'as in all the churches of the saints') open to attaching either \
    backward to v. 33a ('God is not a God of disorder but of peace, as in all the churches') or \
    forward to v. 34 (NA28 punctuation, framing silence as wide ecclesial custom); second, the \
    quotation-and-rebuttal reading construes vv. 34-35 as a Corinthian slogan that Paul quotes \
    and immediately counters with emphatic disjunctive ἤ in v. 36 (ἢ ἀφ᾽ ὑμῶν ὁ λόγος τοῦ θεοῦ \
    ἐξῆλθεν, ἢ εἰς ὑμᾶς μόνους κατήντησεν;). In 1 Corinthians 11:17-34, \
    Paul rebukes wealthy diners whose private early feasting leaves working poor members hungry, \
    asking καταισχύνετε τοὺς μὴ ἔχοντας; ('do you humiliate the have-nots?', v. 22). Accordingly, \
    v. 29's participial phrase μὴ διακρίνων τὸ σῶμα ('not discerning the body', standing without \
    any genitive qualifier in the earliest witnesses) holds simultaneous resonance between \
    Christ's crucified body (vv. 24, 27) and the gathered communal body whose poor members are \
    shamed, culminating in the concrete solidarity imperative ἀλλήλους ἐκδέχεσθε ('wait for one \
    another', v. 33)."
  secondTempleAndManuscriptEvidence :=
    "1 Corinthians 14:34-35 presents one of the most consequential displacement cruxes in New \
    Testament textual criticism: NO extant Greek manuscript omits vv. 34-35 altogether, yet the \
    entire Western witness stream, including Codex Claromontanus (D, 06), Codex Augiensis (F, \
    010), Codex Boernerianus (G, 012), Old Latin (ar, b, d, f, g), and Ambrosiaster, places \
    vv. 34-35 AFTER v. 40, whereas P46 (ca. 200 CE), Codex Sinaiticus (א, 01), Codex Vaticanus \
    (B, 03), Codex Alexandrinus (A, 02), and the Majority text place them after v. 33 (minuscule \
    88* places them after v. 40 while corrector 88^c marks insertion after v. 33; Codex Vaticanus \
    B carries a marginal distigma/umlaut mark at the end of v. 33 whose exact scribal meaning \
    remains actively debated). Textual and Pauline scholars therefore keep multiple live \
    hypotheses on the table: early marginal interpolation inserted into two locations, authentic \
    Pauline regulation of disruptive questioning or prophetic weighing (v. 29 διακρινέτωσαν) \
    transposed by Western scribes to smooth v. 33 to v. 36, a Corinthian slogan quoted in \
    vv. 34-35 and rebutted by emphatic ἤ in v. 36 (Wilson 2022 and prior proponents), attaching \
    v. 33b backward to v. 33a versus forward to v. 34, or a broader restriction held in tension \
    with 11:5. At 1 Corinthians 11:29, earliest manuscripts P46, א*, A, B, C*, 33, and \
    NA28 unanimously read unqualified τὸ σῶμα (without ἀναξίως or τοῦ κυρίου, both secondary \
    expansions in א², C³, D, K, L, Majority), anchoring discernment directly to table solidarity \
    with τοὺς μὴ ἔχοντας."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.HTQ011.R1"
        readingLabel := "Extant Greek manuscripts either omit 1 Corinthians 14:34-35 completely or place them uniformly with zero displacement variation"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Both extremes contradict the manuscript record: every extant Greek manuscript includes \
          vv. 34-35, yet the entire Western tradition (D, F, G, Old Latin, 88*) transposes them \
          after v. 40 against P46, א, A, and B after v. 33." }
    , { readingId? := some "R.PHIL.HTQ011.R2"
        readingLabel := "Earliest manuscripts of 1 Corinthians 11:29 (P46, א*, A, B) add the genitive τοῦ κυρίου to sever 'the body' from socio-economic solidarity"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "P46, א*, A, B, and C* end v. 29 at unqualified τὸ σῶμα (τοῦ κυρίου is a secondary \
          scribal expansion), preserving direct syntactic linkage to καταισχύνετε τοὺς μὴ ἔχοντας \
          (v. 22) and ἀλλήλους ἐκδέχεσθε (v. 33)." }
    , { readingId? := some "R.PAUL.1COR.14.26-40.ORDERED_PARTICIPATION"
        readingLabel := "Silence regulates turn-taking and specific disruptive questioning or weighing rather than barring women's speech altogether"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Strongly grounded in the threefold turn-taking σιγάω pattern (vv. 28, 30, 34), \
          explicit presupposition of women praying and prophesying in 11:5, and v. 35's specific \
          reference to learning questions." }
    , { readingId? := some "R.PAUL.1COR.14.26-40.GENERAL_SILENCE"
        readingLabel := "A broad restriction on women's public speech in the gathered assembly"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Matches the unqualified surface wording of vv. 34-35 in isolation, yet faces acute \
          friction with 1 Corinthians 11:5 and the Western manuscript transposition after v. 40, \
          requiring heavy harmonizing premises to sustain." }
    , { readingId? := none
        readingLabel := "Quotation-and-rebuttal reading: Paul quotes a Corinthian silencing slogan in 14:34-35 and rejects it with emphatic ἤ in v. 36"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Motivated by the tension with 1 Cor 11:5 and the sharp disjunctive question opening \
          v. 36 (ἢ ἀφ᾽ ὑμῶν ... ἢ εἰς ὑμᾶς μόνους), yet constrained because vv. 34-35 carry no \
          explicit quotation marker and require rhetorical inference to detect a speaker shift." }
    , { readingId? := none
        readingLabel := "Both punctuation attachments of 14:33b ('as in all the churches of the saints'): backward to v. 33a (God of peace) or forward to v. 34"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Unpunctuated early manuscripts leave v. 33b syntactically open to close v. 33a \
          (paralleling Paul's church-wide appeals in 4:17; 7:17; 11:16) or open v. 34 (NA28)." }
    , { readingId? := some "R.PAUL.1COR.11.17-34.TABLE_EQUITY"
        readingLabel := "Discerning the body requires safeguarding poorer members from humiliation at the common meal"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in καταισχύνετε τοὺς μὴ ἔχοντας (v. 22), P46/B's unqualified τὸ \
          σῶμα (v. 29), and the closing remedy ἀλλήλους ἐκδέχεσθε (v. 33)." }
    , { readingId? := some "R.PAUL.1COR.11.17-34.SACRAMENTAL_DISCERNMENT"
        readingLabel := "Discerning the body means recognizing Christ's self-giving presence in the Eucharistic supper"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by vv. 24-27 naming the bread τοῦτό μού ἐστιν τὸ σῶμα and warning \
          against profaning the body and blood of the Lord." }
    ]
  frictionResolutionSummary :=
    "Manuscript collation rules out denying the Western transposition of 1 Corinthians 14:34-35 \
    and rules out importing secondary τοῦ κυρίου into 11:29 to erase table equity, while keeping \
    ordered participation and sacramental/communal discernment open alongside constrained \
    general-silence readings. Under the formal mixed-transmission theorem, crossing textual \
    profiles across witness families formally exclude any single uncontaminated vertical stemma."
  formalWitnessTheorem :=
    `DDF.History.CanonFormationAndTextualTransmission.MixedCopy.mixed_table_excludes_stemma

private def johannineTruthBoundaryVsDiotrephes : PhilologicalDossier where
  dossierId := "PHIL.HTQ.012"
  hingeOrDomain := "Incarnational truth boundary, anti-authoritarian ecclesial critique, and pre-Nicene liturgy"
  title := "Incarnational safeguarding (2 John 7-11), Diotrephes' gatekeeping (3 John 9-11), and Melito's Peri Pascha"
  sourceIds :=
    [ "SRC.CC.2JOHN.7-11"
    , "SRC.NT.CR.3JOHN.9-11"
    , "SRC.HISC.MELITO.PERIPASCHA"
    ]
  language := .greek
  originalPhrase :=
    "οἱ μὴ ὁμολογοῦντες Ἰησοῦν Χριστὸν ἐρχόμενον ἐν σαρκί ... μὴ λαμβάνετε αὐτὸν εἰς οἰκίαν ... κοινωνεῖ τοῖς ἔργοις αὐτοῦ τοῖς πονηροῖς / ὁ φιλοπρωτεύων αὐτῶν Διοτρέφης ... λόγοις πονηροῖς φλυαρῶν ... ἐκ τῆς ἐκκλησίας ἐκβάλλει / ὁ κρεμάσας τὴν γῆν κρέμαται ... ὁ θεὸς πεφόνευται [Melito]"
  transliteration :=
    "hoi mē homologountes Iēsoun Christon erchomenon en sarki ... mē lambanete auton eis oikian ... koinōnei tois ergois autou tois ponērois / ho philoproteuōn autōn Diotrephēs ... logois ponerois phlyarōn ... ek tēs ekklēsias ekballei / ho kremasas tēn gēn krematai ... ho theos pephoneutai [Melito]"
  morphologicalAndSyntacticAnalysis :=
    "Read as paired companion epistles, 2 John and 3 John draw a razor-sharp lexical distinction \
    between targeted doctrinal safeguarding and ego-driven clerical gatekeeping. In 2 John 7-11, \
    the Elder warns a house church against itinerant deceivers (πλάνοι) denying real embodied \
    humanity: οἱ μὴ ὁμολογοῦντες Ἰησοῦν Χριστὸν ἐρχόμενον ἐν σαρκί (present middle/passive \
    participle ἐρχόμενον plus ἐν σαρκί, 'coming in flesh', paralleling 1 John 4:2's perfect \
    ἐληλυθότα). Verse 9 indicts πᾶς ὁ προάγων ('everyone who runs ahead' beyond Christ's \
    teaching), and vv. 10-11 forbid receiving such traveling teachers into the congregational home \
    (εἰς οἰκίαν) or offering formal missionary commendation (χαίρειν αὐτῷ μὴ λέγετε), because \
    hosting and endorsing them entails active operational complicity (κοινωνεῖ τοῖς ἔργοις αὐτοῦ \
    τοῖς πονηροῖς). Immediately beside it, 3 John 9-11 condemns the pathological inversion when \
    a local figure weaponizes hospitality refusal for personal dominance: ὁ φιλοπρωτεύων αὐτῶν \
    Διοτρέφης (NT hapax participle φιλοπρωτεύων, 'loving to be first / craving preeminence') \
    rejects faithful emissaries (οὐκ ἐπιδέχεται), spreads malicious nonsense (λόγοις πονηροῖς \
    φλυαρῶν, NT hapax φλυαρέω), blocks willing hosts (κωλύει), and retaliatorily expels members \
    (ἐκ τῆς ἐκκλησίας ἐκβάλλει), summed up under the warning μὴ μιμοῦ τὸ κακὸν ἀλλὰ τὸ ἀγαθόν \
    (v. 11). In the same Asia Minor milieu ca. 160-170 CE, Melito of Sardis's Peri Pascha §§96, \
    104 unites Creator identity with genuine crucified flesh via dramatic active-passive \
    antitheses: ὁ κρεμάσας τὴν γῆν κρέμαται ... ὁ θεὸς πεφόνευται ... οὗτός ἐστιν ὁ ποιήσας \
    τὸν οὐρανὸν καὶ τὴν γῆν."
  secondTempleAndManuscriptEvidence :=
    "In 2 John 7-11, Codices Sinaiticus (א, 01), Alexandrinus (A, 02), and Vaticanus (B, 03) \
    strongly attest ἐξῆλθον ('went out', v. 7) and προάγων ('runs ahead', v. 9) over later \
    Byzantine εἰσῆλθον and παραβαίνων; Irenaeus (Adversus Haereses 1.16.3; 3.16.8) independently \
    cites 2 John 7-8, 10-11 in late second-century anti-docetic polemic. In 3 John 9-11, א and \
    A read ἔγραψά τι, B reads second-person ἔγραψας τι, and C omits τι, while all witnesses \
    unanimously preserve the fourfold moral indictment of Diotrephes without assigning him any \
    formal episcopal title. Melito of Sardis's Peri Pascha was rediscovered in third-to-fourth-\
    century Greek papyri (P.Bodmer XIII and P.Chester Beatty XII / P.Mich. 5553; S. G. Hall, \
    Oxford 1979) corroborated by Coptic, Syriac, Latin, and Georgian versions; Hall's critical \
    edition confirms vivid present passive κρέμαται followed by perfect passives (πέπηκται, \
    ἐστήρικται, πεφόνευται). Patristic scholars honestly note that Melito's unguarded poetic \
    paradox 'God is murdered' predates Nicene and Chalcedonian two-natures precision and invites \
    debate over early Asianic monarchian rhetoric, even while disproving theories that high \
    Creator-Christology began only in the fourth century."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.HTQ012.R1"
        readingLabel := "2 John 7-11 licenses status-seeking local leaders to slander and expel faithful church members"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "2 John 7-11 strictly scopes refusal of missionary hosting to itinerant teachers \
          denying Jesus Christ coming ἐν σαρκί, while its companion epistle 3 John 9-11 expressly \
          condemns Diotrephes' φιλοπρωτεύων slander, obstruction, and expulsion as evil." }
    , { readingId? := some "R.PHIL.HTQ012.R2"
        readingLabel := "Liturgical identification of the crucified Christ with the Creator of heaven and earth originated only at the fourth-century Council of Nicaea"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Melito of Sardis's Peri Pascha §§96 and 104 (ca. 160-170 CE, preserved in Greek \
          papyri P.Bodmer XIII and P.Chester Beatty XII) explicitly predicates creating heaven \
          and earth of the crucified Lord over 150 years before Nicaea." }
    , { readingId? := some "R.CC.2JOHN.INCARNATIONAL_SAFEGUARDING_BOUNDARY"
        readingLabel := "Targeted anti-deception safeguarding withholding house-church sponsorship from anti-incarnational itinerant teachers"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in ἐρχόμενον ἐν σαρκί, congregational hosting idiom (εἰς οἰκίαν), \
          and operational complicity (κοινωνεῖ τοῖς ἔργοις αὐτοῦ τοῖς πονηροῖς)." }
    , { readingId? := some "R.CC.2JOHN.SECTARIAN_SHUNNING_RISK"
        readingLabel := "Intra-community boundary-policing critique noting historical overbroad shunning risk in forbidding even a greeting"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Textually grounded in the stark phrasing χαίρειν αὐτῷ μὴ λέγετε, recognizing its \
          documented misuse when detached from anti-docetic safeguarding and 3 John's counter-check." }
    , { readingId? := some "R.CR.3JOHN.INSTITUTIONAL_CAPTURE_DIAGNOSIS"
        readingLabel := "Institutional-capture diagnosis condemning preeminence-seeking slander, obstruction, and retaliatory expulsion"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in φιλοπρωτεύων, λόγοις πονηροῖς φλυαρῶν, τοὺς βουλομένους κωλύει, \
          and ἐκ τῆς ἐκκλησίας ἐκβάλλει." }
    , { readingId? := some "R.CR.3JOHN.JURISDICTIONAL_LOCAL_VS_ITINERANT"
        readingLabel := "Jurisdictional-friction reading viewing Diotrephes through emerging local leadership vs. itinerant emissaries"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "A live historical reconstruction compatible with the Elder's moral rebuke, yet \
          constrained textually because 3 John assigns Diotrephes no episcopal office title and \
          evaluates his acts directly as malicious conduct." }
    , { readingId? := some "R.HISC.MELITO.PRENICENE_CREATOR_LITURGY"
        readingLabel := "Second-century Paschal homily identifies the crucified Christ with the Creator of heaven and earth"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly attested in Melito Peri Pascha §§96, 104 across P.Bodmer XIII and P.Chester \
          Beatty XII ca. 160-170 CE." }
    , { readingId? := some "R.HISC.MELITO.RHETORICAL_MODALISM_DEBATE"
        readingLabel := "Poetic antithesis lacks later hypostatic precision and invites debate over early Asianic monarchian diction"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Honest patristic qualification noting that unguarded phrases like ὁ θεὸς πεφόνευται \
          predate Chalcedonian two-natures definitions without specifying formal hypostatic rules." }
    , { readingId? := some "R.HISC.MELITO.AGENT_CULTIC_EXCEPTION"
        readingLabel := "Commissioned-agent reading qualifying Melito's Paschal creator liturgy as delegated divine address"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Melito's Peri Pascha §§96 and 104 directly predicate creating heaven and earth \
          (ὁ ποιήσας τὸν οὐρανὸν καὶ τὴν γῆν) and ὁ θεὸς πεφόνευται of the crucified Lord \
          without stating a delegated-worship exception in the homily itself; absorbing this \
          liturgy into a non-Creator agent frame adds an interpretive qualification beyond the \
          local text." }
    ]
  frictionResolutionSummary :=
    "Reading 2 John and 3 John together rules out weaponizing truth boundaries for clerical ego \
    while preserving incarnational safeguarding, and Melito's Peri Pascha disproves late-Nicene \
    invention theories while inviting two-natures clarity. The formal incarnation theorem proves \
    that possessing complete divine and complete embodied human nature-profiles strictly excludes \
    monophysite collapse into a single flattened nature."
  formalWitnessTheorem :=
    `DDF.Theology.IncarnationTwoNaturesLogicalConsistency.Frame.complete_excludes_collapse

private def deuteronomyTwentySiegeAndHerem : PhilologicalDossier where
  dossierId := "PHIL.HTQ.013"
  hingeOrDomain := "Hard ethical texts: siege forced labor, Canaanite city herem, and tree restraint (Deut 20:10-20)"
  title := "Siege surrender forced labor (lamas), total ban (lo tehayyeh kol neshamah), and orchard protection in Deuteronomy 20:10-20"
  sourceIds :=
    [ "SRC.SE1.DEUT.20.10-20"
    ]
  language := .hebrew
  originalPhrase :=
    "וְהָיוּ לְךָ לָמַס וַעֲבָדוּךָ ... לֹא תְחַיֶּה כָּל־נְשָׁמָה כִּי־הַחֲרֵם תַּחֲרִימֵם ... לֹא־תַשְׁחִית אֶת־עֵצָהּ"
  transliteration :=
    "wəhāyû ləkā lāmas waʿăbādûkā ... lōʾ təḥayyeh kol-nəšāmâ kî-haḥărēm taḥărîmēm ... lōʾ-tašḥît ʾet-ʿēṣāh"
  morphologicalAndSyntacticAnalysis :=
    "Deuteronomy 20:10-20 splits military engagement into two sharply contrasted statutory tiers. \
    For distant cities (vv. 10-15), peace surrender imposes tributary forced labor (לָמַס \
    וַעֲבָדוּךָ, 'corvee labor and servitude', v. 11), while refusal leads to killing every \
    adult male (כָּל־זְכוּרָהּ, v. 13) and taking women and children as war spoil (vv. 14-15). \
    For the local Canaanite cities (vv. 16-18), Piel imperfect 2ms לֹא תְחַיֶּה כָּל־נְשָׁמָה \
    ('you shall not let anything that breathes remain alive', v. 16) is reinforced by Hiphil \
    infinitive absolute plus imperfect כִּי־הַחֲרֵם תַּחֲרִימֵם ('you shall utterly place them \
    under the sacred ban', v. 17) to prevent cultic assimilation (v. 18). Verses 19-20 then \
    impose explicit ecological restraint during prolonged sieges: לֹא־תַשְׁחִית אֶת־עֵצָהּ \
    ('you shall not destroy its fruit trees'), asking rhetorically כִּי הָאָדָם עֵץ הַשָּׂדֶה \
    ('is a tree of the field a human being to come under siege?')."
  secondTempleAndManuscriptEvidence :=
    "Codex Leningradensis (MT) and the Samaritan Pentateuch transmit the two-tier warfare rules \
    and orchard prohibition stably, with fragmentary Qumran witnesses (4QDeut^f, 4QDeut^k2) \
    confirming early Hebrew circulation. Old Greek LXX Deuteronomy 20:16 renders לֹא תְחַיֶּה \
    כָּל־נְשָׁמָה literally as οὐ ζωγρήσετε πᾶν ἐμπνέον ('you shall not take alive anything \
    breathing') and v. 17 as ἀναθέματι ἀναθεματιεῖτε αὐτούς ('you shall devote them to the ban'). \
    Philo (Special Laws 4.219-229) and Josephus (Antiquities 4.296-300) emphasize the peace offer \
    and fruit-tree protection while leaving the plain wording of vv. 16-18 intact. Philologically, \
    vv. 19-20 cannot erase the explicit human-target command in vv. 16-18 or the forced-labor \
    clause in v. 11; the collision with non-fungible individual standing remains textually real."
  readingVerdicts :=
    [ { readingId? := some "R.SE1.DEUT.20.10-20.HEREM_AND_FORCED_LABOR_CRISIS"
        readingLabel := "Plain siege legislation imposes tributary forced labor, war captivity, and total human-population herem"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in לָמַס וַעֲבָדוּךָ (v. 11), לֹא תְחַיֶּה כָּל־נְשָׁמָה (v. 16), \
          and כִּי־הַחֲרֵם תַּחֲרִימֵם (v. 17), matching LXX οὐ ζωγρήσετε πᾶν ἐμπνέον." }
    , { readingId? := some "R.SE1.DEUT.20.10-20.ECOLOGICAL_AND_SIEGE_RESTRAINT"
        readingLabel := "Siege law establishes explicit ecological protection for fruit-bearing trees against scorched-earth warfare"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in vv. 19-20 (לֹא־תַשְׁחִית אֶת־עֵצָהּ), restricting siege clearing \
          to non-fruit trees while leaving the human-target herem tension in vv. 16-18 unresolved." }
    ]
  frictionResolutionSummary :=
    "Deuteronomy 20:10-20 establishes genuine ecological restraint on orchards in vv. 19-20 while \
    leaving an acute plain-sense ethical collision with noncombatant immunity and non-fungible \
    standing in vv. 11-18. Stage 1 philology refuses to smooth away לֹא תְחַיֶּה כָּל־נְשָׁמָה \
    and hands the conflict openly to Stage 2 with all three symmetric revision paths intact."
  formalWitnessTheorem :=
    `DDF.LawAndEthics.JustWarNoncombatantImmunityAndLimits.Witness.neither_conduct_limit_substitutes_for_the_other

private def firstSamuelFifteenAmalekCommand : PhilologicalDossier where
  dossierId := "PHIL.HTQ.014"
  hingeOrDomain := "Hard ethical texts: explicit noncombatant enumeration in the Amalek command (1 Sam 15:1-23)"
  title := "Enumerated ban against Amalek (me-olel we-ad yoneq) and obedience over sacrifice in 1 Samuel 15:1-23"
  sourceIds :=
    [ "SRC.SE2.1SAM.15.1-23"
    ]
  language := .hebrew
  originalPhrase :=
    "וְהַחֲרַמְתֶּם אֶת־כָּל־אֲשֶׁר־לוֹ וְלֹא תַחְמֹל עָלָיו וְהֵמַתָּה מֵאִישׁ עַד־אִשָּׁה מֵעֹלֵל וְעַד־יוֹנֵק ... הִנֵּה שְׁמֹעַ מִזֶּבַח טוֹב"
  transliteration :=
    "wəhaḥăramtem ʾet-kol-ʾăšer-lô wəlōʾ taḥmōl ʿālāyw wəhēmattâ mēʾîš ʿad-ʾiššâ mēʿōlēl wəʿad-yônēq ... hinnēh šəmōaʿ mizzebaḥ ṭôb"
  morphologicalAndSyntacticAnalysis :=
    "In 1 Samuel 15:3, prophetic commission stacks Hiphil weqatal וְהַחֲרַמְתֶּם ('and you shall \
    devote to the ban'), prohibitive וְלֹא תַחְמֹל ('you shall not spare'), and causative Hiphil \
    וְהֵמַתָּה ('you shall put to death') over an explicit merismic enumeration of noncombatants \
    and livestock: מֵאִישׁ עַד־אִשָּׁה מֵעֹלֵל וְעַד־יוֹנֵק ('from man to woman, from child to \
    nursing infant', followed by ox, sheep, camel, and donkey). Verses 8-9 narrate execution of \
    the population by the sword (הֶחֱרִים לְפִי־חָרֶב) while Saul spares King Agag and prime \
    livestock for sacrifice, provoking Samuel's prophetic maxim in vv. 22-23: הִנֵּה שְׁמֹעַ \
    מִזֶּבַח טוֹב ('behold, to listen/obey is better than sacrifice'). Because v. 3 explicitly \
    itemizes infants and nursing children alongside a narrative execution report in vv. 8-9, a \
    purely hyperbolic ANE reading is linguistically constrained relative to the plain text, even \
    though Amalekites later reappear in 1 Samuel 27:8 and 30:1."
  secondTempleAndManuscriptEvidence :=
    "MT Codex Leningradensis and Old Greek LXX (1 Kingdoms 15:3, Codices Vaticanus and \
    Alexandrinus: καὶ ἀποκτενεῖς ἀπὸ ἀνδρὸς καὶ ἕως γυναικὸς καὶ ἀπὸ νηπίου ἕως θηλάζοντος) \
    agree on the explicit enumeration of women, children, and nursing infants. Qumran scroll \
    4QSam^a preserves fragments of 1 Samuel 15 confirming early transmission of the narrative \
    framework (with minor expansions in vv. 24-32 not removing v. 3). Later Amalekite survival \
    in 1 Samuel 27:8 and 30:1 demonstrates that the historical region was not emptied, motivating \
    ANE warfare-hyperbole proposals, yet does not erase the literal syntax of the spoken command \
    in v. 3 or the ethical collision with noncombatant immunity."
  readingVerdicts :=
    [ { readingId? := some "R.SE2.1SAM.15.1-23.INFANT_KILLING_ETHICAL_CONFLICT"
        readingLabel := "Plain command explicitly names women, children, and nursing infants for lethal ban, colliding directly with noncombatant immunity"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in Hiphil וְהֵמַתָּה paired with מֵאִישׁ עַד־אִשָּׁה מֵעֹלֵל וְעַד־יוֹנֵק \
          in both MT and LXX (ἀπὸ νηπίου ἕως θηλάζοντος)." }
    , { readingId? := some "R.SE2.1SAM.15.1-23.AMALEK_HYPERBOLIC_WARFARE"
        readingLabel := "ANE total-victory hyperbole reading appealing to later Amalekite survival in 1 Samuel 27 and 30"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Motivated by later narrative survival of Amalekites (1 Sam 27:8; 30:1) and comparative \
          royal inscriptions, yet linguistically constrained because v. 3 itemizes nursing infants \
          under explicit Hiphil command וְהֵמַתָּה and vv. 8-9 report actual slaughter." }
    , { readingId? := some "R.SE2.1SAM.15.1-23.OBEDIENCE_OVER_RITUAL"
        readingLabel := "Prophetic critique in vv. 22-23 prioritizes moral obedience over cultic ritual display"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in Samuel's poetic oracle הִנֵּה שְׁמֹעַ מִזֶּבַח טוֹב in vv. 22-23, \
          a distinct prophetic principle that does not dissolve the ethical tension of v. 3." }
    ]
  frictionResolutionSummary :=
    "In 1 Samuel 15:2-3, the plain-sense reading stands at the highest Stage 1 tier while ANE \
    hyperbole is linguistically constrained by the explicit infant enumeration. Stage 1 priority \
    therefore registers an unresolved computed tension against non-fungible bearer standing (N), \
    preserving all three symmetric revision paths honestly."
  formalWitnessTheorem :=
    `DDF.LawAndEthics.JustWarNoncombatantImmunityAndLimits.Witness.neither_conduct_limit_substitutes_for_the_other

private def numbersThirtyOneMidianWarfare : PhilologicalDossier where
  dossierId := "PHIL.HTQ.015"
  hingeOrDomain := "Hard ethical texts: post-battle captive execution and taking of girls in Midianite war narrative (Num 31:7-18)"
  title := "Post-battle slaughter of male children and captive women (ve-attah hargu kol zakhar ba-taf) in Numbers 31:7-18"
  sourceIds :=
    [ "SRC.SE1.NUM.31.7-18"
    ]
  language := .hebrew
  originalPhrase :=
    "וְעַתָּה הִרְגוּ כָל־זָכָר בַּטָּף וְכָל־אִשָּׁה יֹדַעַת אִישׁ ... וְכֹל הַטַּף בַּנָּשִׁים ... הַחֲיוּ לָכֶם"
  transliteration :=
    "wəʿattâ hirgû kol-zākār baṭṭāp wəkol-ʾiššâ yōdaʿat ʾîš ... wəkōl haṭṭap bannāšîm ... haḥăyû lākem"
  morphologicalAndSyntacticAnalysis :=
    "Numbers 31:7-18 narrates a retaliatory expedition against Midian in which Israelite troops \
    slay every adult male (v. 7) and bring women and children back as captives (v. 9). In vv. \
    15-18, Moses angrily issues two unambiguous Qal and Hiphil imperatives: הִרְגוּ כָל־זָכָר \
    בַּטָּף ('kill every male among the little ones', v. 17) alongside every non-virgin woman \
    (וְכָל־אִשָּׁה יֹדַעַת אִישׁ לְמִשְׁכַּב זָכָר), while commanding הַחֲיוּ לָכֶם ('keep alive \
    for yourselves', v. 18) all female children who have not known a man. Critically, unlike \
    v. 1's initial expedition commission, the Hebrew narrator attributes the post-battle execution \
    and captive allocation order in vv. 14-18 explicitly to Moses (וַיֹּאמֶר אֲלֵיהֶם מֹשֶׁה, \
    v. 15) rather than a direct divine oracle, yet the priestly camp-purification sequel in vv. \
    19-30 never rebukes the order."
  secondTempleAndManuscriptEvidence :=
    "Codex Leningradensis (MT), the Samaritan Pentateuch, and Old Greek LXX Numbers 31:17-18 \
    (Codices Vaticanus and Alexandrinus: ἀποκτείνατε πᾶν ἀρσενικὸν ἐν πάσῃ τῇ ἀπαρτίᾳ ... \
    ζωγρήσατε αὐτάς) transmit the post-battle execution and captive-taking clauses without \
    mitigating variants. Notice that Midianites later reappear in Judges 6-8, showing the episode \
    was not historically exhaustive, while Philo (Life of Moses 1.311-314) allegorizes or \
    defends the punitive framing in Hellenistic apologetics. Philologically, no lexical device \
    can turn הִרְגוּ כָל־זָכָר בַּטָּף or הַחֲיוּ לָכֶם into benign noncombatant protection: \
    both a plain war-atrocity reading and a non-normative critical reading recognize a stark \
    collision with inviolable human standing."
  readingVerdicts :=
    [ { readingId? := some "R.SE1.NUM.31.7-18.PLAIN_WAR_ATROCITY"
        readingLabel := "Plain post-battle narrative depicts execution of male children and captive-taking of young females"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in Qal imperative הִרְגוּ כָל־זָכָר בַּטָּף (v. 17) and Hiphil \
          הַחֲיוּ לָכֶם (v. 18), corroborated verbatim by LXX and Samaritan Pentateuch." }
    , { readingId? := some "R.SE1.NUM.31.7-18.NON_NORMATIVE_CRITICAL_READING"
        readingLabel := "Critical non-normative reading notes Moses (not a divine oracle) speaks vv. 15-18 and refuses to treat the episode as morally binding"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Accurately tracks the Hebrew speaker attribution in vv. 14-18 (Moses speaking in anger) \
          and treats the narrated command as non-normative without denying its plain collision \
          with inviolable individual standing." }
    ]
  frictionResolutionSummary :=
    "Numbers 31:15-18 presents an unmistakable plain-sense collision with non-fungible individual \
    standing (N) under both readings. Stage 1 philology records the exact speaker structure and \
    unmitigated imperatives transparently, leaving computed outcome inTension with all three \
    symmetric revision paths open."
  formalWitnessTheorem :=
    `DDF.LawAndEthics.JustWarNoncombatantImmunityAndLimits.Witness.neither_conduct_limit_substitutes_for_the_other

private def elShaddaiAndWestSemiticEpigraphy : PhilologicalDossier where
  dossierId := "PHIL.HTQ.016"
  hingeOrDomain := "Patriarchal covenant, divine names, and West Semitic epigraphy"
  title := "El Shaddai and YHWH in Genesis 17:1-8 and Exodus 6:2-8, with Deir 'Alla and Soleb"
  sourceIds := ["SRC.SE1.GEN.17.1-8", "SRC.SE1.EXOD.6.2-8", "SRC.HISC.DEIR.ALLA.BALAAM",
                "SRC.HISC.SOLEB.SHASU.YHW"]
  language := .hebrew
  originalPhrase := "אֲנִי־אֵל שַׁדַּי ... אֲנִי יְהוָה ... וָאֵרָא ... בְּאֵל שַׁדָּי"
  transliteration := "ʾănî-ʾēl šadday ... ʾănî YHWH ... wāʾērāʾ ... bəʾēl šaddāy"
  morphologicalAndSyntacticAnalysis :=
    "In Genesis 17:1 the speaker identifies himself as אֵל שַׁדַּי before promising \
    Abraham descendants and land. In Exodus 6:2-3 the speaker says 'I am YHWH' and \
    recalls, in the first person, 'I appeared' (וָאֵרָא) to Abraham, Isaac, and Jacob \
    as El Shaddai. The negated Niphal נוֹדַעְתִּי qualifies how he was known to them \
    by his name YHWH. In vv. 4-8 he remembers their covenant and promises deliverance. \
    The etymology of Shaddai remains uncertain. Proposals invoke a mountain or the \
    wilderness. 'Almighty' has an ancient translation history, including παντοκράτωρ in Greek Job."
  secondTempleAndManuscriptEvidence :=
    "In the Deir 'Alla Balaam inscription (c. 825-800 BCE), plural šdyn stands \
    parallel to ʾlhn, 'gods', in an assembly. This supplies a West Semitic cognate \
    for comparison with singular Shaddai. The Egyptian list at Soleb under Amenhotep III \
    (c. 1400 BCE) gives t3 š3św yhw3, 'land of the Shasu of yhw3'. The list has a \
    geographical function. Whether the toponym preserves a divine name remains disputed."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.HTQ016.R1"
        readingLabel := "El Shaddai was coined only after the Babylonian exile with no pre-exilic West Semitic background"
        status := .linguisticallyRuledOut
        grammaticalReason := "By c. 800 BCE, the Deir 'Alla plural šdyn already names beings in \
          a divine assembly. This establishes a pre-exilic cognate while leaving the date \
          of the full Hebrew title open." }
    , { readingId? := some "R.PHIL.HTQ016.R2"
        readingLabel := "The Soleb ring documents an Israelite monarchy in Canaan around 1400 BCE"
        status := .linguisticallyRuledOut
        grammaticalReason := "The name-ring locates a Shasu group by yhw3. It names neither \
          Israel nor a king. Even a divine name behind yhw3 would leave a kingdom unattested." }
    , { readingId? := some "R.SE1.GEN.17.1-8.EL_SHADDAI_COVENANT"
        readingLabel := "El Shaddai promises Abraham descendants, land, and an enduring covenant"
        status := .linguisticallyAdmissible
        grammaticalReason := "The first-person promises in 17:2-8 continue the self-identification \
          in v. 1. They name both Abraham and the descendants who will receive the covenant." }
    , { readingId? := some "R.SE1.EXOD.6.2-8.PATRIARCHAL_CONTINUITY_REVEALED_NAME"
        readingLabel := "YHWH discloses his name to Moses as the God who appeared to the patriarchs"
        status := .linguisticallyAdmissible
        grammaticalReason := "One first-person speaker recalls the appearances and the \
          covenant, hears Israel's groaning, and undertakes to bring Israel out." }
    , { readingId? := some "R.HISC.DEIR_ALLA.SHADDAYIN_WEST_SEMITIC_COGNATE"
        readingLabel := "The Shaddayin at Deir 'Alla attest a West Semitic cognate of Shaddai"
        status := .linguisticallyAdmissible
        grammaticalReason := "The plural šdyn occurs among divine beings in the Balaam text. \
          The parallel supports a lexical comparison while leaving the identity of the beings open." }
    , { readingId? := some "R.SE1.EXOD.6.2-8.DIACHRONIC_STRATUM_TENSION"
        readingLabel := "Exodus 6 preserves a distinguishable tradition about when the name YHWH became known"
        status := .linguisticallyConstrained
        grammaticalReason := "Genesis 15:7 already has YHWH use the name with Abram. This \
          gives a reason to distinguish traditions, but assigning passages to dated strata \
          requires further evidence about composition." }
    ]
  frictionResolutionSummary :=
    "Exodus identifies the speaker by the promise he made to the patriarchs. The wording \
    of Genesis leaves a historical question about the disclosure of his name. Deir 'Alla \
    supplies comparative vocabulary and Soleb a place-name in a Shasu list."
  formalWitnessTheorem :=
    `DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge.Example.source_promise_not_determined_by_selected_record

private def exodusIncomparabilityAndDecaloguePrologue : PhilologicalDossier where
  dossierId := "PHIL.HTQ.017"
  hingeOrDomain := "Covenant allegiance and Iron Age worship"
  title := "The song at the sea, the Decalogue prologue, and the Kuntillet Ajrud blessings"
  sourceIds := ["SRC.SE1.EXOD.15.1-18", "SRC.OT.TH.EXOD.20.1-17", "SRC.HISC.KUNTILLET.AJRUD"]
  language := .hebrew
  originalPhrase :=
    "מִי־כָמֹכָה בָּאֵלִם יְהוָה ... אֲשֶׁר הוֹצֵאתִיךָ ... לֹא יִהְיֶה־לְךָ אֱלֹהִים אֲחֵרִים עַל־פָּנָי"
  transliteration :=
    "mî-kāmōkâ bāʾēlim YHWH ... ʾăšer hôṣēʾtîkā ... lōʾ yihyeh-ləkā ʾĕlōhîm ʾăḥērîm ʿal-pānāy"
  morphologicalAndSyntacticAnalysis :=
    "Exodus 15:11 asks 'Who is like you among the gods, YHWH?' after recounting the \
    rescue at the sea. The rhetorical question invites the answer 'no one'. In Exodus \
    20:2 the relative clause אֲשֶׁר הוֹצֵאתִיךָ contains a Hiphil perfect, 'I brought \
    you out', with a singular object suffix. This indicative announces grace before the \
    command in v. 3. The prohibition לֹא יִהְיֶה־לְךָ addresses that same 'you' and \
    forbids other gods עַל־פָּנָי, 'before me'. It specifies whom Israel may worship."
  secondTempleAndManuscriptEvidence :=
    "At Iron Age II Kuntillet Ajrud, pithos inscriptions 3.1 and 3.6 invoke YHWH of \
    Samaria and YHWH of Teman respectively, with wlʾšrth, 'and his asherah'. The \
    fragmentary plaster inscription 4.1.1 also invokes YHWH of Teman. These blessings \
    locate actual religious practice at a particular site. The possessive suffix on \
    ʾšrth leaves room for debate about a cult object and its relation to a goddess."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.HTQ017.R1"
        readingLabel := "The Decalogue opens with a bare legal threat divorced from prior deliverance"
        status := .linguisticallyRuledOut
        grammaticalReason := "Exodus 20:2 identifies the speaker as the one who brought the \
          addressee out of Egypt. The Hiphil perfect presents the rescue as accomplished \
          before the prohibition of other gods in v. 3." }
    , { readingId? := some "R.HISC.KUNTILLET_AJRUD.IRON_AGE_SYNCRETISM_EVIDENCE"
        readingLabel := "The Kuntillet Ajrud blessings attest local Iron Age syncretism"
        status := .linguisticallyAdmissible
        grammaticalReason := "The pithoi associate regional designations of YHWH with \
          'his asherah' within the same blessing formula." }
    , { readingId? := some "R.HISC.KUNTILLET_AJRUD.ASHERAH_CULT_OBJECT_VS_CONSORT"
        readingLabel := "His asherah can refer to a cult object or invoke a divine consort"
        status := .linguisticallyConstrained
        grammaticalReason := "The suffix marks a relationship. Identifying its referent \
          as a sacred object, a goddess, or a goddess represented by the object takes \
          evidence beyond the suffix." }
    , { readingId? := none
        readingLabel := "Exodus 15:11 and 20:2-3 ground exclusive covenant loyalty in prior deliverance while leaving Iron Age monolatry-vs-monotheism idiom open to careful historical tracking"
        status := .linguisticallyAdmissible
        grammaticalReason := "The song praises an incomparable deliverer. The Decalogue \
          addresses those he freed before naming their obligation. Neither construction \
          inventories the divine beings its first audiences believed to exist." }
    ]
  frictionResolutionSummary :=
    "The song celebrates deliverance and the command calls for a response to it. The \
    inscriptions preserve what particular worshippers invoked. Keeping the addressees \
    of the command and the authors of the blessings in view allows both to inform the history."
  formalWitnessTheorem := `DDF.MindAndLanguage.PragmaticsSpeechActsAndCovenant.covenant_breaches

private def galatiansJerusalemConsultation : PhilologicalDossier where
  dossierId := "PHIL.HTQ.018"
  hingeOrDomain := "Historical testimony and Paul's access to Jerusalem witnesses"
  title := "Paul's fifteen days with Cephas and his encounter with James in Galatians 1:18-24"
  sourceIds := ["SRC.NT.PAUL.GAL.1.18-24"]
  language := .greek
  originalPhrase :=
    "μετὰ ἔτη τρία ... ἱστορῆσαι Κηφᾶν ... ἡμέρας δεκαπέντε ... Ἰάκωβον τὸν ἀδελφὸν τοῦ κυρίου"
  transliteration :=
    "meta etē tria ... historēsai Kēphan ... hēmeras dekapente ... Iakōbon ton adelphon tou kyriou"
  morphologicalAndSyntacticAnalysis :=
    "After recounting his call, Paul dates the journey μετὰ ἔτη τρία, 'after three \
    years'. The aorist active infinitive ἱστορῆσαι expresses the purpose of going \
    up to Jerusalem and takes Cephas as its personal object. Dunn stresses 'get \
    acquainted with', while Hofius and Kilpatrick give the verb the force 'inquire \
    of'. The accusative of duration ἡμέρας δεκαπέντε measures the stay with Cephas. \
    In v. 19 εἰ μή introduces James, whom Paul identifies in apposition as 'the \
    brother of the Lord'. In vv. 22-24 the Judean churches still know Paul by report."
  secondTempleAndManuscriptEvidence :=
    "P46, the first hand of Sinaiticus (ℵ), and Vaticanus (B) attest Κηφᾶν in v. 18. \
    Other witnesses read Πέτρον, the Greek form of Peter's name. Either form names a \
    person Paul visited. The manuscripts preserve Paul's report of contact and his \
    identification of James. Paul gives no transcript of their conversation."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.HTQ018.R1"
        readingLabel := "Galatians places Paul's first Jerusalem visit with Cephas and James after the fall of Jerusalem in 70 CE"
        status := .linguisticallyRuledOut
        grammaticalReason := "On the usual dating of Galatians to the 50s CE, the visit was \
          already past when Paul wrote. The interval μετὰ ἔτη τρία places it relative to \
          his call. His stay with Cephas and sight of James both belong to that visit." }
    , { readingId? := some "R.PAUL.GAL1.HISTORESAI_JERUSALEM_CONSULTATION"
        readingLabel := "The visit gave Paul direct opportunity to consult Cephas"
        status := .linguisticallyAdmissible
        grammaticalReason := "Both senses of ἱστορῆσαι involve personal contact here. \
          Staying with Cephas makes inquiry possible while leaving its subject unspecified." }
    , { readingId? := some "R.PAUL.GAL1.JAMES_LORD_BROTHER_WITNESS"
        readingLabel := "Paul identifies James, the Lord's brother, as someone he personally saw"
        status := .linguisticallyAdmissible
        grammaticalReason := "Ἰάκωβον is the named exception after εἶδον, 'I saw'. The \
          singular kinship expression distinguishes this James in Paul's first-person account." }
    ]
  frictionResolutionSummary :=
    "Paul can claim an independent origin for his gospel and still recount meeting \
    Cephas and James. The letter supplies the interval, the length of the stay, and \
    the two names. The testimony we can read here is Paul's."
  formalWitnessTheorem := `DDF.History.HistoricalInferenceAndBayesianTestimony.group_claim_vs_interviews

private def josephusAntiquitiesTwentyJames : PhilologicalDossier where
  dossierId := "PHIL.HTQ.019"
  hingeOrDomain := "Historical testimony to James and the identifying title of Jesus"
  title := "The execution of James under Ananus in Josephus, Antiquities 20.200"
  sourceIds := ["SRC.HIS.JOSEPHUS.ANT.20.200"]
  language := .greek
  originalPhrase := "τὸν ἀδελφὸν Ἰησοῦ τοῦ λεγομένου Χριστοῦ, Ἰάκωβος ὄνομα αὐτῷ"
  transliteration := "ton adelphon Iēsou tou legomenou Christou, Iakōbos onoma autō"
  morphologicalAndSyntacticAnalysis :=
    "Josephus introduces the accused as 'the brother of Jesus'. The genitive \
    articular participle τοῦ λεγομένου agrees with Ἰησοῦ. Its passive sense, 'who \
    was called Christ', reports the designation at a distance. The parenthesis \
    Ἰάκωβος ὄνομα αὐτῷ, 'James was his name', supplies the brother's own name. \
    The narrative concerns Ananus convening judges and handing James and others \
    over for stoning between the death of Festus and the arrival of Albinus."
  secondTempleAndManuscriptEvidence :=
    "Josephus wrote Antiquities c. 93-94 CE about an execution in 62 CE. The \
    surviving Greek manuscripts of Book 20 transmit the qualifier. Origen also \
    uses the designation in Contra Celsum 1.47. Most scholars accept the notice \
    as Josephan. A minority proposes that a reader's identification of Jesus \
    entered the text from a marginal gloss."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.HTQ019.R1"
        readingLabel := "Josephus gives Jesus the same Christian confessional acclaim in Antiquities 20.200 as in the interpolated praise of 18.63-64"
        status := .linguisticallyRuledOut
        grammaticalReason := "The received text of 18.63 says 'he was the Christ'. In 20.200 \
          τοῦ λεγομένου Χριστοῦ reports what Jesus was called. The title identifies \
          James's brother without requiring the narrator's assent." }
    , { readingId? := none
        readingLabel := "Authentic Josephan notice identifying James as brother of Jesus who was called Christ in 62 CE"
        status := .linguisticallyAdmissible
        grammaticalReason := "The kinship phrase identifies James in a dated account \
          of Ananus. The detached qualifier fits that task and has Greek manuscript support." }
    , { readingId? := none
        readingLabel := "Minority hypothesis treating 'who was called Christ' as a marginal gloss later absorbed into the text"
        status := .linguisticallyConstrained
        grammaticalReason := "An identifying gloss could enter a common exemplar. \
          No surviving Greek witness to this passage omits the phrase, so the proposal \
          requires reconstructing an earlier wording." }
    ]
  frictionResolutionSummary :=
    "The transmitted text identifies James by kinship and reports what Jesus was \
    called. The minority proposal concerns when the qualifier entered the text. \
    Agreement among the copies bears on their common exemplar."
  formalWitnessTheorem := `DDF.History.CanonFormationAndTextualTransmission.recover_archetypal_readings

private def epigraphicAndCanonScopeBoundaries : PhilologicalDossier where
  dossierId := "PHIL.HTQ.020"
  hingeOrDomain := "Scope of archaeological evidence, healing reports, and canon lists"
  title := "Merneptah, Elephantine, Yehohanan, Magdala, Epidaurus, and Athanasius's Festal Letter 39"
  sourceIds := ["SRC.HISC.MERNEPTAH.STELE", "SRC.HISC.ELEPHANTINE.PAPYRI",
                "SRC.HISC.YEHOHANAN.HEELBONE", "SRC.HISC.MAGDALA.SYNAGOGUES",
                "SRC.HISC.EPIDAURUS.IAMATA", "SRC.HISC.ATHANASIUS.FESTAL39"]
  language := .greek
  originalPhrase := "יהו ... ἰάματα ... τὰ τῆς καινῆς διαθήκης"
  transliteration := "YHW ... iamata ... ta tēs kainēs diathēkēs"
  morphologicalAndSyntacticAnalysis :=
    "On Merneptah's Egyptian victory stele (CG 34025, c. 1208 BCE), the scribal \
    determinative after Israel classifies the name as a people in Canaan. It gives \
    neither a state boundary nor an account of that people's origins. The Aramaic \
    petition from Elephantine (TAD A4.7, 407 BCE) seeks permission to rebuild the \
    local temple of YHW. TAD C3.15 lists contributions. These documents locate a \
    worshipping community in Persian Egypt. At Epidaurus the Greek plural ἰάματα, \
    'healings', names the cures reported at the sanctuary of Asclepius. The \
    inscriptions supply a comparison for the genre of healing reports. Verifying \
    an individual cure or a literary link to a Gospel takes independent evidence."
  secondTempleAndManuscriptEvidence :=
    "At Giv'at ha-Mivtar a nail pierces Yehohanan's right heel bone, recovered from \
    an ossuary. The find establishes burial after crucifixion in one Jerusalem \
    case. Magdala's two first-century synagogues attest places of Jewish assembly \
    in Galilee. Neither building identifies a visit by Jesus. Athanasius, bishop \
    of Alexandria, enumerates all twenty-seven New Testament books in Festal Letter \
    39 (367 CE) and separately names works suitable for instruction. The letter \
    dates his list. Reception in other churches requires their own witnesses."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.HTQ020.R1"
        readingLabel := "Athanasius's Festal Letter 39 reproduces the modern 66-book Protestant canon in both Testaments"
        status := .linguisticallyRuledOut
        grammaticalReason := "The New Testament list agrees book for book. In §4 Athanasius \
          includes Baruch and the Letter of Jeremiah with Jeremiah. In §7 he assigns \
          Esther to the books for instruction." }
    , { readingId? := some "R.HISC.MERNEPTAH.ISRAEL_PEOPLE_DETERMINATIVE"
        readingLabel := "Merneptah's scribe designates Israel as a people in Canaan"
        status := .linguisticallyAdmissible
        grammaticalReason := "The human figures and plural strokes classify Israel \
          differently from the neighboring place-names in the campaign list." }
    , { readingId? := some "R.HISC.ELEPHANTINE.PERSIAN_ERA_YHW_TEMPLE"
        readingLabel := "The Elephantine community maintained a temple of YHW in the Persian period"
        status := .linguisticallyAdmissible
        grammaticalReason := "The petition describes the destruction of the temple \
          whose rebuilding it requests. The collection list gives local evidence of support." }
    , { readingId? := some "R.HISC.YEHOHANAN.CRUCIFIED_BURIAL_POSSIBILITY"
        readingLabel := "Burial of a crucified person was possible in first-century Jerusalem"
        status := .linguisticallyAdmissible
        grammaticalReason := "The pierced heel and its ossuary context jointly attest \
          one instance of crucifixion followed by burial." }
    , { readingId? := some "R.HISC.ATHANASIUS.TWENTY_SEVEN_NT_CANON_LIST"
        readingLabel := "Athanasius lists the twenty-seven New Testament books in 367 CE"
        status := .linguisticallyAdmissible
        grammaticalReason := "The letter enumerates the books and then distinguishes a \
          further group for reading. Its author, date, and audience locate this judgment." }
    , { readingId? := some "R.HISC.YEHOHANAN.FREQUENCY_UNDERDETERMINED"
        readingLabel := "The frequency of burial after crucifixion remains underdetermined"
        status := .linguisticallyConstrained
        grammaticalReason := "One preserved example supplies no denominator for those \
          crucified and no estimate of the chance that other burials would be recovered." }
    ]
  frictionResolutionSummary :=
    "A name with a determinative can locate a people, a petition can locate a temple, \
    and an ossuary can establish a possibility. The Magdala buildings and the Greek \
    healing texts each preserve a local setting. The canon list records what one \
    bishop explicitly counted as Scripture in 367."
  formalWitnessTheorem :=
    `DDF.History.CanonFormationAndTextualTransmission.CodexRecord.inclusion_and_use_countermodels

/-- Stage 1 dossiers on hard texts, Qumran variants, historical testimony, and the scope
of material evidence, in identifier order. -/
def philologyHardTextsAndQumranDossiers : List PhilologicalDossier :=
  [ songOfMosesQumranVariants
  , escapedSlaveSanctuaryLaw
  , slaveTradersAndVoluntaryKinship
  , deuteronomyHeremTension
  , constitutionalMonarchyAndExtraction
  , propheticAuditAndTorahScroll
  , talionCeilingAndKetefHinnom
  , spiritDemocratizationJoelActs
  , antiProsperityLamentAndQoheleth
  , boundedCivilObedienceAndGallio
  , corinthianAssemblyOrderAndTableEquity
  , johannineTruthBoundaryVsDiotrephes
  , deuteronomyTwentySiegeAndHerem
  , firstSamuelFifteenAmalekCommand
  , numbersThirtyOneMidianWarfare
  , elShaddaiAndWestSemiticEpigraphy
  , exodusIncomparabilityAndDecaloguePrologue
  , galatiansJerusalemConsultation
  , josephusAntiquitiesTwentyJames
  , epigraphicAndCanonScopeBoundaries
  ]

theorem philologyHardTextsAndQumranDossiers_count :
    philologyHardTextsAndQumranDossiers.length = 20 := by
  decide

theorem philologyHardTextsAndQumranDossiers_ids_nodup :
    DDF.Sources.listNoDups
      (philologyHardTextsAndQumranDossiers.map PhilologicalDossier.dossierId) = true := by
  decide

theorem philologyHardTextsAndQumranDossiers_has_pruning :
    0 < countPhilologyStatus philologyHardTextsAndQumranDossiers .linguisticallyRuledOut := by
  decide

theorem philologyHardTextsAndQumranDossiers_status_counts :
    countPhilologyStatus philologyHardTextsAndQumranDossiers .linguisticallyRuledOut = 31 ∧
    countPhilologyStatus philologyHardTextsAndQumranDossiers .linguisticallyConstrained = 11 ∧
    countPhilologyStatus philologyHardTextsAndQumranDossiers .linguisticallyAdmissible = 69 := by
  decide

end DDF.Kernel
