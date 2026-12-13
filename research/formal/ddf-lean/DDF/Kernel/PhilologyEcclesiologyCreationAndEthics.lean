import DDF.Kernel.PhilologySchema

/-!
# Original-Language Philological Dossiers: Ecclesiology, Creation, and Ethics

Thirty-one primary-language philological dossiers (`PHIL.ECE.001` through `PHIL.ECE.031`)
examining Biblical Hebrew and Koine Greek morphology, syntax, Ancient Near Eastern and
Second-Temple usage, and manuscript transmission across creation anthropology, economic
justice, moral agency, royal Christology, vindication, divine character, non-retaliation,
ecclesial authority, civic limits, household mutuality, anti-coverup governance, scriptural
inspiration, participatory renewal, prophetic accountability and protest lament, synoptic
safeguarding, witness convergence, epistolary restoration, and apocalyptic sovereignty.

Hebrew citations follow the Leningrad Codex (BHS/WLC 4.20) and New Testament Greek
citations follow NA28/SBLGNT. In bilingual or paired-passage dossiers, `language` records
the language of the lead passage. Every `formalWitnessTheorem` resolves at compile time
via Lean 4 EnvAuditor-verified Lean.Name literals against proved theorems in standalone `DDF.*` modules.
-/

namespace DDF.Kernel

open DDF.Sources

private def gardenAllyAndKinship : PhilologicalDossier where
  dossierId := "PHIL.ECE.001"
  hingeOrDomain := "Creation anthropology, relational mutuality, and ecological care"
  title := "Corresponding ally (ezer kenegdo) and shared kinship in Genesis 2:15-25"
  sourceIds :=
    [ "SRC.OT.TH.GEN.2.15-25"
    , "SRC.OT.GEN.1.26-28"
    , "SRC.HISX.LENINGRADENSIS"
    ]
  language := .hebrew
  originalPhrase :=
    "לְעָבְדָהּ וּלְשָׁמְרָהּ ... עֵזֶר כְּנֶגְדּוֹ ... לְזֹאת יִקָּרֵא אִשָּׁה כִּי מֵאִישׁ לֻקֳחָה־זֹּאת ... וְדָבַק בְּאִשְׁתּוֹ וְהָיוּ לְבָשָׂר אֶחָד"
  transliteration :=
    "ləʿobdāh ūləšomrāh ... ʿēzer kənegdō ... ləzōʾt yiqqārēʾ ʾiššāh kî mēʾîš luqŏḥāh-zzōʾt ... wədābaq bəʾištō wəhāyū ləbāśār ʾeḥād"
  morphologicalAndSyntacticAnalysis :=
    "In Gen 2:15 the coordinated Qal infinitives construct with third feminine singular suffixes, \
    לְעָבְדָהּ וּלְשָׁמְרָהּ, assign cultivating (literally serving/working) and guarding the garden \
    together. In 2:18 and 2:20 the masculine singular noun עֵזֶר occurs 21 times in the Hebrew \
    Bible; outside these two verses its predominant referent is YHWH as Israel's rescuing ally \
    (Exod 18:4; Deut 33:7,26,29; Ps 33:20; 70:6; 115:9-11; 121:1-2; 146:5) or military allies \
    (Isa 30:5; Ezek 12:14; Dan 11:34), never an inferior subordinate. The unique compound \
    prepositional phrase כְּנֶגְדּוֹ (comparative kə- plus neged, opposite/facing, with 3ms \
    suffix) qualifies עֵזֶר as a matching face-to-face counterpart. In 2:23 the formula 'bone of \
    my bones and flesh of my flesh' states Hebrew covenant kinship (cf. Gen 29:14; Judg 9:2; \
    2 Sam 5:1), and the paronomasia אִשָּׁה / אִישׁ with passive יִקָּרֵא and לֻקֳחָה celebrates \
    shared human nature rather than the personal naming act of 2:19-20 (קרא שֵׁם). In 2:24 the \
    man is subject of וְדָבַק (Qal perfect with waw-consecutive, clings to his wife) before the \
    plural conclusion וְהָיוּ לְבָשָׂר אֶחָד."
  secondTempleAndManuscriptEvidence :=
    "Codex Leningradensis (the bound Leningradensis profile samples Gen 1:1) preserves MT's \
    unexpanded plural clause וְהָיוּ לְבָשָׂר אֶחָד, whereas both the Samaritan Pentateuch and \
    Old Greek Gen 2:24 (ἔσονται οἱ δύο εἰς σάρκα μίαν) supply an explicit numeral 'the two' \
    (followed in Matt 19:5; Mark 10:8; Eph 5:31). At Qumran, 4Q8a (4QGenʰ²) preserves fragments \
    of Gen 2:17-18 in agreement with proto-MT. LXX renders עֵזֶר כְּנֶגְדּוֹ as βοηθὸν κατ᾽ αὐτόν \
    (2:18) and βοηθὸς ὅμοιος αὐτῷ (2:20), using βοηθός (used for God as helper in LXX Ps 27:7 \
    and Heb 13:6) alongside terms of likeness and correspondence. Sirach 36:24 and Tobit 8:6 \
    reuse Gen 2:18 as a blessing of mutual support in marriage."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.ECE001.R1"
        readingLabel := "The noun עֵזֶר lexically denotes an ontologically subordinate assistant"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Biblical Hebrew predominantly applies עֵזֶר to YHWH as saving ally and to military \
          allies, never as a lexical rank marker of inferiority; כְּנֶגְדּוֹ explicitly denotes \
          a matching counterpart." }
    , { readingId? := some "R.PHIL.ECE001.R2"
        readingLabel := "Genesis 2:15 grants unrestricted extractive domination over the garden"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "לְעָבְדָהּ וּלְשָׁמְרָהּ pairs tilling/serving with guarding/preserving; ignoring \
          protective keeping contradicts the second coordinated infinitive." }
    , { readingId? := some "R.OTTH.GEN.2.15-25.MUTUALITY"
        readingLabel := "Corresponding counterpart and reciprocal kinship within one-flesh union"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in עֵזֶר כְּנֶגְדּוֹ, the kinship declaration of 2:23, the man's \
          leaving and cleaving in 2:24, and shared image-bearing in Gen 1:27." }
    , { readingId? := some "R.OTTH.GEN.2.15-25.ORDER"
        readingLabel := "Narrative creation sequence grounds differentiated household authority"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "The sequence of formation, prior garden command, and speech in 2:23 is present in the \
          narrative, yet deriving enduring jurisdictional hierarchy over an equal עֵזֶר כְּנֶגְדּוֹ \
          requires an additional hermeneutical premise beyond the Hebrew grammar." }
    , { readingId? := some "R.OTTH.GEN.2.15-25.GARDEN"
        readingLabel := "Garden work joins active cultivation with a duty of protective care"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly mirrors the paired purpose infinitives לְעָבְדָהּ וּלְשָׁמְרָהּ in 2:15." }
    ]
  frictionResolutionSummary :=
    "Hebrew lexical distribution rules out inferring ontological subordination from עֵזֶר, \
    keeping any appeal to household order dependent on extra interpretive premises. Under the \
    formal household model, when every member bears the image and has a grounded conferral of \
    full standing, equal full standing holds identically across every person and date."
  formalWitnessTheorem := `DDF.HouseholdsAndEducation.Household.equal_full_standing

private def jubileeReleaseAndTenure : PhilologicalDossier where
  dossierId := "PHIL.ECE.002"
  hingeOrDomain := "Economic justice, Jubilee debt reset, and statutory scope limits"
  title := "Proclaimed liberty (deror), non-permanence (li-tsmitut), and redemption (ge'ullah) in Leviticus 25:8-55"
  sourceIds :=
    [ "SRC.OT.TH.LEV.25.8-55"
    , "SRC.OT.TH.DEUT.15.1-11"
    , "SRC.OT.WP.ISA.61.1-3"
    , "SRC.HISX.11QMELCH"
    ]
  language := .hebrew
  originalPhrase :=
    "וּקְרָאתֶם דְּרוֹר בָּאָרֶץ לְכָל־יֹשְׁבֶיהָ ... וְהָאָרֶץ לֹא תִמָּכֵר לִצְמִתֻת כִּי־לִי הָאָרֶץ ... גְּאֻלָּה תִּתְּנוּ לָאָרֶץ"
  transliteration :=
    "ūqərāʾtem dərōr bāʾāreṣ ləkol-yōšəbeyhā ... wəhāʾāreṣ lōʾ timmākēr liṣmîtut kî-lî hāʾāreṣ ... gəʾullāh tittənū lāʾāreṣ"
  morphologicalAndSyntacticAnalysis :=
    "In Lev 25:10 דְּרוֹר (masculine singular noun, cognate with Akkadian andurāru, a royal edict \
    canceling debts and debt-bondage) is the object of וּקְרָאתֶם (Qal perfect with waw-consecutive, \
    2mp) in the fiftieth year (יוֹבֵל). In 25:23 the Niphal imperfect prohibition לֹא תִמָּכֵר \
    לִצְמִתֻת bars selling ancestral land in perpetuity, using the rare statutory noun צְמִיתֻת \
    (finality/cutoff, attested in Biblical Hebrew only at Lev 25:23 and 25:30). The causal clause \
    כִּי־לִי הָאָרֶץ כִּי־גֵרִים וְתוֹשָׁבִים אַתֶּם עִמָּדִי grounds that ban in divine ultimate \
    ownership, turning transfers into pro-rated crop leases (25:15-16) governed by kin redemption \
    rights (גְּאֻלָּה, 25:24-28). Yet the statute draws explicit internal legal boundaries: \
    unredeemed houses in walled cities transfer לִצְמִתֻת after one year (25:29-30), impoverished \
    Israelites serve only as hired workers until Jubilee (25:39-43), and 25:44-46 expressly allows \
    acquiring foreign chattel slaves as inheritable property (לְעֹלָם בָּהֶם תַּעֲבֹדוּ)."
  secondTempleAndManuscriptEvidence :=
    "At Qumran, 11Q1 (11QpaleoLevᵃ) preserves Lev 25:28-36 (vv. 10 and 23 fall outside its \
    extant text), attesting לצמתת in v. 30 and reading לו ('which has a wall') directly where MT \
    has ketiv לא / qere לו. LXX renders דְּרוֹר as ἄφεσις ('release'), the exact term reused in \
    LXX Isa 61:1 and Luke 4:18-19. In 11Q13 (11QMelchizedek, col. II), the Qumran interpreter \
    combines Lev 25:13, Deut 15:2 (שְׁמִטָּה), and Isa 61:1-2, projecting דְּרוֹר onto an \
    eschatological tenth-jubilee deliverance proclaimed by Melchizedek. Jer 34:8-17 records a \
    historical דְּרוֹר emancipation under Zedekiah and its breach, and Neh 5:1-13 records debt \
    restitution without attesting regular nationwide fifty-year cycles."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.ECE002.R1"
        readingLabel := "Leviticus 25:23 permits permanent household dispossession and perpetual alienation of ancestral holdings"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "The Niphal ban לֹא תִמָּכֵר לִצְמִתֻת and the ground כִּי־לִי הָאָרֶץ explicitly forbid \
          permanent alienation of rural Israelite family holdings and restrict prices to remaining \
          harvest years (25:15-16)." }
    , { readingId? := some "R.PHIL.ECE002.R2"
        readingLabel := "Leviticus 25:8-55 statutorily abolishes chattel slavery for all peoples without ethnic distinction"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Verses 39-43 prohibit chattel servitude for impoverished Israelite kin while 25:44-46 \
          expressly authorizes permanent, inheritable ownership of non-Israelite slaves; universal \
          abolition relies on ethical grounds beyond this statutory partition." }
    , { readingId? := some "R.OTTH.LEV.25.8-55.RESTORATION"
        readingLabel := "Jubilee prescribes a material economic reset pricing transfers by remaining harvests"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by דְּרוֹר, pro-rated crop-year valuation (25:15-16), גְּאֻלָּה \
          buyback rights, and fiftieth-year return to אֲחֻזָּה." }
    , { readingId? := some "R.OTTH.LEV.25.8-55.CHARTER"
        readingLabel := "Jubilee serves as a normative charter against permanent dispossession under divine tenure"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Grounded in כִּי־לִי הָאָרֶץ (25:23) and confirmed by prophetic and Second-Temple \
          reception (Isa 61:1-2; 11Q13), independent of sparse evidence for nationwide historical \
          observance." }
    , { readingId? := some "R.OTTH.LEV.25.8-55.SCOPE"
        readingLabel := "The written statute differentiates legal beneficiaries by kinship and property class"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Accurately tracks the explicit legal distinctions between 25:39-43 and 25:44-46 and \
          the walled-city exception in 25:29-30." }
    , { readingId? := some "R.OTTH.DEUT.15.1-11.RELEASE"
        readingLabel := "Seventh-year debt release includes an active obligation not to withhold loans as the reset nears"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Deut 15:9-10 uses the emphatic infinitive absolute פָּתֹחַ תִּפְתַּח ('you shall surely \
          open your hand') to block credit-freezing ahead of the שְׁמִטָּה year." }
    ]
  frictionResolutionSummary :=
    "Leviticus 25 forbids permanent household land alienation via harvest-indexed pricing and \
    periodic return while explicitly bounding statutory release along ethnic and property lines. \
    In the formal debt-dynamics theorem, when a borrower starts in an inescapable interest trap \
    (capacity < r * initial), a periodic write-down to a cap strictly below capacity / r restores \
    a feasible payoff schedule that clears the debt in finite time and frees full capacity thereafter."
  formalWitnessTheorem := `DDF.Economics.DebtUsuryAndJubileeResetDynamics.periodic_jubilee_solvency_reset

private def nearCommandAndChoice : PhilologicalDossier where
  dossierId := "PHIL.ECE.003"
  hingeOrDomain := "Epistemic accessibility of moral instruction and covenantal agency"
  title := "Accessible command (lo niflet hi) and choosing life (u-vacharta ba-chayyim) in Deuteronomy 30:11-20"
  sourceIds :=
    [ "SRC.OT.TH.DEUT.30.11-20"
    , "SRC.HISX.LENINGRADENSIS"
    ]
  language := .hebrew
  originalPhrase :=
    "כִּי הַמִּצְוָה הַזֹּאת ... לֹא־נִפְלֵאת הִוא מִמְּךָ וְלֹא רְחֹקָה הִוא ... כִּי־קָרוֹב אֵלֶיךָ הַדָּבָר מְאֹד בְּפִיךָ וּבִלְבָבְךָ לַעֲשֹׂתוֹ ... וּבָחַרְתָּ בַּחַיִּים לְמַעַן תִּחְיֶה"
  transliteration :=
    "kî hammiṣwāh hazzōʾt ... lōʾ-nip̄lēʾt hîʾ mimməkā wəlōʾ rəḥōqāh hîʾ ... kî-qārôb ʾēleykā haddābār məʾōd bəpîkā ūbilbābəkā laʿăśōtō ... ūbāḥartā baḥayyîm ləmaʿan tiḥyeh"
  morphologicalAndSyntacticAnalysis :=
    "In Deut 30:11 נִפְלֵאת is the Niphal feminine singular participle of פלא ('be beyond reach, \
    incomprehensible, esoteric'; cf. Deut 17:8; Job 42:3), negated by לֹא and paired with \
    וְלֹא רְחֹקָה ('nor far off'). The rhetorical questions of vv. 12-13 (ascending to heaven or \
    crossing the sea) clarify that the negation rejects esoteric concealment or superhuman \
    access barriers. Verse 14 answers with predicate adjective קָרוֹב ... מְאֹד ('very near'), \
    locating הַדָּבָר in mouth and heart with purpose infinitive לַעֲשֹׂתוֹ ('to do it'). In vv. \
    15 and 19 YHWH sets opposed covenant outcomes before Israel (נָתַתִּי לְפָנֶיךָ) under cosmic \
    witnesses (הַעִידֹתִי, Hiphil perfect) and issues וּבָחַרְתָּ בַּחַיִּים (Qal perfect 2ms with \
    waw-consecutive carrying directive force, 'choose life'), where בחר + בְּ denotes reasoned \
    election among options. Earlier in the same chapter (30:6), YHWH promises to circumcise \
    Israel's heart (וּמָל יְהוָה אֱלֹהֶיךָ אֶת־לְבָבְךָ) for love and life, pairing divine enabling \
    with deliberate moral choice without stating a metaphysical thesis of causal determinism or \
    libertarian indeterminism."
  secondTempleAndManuscriptEvidence :=
    "At Qumran, 4Q29 (4QDeutᵇ, mid-second to early first century BCE) preserves Deut 30:3-14 \
    closely aligned with proto-MT (Codex Leningradensis). Old Greek Deut 30:11 renders לֹא־נִפְלֵאת \
    as οὐχ ὑπέρογκός ἐστιν ('not too weighty/excessive') and adds καὶ ἐν ταῖς χερσίν σου ('and in \
    your hands') in 30:14, emphasizing practical enactability. Sirach 15:14-17 directly echoes \
    Deut 30:15-19 ('before humanity are life and death, and whichever one chooses will be given'), \
    documenting Second-Temple reading in terms of responsible choice. Baruch 3:29-30 adapts vv. \
    12-13 to accessible Wisdom, and Paul in Rom 10:6-8 re-reads vv. 12-14 for the nearness of \
    the proclaimed word of faith."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.ECE003.R1"
        readingLabel := "Deuteronomy 30:11-14 teaches that moral command is secret, esoteric, or beyond ordinary human grasp"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "The double negation לֹא־נִפְלֵאת ... וְלֹא רְחֹקָה and the affirmative קָרוֹב ... \
          בְּפִיךָ וּבִלְבָבְךָ לַעֲשֹׂתוֹ explicitly assert epistemic and practical accessibility." }
    , { readingId? := some "R.PHIL.ECE003.R2"
        readingLabel := "Deuteronomy 30:19 depicts mechanical agency-bypassing compulsion rather than deliberate response"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "The directive וּבָחַרְתָּ בַּחַיִּים framed by explicit witnesses and stated consequences \
          addresses reasoned deliberation rather than externally imposed bypass." }
    , { readingId? := some "R.OTTH.DEUT.30.11-20.ALTERNATIVES"
        readingLabel := "The covenant appeal presupposes genuine alternative possibilities for Israel's response"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly fits the opposed paths (הַחַיִּים וְהַמָּוֶת), the imperative-force election \
          וּבָחַרְתָּ, and early reception in Sir 15:14-17, while noting that libertarian \
          indeterminism as a metaphysical thesis goes beyond Hebrew syntax." }
    , { readingId? := some "R.OTTH.DEUT.30.11-20.COMPATIBILITY"
        readingLabel := "An intelligible moral summons coexists with divine enabling or determination"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Deut 30:6 explicitly links wholehearted love to divine heart-circumcision; upgrading \
          covenantal enabling into universal causal determinism adds a further metaphysical premise \
          not stated by וּבָחַרְתָּ." }
    ]
  frictionResolutionSummary :=
    "Deuteronomy 30 rules out esoteric hiddenness and agency-bypassing compulsion while leaving \
    compatibilist versus libertarian metaphysics underdetermined by grammar alone. The formal \
    agency theorem separates attributable reasoned settlement from agency-bypassing imposition \
    even when both produce the identical outward public answer."
  formalWitnessTheorem := `DDF.FormationAndCRM.Agency.same_public_answer_different_attribution

private def divineCouncilAndWeakRescue : PhilologicalDossier where
  dossierId := "PHIL.ECE.004"
  hingeOrDomain := "Judicial accountability of power and non-derogable rescue of the powerless"
  title := "The assembly of El (adat-el), the indicted elohim, and defending the weak in Psalm 82:1-8"
  sourceIds :=
    [ "SRC.OT.PS.82.1-8"
    , "SRC.HISX.11QMELCH"
    , "SRC.NT.JOHN.10.28-38"
    ]
  language := .hebrew
  originalPhrase :=
    "אֱלֹהִים נִצָּב בַּעֲדַת־אֵל בְּקֶרֶב אֱלֹהִים יִשְׁפֹּט ... שִׁפְטוּ־דַל וְיָתוֹם עָנִי וָרָשׁ הַצְדִּיקוּ׃ פַּלְּטוּ־דַל וְאֶבְיוֹן מִיַּד רְשָׁעִים הַצִּילוּ"
  transliteration :=
    "ʾĕlōhîm niṣṣāb baʿădat-ʾēl bəqereb ʾĕlōhîm yišpōṭ ... šip̄ṭū-dal wəyātôm ʿānî wārāš haṣdîqū; palləṭū-dal wəʾebyôn miyyad rəšāʿîm haṣṣîlū"
  morphologicalAndSyntacticAnalysis :=
    "Verse 1 uses אֱלֹהִים twice in contrasting grammatical roles: the presiding God stands \
    (singular Niphal participle נִצָּב) in the construct phrase עֲדַת־אֵל ('assembly of El' or \
    'divine council') and judges (singular Qal imperfect יִשְׁפֹּט) בְּקֶרֶב אֱלֹהִים ('in the \
    midst of gods / divine beings', semantically plural after בְּקֶרֶב). Verse 2 charges the \
    plural defendants with judicial corruption (תִּשְׁפְּטוּ־עָוֶל) and courtroom partiality \
    (פְנֵי רְשָׁעִים תִּשְׂאוּ, 'lifting up the faces of the wicked'; cf. Lev 19:15; Deut 10:17). \
    Verses 3-4 issue four plural imperatives (שִׁפְטוּ Qal, הַצְדִּיקוּ Hiphil, פַּלְּטוּ Piel, \
    הַצִּילוּ Hiphil) specifying the exact judicial test: vindicating and rescuing the weak (דַל), \
    orphan (יָתוֹם), afflicted (עָנִי), destitute (רָשׁ), and needy (אֶבְיוֹן) from the power of \
    the wicked. Verses 6-7 pronounce the sentence: 'I said, you are אֱלֹהִים and sons of the Most \
    High (בְנֵי עֶלְיוֹן); nevertheless (אָכֵן), like mortals (כְּאָדָם) you shall die.' The \
    adversative simile כְּאָדָם naturally fits heavenly beings stripped of immortality, though \
    later exegesis also read it rhetorically of human rulers humbled to ordinary mortality."
  secondTempleAndManuscriptEvidence :=
    "West Semitic Ugaritic texts attest the exact parallel idioms ʿdt ʾilm ('assembly of the \
    gods', KTU 1.15 II 7,11) and bn ʾil ('sons of El'), illuminating עֲדַת־אֵל and בְּנֵי עֶלְיוֹן \
    (compare 4QDeutʲ and LXX Deut 32:8 'sons of God'). At Qumran, 11Q13 (11QMelchizedek, col. II, \
    lines 9-11) quotes Ps 82:1-2 verbatim and applies the presiding אֱלֹהִים to Melchizedek \
    judging Belial and his spirits, giving early Jewish attestation of a heavenly-council reading. \
    LXX Ps 81:1 translates literally ἐν συναγωγῇ θεῶν, ἐν μέσῳ δὲ θεοὺς διακρίνει. John 10:34-36 \
    cites Ps 82:6 (ἐγὼ εἶπα· θεοί ἐστε) regarding 'those to whom the word of God came', and \
    Targum Psalms and b. Avodah Zarah 5a explore human Israelite or judicial applications."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.ECE004.R1"
        readingLabel := "Psalm 82 endorses deference to corrupt rulers on the strength of their exalted titles"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "The prosecutorial question עַד־מָתַי, the four rescue imperatives in vv. 3-4, and the \
          verdict in vv. 6-7 strip officeholders of standing precisely for partiality toward the \
          wicked and neglect of the vulnerable." }
    , { readingId? := some "R.PHIL.ECE004.R2"
        readingLabel := "Psalm 82 affirms metaphysical polytheism of co-equal sovereign deities"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "One presiding God unilaterally convenes the court, condemns the accused אֱלֹהִים to \
          mortal death (v. 7), and claims universal inheritance over all nations (v. 8, תִנְחַל \
          בְּכָל־הַגּוֹיִם)." }
    , { readingId? := some "R.OT.PS.82.1-8.RESCUE"
        readingLabel := "Judgment on rulers turns decisively on rescuing and defending the powerless"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly anchored in the four plural imperatives of vv. 3-4 and the anti-partiality \
          charge of v. 2, holding identically under either identification of the accused." }
    , { readingId? := some "R.OT.PS.82.1-8.HEAVENLY_COUNCIL"
        readingLabel := "The defendants are heavenly council beings condemned for unjust rule over the nations"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Strongly supported by עֲדַת־אֵל, בְּנֵי עֶלְיוֹן, the adversative contrast כְּאָדָם \
          תְּמוּתוּן ('you shall die like humans'), Ugaritic parallels, and 11Q13." }
    , { readingId? := some "R.OT.PS.82.1-8.HUMAN_JUDGES"
        readingLabel := "The defendants are human judges and monarchs addressed with exalted representative titles"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Fits the concrete courtroom injunctions of vv. 2-4 and later Targumic/Johannine \
          reception, yet requires reading כְּאָדָם תְּמוּתוּן and עֲדַת־אֵל metaphorically rather \
          than at face value." }
    ]
  frictionResolutionSummary :=
    "Whether the indicted אֱלֹהִים are angelic princes or human magistrates, Psalm 82 makes \
    protection of the weak and destitute an unconditional test of legitimate authority. In the \
    formal dignity-floor theorem, whenever a candidate policy breaches a non-derogable floor for \
    even one bearer while an alternative upholds every floor, the valid rule is uniquely selected \
    under every welfare ordering, including one scoring the breaching rule higher."
  formalWitnessTheorem :=
    `DDF.LawAndEthics.HumanDignityRightsAndNonDerogableFloors.FloorSystem.equal_standing_independent_of_utility

private def royalOracleAndMelchizedek : PhilologicalDossier where
  dossierId := "PHIL.ECE.005"
  hingeOrDomain := "Hinge 3, Davidic enthronement, Masoretic vocalization, and Melchizedekian oath"
  title := "Oracle pointing (la-adoni vs. adonai), right-hand enthronement, and the eternal priesthood in Psalm 110:1-4"
  sourceIds :=
    [ "SRC.OT.WP.PS.110.1-4"
    , "SRC.HISX.11QMELCH"
    , "SRC.NT.MARK.14.61-64"
    , "SRC.NT.CR.HEB.7.23-28"
    ]
  language := .hebrew
  originalPhrase :=
    "נְאֻם יְהוָה לַאדֹנִי שֵׁב לִימִינִי ... נִשְׁבַּע יְהוָה וְלֹא יִנָּחֵם אַתָּה־כֹהֵן לְעוֹלָם עַל־דִּבְרָתִי מַלְכִּי־צֶדֶק"
  transliteration :=
    "nəʾum YHWH laʾdōnî šēb lîmînî ... nišbaʿ YHWH wəlōʾ yinnāḥēm ʾattâ-kōhēn ləʿôlām ʿal-dibrātî malkî-ṣedeq"
  morphologicalAndSyntacticAnalysis :=
    "Verse 1 opens with the prophetic oracle formula נְאֻם יְהוָה directed לַאדֹנִי (preposition lə- \
    plus singular אָדוֹן with 1cs suffix -î pointed with chireq, 'to my lord'). Across the \
    Masoretic Text, אֲדֹנִי (with chireq, 195 occurrences) uniformly addresses a human king, \
    superior, or angelic messenger (e.g., 1 Sam 24:9; 2 Sam 14:9), whereas אֲדֹנָי (with qamets \
    and yod) is reserved for the divine title 'Lord' and appears four verses later in Ps 110:5 \
    (אֲדֹנָי עַל־יְמִינְךָ). Although unpointed consonants לאדני are identical, Hebrew court-oracle \
    syntax naturally uses אֲדֹנִי when a prophet addresses the Davidic king. The Qal imperative \
    שֵׁב לִימִינִי grants the seat of highest shared honor beside YHWH's throne while YHWH acts to \
    subdue enemies. Verse 4 adds an irrevocable divine oath (נִשְׁבַּע יְהוָה וְלֹא יִנָּחֵם) \
    conferring an enduring royal priesthood (אַתָּה־כֹהֵן לְעוֹלָם עַל־דִּבְרָתִי מַלְכִּי־צֶדֶק, \
    with archaic chireq compaginis on construct דִּבְרָתִי)."
  secondTempleAndManuscriptEvidence :=
    "Psalm 110 is not preserved among surviving Qumran Psalms scrolls (11QPsᵃ / 11Q5 passes from \
    Ps 109 directly to Ps 118), so Codex Leningradensis (MT) supplies the primary pointed Hebrew \
    witness distinguishing לַאדֹנִי (v. 1) from אֲדֹנָי (v. 5). Crucially, pre-Christian LXX Ps \
    109:1 translates εἶπεν ὁ κύριος τῷ κυρίῳ μου ('the Lord said to my lord'): the possessive \
    μου confirms the first-person suffixal sense אֲדֹנִי centuries before the Masoretes, while \
    using the same Greek noun κύριος for both figures enabled early Christian reflection on \
    shared lordship. Mark 12:35-37 cites LXX Ps 109:1 to ask how David's son is also his Lord; \
    Mark 14:62 fuses Ps 110:1 with Dan 7:13; Heb 7:23-28 develops the sworn eternal priesthood \
    of v. 4. Separately, 11Q13 (11QMelch) shows Second-Temple exaltation of Melchizedek as a \
    heavenly judge without quoting Ps 110:4 in its extant columns."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.ECE005.R1"
        readingLabel := "MT Psalm 110:1 vocalizes the second title as the exclusively divine title אֲדֹנָי"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Codex Leningradensis explicitly vocalizes v. 1 with chireq as לַאדֹנִי ('to my lord'), \
          contrasting directly with divine אֲדֹנָי in v. 5; attributing אֲדֹנָי to MT v. 1 \
          misstates the pointed Hebrew text." }
    , { readingId? := some "R.PHIL.ECE005.R2"
        readingLabel := "The Masoretic pointing la-adoni is a late anti-Christian alteration of an original divine adonai"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Pre-Christian LXX Ps 109:1 already translates with the possessive τῷ κυρίῳ μου ('to my \
          lord'), independently confirming suffixal אֲדֹנִי centuries before Masoretic vocalization \
          and matching standard Hebrew court address." }
    , { readingId? := some "R.OTWP.PS110.DELEGATED_DAVIDIC_AGENT"
        readingLabel := "A royal court oracle honoring the Davidic monarch as my lord under YHWH's delegated rule"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly fits MT vocalization לַאדֹנִי, prophetic oracle address (נְאֻם יְהוָה), Zion \
          enthronement (v. 2), and YHWH acting as the one subduing the king's enemies." }
    , { readingId? := some "R.OTWP.PS110.DIVINE_CO_ENTHRONEMENT"
        readingLabel := "Messianic co-enthronement sharing YHWH's heavenly throne and eternal Melchizedekian priesthood"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Supported by right-hand throne imagery, the irrevocable eternal priesthood oath (v. 4), \
          and NT fusion with Dan 7:13, yet inferring uncreated divine ontology rather than supreme \
          commissioned vicegerency requires additional Christological premises beyond Ps 110:1." }
    , { readingId? := some "R.GA.MARK14.62.DIVINE_ENTHRONEMENT"
        readingLabel := "Mark 14:62 fuses Psalm 110:1 and Daniel 7:13 to claim heavenly enthronement beside Power"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly reflects the composite citation in Mark 14:62 and the high priest's charge of \
          blasphemy, while leaving Hinge 3 open alongside exalted-agent construals." }
    , { readingId? := some "R.GA.MARK14.62.VINDICATED_AGENT"
        readingLabel := "Mark 14:62 announces vindication of the commissioned Son of Man seated beside divine Power"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Both Dan 7:13-14 (receiving dominion from the Ancient of Days) and Ps 110:1 (invited \
          by YHWH to sit at his right hand) can grammatically sustain a vindicated commissioned \
          envoy model." }
    ]
  frictionResolutionSummary :=
    "Both MT vocalization לַאדֹנִי and pre-Christian LXX τῷ κυρίῳ μου confirm that Psalm 110:1 \
    distinguishes YHWH from the enthroned lord without settling Hinge 3 by pointing alone. Under \
    the formal Hinge 3 Bayesian model, shared evidence cancels out and strict preference for \
    uncreated Creator identity holds if and only if the product of independent divine-prerogative \
    factors exceeds the extra coding-bit penalty."
  formalWitnessTheorem := `DDF.Hinges.CreatorVsCommissionedAgentHinge.exact_discriminating_evidence

private def isaianicThroneNames : PhilologicalDossier where
  dossierId := "PHIL.ECE.006"
  hingeOrDomain := "Hinge 3, Isaianic royal titles, and MT/1QIsa-a vs. Old Greek transmission"
  title := "Mighty God (El Gibbor), Everlasting Father (Avi-Ad), and Prince of Peace in Isaiah 9:6-7"
  sourceIds :=
    [ "SRC.OT.WP.ISA.9.6-7"
    , "SRC.HIS.DSS.1QISAA"
    ]
  language := .hebrew
  originalPhrase :=
    "וַיִּקְרָא שְׁמוֹ פֶּלֶא יוֹעֵץ אֵל גִּבּוֹר אֲבִיעַד שַׂר־שָׁלוֹם ... לְהָכִין אֹתָהּ וּלְסַעֲדָהּ בְּמִשְׁפָּט וּבִצְדָקָה"
  transliteration :=
    "wayyiqrāʾ šəmô peleʾ yôʿēṣ ʾēl gibbôr ʾăbîʿad śar-šālôm ... ləhākîn ʾōtāh ūləsaʿădāh bəmišpāṭ ūbiṣədāqāh"
  morphologicalAndSyntacticAnalysis :=
    "English Isa 9:6-7 corresponds to MT 9:5-6. The verb וַיִּקְרָא is active Qal wayyiqtol 3ms \
    without an overt subject before שְׁמוֹ ('and one calls his name', indefinite active equivalent \
    to a passive, matching LXX καλεῖται). All four paired titles follow שְׁמוֹ as predicates of the \
    child: פֶּלֶא יוֹעֵץ ('wonder of a counselor'), אֵל גִּבּוֹר ('Mighty God'), אֲבִיעַד ('Father of \
    Perpetuity', written as one word in MT and two words אבי עד in 1QIsaᵃ), and שַׂר־שָׁלוֹם \
    ('Prince of Peace'). Notably, אֵל גִּבּוֹר recurs verbatim in Isa 10:21 unambiguously naming \
    YHWH, and Isaiah explicitly contrasts אֵל with mortal אָדָם (Isa 31:3). At the same time, \
    Ancient Near Eastern royal accession names and Hebrew theophoric sentence-names (like Isaiah's \
    own sons Shear-Jashub and Maher-Shalal-Hash-Baz) could honor a human king by predicating \
    divine attributes in a throne-name. In אֲבִיעַד, construct אֲבִי expresses protective royal \
    patronage (cf. Isa 22:21) rather than Trinitarian person-collapse. Verse 7 (MT 9:6) grounds \
    the endless Davidic reign in justice and righteousness (בְּמִשְׁפָּט וּבִצְדָקָה)."
  secondTempleAndManuscriptEvidence :=
    "1QIsaᵃ (Great Isaiah Scroll, col. VIII; note that the bound SRC.HIS.DSS.1QISAA record \
    samples Isa 40:3 and 53:11) preserves Isa 9:5-6 from the late second century BCE with active \
    ויקרא שמו and all four Hebrew titles (פלא יועץ אל גבור אבי עד שר שלום), demonstrating that \
    אֵל גִּבּוֹר predates Christianity. Old Greek LXX Isa 9:5 (Codex Vaticanus, Rahlfs-Hanhart) \
    diverges markedly, condensing the epithets into Μεγάλης βουλῆς ἄγγελος ('Messenger of Great \
    Counsel') followed by a divine pledge of peace and health upon the rulers. Later Greek \
    revisions (Aquila, Symmachus, Theodotion, and hexaplaric expansions in אᶜ and A) restore \
    renderings of the four Hebrew pairs. Targum Jonathan paraphrases the verse so that the first \
    three titles name God who confers the title 'Messiah' upon the child."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.ECE006.R1"
        readingLabel := "The Masoretic title אֵל גִּבּוֹר is a post-Christian Hebrew interpolation"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "1QIsaᵃ (late second century BCE) preserves אל גבור verbatim inside the full four-title \
          sequence, refuting any hypothesis of post-Christian insertion." }
    , { readingId? := some "R.PHIL.ECE006.R2"
        readingLabel := "The title אֲבִיעַד grammatically collapses the promised child into God the Father (modalism)"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Construct אֲבִי in Hebrew royal/honorific idiom (cf. Isa 22:21) denotes enduring \
          protective patronage ('father/guardian forever'), not an identity equation between \
          Trinitarian hypostases." }
    , { readingId? := some "R.OTWP.ISA9.DIVINE_TITLE_CHRISTOLOGY"
        readingLabel := "אֵל גִּבּוֹר directly attributes true divine identity to the promised Davidic child"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Supported by the verbatim YHWH parallel אֵל גִּבּוֹר in Isa 10:21, Isaiah's strict \
          אֵל versus אָדָם contrast (31:3), and the natural indefinite parse assigning all four \
          titles to the child." }
    , { readingId? := some "R.OTWP.ISA9.ROYAL_THRONE_EPITHET"
        readingLabel := "An Ancient Near Eastern royal throne-name or theophoric sentence-name honoring a human Davidic king"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Sustained by ANE royal titulary parallels, Hebrew theophoric naming practices, and early \
          Jewish reception in Old Greek (Μεγάλης βουλῆς ἄγγελος) and Targum Jonathan." }
    , { readingId? := some "R.HIS.1QISAA.PLURIFORM_TEXT_STREAMS"
        readingLabel := "1QIsa-a/MT and Old Greek Isaiah 9:5 witness divergent Second-Temple interpretive streams"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly attested by the divergence between the four-title Hebrew tradition (1QIsaᵃ, MT) \
          and the condensed Old Greek translation in Codex Vaticanus." }
    ]
  frictionResolutionSummary :=
    "Pre-Christian 1QIsaᵃ confirms the Hebrew four-title text while leaving open whether אֵל \
    גִּבּוֹר asserts uncreated divine identity or functions as a theophoric royal accession name. \
    The formal witness exhibits two explicit models showing that strict monotheism, undivided \
    action, and general theism are jointly compatible with both an uncreated personal Logos and \
    a first-created commissioned envoy."
  formalWitnessTheorem := `DDF.ChristologyAndGrace.logos_and_envoy_witnesses

private def jobLivingVindicator : PhilologicalDossier where
  dossierId := "PHIL.ECE.007"
  hingeOrDomain := "Innocent suffering, personal vindication, and bearer continuity"
  title := "The living Vindicator (go'ali chay) and seeing God from or apart from flesh (mi-besari) in Job 19:25-27"
  sourceIds :=
    [ "SRC.OT.WP.JOB.19.25-27"
    , "SRC.PREM.PERSONAL_IDENTITY_CONTINUITY"
    , "SRC.HISX.LENINGRADENSIS"
    ]
  language := .hebrew
  originalPhrase :=
    "וַאֲנִי יָדַעְתִּי גֹּאֲלִי חָי וְאַחֲרוֹן עַל־עָפָר יָקוּם׃ וְאַחַר עוֹרִי נִקְּפוּ־זֹאת וּמִבְּשָׂרִי אֶחֱזֶה אֱלוֹהַּ׃ אֲשֶׁר אֲנִי אֶחֱזֶה־לִּי וְעֵינַי רָאוּ וְלֹא־זָר"
  transliteration :=
    "waʾănî yādaʿtî gōʾălî ḥāy wəʾaḥărôn ʿal-ʿāpār yāqûm; wəʾaḥar ʿôrî niqqəpū-zōʾt ūmibbəśārî ʾeḥĕzeh ʾĕlôah; ʾăšer ʾănî ʾeḥĕzeh-llî wəʿênay rāʾū wəlōʾ-zār"
  morphologicalAndSyntacticAnalysis :=
    "In Job 19:25 גֹּאֲלִי (Qal active participle of גאל with 1cs suffix) designates a legal \
    kinsman-redeemer or courtroom defender who lives (חָי) and will arise at the last (אַחֲרוֹן) \
    upon the dust (עַל־עָפָר, earth or grave-dust). Verse 26a (וְאַחַר עוֹרִי נִקְּפוּ־זֹאת) \
    presents famously compressed syntax: Piel perfect 3cp נִקְּפוּ is generally parsed as an \
    impersonal passive ('after my skin has been stripped/destroyed thus'), with feminine \
    demonstrative זֹאת lacking an explicit antecedent. Verse 26b (וּמִבְּשָׂרִי אֶחֱזֶה אֱלוֹהַּ) \
    turns on the preposition מִן attached to בְּשָׂרִי ('my flesh'): Biblical Hebrew attests both \
    vantage-point מִן ('from within my flesh', cf. Song 2:9; Ps 33:14) and privative/separative \
    מִן ('without / apart from my flesh', directly attested in Job 11:15 מִמּוּם and 21:9 מִפָּחַד). \
    Verse 27 removes ambiguity about personal identity: emphatic אֲנִי ('I myself'), reflexive לִּי \
    ('for myself'), וְעֵינַי רָאוּ ('my own eyes shall see'), and וְלֹא־זָר ('and not another / \
    a stranger') insist that Job himself, not a substitute, must behold his vindication."
  secondTempleAndManuscriptEvidence :=
    "Among Dead Sea Scrolls, the Hebrew Job manuscripts 4Q99 (4QJobᵃ) and 4Q100 (4QJobᵇ) do not \
    preserve Job 19, and the Cave 11 Aramaic Targum (11Q10 / 11QtgJob) suffers severe physical \
    lacunae across 19:25-28. Within the Tiberian Masoretic tradition, the Aleppo Codex (fol. 275r, \
    early 10th century CE) preserves Job 19:25-27 intact nearly a century before Codex \
    Leningradensis (B19a, 1008/1009 CE), making Aleppo fol. 275r (not Leningrad) the earliest \
    extant intact Hebrew manuscript witness to the crux. Old Greek LXX Job 19:25-26 rearranges and \
    paraphrases the difficult Hebrew (ὁ ἐκλύειν με μέλλων ... ἀναστήσαι τὸ δέρμα μου τὸ ἀναντλοῦν \
    ταῦτα), leaning toward bodily restoration without translating מִבְּשָׂרִי literally. Early \
    Christian reception in 1 Clem 26:3 (citing LXX) and Jerome's Vulgate (in novissimo die de \
    terra surrecturus sum, et rursum circumdabor pelle mea, et in carne mea videbo Deum) \
    crystallized the bodily resurrection reading in Western tradition."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.ECE007.R1"
        readingLabel := "The preposition מִן in מִבְּשָׂרִי grammatically forces only one sense and excludes the other"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Hebrew מִן genuinely supports both vantage-point ('from/in my flesh') and privative \
          ('apart from my flesh', as elsewhere in Job 11:15; 21:9); morphology alone cannot rule \
          out either construal." }
    , { readingId? := some "R.PHIL.ECE007.R2"
        readingLabel := "Job 19:27 is satisfied if a posthumous replacement or later descendants receive vindication in Job's place"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "The emphatic pronoun אֲנִי, reflexive לִּי, explicit וְעֵינַי רָאוּ, and negation \
          וְלֹא־זָר ('and not a stranger/another') demand numerical identity of the vindicated \
          sufferer himself." }
    , { readingId? := some "R.OTWP.JOB19.BODILY_VINDICATION"
        readingLabel := "Embodied post-mortem vindication or resurrection in which Job sees God from restored flesh"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Sustained by vantage-point מִן, ocular seeing (וְעֵינַי רָאוּ), and early reception in \
          LXX, 1 Clem 26:3, and the Vulgate, while noting tension with Job's darker Sheol laments \
          in 14:7-14." }
    , { readingId? := some "R.OTWP.JOB19.LEGAL_VINDICATOR"
        readingLabel := "A living legal kinsman-vindicator clearing Job's name on earth or beheld apart from wasted flesh"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Sustained by privative מִן, forensic גֹּאֵל usage, and Job's wider courtroom appeal \
          (16:19; 42:5) without importing late Second-Temple resurrection doctrine." }
    , { readingId? := some "R.PREM.ONT.NUMERICAL_CONTINUITY"
        readingLabel := "Vindication across death preserves numerical identity of the same bearer rather than a copy"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Matches the personal demand of אֲנִי ... וְלֹא־זָר, while formalizing numerical identity \
          across a temporal gap adds an ontological continuity premise beyond Job's exclamation." }
    ]
  frictionResolutionSummary :=
    "Hebrew syntax leaves vantage-point versus privative מִבְּשָׂרִי genuinely open while ruling \
    out any vindication delivered to a substitute rather than Job himself. The formal continuity \
    theorem proves that all three persistence routes (surviving form, continued embodiment, and \
    genuine gap with bearer-fixing reidentification) satisfy the SameBearer relation across \
    disruption."
  formalWitnessTheorem := `DDF.IdentityAndFinality.all_three_routes_satisfy_same_bearer

private def reluctantAfflictionAndHolyMercy : PhilologicalDossier where
  dossierId := "PHIL.ECE.008"
  hingeOrDomain := "Divine character, reluctant affliction, and compassion overturning wrath"
  title := "Not from his heart (lo innah mi-libbo) in Lamentations 3:21-33 and holy restraint in Hosea 11:8-9"
  sourceIds :=
    [ "SRC.OT.WP.LAM.3.21-33"
    , "SRC.OT.WP.HOS.11.8-9"
    ]
  language := .hebrew
  originalPhrase :=
    "כִּי לֹא יִזְנַח לְעוֹלָם אֲדֹנָי ... כִּי לֹא עִנָּה מִלִּבּוֹ וַיַּגֶּה בְנֵי־אִישׁ / נֶהְפַּךְ עָלַי לִבִּי יַחַד נִכְמְרוּ נִחוּמָי ... כִּי אֵל אָנֹכִי וְלֹא־אִישׁ בְּקִרְבְּךָ קָדוֹשׁ"
  transliteration :=
    "kî lōʾ yiznaḥ ləʿôlām ʾădōnāy ... kî lōʾ ʿinnāh millibbô wayyaggeh bənê-ʾîš / nehpak ʿālay libbî yaḥad nikmərû niḥûmāy ... kî ʾēl ʾānōkî wəlōʾ-ʾîš bəqirbəkā qādôš"
  morphologicalAndSyntacticAnalysis :=
    "In Lam 3:31-33 three causal כִּי clauses order divine judgment under divine mercy: v. 31 \
    denies permanent casting off (לֹא יִזְנַח לְעוֹלָם אֲדֹנָי, Qal imperfect 3ms), v. 32 contrasts \
    causing grief (הוֹגָה, Hiphil perfect) with compassion (רִחַם, Piel perfect) according to \
    abundant covenant mercies (כְּרֹב חֲסָדָיו, qere plural), and v. 33 states the character \
    ground: כִּי לֹא עִנָּה מִלִּבּוֹ (Piel perfect 3ms of ענה II, 'afflict/humble', negated with \
    מִלִּבּוֹ, 'from his heart / willingly'; cf. Num 16:28 לֹא מִלִּבִּי), paired with וַיַּגֶּה \
    בְנֵי־אִישׁ ('or grieve mortals'). In Hos 11:8-9 YHWH's recoil from destroying Ephraim employs \
    two Niphal perfects, נֶהְפַּךְ עָלַי לִבִּי ('my heart turns over within me') and נִכְמְרוּ \
    נִחוּמָי ('my compassions grow intensely warm', cf. Gen 43:30; 1 Kgs 3:26). Verse 9 grounds \
    refusal to unleash destructive anger directly in divine transcendence: כִּי אֵל אָנֹכִי \
    וְלֹא־אִישׁ בְּקִרְבְּךָ קָדוֹשׁ ('for I am God and not a mortal, the Holy One in your midst'), \
    identifying holiness with refusal of vindictive human escalation."
  secondTempleAndManuscriptEvidence :=
    "Fragmentary Qumran Lamentations scrolls do not cover Lam 3:21-33 (3QLam preserves 1:10-12 \
    and 3:53-62; 4QLam preserves chs. 1-2; 5QLamᵃ/ᵇ preserve chs. 4-5). At Lam 3:22 MT reads 1cp \
    תָמְנוּ ('we are not consumed'), whereas Syriac Peshitta and Targum reflect 3cp תַּמּוּ ('his \
    mercies have not ceased'), and major LXX witnesses omit 3:22-24a while preserving 3:31-33 \
    (rendering ענה via homonym ענה I as ἀπεκρίθη, 'answered', rather than 'afflicted'). For \
    Hosea 11, Qumran 4Q82 (4QXIIᵍ) preserves fragmentary verses of Hos 11:2-11 aligned with \
    proto-MT. LXX Hos 11:9 preserves διότι θεὸς ἐγώ εἰμι καὶ οὐκ ἄνθρωπος, ἐν σοὶ ἅγιος, while \
    translating the difficult closing phrase וְלֹא אָבוֹא בְּעִיר ('not come in wrath/terror' or \
    'into a city') as οὐ μὴ εἰσέλθω εἰς πόλιν."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.ECE008.R1"
        readingLabel := "Lamentations 3:33 and Hosea 11:9 portray God as delighting in affliction or acting with human-like vindictive fury"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "לֹא עִנָּה מִלִּבּוֹ explicitly denies willing delight in human suffering, and כִּי אֵל \
          אָנֹכִי וְלֹא־אִישׁ explicitly defines divine holiness as rejecting mortal destructive \
          vengefulness." }
    , { readingId? := some "R.PHIL.ECE008.R2"
        readingLabel := "Hosea 11:8-9 depicts moral capriciousness that cancels covenant accountability"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Divine restraint is grounded in God's stable identity as אֵל ... קָדוֹשׁ rather than \
          arbitrary whim, and the chapter retains real moral accountability for Israel's rebellion \
          (11:5-7)." }
    , { readingId? := some "R.OTWP.LAM3.TEMPORAL_DISCIPLINE_NOT_ENDLESS"
        readingLabel := "Divine rejection is bounded rather than endless because affliction never proceeds from God's willing heart"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Supported by the universal human object בְנֵי־אִישׁ and the character-grounding כִּי \
          clauses of 3:31-33, though extrapolating to universal final restoration requires further \
          canonical premises." }
    , { readingId? := some "R.OTWP.LAM3.COVENANT_EXILE_SCOPE"
        readingLabel := "Exilic covenant promise that YHWH will not permanently abandon Judah without settling final eschatology"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly fits the 586 BCE destruction context of Lamentations and the collective call \
          to examine and return in 3:40-42." }
    , { readingId? := some "R.OTWP.HOS11.RESPONSIVE_DIVINE_PATHOS"
        readingLabel := "God genuinely feels parental anguish in which compassion overturns destructive wrath"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly matches the vivid affective Niphal verbs נֶהְפַּךְ ... לִבִּי and נִכְמְרוּ \
          נִחוּמָי in 11:8." }
    , { readingId? := some "R.OTWP.HOS11.ANTHROPOPATHIC_MERCY_TRANSCENDENCE"
        readingLabel := "Anthropopathic idiom expressing unchanging divine holiness contrasted with volatile human wrath"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly supported by the causal transcendence clause כִּי אֵל אָנֹכִי וְלֹא־אִישׁ in \
          11:9, setting divine faithfulness apart from reactive mortal passion." }
    ]
  frictionResolutionSummary :=
    "Lamentations 3 and Hosea 11 rule out sadistic affliction and vindictive divine rage while \
    leaving classical impassibility versus responsive pathos open to metaphysical articulation. \
    In the formal classical-attributes model, whenever moral verdicts express a pure, stable \
    divine nature and the divine will acts faithfully to that nature, omnibenevolence follows \
    without arbitrary decree."
  formalWitnessTheorem := `DDF.Theology.ClassicalAttributesCoherence.benevolence_of_faithful_will

private def nonRetaliationAndMercy : PhilologicalDossier where
  dossierId := "PHIL.ECE.009"
  hingeOrDomain := "Non-retaliation, protective proportionality, and inclusive mercy"
  title := "Non-retaliation (me antistenai to ponero) and inclusive completeness (teleioi) in Matthew 5:38-48"
  sourceIds :=
    [ "SRC.NT.MATT.5.3-48"
    , "SRC.NT.SYN.LUKE.6.27-38"
    , "SRC.NT.PAUL.ROM.12.1-21"
    ]
  language := .greek
  originalPhrase :=
    "μὴ ἀντιστῆναι τῷ πονηρῷ ... ἀγαπᾶτε τοὺς ἐχθροὺς ὑμῶν καὶ προσεύχεσθε ὑπὲρ τῶν διωκόντων ὑμᾶς ... ἔσεσθε οὖν ὑμεῖς τέλειοι ὡς ὁ πατὴρ ὑμῶν ὁ οὐράνιος τέλειός ἐστιν"
  transliteration :=
    "mē antistēnai tōi ponērōi ... agapate tous echthrous hymōn kai proseuchesthe hyper tōn diōkontōn hymas ... esesthe oun hymeis teleioi hōs ho patēr hymōn ho ouranios teleios estin"
  morphologicalAndSyntacticAnalysis :=
    "In Matt 5:38-39 Jesus quotes the Pentateuchal judicial ceiling (ὀφθαλμὸν ἀντὶ ὀφθαλμοῦ, Exod \
    21:24; Lev 24:20; Deut 19:21) and responds with the negated aorist active infinitive \
    μὴ ἀντιστῆναι governing dative singular τῷ πονηρῷ (masculine 'the evildoer' or neuter 'evil'). \
    In LXX and Koine Greek, ἀνθίστημι frequently denotes armed counter-opposition, hostile battle \
    array, or retaliatory legal counter-suit (Deut 7:24; Josh 7:13; 2 Chr 20:6; Rom 13:2; Eph \
    6:13). All four concrete illustrations in 5:39b-42 position the disciple as the direct target \
    of personal affront or demand: a right-cheek slap (ῥαπίζει εἰς τὴν δεξιὰν σιαγόνα), a civil \
    suit over a tunic (κριθῆναι), Roman requisitioned transport (ἀγγαρεύσει), and a borrower's \
    request. None portrays standing idle while an aggressor harms an endangered third party. In \
    5:44 present imperatives ἀγαπᾶτε and προσεύχεσθε command active benevolence mirroring the \
    Father's sun and rain (5:45). In 5:48 inferential οὖν ties predicate adjective τέλειοι \
    ('complete, whole, undivided', echoing LXX Deut 18:13 תָּמִים) directly to boundary-crossing \
    mercy, confirmed by the Lukan parallel Γίνεσθε οἰκτίρμονες ('become merciful', Luke 6:36)."
  secondTempleAndManuscriptEvidence :=
    "At Matt 5:44 Codex Sinaiticus (א), Codex Vaticanus (B), f¹, and NA28 preserve the shorter \
    two-clause imperative (ἀγαπᾶτε τοὺς ἐχθροὺς ὑμῶν καὶ προσεύχεσθε ὑπὲρ τῶν διωκόντων ὑμᾶς), \
    whereas D, W, Θ, and the Majority Text expand from Luke 6:27-28 by adding clauses on blessing \
    and doing good. At Luke 6:35-36 P75 attests enemy-love and οἰκτίρμονες, with NA28 bracketing \
    καί in v. 36. Didache 1:3-5 and Justin (1 Apol. 15.9) witness early Christian circulation of \
    these enemy-love injunctions. Josephus (Ant. 4.280) and m. Bava Qamma 8:1 confirm that \
    Second-Temple Judaism already treated lex talionis as a judicial limit or compensation rule \
    rather than private retaliation. Paul in Rom 12:19-21 parallels Matt 5:39 (μὴ ἑαυτοὺς \
    ἐκδικοῦντες) immediately before affirming civic restraint of wrongdoing in Rom 13:4."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.ECE009.R1"
        readingLabel := "Matthew 5:39 commands passive moral complicity with abuse or forbids protecting endangered third parties"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "All four concrete illustrations in 5:39b-42 address personal slights, lawsuits, or \
          demands directed at the disciple himself, and ἀγαπᾶτε plus Lukan οἰκτίρμονες demands \
          active love rather than abandoning vulnerable neighbors to harm." }
    , { readingId? := some "R.PHIL.ECE009.R2"
        readingLabel := "Matthew 5:48's τέλειοι denotes detached moralistic sinlessness unrelated to inclusive mercy"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Inferential οὖν binds τέλειοι directly to the Father's indiscriminate sun and rain in \
          5:44-47, and the parallel in Luke 6:36 explicitly renders the exact same maxim with \
          οἰκτίρμονες ('merciful')." }
    , { readingId? := some "R.GA.MATT5.NONRETALIATION_IN_ALL_ROLES"
        readingLabel := "Enemy-love and non-retaliation prohibit violent counter-force by disciples in all roles"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Supported by the sweeping form of μὴ ἀντιστῆναι τῷ πονηρῷ, the unqualified enemy-love \
          imperative, and early pre-Constantinian pacifist exegesis." }
    , { readingId? := some "R.GA.MATT5.PERSONAL_VENGEANCE_SCOPE"
        readingLabel := "Jesus prohibits personal vengeance while leaving room for proportionate defense of others"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly fits the lex talionis frame (5:38), the four self-directed examples in \
          5:39b-42, and Paul's pairing of Rom 12:19 with Rom 13:4." }
    , { readingId? := some "R.SYN.LUKE.6.27-38.ENEMIES"
        readingLabel := "Active mercy extends beyond expected reciprocity in imitation of the Father"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in ἀγαπᾶτε τοὺς ἐχθροὺς ὑμῶν, lending without return, and Γίνεσθε \
          οἰκτίρμονες (Luke 6:35-36)." }
    , { readingId? := some "R.PAUL.ROM.12.1-21.NONREPORTING"
        readingLabel := "Renouncing personal vengeance extends to declining civil reporting of serious harm"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Rom 12:19 forbids private self-avenging (μὴ ἑαυτοὺς ἐκδικοῦντες); extending that ban \
          to bar notifying civil protectors named five verses later in Rom 13:4 adds a further \
          policy premise not present in the Greek reflexive." }
    ]
  frictionResolutionSummary :=
    "Matthew 5:38-48 rules out personal vengeance and passive indifference while leaving thoroughgoing \
    pacifism versus proportionate third-party protection open to ethical synthesis. The formal \
    self-defense theorem proves that defensive force is permissible if and only if all four \
    independent safeguards hold jointly (imminence, necessity with no lesser viable means, \
    proportionality, and immediate cessation upon neutralization), cleanly excluding retaliation."
  formalWitnessTheorem :=
    `DDF.LawAndEthics.ProportionalityNecessityAndSelfDefense.permissible_iff_all_safeguards

private def petrineRockAndGatesOfDeath : PhilologicalDossier where
  dossierId := "PHIL.ECE.010"
  hingeOrDomain := "Ecclesiology, Aramaic Kepha wordplay, death's gates, and apostolic transmission"
  title := "Petros and petra (Kepha), the gates of Hades (pylai hadou), and future-perfect binding in Matthew 16:13-20"
  sourceIds :=
    [ "SRC.NT.SYN.MATT.16.13-20"
    , "SRC.HIS.SINAITICUS.VATICANUS"
    ]
  language := .greek
  originalPhrase :=
    "σὺ εἶ Πέτρος, καὶ ἐπὶ ταύτῃ τῇ πέτρᾳ οἰκοδομήσω μου τὴν ἐκκλησίαν, καὶ πύλαι ᾅδου οὐ κατισχύσουσιν αὐτῆς ... ὃ ἐὰν δήσῃς ἐπὶ τῆς γῆς ἔσται δεδεμένον ἐν τοῖς οὐρανοῖς"
  transliteration :=
    "sy ei Petros, kai epi tautēi tēi petrai oikodomēsō mou tēn ekklēsian, kai pylai hadou ou katischysousin autēs ... ho ean dēsēis epi tēs gēs estai dedemenon en tois ouranois"
  morphologicalAndSyntacticAnalysis :=
    "In Matt 16:18 Greek shifts from masculine proper name Πέτρος (required by Greek gender \
    grammar for a male addressee) to feminine demonstrative plus noun ταύτῃ τῇ πέτρᾳ ('upon this \
    rock'). Although classical Attic poetry sometimes distinguished πέτρος ('stone') from πέτρα \
    ('bedrock'), in Hellenistic Koine the distinction had largely faded. Repeating Aramaic כֵּיפָא \
    (Kēp̄ā) in both clauses is a scholarly retroversion rather than a directly extant Aramaic \
    Gospel text: John 1:42 and Paul (Κηφᾶς in 1 Cor 1:12; Gal 2:9) attest Peter's Aramaic name, \
    while Syriac versions attest how Syriac translators rendered Greek Matthew using the single \
    word ܟܐܦܐ in both positions. Even on that retroversion, demonstrative ταύτῃ genuinely admits \
    two referents: Peter as the confessing apostle (matching singular σοί and δήσῃς in v. 19) or \
    Peter's Father-revealed confession in v. 16 (σὺ εἶ ὁ χριστός). Jesus remains the sole \
    first-person builder (οἰκοδομήσω μου τὴν ἐκκλησίαν). The idiom πύλαι ᾅδου ('gates of Hades', \
    Hebrew שַׁעֲרֵי שְׁאוֹל / שַׁעֲרֵי־מָוֶת in Isa 38:10; Ps 9:14; 107:18; Job 38:17; Wis 16:13) \
    denotes the confining realm and power of death, not an offensive army: gates hold prisoners \
    inside, so οὐ κατισχύσουσιν αὐτῆς promises that death will not hold or extinguish the \
    Messiah's assembly (matching 16:21's immediate passion-resurrection forecast). In 16:19 \
    ἔσται δεδεμένον and ἔσται λελυμένον are future perfect passive periphrastics (future εἰμί \
    plus perfect passive participle), shared in plural with the whole assembly in Matt 18:18 and \
    echoing rabbinic halakhic binding and loosing (אסר והתיר) without granting license to alter \
    the gospel."
  secondTempleAndManuscriptEvidence :=
    "Codex Vaticanus (B) and Codex Sinaiticus (א; the bound Sinaiticus/Vaticanus profile samples \
    Mark 16:8) both solidly attest Matt 16:18-19 (with minor variation on initial καί before \
    δώσω in v. 19). The Old Syriac (Curetonian) and Syriac Peshitta versions render both Πέτρος \
    and πέτρᾳ with the identical Syriac noun ܟܐܦܐ (kēp̄ā) and render πύλαι ᾅδου as ܬܪܥܐ ܕܫܝܘܠ \
    ('gates of Sheol'), providing versional support alongside John 1:42 and Paul's Κηφᾶς for the \
    proposed Aramaic Kēp̄ā retroversion. Isa 22:22 (κλεῖδα οἴκου Δαυιδ) supplies the royal-steward \
    background for the keys of the kingdom. Matt 16:18-19 itself contains no clause concerning \
    perpetual dynastic succession in Rome. Early patristic reception itself stayed plural: Cyprian \
    (Ep. 33.1) tied πέτρα to Peter as emblem of unity, whereas Origen (Comm. Matt. 12.10-11), \
    Chrysostom (Hom. Matt. 54.2), and Augustine (Retract. 1.21) also took πέτρα as Peter's \
    confession or Christ."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.ECE010.R1"
        readingLabel := "The shift from Πέτρος to πέτρᾳ lexically proves Jesus mocked Peter as a tiny pebble contrasted with a boulder"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Greek masculine inflection is grammatically required for a male proper name, Hellenistic \
          Koine did not enforce an Attic pebble/bedrock contrast here, and the widely proposed \
          Aramaic retroversion כֵּיפָא (informed by Peter's name in John 1:42 and Paul plus the \
          Syriac versions' rendering of Matthew) uses one noun in both clauses." }
    , { readingId? := some "R.PHIL.ECE010.R2"
        readingLabel := "πύλαι ᾅδου denotes an offensive demonic army assaulting a fortress rather than death's confining realm"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Across LXX Isa 38:10, Job 38:17, Ps 107:18, and Wis 16:13, πύλαι ᾅδου uniformly names \
          the locked domain and power of death/Sheol; gates confine rather than march on offense." }
    , { readingId? := none
        readingLabel := "Matthew 16:18-19 lexically establishes perpetual dynastic succession with authority to alter apostolic teaching"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Singular address to Peter (σοί, δήσῃς) is explicit, yet the passage states no \
          succession mechanism, extends binding and loosing to the assembly in 18:18, and leaves \
          institutional succession dependent on extra historical and ecclesiological premises." }
    , { readingId? := some "R.SYN.MATT.16.13-20.PETER"
        readingLabel := "Peter receives a personal foundational commission and stewardship of the keys"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by the mirrored second-person declarations (σὺ εἶ ... σὺ εἶ), the \
          proposed Aramaic Kēp̄ā retroversion (supported by John 1:42, Paul, and Syriac versions), \
          and singular σοί / δήσῃς in v. 19." }
    , { readingId? := some "R.SYN.MATT.16.13-20.CONFESSION"
        readingLabel := "Peter's Father-revealed Christological confession grounds the enduring community"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Supported by demonstrative ταύτῃ following the confession of v. 16, divine disclosure \
          in v. 17, and early Greek patristic usage (Origen, Chrysostom)." }
    ]
  frictionResolutionSummary :=
    "Koine gender grammar and the Aramaic Kēp̄ā retroversion rule out the pebble-versus-boulder \
    caricature and LXX usage rules out turning gates of Hades into an offensive army, while \
    keeping Peter's personal primacy versus confessional grounding genuinely open. Whatever \
    institutional stewardship derives from the keys, the formal transmission theorem proves that \
    any later formulation whose intended \
    referent diverges from the apostolic source cannot belong to a faithful received chain."
  formalWitnessTheorem := `DDF.CovenantAndCanon.changed_gospel_excludes_faithful_transmission

private def lukanCrossPrayerAndToday : PhilologicalDossier where
  dossierId := "PHIL.ECE.011"
  hingeOrDomain := "Textual criticism of Luke 23:34a and punctuation of semeron in Luke 23:43"
  title := "The disputed forgiveness prayer (Luke 23:34a) and comma placement on semeron (Luke 23:43)"
  sourceIds :=
    [ "SRC.NT.SYN.LUKE.23.34-43"
    , "SRC.HIS.P66.P75"
    , "SRC.HIS.SINAITICUS.VATICANUS"
    , "SRC.HISX.BEZAE"
    ]
  language := .greek
  originalPhrase :=
    "⟦ὁ δὲ Ἰησοῦς ἔλεγεν· πάτερ, ἄφες αὐτοῖς, οὐ γὰρ οἴδασιν τί ποιοῦσιν.⟧ ... ἀμήν σοι λέγω, σήμερον μετ᾽ ἐμοῦ ἔσῃ ἐν τῷ παραδείσῳ"
  transliteration :=
    "⟦ho de Iēsous elegen: pater, aphes autois, ou gar oidasin ti poiousin.⟧ ... amēn soi legō, sēmeron met' emou esēi en tōi paradeisōi"
  morphologicalAndSyntacticAnalysis :=
    "In Luke 23:34a (enclosed in double square brackets in NA28), imperfect ἔλεγεν ('was saying') \
    introduces vocative πάτερ, aorist active imperative ἄφες αὐτοῖς ('forgive/release them'), and \
    causal οὐ γὰρ οἴδασιν τί ποιοῦσιν ('for they do not know what they are doing'), closely \
    paralleling Lukan ignorance-and-pardon themes in Acts 3:17 and 7:60. In Luke 23:43 the early \
    Greek text runs in scriptio continua without punctuation or conjunction ὅτι: ἀμήν σοι λέγω \
    σήμερον μετ᾽ ἐμοῦ ἔσῃ ἐν τῷ παραδείσῳ (P75, B order σοι λέγω; א, Majority order λέγω σοι). \
    Attaching temporal adverb σήμερον ('today') to future middle indicative ἔσῃ ('you will be') \
    matches every other Gospel occurrence of the ἀμήν [σοι/ὑμῖν] λέγω formula (none of which \
    modifies λέγω with a temporal adverb), aligns with Luke's recurring soteriological motif of \
    σήμερον (Luke 2:11; 4:21; 5:26; 19:5,9), and directly answers the criminal's temporal plea \
    ὅταν ἔλθῃς ('when you come', v. 42). Attaching σήμερον to λέγω ('I tell you today') echoes \
    Hebrew covenant solemnity formulas (e.g., Deut 30:18; Zech 9:12), though without Gospel \
    parallels in ἀμήν sayings. παράδεισος (Persian loanword via LXX Gen 2:8; cf. 2 Cor 12:4; \
    Rev 2:7) names blessed company without specifying a full metaphysics of the intermediate state."
  secondTempleAndManuscriptEvidence :=
    "Luke 23:34a presents one of the most evenly contested textual cruxes in the New Testament: \
    P75 (late second to early third century), Codex Vaticanus (B), Codex Bezae first hand (D*), \
    Codex Washingtonianus (W), Θ, 070, Sinaitic Syriac (syˢ), and Sahidic Coptic omit the prayer \
    and move straight to dividing the garments. Conversely, Codex Sinaiticus original hand (א*, \
    later marked by a corrector and subsequently restored), Codex Alexandrinus (A), Codex \
    Ephraemi (C), D², L, Ψ, f¹, f¹³, Old Latin, Vulgate, Peshitta, and very early patristic \
    witnesses (Irenaeus Adv. Haer. 3.18.5; Hegesippus in Eusebius HE 2.23.16; Tatian's \
    Diatessaron; Origen) include it. (The bound P66.P75, Sinaiticus/Vaticanus, and Bezae records \
    sample John 1, Mark 16, and Luke 6; these Luke 23 readings come from those codices at Luke \
    23.) Both deliberate anti-Jewish excision and early assimilation to Acts 7:60 remain live \
    explanations. At Luke 23:43, P75 lacks punctuation, Codex Regius (L) adds ὅτι before σήμερον, \
    Old Syriac Curetonian (syᶜ) adds 'that' after 'today', and fifth-century Hesychius of \
    Jerusalem reports interpreters forcing a pause after σήμερον."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.ECE011.R1"
        readingLabel := "Luke 23:34a is unanimously attested across all earliest Greek manuscripts without textual doubt"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "P75, B, D*, W, Θ, and syˢ all omit 23:34a, which is why NA28 prints the saying in \
          double square brackets despite early attestation in א*, A, C, and second-century Fathers." }
    , { readingId? := some "R.PHIL.ECE011.R2"
        readingLabel := "Unpunctuated Greek scriptio continua in Luke 23:43 grammatically forbids attaching σήμερον to ἔσῃ"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Connecting σήμερον to μετ᾽ ἐμοῦ ἔσῃ is the most natural Koine parse, matching all \
          other Gospel ἀμήν λέγω formulas and Luke's thematic present-realization σήμερον." }
    , { readingId? := some "R.SYN.LUKE.23.34-43.PRAYER"
        readingLabel := "The transmitted prayer models intercession for ignorant perpetrators, contingent on textual adjudication"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Closely coheres with Lukan theology (Acts 3:17; 7:60) and enjoys early patristic and \
          א*/A/C witness, yet remains text-critically contested due to omission in P75, B, D*, \
          and W." }
    , { readingId? := some "R.SYN.LUKE.23.34-43.TODAY"
        readingLabel := "The promise assures companionship with Jesus in paradise on the day of death"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Best fits Gospel ἀμήν syntax, Lukan σήμερον usage, and the contrast with v. 42's \
          'when you come', while moving from promised company to a specific dualist metaphysics \
          requires an additional ontological premise." }
    , { readingId? := some "R.SYN.LUKE.23.34-43.DEFERRED"
        readingLabel := "Attaching σήμερον to λέγω dates the solemn declaration while deferring paradise to resurrection"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Grammatically conceivable in unpunctuated scriptio continua and reflected in Curetonian \
          Syriac (syᶜ) and ancient discussion noted by Hesychius, yet strained against Gospel \
          ἀμήν λέγω idiom and Luke's consistent use of σήμερον." }
    ]
  frictionResolutionSummary :=
    "Textual evidence leaves Luke 23:34a genuinely contested while Greek idiom strongly favors \
    linking σήμερον in 23:43 to ἔσῃ without by itself dictating a metaphysical theory of mind \
    and body across death. The formal mind-brain theorem proves that ordinary physically realized \
    embodied consciousness coexists consistently with a nonphysical conscious intermediate \
    interval unless an additional type-identity premise is assumed."
  formalWitnessTheorem :=
    `DDF.IdentityAndFinality.MindBrainModel.ordinary_realization_does_not_decide_the_interval

private def civicMandateVsBeastEmpire : PhilologicalDossier where
  dossierId := "PHIL.ECE.012"
  hingeOrDomain := "Bounded civic mandate, freedom of conscience, and resistance to coercive empire"
  title := "God's servant for the good (Romans 13:1-7) vs. the coercive beast-empire (Revelation 13:1-18)"
  sourceIds :=
    [ "SRC.NT.ROM.13.1-7"
    , "SRC.NT.CR.REV.13.1-18"
    , "SRC.NT.JA.ACTS.5.29"
    , "SRC.HIS.P46"
    ]
  language := .greek
  originalPhrase :=
    "θεοῦ γὰρ διάκονός ἐστίν σοι εἰς τὸ ἀγαθόν ... ἔκδικος εἰς ὀργὴν τῷ τὸ κακὸν πράσσοντι ... διὰ τὴν συνείδησιν / ἵνα μή τις δύνηται ἀγοράσαι ἢ πωλῆσαι εἰ μὴ ὁ ἔχων τὸ χάραγμα"
  transliteration :=
    "theou gar diakonos estin soi eis to agathon ... ekdikos eis orgēn tōi to kakon prassonti ... dia tēn syneidēsin / hina mē tis dynētai agorasai ē pōlēsai ei mē ho echōn to charagma"
  morphologicalAndSyntacticAnalysis :=
    "In Rom 13:1-7 Paul commands ὑποτασσέσθω (present middle/passive imperative 3sg, 'order \
    oneself under / recognize lawful jurisdiction', distinct from unconditional ὑπακούω) and \
    calls governing officials θεοῦ διάκονος ('God's servant/minister') twice, legitimizing civic \
    order while stripping rulers of imperial divinity. Crucially, vv. 3-4 bound that office \
    teleologically: rulers are not a terror τῷ ἀγαθῷ ἔργῳ ἀλλὰ τῷ κακῷ ('to good conduct, but to \
    bad'), serving εἰς τὸ ἀγαθόν ('for the good') and executing redress as ἔκδικος ... τῷ τὸ \
    κακὸν πράσσοντι ('against the wrongdoer'). Verse 5 invokes διὰ τὴν συνείδησιν ('for the sake \
    of conscience'), grounding civil duty in moral discernment rather than blind compliance. \
    Revelation 13:1-18 exhibits the canonical inversion when empire claims worship and punishes \
    fidelity: drawing on Daniel 7's four-beast typology, the dragon (ὁ δράκων) grants the beast \
    power and throne (13:2), the beast speaks blasphemy (13:5-6), wars against the saints (13:7), \
    and enforces idolatrous allegiance through economic blacklisting (ἵνα μή τις δύνηται ἀγοράσαι \
    ἢ πωλῆσαι εἰ μὴ ὁ ἔχων τὸ χάραγμα, 'buy or sell' without the imperial stamp/seal). Acts 5:29 \
    (πειθαρχεῖν δεῖ θεῷ μᾶλλον ἢ ἀνθρώποις) states the explicit boundary whenever human commands \
    contradict divine obligation."
  secondTempleAndManuscriptEvidence :=
    "At Rom 13:1 P46, א, A, B, and NA28 attest agentive ὑπὸ θεοῦ over later ἀπὸ θεοῦ (D², \
    Majority); at 13:3 א, A, B, D* attest singular dative τῷ ἀγαθῷ ἔργῳ over Majority plural. \
    (The bound SRC.HIS.P46 record samples Phil 2:6-7; P46 independently transmits Rom 13:1-7.) \
    At Rev 13:7 the clause καὶ ἐδόθη αὐτῷ ποιῆσαι πόλεμον μετὰ τῶν ἁγίων καὶ νικῆσαι αὐτούς is \
    omitted by homoioteleuton in P47, A, and C, while retained by א, 046, 1611, and NA28. At \
    Rev 13:18 P47 (χξς), א, and A read 666 (ἑξακόσιοι ἑξήκοντα ἕξ), whereas P115 (P.Oxy. 4499, \
    c. 300 CE, reading χις), Codex Ephraemi (C, ἑξακόσιοι δέκα ἕξ), and a variant already \
    discussed by Irenaeus (Adv. Haer. 5.30.1) attest 616. In Hebrew gematria, Greek-form Neron \
    Kaisar (נרון קסר) sums to 666 while Latin-form Nero Caesar without final nun (נרו קסר) sums \
    to 616, anchoring the beast imagery directly in Roman imperial coercion."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.ECE012.R1"
        readingLabel := "Romans 13:1-7 grants rulers unconditional divine authorization to coerce conscience or persecute good conduct"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Rom 13:3-5 defines civic authority teleologically as θεοῦ διάκονος ... εἰς τὸ ἀγαθόν \
          answering to συνείδησιν, ruling out unlimited license to invert good and evil or demand \
          idolatrous worship (barred by Acts 5:29 and Rev 13)." }
    , { readingId? := some "R.PHIL.ECE012.R2"
        readingLabel := "Revelation 13:18's number 666 is unanimously transmitted without any ancient variant linked to imperial naming"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "P115 and Codex Ephraemi (C) attest the ancient variant 616 (noted by Irenaeus), \
          matching the Hebrew gematria shift between Neron Kaisar (666) and Nero Caesar (616)." }
    , { readingId? := some "R.ER.ROM13.FUNCTIONAL_QUALIFIED"
        readingLabel := "Civil authority holds qualified functional legitimacy bounded by public good and restraint of harm"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly supported by the repeated teleological clause θεοῦ διάκονός ἐστίν σοι εἰς τὸ \
          ἀγαθόν ... ἔκδικος ... τῷ τὸ κακὸν πράσσοντι and διὰ τὴν συνείδησιν, cohering with Acts \
          5:29 and Rev 13." }
    , { readingId? := some "R.ER.ROM13.STRICT_DEFERENCE"
        readingLabel := "Strict nonviolent civic deference even under flawed pagan administration"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Supported by Paul's unqualified opening imperative written during Nero's administration \
          without an insurrection clause, while remaining bounded by Rom 12:1-2 and Acts 5:29." }
    , { readingId? := some "R.ER.ROM13.IRONIC_SUBVERSIVE"
        readingLabel := "Hidden-transcript reading demoting Caesar to a mere subordinate servant while protecting house churches"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Calling imperial officers merely θεοῦ διάκονος genuinely demotes imperial self-deification, \
          yet construing Paul's conscience appeal as ironic subversion goes beyond the direct syntax." }
    , { readingId? := some "R.CR.REV13.IMPERIAL_COERCION_COUNTER_ROM13"
        readingLabel := "Canonical counterweight unmasking self-deifying empire enforcing conformity by economic blacklisting"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by dragon empowerment, Daniel 7 beast imagery, commercial exclusion \
          via χάραγμα, and the 666/616 Nero gematria." }
    , { readingId? := some "R.CR.REV13.FUTURIST_ENDTIME_POLITY"
        readingLabel := "Futurist projection of the beast and economic mark onto a final global totalitarian regime"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Universal scope phrases ('every tribe, people, language, and nation') permit typological \
          extension, yet detaching the text from first-century Roman Nero gematria adds a further \
          eschatological premise." }
    , { readingId? := some "R.JA.ACTS5.BOUNDED_CIVIL_OBEDIENCE"
        readingLabel := "Human authority hits a strict moral limit whenever rulers forbid truthfulness or command disobedience to God"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly translates the comparative necessity πειθαρχεῖν δεῖ θεῷ μᾶλλον ἢ ἀνθρώποις in \
          Acts 5:29." }
    ]
  frictionResolutionSummary :=
    "Romans 13 ties civic legitimacy to public good and conscience while Revelation 13 exposes \
    coercive empire enforcing conformity by economic exclusion. The formal Lockean noncoercion \
    theorem proves that a pure penalty carries an uninformative likelihood ratio: once threat \
    exceeds integrity cost, outward signing becomes uniquely optimal while the dissenter's \
    genuine inner assent remains completely unchanged."
  formalWitnessTheorem :=
    `DDF.LawAndEthics.FreedomOfConscienceAndCivicPluralism.Conscience.lockean_noncoercion

private def mutualSubmissionAndBaptismalUnity : PhilologicalDossier where
  dossierId := "PHIL.ECE.013"
  hingeOrDomain := "Baptismal equal standing, verbless Ephesians 5:22, and anti-coercive household ethics"
  title := "Mutual submission governing verbless Ephesians 5:22 (P46, B) and Galatians 3:28 (ouk eni arsen kai thely)"
  sourceIds :=
    [ "SRC.NT.GAL.3.28"
    , "SRC.NT.EPH.5.21-6.9"
    , "SRC.NT.PAUL.PHLM.8-21"
    , "SRC.HIS.P46"
    , "SRC.HIS.SINAITICUS.VATICANUS"
    ]
  language := .greek
  originalPhrase :=
    "οὐκ ἔνι Ἰουδαῖος οὐδὲ Ἕλλην, οὐκ ἔνι δοῦλος οὐδὲ ἐλεύθερος, οὐκ ἔνι ἄρσεν καὶ θῆλυ· πάντες γὰρ ὑμεῖς εἷς ἐστε ἐν Χριστῷ Ἰησοῦ / ὑποτασσόμενοι ἀλλήλοις ἐν φόβῳ Χριστοῦ, αἱ γυναῖκες τοῖς ἰδίοις ἀνδράσιν ὡς τῷ κυρίῳ ... ἀνιέντες τὴν ἀπειλήν"
  transliteration :=
    "ouk eni Ioudaios oude Hellēn, ouk eni doulos oude eleutheros, ouk eni arsen kai thēly; pantes gar hymeis heis este en Christōi Iēsou / hypotassomenoi allēlois en phobōi Christou, hai gynaikes tois idiois andrasin hōs tōi kyriōi ... anientes tēn apeilēn"
  morphologicalAndSyntacticAnalysis :=
    "In Gal 3:28 the contracted existential verb οὐκ ἔνι ('there is not / there holds no status \
    privilege') negates three pairs in baptismal union, concluding with masculine singular εἷς \
    ('one corporate person', πάντες γὰρ ὑμεῖς εἷς ἐστε ἐν Χριστῷ Ἰησοῦ). Notably, Paul changes \
    the conjunction in the third pair from οὐδέ ('neither ... nor') to καί (ἄρσεν καὶ θῆλυ, \
    'male and female'), quoting LXX Gen 1:27 verbatim to establish equal Abrahamic heirship \
    (3:29) across sex, ethnicity, and legal class without erasing embodied creation. In Eph 5:21 \
    the present middle/passive participle ὑποτασσόμενοι with reciprocal pronoun ἀλλήλοις \
    ('submitting to one another in reverence for Christ', completing the Spirit-filling chain \
    from 5:18) heads the household code. In the earliest Greek text of Eph 5:22 (P46, B, NA28), \
    verse 22 has NO verb at all: αἱ γυναῖκες τοῖς ἰδίοις ἀνδράσιν ὡς τῷ κυρίῳ borrows its entire \
    verbal force from v. 21's mutual participle ὑποτασσόμενοι. Across 5:25-6:9 every dominant \
    Greco-Roman paterfamilias prerogative is sharply bounded: husbands are commanded cruciform \
    self-giving (ἑαυτὸν παρέδωκεν ὑπὲρ αὐτῆς, never told to coerce wives), fathers are forbidden \
    provocation (μὴ παροργίζετε τὰ τέκνα ὑμῶν, 6:4), and masters are commanded reciprocal care \
    and explicit renunciation of intimidation (ἀνιέντες τὴν ἀπειλήν, 'giving up threats') before \
    an impartial heavenly Lord (προσωπολημψία οὐκ ἔστιν παρ᾽ αὐτῷ, 6:9; cf. Phlm 14-16)."
  secondTempleAndManuscriptEvidence :=
    "At Eph 5:22, the two earliest Alexandrian witnesses P46 (c. 200 CE) and Codex Vaticanus (B, \
    03) completely omit any verb, corroborated by Clement of Alexandria (Strom. 4.8.64), Origen \
    (via Jerome), and Jerome (Comm. Eph., expressly stating Greek codices lack the verb). Later \
    manuscripts smooth the abrupt ellipsis (especially useful for lectionaries beginning at v. 22): \
    Codex Sinaiticus (א, 01) and Codex Alexandrinus (A, 02) supply third-person imperative \
    ὑποτασσέσθωσαν ('let them submit'), while Codex Claromontanus (D, 06) and Byzantine witnesses \
    supply second-person ὑποτάσσεσθε. (The bound P46 and Sinaiticus/Vaticanus records sample Phil \
    2 and Mark 16; these readings come from those codices at Ephesians 5 and Galatians 3.) At \
    Gal 3:28, P46, א, A, Bᶜ, C, and NA28 attest masculine εἷς over neuter ἕν (B*, D*, 1739). \
    Against Aristotelian household manuals (Politics 1.1253b-1260b) addressing solely the \
    paterfamilias, Ephesians directly addresses wives, children, and enslaved persons as moral \
    subjects and bans threats."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.ECE013.R1"
        readingLabel := "Ephesians 5:22 contains an independent imperative verb in the earliest manuscripts (P46, B) detached from v. 21"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Both P46 and B (followed by NA28, Clement, and Jerome) omit any verb in 5:22, binding \
          the clause syntactically to mutual ὑποτασσόμενοι ἀλλήλοις in 5:21; explicit imperatives \
          in א, A, and D are secondary scribal smoothings." }
    , { readingId? := some "R.PHIL.ECE013.R2"
        readingLabel := "Ephesians 5:21-6:9 authorizes husbands, fathers, or masters to use threats or coercive control to enforce submission"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Husbands are commanded Christ-like self-giving (5:25), fathers are barred from \
          provoking children (μὴ παροργίζετε, 6:4), and masters are explicitly ordered to abandon \
          threats (ἀνιέντες τὴν ἀπειλήν, 6:9) under an impartial Lord." }
    , { readingId? := some "R.ER.GAL3.EQUAL_COVENANT_STANDING"
        readingLabel := "Galatians 3:28 abolishes ethnic, class, and sex-based status hierarchies in Christ"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in triple οὐκ ἔνι, the Gen 1:27 echo ἄρσεν καὶ θῆλυ, and masculine \
          corporate unity πάντες ... εἷς ἐστε ἐν Χριστῷ Ἰησοῦ." }
    , { readingId? := some "R.ER.GAL3.SOTERIOLOGICAL_ROLE_DISTINCTION"
        readingLabel := "Equal baptismal heirship before God coexists with differentiated household or ecclesial roles"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Sustained by the immediate baptismal and Abrahamic-heirship frame (3:26-29), which \
          establishes equal covenant standing without specifying every functional distinction." }
    , { readingId? := some "R.ER.EPH5.RECIPROCAL_SUBVERSION"
        readingLabel := "Mutual reverence subverts ancient patriarchal domination and renounces coercive threats"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in P46/B's verbless dependence of 5:22 on ὑποτασσόμενοι ἀλλήλοις, \
          cruciform love (5:25), non-provocation (6:4), and renouncing threats (6:9)." }
    , { readingId? := some "R.ER.EPH5.ORDERED_ASYMMETRY"
        readingLabel := "Ordered asymmetric household pairings strictly bounded by sacrificial love and heavenly accountability"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Supported by directional household pairings and the headship analogy in 5:23-24 while \
          strictly barring harshness, intimidation, or partiality." }
    ]
  frictionResolutionSummary :=
    "Earliest manuscript syntax (P46, B) links Eph 5:22 directly to mutual ὑποτασσόμενοι ἀλλήλοις \
    and Eph 6:9 explicitly bans threats (ἀνιέντες τὴν ἀπειλήν), ruling out coercive domination \
    while leaving egalitarian versus sacrificially bounded asymmetric household roles open. The \
    formal duress theorem proves that coercion (threat, reprisal, or exploited control) affecting \
    even one party voids any binding agreement regardless of outward assent."
  formalWitnessTheorem := `DDF.LawAndEthics.ContractConsentCoercionAndDuress.duress_voids_agreement

private def nonDomineeringEldersAndDiscipline : PhilologicalDossier where
  dossierId := "PHIL.ECE.014"
  hingeOrDomain := "Collegiate non-domineering leadership and anti-coverup communal accountability"
  title := "Fellow-elder non-domination (1 Peter 5:1-4) and anti-coverup communal discipline (1 Corinthians 5:1-13)"
  sourceIds :=
    [ "SRC.NT.CR.1PET.5.1-4"
    , "SRC.NT.1COR.5.1-13"
    , "SRC.NT.SYN.MARK.10.42-44"
    , "SRC.NT.CR.HEB.13.17"
    , "SRC.HIS.P46"
    ]
  language := .greek
  originalPhrase :=
    "ὁ συμπρεσβύτερος ... ποιμάνατε τὸ ἐν ὑμῖν ποίμνιον τοῦ θεοῦ [ἐπισκοποῦντες] μὴ ἀναγκαστῶς ἀλλὰ ἑκουσίως ... μηδ᾽ ὡς κατακυριεύοντες τῶν κλήρων ἀλλὰ τύποι γινόμενοι / οὐχὶ μᾶλλον ἐπενθήσατε ... ἐκκαθάρατε τὴν παλαιὰν ζύμην ... ἐξάρατε τὸν πονηρὸν ἐξ ὑμῶν αὐτῶν"
  transliteration :=
    "ho sympresbyteros ... poimanate to en hymin poimnion tou theou [episkopountes] mē anankastōs alla hekousiōs ... mēd' hōs katakyrieuontes tōn klērōn alla typoi ginomenoi / ouchi mallon epenthēsate ... ekkatharate tēn palaian zymēn ... exarate ton ponēron ex hymōn autōn"
  morphologicalAndSyntacticAnalysis :=
    "In 1 Pet 5:1 the author addresses elders (πρεσβυτέρους) not by autocratic title but as \
    ὁ συμπρεσβύτερος (NT hapax, 'fellow-elder / co-presbyter'), using collegial appeal (παρακαλῶ). \
    Verse 2 commands ποιμάνατε (aorist imperative 2pl) 'God's flock among you' (marking divine \
    ownership) under three sharp μή ... ἀλλά antitheses: (1) μὴ ἀναγκαστῶς ἀλλὰ ἑκουσίως κατὰ \
    θεόν (not under compulsion, willingly), (2) μηδὲ αἰσχροκερδῶς ἀλλὰ προθύμως (not for \
    shameful financial gain, NT hapax, eagerly), and (3) μηδ᾽ ὡς κατακυριεύοντες τῶν κλήρων ἀλλὰ \
    τύποι γινόμενοι τοῦ ποιμνίου (not lording it over those allotted to your charge, becoming \
    visible patterns). Intensive compound κατακυριεύω ('domineer/lord it over') echoes Jesus's \
    exact repudiation of Gentile domination in Mark 10:42 (κατακυριεύουσιν αὐτῶν). Notably, \
    τῶν κλήρων (genitive plural of κλῆρος, 'allotted heritages', cf. LXX Deut 9:29) designates \
    the congregation, not a ruling clerical caste. Pairing 1 Pet 5 with 1 Cor 5:1-13 clarifies \
    that anti-domination never excuses coverup: Paul rebukes boastful complacency (πεφυσιωμένοι \
    ἐστέ, 'puffed up'; οὐχὶ μᾶλλον ἐπενθήσατε, 'did you not rather mourn?') over grave sexual \
    wrongdoing illegal even under Roman law (Gaius Inst. 1.63), warns of spreading corruption \
    (μικρὰ ζύμη), distinguishes insiders (τοὺς ἔσω) from outsiders, and closes with LXX Deut \
    17:7's decisive expulsion imperative ἐξάρατε τὸν πονηρὸν ἐξ ὑμῶν αὐτῶν."
  secondTempleAndManuscriptEvidence :=
    "At 1 Pet 5:2 NA28 brackets ἐπισκοποῦντες ('exercising oversight'): it is included by P72 \
    (third-fourth c.), א², A, and the Majority Text, while omitted by א*, B, 33, and Sahidic \
    Coptic. Likewise κατὰ θεόν is included by P72, א, A, and NA28, while omitted by B. The three \
    ethical antitheses, including μηδ᾽ ὡς κατακυριεύοντες τῶν κλήρων, are unanimously attested \
    across P72, א, B, A, and the full tradition. At 1 Cor 5:13, P46, א, B, A, C, and D* attest \
    asyndetic ἐξάρατε (whereas Byzantine witnesses prefix καί), and unaccented uncials permit \
    present κρίνει or future κρινεῖ for God's judgment of outsiders without altering the command \
    to remove the offender. Heb 13:17 (πείθεσθε ... ὡς λόγον ἀποδώσοντες) similarly links \
    persuasive leadership to explicit accountability."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.ECE014.R1"
        readingLabel := "1 Peter 5:2-3 authorizes autocratic, coercive, or profit-driven control by elders over congregations"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "All three unanimous antitheses (μὴ ἀναγκαστῶς, μηδὲ αἰσχροκερδῶς, μηδ᾽ ὡς \
          κατακυριεύοντες τῶν κλήρων), the collegial self-title ὁ συμπρεσβύτερος, and Mark 10:42 \
          directly forbid domineering or exploitative rule." }
    , { readingId? := some "R.PHIL.ECE014.R2"
        readingLabel := "1 Corinthians 5:1-13 permits institutional coverup or tolerating unrepentant grave abuse inside the church"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Paul explicitly indicts complacency (πεφυσιωμένοι, οὐ καλὸν τὸ καύχημα ὑμῶν), warns \
          that unchecked abuse leavens the whole body, and commands decisive cleansing and \
          removal (ἐκκαθάρατε, ἐξάρατε)." }
    , { readingId? := some "R.CR.1PET5.NON_DOMINEERING_ACCOUNTABLE_ELDERS"
        readingLabel := "Anti-domination governance charter replacing coercive mastery with collegiate example under the Chief Shepherd"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly anchored in ὁ συμπρεσβύτερος, μηδ᾽ ὡς κατακυριεύοντες, τύποι γινόμενοι, and \
          accountability to τοῦ ἀρχιποίμενος (5:4)." }
    , { readingId? := some "R.CR.1PET5.BENEVOLENT_HIERARCHY_ETHOS"
        readingLabel := "Structured institutional oversight exercised willingly, humbly, and without coercion or greed"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Sustained by ποιμάνατε, widely attested ἐπισκοποῦντες (P72, A), τῶν κλήρων, and \
          Heb 13:17, provided every exercise of authority stays strictly non-domineering and \
          accountable." }
    , { readingId? := some "R.ER.1COR5.ANTI_COVERUP_EXCLUSION"
        readingLabel := "Public communal accountability requiring decisive removal of unrepentant grave abuse inside the assembly"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly supported by the imperatives ἐκκαθάρατε (v. 7) and ἐξάρατε (v. 13) and \
          insider responsibility (οὐχὶ τοὺς ἔσω ὑμεῖς κρίνετε, v. 12)." }
    , { readingId? := some "R.SYN.MARK.10.42-44.SERVICE"
        readingLabel := "Jesus contrasts Gentile domination (katakyrieuousin) directly with leadership defined as service to all"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Employs the exact verb κατακυριεύω forbidden in 1 Pet 5:3, rooting the Petrine \
          prohibition in Jesus's anti-domination teaching." }
    ]
  frictionResolutionSummary :=
    "1 Peter 5:1-4 forbids coercive or profit-seeking mastery while 1 Corinthians 5:1-13 forbids \
    complacent coverup of grave abuse inside the community. The formal structural-capture theorem \
    proves that an institutional charter breaks capture if and only if all four safeguards hold \
    jointly (preserved primary records, retaliation-protected filing, non-suppressible review, \
    and civil dispatch)."
  formalWitnessTheorem :=
    `DDF.CorruptionAndFormation.InstitutionalSinAndStructuralCapture.breaksCapture_iff_four_safeguards

private def scripturalBreathAndDivineParticipation : PhilologicalDossier where
  dossierId := "PHIL.ECE.015"
  hingeOrDomain := "Scriptural inspiration vs. hermeneutical force, and participatory renewal vs. absorption"
  title := "God-breathed Scripture (2 Timothy 3:14-17) and sharing in divine nature (2 Peter 1:3-8)"
  sourceIds :=
    [ "SRC.NT.PAUL.2TIM.3.14-17"
    , "SRC.NT.CR.2PET.1.3-8"
    , "SRC.NT.CR.2PET.1.16-21"
    , "SRC.HIS.ATHANASIUS.DEINC"
    ]
  language := .greek
  originalPhrase :=
    "πᾶσα γραφὴ θεόπνευστος καὶ ὠφέλιμος πρὸς διδασκαλίαν ... πρὸς πᾶν ἔργον ἀγαθὸν ἐξηρτισμένος / ἵνα διὰ τούτων γένησθε θείας κοινωνοὶ φύσεως ἀποφυγόντες τῆς ἐν τῷ κόσμῳ ἐν ἐπιθυμίᾳ φθορᾶς"
  transliteration :=
    "pasa graphē theopneustos kai ōphelimos pros didaskalian ... pros pan ergon agathon exērtismenos / hina dia toutōn genēsthe theias koinōnoi physeōs apophygontes tēs en tōi kosmōi en epithymiai phthoras"
  morphologicalAndSyntacticAnalysis :=
    "In 2 Tim 3:16 the verbless clause πᾶσα γραφὴ θεόπνευστος καὶ ὠφέλιμος places anarthrous \
    πᾶσα γραφή ('every scripture' or 'all Scripture', resuming ἱερὰ γράμματα in v. 15) before two \
    nominative feminine singular adjectives joined by καί: θεόπνευστος (NT hapax, 'God-breathed') \
    and ὠφέλιμος ('useful/profitable'). Because no copula ἐστίν is expressed, Greek syntax \
    supports both (a) a predicative parse coordinating both adjectives across καί ('every \
    Scripture is God-breathed and profitable', cf. 1 Tim 4:4 πᾶν κτίσμα θεοῦ καλὸν καὶ οὐδὲν \
    ἀπόβλητον) and (b) an attributive parse taking καί adverbially ('every God-breathed scripture \
    is also profitable'). Under either parse, vv. 16-17 define Scripture's functional end \
    (equipping fully, ἐξηρτισμένος, for every good work) without specifying mechanical verbal \
    dictation or collapsing distinct biblical genres and covenantal jurisdictions. In 2 Pet 1:4 \
    the purpose clause ἵνα ... γένησθε θείας κοινωνοὶ φύσεως pairs aorist middle subjunctive \
    γένησθε ('may become') with plural noun κοινωνοί ('sharers/partners/participants', governing \
    genitive 'divine nature') and aorist participle ἀποφυγόντες ('having escaped corruption in \
    the world through disordered desire', φθορᾶς). Lexically, κοινωνός denotes partnership or \
    shared fellowship (Luke 5:10; 1 Cor 10:18; 1 Pet 5:1) preserving distinct subjects, never \
    pantheistic ontological absorption; vv. 5-8 immediately operationalize participation through \
    cumulative ethical virtues supplied via imperative ἐπιχορηγήσατε."
  secondTempleAndManuscriptEvidence :=
    "At 2 Tim 3:16 neither P46 nor Codex Vaticanus (B, lacunose after Heb 9:14) preserves 2 \
    Timothy; Codex Sinaiticus (א, 01), Codex Alexandrinus (A, 02), Codex Ephraemi (C, 04), and \
    Codex Claromontanus (D, 06) all unanimously include καί between θεόπνευστος and ὠφέλιμος \
    (some Old Latin witnesses and Syriac Peshitta omit a conjunction, facilitating the attributive \
    parse; Origen De Princ. 4.1.6 and Hom. Josh. 20.2 cites the clause to anchor divinely \
    breathed Scripture). Outside the NT, Hellenistic Jewish Greek attests θεόπνευστος in \
    Pseudo-Phocylides 129 and Sibylline Oracles 5.308,406. At 2 Pet 1:4, P72, א, B, A, and C \
    attest θείας κοινωνοὶ φύσεως. 01 reads τὰ τίμια ἡμῖν καὶ μέγιστα. In 03 and P72 τίμια precedes μέγιστα (P72: τίμια καὶ μέγιστα ἐπαγγέλματα ὑμῖν). The order in 04 and TR is τὰ μέγιστα ἡμῖν καὶ τίμια, and 02 has τὰ μέγιστα καὶ τίμια ὑμῖν. Hellenistic Jewish writers \
    (Philo De decalogo 104; Josephus Contra Apionem 1.232) use θεία φύσις for divine \
    incorruptibility and moral perfection; Athanasius (De Incarnatione 54.3, Αὐτὸς γὰρ \
    ἐνηνθρώπησεν, ἵνα ἡμεῖς θεοποιηθῶμεν) develops participatory deification strictly inside \
    the Creator-creature distinction."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.ECE015.R1"
        readingLabel := "2 Timothy 3:16's θεόπνευστος dictates a mechanical verbal-dictation theory or makes every statute a timeless civil blueprint"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "θεόπνευστος predicates divine origination/breathing without specifying a dictation \
          mechanism, and vv. 16-17 state formative equipment for good works without flattening \
          distinct covenantal jurisdictions or literary genres." }
    , { readingId? := some "R.PHIL.ECE015.R2"
        readingLabel := "2 Peter 1:4's θείας κοινωνοὶ φύσεως teaches pantheistic ontological absorption dissolving personal creaturely identity"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "κοινωνοί lexically denotes partners/sharers who remain distinct subjects, syntactically \
          linked to escaping mortal/moral φθορά and practicing cumulative personal virtues in vv. \
          5-8 (ἐπιχορηγήσατε)." }
    , { readingId? := some "R.PAUL.2TIM.3.14-17.PREDICATIVE_INSPIRATION"
        readingLabel := "Every Scripture is God-breathed and profitable for teaching, reproof, correction, and training"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Strongly supported by standard Greek coordination of two predicate adjectives across \
          καί (compare 1 Tim 4:4) and unanimous early Greek manuscript attestation of καί." }
    , { readingId? := some "R.PAUL.2TIM.3.14-17.ATTRIBUTIVE_INSPIRATION"
        readingLabel := "Every God-breathed scripture is also profitable for formative equipping"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Syntactically viable in a verbless clause construing θεόπνευστος attributively and καί \
          adverbially ('also'), echoed in parts of the Old Latin and Peshitta traditions." }
    , { readingId? := some "R.CR.2PET1.PARTICIPATORY_THEOSIS_ETHICS"
        readingLabel := "Moral and eschatological participation in God's incorruptible life without collapsing Creator-creature distinction"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by θείας κοινωνοὶ φύσεως, escape from φθορά, cumulative virtue \
          cultivation (vv. 5-8), and patristic reception in Athanasius (De Inc. 54.3)." }
    , { readingId? := some "R.CR.2PET1.ETHICAL_IMMORTALITY_IDIOM"
        readingLabel := "Hellenistic Jewish idiom denoting moral likeness to God and deliverance from mortal decay"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Well-attested in Philo and Josephus and closely aligned with the ethical sequence \
          leading from escaping ἐπιθυμία/φθορά to cultivating ἀρετή and γνῶσις." }
    ]
  frictionResolutionSummary :=
    "Both predicative and attributive parses of 2 Tim 3:16 remain grammatically admissible \
    without collapsing covenantal jurisdiction, and 2 Pet 1:4's κοινωνοί rules out pantheistic \
    absorption while grounding participatory incorruptibility and virtue formation. The formal \
    canon theorem constructs an inspired passage that genuinely regulates conduct under an \
    original Israelite jurisdiction while refuting universal inferences that every inspired text \
    is a continuing moral command or a timeless civil blueprint."
  formalWitnessTheorem := `DDF.CovenantAndCanon.inspiration_does_not_determine_force

private def unjustDecreesScribalFalsehoodAndCorruptLeadership : PhilologicalDossier where
  dossierId := "PHIL.ECE.016"
  hingeOrDomain := "Institutional accountability, codified statutory injustice, and scribal/temple corruption"
  title := "Decrees of iniquity (Isaiah 10:1-4), the lying pen of scribes (Jeremiah 8:8-9), and bribed leadership (Micah 3:1-12)"
  sourceIds :=
    [ "SRC.SE4.ISA.10.1-4"
    , "SRC.SE4.JER.8.8-9"
    , "SRC.SE5.MIC.3.1-12"
    ]
  language := .hebrew
  originalPhrase :=
    "הוֹי הַחֹקְקִים חִקְקֵי־אָוֶן וּמְכַתְּבִים עָמָל כִּתֵּבוּ / אָכֵן הִנֵּה לַשֶּׁקֶר עָשָׂה עֵט שֶׁקֶר סֹפְרִים / רָאשֶׁיהָ בְּשֹׁחַד יִשְׁפֹּטוּ וְכֹהֲנֶיהָ בִּמְחִיר יוֹרוּ וּנְבִיאֶיהָ בְּכֶסֶף יִקְסֹמוּ ... צִיּוֹן שָׂדֶה תֵחָרֵשׁ"
  transliteration :=
    "hôy haḥōqəqîm ḥiqəqê-ʾāwen ûməkatəbîm ʿāmāl kittēbû / ʾākēn hinnēh laššeqer ʿāśâ ʿēṭ šeqer sōpərîm / rāʾšeyhā bəšōḥad yišpōṭû wəkōhăneyhā bimḥîr yôrû ûnəbîʾeyhā bəkesep yiqsōmû ... ṣiyyôn śādeh tēḥārēš"
  morphologicalAndSyntacticAnalysis :=
    "In Isa 10:1-2 the interjection הוֹי introduces articular Qal active participle הַחֹקְקִים \
    governing the cognate construct phrase חִקְקֵי־אָוֶן ('enactors of decrees of iniquity'), \
    paralleled by Piel participle and perfect מְכַתְּבִים עָמָל כִּתֵּבוּ ('writers who keep \
    inscribing trouble'). Coordinated purpose infinitives לְהַטּוֹת מִדִּין דַּלִּים וְלִגְזֹל מִשְׁפַּט \
    עֲנִיֵּי עַמִּי ('to turn the needy aside from judgment and rob the right of the poor') place \
    formal written legislation directly under the verb גזל ('plunder/rob') ahead of יוֹם פְּקֻדָּה \
    ('the day of reckoning', v. 3). In Jer 8:8-9 the sages' boast וְתוֹרַת יְהוָה אִתָּנוּ ('and \
    YHWH's Torah is with us') meets the sharply elliptical clause אָכֵן הִנֵּה לַשֶּׁקֶר עָשָׂה \
    עֵט שֶׁקֶר סֹפְרִים. Because Qal perfect עָשָׂה has no overt direct object, Hebrew syntax \
    admits either supplying תּוֹרַת יְהוָה as implicit object ('the lying stylus of scribes has \
    made it into a lie') or parsing עָשָׂה intransitively ('has acted/worked for falsehood'), \
    contrasted in v. 9 with rejecting דְבַר־יְהוָה. In Mic 3:11-12 three parallel imperfect \
    clauses indict every civic and cultic office: judges adjudicate בְּשֹׁחַד ('for a bribe'), \
    priests instruct בִּמְחִיר ('for a fee'), and prophets divine בְּכֶסֶף ('for silver', using \
    pejorative קָסַם, 'practice divination'), while leaning on YHWH (הֲלוֹא יְהוָה בְּקִרְבֵּנוּ). \
    Inferential לָכֵן בִּגְלַלְכֶם ('therefore on your account') announces Niphal תֵחָרֵשׁ: Zion \
    shall be plowed as a field."
  secondTempleAndManuscriptEvidence :=
    "For Isa 10:1-4, Codex Leningradensis (MT) and 1QIsaᵃ agree closely across the woe against \
    decree-writers, and Old Greek LXX renders הַחֹקְקִים as οἱ γράφοντες πονηρίαν ('those who \
    write wickedness'), keeping written legislation in focus. For Jer 8:8-9, MT preserves the \
    objectless clause with double שֶׁקֶר, whereas Old Greek LXX renders εἰς μάτην ἐγενήθη σχοῖνος \
    ψευδὴς γραμματεῦσιν ('in vain has the false stylus become for the scribes'), parsing the \
    verb intransitively without making תּוֹרָה the falsified direct object. For Mic 3:1-12, Codex \
    Leningradensis (noting Ketiv רָע / Qere רָעָה in 3:2), the Wadi Murabbaʿat Minor Prophets \
    scroll (MurXII, preserving portions of Micah 3 in agreement with MT), and Old Greek LXX all \
    preserve both the flaying/meat-pot indictment (3:2-3) and the closing verdict of Zion plowed \
    as a field (3:12), which Jeremiah 26:18-19 quotes verbatim as a recognized precedent."
  readingVerdicts :=
    [ { readingId? := some "R.SE4.ISA10.CODIFIED_STATUTORY_INJUSTICE"
        readingLabel := "Written decrees and official statutes can themselves be condemned as robbery of the poor"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by הַחֹקְקִים חִקְקֵי־אָוֶן, Piel מְכַתְּבִים עָמָל כִּתֵּבוּ, and the \
          purpose infinitives לְהַטּוֹת and וְלִגְזֹל naming widows, orphans, and the poor across \
          MT, 1QIsaᵃ, and LXX." }
    , { readingId? := some "R.SE4.JER8.TEXTUAL_FALSIFICATION_SCRIBAL_POLEMIC"
        readingLabel := "Saying 'the lying pen of the scribes has made it into a lie' indicts written scribal activity itself as vulnerable to falsification"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Syntactically admissible in elliptical MT Hebrew by supplying תּוֹרַת יְהוָה from v. 8a \
          as the unexpressed object of עָשָׂה, yet linguistically constrained because no overt \
          object stands in the clause and Old Greek LXX parses the verb intransitively (εἰς μάτην \
          ἐγενήθη) rather than asserting alteration of the written Torah text itself." }
    , { readingId? := some "R.SE5.MIC3.INSTITUTIONAL_CORRUPTION_DEMOLISHES_IMMUNITY"
        readingLabel := "Bribed judges, fee-charging priests, and paid prophets cannot rely on YHWH's presence in Zion for protection"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly tracks the triple commercial corruption clauses (בְּשֹׁחַד, בִּמְחִיר, בְּכֶסֶף) \
          paired with the quoted immunity slogan הֲלוֹא יְהוָה בְּקִרְבֵּנוּ and the direct causal \
          verdict צִיּוֹן שָׂדֶה תֵחָרֵשׁ across MT, MurXII, LXX, and Jer 26:18." }
    ]
  frictionResolutionSummary :=
    "Isaiah 10 and Micah 3 unambiguously dismantle appeals to statutory legality or sacred office \
    when officials monetize courts, priesthood, and prophecy against the poor, while Jeremiah \
    8:8-9's elliptical syntax leaves open whether scribal falsehood distorts written transmission \
    or deceptive legal interpretation. The formal accountability theorem proves that whenever an \
    entrusted institution controls budget, evidence, or retaliation channels, it collapses into \
    self-policing and loses independent accountability."
  formalWitnessTheorem :=
    `DDF.Reality.InstitutionsPowerAndAccountability.EntrustedInstitution.control_collapses_accountability

private def landMonopolyWarAtrocitiesAndVulnerableProtection : PhilologicalDossier where
  dossierId := "PHIL.ECE.017"
  hingeOrDomain := "Prophetic social ethics, universal humanitarian law, election accountability, and non-derogable protection of the weak"
  title := "Land monopoly and moral inversion (Isaiah 5:8-23), universal transgression (Amos 1-3), and justice over fasting (Zechariah 7:8-14)"
  sourceIds :=
    [ "SRC.SE4.ISA.5.8-23"
    , "SRC.SE5.AMOS.1.3-2.8"
    , "SRC.SE5.AMOS.3.1-8"
    , "SRC.SE5.ZECH.7.8-14"
    ]
  language := .hebrew
  originalPhrase :=
    "הוֹי מַגִּיעֵי בַיִת בְּבַיִת ... הוֹי הָאֹמְרִים לָרַע טוֹב וְלַטּוֹב רָע / עַל־שְׁלֹשָׁה פִּשְׁעֵי דַמֶּשֶׂק ... רַק אֶתְכֶם יָדַעְתִּי ... עַל־כֵּן אֶפְקֹד עֲלֵיכֶם / מִשְׁפַּט אֱמֶת שְׁפֹטוּ ... וְאַלְמָנָה וְיָתוֹם גֵּר וְעָנִי אַל־תַּעֲשֹׁקוּ"
  transliteration :=
    "hôy maggîʿê bayit bəbayit ... hôy hāʾōmərîm lāraʿ ṭôb wəlaṭṭôb rāʿ / ʿal-šəlōšâ pišʿê dammeśeq ... raq ʾetkem yādaʿtî ... ʿal-kēn ʾepqōd ʿălêkem / mišpaṭ ʾĕmet šəpōṭû ... wəʾalmānâ wəyātôm gēr wəʿānî ʾal-taʿăšōqû"
  morphologicalAndSyntacticAnalysis :=
    "In Isa 5:8-23 six consecutive הוֹי ('woe') sayings bind Hiphil construct participles of \
    property concentration (מַגִּיעֵי בַיִת בְּבַיִת, joining house to house and field to field \
    עַד אֶפֶס מָקוֹם, 'until there is no room left', v. 8), moral-semantic inversion (הָאֹמְרִים \
    לָרַע טוֹב וְלַטּוֹב רָע, v. 20), and bribed adjudication (מַצְדִּיקֵי רָשָׁע עֵקֶב שֹׁחַד, \
    Hiphil construct participle 'acquitting the guilty for a bribe' while removing the right of \
    the righteous, v. 23). In Amos 1:3-2:8 the graded numerical refrain עַל־שְׁלֹשָׁה פִּשְׁעֵי ... \
    וְעַל־אַרְבָּעָה applies the exact same legal-moral noun פֶּשַׁע ('transgression/crime') \
    equally to six foreign kingdoms' wartime atrocities (threshing Gilead, mass enslavement, \
    treaty breach, ripping open pregnant women, desecrating royal bones) and to Israel's sale of \
    צַדִּיק ('righteous') and אֶבְיוֹן ('needy') for silver and sandals alongside trampling the \
    poor (דַּלִּים, 2:6-7). Amos 3:2 immediately tightens this parity with restrictive particle \
    רַק and Qal perfect יָדַעְתִּי ('only you have I known of all the families of the earth') \
    linked via inferential עַל־כֵּן ('therefore') to Qal imperfect אֶפְקֹד ('I will call you to \
    account for all your iniquities'). In Zech 7:8-14, answering Bethel's ritual fast inquiry, \
    cognate Qal imperative מִשְׁפַּט אֱמֶת שְׁפֹטוּ ('judge true judgment') and the fourfold \
    prohibition אַל־תַּעֲשֹׁקוּ ('do not oppress') enumerate אַלְמָנָה (widow), יָתוֹם (orphan), \
    גֵּר (resident alien), and עָנִי (poor) as the summary of earlier prophecy, contrasting \
    moral listening with hearts made like flint (שָׁמִיר, v. 12)."
  secondTempleAndManuscriptEvidence :=
    "For Isa 5:8-23, Codex Leningradensis (MT) and 1QIsaᵃ agree throughout all six woes, \
    including the syntactic number shift from plural צַדִּיקִים to singular suffix מִמֶּנּוּ in v. \
    23, where Old Greek LXX harmonizes the noun to singular τοῦ δικαίου. For Amos 1:3-2:8, MT \
    2:7's participle הַשֹּׁאֲפִים engages homonymous roots שׁאף ('pant after' vs. 'trample upon'); \
    MurXII preserves portions of Amos 1-2 agreeing with MT, and LXX renders τὰ πατοῦντα \
    ('trampling') while preserving the entire eight-oracle sequence. For Amos 3:1-8, MT and LXX \
    (rendering אֶפְקֹד as ἐκδικήσω and רָעָה in 3:6b as κακία, 'calamity') preserve the exact \
    עַל־כֵּן consequence from election to accounting. For Zech 7:8-14, MT and LXX preserve all \
    four vulnerable classes (widow, orphan, proselyte, poor) in 7:10 while LXX paraphrases \
    'heart of שָׁמִיר' in 7:12 as καρδίαν ἀπειθῆ ('a disobedient heart')."
  readingVerdicts :=
    [ { readingId? := some "R.SE4.ISA5.ANTI_MONOPOLY_AND_MORAL_INVERSION"
        readingLabel := "Joining house to house, reversing good and evil, and taking bribes in court appear together in one series of woes"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly mirrors the six coordinated הוֹי sayings uniting property monopoly (v. 8), \
          moral inversion (v. 20), and bribed acquittal (v. 23) across MT, 1QIsaᵃ, and LXX." }
    , { readingId? := some "R.SE5.AMOS1.UNIVERSAL_HUMANITARIAN_LAW"
        readingLabel := "Neighboring nations are indicted for war atrocities under the same term applied to Israel"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in the eightfold refrain repeating פֶּשַׁע across Damascus, Gaza, \
          Tyre, Edom, Ammon, Moab, Judah, and Israel (2:6-7) in MT, MurXII, and LXX." }
    , { readingId? := some "R.SE5.AMOS3.ELECTION_HEIGHTENS_ACCOUNTABILITY"
        readingLabel := "Being uniquely known by YHWH is given as the reason Israel is called to account for its iniquities"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly follows the explicit inferential syntax linking רַק אֶתְכֶם יָדַעְתִּי through \
          עַל־כֵּן to אֶפְקֹד עֲלֵיכֶם אֵת כָּל־עֲוֺנֹתֵיכֶם in MT and LXX." }
    , { readingId? := some "R.SE5.ZECH7.VULNERABLE_PROTECTION_OVER_FASTING"
        readingLabel := "The answer to the fasting question summarizes earlier prophecy as true judgment, mercy, and not oppressing four vulnerable groups"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in מִשְׁפַּט אֱמֶת שְׁפֹטוּ, חֶסֶד וְרַחֲמִים, and the fourfold \
          prohibition naming widow, orphan, resident alien, and poor (7:9-10) in response to \
          Bethel's fasting question (7:3)." }
    ]
  frictionResolutionSummary :=
    "Across Isaiah 5, Amos 1-3, and Zechariah 7, prophetic grammar applies one shared moral \
    standard (פֶּשַׁע, מִשְׁפָּט) across nations and treats covenant election as heightening rather \
    than relaxing accountability for land dispossession, war brutality, and oppression of the \
    vulnerable. In the formal redress theorem, an aggregate societal gain can still leave a \
    wronged victim strictly below the non-derogable protection floor, confirming why prophetic \
    law bars sacrificing vulnerable individuals to wealth or collective privilege."
  formalWitnessTheorem :=
    `DDF.Reality.JusticeRedressAndFinality.aggregate_gain_can_leave_victim_below_floor

private def conditionalProphecyAccountabilityAndRestitution : PhilologicalDossier where
  dossierId := "PHIL.ECE.018"
  hingeOrDomain := "Conditional prophecy, responsive relenting, individual culpability, and concrete restitution"
  title := "The potter's conditional oracle (Jeremiah 18:1-12), ending sour-grapes guilt (Jeremiah 31:29-30), and restitution (Ezekiel 33:10-20)"
  sourceIds :=
    [ "SRC.SE4.JER.18.1-12"
    , "SRC.SE4.JER.31.29-30"
    , "SRC.SE4.EZEK.33.10-20"
    ]
  language := .hebrew
  originalPhrase :=
    "וְשָׁב הַגּוֹי הַהוּא מֵרָעָתוֹ ... וְנִחַמְתִּי עַל־הָרָעָה / לֹא־יֹאמְרוּ עוֹד אָבוֹת אָכְלוּ בֹסֶר ... כִּי אִם־אִישׁ בַּעֲוֺנוֹ יָמוּת / חַי־אָנִי ... אִם־אֶחְפֹּץ בְּמוֹת הָרָשָׁע ... שׁוּבוּ שׁוּבוּ ... חֲבֹל יָשִׁיב רָשָׁע גְּזֵלָה יְשַׁלֵּם"
  transliteration :=
    "wəšāb haggôy hahûʾ mērāʿātô ... wəniḥamtî ʿal-hārāʿâ / lōʾ-yōʾmərû ʿôd ʾābôt ʾākəlû bōser ... kî ʾim-ʾîš baʿăwōnô yāmût / ḥay-ʾānî ... ʾim-ʾeḥpōṣ bəmôt hārāšāʿ ... šûbû šûbû ... ḥăbōl yāšîb rāšāʿ gəzēlâ yəšallēm"
  morphologicalAndSyntacticAnalysis :=
    "In Jer 18:4 the potter (הַיּוֹצֵר) reworks a spoiled vessel (וְשָׁב וַיַּעֲשֵׂהוּ כְּלִי אַחֵר), \
    and vv. 7-10 explicitly decode that image through two symmetric conditional rules using \
    Qal perfect וְשָׁב ('if that nation turns from its evil') and Niphal perfect 1cs וְנִחַמְתִּי \
    ('I will relent' both of announced disaster upon repentance and of promised good upon \
    wrongdoing). Thus the potter image in Jeremiah 18 illustrates responsive moral conditionality \
    rather than arbitrary fatalism. In Jer 31:29-30 (MT 31:28-29), prefaced by future marker \
    בַּיָּמִים הָהֵם ('in those days'), the oracle terminates the exilic proverb about fathers \
    eating sour grapes (בֹסֶר) setting children's teeth on edge (תִּקְהֶינָה), replacing it with \
    adversative כִּי אִם־אִישׁ בַּעֲוֺנוֹ יָמוּת ('rather, each person shall die for his own \
    iniquity'). In Ezek 33:10-20, answering exilic despair ('how then can we live?'), YHWH uses \
    the strongest Hebrew oath syntax, חַי־אָנִי ... אִם־אֶחְפֹּץ בְּמוֹת הָרָשָׁע (where oath \
    particle אִם conveys emphatic negation: 'as I live, I have no delight in the death of the \
    wicked'), doubles the Qal imperative שׁוּבוּ שׁוּבוּ ('turn back, turn back!'), and in v. 15 \
    operationalizes repentance through material restitution: Hiphil imperfect חֲבֹל יָשִׁיב \
    ('restores a pledge') and Piel imperfect גְּזֵלָה יְשַׁלֵּם ('repays what was robbed'), \
    followed by infinitive absolute חָיוֹ יִחְיֶה ('shall surely live')."
  secondTempleAndManuscriptEvidence :=
    "For Jer 18:1-12, Codex Leningradensis (MT; noting בַּחֹמֶר in v. 4 vs. כַּחֹמֶר in some \
    medieval Hebrew manuscripts), fragmentary 4QJerᵃ (4Q70), and Old Greek LXX (rendering \
    וְנִחַמְתִּי as μετανοήσω in vv. 8 and 10) agree closely on the symmetric conditional clauses. \
    For Jer 31:29-30, English versification matches MT 31:28-29 (since MT 30:25 is English 31:1) \
    and LXX Jer 38:29-30, standing closely beside Ezek 18:2-4 and in canonical dialogue with \
    intergenerational-consequence texts such as Exod 20:5, Exod 34:7, and Lam 5:7. For Ezek \
    33:10-20, Codex Leningradensis and Old Greek LXX (ζῶ ἐγώ ... οὐ βούλομαι τὸν θάνατον τοῦ \
    ἀσεβοῦς) agree closely across both the sworn oath of v. 11 and the concrete restitution \
    list of v. 15, paralleling Ezek 18:23-32."
  readingVerdicts :=
    [ { readingId? := some "R.SE4.JER18.CONDITIONAL_PROPHECY_RESPONSIVE_RELENTING"
        readingLabel := "The potter reworking clay illustrates conditional prophecy in which both doom and promise depend on a nation's turning"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly anchored in the symmetric conditional syntax of vv. 7-10 linking וְשָׁב to \
          Niphal וְנִחַמְתִּי across MT, fragmentary 4QJerᵃ, and LXX (μετανοήσω)." }
    , { readingId? := some "R.SE4.JER31.INDIVIDUAL_MORAL_ACCOUNTABILITY_SHIFT"
        readingLabel := "Ending the sour-grapes proverb assigns lethal guilt to each person's own wrongdoing rather than to ancestors"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly reflects MT 31:28-29 and LXX 38:29-30 (כִּי אִם־אִישׁ בַּעֲוֺנוֹ יָמוּת), while \
          retaining the future restoration framing בַּיָּמִים הָהֵם." }
    , { readingId? := some "R.SE4.EZEK33.UNIVERSAL_SALVIFIC_DESIRE_AND_RESTITUTION"
        readingLabel := "YHWH's sworn denial of delight in the wicked's death, paired with returning pledges and stolen goods, invites genuine turning"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in the emphatic negative oath חַי־אָנִי ... אִם־אֶחְפֹּץ, doubled \
          imperative שׁוּבוּ שׁוּבוּ, and concrete restitution (חֲבֹל יָשִׁיב, גְּזֵלָה יְשַׁלֵּם) \
          in MT and LXX, noting that v. 11 addresses the exiles of בֵּית יִשְׂרָאֵל using general \
          indefinite רָשָׁע." }
    , { readingId? := none
        readingLabel := "Jeremiah 18:1-6's potter-and-clay metaphor teaches unconditional fatalism independent of moral turning"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Detaching v. 6's clay simile from the explicit divine commentary in vv. 7-10 strains \
          against Jeremiah's own immediate explanation, which binds both warning and promise to \
          human turning (וְשָׁב) and divine relenting (וְנִחַמְתִּי)." }
    ]
  frictionResolutionSummary :=
    "Jeremiah 18, Jeremiah 31, and Ezekiel 33 reject fatalistic inherited guilt and tie judgment \
    or restoration to personal turning evidenced by material restitution. The formal generational \
    transmission theorem separates inherited environmental vulnerability (which propagates down a \
    lineage) from personal moral guilt (which remains zero for every descendant who did not \
    commit a voluntary wrong)."
  formalWitnessTheorem :=
    `DDF.CorruptionAndFormation.GenerationalTraumaAndTransmission.vulnerability_without_inherited_guilt

private def persuasiveBetrothalAsymmetricMercyAndEnemyInclusion : PhilologicalDossier where
  dossierId := "PHIL.ECE.019"
  hingeOrDomain := "Restorative persuasion, asymmetric steadfast love over wrath, and former-enemy covenant inclusion"
  title := "Wilderness betrothal (Hosea 2:14-23), delight in chesed (Micah 7:18-20), and Egypt/Assyria blessed (Isaiah 19:23-25)"
  sourceIds :=
    [ "SRC.SE5.HOS.2.14-23"
    , "SRC.SE5.MIC.7.18-20"
    , "SRC.SE4.ISA.19.23-25"
    ]
  language := .hebrew
  originalPhrase :=
    "אָנֹכִי מְפַתֶּיהָ ... וְדִבַּרְתִּי עַל־לִבָּהּ ... וְאֵרַשְׂתִּיךְ לִי בְּצֶדֶק וּבְמִשְׁפָּט וּבְחֶסֶד וּבְרַחֲמִים / לֹא־הֶחֱזִיק לָעַד אַפּוֹ כִּי־חָפֵץ חֶסֶד הוּא / בָּרוּךְ עַמִּי מִצְרַיִם וּמַעֲשֵׂה יָדַי אַשּׁוּר וְנַחֲלָתִי יִשְׂרָאֵל"
  transliteration :=
    "ʾānōkî məpatteyhā ... wədibbartî ʿal-libbāh ... wəʾēraśtîk lî bəṣedeq ûbəmišpāṭ ûbəḥesed ûbəraḥămîm / lōʾ-heḥĕzîq lāʿad ʾappô kî-ḥāpēṣ ḥesed hûʾ / bārûk ʿammî miṣrayim ûmaʿăśēh yāday ʾaššûr wənaḥălātî yiśrāʾēl"
  morphologicalAndSyntacticAnalysis :=
    "In Hos 2:14-23 (MT 2:16-25) Piel participle מְפַתֶּיהָ (from פָּתָה, 'persuade/allure') \
    pairs with tender idiom וְדִבַּרְתִּי עַל־לִבָּהּ ('speak to her heart', cf. Gen 34:3; Isa 40:2), \
    replacing domination-title בַּעֲלִי ('my master/Baal') with relational אִישִׁי ('my husband', \
    MT 2:18), breaking bow and sword (MT 2:20), and repeating Piel sequential perfect וְאֵרַשְׂתִּיךְ \
    ('I will betroth you') three times with בְּ-phrases of צֶדֶק (righteousness), מִשְׁפָּט \
    (justice), חֶסֶד (steadfast love), and רַחֲמִים (compassion, MT 2:21-22), reversing the \
    judgment names of Hos 1. Honest contextual reading also notes that these restorative \
    lines immediately follow severe threats of stripping and restraint in MT 2:4-15. In Mic \
    7:18-20, opening with wordplay on the prophet's name (מִי־אֵל כָּמוֹךָ), Qal participles \
    נֹשֵׂא עָוֺן וְעֹבֵר עַל־פֶּשַׁע echo Exod 34:7, and Hiphil perfect לֹא־הֶחֱזִיק לָעַד אַפּוֹ \
    ('he does not retain his anger forever') is explained by verbal adjective כִּי־חָפֵץ חֶסֶד הוּא \
    ('for he delights in steadfast love'), casting sins into sea depths (7:19) to keep the oaths \
    to Jacob and Abraham (7:20). In Isa 19:23-25, five 'in that day' sayings culminate in a \
    highway (מְסִלָּה) joining Egypt and Assyria in shared worship and a startling threefold \
    appositional blessing: בָּרוּךְ עַמִּי מִצְרַיִם ('blessed is my people, Egypt'), וּמַעֲשֵׂה יָדַי \
    אַשּׁוּר ('and the work of my hands, Assyria'), וְנַחֲלָתִי יִשְׂרָאֵל ('and my inheritance, \
    Israel'), assigning Israel's signature covenant titles directly to former imperial oppressors."
  secondTempleAndManuscriptEvidence :=
    "For Hos 2:14-23 (MT 2:16-25), Codex Leningradensis and Old Greek LXX (rendering מְפַתֶּיהָ \
    as πλανῶ αὐτήν and וְאֵרַשְׂתִּיךְ as μνηστεύσομαί σε) preserve the betrothal sequence and \
    three-name reversal (later cited in Rom 9:25 and 1 Pet 2:10). For Mic 7:18-20, Codex \
    Leningradensis (preserving the pronoun shift from 1cp 'our iniquities' to 3mp כָּל־חַטֹּאותָם \
    in 7:19), MurXII (preserving fragments of Micah 7 matching MT), and LXX (smoothing 7:19 to \
    1cp πάσας τὰς ἁμαρτίας ἡμῶν) closely attest the hymn. For Isa 19:25, Codex Leningradensis \
    (MT) and pre-Christian 1QIsaᵃ agree verbatim on the bold Hebrew apposition naming Egypt \
    'my people' and Assyria 'work of my hands'; Old Greek LXX diverges sharply (εὐλογημένος ὁ \
    λαός μου ὁ ἐν Αἰγύπτῳ καὶ ὁ ἐν Ἀσσυρίοις καὶ ἡ κληρονομία μου Ἰσραήλ, 'my people who are \
    in Egypt and in Assyria'), reflecting a secondary Hellenistic-Jewish narrowing to diaspora \
    Israelites living inside those empires."
  readingVerdicts :=
    [ { readingId? := some "R.SE5.HOS2.RESTORATIVE_COVENANT_PERSUASION"
        readingLabel := "Wilderness speech and renewed betrothal replace mastery with justice, mercy, and peace"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in MT 2:16-25's מְפַתֶּיהָ, וְדִבַּרְתִּי עַל־לִבָּהּ, replacement \
          of בַּעֲלִי by אִישִׁי, disarmament of bow and sword, and threefold וְאֵרַשְׂתִּיךְ in \
          righteousness, justice, steadfast love, and compassion." }
    , { readingId? := some "R.SE5.MIC7.ASYMMETRIC_MERCY_OVER_WRATH"
        readingLabel := "God does not retain anger forever because he delights in steadfast love and casts away sins"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly translates לֹא־הֶחֱזִיק לָעַד אַפּוֹ כִּי־חָפֵץ חֶסֶד הוּא and וְתַשְׁלִיךְ \
          בִּמְצֻלוֹת יָם כָּל־חַטֹּאותָם, anchored in ancestral oaths across MT, MurXII, and LXX." }
    , { readingId? := some "R.SE4.ISA19.RADICAL_COVENANT_EXPANSION_ENEMIES"
        readingLabel := "MT extends Israel's own titles directly to former oppressors Egypt and Assyria alongside Israel"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Exact appositional grammar attested unanimously by both MT and pre-Christian 1QIsaᵃ \
          (בָּרוּךְ עַמִּי מִצְרַיִם וּמַעֲשֵׂה יָדַי אַשּׁוּר וְנַחֲלָתִי יִשְׂרָאֵל), standing as the \
          harder primary Hebrew reading over against LXX's diaspora-locative paraphrase." }
    , { readingId? := none
        readingLabel := "Old Greek LXX Isaiah 19:25 restricts 'my people' to Israelite diaspora communities living inside Egypt and Assyria"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Attested in Old Greek LXX (ὁ ἐν Αἰγύπτῳ καὶ ὁ ἐν Ἀσσυρίοις), yet text-critically \
          secondary against the unanimous pre-Christian Hebrew apposition in 1QIsaᵃ and MT, which \
          lacks any locative preposition בְּ before Egypt or Assyria." }
    , { readingId? := none
        readingLabel := "Hosea 2:14-23 depicts gentle persuasion in isolation from the coercive threats of MT 2:4-15"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "While MT 2:16-25 genuinely turns to heart-speech and betrothal in justice and mercy, \
          ignoring the immediately preceding threats of public stripping and hedging in MT 2:4-15 \
          omits the chapter's sharp internal literary tension." }
    ]
  frictionResolutionSummary :=
    "Hosea 2, Micah 7, and the primary Hebrew text of Isaiah 19:23-25 (MT and 1QIsaᵃ) anchor \
    covenant renewal in persuasive love, non-permanent wrath subordinate to חֶסֶד, and blessing \
    extended even to former enemy empires without revoking Israel's standing as נַחֲלָתִי. In the \
    formal covenant theorem, incorporating the nations preserves every existing promise owed to \
    Israel identically while extending shared covenant promises to the incorporated nations."
  formalWitnessTheorem :=
    `DDF.CovenantAndCanon.incorporation_preserves_every_israel_promise

private def ecologicalAndBodilyRestorationInIsaiahAndJoel : PhilologicalDossier where
  dossierId := "PHIL.ECE.020"
  hingeOrDomain := "Creation-wide ecological renewal, non-human reassurance, and embodied somatic healing"
  title := "Blossoming wilderness and healed bodies (Isaiah 35:1-10) alongside soil and animal restoration (Joel 2:18-27)"
  sourceIds :=
    [ "SRC.SE4.ISA.35.1-10"
    , "SRC.SE5.JOEL.2.18-27"
    ]
  language := .hebrew
  originalPhrase :=
    "יְשֻׂשׂוּם מִדְבָּר וְצִיָּה ... אָז תִּפָּקַחְנָה עֵינֵי עִוְרִים וְאָזְנֵי חֵרְשִׁים תִּפָּתַחְנָה ... וְדֶרֶךְ הַקֹּדֶשׁ יִקָּרֵא לָהּ / אַל־תִּירְאִי אֲדָמָה גִּילִי וּשְׂמָחִי ... אַל־תִּירְאוּ בַּהֲמוֹת שָׂדַי ... וְשִׁלַּמְתִּי לָכֶם אֶת־הַשָּׁנִים אֲשֶׁר אָכַל הָאַרְבֶּה"
  transliteration :=
    "yəśuśûm midbār wəṣiyyâ ... ʾāz tippāqaḥnâ ʿênê ʿiwrîm wəʾoznê ḥērəšîm tippātaḥnâ ... wəderek haqqōdeš yiqqārēʾ lāh / ʾal-tîrəʾî ʾădāmâ gîlî ûśəmāḥî ... ʾal-tîrəʾû bahămôt śāday ... wəšillamtî lākem ʾet-haššānîm ʾăšer ʾākal hāʾarbeh"
  morphologicalAndSyntacticAnalysis :=
    "Isaiah 35:1-10 weaves ecological, sensory-somatic, and communal return into one continuous \
    restoration poem. Verse 1 opens with verb יְשֻׂשׂוּם (carrying an unusual final mem assimilated \
    before initial mem of מִדְבָּר) celebrating the blossoming desert and Arabah. Verses 5-6 pair \
    Niphal 3fp imperfects תִּפָּקַחְנָה ('eyes of the blind shall be opened') and תִּפָּתַחְנָה \
    ('ears of the deaf shall be unstopped') with the leaping of the lame and singing of the \
    mute, linking bodily healing directly to desert springs (vv. 6-7). Verses 8-10 crown the \
    sequence with a built roadway, דֶּרֶךְ הַקֹּדֶשׁ ('the Way of Holiness'), on which Qal \
    passive construct פְּדוּיֵי יְהוָה ('the ransomed of YHWH') return to Zion in joy. Joel \
    2:18-27 pairs human renewal with explicit direct vocatives addressed to non-human creation: \
    feminine singular אַל־תִּירְאִי אֲדָמָה גִּילִי וּשְׂמָחִי ('do not fear, soil; rejoice and \
    be glad!', 2:21) and plural construct אַל־תִּירְאוּ בַּהֲמוֹת שָׂדַי ('do not fear, wild \
    animals of the field!', 2:22) before addressing the children of Zion (2:23). In 2:25 Piel \
    sequential perfect 1cs וְשִׁלַּמְתִּי ('I will repay / make whole') takes the concrete lost \
    harvest years devoured by locusts as direct object."
  secondTempleAndManuscriptEvidence :=
    "For Isa 35:1-10, Codex Leningradensis (MT) preserves the anomalous final mem on יְשֻׂשׂוּם \
    in v. 1 and matches Isa 51:11 nearly verbatim in v. 10; 1QIsaᵃ reads standard plural ישושו \
    in v. 1 and single מסלול in v. 8 while agreeing across the entire healing and highway poem. \
    Old Greek LXX Isa 35:5-6 supplies the exact Greek sensory-healing phrasing echoed in Matt \
    11:5 and Luke 7:22. For Joel 2:18-27, Codex Leningradensis (where wayyiqtol verbs in 2:18-19 \
    admit either narrative past or prophetic future construal), MurXII (preserving portions of \
    Joel 2:20 and 2:26-27 matching MT), and Old Greek LXX (preserving direct addresses to earth \
    γῆ and beasts κτήνη) confirm the three-part reassurance to soil, animals, and Zion."
  readingVerdicts :=
    [ { readingId? := some "R.SE4.ISA35.RESTORATIVE_ECOLOGICAL_AND_BODILY_RENEWAL"
        readingLabel := "Restoration combines a watered desert, healed sight and hearing, and a safe highway back to Zion"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly anchored in the coordinated ecological (vv. 1-2, 6-7), bodily-healing (vv. \
          5-6, Niphal תִּפָּקַחְנָה / תִּפָּתַחְנָה), and return-highway clauses (דֶּרֶךְ הַקֹּדֶשׁ, \
          פְּדוּיֵי יְהוָה, vv. 8-10) across MT, 1QIsaᵃ, and LXX." }
    , { readingId? := some "R.SE5.JOEL2.CREATION_WIDE_RESTORATION"
        readingLabel := "YHWH directly reassures soil and wild animals alongside Zion and promises to repay the locust-eaten years"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly tracks the explicit second-person prohibitions addressed to אֲדָמָה (2:21) \
          and בַּהֲמוֹת שָׂדַי (2:22) alongside Piel restitution וְשִׁלַּמְתִּי for the locust-eaten \
          years (2:25) across MT, MurXII, and LXX." }
    ]
  frictionResolutionSummary :=
    "Both Isaiah 35 and Joel 2 explicitly refuse to reduce restoration to disembodied escape, \
    addressing arable soil, wild animals, impaired human bodies, and devastated harvest years \
    directly as objects of repair. In the formal new-creation theorem, universal restoration \
    assigning each bearer a unique renewed counterpart holds if and only if the underlying \
    continuity passage is total across every bearer."
  formalWitnessTheorem :=
    `DDF.Theology.NewCreationResurrectionAndContinuity.universal_restoration_iff

private def canonicalProtestLamentInLamentationsAndHabakkuk : PhilologicalDossier where
  dossierId := "PHIL.ECE.021"
  hingeOrDomain := "Canonical protest lament, unsoftened innocent suffering, and complaint against divine silence"
  title := "Starving infants before YHWH (Lamentations 2:11-22) and crying violence against paralyzed law (Habakkuk 1:2-4)"
  sourceIds :=
    [ "SRC.SE4.LAM.2.11-22"
    , "SRC.SE5.HAB.1.2-4"
    ]
  language := .hebrew
  originalPhrase :=
    "בְּעָטֵף עוֹלֵל וְיוֹנֵק בִּרְחֹבוֹת קִרְיָה ... רְאֵה יְהוָה וְהַבִּיטָה לְמִי עוֹלַלְתָּ כֹּה ... הָרַגְתָּ בְּיוֹם אַפֶּךָ טָבַחְתָּ לֹא חָמָלְתָּ / עַד־אָנָה יְהוָה שִׁוַּעְתִּי וְלֹא תִשְׁמָע ... עַל־כֵּן תָּפוּג תּוֹרָה ... יֵצֵא מִשְׁפָּט מְעֻקָּל"
  transliteration :=
    "baʿăṭōp ʿôlēl wəyônēq birḥōbôt qiryâ ... rəʾēh YHWH wəhabbîṭâ ləmî ʿôlaltā kōh ... hāragtā bəyôm ʾappekā ṭābaḥtā lōʾ ḥāmāltā / ʿad-ʾānâ YHWH šiwwaʿtî wəlōʾ tišmāʿ ... ʿal-kēn tāpûg tôrâ ... yēṣēʾ mišpāṭ məʿuqqāl"
  morphologicalAndSyntacticAnalysis :=
    "Lamentations 2:11-22 preserves an unsoftened eyewitness protest inside an alphabetic acrostic \
    after Jerusalem's 586 BCE fall. Verse 11 pairs Qal infinitive construct בְּעָטֵף ('in the \
    fainting of') with עוֹלֵל וְיוֹנֵק ('young child and nursing infant') in the city squares. \
    Verse 20 turns directly on God with paired imperatives רְאֵה יְהוָה וְהַבִּיטָה ('Look, YHWH, \
    and gaze intently!') governing interrogative לְמִי עוֹלַלְתָּ כֹּה (Poel perfect 2ms of עָלַל, \
    'to whom have you dealt so harshly?'), confronting YHWH with famine cannibalism of children \
    cared for in mothers' arms (עֹלְלֵי טִפֻּחִים) and blunt asyndetic Qal perfects in v. 21: \
    הָרַגְתָּ ... טָבַחְתָּ לֹא חָמָלְתָּ ('you killed, you slaughtered, you did not spare'). \
    Habakkuk 1:2-4 likewise opens the prophetic book not by rebuking the people but by confronting \
    YHWH directly: temporal interrogative עַד־אָנָה ('how long?') with Piel perfect שִׁוַּעְתִּי \
    ('I have cried for help') and negated Qal imperfect וְלֹא תִשְׁמָע ('and you do not hear'), \
    followed by shouting חָמָס ('violence') without deliverance (וְלֹא תוֹשִׁיעַ). Verse 4 traces \
    the resulting institutional collapse with Qal imperfect 3fs תָּפוּג תּוֹרָה ('Torah grows \
    numb/paralyzed') and hapax legomenon Pual participle מְעֻקָּל modifying מִשְׁפָּט ('justice \
    goes forth twisted/perverted')."
  secondTempleAndManuscriptEvidence :=
    "For Lam 2:11-22, Codex Leningradensis (MT) preserves the pe-ayin acrostic order (v. 16 pe, \
    v. 17 ayin) and direct second-person accusation of vv. 20-21 (echoing the siege horror of \
    Deut 28:53-57); Old Greek LXX translates v. 21 directly (ἔσφαξας, οὐκ ἐφείσω, 'you \
    slaughtered, you did not spare') without theological softening. For Hab 1:2-4, Codex \
    Leningradensis (MT), the Qumran Pesher Habakkuk (1QpHab, col. I, preserving fragments of \
    Hab 1:2-4 agreeing with MT), and Old Greek LXX (rendering תָּפוּג תּוֹרָה as διεσκέδασται \
    νόμος, 'law has been scattered/broken', and מִשְׁפָּט מְעֻקָּל as κρίμα διεστραμμένον, \
    'perverted judgment') all transmit the prophet's unrebuked opening complaint intact."
  readingVerdicts :=
    [ { readingId? := some "R.SE4.LAM2.CANONICAL_PROTEST_FOR_INNOCENT_CHILDREN"
        readingLabel := "The lament compels YHWH to look directly at starving infants and mothers in the streets without smoothing over the suffering"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in the paired imperatives רְאֵה יְהוָה וְהַבִּיטָה, Poel עוֹלַלְתָּ, \
          naming of עוֹלֵל וְיוֹנֵק and עֹלְלֵי טִפֻּחִים, and blunt direct-address perfects \
          הָרַגְתָּ ... טָבַחְתָּ לֹא חָמָלְתָּ in both MT and LXX." }
    , { readingId? := some "R.SE5.HAB1.FAITHFUL_PROTEST_AGAINST_SILENCE"
        readingLabel := "The prophet directly protests YHWH's silence when violence makes law slack and twists justice"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly tracks עַד־אָנָה יְהוָה שִׁוַּעְתִּי וְלֹא תִשְׁמָע, the cry חָמָס, Qal \
          תָּפוּג תּוֹרָה, and hapax Pual מִשְׁפָּט מְעֻקָּל across MT, 1QpHab, and LXX, followed \
          in 1:5-11 by divine answer rather than reprimand." }
    ]
  frictionResolutionSummary :=
    "Lamentations 2 and Habakkuk 1 establish that canonical Hebrew piety treats honest protest \
    over starving children, violence, and silent justice as faithful speech rather than impiety, \
    refusing to deny severe unpaid loss. The formal suffering-cost theorem proves that severe, \
    unpaid observed distress registers a genuine honest evidential cost rather than disappearing \
    through minimization."
  formalWitnessTheorem := `DDF.Reality.GoodPrivationAndSuffering.honestEvidentialCost

private def unquenchableFireAndUnforgivableRefusal : PhilologicalDossier where
  dossierId := "PHIL.ECE.022"
  hingeOrDomain := "Finality imagery, unquenchable Gehenna fire, and the two-age blasphemy warning"
  title := "Inextinguishable fire and salting (Mark 9:43-49) alongside the two-age denial of forgiveness (Matthew 12:31-32)"
  sourceIds :=
    [ "SRC.NT.MARK.9.43-49"
    , "SRC.NT.MATT.12.31-32"
    ]
  language := .greek
  originalPhrase :=
    "τὸ πῦρ τὸ ἄσβεστον … ὅπου ὁ σκώληξ αὐτῶν οὐ τελευτᾷ καὶ τὸ πῦρ οὐ σβέννυται. Πᾶς γὰρ πυρὶ ἁλισθήσεται / οὐκ ἀφεθήσεται αὐτῷ οὔτε ἐν τούτῳ τῷ αἰῶνι οὔτε ἐν τῷ μέλλοντι"
  transliteration :=
    "to pyr to asbeston … hopou ho skōlēx autōn ou teleutai kai to pyr ou sbennytai. Pas gar pyri halisthēsetai / ouk aphethēsetai autōi oute en toutōi tōi aiōni oute en tōi mellonti"
  morphologicalAndSyntacticAnalysis :=
    "In Mark 9:43-48 the second-attributive adjective ἄσβεστον ('unquenchable/inextinguishable', \
    cf. LXX Jer 17:27; Ezek 20:47-48 for unarrestable consuming fires) leads into a verbatim \
    adaptation of LXX Isa 66:24: ὅπου ὁ σκώληξ αὐτῶν οὐ τελευτᾷ καὶ τὸ πῦρ οὐ σβέννυται. In \
    Isaiah 66:24 itself, the objects consumed by undying worms and inextinguishable fire are \
    explicitly exposed corpses (Hebrew פִּגְרֵי, LXX τὰ κῶλα), depicting irreversible destruction \
    no human effort can extinguish; Mark quotes the refrain in Gehenna warnings without repeating \
    κῶλα, leaving both completed-destruction and ongoing-punishment construals lexically open. \
    In Mark 9:49 distributive πᾶς with instrumental dative πυρί and future passive ἁλισθήσεται \
    ('everyone will be salted with fire') introduces a distinct concluding salt aphorism whose \
    referent varies sharply with the manuscript text. In Matt 12:31-32, set inside the Beelzebul \
    controversy over the source of Jesus' exorcisms, future passive indicative οὐκ ἀφεθήσεται \
    αὐτῷ ('it will not be forgiven him') is governed by correlative οὔτε ... οὔτε spanning two \
    dative temporal spheres: ἐν τούτῳ τῷ αἰῶνι ('in this age') and ἐν τῷ μέλλοντι ('in the \
    coming [age]', present active participle with ellipsis of αἰῶνι). Exhaustively covering both \
    ages (compare Mark 3:29's αἰωνίου ἁμαρτήματος) directly expresses a binding, unforgiven \
    refusal, while the narrative context also sustains construing the warning around sustained \
    attribution of the Spirit's work to demonic power."
  secondTempleAndManuscriptEvidence :=
    "At Mark 9:43-49, NA28, Sinaiticus (א, 01), and Vaticanus (B, 03) include the Isa 66:24 \
    refrain once at 9:48 (omitting secondary repetitions at vv. 44 and 46) and read the concise \
    fire-salting clause πᾶς γὰρ πυρὶ ἁλισθήσεται in 9:49. Codex Alexandrinus (A, 02) repeats the \
    refrain at vv. 44 and 46 and appends Lev 2:13's sacrifice-salting clause in 9:49; Codex \
    Bezae (D, 05) replaces the fire clause with the sacrifice-salting clause alone; Codex \
    Washingtonianus (W, 032) reads ἀλισγηθήσεται (future passive of ἀλισγέω, 'will be defiled'). \
    In Second-Temple Jewish reception of Isa 66:24, Judith 16:17 adds sentient weeping (κλαύσονται \
    ἐν αἰσθήσει), showing that both consuming-corpse and ongoing-torment readings circulated by \
    the first century. At Matt 12:32, Codex Alexandrinus (A, 02) is lacunose through Matthew 25:6 \
    and cannot be cited here; extant early uncials Sinaiticus (א, 01), Bezae (D, 05), and \
    Washingtonianus (W, 032), together with critical edition NA28, read οὐκ ἀφεθήσεται while \
    Vaticanus (B, 03) uses emphatic οὐ μὴ ἀφεθῇ with aorist passive subjunctive; all extant \
    primary uncials preserve the two-age scope οὔτε ἐν τούτῳ τῷ αἰῶνι οὔτε ἐν τῷ μέλλοντι \
    (matching the rabbinic age pair הָעוֹלָם הַזֶּה / הָעוֹלָם הַבָּא, cf. m. Sanhedrin 10:1)."
  readingVerdicts :=
    [ { readingId? := some "R.GA.MARK9.CONSUMING_FIRE_CESSATION"
        readingLabel := "Unquenchable fire completes a destruction no one can arrest"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly supported by the OT prophetic usage of ἄσβεστος fire (LXX Jer 17:27) and the \
          explicit corpse referent (פִּגְרֵי / τὰ κῶλα) of the cited Isa 66:24 refrain, while \
          acknowledging that Second-Temple reception (e.g., Jdt 16:17) also developed the motif \
          toward ongoing sentient punishment." }
    , { readingId? := none
        readingLabel := "Sustained conscious punishment reading of Mark 9:43-48 alongside Second-Temple Isa 66:24 reception"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Mark quotes the undying worm and unquenchable fire refrain inside personal Gehenna \
          warnings without repeating Isaiah 66:24's corpse noun (פִּגְרֵי / τὰ κῶλα), and \
          pre-Markan Second-Temple reception (Judith 16:17, κλαύσονται ἐν αἰσθήσει) explicitly \
          attests an ongoing sentient-punishment construal of the same imagery." }
    , { readingId? := some "R.GA.MATT12.32.IRREVOCABLE_REFUSAL"
        readingLabel := "Blasphemy against the Spirit constitutes an unforgivable refusal"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by the paired exhaustive negation οὔτε ἐν τούτῳ τῷ αἰῶνι οὔτε ἐν \
          τῷ μέλλοντι governing οὐκ ἀφεθήσεται (and B's emphatic οὐ μὴ ἀφεθῇ), while remaining \
          open alongside persistent-opposition readings grounded in the Beelzebul controversy." }
    , { readingId? := none
        readingLabel := "Mark 9:49's salting-with-fire clause univocally settles Gehenna's fate independent of manuscript variants"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Because primary manuscripts diverge sharply between short fire-salting (א, B), \
          Levitical sacrifice-salting (D, expanded in A), and defilement (W, ἀλισγηθήσεται), \
          deducing a single exclusive eschatological verdict from 9:49 alone outruns the textual \
          state." }
    ]
  frictionResolutionSummary :=
    "Mark 9:43-49's Isaianic corpse-consumption imagery genuinely sustains unarrestable final \
    destruction without closing off Second-Temple torment parallels, and Matthew 12:31-32's \
    paired two-age negation genuinely sustains irrevocable refusal. The formal finality theorem \
    proves that under a justice rule honoring only voluntary seals, conditional cessation occurs \
    if and only if an uncoerced, competent voluntary seal is reached."
  formalWitnessTheorem :=
    `DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.cessation_iff_voluntary_seal

private def resistedWillAndRefusalOfCoercedKingship : PhilologicalDossier where
  dossierId := "PHIL.ECE.023"
  hingeOrDomain := "Voluntary consent, resisted divine desire, and refusal of coercive political kingship"
  title := "Paired volition (ethelesa ... ouk ethelesate, Matthew 23:37) and fleeing forceful seizure (harpazein, John 6:15)"
  sourceIds :=
    [ "SRC.SE6.MATT.23.13-39"
    , "SRC.SE7.JOHN.6.1-15"
    ]
  language := .greek
  originalPhrase :=
    "ποσάκις ἠθέλησα ἐπισυναγαγεῖν τὰ τέκνα σου ... καὶ οὐκ ἠθελήσατε / γνοὺς ὅτι μέλλουσιν ἔρχεσθαι καὶ ἁρπάζειν αὐτὸν ἵνα ποιήσωσιν βασιλέα, ἀνεχώρησεν πάλιν εἰς τὸ ὄρος αὐτὸς μόνος"
  transliteration :=
    "posakis ēthelēsa episynagagein ta tekna sou ... kai ouk ēthelēsate / gnous hoti mellousin erchesthai kai harpazein auton hina poiēsōsin basilea, anechōrēsen palin eis to oros autos monos"
  morphologicalAndSyntacticAnalysis :=
    "In Matt 23:13-39, seven prophetic οὐαί denunciations against scribal and Pharisaic \
    ὑποκριταί ('play-actors/pretenders') adopt classic intra-Israelite prophetic woe rhetoric \
    (compare LXX Isa 5 and Hab 2) and culminate in the maternal lament over Jerusalem (v. 37). \
    There the exact same verb θέλω ('will/desire') stands twice in stark aorist active indicative \
    opposition: 1sg ποσάκις ἠθέλησα ἐπισυναγαγεῖν ('how often I willed to gather your children' \
    like a hen sheltering chicks) versus negated 2pl καὶ οὐκ ἠθελήσατε ('and you were not \
    willing'). Syntactically, the clause states genuine volitional resistance to an expressed \
    divine desire without asserting coercion. In John 6:1-15, after giving thanks (εὐχαριστήσας) \
    and distributing loaves to the Passover crowd, Jesus perceives (γνούς) their imminent plan \
    using μέλλουσιν plus present active infinitive ἁρπάζειν ('to seize by force / snatch away') \
    with purpose clause ἵνα ποιήσωσιν βασιλέα ('in order to make him king'). Rather than \
    accepting acclaim backed by crowd force, Jesus leaves alone (ἀνεχώρησεν πάλιν εἰς τὸ ὄρος \
    αὐτὸς μόνος, emphatic pronoun + adjective 'himself alone')."
  secondTempleAndManuscriptEvidence :=
    "At Matt 23:13-39, NA28, Sinaiticus (א, 01), Vaticanus (B, 03), and Codex Bezae (D, 05) \
    omit the secondary v. 14 ('devouring widows' houses', assimilated from Mark 12:40 in W / \
    032 and Byzantine witnesses), preserving the seven-woe structure and unanimously attesting \
    ἠθέλησα ... καὶ οὐκ ἠθελήσατε in 23:37 (compare Luke 13:34). Intra-Jewish polemic among \
    competing Second-Temple movements is independently attested at Qumran (e.g., 1QpHab; CD). \
    At John 6:1-15, P75, Vaticanus (B, 03), Alexandrinus (A, 02), and Bezae (D, 05) unanimously \
    preserve ἁρπάζειν and aorist ἀνεχώρησεν in 6:15 (P66 breaks off after 6:11 and is lacunose \
    through 6:35a). Notably, original Sinaiticus (א*) reads vivid present φεύγει ('he flees') \
    in place of ἀνεχώρησεν, reinforcing the deliberate flight from forceful enthronement."
  readingVerdicts :=
    [ { readingId? := some "R.SE6.MATT23.VOLITION"
        readingLabel := "Paired forms of thelō contrast divine desire with human refusal"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly translates the mirrored aorist indicatives ποσάκις ἠθέλησα ... καὶ οὐκ \
          ἠθελήσατε in 23:37, unanimously attested across א, B, D, and Luke 13:34." }
    , { readingId? := some "R.SE7.JOHN6.REFUSAL_OF_COERCED_KINGSHIP"
        readingLabel := "Jesus withdraws alone when the crowd intends to make him king by force"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in ἁρπάζειν ('seize by force') followed by solitary withdrawal \
          ἀνεχώρησεν ... αὐτὸς μόνος (P75, B, A, D) or vivid flight φεύγει (א*)." }
    , { readingId? := none
        readingLabel := "Matthew 23's intra-Jewish prophetic woes constitute a blanket ethnic indictment of all Jewish people"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "The vocatives specifically name γραμματεῖς καὶ Φαρισαῖοι ὑποκριταί within first-century \
          intra-Jewish prophetic woe rhetoric (23:1 addresses Jewish crowds and disciples, and \
          23:37 laments Jerusalem tenderly); extending the polemic into collective ethnic \
          condemnation imports an extraneous reading against the addressee scope." }
    ]
  frictionResolutionSummary :=
    "Matthew 23:37 frames divine gathering as resistible desire rather than unilateral force, and \
    John 6:15 records Jesus' direct withdrawal from an attempt to enthrone him through crowd \
    seizure (ἁρπάζειν). In the formal persuasion theorem, enabling grace lowers bondage with zero \
    distortion, strictly expands the set of authentic responses, and keeps the agent's option menu \
    genuinely open."
  formalWitnessTheorem :=
    `DDF.Theology.GraceFreedomAndNonCoercivePersuasion.enabling_grace_expands_freedom

private def childSafeguardingAndNonReciprocalDisabilityInclusion : PhilologicalDossier where
  dossierId := "PHIL.ECE.024"
  hingeOrDomain := "Child safeguarding, anti-gatekeeping, and non-reciprocal inclusion of poor and disabled guests"
  title := "Embracing a child and the millstone warning (Mark 9:33-42) alongside inviting the disabled (Luke 14:7-24)"
  sourceIds :=
    [ "SRC.SE6.MARK.9.33-42"
    , "SRC.SE6.LUKE.14.7-24"
    ]
  language := .greek
  originalPhrase :=
    "ἐναγκαλισάμενος αὐτὸ ... Μὴ κωλύετε αὐτόν ... ὃς ἂν σκανδαλίσῃ ἕνα τῶν μικρῶν τούτων ... μύλος ὀνικὸς / κάλει πτωχούς, ἀναπείρους, χωλούς, τυφλούς· καὶ μακάριος ἔσῃ, ὅτι οὐκ ἔχουσιν ἀνταποδοῦναί σοι ... ἀνάγκασον εἰσελθεῖν"
  transliteration :=
    "enankalisamenos auto ... Mē kōlyete auton ... hos an skandalisēi hena tōn mikrōn toutōn ... mylos onikos / kalei ptōchous, anapeirous, chōlous, typhlous; kai makarios esēi, hoti ouk echousin antapodounai soi ... anankason eiselthein"
  morphologicalAndSyntacticAnalysis :=
    "In Mark 9:33-42 Jesus answers the Twelve's status dispute by placing a child (παιδίον) in \
    the center and taking the child in his arms (aorist middle participle ἐναγκαλισάμενος, unique \
    to Mark at 9:36 and 10:16), identifying reception of a child in his name with receiving himself \
    and the One who sent him. When John reports trying to halt an outside exorcist, present active \
    imperative μὴ κωλύετε αὐτόν ('stop forbidding him', 9:39) blocks factional gatekeeping. Verse \
    42 then binds aorist active subjunctive σκανδαλίσῃ ('cause to stumble/harm/trap') over ἕνα \
    τῶν μικρῶν τούτων ('one of these little ones') to the extreme counterweight image of a \
    donkey-turned millstone (μύλος ὀνικός) hung around the offender's neck in the sea. In Luke \
    14:7-24, Jesus dismantles Greco-Roman reciprocal banquet patronage by commanding hosts to \
    invite four excluded classes: πτωχούς (poor), ἀναπείρους (crippled/disabled, occurring in the \
    NT only at Luke 14:13, 21), χωλούς (lame), and τυφλούς (blind), explicitly grounded in causal \
    ὅτι οὐκ ἔχουσιν ἀνταποδοῦναί σοι ('because they have no means to repay you', 14:14). In the \
    ensuing parable, the householder repeats the exact fourfold list (14:21) and then dispatches \
    one single servant (τὸν δοῦλον) to roadside lanes with aorist imperative ἀνάγκασον εἰσελθεῖν \
    (14:23). While ἀναγκάζω ranges lexically from pressing urgently to compelling by force, a lone \
    domestic servant inviting marginalized highway outsiders to a supper depicts insistent, \
    reluctance-overcoming hospitality (compare Luke 24:29 παρεβιάσαντο) rather than armed coercion."
  secondTempleAndManuscriptEvidence :=
    "At Mark 9:33-42, NA28, Sinaiticus (א, 01), Vaticanus (B, 03), Ephraemi (C, 04), and \
    Washingtonianus (W, 032) attest first-person plural καθ᾽ ἡμῶν ... ὑπὲρ ἡμῶν in 9:40 (where \
    Alexandrinus A and Bezae D shift to second-person ὑμῶν), and NA28 brackets [εἰς ἐμέ] in 9:42 \
    (omitted by א, C*; included by A, B, D, W); ἐναγκαλισάμενος, μὴ κωλύετε, and μύλος ὀνικός \
    are stable across all witnesses. At Luke 14:7-24, P75, Sinaiticus (א, 01), Vaticanus (B, 03), \
    Alexandrinus (A, 02), Bezae (D, 05), and P45 (extant at 14:7-10 and 14:17-24) unanimously \
    attest the fourfold guest list in both 14:13 and 14:21 and ἀνάγκασον εἰσελθεῖν in 14:23. \
    In Second-Temple Judaism, Qumran's Rule of the Congregation (1QSa 2:5-9) explicitly bars the \
    lame, blind, and physically blemished from the eschatological council banquet, highlighting \
    the deliberate inversion enacted by Luke 14's repeated fourfold inclusion list."
  readingVerdicts :=
    [ { readingId? := some "R.SE6.MARK9.SAFEGUARDING"
        readingLabel := "Embracing a child, allowing an outside exorcist, and the millstone warning protect the vulnerable"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly anchored in ἐναγκαλισάμενος (9:36), present prohibitive μὴ κωλύετε (9:39), \
          and the μύλος ὀνικός warning against harming ἕνα τῶν μικρῶν τούτων (9:42) across all \
          primary Greek uncials." }
    , { readingId? := some "R.SE6.LUKE14.INCLUSION"
        readingLabel := "Inviting poor and disabled guests breaks reciprocity with persistent welcome"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by the repeated fourfold list (πτωχούς, ἀναπείρους, χωλούς, \
          τυφλούς) inverting 1QSa 2:5-9, explicit non-reciprocity (οὐκ ἔχουσιν ἀνταποδοῦναί σοι), \
          and the lone servant's urgent banquet hospitality (ἀνάγκασον εἰσελθεῖν) in P45, P75, א, \
          A, B, and D." }
    , { readingId? := none
        readingLabel := "Luke 14:23's imperative ἀνάγκασον εἰσελθεῖν authorizes armed state coercion to enforce religious conformity"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Although ἀναγκάζω can denote physical compulsion in other contexts, applying it to \
          state religious coercion strains against the parable's own scene of one domestic servant \
          pressing reluctant roadside outsiders to share a free meal." }
    ]
  frictionResolutionSummary :=
    "Mark 9:33-42 protects children and outside practitioners from status-driven exclusion or harm, \
    and Luke 14:7-24 explicitly centers poor and disabled guests who cannot repay patronage, \
    inverting Qumran's banquet exclusions. In the formal dignity-floor theorem, a policy option is \
    selectable under some welfare score if and only if it belongs to the feasible menu and \
    satisfies every bearer's non-derogable floor."
  formalWitnessTheorem :=
    `DDF.LawAndEthics.HumanDignityRightsAndNonDerogableFloors.FloorSystem.selectable_iff

private def gospelLamentOfAbandonmentAndUnrebukedDelayGrief : PhilologicalDossier where
  dossierId := "PHIL.ECE.025"
  hingeOrDomain := "Gospel lament, unsoftened cry of abandonment, and unrebuked grief over delayed help"
  title := "The Aramaic Psalm 22 cry (Mark 15:33-41) and Martha's contrary-to-fact reproach (John 11:1-24)"
  sourceIds :=
    [ "SRC.SE6.MARK.15.33-41"
    , "SRC.SE7.JOHN.11.1-24"
    ]
  language := .greek
  originalPhrase :=
    "Ελωι ελωι λεμα σαβαχθανι; ὅ ἐστιν μεθερμηνευόμενον· ὁ θεός μου ὁ θεός μου, εἰς τί ἐγκατέλιπές με; … τὸ καταπέτασμα τοῦ ναοῦ ἐσχίσθη / τότε μὲν ἔμεινεν ἐν ᾧ ἦν τόπῳ δύο ἡμέρας … κύριε, εἰ ἦς ὧδε οὐκ ἂν ἀπέθανεν ὁ ἀδελφός μου"
  transliteration :=
    "Elōi elōi lema sabachthani? ho estin methermēneuomenon, ho theos mou ho theos mou, eis ti enkatelipes me? … to katapetasma tou naou eschisthē / tote men emeinen en hōi ēn topōi dyo hēmeras … kyrie, ei ēs hōde ouk an apethanen ho adelphos mou"
  morphologicalAndSyntacticAnalysis :=
    "In Mark 15:34 Jesus' sole spoken line from the cross preserves Aramaic transliteration Ελωι \
    ελωι λεμα σαβαχθανι (Psalm 22:1 / Aramaic שְׁבַקְתַּנִי) followed by Mark's explicit \
    translation εἰς τί ἐγκατέλιπές με ('why have you forsaken me?', 2sg aorist active indicative \
    of ἐγκαταλείπω). At Jesus' expiration, divine passive aorist ἐσχίσθη ('the temple curtain \
    was torn in two from top to bottom', recalling σχιζομένους at the baptism in Mark 1:10) \
    accompanies the Roman centurion's anarthrous predicate υἱὸς θεοῦ ('Son of God' or 'a son of \
    God') and the steadfast witness of named Galilean women watching from afar (15:40-41). While \
    Psalm 22 as a whole moves from dereliction to praise and vindication (vv. 22-31), Mark 15:34 \
    quotes only the stark opening cry without verbal softening. In John 11:1-24 the narrator \
    places Jesus' love for Martha, Mary, and Lazarus (v. 5) directly beside inferential οὖν and \
    aorist active ἔμεινεν ('he stayed two days in the place where he was', v. 6), framed earlier \
    by the ἵνα purpose clause ὑπὲρ τῆς δόξης τοῦ θεοῦ (v. 4). When Martha meets Jesus outside \
    Bethany (v. 21; echoed verbatim by Mary in v. 32), she uses a textbook Greek second-class \
    contrary-to-fact conditional (εἰ + imperfect indicative ἦς, apodosis οὐκ ἄν + aorist \
    indicative ἀπέθανεν): 'Lord, if you had been here, my brother would not have died.' The \
    narrative records no rebuke of her reproach, pairing her raw grief directly with enduring \
    trust in v. 22 (καὶ νῦν οἶδα)."
  secondTempleAndManuscriptEvidence :=
    "At Mark 15:34, both the Semitic transliteration and its Greek gloss must be collated \
    separately across witnesses. Critical edition NA28 and Sinaiticus (א, 01) read transliteration \
    ελωι ελωι λεμα σαβαχθανι with Greek gloss εἰς τί ἐγκατέλιπές με; Vaticanus (B, 03) varies in \
    transliteration spelling (ελωι ελωι λαμα ζαβαφθανει) while retaining εἰς τί ἐγκατέλιπές με; \
    Alexandrinus (A, 02) likewise varies in transliteration spelling (ελωι ελωι λιμα σαβαχθανι) \
    with word-order variant εἰς τί με ἐγκατέλιπες; and Codex Bezae (D, 05) transmits the \
    Hebraizing transliteration ΗΛΕΙ ΗΛΕΙ ΛΑΜΑ ΖΑΦΘΑΝΕΙ paired with the reproach gloss εἰς τί \
    ὠνείδισάς με ('why have you reproached me?', echoed in Old Latin c, i, k). Textual critics \
    commonly propose scribal discomfort with an unmitigated cry of dereliction as a motive for \
    D's reproach gloss, while independent lexical correspondence with Aramaic שְׁבַקְתַּנִי / \
    LXX Ps 21:2 ἐγκατέλιπές με and broad Alexandrian attestation (א, B, A) support ἐγκατέλιπές με \
    as the earlier Greek gloss. All major streams preserve the torn curtain, the centurion's \
    anarthrous υἱὸς θεοῦ, and the named Galilean women. At John 11:1-24, all three early \
    papyri (P45 at 11:1-10, 18-24; P66; P75) together with א, A, and B firmly attest Jesus' love \
    (v. 5), the two-day delay (v. 6), and Martha's contrary-to-fact lament (v. 21); NA28 brackets \
    [ἀλλὰ] at the opening of v. 22 because P75, א*, B, C*, and W omit it while P45, P66, A, \
    and D include it."
  readingVerdicts :=
    [ { readingId? := some "R.SE6.MARK15.LAMENT"
        readingLabel := "Psalm 22:1, the torn curtain, and watching women frame Jesus' death in scripture"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in the primary Alexandrian text of Mark 15:34-41 (Aramaic-Greek Ps \
          22:1, passive ἐσχίσθη, centurion's remark, and named watching women), while noting that \
          appealing to Psalm 22's later vindication verses is a literary-intertextual extension \
          beyond the single verse spoken in 15:34." }
    , { readingId? := some "R.SE7.JOHN11.HIDDENNESS_AND_LAMENT_TENSION"
        readingLabel := "Martha's reproach registers the real pain of Jesus' delay without being rebuked"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly anchored in the two-day delay (ἔμεινεν, 11:6) and Martha's unrebuked \
          second-class contrary-to-fact conditional (εἰ ἦς ὧδε οὐκ ἂν ἀπέθανεν, 11:21), solidly \
          attested by P45, P66, P75, א, A, and B." }
    , { readingId? := none
        readingLabel := "Western Codex Bezae's ΗΛΕΙ ΗΛΕΙ ΛΑΜΑ ΖΑΦΘΑΝΕΙ and ὠνείδισάς με ('reproached me') preserve the original Mark 15:34 wording"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Confined to Codex Bezae (D) and a small group of Old Latin witnesses (c, i, k), \
          diverging from Aramaic שְׁבַקְתַּנִי / LXX Ps 21:2 ἐγκατέλιπές με and broad early \
          attestation (א, B, A, despite their internal transliteration spelling differences); \
          scribal discomfort is a proposed motive for the Western reproach gloss." }
    ]
  frictionResolutionSummary :=
    "Both Mark 15:34 (against Bezae's softening) and John 11:6, 21 register unmitigated distress \
    over abandonment and delay without silencing lament or erasing the pain of the interval. The \
    formal horror-and-hiddenness theorem exhibits an explicit episode in which genuine sufferer \
    loss, hiddenness cost during an opaque interval, and an adverse delay factor coexist with an \
    eventual resolution when the ground becomes visible at review."
  formalWitnessTheorem :=
    `DDF.Hinges.EvidentialHorrorAndHiddennessHinge.resolution_with_arbitrary_adverse_factor

private def womenFirstWitnessesAndApostolicDisbeliefAtTomb : PhilologicalDossier where
  dossierId := "PHIL.ECE.026"
  hingeOrDomain := "Empty-tomb testimony, commissioned female first witnesses, and apostolic disbelief (leros)"
  title := "Women commissioned first (Matthew 28:1-10) and apostolic dismissal as leros (Luke 24:1-12)"
  sourceIds :=
    [ "SRC.SE6.MATT.28.1-10"
    , "SRC.SE6.LUKE.24.1-12"
    ]
  language := .greek
  originalPhrase :=
    "ἦλθεν Μαριὰμ ἡ Μαγδαληνὴ καὶ ἡ ἄλλη Μαρία ... ὑπάγετε ἀπαγγείλατε τοῖς ἀδελφοῖς μου / καὶ ἐφάνησαν ἐνώπιον αὐτῶν ὡσεὶ λῆρος τὰ ῥήματα ταῦτα, καὶ ἠπίστουν αὐταῖς"
  transliteration :=
    "ēlthen Mariam hē Magdalēnē kai hē allē Maria ... hypagete apangeilate tois adelphois mou / kai ephanēsan enōpion autōn hōsei lēros ta rhēmata tauta, kai ēpistoun autais"
  morphologicalAndSyntacticAnalysis :=
    "In Matt 28:1-10 both the angel (v. 7, εἴπατε τοῖς μαθηταῖς αὐτοῦ) and the risen Jesus \
    (v. 10, paired imperatives ὑπάγετε ἀπαγγείλατε τοῖς ἀδελφοῖς μου, 'go, report to my \
    brothers') directly commission Μαριὰμ ἡ Μαγδαληνὴ καὶ ἡ ἄλλη Μαρία after announcing the \
    divine aorist passive ἠγέρθη ('he has been raised', v. 6) and recording their homage \
    (προσεκύνησαν, v. 9). In Luke 24:1-12 the narrator explicitly names Mary Magdalene, Joanna, \
    and Mary the mother of James alongside the other women reporting to the apostles (v. 10), \
    and then characterizes the male apostles' reaction with two striking lexical choices in v. 11: \
    the NT hapax legomenon λῆρος ('idle tale / nonsense / medical delirium', introduced by \
    comparative ὡσεί) and imperfect active indicative ἠπίστουν αὐταῖς ('they kept disbelieving \
    them'), whose imperfect aspect stresses ongoing refusal to credit the report. Verse 12 adds \
    Peter running to inspect the burial wrappings alone (τὰ ὀθόνια μόνα), departing in wonder \
    (θαυμάζων τὸ γεγονός)."
  secondTempleAndManuscriptEvidence :=
    "At Matt 28:1-10, Sinaiticus (א, 01), Vaticanus (B, 03), Alexandrinus (A, 02), and Bezae \
    (D, 05) are all extant and unanimously attest Mary Magdalene and the other Mary as the \
    primary commissioned witnesses (א and B read concise ὅπου ἔκειτο in 28:6 without the later \
    Byzantine expansion ὁ κύριος). Contemporary first-century restrictions on women as formal \
    legal witnesses appear in Josephus (Antiquities 4.219) and later Mishnah codification \
    (m. Rosh Hashanah 1:8). At Luke 24:1-12, P75 (early third century), א, A, B, and W (032) \
    include both 24:6a (οὐκ ἔστιν ὧδε, ἀλλὰ ἠγέρθη) and all of 24:12, whereas Codex Bezae (D, \
    05) and Old Latin witnesses (a, b, d, e, l, r¹) omit 24:6a and 24:12 (famous 'Western \
    non-interpolations'). Crucially, both the Alexandrian and Western streams unanimously \
    preserve the named female reporters and the unflattering apostolic dismissal ὡσεὶ λῆρος \
    with ongoing ἠπίστουν in 24:10-11."
  readingVerdicts :=
    [ { readingId? := some "R.SE6.MATT28.WITNESSES"
        readingLabel := "Commissioning two women first runs against first-century witness norms"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in the unanimous commissioning imperatives (εἴπατε, ἀπαγγείλατε τοῖς \
          ἀδελφοῖς μου) addressed to Mary Magdalene and the other Mary across א, B, A, and D, \
          contrasted with attested first-century testimony restrictions (Josephus Ant. 4.219)." }
    , { readingId? := some "R.SE6.LUKE24.LEROS"
        readingLabel := "Recording that the apostles dismissed the women's words as lēros cuts against tidy invention"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in the unanimous attestation of the named women, medical-rhetorical \
          hapax ὡσεὶ λῆρος, and ongoing imperfect ἠπίστουν in 24:10-11 across both Alexandrian \
          (P75, א, A, B) and Western (D) witnesses, while noting that inferring historical origin \
          from unflattering detail adds a historiographical judgment beyond syntax alone." }
    , { readingId? := none
        readingLabel := "Western omission of Luke 24:6a and 24:12 in Codex Bezae (D) and Old Latin represents the original Lukan text"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Although famously defended as Western non-interpolations prior to P75's publication, \
          omission lacks support from P75, א, A, B, and W, where 24:12's vocabulary (παρακύψας, \
          ὀθόνια, θαυμάζων) and 24:6a's announcement stand solidly attested in third-century \
          Alexandrian transmission." }
    ]
  frictionResolutionSummary :=
    "Matthew 28:1-10 and Luke 24:1-12 independently preserve female first witnesses and \
    unflattering apostolic disbelief (ὡσεὶ λῆρος, ἠπίστουν) across every major manuscript stream, \
    including Western witnesses that omit vv. 6a and 12. The formal historical-testimony theorem \
    characterizes how distinct sources combine as independent observable factors rather than \
    collapsing into duplicated copies of one report."
  formalWitnessTheorem :=
    `DDF.History.HistoricalInferenceAndBayesianTestimony.observable_factor_by_distinct_sources

private def shoreBreakfastHospitalityAndResurrectionContinuity : PhilologicalDossier where
  dossierId := "PHIL.ECE.027"
  hingeOrDomain := "Embodied resurrection continuity, somatic shore hospitality, and Israel's resurrection hope"
  title := "Charcoal fire and shore breakfast (John 21:1-14) alongside legal self-correction and resurrection hope (Acts 23:1-11)"
  sourceIds :=
    [ "SRC.SE7.JOHN.21.1-14"
    , "SRC.SE7.ACTS.23.1-11"
    ]
  language := .greek
  originalPhrase :=
    "βλέπουσιν ἀνθρακιὰν κειμένην καὶ ὀψάριον ἐπικείμενον καὶ ἄρτον … δεῦτε ἀριστήσατε / καὶ παρανομῶν κελεύεις με τύπτεσθαι; … ἄρχοντα τοῦ λαοῦ σου οὐκ ἐρεῖς κακῶς … περὶ ἐλπίδος καὶ ἀναστάσεως νεκρῶν [ἐγὼ] κρίνομαι"
  transliteration :=
    "blepousin anthrakian keimenēn kai opsarion epikeimenon kai arton … deute aristēsate / kai paranomōn keleueis me typtesthai? … archonta tou laou sou ouk ereis kakōs … peri elpidos kai anastaseōs nekrōn [egō] krinomai"
  morphologicalAndSyntacticAnalysis :=
    "In John 21:1-14 recognition of the risen Jesus is embedded in ordinary material hospitality \
    on the Sea of Tiberias. Verse 9 uses feminine accusative ἀνθρακιάν ('charcoal fire'), a rare \
    noun occurring elsewhere in the entire New Testament only at Peter's threefold denial in \
    John 18:18, forging an exact lexical link between past failure and shore restoration. After \
    the haul of 153 large fish, Jesus issues the plain aorist active imperative δεῦτε ἀριστήσατε \
    ('come, eat breakfast', v. 12) and physically distributes bread and fish (v. 13), while \
    imperfect οὐδεὶς δὲ ἐτόλμα ... ἐξετάσαι ('no one dared interrogate him') reflects recognition \
    grounded in shared memory (εἰδότες ὅτι ὁ κύριός ἐστιν). In Acts 23:1-11 Paul challenges \
    unlawful judicial striking with NT hapax present participle παρανομῶν ('acting contrary to \
    Torah', 23:3), immediately submits to correction upon learning Ananias is high priest by \
    quoting LXX Exod 22:27 (Eng. 22:28, ἄρχοντα τοῦ λαοῦ σου οὐκ ἐρεῖς κακῶς, v. 5), and then \
    frames his trial with hendiadys περὶ ἐλπίδος καὶ ἀναστάσεως νεκρῶν [ἐγὼ] κρίνομαι ('concerning \
    hope and resurrection of the dead I am on trial', v. 6), aligning his Christian proclamation \
    with Pharisaic bodily resurrection hope (noting honestly that v. 6a also narrates Paul \
    recognizing the council's Sadducee-Pharisee division) prior to the Lord's night imperative \
    θάρσει ('take courage', v. 11)."
  secondTempleAndManuscriptEvidence :=
    "At John 21:1-14, Sinaiticus (א, 01), Alexandrinus (A, 02), Vaticanus (B, 03), and Bezae \
    (D, 05) preserve the shore meal and 153-fish catch intact; critically, P66 (c. 200 CE) \
    survives through 21:9, directly attesting ἀνθρακιάν and fish on the shore before breaking \
    off, and no surviving Greek manuscript of the Fourth Gospel ends at 20:31. At Acts 23:1-11, \
    Sinaiticus (א), Alexandrinus (A), Vaticanus (B), and Laudianus (E, 08) solidly transmit the \
    Exod 22:28 quotation, resurrection declaration, and night vision (Codex Bezae is lacunose \
    from Acts 22:29 onward); NA28 brackets [ἐγὼ] in 23:6 (included by א, A, C; omitted by B, E). \
    Third-century Western papyrus P48 begins at Acts 23:11, providing an early Egyptian papyrus \
    witness to the promise that Paul must testify in Rome."
  readingVerdicts :=
    [ { readingId? := some "R.SE7.JOHN21.SOMATIC_HOSPITALITY_AND_CHARCOAL_GRACE"
        readingLabel := "The risen Jesus hosts a shore breakfast beside a charcoal fire"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in the unique Johannine lexical echo ἀνθρακιάν (18:18; 21:9), \
          imperative δεῦτε ἀριστήσατε (21:12), and shared bread-and-fish meal attested across \
          P66 (through 21:9), א, A, B, and D." }
    , { readingId? := some "R.SE7.ACTS23.PRINCIPLED_RESURRECTION_CONTINUITY"
        readingLabel := "Paul cites Exodus 22:28 when corrected and links his trial to Israel's resurrection hope"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly reflects hapax παρανομῶν (23:3), verbatim LXX Exod 22:27 citation (23:5), \
          and περὶ ἐλπίδος καὶ ἀναστάσεως νεκρῶν (23:6) across א, A, B, and E (with P48 at v. \
          11), while recognizing that v. 6a also records Paul's awareness of the tactical \
          Pharisee-Sadducee divide." }
    ]
  frictionResolutionSummary :=
    "John 21's charcoal-fire breakfast and Acts 23's identification with Israel's resurrection \
    hope both treat the risen bearer as the same concrete personal subject resuming embodied \
    fellowship across death. The formal resurrection-continuity theorem exhibits an explicit \
    embodied return across a temporal gap preserving exact bearer identity without requiring \
    unbroken intermediate occupancy."
  formalWitnessTheorem :=
    `DDF.Theology.NewCreationResurrectionAndContinuity.Passage.embodied_return_across_gap

private def hostilePersecutorConversionTimelineAndEarlyKerygma : PhilologicalDossier where
  dossierId := "PHIL.ECE.028"
  hingeOrDomain := "Hostile-witness conversion, independent Pauline timeline, and c. 50-51 CE earliest kerygma"
  title := "Damascus conversion (Acts 9:1-19), independent apostolic timeline (Galatians 1:6-17), and c. 50 CE kerygma (1 Thessalonians 1:2-10)"
  sourceIds :=
    [ "SRC.NT.JA.ACTS.9.1-19"
    , "SRC.SE8.GAL.1.6-17"
    , "SRC.SE8.1THESS.1.2-10"
    ]
  language := .greek
  originalPhrase :=
    "ἐγώ εἰμι Ἰησοῦς ὃν σὺ διώκεις … σκεῦος ἐκλογῆς ἐστίν μοι οὗτος / ἀνάθεμα ἔστω … οὐ προσανεθέμην σαρκὶ καὶ αἵματι … ἀπῆλθον εἰς Ἀραβίαν καὶ πάλιν ὑπέστρεψα εἰς Δαμασκόν / ἐπεστρέψατε πρὸς τὸν θεὸν ἀπὸ τῶν εἰδώλων … ἀναμένειν τὸν υἱὸν αὐτοῦ ἐκ τῶν οὐρανῶν, ὃν ἤγειρεν ἐκ [τῶν] νεκρῶν"
  transliteration :=
    "egō eimi Iēsous hon sy diōkeis … skeuos eklogēs estin moi houtos / anathema estō … ou prosanethemēn sarki kai haimati … apēlthon eis Arabian kai palin hypestrepsa eis Damaskon / epestrepsate pros ton theon apo tōn eidōlōn … anamenein ton huion autou ek tōn ouranōn, hon ēgeiren ek [tōn] nekrōn"
  morphologicalAndSyntacticAnalysis :=
    "In Acts 9:4-5, 15 the voice identifies persecution of disciples directly with Jesus himself \
    via present active indicative διώκεις ('I am Jesus whom you are persecuting') and designates \
    Saul σκεῦος ἐκλογῆς ('a vessel of choice', genitive of quality) with articular purpose \
    infinitive τοῦ βαστάσαι τὸ ὄνομά μου ('to carry my name' before nations, kings, and Israel). \
    In Gal 1:6-17 Paul writes in the first person, using present middle μετατίθεσθε ('you are \
    quickly deserting') and covenantal curse formula ἀνάθεμα ἔστω even against himself or an \
    angel (v. 8). In vv. 15-17, echoing prophetic-call language from Jer 1:5 and Isa 49:1, Paul \
    uses aorist middle οὐ προσανεθέμην σαρκὶ καὶ αἵματι ('I did not consult flesh and blood') \
    and anchors his independent post-call itinerary with two aorists: ἀπῆλθον εἰς Ἀραβίαν καὶ \
    πάλιν ὑπέστρεψα εἰς Δαμασκόν ('I went away into Arabia and returned again to Damascus') \
    before visiting Jerusalem three years later (1:18). In 1 Thess 1:2-10, dated c. 50-51 CE as \
    the earliest surviving New Testament writing, aorist active ἐπεστρέψατε ('you turned to God \
    from idols') governs two complementary present infinitives: δουλεύειν θεῷ ζῶντι καὶ ἀληθινῷ \
    ('to serve a living and true God') and NT hapax ἀναμένειν ('to wait expectantly for his Son \
    from heaven, whom he raised from the dead', aorist ἤγειρεν), documenting resurrection and \
    high messianic expectation within two decades of the crucifixion."
  secondTempleAndManuscriptEvidence :=
    "At Acts 9:1-19, P45 (extant at vv. 1-6, 16-19), Sinaiticus (א, 01), Alexandrinus (A, 02), \
    Vaticanus (B, 03), and Laudianus (E, 08) all omit the later Textus Receptus expansion in \
    vv. 5-6 ('hard for you to kick against the goads', imported from Acts 26:14 via Latin \
    traditions; Bezae D is lacunose across Acts 8:29-10:14). Comparison across Acts 9:7 and \
    22:9 shows known narrative variation on what Paul's companions heard, while Gal 1:13-17 \
    independently corroborates Paul's prior persecution and Damascus reversal. At Gal 1:6-17, \
    P46 (c. 200 CE), א, A, and B preserve the curse and itinerary solidly, with NA28 bracketing \
    minor expansions [Χριστοῦ] (v. 6, omitted by P46), [ὑμῖν] (v. 8), and [ὁ θεὸς] (v. 15, \
    omitted by P46 and B). At 1 Thess 1:2-10, P46 is fragmentary in 1 Thess 1 but preserves \
    1:9-10 alongside א, A, and B; NA28 brackets [τῶν] before νεκρῶν in v. 10 (included by P46, \
    א, A, C; omitted by B, D)."
  readingVerdicts :=
    [ { readingId? := some "R.JA.ACTS9.HOSTILE_WITNESS_CONVERSION"
        readingLabel := "Conversion of a zealous persecutor provides an asymmetric historical datum alongside Christ's personal identification with persecuted believers"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in ἐγώ εἰμι Ἰησοῦς ὃν σὺ διώκεις and σκεῦος ἐκλογῆς in P45, א, A, \
          B, and E (without the TR goads harmonization), independently corroborated in outline by \
          Paul's first-person testimony in Gal 1:13-17." }
    , { readingId? := some "R.SE8.GAL1.APOSTOLIC_TIMELINE"
        readingLabel := "Paul grounds his message in divine revelation and an independent post-call timeline"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly reflects ἀνάθεμα ἔστω (1:8), οὐ προσανεθέμην σαρκὶ καὶ αἵματι (1:16), and \
          the Arabia-Damascus sequence (1:17-18) attested across P46, א, A, and B." }
    , { readingId? := some "R.SE8.1THESS1.EARLY_KERYGMA"
        readingLabel := "The earliest surviving letter already attests turning from idols, resurrection, and expectation of Jesus from heaven"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly anchored in 1:3 and 1:9-10 (ἐπεστρέψατε ... ἀπὸ τῶν εἰδώλων, ἀναμένειν τὸν \
          υἱὸν αὐτοῦ ... ὃν ἤγειρεν ἐκ [τῶν] νεκρῶν) preserved in P46, א, A, and B within a c. \
          50-51 CE letter." }
    , { readingId? := none
        readingLabel := "Acts 9:23-26 and Galatians 1:17-18 narrate an identical uncompacted chronological sequence without literary compression"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Acts 9 omits Paul's sojourn in Arabia and compresses his Damascus stay into 'many days' \
          before Jerusalem, whereas Gal 1:17-18 explicitly inserts Arabia and a three-year interval, \
          requiring recognition of narrative compression in Acts rather than flat chronological \
          identity." }
    ]
  frictionResolutionSummary :=
    "Acts 9, Galatians 1, and c. 50-51 CE 1 Thessalonians 1 exhibit independent narrative and \
    epistolary lines converging on Paul's hostile-persecutor reversal and early resurrection \
    proclamation without flattening genuine chronological compression between Acts 9 and Gal 1. \
    The formal testimony theorem separates a single echoed group claim from genuinely independent \
    interviews whenever more than one independent witness reports."
  formalWitnessTheorem :=
    `DDF.History.HistoricalInferenceAndBayesianTestimony.group_claim_vs_interviews

private def gamalielRestraintAndHerodAntiApotheosis : PhilologicalDossier where
  dossierId := "PHIL.ECE.029"
  hingeOrDomain := "Civic anti-coercion restraint, anti-apotheosis polemic, and Josephus historical convergence"
  title := "Gamaliel's anti-theomachoi restraint (Acts 5:33-42) and Herod Agrippa I's Caesarean death (Acts 12:1-24)"
  sourceIds :=
    [ "SRC.SE7.ACTS.5.33-42"
    , "SRC.SE7.ACTS.12.1-24"
    ]
  language := .greek
  originalPhrase :=
    "ἐάσατε αὐτούς· ὅτι ἐὰν ᾖ ἐξ ἀνθρώπων ἡ βουλὴ αὕτη ἢ τὸ ἔργον τοῦτο, καταλυθήσεται· εἰ δὲ ἐκ θεοῦ ἐστιν, οὐ δυνήσεσθε καταλῦσαι αὐτούς, μήποτε καὶ θεομάχοι εὑρεθῆτε / θεοῦ φωνὴ καὶ οὐκ ἀνθρώπου ... γενόμενος σκωληκόβρωτος ἐξέψυξεν"
  transliteration :=
    "easate autous; hoti ean ēi ex anthrōpōn hē boulē hautē ē to ergon touto, katalythēsetai; ei de ek theou estin, ou dynēsesthe katalysai autous, mēpote kai theomachoi heurethēte / theou phōnē kai ouk anthrōpou ... genomenos skōlēkobrōtos exepsyxen"
  morphologicalAndSyntacticAnalysis :=
    "In Acts 5:38-39 the Pharisaic jurist Gamaliel counters the Sanhedrin's lethal rage (5:33) \
    with aorist active imperative ἐάσατε αὐτούς ('leave them alone') grounded in a two-sided \
    Greek conditional asymmetry: third-class ἐὰν ᾖ ('if it should be of human origin') takes \
    future passive καταλυθήσεται ('it will come to nothing'), whereas first-class εἰ δὲ ἐκ θεοῦ \
    ἐστιν ('if it is from God') warns οὐ δυνήσεσθε καταλῦσαι αὐτούς ('you will not be able to \
    overthrow them'), closing with NT hapax legomenon θεομάχοι ('fighters against God', classical \
    Greek motif from Euripides Bacchae and 2 Macc 7:19). Crucially, the narrative immediately \
    notes in v. 40 that even while accepting Gamaliel's restraint against execution, the council \
    flogged (δείραντες) and threatened the apostles before releasing them. In Acts 12:22-24 \
    imperfect ἐπεφώνει reports the Caesarean crowd's acclamation of Herod Agrippa I, θεοῦ φωνὴ \
    καὶ οὐκ ἀνθρώπου ('a god's voice and not a human's!'). Accepting divine praise without giving \
    glory to God triggers immediate judgment (παραχρῆμα ... ἐπάταξεν ἄγγελος κυρίου), using \
    compound NT hapax σκωληκόβρωτος ('eaten by worms', compare Antiochus IV in 2 Macc 9:9) and \
    aorist ἐξέψυξεν ('breathed his last'), sharply contrasted in v. 24 with imperfect verbs for \
    God's word: ηὔξανεν καὶ ἐπληθύνετο ('kept growing and multiplying')."
  secondTempleAndManuscriptEvidence :=
    "At Acts 5:33-42, P45 (extant at 5:30-39), Sinaiticus (א, 01), Alexandrinus (A, 02), and \
    Vaticanus (B, 03) preserve Gamaliel's speech including the mention of Theudas before Judas \
    the Galilean (5:36-37, standing in recognized chronological tension with Josephus Antiquities \
    20.97-99, which dates Theudas under procurator Fadus c. 44-46 CE). Codex Bezae (D, 05) \
    expands 5:38-39 rhetorically ('without defiling your hands ... neither you nor kings nor \
    tyrants can overthrow them'). At Acts 12:1-24, P45 (extant at 12:1-5, 13-22), א, A, B, and \
    D preserve Peter's escape and Herod's Caesarean death (in 12:24 B reads τοῦ κυρίου where א, \
    A, and D read τοῦ θεοῦ). Externally, Josephus (Antiquities 19.343-350) independently places \
    Herod Agrippa I's sudden fatal illness in Caesarea (44 CE) immediately after crowd acclamation \
    as a god, while differing on circumstantial details (Josephus describes a silver garment, an \
    owl omen, and five days of abdominal pain rather than immediate παραχρῆμα strike and \
    σκωληκόβρωτος)."
  readingVerdicts :=
    [ { readingId? := some "R.SE7.ACTS5.GAMALIEL_ANTI_COERCION_RESTRAINT"
        readingLabel := "Gamaliel advises the council to leave the apostles alone lest they fight against God"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly anchored in ἐάσατε αὐτούς, the third-class vs. first-class conditional \
          contrast (καταλυθήσεται / οὐ δυνήσεσθε καταλῦσαι), and hapax θεομάχοι across P45, א, \
          A, and B." }
    , { readingId? := some "R.SE7.ACTS12.ANTI_APOTHEOSIS_AND_JOSEPHUS_CONVERGENCE"
        readingLabel := "Acts links Herod Agrippa I's sudden death in Caesarea to accepting divine acclaim, matching Josephus's outline"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in Acts 12:22-24 (P45, א, A, B, D) and independent convergence in \
          main 44 CE Caesarean outline with Josephus Antiquities 19.343-350, while honestly \
          registering differences in medical and circumstantial details." }
    , { readingId? := none
        readingLabel := "Gamaliel's conditional in Acts 5:38-39 establishes historical survival as an infallible truth test or fully halted council violence"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Gamaliel speaks as a prudent Pharisaic councilor advocating judicial restraint against \
          lethal suppression, not as an omniscient oracle, and v. 40 explicitly records that the \
          Sanhedrin still flogged the apostles immediately afterward." }
    ]
  frictionResolutionSummary :=
    "Acts 5:38-39 counsels restraint against violent suppression of rival religious movements \
    lest rulers become θεομάχοι, while Acts 12:22-24 rejects royal self-deification with external \
    outline convergence in Josephus (Antiquities 19.343-350). The formal divided-council theorem \
    proves that neutral harm-floor law permits pluralism across rival views while showing that \
    any positive oath-enforcement penalty violates civic neutrality."
  formalWitnessTheorem :=
    `DDF.LawAndEthics.FreedomOfConscienceAndCivicPluralism.DividedCouncil.neutral_harm_floor_pluralism

private def epistolaryRestorativeDisciplineAccountabilityAndCoheirHonor : PhilologicalDossier where
  dossierId := "PHIL.ECE.030"
  hingeOrDomain := "Bounded restorative discipline, public house-church accountability, multi-witness trust, and co-heir household honor"
  title := "Restorative sufficiency (2 Cor 2:5-11), public house address (Phlm 1-7), multi-witness trust (3 John 12-15), and co-heir honor (1 Pet 3:1-7)"
  sourceIds :=
    [ "SRC.SE8.2COR.2.5-11"
    , "SRC.SE8.PHLM.1-7"
    , "SRC.SE8.3JOHN.12-15"
    , "SRC.SE8.1PET.3.1-7"
    ]
  language := .greek
  originalPhrase :=
    "ἱκανὸν τῷ τοιούτῳ ἡ ἐπιτιμία αὕτη ... κυρῶσαι εἰς αὐτὸν ἀγάπην / τῇ κατ᾽ οἶκόν σου ἐκκλησίᾳ / Δημητρίῳ μεμαρτύρηται ὑπὸ πάντων καὶ ὑπὸ αὐτῆς τῆς ἀληθείας ... στόμα πρὸς στόμα / συνοικοῦντες κατὰ γνῶσιν ... ἀπονέμοντες τιμήν, ὡς καὶ συγκληρονόμοις χάριτος ζωῆς εἰς τὸ μὴ ἐγκόπτεσθαι τὰς προσευχὰς ὑμῶν"
  transliteration :=
    "hikanon tōi toioutōi hē epitimia hautē ... kyrōsai eis auton agapēn / tēi kat' oikon sou ekklēsiai / Dēmētriōi memartyrētai hypo pantōn kai hypo autēs tēs alētheias ... stoma pros stoma / synoikountes kata gnōsin ... aponemontes timēn, hōs kai synklēronomois charitos zōēs eis to mē enkoptesthai tas proseuchas hymōn"
  morphologicalAndSyntacticAnalysis :=
    "Four New Testament epistles specify concrete structural accountability inside assemblies \
    and households. In 2 Cor 2:6-11 Paul bounds communal censure using predicate adjective \
    ἱκανόν ('sufficient') with NT hapax ἐπιτιμία ('formal censure/penalty') imposed by the \
    majority (ὑπὸ τῶν πλειόνων), instructing the church to forgive (χαρίσασθαι), console \
    (παρακαλέσαι), and formally ratify love using legal aorist infinitive κυρῶσαι ('confirm by \
    public resolution', v. 8), lest excessive grief swallow the offender and Satan outwit \
    (πλεονεκτηθῶμεν, v. 11) the assembly through punitive unforgivingness. In Phlm 1-2 Paul \
    intentionally widens his appeal regarding Onesimus beyond a private patron-client note by \
    addressing Apphia the sister, Archippus the fellow soldier (συστρατιώτῃ), and τῇ κατ᾽ \
    οἶκόν σου ἐκκλησίᾳ ('the assembly in your house'), placing Philemon's conduct under audible \
    communal witness alongside fellowship in faith (κοινωνία τῆς πίστεώς σου, v. 6). In 3 John \
    12-15, directly countering Diotrephes' unilateral exclusions (vv. 9-10), perfect passive \
    μεμαρτύρηται joins three witnesses for Demetrius (ὑπὸ πάντων, ὑπὸ αὐτῆς τῆς ἀληθείας, and \
    ἡμεῖς δὲ μαρτυροῦμεν), followed by LXX Num 12:8's face-to-face idiom στόμα πρὸς στόμα (v. \
    14) and personal greetings κατ᾽ ὄνομα ('by name', v. 15). In 1 Pet 3:7, following asymmetric \
    household exhortations to wives (vv. 1-6), husbands are bound by imperatival participles \
    συνοικοῦντες κατὰ γνῶσιν ('living together according to understanding') and NT hapax \
    ἀπονέμοντες τιμήν ('bestowing honor') upon wives named συγκληρονόμοις χάριτος ζωῆς \
    ('co-heirs of the grace of life'), reinforced by the stark consequence clause εἰς τὸ μὴ \
    ἐγκόπτεσθαι τὰς προσευχὰς ὑμῶν ('so that your prayers may not be hindered/cut off')."
  secondTempleAndManuscriptEvidence :=
    "At 2 Cor 2:5-11, P46, Sinaiticus (א, 01), Alexandrinus (A, 02, fully extant here before \
    its lacuna begins at 2 Cor 4:13), and Vaticanus (B, 03) agree completely on ἱκανόν, \
    ἐπιτιμία, χαρίσασθαι, and κυρῶσαι ἀγάπην. At Phlm 1-7, Sinaiticus (א), Alexandrinus (A), \
    and Claromontanus (D, 06) solidly attest the public house-assembly address and Ἀπφίᾳ τῇ \
    ἀδελφῇ (against later τῇ ἀγαπητῇ; Vaticanus B lacks Philemon and P46 breaks off prior to \
    Philemon; in v. 6 א and D* read ἐν ἡμῖν while A and C read ἐν ὑμῖν). At 3 John 12-15, א, \
    A, and B unanimously preserve Demetrius's threefold commendation and closing greetings. At \
    1 Pet 3:1-7, P72, א, A, and B unanimously attest the command to honor wives lest prayer be \
    hindered; א and B read dative συγκληρονόμοις (NA28, 'as to co-heirs') whereas P72 and A \
    read nominative συγκληρονόμοι ('as being co-heirs together'), affirming joint inheritance \
    of the grace of life under either grammatical case."
  readingVerdicts :=
    [ { readingId? := some "R.SE8.2COR2.RESTORATIVE_BOUND"
        readingLabel := "Once majority censure is enough, the assembly must forgive and publicly reaffirm love"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in ἱκανὸν ... ἡ ἐπιτιμία, χαρίσασθαι, παρακαλέσαι, legal ratification \
          verb κυρῶσαι ἀγάπην, and ἵνα μὴ πλεονεκτηθῶμεν across P46, א, A, and B." }
    , { readingId? := some "R.SE8.PHLM1.PUBLIC_ACCOUNTABILITY"
        readingLabel := "Addressing Apphia, Archippus, and the house assembly places the request for Onesimus before the whole congregation"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly follows the explicit epistolary salutation naming Apphia, Archippus, and τῇ \
          κατ᾽ οἶκόν σου ἐκκλησίᾳ (vv. 1-2) across א, A, and D." }
    , { readingId? := some "R.SE8.3JOHN12.MULTI_WITNESS_TRUST"
        readingLabel := "Demetrius is commended by multiple witnesses, and the elder prefers face-to-face speech and greetings by name"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly anchored in the threefold witness clause of v. 12 (ὑπὸ πάντων, ὑπὸ αὐτῆς τῆς \
          ἀληθείας, ἡμεῖς δὲ μαρτυροῦμεν), στόμα πρὸς στόμα (v. 14), and κατ᾽ ὄνομα (v. 15) in \
          א, A, and B." }
    , { readingId? := some "R.SE8.1PET3.COHEIR_DIGNITY"
        readingLabel := "Husbands are bound to live with wives according to knowledge and honor them as co-heirs lest prayer be hindered"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in συνοικοῦντες κατὰ γνῶσιν, hapax ἀπονέμοντες τιμήν, shared \
          συγκληρονόμοις / συγκληρονόμοι χάριτος ζωῆς, and εἰς τὸ μὴ ἐγκόπτεσθαι τὰς προσευχὰς \
          ὑμῶν across P72, א, A, and B, while noting the asymmetric household frame of 3:1-6." }
    , { readingId? := none
        readingLabel := "1 Peter 3:7's phrase ὡς ἀσθενεστέρῳ σκεύει ('as a weaker vessel') asserts moral or spiritual inferiority of women"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "The comparative phrase stands syntactically inside an exhortation to bestow honor \
          (ἀπονέμοντες τιμήν) and is immediately balanced by equal spiritual standing \
          (συγκληρονόμοις χάριτος ζωῆς); reading physical or social vulnerability as spiritual \
          inferiority conflicts with the verse's own co-heir predicate." }
    ]
  frictionResolutionSummary :=
    "Across 2 Corinthians 2, Philemon 1, 3 John 12-15, and 1 Peter 3:7, epistolary accountability \
    pairs bounded restorative discipline with public house-church transparency, multi-witness \
    corroboration, and direct spiritual consequences for dishonoring co-heirs. The formal \
    independent-charter theorem proves that an institutional charter breaks capture while omitting \
    any single safeguard permits a best-reply failure that suppresses records or civil dispatch."
  formalWitnessTheorem :=
    `DDF.CorruptionAndFormation.InstitutionalSinAndStructuralCapture.independent_charter_and_minimal_failures

private def volitionalCreationIncarnationalSolidarityAndDeferredVindication : PhilologicalDossier where
  dossierId := "PHIL.ECE.031"
  hingeOrDomain := "Volitional creation contingency, incarnational solidarity in suffering, and deferred divine vindication"
  title := "Creation by sovereign will (Rev 4:8-11), mortal solidarity (Heb 2:9-18), and the fifth-seal lament (Rev 6:9-11)"
  sourceIds :=
    [ "SRC.NT.CR.REV.4.8-11"
    , "SRC.NT.CR.HEB.2.9-18"
    , "SRC.SE8.REV.6.9-11"
    ]
  language := .greek
  originalPhrase :=
    "σὺ ἔκτισας τὰ πάντα καὶ διὰ τὸ θέλημά σου ἦσαν καὶ ἐκτίσθησαν / παραπλησίως μετέσχεν τῶν αὐτῶν ... ἐν ᾧ γὰρ πέπονθεν αὐτὸς πειρασθείς, δύναται τοῖς πειραζομένοις βοηθῆσαι / Ἕως πότε, ὁ δεσπότης ὁ ἅγιος καὶ ἀληθινός, οὐ κρίνεις καὶ ἐκδικεῖς τὸ αἷμα ἡμῶν ... ἵνα ἀναπαύσονται ἔτι χρόνον μικρόν"
  transliteration :=
    "sy ektisas ta panta kai dia to thelēma sou ēsan kai ektisthēsan / paraplēsiōs meteschen tōn autōn ... en hōi gar peponthen autos peirastheis, dynatai tois peirazomenois boēthēsai / Heōs pote, ho despotēs ho hagios kai alēthinos, ou krineis kai ekdikeis to haima hēmōn ... hina anapausontai eti chronon mikron"
  morphologicalAndSyntacticAnalysis :=
    "In Rev 4:8-11 the Trisagion acclaims κύριος ὁ θεὸς ὁ παντοκράτωρ ('Lord God Almighty') and \
    grounds universal creation directly in deliberate personal agency: aorist active σὺ ἔκτισας \
    τὰ πάντα followed by causal διά with accusative τὸ θέλημά σου ('because of / by your will'), \
    governing imperfect ἦσαν ('they existed') and aorist passive ἐκτίσθησαν ('and were created'), \
    rejecting blind necessity or eternal self-existence of created things. In Heb 2:9-18 Jesus \
    tastes death for everyone (ὑπὲρ παντὸς γεύσηται θανάτου, v. 9) by genuinely sharing human \
    mortality: while the children have shared (perfect κεκοινώνηκεν) blood and flesh, Jesus \
    likewise partook (adverb παραπλησίως + aorist μετέσχεν) of the same in order to nullify \
    (καταργήσῃ) the one holding death's power and release (ἀπαλλάξῃ) those enslaved by fear of \
    death (vv. 14-15). Verse 18 seals this incarnational solidarity with perfect active πέπονθεν \
    and aorist passive participle πειρασθείς: 'because he himself has suffered when tested, he \
    is able to run to the aid (βοηθῆσαι) of those being tested.' In Rev 6:9-11 the souls of \
    witnesses violently slain (perfect passive participle ἐσφαγμένων, echoing the slain Lamb of \
    5:6) cry from beneath the altar with the lament-psalm question Ἕως πότε, ὁ δεσπότης ὁ ἅγιος \
    καὶ ἀληθινός, οὐ κρίνεις καὶ ἐκδικεῖς τὸ αἷμα ἡμῶν ('how long, holy and true Sovereign, \
    until you judge and vindicate our blood?', echoing Gen 4:10 and LXX Ps 78:5, 10). Rather \
    than licensing human vigilante reprisal, v. 11 gives white robes and instructs them ἵνα \
    ἀναπαύσονται ἔτι χρόνον μικρόν ('to rest yet a little time') until the number of fellow \
    slain servants is complete."
  secondTempleAndManuscriptEvidence :=
    "At Rev 4:8-11, Sinaiticus (א, 01), Alexandrinus (A, 02), and Codex 046 transmit Rev 4 \
    (Codex Vaticanus B and Codex Ephraemi C lack Rev 4); in 4:11 א, A, 1611, and 2053 attest \
    imperfect ἦσαν (NA28) over Majority present εἰσίν, while causal διὰ τὸ θέλημά σου is \
    unanimous. At Heb 2:9-18, P46 (c. 200 CE), א, A, B, C, and Claromontanus (D, 06) solidly \
    attest χάριτι θεοῦ ('by the grace of God') in v. 9 and the complete solidarity sequence of \
    vv. 14-18; a well-known minority variant χωρὶς θεοῦ ('apart from God') in v. 9 appears in \
    0243, 1739*, and several patristic citations (Origen, Ambrose, Jerome, Theodore of \
    Mopsuestia). At Rev 6:9-11, Alexandrinus (A, principal uncial for Revelation), Sinaiticus \
    (א), and Ephraemi (C) solidly attest the fifth-seal lament, future middle ἀναπαύσονται, \
    and Koine spelling ἀποκτέννεσθαι (A and א read passive πληρωθῶσιν in NA28 over C's active \
    πληρώσωσιν; Vaticanus B lacks Revelation and P47 begins at 9:10)."
  readingVerdicts :=
    [ { readingId? := some "R.CR.REV4.VOLITIONAL_CREATION_CONTINGENCY"
        readingLabel := "All things exist and were created by the sovereign will of the Lord God Almighty"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in σὺ ἔκτισας τὰ πάντα and unanimous causal διὰ τὸ θέλημά σου \
          governing ἦσαν καὶ ἐκτίσθησαν across א, A, and 046." }
    , { readingId? := some "R.CR.HEB2.INCARNATIONAL_SOLIDARITY_HORRORS"
        readingLabel := "Incarnational solidarity in mortal blood and testing to break death's terror and aid sufferers"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by παραπλησίως μετέσχεν (2:14), καταργήσῃ and ἀπαλλάξῃ (2:14-15), \
          and πέπονθεν αὐτὸς πειρασθείς ... τοῖς πειραζομένοις βοηθῆσαι (2:18) across P46, א, A, \
          B, C, and D." }
    , { readingId? := some "R.SE8.REV6.DEFERRED_DIVINE_VINDICATION"
        readingLabel := "The slaughtered witnesses' cry echoes lament psalms and leaves judgment to the sovereign Lord's timing"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly tracks Ἕως πότε, ὁ δεσπότης ... οὐ κρίνεις καὶ ἐκδικεῖς τὸ αἷμα ἡμῶν and \
          the restorative pause ἵνα ἀναπαύσονται ἔτι χρόνον μικρόν across A, א, and C." }
    , { readingId? := none
        readingLabel := "Minority reading χωρὶς θεοῦ ('apart from God', 0243, 1739*, Origen) replaces χάριτι θεοῦ as the secure original text of Hebrews 2:9"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Despite notable patristic currency in Origen and 1739*, χωρὶς θεοῦ lacks support in \
          P46 and every primary fourth- and fifth-century uncial (א, A, B, C, D), leaving χάριτι \
          θεοῦ the strongly attested critical reading." }
    ]
  frictionResolutionSummary :=
    "Revelation 4 grounds all contingent existence in God's deliberate personal will, Hebrews 2 \
    joins sovereign power to incarnational participation in mortal suffering and testing, and \
    Revelation 6 entrusts martyred blood to divine vindication rather than human retaliation. In \
    the formal attributes theorem, whenever a faithful divine will is anchored in a pure and \
    stable moral nature, omnibenevolence follows rigorously across every accessible world."
  formalWitnessTheorem :=
    `DDF.Theology.ClassicalAttributesCoherence.benevolence_of_faithful_will

private def markFiveTalithaKoum : PhilologicalDossier where
  dossierId := "PHIL.ECE.032"
  hingeOrDomain := "Aramaic healing speech (Talitha koum/koumi), feminine imperative qūmī, and Markan translation expansion"
  title := "Aramaic Talitha koum / koumi and Mark's Greek expansion soi legō in Mark 5:41"
  sourceIds :=
    [ "SRC.SE6.MARK.5.25-34"
    , "SRC.HIS.SINAITICUS.VATICANUS"
    ]
  language := .aramaic
  originalPhrase :=
    "ταλιθα κουμ [κουμι], ὅ ἐστιν μεθερμηνευόμενον· τὸ κοράσιον, σοὶ λέγω, ἔγειρε"
  transliteration :=
    "talitha koum [koumi], ho estin methermēneuomenon: to korasion, soi legō, egeire"
  morphologicalAndSyntacticAnalysis :=
    "Mark 5:41 transmits a two-word Aramaic command spoken to Jairus's daughter: ταλιθα \
    transliterates feminine singular emphatic טְלִיתָא (ṭəlîtāʾ, 'young girl / maiden', used \
    vocatively), followed by the Peal 2nd-person feminine singular imperative of קום (qûm, 'rise, \
    get up'). In written Aramaic morphology the 2fs imperative is קוּמִי (qūmī, ending in -ī), \
    whereas spoken Western / Galilean Aramaic frequently apocopated unaccented final -ī in \
    pronunciation to qūm (קוּם), explaining why Greek manuscripts divide cleanly between κουμ and \
    κουμι. Immediately after ὅ ἐστιν μεθερμηνευόμενον ('which is translated'), Mark renders the \
    command into Greek as τὸ κοράσιον, σοὶ λέγω, ἔγειρε ('Little girl, I say to you, arise'), \
    inserting the explanatory Greek expansion σοὶ λέγω ('I say to you'), which has no lexical \
    counterpart in the two-word Aramaic phrase ṭəlîtāʾ qūm(ī)."
  secondTempleAndManuscriptEvidence :=
    "Bound to Mark 5's Jairus-intercalation anchor (SRC.SE6.MARK.5.25-34, nested inside Mark \
    5:21-43) and major uncials (SRC.HIS.SINAITICUS.VATICANUS). Extant Greek witnesses collate \
    across the final vowel of the Aramaic imperative: Sinaiticus (א, 01), Vaticanus (B, 03), \
    Ephraemi (C, 04), and critical edition NA28 read the apocopated form κουμ, whereas \
    Alexandrinus (A, 02), Bezae (D, 05, with assimilated ταβιθα κουμι), and the Majority text \
    preserve the full morphological 2fs ending κουμι (P45 is not extant at Mark 5:41). Across \
    both transliteration spellings, Greek witnesses preserve Mark's parenthetical gloss including \
    σοὶ λέγω, showing idiomatic Greek rendering rather than word-for-word literalism."
  readingVerdicts :=
    [ { readingId? := none
        readingLabel := "Aramaic 2fs imperative qūmī (apocopated to qūm in speech) with Mark's idiomatic Greek expansion σοὶ λέγω"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Accounts cleanly for both the κουμ (apocopated colloquial pronunciation) and κουμι \
          (full morphological 2fs spelling) manuscript streams while accurately identifying σοὶ \
          λέγω as Mark's Greek explanatory addition." }
    , { readingId? := none
        readingLabel := "Treating Mark's σοὶ λέγω as a literal translation of a lost third Aramaic word in 5:41"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Every extant Greek witness transmits only the two-word Aramaic command ταλιθα κουμ[ι]; \
          positing an unattested Aramaic equivalent behind σοὶ λέγω adds a speculative \
          retroversion where idiomatic Markan translation expansion suffices." }
    ]
  frictionResolutionSummary :=
    "Mark 5:41 preserves authentic Western Aramaic feminine imperative morphology (κουμ/κουμι for \
    qūmī) alongside Mark's non-literal Greek translation expansion σοὶ λέγω, confirming early \
    bilingual memory without requiring mechanical word-for-word translation."
  formalWitnessTheorem := `DDF.IdentityAndFinality.all_three_routes_satisfy_same_bearer

private def markSevenEphphatha : PhilologicalDossier where
  dossierId := "PHIL.ECE.033"
  hingeOrDomain := "Aramaic healing speech (Ephphatha), passive/reflexive p-t-ḥ vs. Hebrew Niphal, and Greek passive constraint"
  title := "Aramaic Ephphatha (passive/reflexive p-t-ḥ vs. Hebrew Niphal) constrained by dianoichthēti in Mark 7:34"
  sourceIds :=
    [ "SRC.SE6.MARK.7.24-30"
    , "SRC.HIS.SINAITICUS.VATICANUS"
    ]
  language := .aramaic
  originalPhrase :=
    "εφφαθα, ὅ ἐστιν διανοίχθητι"
  transliteration :=
    "ephphatha, ho estin dianoichthēti"
  morphologicalAndSyntacticAnalysis :=
    "In Mark 7:34 Jesus addresses a deaf man with a speech impediment using the transliterated \
    Semitic imperative εφφαθα, immediately glossed by Mark with the Greek 2sg aorist passive \
    imperative διανοίχθητι ('be opened!'). Semitic philology compares two morphological analyses \
    of εφφαθα from root p-t-ḥ ('open'): (1) an Aramaic passive/reflexive imperative (Ethpeel \
    ʾetpətaḥ or Ethpaal ʾetpattaḥ), where regressive assimilation of prefix t to the following \
    labial p yields ʾeppaṯaḥ / ʾeppataḥ (parallel to assimilated passive stems in Western Aramaic \
    and Syriac); versus (2) a proposed Hebrew Niphal imperative (hippātaḥ / hippātēaḥ, argued by \
    S. Morag, JSS 17, 1972, 198-202), which explains geminated -pp- directly without invoking \
    t-to-p assimilation. Regardless of whether the phonological form derives from assimilated \
    Aramaic Ethpeel/Ethpaal or Hebrew Niphal, Mark's explicit passive Greek gloss διανοίχθητι \
    firmly constrains the meaning and voice to a passive/inchoative command ('be opened')."
  secondTempleAndManuscriptEvidence :=
    "Bound to the immediately preceding Mark 7 healing-cycle anchor (SRC.SE6.MARK.7.24-30) and \
    major uncials (SRC.HIS.SINAITICUS.VATICANUS). Extant primary witnesses Sinaiticus (א, 01), \
    Vaticanus (B, 03), Alexandrinus (A, 02), Washingtonianus (W, 032), and critical edition NA28 \
    attest εφφαθα alongside ὅ ἐστιν διανοίχθητι, while Codex Bezae (D, 05) exhibits minor vowel \
    assimilation (εφφεθα) while retaining the same passive gloss. Preserving both the Aramaic \
    Ethpeel/Ethpaal derivation and Morag's Hebrew Niphal proposal keeps the Semitic phonology \
    transparent at Stage 1 while fixing voice and sense through Mark's Greek translation."
  readingVerdicts :=
    [ { readingId? := none
        readingLabel := "Aramaic passive/reflexive imperative of root p-t-ḥ (Ethpeel/Ethpaal with t-to-p assimilation), constrained to 'be opened' by διανοίχθητι"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Coheres with Mark's wider Aramaic transliterations (5:41; 14:36; 15:34) via documented \
          prefix t-assimilation in Aramaic passive/reflexive stems, with Mark's διανοίχθητι \
          anchoring passive meaning." }
    , { readingId? := none
        readingLabel := "Proposed Hebrew Niphal imperative of p-t-ḥ (hippātaḥ, Morag 1972) yielding passive 'be opened'"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly accounts for geminated -pp- in Greek εφφαθα without t-assimilation and matches \
          the passive semantics constrained by διανοίχθητι, remaining a genuine Semitic derivation \
          rival alongside Aramaic Ethpeel/Ethpaal." }
    ]
  frictionResolutionSummary :=
    "Mark 7:34's εφφαθα leaves the exact Semitic stem derivation open between assimilated Aramaic \
    Ethpeel/Ethpaal and Hebrew Niphal (Morag 1972), while Mark's explicit Greek gloss διανοίχθητι \
    rigorously constrains its semantic force to a passive healing command ('be opened')."
  formalWitnessTheorem := `DDF.IdentityAndFinality.all_three_routes_satisfy_same_bearer

/-- Thirty-three primary-language philological dossiers covering creation anthropology, Jubilee
economics, covenantal choice, divine council justice, royal Christology, vindication, divine
character, non-retaliation, ecclesial authority, civic limits, household mutuality,
anti-coverup governance, scriptural inspiration, participatory renewal, prophetic accountability
and protest lament, synoptic safeguarding, witness convergence, epistolary restoration,
apocalyptic sovereignty, and Markan Aramaic healing commands. -/
def philologyEcclesiologyCreationEthicsDossiers : List PhilologicalDossier :=
  [ gardenAllyAndKinship
  , jubileeReleaseAndTenure
  , nearCommandAndChoice
  , divineCouncilAndWeakRescue
  , royalOracleAndMelchizedek
  , isaianicThroneNames
  , jobLivingVindicator
  , reluctantAfflictionAndHolyMercy
  , nonRetaliationAndMercy
  , petrineRockAndGatesOfDeath
  , lukanCrossPrayerAndToday
  , civicMandateVsBeastEmpire
  , mutualSubmissionAndBaptismalUnity
  , nonDomineeringEldersAndDiscipline
  , scripturalBreathAndDivineParticipation
  , unjustDecreesScribalFalsehoodAndCorruptLeadership
  , landMonopolyWarAtrocitiesAndVulnerableProtection
  , conditionalProphecyAccountabilityAndRestitution
  , persuasiveBetrothalAsymmetricMercyAndEnemyInclusion
  , ecologicalAndBodilyRestorationInIsaiahAndJoel
  , canonicalProtestLamentInLamentationsAndHabakkuk
  , unquenchableFireAndUnforgivableRefusal
  , resistedWillAndRefusalOfCoercedKingship
  , childSafeguardingAndNonReciprocalDisabilityInclusion
  , gospelLamentOfAbandonmentAndUnrebukedDelayGrief
  , womenFirstWitnessesAndApostolicDisbeliefAtTomb
  , shoreBreakfastHospitalityAndResurrectionContinuity
  , hostilePersecutorConversionTimelineAndEarlyKerygma
  , gamalielRestraintAndHerodAntiApotheosis
  , epistolaryRestorativeDisciplineAccountabilityAndCoheirHonor
  , volitionalCreationIncarnationalSolidarityAndDeferredVindication
  , markFiveTalithaKoum
  , markSevenEphphatha
  , { dossierId := "PHIL.ECE.034"
      hingeOrDomain := "Filial instruction and wisdom"
      title := "Discipline that bears fruit and testing that produces endurance"
      sourceIds :=
        [ "SRC.NT.CR.HEB.12.1-11",
          "SRC.NT.JAS.1.2-5",
          "SRC.OT.WP.PROV.22.6",
          "SRC.SE3.PROV.1.1-6" ]
      language := .greek
      originalPhrase := "εἰς παιδείαν ὑπομένετε … καρπὸν εἰρηνικὸν … τὸ δοκίμιον ὑμῶν τῆς πίστεως … חֲנֹךְ לַנַּעַר"
      transliteration := "eis paideian hypomenete … karpon eirēnikon … to dokimion hymōn tēs pisteōs … ḥănōk lannaʿar"
      morphologicalAndSyntacticAnalysis :=
        "Hebrews 12:7 admits indicative or imperative inflection for ὑπομένετε. The purpose phrase εἰς παιδείαν, the comparison with fathers, and the later fruit for those trained specify a filial end. James makes the testing of faith the subject of κατεργάζεται and asks the hearer who lacks wisdom to ask God. The Hebrew imperative חֲנֹךְ addresses a trainer. The ensuing saying about old age is a wisdom maxim."
      secondTempleAndManuscriptEvidence :=
        "Hebrews quotes Greek Proverbs 3:11-12. At 12:7 P46^c supplies the material missed by P46* across 12:6b-7a. Proverbs 22:6 has עַל־פִּי דַרְכּוֹ, allowing discussion of what the youth's way denotes. Its genre differs from a covenant oath."
      readingVerdicts :=
        [ { readingId? := some "R.CR.HEB12.FORMATIVE_PEDAGOGY_NON_SADISTIC"
            readingLabel := "The stated end of discipline is formative"
            status := .linguisticallyAdmissible
            grammaticalReason := "The participle γεγυμνασμένοις identifies those trained by it and v. 11 calls the ensuing fruit peaceful." },
          { readingId? := some "R.ER.JAS1.FORMATIVE_ENDURANCE"
            readingLabel := "Testing of faith produces endurance"
            status := .linguisticallyAdmissible
            grammaticalReason := "James 1:3 explicitly joins δοκίμιον with the verb κατεργάζεται and object ὑπομονήν." },
          { readingId? := some "R.OTWP.PROV22.WISDOM_MAXIM_FORMATION"
            readingLabel := "Training shapes a course into old age"
            status := .linguisticallyAdmissible
            grammaticalReason := "The saying moves from an imperative addressed to the educator to a generalized future about the learner." },
          { readingId? := some "R.OTWP.PROV22.IRONIC_INDULGENCE_WARNING"
            readingLabel := "The youth's way is an ironic warning about indulgence"
            status := .linguisticallyConstrained
            grammaticalReason := "עַל־פִּי דַרְכּוֹ allows attention to the youth's bent. Irony depends on a larger literary judgment." },
          { readingId? := some "R.PHIL.ECE034.R1"
            readingLabel := "Filial discipline makes suffering for its own sake the Father's aim"
            status := .linguisticallyRuledOut
            grammaticalReason := "Hebrews specifies benefit, sharing holiness, and peaceful fruit as ends in vv. 10-11." },
          { readingId? := some "R.PHIL.ECE034.R2"
            readingLabel := "The proverb guarantees the later conduct of every individual pupil"
            status := .linguisticallyRuledOut
            grammaticalReason := "The imperative and conventional maxim describe training and its characteristic course. There is no oath, universal quantifier, or promise to each teacher." } ]
      frictionResolutionSummary := "Grief and the later yield of training are distinguished. The proverb instructs a teacher and allows differences among pupils."
      formalWitnessTheorem := `DDF.UnifiedReality.MindBioAndFormation.ImageConscienceApplauseAndTheosis.participatory_growth }
  , { dossierId := "PHIL.ECE.035"
      hingeOrDomain := "Participation and created likeness"
      title := "Being transformed and renewed after the Creator's image"
      sourceIds :=
        [ "SRC.NT.PAUL.2COR.3.17-18.4.4-18",
          "SRC.NT.PAUL.COL.3.1-17",
          "SRC.HISC.IRENAEUS.VISION.GROWTH",
          "SRC.HISC.THEOPHILUS.AUTOL2.25",
          "SRC.HIS.ATHANASIUS.DEINC",
          "SRC.HIS.IRENAEUS.ADVHAER",
          "SRC.HISC.GREGORY.HOMOPIF.2.16" ]
      language := .greek
      originalPhrase := "μεταμορφούμεθα … ἀπὸ δόξης εἰς δόξαν … τὸν ἀνακαινούμενον … κατ᾽ εἰκόνα τοῦ κτίσαντος αὐτόν"
      transliteration := "metamorphoumetha … apo doxēs eis doxan … ton anakainoumenon … kat’ eikona tou ktisantos auton"
      morphologicalAndSyntacticAnalysis :=
        "The present passive μεταμορφούμεθα presents the community as undergoing transformation. The movement from glory to glory and the present passive participle ἀνακαινούμενον describe an unfolding change. Colossians distinguishes the renewed one from the creator named by the articular aorist participle. Either mirror sense of κατοπτριζόμενοι leaves the changing subject intact."
      secondTempleAndManuscriptEvidence :=
        "Irenaeus IV.20.7 relates human life to seeing God. IV.38.1-4 compares a recipient of perfection to an infant (νήπιος γὰρ ἦν). Theophilus II.25 moves from milk to solid food. Athanasius De incarnatione 54.3 predicates becoming human of the Word and being deified of the human plural. Gregory XVI distinguishes created and uncreated nature."
      readingVerdicts :=
        [ { readingId? := some "R.PAUL.2COR.3.17-18.4.4-18.BEHOLDING"
            readingLabel := "Beholding the Lord's glory accompanies change"
            status := .linguisticallyAdmissible
            grammaticalReason := "The middle participle can refer to looking in a mirror." },
          { readingId? := some "R.PAUL.2COR.3.17-18.4.4-18.REFLECTING"
            readingLabel := "The unveiled community can reflect glory"
            status := .linguisticallyAdmissible
            grammaticalReason := "The mirror verb can also denote reflecting, with the Lord as the source." },
          { readingId? := some "R.PAUL.COL.3.1-17.MUTUAL_FORMATION"
            readingLabel := "Renewal takes visible communal forms"
            status := .linguisticallyAdmissible
            grammaticalReason := "The singular new person of v. 10 leads into plural instructions for living together." },
          { readingId? := some "R.HIS.ATHANASIUS.DEINC.PARTICIPATORY_DEIFICATION"
            readingLabel := "Humans receive deification in the incarnate Word"
            status := .linguisticallyAdmissible
            grammaticalReason := "The purpose clause has a first plural passive verb with the human recipients as subject." },
          { readingId? := none
            readingLabel := "The participles determine an exact rate of growth"
            status := .linguisticallyConstrained
            grammaticalReason := "The verbal aspect presents a process without giving elapsed times or a metric." },
          { readingId? := some "R.PHIL.ECE035.R1"
            readingLabel := "The texts describe an already finished static perfection that excludes ongoing renewal"
            status := .linguisticallyRuledOut
            grammaticalReason := "The participle and the progression from glory to glory both present change within the life of those already addressed." },
          { readingId? := some "R.PHIL.ECE035.R2"
            readingLabel := "Deification makes the created recipient identical in essence with the uncreated giver"
            status := .linguisticallyRuledOut
            grammaticalReason := "The giver and the recipients have different grammatical roles. Gregory explicitly locates their difference in created and uncreated being." } ]
      frictionResolutionSummary := "The shared grammar supports participation and growth. A precise trajectory and its rate require a further model."
      formalWitnessTheorem := `DDF.UnifiedReality.MindBioAndFormation.ImageConscienceApplauseAndTheosis.participatory_growth }
  ]

theorem philologyEcclesiologyCreationEthics_ids_nodup :
    DDF.Sources.listNoDups
      (philologyEcclesiologyCreationEthicsDossiers.map PhilologicalDossier.dossierId) = true := by
  decide

theorem philologyEcclesiologyCreationEthics_count :
    philologyEcclesiologyCreationEthicsDossiers.length = 35 := by
  decide

theorem philologyEcclesiologyCreationEthics_has_pruning :
    0 < countPhilologyStatus philologyEcclesiologyCreationEthicsDossiers .linguisticallyRuledOut := by
  decide

theorem philologyEcclesiologyCreationEthics_status_counts :
    countPhilologyStatus philologyEcclesiologyCreationEthicsDossiers .linguisticallyRuledOut = 34 ∧
    countPhilologyStatus philologyEcclesiologyCreationEthicsDossiers .linguisticallyConstrained = 27 ∧
    countPhilologyStatus philologyEcclesiologyCreationEthicsDossiers .linguisticallyAdmissible = 94 := by
  decide

end DDF.Kernel
