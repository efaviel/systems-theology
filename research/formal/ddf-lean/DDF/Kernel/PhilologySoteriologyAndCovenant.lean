import DDF.Kernel.PhilologySchema

/-!
# Soteriology, Covenant, Grace, Governance, and Participation

Thirty-one primary-language philological dossiers (`PHIL.SC.001` through `PHIL.SC.031`)
analyzing Biblical Hebrew, Biblical Aramaic, and Koine Greek morphology, syntax,
Second-Temple background, and manuscript witnesses across ten linked axes:
1. Primal rupture, mortal dust, covenantal trust, and intergenerational consequence
   (Gen 3:1-19; Gen 15:1-6; Exod 34:6-7).
2. Representative burden-bearing, divine initiative in atonement, and Adamic solidarity
   (Isa 53:3-12; Rom 3:21-26; Rom 5:1-21).
3. Wages versus gift, asymmetric vessel grammar, and gift-grounded standing
   (Rom 6:23; Rom 9:14-24; Eph 1:9-10; Eph 2:1-10).
4. Universal salvific goodwill, high-handed apostasy warnings, living faith, and
   non-coercive drawing (1 Tim 2:3-6; 1 Tim 4:10; Heb 6:4-8; Heb 10:26-31;
   Jas 2:14-26; John 3:3-8; John 6:35-58; John 12:32).
5. Universal atoning scope, non-convertible love predication, and irrevocable covenant
   fidelity to Israel and the nations (1 John 2:2; 1 John 4:7-21; Rom 11:25-36).
6. Creative speech, idol critique, universal ownership, embodied formation, and
   corpse/resurrection horizon (Ps 33:6-9; Jer 10:10-12; Ps 24:1-6; 1 Chr 29:11-14;
   Ps 139:1-18; Ps 16:8-11; Isa 26:19; Isa 66:22-24).
7. Non-anthropocentric cosmic provision, animal care, divine solidarity with the
   marginalized, and refuge without impunity (Job 38:1-42:6; Prov 12:10; Gen 16:1-14;
   Ps 146:3-9; Nah 1:3, 7).
8. Unresolved lament, honest protest, reciprocity limits, sign-testing, and reverent
   verbal restraint (Ps 88:1-18; Job 9:22-24; Neh 9:6-37; 2 Chr 15:1-7; Job 42:7-17;
   Deut 13:1-11; Eccl 5:1-7).
9. Tiered impartial courts, due process, anti-capture critique, institutional abuse,
   and non-derogable dignity floors (Exod 18:13-27; Deut 1:16-17; 2 Chr 19:5-11;
   Num 35:9-34; Job 29:11-17; 1 Kgs 21:1-24; Ps 94:1-23; Obad 1:10-15;
   1 Sam 2:12-17, 22-25; 2 Sam 13:1-22; Exod 21:16; Lev 19:9-14; Num 27:1-11).
10. Life-preserving civil disobedience, captive hospitality, uncoerced relational
    readiness, and limited functional civic mandate (Exod 1:15-21; 2 Kgs 6:15-23;
    Song 2:7; Rom 13:1-7).

Hebrew forms follow the Open Scriptures Leningrad text (WLC). New Testament Greek
citations follow SBLGNT / NA28. Every `formalWitnessTheorem` resolves at compile time
via Lean 4 EnvAuditor-verified Lean.Name literals against a proved theorem in an imported `DDF` module.
-/

namespace DDF.Kernel

open DDF.Sources

private def edenJudgmentAndDust : PhilologicalDossier where
  dossierId := "PHIL.SC.001"
  hingeOrDomain := "Primal rupture, relational distortion, and mortal dust"
  title := "Genesis 3:1-19: curse on the ground, return to dust, and descriptive rule in 3:16"
  sourceIds :=
    [ "SRC.OT.GEN.3.1-19", "SRC.OT.GEN.2.9-17", "SRC.OT.GEN.3.1-24"
    , "SRC.OT.TH.GEN.2.15-25"
    , "SRC.OT.GEN.2.7"
    , "SRC.HISX.LENINGRADENSIS"
    ]
  language := .hebrew
  originalPhrase :=
    "וְאֶל־אִישֵׁךְ תְּשׁוּקָתֵךְ וְהוּא יִמְשָׁל־בָּךְ … אֲרוּרָה הָאֲדָמָה בַּעֲבוּרֶךָ … כִּי־עָפָר אַתָּה וְאֶל־עָפָר תָּשׁוּב"
  transliteration :=
    "wəʾel-ʾîšēk təšûqātēk wəhûʾ yimšol-bāk … ʾărûrāh hāʾădāmāh baʿăbûrekā … kî-ʿāpār ʾattāh wəʾel-ʿāpār tāšûb"
  morphologicalAndSyntacticAnalysis :=
    "In Gen 3:14 and 3:17 the Qal passive participle of ארר (ʾārûr masc. sg. in v. 14; ʾărûrāh fem. \
    sg. in v. 17) is predicated strictly of the serpent (הַנָּחָשׁ) and the ground (הָאֲדָמָה), never \
    of the woman or the man as persons. The prepositional phrase בַּעֲבוּרֶךָ (‘because of you’) \
    states the occasion of the ground's curse rather than transferring ʾārûr onto the human pair. \
    In v. 16 the rare feminine noun תְּשׁוּקָה (təšûqāh) occurs only three times in Biblical Hebrew: \
    here, in Gen 4:7 (sin's desire toward Cain, paired with וְאַתָּה תִּמְשָׁל־בּוֹ), and in Song \
    7:11 (the lover's longing). The following verb יִמְשָׁל־בָּךְ (yimšol-bāk, Qal yiqtol 3ms of \
    מָשַׁל with maqqef) stands inside a series of declarative judicial forecasts (multiplication of \
    pain, thorns, toil, return to dust) with no imperative or prescriptive jussive commanding male \
    domination. In v. 19 causal כִּי links return to dust (תָּשׁוּב, Qal yiqtol 2ms) directly back \
    to Gen 2:7 (formation from עָפָר). The echo מִמֶּנָּה לֻקָּחְתָּ (Pual perfect 2ms) is in Gen 3:19, while \
    3:22-24 explains actual mortality through blocked access to the tree of life."
  secondTempleAndManuscriptEvidence :=
    "The Leningrad Codex (B19a) and Samaritan Pentateuch agree on אֲרוּרָה הָאֲדָמָה בַּעֲבוּרֶךָ in \
    Gen 3:17. LXX Genesis 3:17 reads ἐπικατάρατος ἡ γῆ ἐν τοῖς ἔργοις σου (‘cursed is the earth in \
    your labors’), again targeting the ground. MT/SP בעבורך contains a written waw. A bare dalet/resh exchange cannot yield בעבדך, and Greek alone cannot establish that retroversion of \
    the curse. At 3:16 LXX renders תְּשׁוּקָתֵךְ as ἡ ἀποστροφή σου (‘your turning/return’, paralleled \
    in the Peshitta and Old Latin conversio) and יִמְשָׁל־בָּךְ as future indicative αὐτός σου \
    κυριεύσει (‘he will rule over you’). Targum Onqelos likewise uses imperfect יִשְׁלַט בִּיךְ in \
    3:16 and בְּדִילָךְ in 3:17. Second-Temple reception in Sirach 25:24 and Wisdom 2:23-24 connects \
    the Eden transgression to mortality while locating incorruption in divine creation and fidelity."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.SC001.R1"
        readingLabel := "Genesis 3:16 issues a moral imperative commanding husbands to dominate wives"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "יִמְשָׁל־בָּךְ is a declarative Qal yiqtol announcing post-transgression relational aftermath \
          alongside pain, thorns, and toil. Neither an imperative nor a prescriptive jussive appears, \
          so reading an announced distortion as a normative duty reverses the oracle's mood and genre." }
    , { readingId? := some "R.PHIL.SC001.R2"
        readingLabel := "Genesis 3:17-19 pronounces a direct divine curse (ʾārûr) upon the woman or the man as persons"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "The passive participle of ארר predicates a curse only of the serpent (v. 14) and the ground \
          (v. 17). בַּעֲבוּרֶךָ names the occasion for the ground's curse without applying ʾārûr to the \
          human beings themselves." }
    , { readingId? := some "R.OT.GEN.3.1-19.RETURN_TO_DUST"
        readingLabel := "Disobedience disrupts human work and culminates in return to mortal dust"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by the repeated noun עָפָר in v. 19 recalling Gen 2:7, the Pual passive \
          לֻקָּחְתָּ, and the narrative sequel barring access to the tree of life in 3:22-24." }
    , { readingId? := some "R.OTTH.GEN.2.15-25.MUTUALITY"
        readingLabel := "Original created partnership precedes the asymmetric rule announced in 3:16"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Gen 2:18-24 establishes the woman as עֵזֶר כְּנֶגְדּוֹ and בָּשָׂר אֶחָד before the breach; \
          placing יִמְשָׁל־בָּךְ inside the judgment speech distinguishes fractured domination from \
          creational mutuality." }
    , { readingId? := none
        readingLabel := "Genesis 3:19 alone proves humans possessed intrinsic immortality prior to the tree of life"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Causal כִּי־עָפָר אַתָּה grounds return to dust in creaturely formation from dust, and 3:22 \
          links living forever to eating from the tree of life. Inferring intrinsic pre-fall \
          immortality adds a premise beyond the Hebrew syntax." }
    ]
  frictionResolutionSummary :=
    "Genesis 3 portrays a single breach of trust cascading across hiding from God, mutual blame and \
    domination, and alienated toil on the ground without cursing human personhood. In the formal \
    rupture model, assuming positive relay gains across the four axes and a subcritical loop gain \
    below one, a fresh local perturbation on any single axis strictly increases the balanced burden \
    on every axis."
  formalWitnessTheorem :=
    `DDF.CorruptionAndFormation.SinAsRelationalAndEpistemicRupture.localized_rupture_strictly_increases_every_axis

private def abramTrustReckoned : PhilologicalDossier where
  dossierId := "PHIL.SC.002"
  hingeOrDomain := "Covenant trust, imputed righteousness, and non-purchased standing"
  title := "Genesis 15:1-6: Hiphil trust (heʾĕmîn) and the active reckoning of righteousness (ḥāšab)"
  sourceIds :=
    [ "SRC.OT.TH.GEN.15.1-6"
    , "SRC.NT.PAUL.ROM.4.17"
    , "SRC.OT.WP.HAB.2.4"
    , "SRC.HISX.LENINGRADENSIS"
    ]
  language := .hebrew
  originalPhrase := "וְהֶאֱמִן בַּיהוָה וַיַּחְשְׁבֶהָ לּוֹ צְדָקָה"
  transliteration := "wəheʾĕmin baYHWH wayyaḥšəbehā llō ṣədāqāh"
  morphologicalAndSyntacticAnalysis :=
    "וְהֶאֱמִן (wəheʾĕmin) is a Hiphil perfect, third masculine singular, of אָמַן with conjunctive \
    waw, followed by the preposition בְּ and the divine name. Breaking the narrative wayyiqtol chain \
    with a we-qatal marks Abram's settled posture of reliance upon YHWH's star promise (v. 5) while \
    still childless (compare Exod 14:31; Num 14:11; Isa 7:9). וַיַּחְשְׁבֶהָ (wayyaḥšəbehā) is Qal \
    wayyiqtol 3ms of חָשַׁב (‘reckon, consider, evaluate’) with a 3fs object suffix (-hā, referring \
    back to the act of trusting or the promised matter), dative לּוֹ (‘to him’), and the feminine \
    predicative complement צְדָקָה (‘righteousness / right covenantal standing’). Because MT leaves \
    the 3ms subject of wayyaḥšəbehā implicit, the standard reading shifts subject from Abram to YHWH \
    (supported by the evaluative idiom in Ps 106:31), while a grammatically possible minority reading \
    retains Abram as subject (‘he counted it to YHWH as righteousness’). In neither parse does חָשַׁב \
    describe a commercial wage earned by prior completed performance."
  secondTempleAndManuscriptEvidence :=
    "LXX Genesis 15:6 translates the first verb with aorist active ἐπίστευσεν Ἀβραμ τῷ θεῷ and turns \
    the second clause into an aorist passive, καὶ ἐλογίσθη αὐτῷ εἰς δικαιοσύνην (‘and it was \
    reckoned to him for righteousness’), settling the pronominal ambiguity in favor of Abram as dative \
    recipient and God as implied reckoner. First Maccabees 2:52 applies the same Greek passive clause \
    to Abraham tested in fidelity, and Philo (Quis Rerum Divinarum Heres 90-95) expounds Gen 15:6 as \
    relying on God alone. At Qumran, 4QMMT (4Q398 frgs. 14-17 ii, 7) employs the closely related \
    Niphal formula ונחשבה לך לצדקה (‘and it shall be reckoned to you as righteousness’, echoing Gen \
    15:6 and Deut 24:13 / Ps 106:31). Both Paul (Rom 4:3, 17-22; Gal 3:6) and James (Jas 2:23) cite \
    LXX Gen 15:6 directly."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.SC002.R1"
        readingLabel := "Hebrew heʾĕmin and wayyaḥšəbehā describe a commercial wage earned by prior achievement"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Hiphil אָמַן with בְּ names relational reliance upon an unfulfilled divine promise when Abram \
          lacks an heir, and חָשַׁב evaluates that trust as right standing rather than paying off a \
          commercial obligation for prior labor." }
    , { readingId? := some "R.OTTH.GEN.15.1-6.TRUST"
        readingLabel := "YHWH reckons Abram's trust in the promise-giver as righteousness"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly supported by the promise sequence in Gen 15:1-5, the parallel evaluative reckoning \
          in Ps 106:31, and the early passive resolution ἐλογίσθη αὐτῷ in LXX Gen 15:6." }
    , { readingId? := some "R.OTTH.GEN.15.1-6.RECKONER"
        readingLabel := "Abram remains the grammatical subject and recognizes YHWH's promise as righteousness"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Permitted by the unexpressed 3ms subject of MT wayyaḥšəbehā, yet strained against the \
          feminine suffix reference, the evaluative pattern of Ps 106:31 and 4QMMT, and the unanimous \
          ancient passive rendering in the LXX." }
    , { readingId? := some "R.PAUL.ROM.4.17.PROMISSORY_CALL"
        readingLabel := "Abram's trust relies on the promiser who gives life to the dead where human capacity fails"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Paul's exposition in Rom 4:17-22 grounds Gen 15:6's Hiphil reliance directly in divine \
          life-giving power rather than human biological capability." }
    ]
  frictionResolutionSummary :=
    "Genesis 15:6 anchors covenantal standing in relational trust toward a promise-giver rather than \
    purchased merit, while leaving the MT's implicit subject open to careful pronoun tracking resolved \
    passively in the LXX. In the formal community model, belonging granted by gift uniformly across \
    counterfactual performance records strictly precludes performance-purchased standing."
  formalWitnessTheorem :=
    `DDF.Reality.JusticeRedressAndFinality.gift_precludes_purchased_standing

private def sinaiMercyAndVisitation : PhilologicalDossier where
  dossierId := "PHIL.SC.003"
  hingeOrDomain := "Divine mercy asymmetry, generational aftermath, and non-transferable guilt"
  title := "Exodus 34:6-7: steadfast love to thousands versus visiting ancestral iniquity"
  sourceIds :=
    [ "SRC.OT.TH.EXOD.34.6-7"
    , "SRC.OT.TH.NUM.14.18-19"
    , "SRC.OT.DEUT.24.16"
    , "SRC.OT.EZEK.18.4-20"
    , "SRC.HISX.LENINGRADENSIS"
    ]
  language := .hebrew
  originalPhrase :=
    "אֵל רַחוּם וְחַנּוּן אֶרֶךְ אַפַּיִם וְרַב־חֶסֶד וֶאֱמֶת נֹצֵר חֶסֶד לָאֲלָפִים … וְנַקֵּה לֹא יְנַקֶּה פֹּקֵד עֲוֺן אָבוֹת עַל־בָּנִים"
  transliteration :=
    "ʾēl raḥûm wəḥannûn ʾerek ʾappayim wərab-ḥesed weʾĕmet nōṣēr ḥesed lāʾălāpîm … wənaqqēh lōʾ yənaqqeh pōqēd ʿăwōn ʾābōt ʿal-bānîm"
  morphologicalAndSyntacticAnalysis :=
    "The Sinai self-proclamation stacks mercy predicates first: adjectives רַחוּם (‘compassionate’, \
    cognate with רֶחֶם, womb) and חַנּוּן (‘gracious’), construct phrases אֶרֶךְ אַפַּיִם (‘slow to \
    anger’) and רַב־חֶסֶד וֶאֱמֶת (‘abundant in covenant loyalty and faithfulness’), and active Qal \
    participles נֹצֵר חֶסֶד לָאֲלָפִים (‘keeping steadfast love to thousands [of generations]’, cf. \
    Deut 7:9) and נֹשֵׂא עָוֺן וָפֶשַׁע וְחַטָּאָה (‘lifting/forgiving iniquity, transgression, and \
    sin’). Against this thousandfold horizon stand the emphatic Piel infinitive absolute plus negated \
    imperfect וְנַקֵּה לֹא יְנַקֶּה (‘yet by no means clearing/acquitting’) and the Qal active \
    participle פֹּקֵד (‘attending to, inspecting, visiting’) governing עֲוֺן אָבוֹת (‘iniquity of \
    fathers’) upon children to the third and fourth generations (עַל־שִׁלֵּשִׁים וְעַל־רִבֵּעִים). \
    In Biblical Hebrew עָוֺן spans both moral iniquity and its resulting burden or consequence (Gen \
    4:13; 19:15; Lam 5:7). Syntactically and legally, divine intergenerational visitation (YHWH as \
    subject of פֹּקֵד עֲוֺן אָבוֹת in Exod 34:7) must be separated from human judicial liability: \
    human courts are statutorily barred from executing children for ancestral sins in Deut 24:16, \
    while divine visitation in the parallel Decalogue clauses (Exod 20:5; Deut 5:9) is qualified by \
    לְשֹׂנְאָי ('of those who hate me') and divine personal accounting is articulated individually \
    in Ezek 18:4, 20."
  secondTempleAndManuscriptEvidence :=
    "The Leningrad Codex and Samaritan Pentateuch preserve the full proclamation after the golden-calf \
    crisis. Intra-biblical quotations adapt the formula selectively: Num 14:18 cites both mercy and \
    visitation inside Moses' plea for pardon, whereas Joel 2:13, Jonah 4:2, and Ps 145:8 cite רַחוּם \
    וְחַנּוּן and רַב־חֶסֶד to highlight divine compassion and relenting over harm. LXX Exodus 34:7 \
    renders וְנַקֵּה לֹא יְנַקֶּה as οὐ καθαριεῖ τὸν ἔνοχον, explicitly supplying τὸν ἔνοχον (‘the \
    guilty one’) as the object not acquitted, and renders פֹּקֵד as ἐπάγων ἀνομίας πατέρων ἐπὶ τέκνα. \
    Targum Onqelos on Exod 34:7 explicitly restricts generational visitation to rebellious descendants \
    (‘when the children continue to sin after their fathers’), bringing the text into direct alignment \
    with Deut 24:16 and Ezek 18:20."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.SC003.R1"
        readingLabel := "Exodus 34:7 authorizes human courts to impose vicarious judicial liability or execution on children for ancestral crimes"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Exodus 34:6-7 is a divine self-proclamation with YHWH as sole subject of פֹּקֵד, never a \
          statute for human courts; within the same Torah corpus, Deut 24:16 explicitly prohibits \
          human courts from executing children for parents' sin (לֹא־יוּמְתוּ אָבוֹת עַל־בָּנִים)." }
    , { readingId? := some "R.PHIL.SC003.R2"
        readingLabel := "Exodus 34:6-7 presents divine mercy and generational judgment as symmetrical in scope"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "The Hebrew syntax sharply opposes לָאֲלָפִים (‘to thousands’) for חֶסֶד against שִׁלֵּשִׁים \
          וְרִבֵּעִים (‘third and fourth’) for visitation, foregrounding compassion, grace, patience, \
          and forgiveness prior to any qualification." }
    , { readingId? := none
        readingLabel := "Divine intergenerational visitation (פֹּקֵד עֲוֺן אָבוֹת) imputes ancestral guilt unconditionally to innocent descendants"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Within Exod 34:7 itself, פֹּקֵד עֲוֺן אָבוֹת lacks an internal qualifying clause (unlike \
          human judicial law in Deut 24:16), so reading it as unconditional divine penal transfer \
          remains linguistically constrained because parallel Decalogue clauses qualify visitation \
          by לְשֹׂנְאָי (Exod 20:5; Deut 5:9), LXX supplies τὸν ἔνοχον, Targum Onqelos restricts it \
          to rebellious children, and Ezek 18:14-20 separates divine accounting from inherited guilt." }
    , { readingId? := some "R.OTTH.EXOD.34.6-7.MERCY"
        readingLabel := "Mercy predominates while ancestral iniquity generates downstream consequences across generations"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Sustained by the thousand-to-four disparity, the lexical range of עָוֺן covering both wrong \
          and downstream burden, and canonical coherence with Deut 24:16 and Ezek 18." }
    , { readingId? := some "R.OTTH.EXOD.34.6-7.VISITATION"
        readingLabel := "YHWH actively inspects and calls households to account across generations, especially when wrongdoing persists"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly follows the active divine participle פֹּקֵד and emphatic וְנַקֵּה לֹא יְנַקֶּה; \
          extending active penal liability to repentant or innocent descendants would still collide \
          with Exod 20:5 and Ezek 18:20." }
    , { readingId? := some "R.OTTH.NUM.14.18-19.PARDON"
        readingLabel := "Moses invokes the Exodus 34 self-proclamation as covenantal ground for pardoning rebellion"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Num 14:18-19 quotes Exod 34:6-7 directly to anchor the petition סְלַח־נָא (‘please pardon’), \
          demonstrating that the formula functions practically to secure forgiveness without erasing \
          historical fallout." }
    ]
  frictionResolutionSummary :=
    "Exodus 34:6-7 names real multi-generational fallout from ancestral iniquity under an overwhelmingly \
    merciful God while Torah jurisprudence bars imputing ancestral guilt to innocent children. The \
    formal generational-transmission theorem proves that elevated ancestral burden strictly raises a \
    descendant's downstream risk above baseline while assigning strictly zero liability to the \
    descendant for the ancestor's culpable act."
  formalWitnessTheorem :=
    `DDF.CorruptionAndFormation.GenerationalTraumaAndTransmission.vulnerability_without_inherited_guilt

private def sufferingServantSong : PhilologicalDossier where
  dossierId := "PHIL.SC.004"
  hingeOrDomain := "Representative burden-bearing, cultic reparation, and servant identity"
  title := "Isaiah 53:3-12: ʾāšām, burden-bearing verbs, servant identity, and 1QIsaᵃ ʾôr in v. 11"
  sourceIds :=
    [ "SRC.OT.ISA.53.3-12"
    , "SRC.HIS.DSS.1QISAA"
    , "SRC.OT.TH.LEV.16.1-34"
    , "SRC.NT.MARK.10.45"
    ]
  language := .hebrew
  originalPhrase :=
    "וַיהוָה הִפְגִּיעַ בּוֹ אֵת עֲוֺן כֻּלָּנוּ … אִם־תָּשִׂים אָשָׁם נַפְשׁוֹ … מֵעֲמַל נַפְשׁוֹ יִרְאֶה [אוֹר] יִשְׂבָּע … וַעֲוֺנֹתָם הוּא יִסְבֹּל … וְהוּא חֵטְא־רַבִּים נָשָׂא"
  transliteration :=
    "waYHWH hipgîaʿ bô ʾēt ʿăwōn kullānû … ʾim-tāśîm ʾāšām napšô … mēʿămal napšô yirʾeh [ʾôr] yiśbāʿ … waʿăwōnōtām hûʾ yisbōl … wəhûʾ ḥēṭʾ-rabbîm nāśāʾ"
  morphologicalAndSyntacticAnalysis :=
    "Four lexical anchors govern the fourth Servant Song (52:13-53:12). In v. 6 הִפְגִּיעַ (Hiphil \
    perfect 3ms of פָּגַע, ‘cause to strike/light upon’) assigns YHWH as subject causing עֲוֺן כֻּלָּנוּ \
    (‘the iniquity of all of us’) to fall upon the servant (בּוֹ), whereas in v. 12 the same Hiphil \
    root (יַפְגִּיעַ with לְ) describes the servant interceding for transgressors. In v. 10 אָשָׁם \
    (ʾāšām, masc. sg.) invokes the Levitical reparation/guilt offering (Lev 5-7); the verb תָּשִׂים \
    admits either 2ms parsing (‘when you [YHWH] make his life an ʾāšām’) or 3fs parsing with feminine \
    נַפְשׁוֹ as subject (‘when his soul/life makes itself an ʾāšām’). In vv. 4, 11, and 12 the paired \
    verbs סָבַל (‘carry a heavy load’, יִסְבֹּל) and נָשָׂא (‘lift, bear, carry away’, נָשָׂא) place \
    the independent pronoun הוּא (‘he’) in emphatic contrast with the offences of the רַבִּים (‘many’). \
    In v. 8 the poetic suffix on לָמוֹ can read plural (‘to them’) or poetic singular (‘to him’, cf. \
    Isa 44:15). In v. 11 MT reads יִרְאֶה יִשְׂבָּע without an expressed object for seeing, whereas \
    Qumran and LXX supply אוֹר (‘light’)."
  secondTempleAndManuscriptEvidence :=
    "The Great Isaiah Scroll 1QIsaᵃ (col. XLIV, line 23) explicitly preserves מעמל נפשו יראה אור וישבע \
    (‘out of the anguish of his soul he shall see light and be satisfied’), corroborated by 1QIsaᵇ \
    (1Q8), 4QIsaᵈ (4Q58), and LXX Isaiah 53:11 (δεῖξαι αὐτῷ φῶς, ‘to show him light’). Across the \
    core burden-bearing clauses (אשם, יסבול, נשא), 1QIsaᵃ and 1QIsaᵇ show high consonantal stability \
    with MT alongside fuller Qumran plene orthography. Earlier in the book Isa 41:8, 44:1, and 49:3 \
    explicitly call Israel ‘my servant’ (עַבְדִּי), anchoring the corporate-Israel or faithful-remnant \
    reading (also attested in Origen, Contra Celsum 1.55). Conversely, Targum Jonathan on Isa 52:13 \
    explicitly names the servant ‘my servant the Messiah’ (עַבְדִּי מְשִׁיחָא) while reassigning the \
    suffering lines of Isaiah 53 away from him, whereas Mark 10:45, Acts 8:32-35, and 1 Pet 2:22-25 apply \
    both the representative suffering and post-suffering vindication directly to Jesus."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.SC004.R1"
        readingLabel := "Isaiah 53:10-12 terminates in permanent defeat with no vindication or post-suffering life for the servant"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Both MT and 1QIsaᵃ explicitly declare that after his life is made an ʾāšām the servant will \
          see offspring and prolong days (v. 10), see [light] and be satisfied (v. 11), and share a \
          portion with the many (v. 12)." }
    , { readingId? := some "R.PHIL.SC004.R2"
        readingLabel := "Hebrew ʾāšām (v. 10) and emphatic הוּא with sābal/nāśāʾ (vv. 11-12) express only private sympathy without representative burden-bearing"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "אָשָׁם is the technical priestly reparation offering, and the repeated pronoun contrast \
          between our offenses and emphatic הוּא carrying the iniquities of the many encodes genuine \
          representative burden-bearing." }
    , { readingId? := some "R.OT.ISA.53.3-12.BURDEN_BEARING"
        readingLabel := "The speakers reappraise the despised servant and link their peace and healing to his representative suffering"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by the first-person plural confession contrasting our wounds and transgressions \
          with the servant's representative endurance across vv. 4-6 and the divine verdict of vv. 11-12." }
    , { readingId? := some "R.OT.ISA.53.3-12.CORPORATE_SERVANT"
        readingLabel := "Personified Israel or a faithful remnant within Israel stands behind the singular servant portrait"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Supported by Isa 41:8, 44:1, and 49:3 calling Israel ‘my servant’ and the potentially plural \
          suffix לָמוֹ in v. 8, though challenged by the servant's innocence in v. 9 and his distinction \
          from ‘my people’ (עַמִּי) in v. 8." }
    , { readingId? := some "R.OT.ISA.53.3-12.MESSIANIC_SERVANT"
        readingLabel := "An individual messianic servant suffers representatively for the many and is vindicated"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Sustained by the singular personal career (rejection, trial, burial, intercession, post-anguish \
          light), the distinction from עַמִּי in v. 8, and early messianic reception; identifying this \
          figure specifically with Jesus requires historical and canonical identification beyond the oracle." }
    ]
  frictionResolutionSummary :=
    "Isaiah 53 joins cultic reparation (ʾāšām), burden-bearing (sābal, nāśāʾ), healing (נִרְפָּא־לָנוּ), \
    intercession (יַפְגִּיעַ), and restored peace (שְׁלוֹמֵנוּ), resisting collapse into a single \
    dimension. In the formal atonement taxonomy, all four wounds (bondage, alienation, guilt, and \
    covenant fracture) are documented in one realizable incident state, and a complete repair in the \
    specified plan language requires addressing all four coordinates."
  formalWitnessTheorem :=
    `DDF.Theology.AtonementModelsComparativeTaxonomy.Incident.integrated_synthesis_minimal

private def romansThreeAtonement : PhilologicalDossier where
  dossierId := "PHIL.SC.005"
  hingeOrDomain := "Divine initiative in atonement, pistis Christou, and righteousness of God"
  title := "Romans 3:21-26: hilastērion, objective versus subjective pistis Christou, and dikaiosynē theou"
  sourceIds :=
    [ "SRC.NT.PAUL.ROM.3.21-26"
    , "SRC.OT.TH.LEV.16.1-34"
    , "SRC.HIS.SINAITICUS.VATICANUS"
    , "SRC.HISX.ALEXANDRINUS"
    ]
  language := .greek
  originalPhrase :=
    "δικαιοσύνη δὲ θεοῦ διὰ πίστεως Ἰησοῦ Χριστοῦ εἰς πάντας τοὺς πιστεύοντας … ὃν προέθετο ὁ θεὸς ἱλαστήριον διὰ [τῆς] πίστεως ἐν τῷ αὐτοῦ αἵματι"
  transliteration :=
    "dikaiosynē de theou dia pisteōs Iēsou Christou eis pantas tous pisteuontas … hon proetheto ho theos hilastērion dia [tēs] pisteōs en tōi autou haimati"
  morphologicalAndSyntacticAnalysis :=
    "Three Greek constructions organize Rom 3:21-26. First, δικαιοσύνη θεοῦ (vv. 21, 22, 25, 26) admits \
    both a subjective genitive (God's own covenant-keeping righteousness, explicitly echoed in v. 26 \
    εἰς τὸ εἶναι αὐτὸν δίκαιον καὶ δικαιοῦντα) and a genitive of source (righteous status bestowed by \
    God, cf. Phil 3:9). Second, διὰ πίστεως Ἰησοῦ Χριστοῦ (v. 22; compare ἐκ πίστεως Ἰησοῦ in v. 26) \
    leaves the genitive relation grammatically open: as an objective genitive (‘through faith in Jesus \
    Christ’) it links directly to τοὺς πιστεύοντας; as a subjective genitive (‘through the faithfulness \
    of Jesus Christ’) it avoids redundancy with εἰς πάντας τοὺς πιστεύοντας and parallels the clear \
    subjective genitive τὴν πίστιν τοῦ θεοῦ (‘the faithfulness of God’) in Rom 3:3. Third, in v. 25 \
    ὃν προέθετο ὁ θεὸς ἱλαστήριον uses the aorist middle indicative προέθετο (‘put forward publicly / \
    purposed beforehand’) with ὁ θεός as explicit active subject, making God the initiator of the \
    atoning provision rather than a reluctant party appeased from outside. In v. 24 δικαιούμενοι \
    δωρεὰν τῇ αὐτοῦ χάριτι joins the present passive participle with δωρεάν (‘freely, without charge’)."
  secondTempleAndManuscriptEvidence :=
    "P46 is lacunose before Romans 5:17 and therefore does not witness Rom 3:21-26. Sinaiticus (א), \
    Alexandrinus (A), Vaticanus (B), Ephraemi (C), and Claromontanus (D) all preserve this passage. \
    At v. 22 NA28 prints εἰς πάντας τοὺς πιστεύοντας (א*, A, B, C), while א², D, and the Majority \
    text expand to εἰς πάντας καὶ ἐπὶ πάντας τοὺς πιστεύοντας without altering universal believer \
    scope. At v. 25 NA28 brackets [τῆς] before πίστεως (B, C*, D* include the article; א omits it; \
    A omits διὰ πίστεως). In the LXX Pentateuch, ἱλαστήριον renders Hebrew כַּפֹּרֶת (‘mercy seat’ \
    on the ark in Exod 25:17 and Lev 16:13-15, the place of blood-sprinkling purgation and divine \
    meeting), while 4 Macc 17:22 uses the cognate adjective ἱλαστηρίου (with textual variation) in \
    connection with the martyrs' faithful death on behalf of Israel."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.SC005.R1"
        readingLabel := "Romans 3:25 depicts an unwilling or hostile God appeased from outside by an independent third party"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "In ὃν προέθετο ὁ θεὸς ἱλαστήριον, ὁ θεός is the explicit active subject of the aorist middle \
          verb προέθετο. God himself initiates and sets Christ forward in grace (v. 24) and \
          righteousness (v. 26)." }
    , { readingId? := some "R.PHIL.SC005.R2"
        readingLabel := "Romans 3:24 permits justification to be earned as compensation rather than received gratis"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "The adverb δωρεάν (‘freely, without payment’) paired with instrumental dative τῇ αὐτοῦ \
          χάριτι explicitly excludes commercial compensation." }
    , { readingId? := some "R.PAUL.ROM.3.21-26.FAITH_IN_CHRIST"
        readingLabel := "Objective genitive: God's righteousness comes through human faith directed toward Jesus Christ"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Standard Koine objective genitive following a verbal noun, harmonizing directly with τοὺς \
          πιστεύοντας in v. 22 and τῷ πιστεύοντι in Rom 4:5." }
    , { readingId? := some "R.PAUL.ROM.3.21-26.FIDELITY_OF_CHRIST"
        readingLabel := "Subjective genitive: God's righteousness is manifested through Christ's own faithfulness"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Parallels the unambiguous subjective genitive τὴν πίστιν τοῦ θεοῦ in Rom 3:3, distinguishes \
          Christ's faithful obedience (cf. Rom 5:19) from the believers named by εἰς πάντας τοὺς \
          πιστεύοντας, and aligns with v. 25's narrative focus on Christ's blood." }
    , { readingId? := none
        readingLabel := "The single noun ἱλαστήριον lexically settles the dispute between pure expiation and pure propitiation"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "LXX Lev 16 anchors ἱλαστήριον in the mercy seat of purgation and covenant meeting, while \
          Rom 1:18-3:20 frames divine ὀργή in the preceding indictment. Restricting the noun exclusively \
          to either pole adds a systematic premise beyond the lexical form." }
    ]
  frictionResolutionSummary :=
    "Romans 3:21-26 establishes divine initiative (προέθετο ὁ θεός), costless grace (δωρεάν), and \
    demonstrated justice while leaving both genitive construals of πίστις Χριστοῦ open. The formal \
    atonement witness shows that full remission and third-party satisfaction can each settle the same \
    adjudicated guilt assessment via distinct ledger entries while leaving covenant fracture requiring \
    its own repair."
  formalWitnessTheorem :=
    `DDF.Theology.AtonementModelsComparativeTaxonomy.Incident.pardon_and_satisfaction

private def romansFiveEphHo : PhilologicalDossier where
  dossierId := "PHIL.SC.006"
  hingeOrDomain := "Adamic solidarity, causal syntax of eph' hōi, and reconciliation amid enmity"
  title := "Romans 5:1-21: Greek causal/consecutive eph' hōi pantes hēmarton versus Latin in quo"
  sourceIds :=
    [ "SRC.NT.PAUL.ROM.5.1-11"
    , "SRC.NT.ROM.5.12-21", "SRC.NT.ROM.5.18-19"
    , "SRC.HIS.P46"
    , "SRC.HIS.SINAITICUS.VATICANUS"
    ]
  language := .greek
  originalPhrase :=
    "καὶ οὕτως εἰς πάντας ἀνθρώπους ὁ θάνατος διῆλθεν, ἐφ᾽ ᾧ πάντες ἥμαρτον … δι᾽ ἑνὸς παραπτώματος εἰς πάντας ἀνθρώπους εἰς κατάκριμα"
  transliteration :=
    "kai houtōs eis pantas anthrōpous ho thanatos diēlthen, eph' hōi pantes hēmarton … di' henos paraptōmatos eis pantas anthrōpous eis katakrima"
  morphologicalAndSyntacticAnalysis :=
    "In Rom 5:12 the clause ἐφ᾽ ᾧ πάντες ἥμαρτον joins the preposition ἐπί plus the dative singular \
    relative pronoun ᾧ (which is morphologically identical for masculine and neuter singular) to \
    the aorist active indicative ἥμαρτον ('all sinned'). Two distinct linguistic questions must be \
    separated. First, mechanically equating Greek ἐπί + dative with local ἐν + dative ('in whom', \
    retrojected from Latin in quo) fails lexically because ἐπί with the dative does not mean local \
    incorporative 'in'. Second, among grammatically definable parses of ἐφ᾽ ᾧ, four live options \
    must be distinguished: (1) causal neuter conjunction ('because, inasmuch as', matching Paul's \
    own uses in 2 Cor 5:4 and Phil 3:12, 4:10); (2) consecutive neuter conjunction ('with the \
    result that all sinned', argued by J. A. Fitzmyer, NTS 39, 1993); (3) proximate masculine \
    antecedent referring to the immediately preceding masculine noun ὁ θάνατος ('on the basis of / \
    in connection with which [death] all sinned'); and (4) distant masculine antecedent reaching \
    back across 20 intervening lexical word tokens (count after ἀνθρώπου through διῆλθεν inclusive, before ἐφ’), two clauses and closer masculine nouns (ὁ θάνατος, \
    πάντας ἀνθρώπους) to ἑνὸς ἀνθρώπου ('upon/on the ground of whom [Adam] all sinned', possible \
    morphologically via masculine ᾧ yet syntactically constrained by distance and prepositional \
    force). Meanwhile vv. 15-19 balance Adamic corporate solidarity (δι᾽ ἑνὸς παραπτώματος … \
    ἁμαρτωλοὶ κατεστάθησαν οἱ πολλοί) against Christ's superabundant obedience (πολλῷ μᾶλλον), and \
    v. 10 anchors reconciliation in temporal ἐχθροὶ ὄντες ('while we were enemies') with aorist \
    passive κατηλλάγημεν."
  secondTempleAndManuscriptEvidence :=
    "P46 is lacunose before Romans 5:17, so it does not witness Rom 5:1 or 5:12, though it preserves \
    5:17-21 with local damage. At Rom 5:12, א, A, B, C, and D unanimously attest ἐφ᾽ ᾧ πάντες ἥμαρτον. \
    At Rom 5:1, א*, A, B*, C, and D* read hortatory subjunctive ἔχωμεν (‘let us have peace’), whereas \
    correctors (א¹, B²) and NA28 read indicative ἔχομεν (‘we have peace’), a single-vowel omicron/omega \
    difference that leaves v. 10's accomplished reconciliation intact. The Vulgate rendered ἐφ᾽ ᾧ as \
    in quo, which Augustine read masculinely as ‘in whom [Adam]’, whereas Greek patristic exegetes \
    such as John Chrysostom (Homilies on Romans 10) and Theodoret read ἐφ᾽ ᾧ causally (‘because all \
    sinned’). Second-Temple Jewish parallels combine Adamic mortality with personal accountability: \
    2 Baruch 54:15, 19 affirms that Adam brought untimely death yet insists ‘each of us has been the \
    Adam of his own soul’, while 4 Ezra 7:118 laments Adam's fall as extending to all his descendants."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.SC006.R1"
        readingLabel := "Greek ἐπί + dative (ἐφ᾽ ᾧ) in Romans 5:12 mechanically equals local ἐν + dative ('in whom')"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "While ᾧ is morphologically masculine or neuter, Greek preposition ἐπί with the dative \
          cannot be mechanically equated with local incorporative ἐν ('in'). Reading local 'in whom' \
          derives from Latin in quo rather than Greek prepositional semantics." }
    , { readingId? := some "R.ER.ROM5.CAUSAL_EPH_HO"
        readingLabel := "Causal conjunction parse: death spread to all people because all sinned"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly grounded in neuter ἐφ᾽ ᾧ as an established Classical and Koine causal \
          conjunction matching Paul's own parallel clauses in 2 Cor 5:4 and Phil 3:12, 4:10, and \
          confirmed by Greek patristic exegesis (Chrysostom, Theodoret)." }
    , { readingId? := some "R.ER.ROM5.CONSECUTIVE_EPH_HO"
        readingLabel := "Consecutive conjunction parse: death spread to all people with the result that all sinned"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Sustained within Hellenistic Greek consecutive usage of ἐφ᾽ ᾧ (Fitzmyer, NTS 39, 1993), \
          linking universal mortality under Adam to universal downstream sinning." }
    , { readingId? := some "R.ER.ROM5.DEATH_ANTECEDENT_EPH_HO"
        readingLabel := "Proximate death-antecedent parse: on the basis of / in connection with death (ὁ θάνατος), all sinned"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Morphologically permitted because ᾧ can be masculine and ὁ θάνατος is the immediately \
          preceding masculine noun, yet constrained because Paul's other uses of ἐφ᾽ ᾧ are \
          conjunctional rather than pronominal." }
    , { readingId? := some "R.ER.ROM5.DISTANT_ADAM_ANTECEDENT"
        readingLabel := "Distant Adam-antecedent parse: on the ground of / upon whom (Adam, ἑνὸς ἀνθρώπου) all sinned"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Morphologically permitted because ᾧ may be masculine dative singular, yet heavily \
          constrained because 20 word tokens intervene after ἑνὸς ἀνθρώπου across two \
          clauses behind closer masculine nouns (ὁ θάνατος, πάντας ἀνθρώπους) and ἐπί still lacks \
          local ἐν force." }
    , { readingId? := some "R.PAUL.ROM.5.1-11.PRIOR_RECONCILIATION"
        readingLabel := "Reconciliation begins by divine initiative while human beings are still estranged enemies"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by the temporal participle ἐχθροὶ ὄντες and aorist passive κατηλλάγημεν \
          in v. 10; the v. 1 mood variant (ἔχομεν / ἔχωμεν) leaves that prior initiative untouched." }
    , { readingId? := some "R.ER.ROM5.FEDERAL_ASYMMETRY"
        readingLabel := "Representative headship links Adam's trespass to mortality and sinfulness while Christ's obedience constitutes his people righteous"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Sustained by the balanced δι᾽ ἑνός clauses of vv. 15-19 together with οἱ … λαμβάνοντες \
          (‘those who receive’) in v. 17, without relying on the untenable ‘in whom’ parse of ἐφ᾽ ᾧ." }
    , { readingId? := some "R.ER.ROM5.UNIVERSAL_SYMMETRY"
        readingLabel := "The repeated phrase εἰς πάντας ἀνθρώπους in v. 18 extends Christ's justifying act across the same humanity affected by Adam"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Syntactically supported by the identical wording on both sides of v. 18 and the future \
          passive κατασταθήσονται in v. 19; integrating it with v. 17's ‘those who receive’ remains \
          a live exegetical question." }
    , { readingId? := none
        readingLabel := "Romans 5:12 alone proves biological inheritance of Adam's personal guilt prior to any personal sin"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Under the Koine causal or consecutive syntax of ἐφ᾽ ᾧ, πάντες ἥμαρτον names human sinning \
          itself. Imputing Adam's personal culpability before individual agency requires a federal or \
          realist theological premise drawn from vv. 15-19 rather than v. 12's conjunction." }
    ]
  frictionResolutionSummary :=
    "Koine syntax eliminates the Latin in quo basis for placing every descendant's personal guilt \
    inside Adam's body while retaining real human solidarity under mortality and sin's reign in \
    Rom 5:12-21. In the formal action-history ledger, personal culpability for an event requires \
    authorship of that event, so no person is culpable for an uncommitted act authored by another."
  formalWitnessTheorem :=
    `DDF.Reality.HumanBecomingAndDevelopment.ActionHistory.no_guilt_for_uncommitted_act

private def romansSixWagesAndGift : PhilologicalDossier where
  dossierId := "PHIL.SC.007"
  hingeOrDomain := "Wages versus free gift and the conditional-life contrast"
  title := "Romans 6:23: earned military ration (opsōnia) versus free gift (charisma)"
  sourceIds :=
    [ "SRC.NT.PAUL.ROM.6.23"
    , "SRC.NT.CR.1JOHN.5.11-13"
    , "SRC.HIS.SINAITICUS.VATICANUS"
    , "SRC.HISX.ALEXANDRINUS"
    ]
  language := .greek
  originalPhrase :=
    "τὰ γὰρ ὀψώνια τῆς ἁμαρτίας θάνατος, τὸ δὲ χάρισμα τοῦ θεοῦ ζωὴ αἰώνιος ἐν Χριστῷ Ἰησοῦ τῷ κυρίῳ ἡμῶν"
  transliteration :=
    "ta gar opsōnia tēs hamartias thanatos, to de charisma tou theou zōē aiōnios en Christōi Iēsou tōi kyriōi hēmōn"
  morphologicalAndSyntacticAnalysis :=
    "Two balanced verbless clauses joined by adversative δέ conclude Paul's master-slave argument in \
    Rom 6:15-22. In the first clause, nominative neuter plural ὀψώνια denotes a soldier's daily ration \
    allowance or earned wages (Luke 3:14; 1 Cor 9:7; 2 Cor 11:8; Polybius, Histories 6.39.12), paid \
    out by personified sin (τῆς ἁμαρτίας, genitive of source) as the bare masculine predicate \
    nominative θάνατος (‘death’). In the second clause Paul deliberately breaks lexical symmetry: God \
    does not pay ὀψώνια, but bestows a singular neuter χάρισμα (‘free gift, gracious bestowal’). \
    Furthermore, only the second predicate carries the adjective αἰώνιος (ζωὴ αἰώνιος), explicitly \
    anchored relationally ἐν Χριστῷ Ἰησοῦ τῷ κυρίῳ ἡμῶν. Because Rom 6 uses death/life imagery both \
    for relational allegiance (vv. 2, 11, 13) and for terminal end (τὸ τέλος ἐκείνων θάνατος, v. 21), \
    both final cessation and spiritual separation remain within the lexical range of θάνατος, whereas \
    treating eternal life as an earned stipend or predicating αἰώνιος of θάνατος contradicts the wording."
  secondTempleAndManuscriptEvidence :=
    "P46 has a large lacuna across Romans 6:14-8:15 and does not witness Rom 6:23. Sinaiticus (א), \
    Alexandrinus (A), Vaticanus (B), Ephraemi (C), and Claromontanus (D) uniformly attest both \
    verbless clauses, plural ὀψώνια, singular χάρισμα, and the restriction of αἰώνιος to ζωή. In \
    Hellenistic Jewish Greek, 1 Macc 3:28 and 14:32 use ὀψώνια for military pay, while Wisdom 1:12-2:24 \
    contrasts death brought on by unrighteousness with life and incorruption granted by God. First \
    John 5:11-12 similarly locates ζωὴ αἰώνιος strictly as a divine gift possessed in the Son."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.SC007.R1"
        readingLabel := "Romans 6:23 presents eternal life as earned compensation (ὀψώνια) paid out for human service"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Paul intentionally breaks his own parallelism in the second clause, replacing ὀψώνια \
          (‘wages’) with χάρισμα (‘free gift’), explicitly ruling out a wage economy for eternal life." }
    , { readingId? := some "R.PHIL.SC007.R2"
        readingLabel := "Romans 6:23 explicitly attaches the modifier αἰώνιος to θάνατος to assert endless conscious dying"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "The transmitted Greek writes unmodified θάνατος in the first clause and restricts αἰώνιος \
          exclusively to ζωή in the second. Asserting unending conscious death adds both a modifier \
          and a persistence premise absent from the text." }
    , { readingId? := some "R.PAUL.ROM.6.23.CESSATION"
        readingLabel := "Death as terminal cessation of life contrasted with eternal life sustained solely as God's gift"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by the ordinary mortal sense of θάνατος, the end-point phrasing τὸ τέλος \
          in v. 21, and the presentation of enduring life as a χάρισμα in Christ rather than an innate trait." }
    , { readingId? := some "R.PAUL.ROM.6.23.SEPARATION"
        readingLabel := "Death as relational estrangement from God contrasted with communion in Christ"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Supported by Paul's relational dead/alive language in Rom 6:2, 11, 13 and the locative \
          phrase ἐν Χριστῷ Ἰησοῦ; extending estrangement into unending conscious existence requires \
          a separate ontological premise." }
    , { readingId? := some "R.CR.1JOHN5.CONDITIONAL_LIFE_IN_THE_SON"
        readingLabel := "Unending life is a gift located in union with the Son rather than an autonomous possession"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Matches Rom 6:23's χάρισμα … ζωὴ αἰώνιος ἐν Χριστῷ Ἰησοῦ directly in Johannine vocabulary \
          (1 John 5:11-12)." }
    ]
  frictionResolutionSummary :=
    "Romans 6:23 breaks verbal symmetry so that eternal life appears strictly as a free gift (χάρισμα) \
    in Christ while sin pays bare death (θάνατος). In the conditional-immortality formalization, a \
    person remains alive at any epoch if and only if sustained by the conditional grant, modeling \
    continuing life as gift-dependent rather than autonomous."
  formalWitnessTheorem :=
    `DDF.Rivals.ConditionalImmortalitySteelman.conditional_gift_iff_alive

private def romansNineVessels : PhilologicalDossier where
  dossierId := "PHIL.SC.008"
  hingeOrDomain := "Election, corporate vocation, divine patience, and asymmetric vessel grammar"
  title := "Romans 9:14-24: middle/passive katērtismena versus active proētoimasen"
  sourceIds :=
    [ "SRC.NT.PAUL.ROM.9.14-24"
    , "SRC.HIS.P46"
    , "SRC.HIS.SINAITICUS.VATICANUS"
    , "SRC.HISX.ALEXANDRINUS"
    ]
  language := .greek
  originalPhrase :=
    "ἤνεγκεν ἐν πολλῇ μακροθυμίᾳ σκεύη ὀργῆς κατηρτισμένα εἰς ἀπώλειαν, καὶ ἵνα γνωρίσῃ … ἐπὶ σκεύη ἐλέους, ἃ προητοίμασεν εἰς δόξαν"
  transliteration :=
    "ēnenken en pollēi makrothymiai skeuē orgēs katērtismena eis apōleian, kai hina gnōrisēi … epi skeuē eleous, ha proētoimasen eis doxan"
  morphologicalAndSyntacticAnalysis :=
    "Romans 9:22-23 opens as an incomplete conditional (εἰ δὲ θέλων ὁ θεός …) displaying a marked \
    grammatical asymmetry between the two vessel classes. For σκεύη ὀργῆς (‘vessels of wrath’), Paul \
    uses the perfect middle/passive participle κατηρτισμένα (acc. neut. pl. of καταρτίζω, ‘fitted / \
    made ready for destruction’), omitting both the temporal prefix προ- (‘beforehand’) and any \
    expressed divine agent. Morphologically, κατηρτισμένα can carry passive, middle/reflexive (‘having \
    fitted themselves’), or stative/adjectival (‘standing ripe/ready’) force; the sole finite active \
    verb with ὁ θεός as subject in v. 22 is ἤνεγκεν ἐν πολλῇ μακροθυμίᾳ (‘endured with great patience’). \
    By contrast, for σκεύη ἐλέους (‘vessels of mercy’) in v. 23, Paul switches to a finite aorist \
    active indicative with the προ- prefix and God as explicit subject: ἃ προητοίμασεν εἰς δόξαν \
    (‘which he prepared beforehand for glory’). Verse 24 immediately identifies the vessels of mercy \
    corporately as those called ‘not from the Jews only but also from the Gentiles’."
  secondTempleAndManuscriptEvidence :=
    "P46, א, A, B, and D uniformly preserve the verbal asymmetry between participle κατηρτισμένα in \
    v. 22 and finite active προητοίμασεν in v. 23 (Codex Ephraemi C is lacunose across Rom 9:6-10:15). \
    At the start of v. 23, P46, א, A, and D read καὶ ἵνα γνωρίσῃ while B omits καί; both texts retain \
    God's patient endurance in v. 22 and reserve active prior preparation exclusively for vessels of \
    mercy. In Israel's scriptures, the potter-and-clay motif of Jer 18:1-10 LXX (ὡς ὁ πηλὸς τοῦ \
    κεραμέως) explicitly conditions reshaping and destiny upon a nation's repentance or persistent \
    evil (Jer 18:7-10), while Wisdom 15:7 uses the potter shaping vessels for clean and contrary uses \
    from one clay lump to satirize idolaters. Compare also 2 Tim 2:20-21, where a vessel cleanses \
    itself to become a vessel for honor."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.SC008.R1"
        readingLabel := "Romans 9:22-23 uses parallel active divine verbs to state that God pre-prepared vessels of wrath just as he pre-prepared vessels of mercy"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Verse 22 employs the agentless perfect middle/passive participle κατηρτισμένα without προ- \
          and assigns God the active verb ἤνεγκεν ἐν πολλῇ μακροθυμίᾳ (‘endured with much patience’), \
          contrasting directly with the active προητοίμασεν reserved exclusively for σκεύη ἐλέους in v. 23." }
    , { readingId? := some "R.PHIL.SC008.R2"
        readingLabel := "Paul's potter analogy in Romans 9:21 abolishes meaningful human accountability or response"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Immediately in Rom 9:30-10:21 Paul charges Israel with refusal to submit and cites Isa 65:2 \
          (God holding out his hands all day to a contrary people), and in Rom 11:23 explicitly \
          conditions re-grafting on not persisting in unbelief." }
    , { readingId? := some "R.PAUL.ROM.9.14-24.CORPORATE_VOCATION"
        readingLabel := "Corporate election of Jews and Gentiles for historical roles within God's saving purpose"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by v. 24's corporate identification of those called from Jews and \
          Gentiles, the national potter setting of Jer 18:1-10, and the continuation in Rom 11:23-32." }
    , { readingId? := some "R.PAUL.ROM.9.14-24.DOUBLE_PREDESTINATION"
        readingLabel := "Individual double predestination inferring divine passive agency in κατηρτισμένα from v. 21"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "A divine-passive parse of κατηρτισμένα is morphologically allowed and motivated by v. 21's \
          potter right over one lump. Yet deriving symmetrical eternal reprobation requires overcoming \
          the explicit verbal shift between vv. 22 and 23, God's patience in v. 22, and Jer 18:7-10." }
    ]
  frictionResolutionSummary :=
    "Romans 9:22-23 breaks verbal symmetry between patient endurance of vessels fitted for ruin and \
    active prior preparation of vessels of mercy, leaving symmetrical double predestination \
    syntactically unforced. In the formal freedom-and-grace model, an identical pre-decision history \
    admits three distinct continuations (assent, binding refusal, or continued deliberation), showing \
    that a shared starting history does not deterministically collapse distinct personal futures."
  formalWitnessTheorem :=
    `DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.same_past_three_futures

private def ephesiansRecapitulationAndGift : PhilologicalDossier where
  dossierId := "PHIL.SC.009"
  hingeOrDomain := "Cosmic recapitulation, neuter demonstrative concord, and gift-grounded standing"
  title := "Ephesians 1:9-10 and 2:1-10: anakephalaiōsasthai and neuter touto in 2:8"
  sourceIds :=
    [ "SRC.NT.EPH.1.9-10"
    , "SRC.NT.PAUL.EPH.2.1-22"
    , "SRC.HIS.P46"
    , "SRC.HIS.SINAITICUS.VATICANUS"
    ]
  language := .greek
  originalPhrase :=
    "ἀνακεφαλαιώσασθαι τὰ πάντα ἐν τῷ Χριστῷ … Τῇ γὰρ χάριτί ἐστε σεσῳσμένοι διὰ πίστεως· καὶ τοῦτο οὐκ ἐξ ὑμῶν, θεοῦ τὸ δῶρον"
  transliteration :=
    "anakephalaiōsasthai ta panta en tōi Christōi … Tēi gar chariti este sesōismenoi dia pisteōs; kai touto ouk ex hymōn, theou to dōron"
  morphologicalAndSyntacticAnalysis :=
    "In Eph 1:10 ἀνακεφαλαιώσασθαι is aorist middle infinitive of ἀνακεφαλαιόω (‘sum up, gather \
    together under one head’, cognate with κεφάλαιον and resonating with κεφαλή in 1:22). Its object \
    τὰ πάντα (‘all things’) is unpacked by the merism τὰ ἐπὶ τοῖς οὐρανοῖς καὶ τὰ ἐπὶ τῆς γῆς \
    (‘things in the heavens and things on the earth’). In Greco-Roman rhetoric (Aristotle, Rhetoric \
    3.19; Quintilian, Institutio Oratoria 6.1.1) ἀνακεφαλαίωσις gathers scattered elements into one \
    coherent head; compare Paul's use in Rom 13:9. In Eph 2:8 the periphrastic perfect passive ἐστε \
    σεσῳσμένοι (‘you have been saved [and remain in that state]’) takes feminine dative τῇ χάριτι \
    (‘by grace’) and feminine genitive διὰ πίστεως (‘through faith’). The resumptive demonstrative \
    τοῦτο (‘and this is not from yourselves; it is God's gift’) is neuter singular nominative, \
    disagreeing in grammatical gender with both feminine χάρις and feminine πίστις. In standard Koine \
    syntax a neuter demonstrative sums up the whole preceding clause (‘being saved by grace through \
    faith’), reinforced by v. 9 οὐκ ἐξ ἔργων (‘not from works’) and v. 10 κτισθέντες … ἐπὶ ἔργοις \
    ἀγαθοῖς, where good works are the prepared path of those already created in Christ."
  secondTempleAndManuscriptEvidence :=
    "P46, א, A, B, and D unanimously attest ἀνακεφαλαιώσασθαι τὰ πάντα in Eph 1:10 and neuter τοῦτο \
    … θεοῦ τὸ δῶρον in Eph 2:8. At Eph 1:10, P46, א, B, and D read τὰ ἐπὶ τοῖς οὐρανοῖς, whereas A \
    and the Majority text assimilate to τὰ ἐν τοῖς οὐρανοῖς; both preserve universal heavenly and \
    earthly scope. In early patristic reception, Irenaeus (Against Heresies 3.18.1; 3.21.10) makes \
    Eph 1:10's ἀνακεφαλαίωσις the centerpiece of his recapitulation theology, while John Chrysostom \
    (Homilies on Ephesians 4) reads τοῦτο in 2:8 as embracing the whole saving event including faith \
    conceptually without claiming gendered concord with feminine πίστις."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.SC009.R1"
        readingLabel := "Neuter τοῦτο in Ephesians 2:8 agrees grammatically in gender with feminine πίστις as its sole direct lexical antecedent"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "τοῦτο is nominative neuter singular, whereas both χάρις and πίστις are feminine nouns. \
          Greek grammatical concord bars treating πίστις alone as the gendered lexical antecedent; \
          neuter τοῦτο instead resumes the whole preceding proposition of salvation by grace through faith." }
    , { readingId? := some "R.PAUL.EPH.2.1-22.GIFT_GROUNDED_STANDING"
        readingLabel := "Neuter τοῦτο sums up the entire saving event by grace through faith as God's gift preceding good works"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Follows standard Koine clausal-reference syntax for neuter demonstratives and coheres with \
          οὐκ ἐξ ἔργων (v. 9) and good works as the subsequent prepared path (v. 10)." }
    , { readingId? := some "R.PAUL.EPH.2.1-22.FAITH_AS_GIFT"
        readingLabel := "By conceptual inclusion (constructio ad sensum), the gift of the saving event encompasses trusting itself"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Although strict gender concord with feminine πίστις fails, a neuter clause-summary can \
          conceptually embrace the response within the saving event. Isolating faith as an \
          unconditionally implanted act independent of free reception requires an extra theological premise." }
    , { readingId? := some "R.PAUL.EPH.2.1-22.SHARED_CITIZENSHIP"
        readingLabel := "Grace brings formerly estranged Gentiles and Israel into shared household citizenship"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by the second-person plural declaration συμπολῖται τῶν ἁγίων καὶ \
          οἰκεῖοι τοῦ θεοῦ in v. 19 grounded in one Spirit (v. 18)." }
    , { readingId? := some "R.ER.EPH1.RECAPITULATION_UNIVERSAL"
        readingLabel := "Cosmic recapitulation culminates in harmonious restoration of all heavenly and earthly beings"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Supported by the unrestricted merism τὰ πάντα … τὰ ἐπὶ τοῖς οὐρανοῖς καὶ τὰ ἐπὶ τῆς γῆς \
          and the unifying sense of ἀνακεφαλαιώσασθαι, while requiring integration with Eph 5:5-6." }
    , { readingId? := some "R.ER.EPH1.RECAPITULATION_SOVEREIGN_ORDER"
        readingLabel := "Sovereign headship unites redeemed realms while bringing rebellious powers under final subjection"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Supported by Eph 1:21-22 (all powers placed under Christ's feet) alongside Eph 5:5-6's \
          warning regarding inheritance exclusion." }
    ]
  frictionResolutionSummary :=
    "Ephesians 2:8-10 separates gift-grounded belonging (οὐκ ἐξ ἔργων) from subsequent entrusted good \
    works (ἐπὶ ἔργοις ἀγαθοῖς), while Eph 1:10 leaves the exact relation between cosmic headship and \
    individual destiny open. The formal witness constructs a community where universal belonging by \
    gift precludes performance-purchased standing while coexisting with real historical omission, \
    differentiated vocation, and strictly monotone growth."
  formalWitnessTheorem :=
    `DDF.Reality.JusticeRedressAndFinality.gift_loss_vocation_and_growth_coexist

private def firstTimothyUniversalWill : PhilologicalDossier where
  dossierId := "PHIL.SC.010"
  hingeOrDomain := "Universal salvific desire, ransom for all, and the adverb malista"
  title := "1 Timothy 2:3-6 and 4:10: thelei, antilytron hyper pantōn, and malista"
  sourceIds :=
    [ "SRC.NT.1TIM.2.3-6"
    , "SRC.NT.1TIM.4.10"
    , "SRC.HIS.SINAITICUS.VATICANUS"
    , "SRC.HISX.ALEXANDRINUS"
    ]
  language := .greek
  originalPhrase :=
    "ὃς πάντας ἀνθρώπους θέλει σωθῆναι … ὁ δοὺς ἑαυτὸν ἀντίλυτρον ὑπὲρ πάντων … ὅς ἐστιν σωτὴρ πάντων ἀνθρώπων μάλιστα πιστῶν"
  transliteration :=
    "hos pantas anthrōpous thelei sōthēnai … ho dous heauton antilytron hyper pantōn … hos estin sōtēr pantōn anthrōpōn malista pistōn"
  morphologicalAndSyntacticAnalysis :=
    "In 1 Tim 2:4 the present active indicative θέλει (‘desires, wishes, wills’) governs the accusative \
    and aorist passive infinitive πάντας ἀνθρώπους … σωθῆναι coordinated with εἰς ἐπίγνωσιν ἀληθείας \
    ἐλθεῖν (‘to come to a knowledge of truth’). While 2:1-2 urges prayers ὑπὲρ πάντων ἀνθρώπων \
    including kings and officials, the theological ground in 2:5-6 appeals not merely to civic classes \
    but to universal creation monotheism (εἷς γὰρ θεός) and Christ's shared humanity (ἄνθρωπος Χριστὸς \
    Ἰησοῦς) as mediator and ἀντίλυτρον ὑπὲρ πάντων (‘ransom in place of / on behalf of all’, NT \
    hapax combining ἀντί and λύτρον, echoing Mark 10:45). In 1 Tim 4:10 σωτὴρ πάντων ἀνθρώπων μάλιστα \
    πιστῶν uses the superlative adverb μάλιστα (‘most of all, especially, above all’). Across the New \
    Testament (12 occurrences, e.g. Gal 6:10, 1 Tim 5:8, 5:17), μάλιστα ordinarily singles out a \
    prominent subset within a broader class rather than erasing the broader class. Skeat (JTS 30, \
    1979, 173-177) noted papyrological contexts where μάλιστα can carry a specifying nuance (‘namely, \
    in particular’), yet reducing πάντων ἀνθρώπων exclusively to believers remains syntactically \
    strained against the explicit two-term contrast and 1 Tim 2:4-6."
  secondTempleAndManuscriptEvidence :=
    "Neither P46 nor Codex Vaticanus (B / 03) contains the Pastoral Epistles, and Codex Ephraemi \
    (C / 04) is lacunose at 1 Tim 2:4-6 (though C is extant at 1 Tim 4:10). At 1 Tim 2:4-6, extant \
    early uncials Codex Sinaiticus (א / 01), Codex Alexandrinus (A / 02), Codex Claromontanus \
    (D / 06), Augiensis (F / 010), and Boernerianus (G / 012), together with critical edition NA28, \
    preserve πάντας ἀνθρώπους θέλει σωθῆναι and ἀντίλυτρον ὑπὲρ πάντων. At 1 Tim 4:10, א, A, C, \
    and D attest σωτὴρ πάντων ἀνθρώπων μάλιστα πιστῶν; the opening verb varies between ἀγωνιζόμεθα \
    (‘we strive’, א*, A, C, NA28) and ὀνειδιζόμεθα (‘we suffer reproach’, א², D, Majority), leaving \
    the soteriological clause completely stable. In Hellenistic Jewish and civic usage (Psalms of \
    Solomon 17:3; Philo, De Specialibus Legibus 1.252), σωτήρ spans both providential preserver and \
    eschatological deliverer, while 4 Macc 6:29 and 17:21 supply the cognate ἀντίψυχον parallel for \
    self-giving ransom vocabulary."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.SC010.R1"
        readingLabel := "1 Timothy 2:4-6 asserts as an already-completed indicative fact that every human is presently saved without coming to truth"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "θέλει expresses divine desire governing prospective infinitives (σωθῆναι, ἐλθεῖν) within an \
          exhortation to ongoing intercession and witness, not a completed past indicative asserting \
          present universal reception." }
    , { readingId? := some "R.ER.1TIM2.UNIVERSAL_SALVIFIC_WILL"
        readingLabel := "Unrestricted universal salvific desire (θέλει) and ransom provision (ἀντίλυτρον ὑπὲρ πάντων) for every person"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly fits unrestricted πάντας ἀνθρώπους, the universal monotheistic and anthropological \
          ground in vv. 5-6, and lexical uses of θέλω for genuine volitional desire governing \
          prospective infinitives (whether or not every individual complies; cf. Matt 23:37). Pairing \
          this lexical scope with a formal non-coercive freedom model belongs to Stage 2." }
    , { readingId? := some "R.ER.1TIM2.ALL_CLASSES_RESTRICTION"
        readingLabel := "All-classes-of-people reading restricting πάντας ἀνθρώπους to social ranks compatible with particular election"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Motivated by the mention of kings and officials in 2:2, yet strained because the explanatory \
          warrant in 2:5-6 appeals to one God and one human Mediator for humankind as such rather than \
          civic strata." }
    , { readingId? := some "R.ER.1TIM2.EFFICACIOUS_UNIVERSALISM"
        readingLabel := "Efficacious universalism inferring that God's desire for all and ransom for all must ultimately save everyone"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Draws real force from the universal scope of πάντας in 2:4, 6 and 4:10, yet adds a \
          theological premise that divine θέλω here is unconditionally efficacious against every \
          creaturely refusal." }
    , { readingId? := some "R.ER.1TIM4.TEMPORAL_AND_ETERNAL"
        readingLabel := "Two-tier reading: providential preserver or provisional Savior of all, realized eternal Savior especially of believers"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Preserves the ordinary superlative sense of μάλιστα (‘especially’) alongside the attested \
          Hellenistic breadth of σωτήρ covering both providential preservation and eschatological rescue." }
    , { readingId? := some "R.ER.1TIM4.STAGED_UNIVERSAL"
        readingLabel := "Staged universal-salvation reading taking σωτήρ univocally with believers saved first and especially"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Maintains both a univocal soteriological sense of σωτήρ (linking 4:10 directly to 2:3-4) and \
          the comparative sense of μάλιστα, while adding a staged eschatological timetable." }
    , { readingId? := some "R.ER.1TIM4.EXPLICATIVE_MALISTA"
        readingLabel := "Epexegetical reading taking μάλιστα as ‘namely’ to narrow ‘all people’ exclusively to believers"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Appeals to rare specifying parallels documented by Skeat, yet sits awkwardly with the \
          explicit pairing of πάντων ἀνθρώπων and πιστῶν, which mirrors the broad-class/subset pattern \
          of Gal 6:10." }
    ]
  frictionResolutionSummary :=
    "First Timothy 2:3-6 and 4:10 give strong lexical weight to universal divine goodwill and universal \
    ransom provision while leaving the final extent of personal reception formally open. The formal \
    Pascha witness proves that accomplished offering and universal representation through shared human \
    nature remain consistent with both a history where some represented person never receives and a \
    history where every represented person eventually receives."
  formalWitnessTheorem :=
    `DDF.ChristologyAndGrace.shared_nature_does_not_settle_reception

private def hebrewsApostasyWarnings : PhilologicalDossier where
  dossierId := "PHIL.SC.011"
  hingeOrDomain := "High-handed apostasy warnings, participial aspect, and self-hardening thresholds"
  title := "Hebrews 6:4-8 and 10:26-31: adynaton palin anakainizein and present participle hamartanontōn"
  sourceIds :=
    [ "SRC.NT.CR.HEB.6.4-8"
    , "SRC.NT.HEB.10.26-31"
    , "SRC.HIS.P46"
    , "SRC.HIS.SINAITICUS.VATICANUS"
    ]
  language := .greek
  originalPhrase :=
    "Ἀδύνατον γὰρ τοὺς ἅπαξ φωτισθέντας … καὶ παραπεσόντας, πάλιν ἀνακαινίζειν εἰς μετάνοιαν, ἀνασταυροῦντας … / Ἑκουσίως γὰρ ἁμαρτανόντων ἡμῶν μετὰ τὸ λαβεῖν τὴν ἐπίγνωσιν τῆς ἀληθείας, οὐκέτι περὶ ἁμαρτιῶν ἀπολείπεται θυσία"
  transliteration :=
    "Adynaton gar tous hapax phōtisthentas … kai parapesontas, palin anakainizein eis metanoian, anastaurountas … / Hekousiōs gar hamartanontōn hēmōn meta to labein tēn epignōsin tēs alētheias, ouketi peri hamartiōn apoleipetai thysia"
  morphologicalAndSyntacticAnalysis :=
    "In Heb 6:4-6 fronted predicate adjective Ἀδύνατον (‘impossible’) governs the present active \
    infinitive πάλιν ἀνακαινίζειν εἰς μετάνοιαν (‘to renew again to repentance’, with its logical \
    agent unexpressed). A single definite article τούς binds all five aorist participles \
    (φωτισθέντας, γευσαμένους, γενηθέντας, γευσαμένους, παραπεσόντας), establishing that those who \
    fall away (παραπεσόντας, NT hapax) are grammatically the same persons who shared genuine \
    illumination and the Holy Spirit. In v. 6 the aspect shifts sharply from aorist to two present \
    active participles, ἀνασταυροῦντας (‘re-crucifying for themselves’) and παραδειγματίζοντας \
    (‘holding up to public contempt’), which depict action contemporaneous with ἀνακαινίζειν and admit \
    either causal (‘because they crucify’) or temporal (‘while they continue crucifying’) force. In \
    Heb 10:26 the genitive absolute Ἑκουσίως γὰρ ἁμαρτανόντων ἡμῶν fronts the adverb ἑκουσίως \
    (‘willfully, deliberately’) before the present active participle ἁμαρτανόντων (‘if/while we go on \
    sinning willfully’). Verse 29 concretely defines this offense as trampling the Son of God, \
    profaning covenant blood, and outraging the Spirit of grace, targeting settled apostasy rather \
    than isolated lapses or repentant weakness."
  secondTempleAndManuscriptEvidence :=
    "P46, א, A, B, C, and D unanimously attest Heb 6:4-8. Codex Vaticanus (B) breaks off at Heb 9:14, \
    while P46, א, A, and D firmly attest Heb 10:26-31 (in v. 30, P46, א*, and NA28 omit λέγει κύριος \
    after ἐγὼ ἀνταποδώσω, whereas א², A, and D add it from Rom 12:19). In Second-Temple covenant \
    law, Num 15:27-31 LXX contrasts inadvertent sins (ἀκουσίως, covered by sacrifice) with defiant \
    high-handed rebellion (ἐν χειρὶ ὑπερηφανίας, leaving no sacrificial recourse), and the Qumran \
    Community Rule (1QS 8:21-24; 9:1) similarly separates inadvertent faults from defiant breach \
    (ביד רמה) that incurs expulsion. In early Christian reception, both Tertullian (De Pudicitia 20) \
    and the Shepherd of Hermas (Mandate 4.3) wrestled with the severity of Heb 6:4-6 in post-baptismal \
    penance debates, while later Greek commentators often restricted ἀνακαινίζειν to forbidding a \
    second baptism rather than excluding divine mercy toward a penitent."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.SC011.R1"
        readingLabel := "Hebrews 6:4-6 and 10:26 pronounce irrevocable doom upon any believer who commits a single past sin or stumbles and repents"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Fronted ἑκουσίως with present participle ἁμαρτανόντων (10:26), defined in v. 29 as trampling \
          the Son and profaning covenant blood, echoes Num 15:30's high-handed apostasy, and 6:6's \
          present participles depict ongoing public repudiation rather than an isolated lapse." }
    , { readingId? := some "R.CR.HEB6.IRREVERSIBLE_HARDENING_SEAL"
        readingLabel := "Settled apostasy after genuine illumination reaches an objective threshold of irreversible hardening"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Sustained by fronted Ἀδύνατον, the single article τούς uniting real participation with \
          falling away, the burned-field outcome of 6:8, and οὐκέτι … ἀπολείπεται θυσία in 10:26." }
    , { readingId? := some "R.CR.HEB6.HUMAN_INABILITY_DIVINE_GRACE"
        readingLabel := "Active ἀνακαινίζειν and present participles bar renewal during ongoing repudiation or by human ministry without foreclosing divine grace"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Grammatically supported by the unexpressed agent of active ἀνακαινίζειν and the temporal \
          contemporaneous reading of present participles ἀνασταυροῦντας and παραδειγματίζοντας \
          (‘so long as they are re-crucifying’)." }
    , { readingId? := some "R.CR.HEB6.COVENANTAL_PERSEVERANCE_WARNING"
        readingLabel := "Severe covenant warning functions as a pastoral means preserving genuine believers and exposing nominal adherence"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Motivated by the immediate encouragement in Heb 6:9 (‘we are convinced of better things’), \
          yet reducing the five intense participatory participles governed by one article τούς in 6:4-5 \
          to merely external contact strains their plain wording." }
    , { readingId? := some "R.ER.HEB10.IRREVERSIBLE_APOSTASY"
        readingLabel := "Deliberate, persistent repudiation of known grace leaves no alternative atoning sacrifice"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly reflects the logic of 10:26-29: because Christ's offering is singular and final, \
          repudiating it leaves no second sacrificial recourse." }
    , { readingId? := some "R.ER.HEB10.MEANS_OF_PERSEVERANCE"
        readingLabel := "Warning serves pastorally as a preservative deterrent alongside Heb 10:39"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Fits the pastoral assurance of 10:32-39, yet guaranteeing that no true participant addressed \
          in 10:26-29 can actually apostatize requires an independent perseverance premise." }
    ]
  frictionResolutionSummary :=
    "Hebrews 6:4-8 and 10:26-31 target deliberate, persistent repudiation rather than isolated moral \
    failure, leaving open whether impossibility marks a self-hardening threshold or persists strictly \
    during active repudiation. In the formal Hinge 4 hardening model, under a hardening threshold of \
    limit + 1 declines, refusal binds if and only if the threshold is reached (limit ≤ t), while \
    every prior refusal leaves future assent open."
  formalWitnessTheorem :=
    `DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.hardening_binds_exactly_at_threshold

private def jamesLivingFaith : PhilologicalDossier where
  dossierId := "PHIL.SC.012"
  hingeOrDomain := "Anaphoric faith, demonstrative vindication, and canonical synthesis with Paul"
  title := "James 2:14-26: anaphoric hē pistis and demonstrative dikaioutai versus Pauline erga nomou"
  sourceIds :=
    [ "SRC.NT.CR.JAS.2.14-26"
    , "SRC.OT.TH.GEN.15.1-6"
    , "SRC.NT.PAUL.ROM.3.21-26"
    , "SRC.HIS.SINAITICUS.VATICANUS"
    ]
  language := .greek
  originalPhrase :=
    "μὴ δύναται ἡ πίστις σῶσαι αὐτόν; … ἐκ τῶν ἔργων μου τὴν πίστιν … ὁρᾶτε ὅτι ἐξ ἔργων δικαιοῦται ἄνθρωπος καὶ οὐκ ἐκ πίστεως μόνον"
  transliteration :=
    "mē dynatai hē pistis sōsai auton? … ek tōn ergōn mou tēn pistin … horate hoti ex ergōn dikaioutai anthrōpos kai ouk ek pisteōs monon"
  morphologicalAndSyntacticAnalysis :=
    "Three Greek syntactic markers define James 2:14-26. First, in v. 14 ἐὰν πίστιν λέγῃ τις ἔχειν \
    ἔργα δὲ μὴ ἔχῃ uses λέγῃ (‘if someone claims to have faith’) for an unverified verbal profession; \
    the following question μὴ δύναται ἡ πίστις σῶσαι αὐτόν employs μή (expecting a negative answer) \
    and the anaphoric definite article ἡ before πίστις (‘that [bare, workless] faith’), targeting \
    the workless claim just described rather than saving trust as such. Second, v. 18 introduces a \
    diatribe interlocutor (ἀλλ᾽ ἐρεῖ τις· σὺ πίστιν ἔχεις κἀγὼ ἔργα ἔχω. δεῖξόν μοι τὴν πίστιν σου \
    χωρὶς τῶν ἔργων, κἀγώ σοι δείξω ἐκ τῶν ἔργων μου τὴν πίστιν) whose speaker boundaries are \
    genuinely contested because ancient uncials omit quotation marks: scholars divide between (a) \
    ending the objector's speech after ἔργα ἔχω (NA28 punctuation, treating σὺ / κἀγώ as 'one has \
    faith, another has works', after which James issues the evidential challenge δεῖξόν μοι / δείξω), \
    (b) extending the interlocutor's quotation through the end of v. 18 (or through v. 19, casting \
    the speaker as a sympathetic ally or challenging interlocutor before James resumes at v. 19 or \
    v. 20), and (c) treating σὺ ... κἀγώ as an ironic role-reversal. Across every boundary choice, \
    vv. 18-23 frame the argument evidentially via δείκνυμι, the demons' bare propositional \
    orthodoxy (πιστεύουσιν καὶ φρίσσουσιν, v. 19), and Abraham's offering of Isaac in Gen 22, which \
    completed (ἐτελειώθη, v. 22) his faith and fulfilled (ἐπληρώθη, v. 23) Gen 15:6's earlier verdict. \
    Third, in v. 24 James writes ἐξ ἔργων δικαιοῦται ἄνθρωπος καὶ οὐκ ἐκ πίστεως μόνον, never using \
    Paul's phrase ἔργα νόμου (Rom 3:28; Gal 2:16). James's ἔργα are concrete mercy to naked and hungry \
    siblings (vv. 15-16), Abraham's obedience, and Rahab's welcome, while δικαιόω spans both forensic \
    acquittal and demonstrative vindication (‘is shown to be righteous’, cf. Matt 11:19; Luke 7:35)."
  secondTempleAndManuscriptEvidence :=
    "Codex Sinaiticus (א), Alexandrinus (A), Vaticanus (B), and Ephraemi (C*) agree on χωρὶς τῶν \
    ἔργων (‘apart from works’) in v. 18 over against the later Majority reading ἐκ τῶν ἔργων, and \
    omit τοίνυν in v. 24. At v. 19 א and A read εἷς ἐστιν ὁ θεός while B reads εἷς ὁ θεός ἐστιν, \
    both echoing the Greek Shema (Deut 6:4 LXX) to expose purely verbal monotheism. In Second-Temple \
    Jewish exegesis, 1 Macc 2:52 and Jubilees 17:15-18:16 already linked Gen 15:6 directly to the \
    testing of Abraham in Gen 22 as unified proof of covenantal faithfulness, showing that James draws \
    on an established Jewish reception of Abraham rather than lexically negating Paul's polemic against \
    boundary-marking ἔργα νόμου."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.SC012.R1"
        readingLabel := "James 2:14 denies that genuine living faith saves or demands Mosaic ἔργα νόμου to purchase covenant entry"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Anaphoric ἡ πίστις refers specifically to a bare verbal claim lacking works (λέγῃ τις ἔχειν \
          … ἔργα δὲ μὴ ἔχῃ), and James never writes ἔργα νόμου, defining ἔργα concretely through mercy \
          to needy siblings, Abraham's fidelity, and Rahab's hospitality." }
    , { readingId? := some "R.PHIL.SC012.R2"
        readingLabel := "James 2:14-26 allows bare intellectual orthodoxy without embodied mercy to suffice for salvation"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "The μή-question in v. 14 expects a flat denial, v. 17 pronounces workless faith νεκρά … \
          καθ᾽ ἑαυτήν, v. 19 likens bare creedal assent to shuddering demons, and v. 24 explicitly \
          rejects ἐκ πίστεως μόνον." }
    , { readingId? := some "R.CR.JAS2.DEMONSTRATIVE_FAITH_COMPLEMENT"
        readingLabel := "Evidential-vindication reading: embodied works demonstrate and vindicate living faith, complementing Paul"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly supported by anaphoric ἡ πίστις (v. 14), the δεῖξον / δείξω evidential frame \
          (v. 18), the attested demonstrative sense of δικαιόω (Matt 11:19), and Gen 22 fulfilling \
          Gen 15:6's prior reckoning (v. 23)." }
    , { readingId? := some "R.CR.JAS2.SYNERGISTIC_FINAL_JUSTIFICATION"
        readingLabel := "Synergistic reading: enacted mercy and faithful deeds genuinely cooperate with faith in final justification"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly reflects the unvarnished phrasing ἐξ ἔργων δικαιοῦται ἄνθρωπος καὶ οὐκ ἐκ πίστεως \
          μόνον (v. 24) and the cooperation verb συνήργει (v. 22); harmonizing it with Rom 3:28 and \
          4:5 requires distinguishing initial standing from final eschatological vindication." }
    , { readingId? := none
        readingLabel := "Rival speaker boundaries in James 2:18-19 (extending the interlocutor's speech through v. 18b or v. 19 rather than stopping after ἔργα ἔχω)"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Because early Greek manuscripts lack quotation marks, closing the interlocutor's speech \
          at v. 18a (NA28), v. 18b, or v. 19 remains an active exegetical debate; extending it \
          through v. 18b-19 requires recasting ἀλλ᾽ ἐρεῖ τις as introducing an ally or complex \
          diatribe voice rather than a straightforward objector." }
    ]
  frictionResolutionSummary :=
    "James 2:14-26 rules out dead verbal assent without contradicting gift-grounded standing, while \
    leaving open whether works demonstrate existing righteousness or cooperate in final vindication. \
    In the formal recipient model, receiving the composite gift in Christ updates forensic standing \
    (righteousStanding = true) and strictly advances renewed active capacity (renewedPowers) together \
    while keeping historical responsibility and restitution coordinates intact."
  formalWitnessTheorem :=
    `DDF.ChristologyAndGrace.standing_and_growth

private def johannineBirthDrawingAndBread : PhilologicalDossier where
  dossierId := "PHIL.SC.013"
  hingeOrDomain := "Birth from above, non-coercive drawing, and incarnate communion"
  title := "John 3:3-8, 6:35-58, and 12:32: anōthen, helkō, and trōgō"
  sourceIds :=
    [ "SRC.NT.JA.JOHN.3.3-8"
    , "SRC.NT.JOHN.6.37-44"
    , "SRC.NT.JA.JOHN.6.51-58"
    , "SRC.NT.JOHN.12.32"
    , "SRC.HIS.P66.P75"
    ]
  language := .greek
  originalPhrase :=
    "ἐὰν μή τις γεννηθῇ ἄνωθεν … ἐξ ὕδατος καὶ πνεύματος … ἐὰν μὴ ὁ πατὴρ … ἑλκύσῃ αὐτόν … ὁ τρώγων μου τὴν σάρκα … πάντας ἑλκύσω πρὸς ἐμαυτόν"
  transliteration :=
    "ean mē tis gennēthēi anōthen … ex hydatos kai pneumatos … ean mē ho patēr … helkysēi auton … ho trōgōn mou tēn sarka … pantas helkysō pros emauton"
  morphologicalAndSyntacticAnalysis :=
    "Three Johannine lexical cruces connect regeneration, grace, and abiding. In John 3:3, 7 the \
    adverb ἄνωθεν carries intentional double sense: ‘from above’ (its uniform sense elsewhere in John: \
    3:31; 19:11, 23) and ‘again’ (the sense Nicodemus takes up via δεύτερον in v. 4). In 3:5 a single \
    preposition ἐξ governs coordinated anarthrous ὕδατος καὶ πνεύματος, evoking Ezek 36:25-27's \
    single cleansing-and-Spirit renewal expected of a teacher of Israel (3:10) while remaining open to \
    baptismal initiation (3:22-26). In John 6:44 ἐὰν μὴ ὁ πατὴρ … ἑλκύσῃ αὐτόν sets the Father's \
    drawing (aorist active subjunctive of ἕλκω) as a necessary condition for coming to Jesus, paired \
    with κἀγὼ ἀναστήσω αὐτόν. Crucially, v. 45 immediately glosses how the Father draws through Isa \
    54:13: ‘taught by God’ and ‘everyone who has heard and learned from the Father’, matching relational \
    drawing in LXX Jer 38:3 (MT 31:3) rather than mechanical dragging; John 12:32 then uses the same \
    verb in the future indicative (πάντας ἑλκύσω) for the lifted-up Jesus. In John 6:54-58 present \
    participle τρώγων replaces ἐσθίω (vv. 49-53); yet in Hellenistic Koine τρώγω functions as a standard \
    present-stem verb for ordinary eating (Matt 24:38; John 13:18 citing Ps 41:9), and v. 63 \
    explicitly bars a crass flesh-only misunderstanding (ἡ σὰρξ οὐκ ὠφελεῖ οὐδέν)."
  secondTempleAndManuscriptEvidence :=
    "P66, P75, א, and B all preserve John 3:3-8 and 6:37-58, while Codex Alexandrinus (A) is lacunose \
    across John 6:50-8:52. At John 3:8, P66, P75, A, B, and NA28 read ἐκ τοῦ πνεύματος, whereas א \
    harmonizes with v. 5 by expanding to ἐκ τοῦ ὕδατος καὶ τοῦ πνεύματος. At John 6:56 Codex Bezae (D) \
    inserts a Western liturgical expansion referencing the body of the Son of Man as bread of life, \
    whereas P66, P75, א, and B transmit the concise reciprocal formula ἐν ἐμοὶ μένει κἀγὼ ἐν αὐτῷ. \
    At John 12:32, P75, א², A, B, and NA28 read masculine πάντας (‘all people’), while P66, א*, and D \
    read neuter πάντα (‘all things’). Prophetic Jewish intertexts supply the governing vocabulary: \
    Ezek 36:25-27 pairs cleansing water with a new Spirit, and LXX Jer 38:3 (εἵλκυσά σε εἰς οἰκτίρημα) \
    depicts divine drawing as compassionate covenantal persuasion."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.SC013.R1"
        readingLabel := "Greek τρώγων in John 6:54-58 lexically forces literal cannibalistic ingestion or overrides v. 63 on Spirit and flesh"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "In Hellenistic Greek τρώγω serves as an ordinary present-stem verb for eating (John 13:18; \
          Matt 24:38), and John 6:63 explicitly excludes a flesh-only literalism (τὸ πνεῦμά ἐστιν τὸ \
          ζῳοποιοῦν, ἡ σὰρξ οὐκ ὠφελεῖ οὐδέν)." }
    , { readingId? := some "R.PHIL.SC013.R2"
        readingLabel := "The verb ἕλκω in John 6:44 lexically requires coercive dragging against human understanding rather than illuminating instruction"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "John 6:45 immediately explains the Father's drawing through Isa 54:13 as being ‘taught by \
          God’ and ‘hearing and learning from the Father’, echoing relational drawing in LXX Jer 38:3." }
    , { readingId? := some "R.JA.JOHN3.PROPHETIC_CLEANSING_NEW_BIRTH"
        readingLabel := "Single preposition ἐξ ὕδατος καὶ πνεύματος evokes Ezekiel 36's unified cleansing and Spirit rebirth from above"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by the single governing preposition, the primary Johannine meaning ‘from \
          above’ of ἄνωθεν, and v. 10's expectation that a teacher of Israel should recognize the motif." }
    , { readingId? := some "R.JA.JOHN3.SACRAMENTAL_BAPTISMAL_BIRTH"
        readingLabel := "Water and Spirit in John 3:5 point to sacramental baptismal initiation joined with the Spirit"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Supported by the immediate baptizing setting in John 3:22-26 and early patristic reception, \
          while requiring extension beyond Nicodemus's scriptural horizon in v. 10." }
    , { readingId? := some "R.GA.JOHN6.44.EFFECTUAL_DRAWING"
        readingLabel := "The Father's drawing effectively brings those given to the Son so that the Son raises them on the last day"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Sustained by the tight sequence from ἑλκύσῃ αὐτόν to κἀγὼ ἀναστήσω αὐτόν in 6:44 alongside \
          6:37's πᾶν ὃ δίδωσίν μοι ὁ πατὴρ πρὸς ἐμὲ ἥξει." }
    , { readingId? := some "R.GA.JOHN6.44.ENABLING_GRACE"
        readingLabel := "The Father's drawing states a necessary enabling condition (ἐὰν μή) that illuminates without coercing response"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly follows the necessary-condition syntax of ἐὰν μή, the learning explanation of v. 45, \
          and the matching verb ἑλκύσω extended to πάντας in 12:32." }
    , { readingId? := some "R.JA.JOHN6.METAPHORICAL_FAITH_APPROPRIATION"
        readingLabel := "Feeding on Christ's flesh and blood parallels coming and believing in his incarnate self-giving"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly mirrors vv. 35, 40, and 47 where believing carries the identical promise of eternal \
          life and last-day resurrection, reinforced by v. 63." }
    , { readingId? := some "R.JA.JOHN6.EUCHARISTIC_REALISM"
        readingLabel := "Sacramental Eucharistic realism grounds somatic communion in Christ's given flesh and blood"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Supported by the vivid pairing of σάρξ and αἷμα, the future self-gift δώσω … ὑπὲρ τῆς τοῦ \
          κόσμου ζωῆς (v. 51), and mutual indwelling (v. 56), though not proved by τρώγω alone." }
    , { readingId? := some "R.GA.JOHN12.32.NON_COERCIVE_UNIVERSAL_OFFER"
        readingLabel := "The lifted-up Jesus extends a multiethnic, universal drawing that leaves personal response open"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Fits the arrival of the Greeks in 12:20, the illuminating drawing of 6:45, and the persistent \
          unbelief still attested immediately in 12:37." }
    , { readingId? := some "R.GA.JOHN12.32.UNIVERSAL_RESTORATION"
        readingLabel := "The lifted-up Jesus will eventually draw every individual effectively to himself"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Combines unrestricted masculine πάντας (or P66's neuter πάντα) in 12:32 with an infallibly \
          effectual sense of ἕλκω from 6:44, requiring an additional premise overcoming the preference \
          for darkness in John 3:19-20." }
    ]
  frictionResolutionSummary :=
    "John 3, 6, and 12 unite divine initiative from above (ἄνωθεν) and illuminating drawing (glossed \
    as hearing and learning) with enduring communion, excluding both coercive dragging and crass \
    cannibalistic literalism. In the formal enabling-grace theorem, enabling care preserves the choice \
    menu, removes distortion, strictly lowers a compulsive barrier, strictly enlarges authentic \
    options, and leaves both assent and refusal open so free agreement holds precisely upon assent."
  formalWitnessTheorem :=
    `DDF.Theology.GraceFreedomAndNonCoercivePersuasion.enabling_grace_expands_freedom

private def firstJohnHilasmosAndLove : PhilologicalDossier where
  dossierId := "PHIL.SC.014"
  hingeOrDomain := "Universal atoning scope, divine love ontology, and non-convertible predication"
  title := "1 John 2:2 and 4:7-21: hilasmos for the whole world and non-convertible ho theos agapē estin"
  sourceIds :=
    [ "SRC.NT.CR.1JOHN.2.2"
    , "SRC.NT.CR.1JOHN.4.7-21"
    , "SRC.HIS.SINAITICUS.VATICANUS"
    , "SRC.HISX.ALEXANDRINUS"
    ]
  language := .greek
  originalPhrase :=
    "καὶ αὐτὸς ἱλασμός ἐστιν περὶ τῶν ἁμαρτιῶν ἡμῶν, οὐ περὶ τῶν ἡμετέρων δὲ μόνον ἀλλὰ καὶ περὶ ὅλου τοῦ κόσμου … ὅτι ὁ θεὸς ἀγάπη ἐστίν … ἡ τελεία ἀγάπη ἔξω βάλλει τὸν φόβον"
  transliteration :=
    "kai autos hilasmos estin peri tōn hamartiōn hēmōn, ou peri tōn hēmeterōn de monon alla kai peri holou tou kosmou … hoti ho theos agapē estin … hē teleia agapē exō ballei ton phobon"
  morphologicalAndSyntacticAnalysis :=
    "In 1 John 2:2 masculine singular ἱλασμός (occurring in the NT only here and 1 John 4:10) names \
    Christ himself as enduring atoning means περὶ τῶν ἁμαρτιῶν ἡμῶν. The correlative construction \
    οὐ περὶ τῶν ἡμετέρων δὲ μόνον ἀλλὰ καὶ περὶ ὅλου τοῦ κόσμου (‘not for ours only, but also for \
    the whole world’) places exhaustive ὅλου in emphatic predicate position before τοῦ κόσμου; \
    elsewhere in 1 John (5:19, ὁ κόσμος ὅλος ἐν τῷ πονηρῷ κεῖται), the identical phrase denotes the \
    alienated human world outside the believing fellowship. In 1 John 4:8 and 4:16, ὁ θεὸς ἀγάπη \
    ἐστίν pairs articular definite subject ὁ θεός with anarthrous predicate nominative ἀγάπη. In \
    Koine copulative grammar, an articular subject with an anarthrous predicate yields a qualitative, \
    non-convertible assertion (‘God's nature is love’), barring the reversible conversion ‘love is God’. \
    Verse 10 immediately grounds ἱλασμός in God's own prior love (αὐτὸς ἠγάπησεν ἡμᾶς καὶ ἀπέστειλεν \
    τὸν υἱὸν αὐτοῦ ἱλασμόν), excluding any picture of a hostile Father induced to love from outside, \
    while vv. 17-20 link mature love to confidence at judgment and expose loveless profession as a lie \
    (ψεύστης ἐστίν)."
  secondTempleAndManuscriptEvidence :=
    "Sinaiticus (א), Alexandrinus (A), Vaticanus (B), and Ephraemi (C) unanimously preserve 1 John \
    2:2. For 1 John 4:7-21, א, A, and B transmit the full pericope (C breaks off after 1 John 4:2), \
    and third-century papyrus P9 (P.Oxy. 402) preserves vv. 11-12 and 14-17, directly witnessing \
    ὁ θεὸς ἀγάπη ἐστίν in v. 16. At 4:10, B and NA28 print perfect ἠγαπήκαμεν while א, A, and the \
    Majority text read aorist ἠγαπήσαμεν; at 4:19 א and B omit an explicit object after ἀγαπῶμεν, \
    whereas A supplies τὸν θεόν and the Majority adds αὐτόν. In the LXX, ἱλασμός translates Hebrew \
    סְלִיחָה (‘forgiveness’, Ps 129:4 LXX / MT 130:4; Dan 9:9) and כִּפֻּרִים / חַטָּאת (‘atonement / \
    purification offering’, Lev 25:9; Num 5:8; Ezek 44:27; cf. 2 Macc 3:33), anchoring a strong \
    cleansing-and-reconciliation sense alongside classical Greco-Roman propitiatory usage."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.SC014.R1"
        readingLabel := "Greek ὁ θεὸς ἀγάπη ἐστίν in 1 John 4:8, 16 is grammatically convertible to ‘love is God’, reducing God to an impersonal quality"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Articular ὁ θεός is the definite subject and anarthrous ἀγάπη is a qualitative, \
          non-convertible predicate nominative. Verses 9-10 immediately attribute personal agency to \
          ὁ θεός (‘he loved us and sent his Son’)." }
    , { readingId? := some "R.CR.1JOHN2.2.UNIVERSAL_ATONEMENT_SCOPE"
        readingLabel := "Universal atonement provision: Christ's atoning work reaches the entire human world beyond believers"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly matches the emphatic contrast οὐ … μόνον ἀλλὰ καί and 1 John 5:19's use of ὁ \
          κόσμος ὅλος for humanity outside the fellowship, inviting reception without asserting \
          automatic universal salvation." }
    , { readingId? := some "R.CR.1JOHN2.2.DEFINITE_GLOBAL_ELECT"
        readingLabel := "Global-elect reading restricting ὅλου τοῦ κόσμου to believers across all nations beyond the local assembly"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Appeals to John 11:52's scattered children of God, yet strains the immediate antithesis \
          between ἡμῶν (believers) and ὅλου τοῦ κόσμου as well as 1 John 5:19's unambiguous use of \
          the same phrase for the alienated world." }
    , { readingId? := some "R.CR.1JOHN2.2.EXPIATION_VS_PROPITIATION"
        readingLabel := "Lexical crux weighing sin-cleansing (expiation) against wrath-averting reconciliation (propitiation) in ἱλασμός"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "LXX usage in Lev 25:9, Ps 129:4, and Ezek 44:27 foregrounds forgiveness and sin-purgation, \
          while 1 John 4:10 grounds ἱλασμός in God's own initiating love, excluding pagan appeasement \
          while leaving holy opposition to sin open." }
    , { readingId? := some "R.CR.1JOHN4.LOVE_ONTOLOGY_NON_COERCIVE"
        readingLabel := "God's loving nature grounds non-coercive communion and falsifies hatred behind religious profession"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Sustained by qualitative ὁ θεὸς ἀγάπη ἐστίν, v. 18's expulsion of punitive fear (κόλασις), \
          and v. 20's concrete falsifiability criterion (ψεύστης ἐστίν)." }
    , { readingId? := some "R.CR.1JOHN4.COVENANTAL_ASSURANCE_AT_JUDGMENT"
        readingLabel := "Perfected love expels servile dread specifically as judgment-day confidence for those abiding in God"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Anchored directly in v. 17 (παρρησίαν ἔχωμεν ἐν τῇ ἡμέρᾳ τῆς κρίσεως), preserving final \
          accountability while removing punitive terror for those who abide in love." }
    ]
  frictionResolutionSummary :=
    "First John 2:2 and 4:7-21 root atonement inside God's own loving nature (non-convertible ὁ θεὸς \
    ἀγάπη ἐστίν) rather than arbitrary decree or external placation. The formal Euthyphro resolution \
    proves that under a nature-grounded moral account with necessary aseity, moral verdicts equal the \
    source's fixed nature (neither decree-sensitive nor code-sensitive), stay disjoint from evil, and \
    have the source as their unique independent sustaining ground."
  formalWitnessTheorem :=
    `DDF.Theology.ClassicalAttributesCoherence.euthyphroResolution

private def romansElevenIsraelAndMercy : PhilologicalDossier where
  dossierId := "PHIL.SC.015"
  hingeOrDomain := "Irrevocable covenant fidelity to Israel, Gentile incorporation, and universal mercy"
  title := "Romans 11:25-36: pas Israēl, ametamelēta, and synekleisen tous pantas ... hina tous pantas eleēsēi"
  sourceIds :=
    [ "SRC.NT.ROM.11.25-36"
    , "SRC.OT.GEN.12.1-3"
    , "SRC.HIS.P46"
    , "SRC.HIS.SINAITICUS.VATICANUS"
    ]
  language := .greek
  originalPhrase :=
    "πώρωσις ἀπὸ μέρους τῷ Ἰσραὴλ γέγονεν ἄχρι οὗ τὸ πλήρωμα τῶν ἐθνῶν εἰσέλθῃ, καὶ οὕτως πᾶς Ἰσραὴλ σωθήσεται … ἀμεταμέλητα γὰρ τὰ χαρίσματα καὶ ἡ κλῆσις τοῦ θεοῦ … συνέκλεισεν γὰρ ὁ θεὸς τοὺς πάντας εἰς ἀπείθειαν, ἵνα τοὺς πάντας ἐλεήσῃ"
  transliteration :=
    "pōrōsis apo merous tōi Israēl gegonen achri hou to plērōma tōn ethnōn eiselthēi, kai houtōs pas Israēl sōthēsetai … ametamelēta gar ta charismata kai hē klēsis tou theou … synekleisen gar ho theos tous pantas eis apeitheian, hina tous pantas eleēsēi"
  morphologicalAndSyntacticAnalysis :=
    "Four Greek features control the climax of Rom 9-11. First, in v. 25 πώρωσις (‘hardening, \
    callousness’) is explicitly bounded in both extent (ἀπὸ μέρους, ‘in part’) and duration (ἄχρι οὗ \
    plus aorist subjunctive εἰσέλθῃ, ‘until the fullness of the Gentiles comes in’). Second, in v. 26 \
    καὶ οὕτως πᾶς Ἰσραὴλ σωθήσεται uses the modal adverb οὕτως ('in this way, thus', not purely \
    chronological τότε, though the preceding ἄχρι οὗ clause lends the manner temporal progression). \
    Scholarship distinguishes three competing referents for πᾶς Ἰσραήλ in 11:26: (a) future \
    corporate restoration of ethnic Israel (matching the immediate ethnic contrast between Ἰσραήλ \
    and τὰ ἔθνη in v. 25 seven words earlier and v. 28's patriarchal belovedness); (b) the \
    diachronic historical Jewish remnant (linking πᾶς Ἰσραήλ to the elect remnant of 11:5 across \
    generations); and (c) an expanded Jewish-Gentile church reading (appealing to 9:6's distinction \
    'not all from Israel are Israel' and the olive-tree engrafting of 11:17-24, though strained \
    against the ethnic contrast in 11:25 and 11:28). Third, fronted predicate adjective ἀμεταμέλητα \
    ('irrevocable, without regret', NT only here and 2 Cor 7:10) in v. 29 governs both τὰ χαρίσματα \
    and ἡ κλῆσις τοῦ θεοῦ, anchoring covenant fidelity in God's oath to the patriarchs (v. 28). \
    Fourth, in v. 32 συνέκλεισεν γὰρ ὁ θεὸς τοὺς πάντας εἰς ἀπείθειαν, ἵνα τοὺς πάντας ἐλεήσῃ \
    repeats articular masculine plural τοὺς πάντας identically in both clauses in critical edition \
    NA28, summarizing the two corporate groups (Jews and Gentiles) just paired in vv. 30-31 while \
    expressing divine merciful purpose via ἵνα plus aorist subjunctive ἐλεήσῃ."
  secondTempleAndManuscriptEvidence :=
    "Witness coverage must be checked verse by verse: Codex Ephraemi (C / 04) is extant at Rom \
    11:26 and 11:29 (supporting πᾶς Ἰσραήλ and ἀμεταμέλητα alongside Sinaiticus א, Alexandrinus A, \
    Vaticanus B, and Claromontanus D), but C is LACUNOSE at Rom 11:32 and cannot be cited there. \
    At the first quantifier in Rom 11:32, א (01), A (02), B (03), and corrector D² read masculine \
    plural τοὺς πάντας (printed in critical edition NA28), whereas first hand D* (06*) reads \
    neuter plural τὰ πάντα ('all things') and P46 is reported videtur (P46 vid) for τὰ πάντα \
    (likely echoing Gal 3:22 or v. 36's τὰ πάντα), widening the scope toward cosmic universality \
    while keeping the symmetry between consignment and mercy intact. In vv. 26-27 Paul conflates LXX \
    Isa 59:20-21 (reading ἐκ Σιων as in Ps 13:7 LXX rather than LXX Isa's ἕνεκεν Σιων) with Isa 27:9. \
    In Second-Temple and rabbinic Hebrew idiom, כָּל־יִשְׂרָאֵל (‘all Israel’, e.g. 1 Sam 7:5; 1 Kgs \
    12:1; m. Sanhedrin 10:1) denotes Israel as a corporate whole without lexically requiring \
    exceptionless individual automaticity."
  readingVerdicts :=
    [ { readingId? := some "R.PHIL.SC015.R1"
        readingLabel := "Romans 11:25-29 teaches that God has permanently revoked his covenant promises to ethnic Israel and replaced Israel with Gentiles"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "Verse 25 restricts Israel's hardening to ἀπὸ μέρους (‘in part’) and ἄχρι οὗ (‘until’), \
          v. 28 calls them beloved on account of the patriarchs, and fronted ἀμεταμέλητα in v. 29 \
          explicitly declares God's gifts and calling irrevocable." }
    , { readingId? := some "R.PHIL.SC015.R2"
        readingLabel := "Greek καὶ οὕτως in Romans 11:26 is a purely chronological adverb meaning ‘and only afterwards’ (τότε)"
        status := .linguisticallyRuledOut
        grammaticalReason :=
          "οὕτως is a modal adverb of manner (‘in this way, thus’), tying Israel's restoration to the \
          reciprocal Gentile-and-Israel mercy sequence of vv. 11-25 even while the preceding ἄχρι οὗ \
          clause supplies temporal progression." }
    , { readingId? := some "R.ER.ROM11.COVENANTAL_ISRAEL_MERCY"
        readingLabel := "Future corporate ethnic Israel reading: irrevocable covenant fidelity secures ethnic Israel's restoration alongside the fullness of the Gentiles"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by the immediate ethnic reference of Ἰσραήλ in 11:25 and 11:28, the \
          bounded hardening of v. 25, fronted ἀμεταμέλητα (v. 29), and the two-group corporate \
          antecedent of τοὺς πάντας in vv. 30-32." }
    , { readingId? := some "R.ER.ROM11.JEWISH_REMNANT_ISRAEL"
        readingLabel := "Historical Jewish remnant reading: 'all Israel' designates the full diachronic sum of believing Jewish elect across history"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Grounded in Paul's explicit remnant category (λεῖμμα κατ᾽ ἐκλογὴν χάριτος, 11:5), modal \
          καὶ οὕτως ('in this way'), and the ongoing partial-hardening contrast between the elect \
          and the rest in 11:7, without denying Israel's ethnic covenant continuity." }
    , { readingId? := some "R.ER.ROM11.JEWISH_GENTILE_CHURCH_ISRAEL"
        readingLabel := "Jewish-Gentile church reading: 'all Israel' designates the combined believing community of Jews and Gentiles grafted into one olive tree"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Appeals to 9:6 ('not all from Israel are Israel') and the single olive-tree metaphor of \
          11:17-24, yet remains linguistically constrained because Ἰσραήλ in 11:25 (seven words \
          earlier) and 11:28 explicitly contrasts ethnic Israel with τὰ ἔθνη." }
    , { readingId? := some "R.ER.ROM11.UNIVERSAL_MERCY_TRAJECTORY"
        readingLabel := "Unbounded universal mercy reading taking symmetrical τοὺς πάντας … ἵνα τοὺς πάντας ἐλεήσῃ distributively across all humanity"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Supported by the exact repetition of τοὺς πάντας across both halves of v. 32, the \
          first-quantifier neuter variant τὰ πάντα in D* and P46 vid, and the climactic εἰς αὐτὸν \
          τὰ πάντα of v. 36, while noting that ἵνα expresses purpose and v. 23 keeps unbelief conditional." }
    , { readingId? := none
        readingLabel := "Romans 11:32's ἵνα clause alone establishes as an indicative report that no individual ever remains outside mercy"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "ἵνα plus aorist subjunctive ἐλεήσῃ states God's universal merciful purpose, and τοὺς πάντας \
          resumes Jews and Gentiles from vv. 30-31. Inferring exceptionless individual realization \
          adds a theological premise harmonizing or overriding the conditional warning of 11:22-23." }
    ]
  frictionResolutionSummary :=
    "Romans 11:25-36 rules out supersessionist revocation of God's calling to Israel (ἀμεταμέλητα) \
    while holding Gentile incorporation and Israel's restoration together under one merciful purpose. \
    The formal covenant theorem proves that incorporating the nations into a shared covenant preserves \
    every promise owed to Israel unchanged while genuinely extending shared gifts to the nations."
  formalWitnessTheorem :=
    `DDF.CovenantAndCanon.incorporation_preserves_every_israel_promise

private def creatorSpeechMakerAndStewardship : PhilologicalDossier where
  dossierId := "PHIL.SC.016"
  hingeOrDomain := "Creation by effective speech, living Maker criterion, and derivative stewardship"
  title := "Psalm 33:6-9, Jeremiah 10:10-12, Psalm 24:1-6, and 1 Chronicles 29:11-14: effective word, living Maker, and fiduciary ownership"
  sourceIds :=
    [ "SRC.OT.PS.33.6-9"
    , "SRC.OT.JER.10.10-12"
    , "SRC.SE3.PS.24.1-6"
    , "SRC.CC.1CHR.29.11-14"
    , "SRC.HISX.LENINGRADENSIS"
    ]
  language := .hebrew
  originalPhrase :=
    "בִּדְבַר יְהוָה שָׁמַיִם נַעֲשׂוּ … עֹשֵׂה אֶרֶץ בְּכֹחוֹ … לַיהוָה הָאָרֶץ וּמְלוֹאָהּ … כִּי־מִמְּךָ הַכֹּל וּמִיָּדְךָ נָתַנּוּ לָךְ"
  transliteration :=
    "bidbar YHWH šāmayim naʿăśû … ʿōśēh ʾereṣ bəkōḥô … laYHWH hāʾāreṣ ûməlôʾāh … kî-mimməkā hakkōl ûmiyyādəkā nātannû lāk"
  morphologicalAndSyntacticAnalysis :=
    "Four Hebrew creation and ownership constructions reinforce one another across psalmic, \
    prophetic, and chronistic genres. In Ps 33:6 instrumental בְּ on construct דְּבַר יְהוָה \
    governs Niphal perfect 3cp נַעֲשׂוּ (‘were made’) with שָׁמַיִם as subject, paired in parallel \
    with וּבְרוּחַ פִּיו (‘and by the breath of his mouth’) and echoed in v. 9 by matched speech \
    and realization pairs (הוּא אָמַר וַיֶּהִי / הוּא־צִוָּה וַיַּעֲמֹד). In Jer 10:11-12 the \
    text switches languages cleanly across verse boundaries: v. 11 is Biblical Aramaic (אֱלָהַיָּא \
    דִּי־שְׁמַיָּא וְאַרְקָא לָא עֲבַדוּ יֵאבַדוּ מֵאַרְעָא וּמִן־תְּחוֹת שְׁמַיָּא אֵלֶּה), \
    contrasting Peal perfect 3mp עֲבַדוּ ('made', negating idol-makership) with Peal imperfect/\
    jussive 3mp יֵאבַדוּ ('shall/may perish' from the earth, alongside the archaic/later Aramaic \
    orthographic pair אַרְקָא / אַרְעָא), whereas v. 12 resumes Hebrew with Qal active participle \
    construct עֹשֵׂה אֶרֶץ בְּכֹחוֹ ('Maker of earth by his power', followed by wisdom and \
    understanding), expanding MT v. 10's Hebrew confession of YHWH as living God and everlasting king. \
    In Ps 24:1 fronted possessive lamed לַיהוָה predicates universal ownership over הָאָרֶץ וּמְלוֹאָהּ \
    and תֵּבֵל וְיֹשְׁבֵי בָהּ, grounded in v. 2 by causal כִּי־הוּא עַל־יַמִּים יְסָדָהּ ('for he \
    founded it upon the seas'). In 1 Chr 29:11-14 David fronts לְךָ יְהוָה twice over heaven, earth, \
    and הַמַּמְלָכָה ('the kingdom'), then grounds voluntary giving (Hithpael infinitive construct \
    לְהִתְנַדֵּב after naʿṣōr kōaḥ) in the verbless causal clause כִּי־מִמְּךָ הַכֹּל וּמִיָּדְךָ \
    נָתַנּוּ לָךְ ('for from you is everything, and from your hand we have given to you')."
  secondTempleAndManuscriptEvidence :=
    "The Leningrad Codex (B19a) preserves all four passages stably, with only a minor Ketiv/Qere \
    suffix pair in Ps 24:4 (napšî / napšô). In Jer 10, diplomatic boundaries must be distinguished \
    rigorously between MT, Old Greek (LXX), and 4QJerᵇ (4Q71, DJD XV): Old Greek Jer 10:11-12 \
    translates a shorter text lacking MT vv. 6-8 and v. 10's living-king confession while rendering \
    both Aramaic v. 11 and Hebrew v. 12 into Greek. In 4Q71 fragment 1, the shorter sequence omits \
    MT v. 10, and line 7 physically preserves ink only for the Aramaic judgment clause יאבדו מן \
    ארעא ('shall/may perish from the earth'); the preceding maker clause [לא עבדו] on line 7 and \
    the Hebrew creation hymn of v. 12 on line 8 are editorially restored inside brackets rather \
    than preserved in surviving ink. LXX Ps 23:1 (MT 24:1) adds a liturgical superscription for the \
    first day of the week and is later quoted verbatim in 1 Cor 10:26 (τοῦ κυρίου γὰρ ἡ γῆ καὶ τὸ \
    πλήρωμα αὐτῆς). LXX 1 Paralipomenon 29:11-14 (Codices Vaticanus and Alexandrinus) mirrors MT \
    closely, rendering v. 14b as ὅτι σὰ τὰ πάντα, καὶ ἐκ τῶν σῶν δεδώκαμέν σοι ('for all things are \
    yours, and from what is yours we have given to you')."
  readingVerdicts :=
    [ { readingId? := some "R.OT.PS.33.6-9.EFFECTIVE_WORD"
        readingLabel := "Creation responds to effective divine speech"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by instrumental בִּדְבַר יְהוָה governing Niphal passive נַעֲשׂוּ in \
          parallel with רוּחַ פִּיו (v. 6) and the paired command-realization verbs of v. 9." }
    , { readingId? := some "R.OT.JER.10.10-12.LIVING_MAKER"
        readingLabel := "The living king's power to make grounds the critique of idols"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Sustained by Hebrew Qal active participle עֹשֵׂה אֶרֶץ בְּכֹחוֹ (v. 12), the Aramaic \
          maker-and-perishing contrast (עֲבַדוּ vs. יֵאבַדוּ) in v. 11, and MT v. 10's living-king \
          confession; in the shorter Old Greek text lacking v. 10 the creator criterion of vv. 11-12 \
          stands intact, while 4Q71 frg. 1 line 7 directly attests surviving Aramaic ink for \
          יאבדו מן ארעא with [לא עבדו] and v. 12 editorially restored." }
    , { readingId? := some "R.SE3.PS.24.CREATION_OWNERSHIP_RELATIVIZES_PROPERTY"
        readingLabel := "Declaring that the earth and its inhabitants belong to YHWH places human holdings under divine ownership"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Follows directly from fronted possessive לַיהוָה over הָאָרֶץ וּמְלוֹאָהּ and תֵּבֵל \
          וְיֹשְׁבֵי בָהּ in v. 1, explicitly grounded in YHWH's founding act in v. 2." }
    , { readingId? := some "R.CC.1CHR29.DERIVATIVE_STEWARDSHIP_ONTOLOGY"
        readingLabel := "All things in heaven and earth belong to YHWH so human gifts return what comes from his hand"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by doubled fronted לְךָ יְהוָה (v. 11) and the causal verbless clause \
          כִּי־מִמְּךָ הַכֹּל וּמִיָּדְךָ נָתַנּוּ לָךְ (v. 14) framing voluntary giving \
          (לְהִתְנַדֵּב) as returning prior divine supply." }
    , { readingId? := none
        readingLabel := "Restricting 1 Chronicles 29:14 solely to post-exilic temple fundraising without broader creaturely dependence"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "David speaks at a temple-offering assembly, yet v. 11 explicitly spans כֹּל בַּשָּׁמַיִם \
          וּבָאָרֶץ and v. 14 uses definite הַכֹּל (‘everything’); conversely, deriving detailed civil \
          property statutes requires legal premises beyond the doxological text." }
    ]
  frictionResolutionSummary :=
    "Psalm 33, Jeremiah 10, Psalm 24, and 1 Chronicles 29 jointly ground cosmic existence and human \
    stewardship in YHWH's effective speech and prior ownership, even when accounting for the shorter \
    4QJerᵇ/LXX form of Jeremiah 10. In the formal grounding model, under grounding adequacy and \
    well-foundedness, every contingent reality terminates in an independent ground."
  formalWitnessTheorem :=
    `DDF.Reality.GroundAndContingency.contingent_reaches_ground

private def wombFormationAndSheolDeliverance : PhilologicalDossier where
  dossierId := "PHIL.SC.017"
  hingeOrDomain := "Embodied formation, personal worth, and preservation beyond Sheol"
  title := "Psalm 139:1-18 and Psalm 16:8-11: embryonic weaving (gōlem) and deliverance from šəʾôl and šāḥat"
  sourceIds :=
    [ "SRC.OT.WP.PS.139.1-18"
    , "SRC.OT.WP.PS.16.8-11"
    , "SRC.HISX.LENINGRADENSIS"
    ]
  language := .hebrew
  originalPhrase :=
    "יְהוָה חֲקַרְתַּנִי וַתֵּדָע … תְּסֻכֵּנִי בְּבֶטֶן אִמִּי … גָּלְמִי רָאוּ עֵינֶיךָ / כִּי לֹא־תַעֲזֹב נַפְשִׁי לִשְׁאוֹל לֹא־תִתֵּן חֲסִידְךָ לִרְאוֹת שָׁחַת"
  transliteration :=
    "YHWH ḥăqartanî wattēdāʿ … təsukkēnî bəbeṭen ʾimmî … golmî rāʾû ʿêneykā / kî lōʾ-taʿăzōb napšî lišʾôl lōʾ-tittēn ḥăsîdəkā lirʾôt šāḥat"
  morphologicalAndSyntacticAnalysis :=
    "Psalm 139 frames personal interiority and bodily origin with the Qal perfect inclusio חֲקַרְתַּנִי \
    (‘you have searched me thoroughly’, v. 1, mirrored by imperative חָקְרֵנִי in v. 23). In v. 13 \
    emphatic independent אַתָּה governs קָנִיתָ כִלְיֹתָי (‘you formed/acquired my inward parts’) and \
    Qal imperfect 2ms תְּסֻכֵּנִי (‘you wove/sheltered me’, root סָכַךְ) in the maternal womb, while \
    v. 16 introduces the Biblical Hebrew hapax legomenon גָּלְמִי (golmî, from גֹּלֶם, ‘my unformed \
    substance / embryo’) as direct object of רָאוּ עֵינֶיךָ. In Ps 16:10 the paired negated imperfects \
    לֹא־תַעֲזֹב נַפְשִׁי לִשְׁאוֹל and לֹא־תִתֵּן חֲסִידְךָ לִרְאוֹת שָׁחַת place singular נַפְשִׁי \
    (‘my life/self’) in parallel with Qere singular חֲסִידְךָ (‘your loyal one’, against Ketiv plural \
    חֲסִידֶיךָ). The pausal feminine noun שָׁחַת ordinarily derives from שׁוּחַ (‘pit, grave’, \
    matching שְׁאוֹל), so ‘seeing the pit’ naturally expresses untimely death (cf. Ps 49:10), while \
    v. 11 widens the horizon to אֹרַח חַיִּים (‘path of life’) and pleasures at YHWH's right hand \
    נֶצַח (‘forever’)."
  secondTempleAndManuscriptEvidence :=
    "For Psalm 139, the Great Psalms Scroll 11QPsᵃ (11Q5) closely aligns with MT across the divine \
    knowledge and womb-formation verses, and LXX Psalm 138:16 translates hapax גָּלְמִי as τὸ \
    ἀκατέργαστόν μου (‘my unworked/unformed frame’), confirming embryonic bodily reference. For \
    Psalm 16 (LXX Psalm 15), MT transmits Ketiv plural חסידיך alongside Qere singular חסידך (which \
    matches singular napšî and numerous medieval manuscripts). LXX Psalm 15:10 reads singular τὸν \
    ὅσιόν σου (‘your holy one’) and translates שָׁחַת as διαφθοράν (‘corruption, decay’), connecting \
    the Hebrew noun to the root שׁחת (‘destroy, corrupt’) rather than שׁוח (‘pit’). Early apostolic \
    exegesis in Acts 2:27 and 13:35 quotes LXX Psalm 15:10 directly to argue for messianic bodily \
    preservation from decay."
  readingVerdicts :=
    [ { readingId? := some "R.OTWP.PS139.EXHAUSTIVE_KNOWLEDGE_EMBODIED_WORTH"
        readingLabel := "Thorough divine knowledge and formation in the womb ground personal worth and open self-examination before God"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by the inclusio of חָקַר (vv. 1, 23), maternal-womb formation verbs \
          (קָנִיתָ, תְּסֻכֵּנִי, v. 13), and hapax גָּלְמִי (v. 16), stably attested in MT, 11QPsᵃ, \
          and LXX Ps 138." }
    , { readingId? := some "R.OTWP.PS16.RESURRECTION_HOPE_BEYOND_CORRUPTION"
        readingLabel := "Hope of enduring communion beyond death, read messianically of bodily preservation from decay"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Supported by Qere singular חֲסִידְךָ, LXX Ps 15:10's rendering of שָׁחַת as διαφθοράν \
          (‘corruption’), and v. 11's enduring communion (נֶצַח), yet specific messianic reference \
          to post-mortem bodily preservation from decay draws on the Greek etymological shift and \
          canonical reception (Acts 2:27; 13:35) beyond Hebrew שָׁחַת (‘pit’) alone." }
    , { readingId? := none
        readingLabel := "First-horizon refuge reading of Psalm 16:10 as preservation of the faithful speaker from untimely death"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly follows the standard Hebrew parallelism of שְׁאוֹל and שָׁחַת (‘pit’) and the \
          idiom לִרְאוֹת שָׁחַת (cf. Ps 49:10) within a psalm of present trust and refuge." }
    ]
  frictionResolutionSummary :=
    "Psalm 139 anchors personal worth in God's thorough knowledge of embodied embryonic life, while \
    Psalm 16 supports both deliverance from untimely death in Hebrew and post-mortem preservation \
    via Qere singular, v. 11's enduring horizon, and LXX διαφθοράν. In the formal continuity model, \
    a warranted passage from an earthly bearer to a renewed bearer secures numerical same-bearer \
    identity across a temporal gap."
  formalWitnessTheorem :=
    `DDF.Theology.NewCreationResurrectionAndContinuity.Passage.embodied_return_across_gap

private def isaiahCorpseVocabularyHorizon : PhilologicalDossier where
  dossierId := "PHIL.SC.018"
  hingeOrDomain := "Isaiah's corpse vocabulary, awakening dust-dwellers, and final ruin of rebel corpses"
  title := "Isaiah 26:19 and 66:22-24: nəbēlâ and šōkənê ʿāpār versus pigrê hāʾănāšîm and dērāʾôn"
  sourceIds :=
    [ "SRC.OT.ISA.26.19"
    , "SRC.OT.WP.ISA.66.22-24"
    , "SRC.HIS.DSS.1QISAA"
    , "SRC.HISX.LENINGRADENSIS"
    ]
  language := .hebrew
  originalPhrase :=
    "יִחְיוּ מֵתֶיךָ נְבֵלָתִי יְקוּמוּן הָקִיצוּ וְרַנְּנוּ שֹׁכְנֵי עָפָר / וְיָצְאוּ וְרָאוּ בְּפִגְרֵי הָאֲנָשִׁים הַפֹּשְׁעִים בִּי כִּי תוֹלַעְתָּם לֹא תָמוּת וְאִשָּׁם לֹא תִכְבֶּה וְהָיוּ דֵרָאוֹן לְכָל־בָּשָׂר"
  transliteration :=
    "yiḥyû mēteykā nəbēlātî yəqûmûn hāqîṣû wərannənû šōkənê ʿāpār / wəyāṣəʾû wərāʾû bəpigrê hāʾănāšîm happōšəʿîm bî kî tôlaʿtām lōʾ tāmût wəʾiššām lōʾ tikbeh wəhāyû dērāʾôn ləkol-bāśār"
  morphologicalAndSyntacticAnalysis :=
    "Two Isaianic passages employ explicit Hebrew corpse vocabulary at opposite eschatological \
    poles. In Isa 26:19 Qal imperfect יִחְיוּ (‘shall live’) governs מֵתֶיךָ (‘your dead’), \
    paralleled by collective feminine singular נְבֵלָתִי (‘my corpse / dead bodies’, with disputed \
    1cs suffix) governing plural יְקוּמוּן (‘shall rise’), followed by two 2mp imperatives: Hiphil \
    הָקִיצוּ (‘awake!’) and Piel וְרַנְּנוּ (‘and shout for joy!’) addressed directly to the Qal \
    participle construct שֹׁכְנֵי עָפָר (‘dwellers in dust’). Because vv. 17-18 depict national \
    distress as fruitless labor pains, the verse supports both bodily resurrection and communal \
    revival readings. In Isa 66:24, closing the new-creation vision of 66:22-23, the visual object \
    of וְרָאוּ is governed by בְּפִגְרֵי הָאֲנָשִׁים, plural construct of פֶּגֶר (‘lifeless corpse, \
    carcass’). The following causal clause makes feminine תוֹלַעְתָּם (‘their carrion maggot’) and \
    אִשָּׁם (‘their fire’) the grammatical subjects of negated imperfects לֹא תָמוּת and לֹא תִכְבֶּה, \
    depicting unopposed battlefield consumption, while the corpses become דֵרָאוֹן (‘abhorrence’, \
    a rare noun occurring in the Hebrew Bible only here and in Dan 12:2)."
  secondTempleAndManuscriptEvidence :=
    "The Great Isaiah Scroll 1QIsaᵃ directly witnesses both texts. At Isa 26:19 (Burrows, plate \
    XXI), 1QIsaᵃ reads third-person plural imperfect יקיצו (‘they will wake’) and ירננו where MT \
    has second-person imperatives הָקִיצוּ וְרַנְּנוּ, matching Daniel 12:2's third-person awakening \
    verb (יָקִיצוּ) alongside Daniel 12:2's sole other Hebrew occurrence of דֵּרָאוֹן from Isa 66:24. \
    At Isa 66:24 (1QIsaᵃ col. LIV, lines 17-18), Qumran aligns with MT on פגרי (‘corpses’) and \
    דראון (‘abhorrence’). LXX Isa 66:24 renders פִּגְרֵי as τὰ κῶλα (‘limbs/carcasses’) and \
    דֵרָאוֹן as εἰς ὅρασιν (‘for a spectacle’). In later Second-Temple reception, Judith 16:17 \
    adapts Isa 66:24's worms and fire by adding conscious weeping in pain, marking an explicit \
    interpretive expansion beyond the Hebrew noun פֶּגֶר."
  readingVerdicts :=
    [ { readingId? := some "R.OT.ISA.26.19.BODILY_RISING"
        readingLabel := "The address to dead bodies envisages bodily resurrection"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by the explicit mortuary vocabulary מֵתֶיךָ, נְבֵלָתִי, and שֹׁכְנֵי \
          עָפָר paired with living, rising, and waking (MT imperative הָקִיצוּ; 1QIsaᵃ imperfect \
          יקיצו echoed in Dan 12:2)." }
    , { readingId? := some "R.OTWP.ISA66.CORPSE_CESSATION_FINALITY"
        readingLabel := "Final destruction reading: the undying worm and unquenched fire consume lifeless corpses (פִּגְרֵי), depicting total, irreversible ruin"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by plural construct בְּפִגְרֵי (lifeless corpses, matched by 1QIsaᵃ \
          and LXX τὰ κῶλα), with maggots and unquenched fire as the sole grammatical subjects of \
          continuing activity over shameful dead remains (דֵרָאוֹן)." }
    , { readingId? := none
        readingLabel := "Reading Isaiah 66:24 in isolation as predicating ongoing conscious torment of the rebels"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "פֶּגֶר designates a dead body rather than a sentient sufferer; attaching conscious pain \
          relies on later Second-Temple and apocalyptic reception (such as Judith 16:17 and Mark 9:48) \
          rather than the Hebrew lexicon of Isa 66:24 itself." }
    ]
  frictionResolutionSummary :=
    "Isaiah 26:19 and 66:24 anchor Daniel 12:2's twin vocabulary of awakening from dust and \
    abhorrence, distinguishing rising dead bodies from lifeless rebel corpses consumed by unopposed \
    maggot and fire. In the formal conditional-immortality model, permanent loss follows decisive \
    refusal while leaving open whether any agent actually refuses decisively."
  formalWitnessTheorem :=
    `DDF.Rivals.ConditionalImmortalitySteelman.permanent_loss_iff

private def nonAnthropocentricCreationAndAnimalCare : PhilologicalDossier where
  dossierId := "PHIL.SC.019"
  hingeOrDomain := "Non-anthropocentric cosmic provision and creaturely attentiveness to animal life"
  title := "Job 38:1-42:6 and Proverbs 12:10: rain on land without humans (ʾereṣ lōʾ-ʾîš) and knowing animal nepeš"
  sourceIds :=
    [ "SRC.OT.JOB.38.1-42.6"
    , "SRC.SE3.PROV.12.10"
    , "SRC.HISX.LENINGRADENSIS"
    ]
  language := .hebrew
  originalPhrase :=
    "לְהַמְטִיר עַל־אֶרֶץ לֹא־אִישׁ מִדְבָּר לֹא־אָדָם בּוֹ / יוֹדֵעַ צַדִּיק נֶפֶשׁ בְּהֶמְתּוֹ וְרַחֲמֵי רְשָׁעִים אַכְזָרִי"
  transliteration :=
    "ləhamṭîr ʿal-ʾereṣ lōʾ-ʾîš midbār lōʾ-ʾādām bô / yôdēaʿ ṣaddîq nepeš bəhemtô wəraḥămê rəšāʿîm ʾakzārî"
  morphologicalAndSyntacticAnalysis :=
    "In Job 38:26 Hiphil purpose infinitive construct לְהַמְטִיר (‘to cause rain to fall’) directs \
    storm channels onto two appositional wilderness phrases: אֶרֶץ לֹא־אִישׁ (‘a land of no person’) \
    and מִדְבָּר לֹא־אָדָם בּוֹ (‘a steppe with no human in it’), explicitly aimed in v. 27 at \
    satisfying desolate ground and sprouting grass where no human profits. The ensuing zoological \
    questions (38:39-39:30) attend to lion prey, crying raven chicks, mountain goats, wild donkeys, \
    and ostriches operating outside human control or utility. At the close in Job 42:6, the first \
    verb אֶמְאַס lacks an expressed direct object, leaving Job's exact posture disputed. In Prov \
    12:10 an antithetic proverb pairs Qal active participle יוֹדֵעַ (‘knows, attends to’) and \
    righteous subject צַדִּיק with construct object נֶפֶשׁ בְּהֶמְתּוֹ (‘the vital life/appetite of \
    his domestic animal’), contrasting relational care for dependent livestock with the sharp \
    oxymoron וְרַחֲמֵי רְשָׁעִים אַכְזָרִי (‘even the compassions of the wicked are cruel’)."
  secondTempleAndManuscriptEvidence :=
    "The Leningrad Codex stably preserves both Job 38:26-27 and Proverbs 12:10. For Job 38-42, the \
    Qumran Aramaic targum 11QtgJob (11Q10) attests portions of the whirlwind speeches and closing \
    chapters closely tracking the Hebrew wilderness and animal sequences; at Job 42:6, Old Greek \
    supplies a reflexive object so that Job reckons himself dust and ashes, providing early witness \
    to one resolution of the elliptic Hebrew verb. At Proverbs 12:10, LXX makes the caring sense of \
    Hebrew יוֹדֵעַ explicit by translating δίκαιος οἰκτίρει ψυχὰς κτηνῶν αὐτοῦ (‘a righteous person \
    has compassion on the lives of his beasts’) and rendering רַחֲמֵי as τὰ σπλάγχνα (‘the inward \
    mercies’) of the ungodly as merciless. Torah parallels (Exod 23:5, 12; Deut 25:4) corroborate \
    concrete household obligations toward working animals."
  readingVerdicts :=
    [ { readingId? := some "R.OT.JOB.38.1-42.6.NONSELECTIVE_DESIGN"
        readingLabel := "The created order sustains life beyond human settlement and interest"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by purpose infinitive לְהַמְטִיר over uninhabited steppe (אֶרֶץ \
          לֹא־אִישׁ, מִדְבָּר לֹא־אָדָם בּוֹ, 38:26-27) and the sustained zoological catalog of \
          wild predators and prey across Job 38:39-39:30." }
    , { readingId? := some "R.SE3.PROV.12.ANIMAL_WELFARE_RIGHTEOUSNESS"
        readingLabel := "Attentiveness to the physical needs of domestic animals marks the conduct of a righteous person"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly supported by יוֹדֵעַ governing נֶפֶשׁ בְּהֶמְתּוֹ (bodily life and appetite of \
          livestock), confirmed by LXX οἰκτίρει and contrasted with אַכְזָרִי (‘cruel’) in v. 10b." }
    , { readingId? := none
        readingLabel := "Inferring from Job 38-41 alone that God is morally indifferent to individual animal or human distress"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "The whirlwind questions decenter human monopoly over nature and expose epistemic limits \
          without denying divine care for creatures (cf. Job 38:41; Prov 12:10) or settling the \
          ultimate fate of individual animals." }
    ]
  frictionResolutionSummary :=
    "Job 38-41 situates wild creatures within a wider non-anthropocentric cosmic order while \
    Proverbs 12:10 makes attentive care for animal nepeš a direct mark of righteousness. In the \
    formal reserve-weight witness, on an event of positive probability under a rival forecast, the \
    mixture likelihood ratio is bounded below by its supplied reserve weight w, requiring w > 0 for \
    a strictly positive floor while leaving individual creature outcomes open."
  formalWitnessTheorem :=
    `DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness.reserved_weight_floor

private def divineSolidarityElRoiAndRefuge : PhilologicalDossier where
  dossierId := "PHIL.SC.020"
  hingeOrDomain := "Personal divine attentiveness, creator solidarity with the marginalized, and refuge without impunity"
  title := "Genesis 16:1-14, Psalm 146:3-9, and Nahum 1:3, 7: El-Roi, Maker upholding the oppressed, and stronghold in distress"
  sourceIds :=
    [ "SRC.SE1.GEN.16.1-14"
    , "SRC.SE3.PS.146.3-9"
    , "SRC.CC.NAH.1.3-7"
    , "SRC.HISX.LENINGRADENSIS"
    ]
  language := .hebrew
  originalPhrase :=
    "כִּי־שָׁמַע יְהוָה אֶל־עָנְיֵךְ … אַתָּה אֵל רֳאִי / עֹשֶׂה מִשְׁפָּט לָעֲשׁוּקִים … יְהוָה שֹׁמֵר אֶת־גֵּרִים / יְהוָה אֶרֶךְ אַפַּיִם … וְנַקֵּה לֹא יְנַקֶּה … טוֹב יְהוָה לְמָעוֹז בְּיוֹם צָרָה וְיֹדֵעַ חֹסֵי בוֹ"
  transliteration :=
    "kī-šāmaʿ YHWH ʾel-ʿonyēk … ʾattāh ʾēl rŏʾī / ʿōśeh mišpāṭ lāʿăšûqîm … YHWH šōmēr ʾet-gērîm / YHWH ʾerek ʾappayim … wənaqqēh lōʾ yənaqqeh … ṭôb YHWH ləmāʿôz bəyôm ṣārâ wəyōdēaʿ ḥōsê bô"
  morphologicalAndSyntacticAnalysis :=
    "Three Hebrew texts join divine transcendence directly to attentive moral agency toward the \
    afflicted. In Gen 16:6-13 the root עָנָה recurs across three stems: Sarai's Piel harshness \
    (וַתְּעַנֶּהָ, v. 6), the messenger's contested Hithpael imperative (וְהִתְעַנִּי תַּחַת \
    יָדֶיהָ, v. 9), and the noun עָנְיֵךְ (‘your affliction’, v. 11) governed by causal \
    כִּי־שָׁמַע יְהוָה, naming the child Ishmael. In v. 13 Hagar performs the sole human naming of \
    God in Genesis: אַתָּה אֵל רֳאִי (MT vocalizes noun rŏʾī, ‘God of seeing’, alongside \
    participle rōʾī in 16:13b). In Ps 146:3-9 the warning אַל־תִּבְטְחוּ בִנְדִיבִים against \
    mortal patrons (בְּבֶן־אָדָם whose breath returns to earth) pivots directly in vv. 6-9 from \
    Creator of heaven and earth to chained active participles: עֹשֶׂה מִשְׁפָּט לָעֲשׁוּקִים \
    (‘executing justice for the oppressed’), feeding the hungry, freeing prisoners, opening blind \
    eyes, and guarding resident aliens, orphans, and widows (גֵּרִים, יָתוֹם, אַלְמָנָה). In \
    Nah 1:3, 7 inside a partial alphabetic acrostic (vv. 2-8), v. 3 echoes Exod 34:6-7 with \
    אֶרֶךְ אַפַּיִם (‘slow to anger’) and emphatic Piel infinitive absolute plus negated imperfect \
    וְנַקֵּה לֹא יְנַקֶּה (‘by no means clearing [the guilty]’) alongside גְּדָל־כֹּחַ, while the \
    ṭêt line (v. 7) pairs טוֹב יְהוָה לְמָעוֹז בְּיוֹם צָרָה with Qal active participle וְיֹדֵעַ \
    חֹסֵי בוֹ (‘and he knows those taking refuge in him’)."
  secondTempleAndManuscriptEvidence :=
    "At Gen 16:13, LXX renders אַתָּה אֵל רֳאִי participially as σὺ ὁ θεὸς ὁ ἐπιδών με (‘you are \
    the God who looked upon me’), corroborating the personal attentive sense of Hagar's title. For \
    Ps 146, the Great Psalms Scroll 11QPsᵃ (11Q5, col. II) preserves Ps 146:9-10 closely aligned \
    with MT (with an added poetic line praising YHWH's majesty through his works), and LXX Ps \
    145:7-9 transmits the same liberation catalog later echoed in Luke 4:18 and 7:22. For Nahum 1 \
    (Codices Sinaiticus, Vaticanus, and Alexandrinus), LXX v. 3 matches MT closely (μακρόθυμος … \
    καὶ ἀθῳῶν οὐκ ἀθῳώσει), while v. 7 reads τοῖς ὑπομένουσιν αὐτόν (‘to those who wait for him’) \
    where MT reads לְמָעוֹז (‘for a stronghold’), reflecting a consonantal variant while preserving \
    ‘the Lord is good in a day of affliction’ and knowing those who revere him; MT v. 3 has only an \
    orthographic Ketiv/Qere (gdwl / gdl) with identical meaning."
  readingVerdicts :=
    [ { readingId? := some "R.SE1.GEN.16.1-14.DIVINE_SOLIDARITY_EL_ROI"
        readingLabel := "YHWH hears Hagar's affliction, promises offspring, and receives the name El-Roi"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by כִּי־שָׁמַע יְהוָה אֶל־עָנְיֵךְ (16:11), the offspring promise \
          (16:10), and Hagar's naming אַתָּה אֵל רֳאִי (16:13; LXX ὁ ἐπιδών με), while leaving \
          the return command וְהִתְעַנִּי in v. 9 as a genuine narrative tension." }
    , { readingId? := some "R.SE3.PS.146.CREATOR_SOLIDARITY_WITH_MARGINALIZED"
        readingLabel := "The Maker of heaven and earth is praised specifically for upholding the oppressed, hungry, prisoners, and vulnerable"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Follows directly from the unbroken participial chain moving from Creator of heaven and \
          earth (v. 6) to עֹשֶׂה מִשְׁפָּט לָעֲשׁוּקִים and guarding גֵּרִים, orphan, and widow \
          (vv. 7-9), stably attested in MT, 11QPsᵃ, and LXX." }
    , { readingId? := some "R.CC.NAH1.PATIENCE_NONIMPUNITY_REFUGE"
        readingLabel := "The hymn joins YHWH's slowness to anger with refusal to acquit the guilty and shelter in distress"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by the pairing of אֶרֶךְ אַפַּיִם and emphatic וְנַקֵּה לֹא יְנַקֶּה \
          in v. 3 with טוֹב יְהוָה לְמָעוֹז בְּיוֹם צָרָה וְיֹדֵעַ חֹסֵי בוֹ in v. 7." }
    , { readingId? := none
        readingLabel := "Reading Nahum 1:2-3's omission of Exodus 34:6's mercy clauses as contradicting divine compassion in the Twelve"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Nahum selects patience, power, and non-impunity in an oracle against violent Nineveh \
          (contrasting sharply with Jonah 4:2), yet v. 7 explicitly confesses טוֹב יְהוָה and \
          shelter for refugees; resolving the canonical contrast between Nahum and Jonah goes beyond \
          v. 3's wording alone." }
    ]
  frictionResolutionSummary :=
    "Genesis 16, Psalm 146, and Nahum 1 unite personal divine attentiveness to vulnerable outsiders \
    with patience and refusal to grant impunity to violent oppressors. In the formal classical \
    attributes model, whenever moral verdicts express a pure, stable divine nature and the divine \
    will acts faithfully to that nature, omnibenevolence follows without arbitrary decree."
  formalWitnessTheorem :=
    `DDF.Theology.ClassicalAttributesCoherence.benevolence_of_faithful_will

private def unresolvedLamentAndImperialServitude : PhilologicalDossier where
  dossierId := "PHIL.SC.021"
  hingeOrDomain := "Unresolved lament, empirical indictment of indiscriminate suffering, and post-exilic servitude"
  title := "Psalm 88:1-18, Job 9:22-24, and Nehemiah 9:6-37: closing darkness (maḥšāk), tām wərāšāʿ, and hayyōm ʿăbādīm"
  sourceIds :=
    [ "SRC.OT.PS.88.1-18"
    , "SRC.SE3.JOB.9.22-24"
    , "SRC.SE2.NEH.9.6-37"
    , "SRC.HISX.LENINGRADENSIS"
    ]
  language := .hebrew
  originalPhrase :=
    "מְיֻדָּעַי מַחְשָׁךְ / תָּם וְרָשָׁע הוּא מְכַלֶּה … אֶרֶץ נִתְּנָה בְיַד־רָשָׁע פְּנֵי־שֹׁפְטֶיהָ יְכַסֶּה / הִנֵּה אֲנַחְנוּ הַיּוֹם עֲבָדִים"
  transliteration :=
    "məyuddāʿay maḥšāk / tām wərāšāʿ hûʾ məkalleh … ʾereṣ nittənâ bəyad-rāšāʿ pənê-šōpəṭeyhā yəkasseh / hinnēh ʾănaḥnū hayyōm ʿăbādīm"
  morphologicalAndSyntacticAnalysis :=
    "Three canonical Hebrew texts preserve candid, unresolved distress without forcing premature \
    closure. In Ps 88 (English 88:1-18 = MT 88:2-19), the sufferer addresses יְהוָה אֱלֹהֵי יְשׁוּעָתִי \
    (‘YHWH, God of my salvation’) yet closes with no shift to praise on the terse nominal juxtaposition \
    מְיֻדָּעַי מַחְשָׁךְ (Pual participle masc. pl. with 1cs suffix, ‘my acquaintances’, beside \
    masc. sg. ‘darkness / dark place’), open to ‘darkness is my only companion’ or ‘my companions \
    are [in] darkness’. In Job 9:22-24, answering Bildad's retribution speech (Job 8), Job states \
    אַחַת הִיא (‘it is all one’) and places תָּם (‘blameless’, the exact adjective YHWH used of Job \
    in 1:8 and 2:3) beside רָשָׁע (‘wicked’) before independent pronoun הוּא and Piel participle \
    מְכַלֶּה (‘destroys’), adding in v. 24 that earth is handed into the wicked's hand while God \
    veils the faces of its judges (פְּנֵי־שֹׁפְטֶיהָ יְכַסֶּה). In Neh 9:6-37, after praising \
    אֱלוֹהַּ סְלִיחוֹת (‘God of pardons’, v. 17) and confessing וְאַתָּה צַדִּיק (‘you are \
    righteous’, v. 33), the assembly ends in raw present servitude: הִנֵּה אֲנַחְנוּ הַיּוֹם \
    עֲבָדִים (‘behold, today we are slaves’, v. 36) and foreign kings rule over their bodies and \
    livestock at pleasure (v. 37)."
  secondTempleAndManuscriptEvidence :=
    "The Leningrad Codex preserves all three texts without mitigation. At Ps 88:19 (LXX Ps 87:19), \
    Old Greek renders מַחְשָׁךְ as ἀπὸ ταλαιπωρίας (‘because of misery’), smoothing the stark \
    compressed Hebrew ending on darkness. At Job 9:22, Old Greek notably softens MT's theological \
    jolt by translating תָּם וְרָשָׁע (‘blameless and wicked’) as μέγαν καὶ δυνάστην (‘the great \
    and powerful’), while retaining v. 24's claim that earth is delivered into the hands of the \
    impious. At Neh 9:6, LXX (2 Esdras 19:6) inserts ‘And Ezra said’ where MT attributes the prayer \
    to the Levites of 9:5, and at 9:17 MT marks a minor Ketiv/Qere (wrb wḥsd / wərab-ḥesed) echoing \
    Exod 34:6; both Hebrew and Greek preserve the unvarnished closing lament over Persian taxation \
    and servitude in vv. 36-37."
  readingVerdicts :=
    [ { readingId? := some "R.OT.PS.88.1-18.UNRESOLVED_LAMENT"
        readingLabel := "Lament can end without a reported change in the sufferer's condition"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by MT Ps 88:2-19, which addresses the God of salvation at the start \
          yet terminates abruptly on מְיֻדָּעַי מַחְשָׁךְ with no intervening oracle of relief." }
    , { readingId? := some "R.SE3.JOB.9.EMPIRICAL_INDICTMENT_INDISCRIMINATE_SUFFERING"
        readingLabel := "Job observes directly that disaster consumes blameless and wicked alike"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly follows MT Job 9:22's explicit pairing of תָּם and רָשָׁע under הוּא מְכַלֶּה \
          and v. 24's report of wicked rule, preserved in MT even where LXX softens v. 22." }
    , { readingId? := some "R.SE2.NEH.9.6-37.UNRESOLVED_IMPERIAL_SUBJUGATION"
        readingLabel := "The closing lament states plainly that return has not ended servitude to foreign kings"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by הִנֵּה אֲנַחְנוּ הַיּוֹם עֲבָדִים (v. 36) and imperial rule over \
          bodies and produce (v. 37), attested consistently in MT and Old Greek." }
    , { readingId? := none
        readingLabel := "Taking Job 9:24's charge of divine judicial blindfolding as the book's unchallenged verdict"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Job 9:22-24 authentically voices agonized empirical protest inside a disputation speech, \
          yet YHWH explicitly challenges Job's charge of injustice in Job 40:8, and Neh 9:33 pairs \
          present distress with confessing YHWH as צַדִּיק." }
    ]
  frictionResolutionSummary :=
    "Psalm 88, Job 9, and Nehemiah 9 canonize honest, unvarnished reporting of ongoing darkness, \
    indiscriminate ruin, and imperial servitude without requiring speakers to pretend relief has \
    arrived. In the formal suffering-evidence witness, an observed, uncompensated rise in distress \
    remains consistent with a redemptive forecast while registering a genuine negative evidential \
    cost on interior priors."
  formalWitnessTheorem :=
    `DDF.Reality.GoodPrivationAndSuffering.honestEvidentialCost

private def reciprocityLimitsAndVindicatedProtest : PhilologicalDossier where
  dossierId := "PHIL.SC.022"
  hingeOrDomain := "Conditional covenant reciprocity, vindicated protest, and equal patrimonial standing for daughters"
  title := "2 Chronicles 15:1-7 and Job 42:7-17: conditional reward (śākār), speaking rightly (nəkônâ), and daughters' naḥălâ"
  sourceIds :=
    [ "SRC.SE2.2CHR.15.1-7"
    , "SRC.SE3.JOB.42.7-17"
    , "SRC.HISX.LENINGRADENSIS"
    ]
  language := .hebrew
  originalPhrase :=
    "וְאִם־תִּדְרְשֻׁהוּ יִמָּצֵא לָכֶם … כִּי יֵשׁ שָׂכָר לִפְעֻלַּתְכֶם / כִּי לֹא דִבַּרְתֶּם אֵלַי נְכוֹנָה כְּעַבְדִּי אִיּוֹב … וַיִּתֵּן לָהֶם אֲבִיהֶם נַחֲלָה בְּתוֹךְ אֲחֵיהֶם"
  transliteration :=
    "wəʾim-tidrəšuhū yimmāṣēʾ lākem … kī yēš śākār lipʿullatkem / kî lōʾ dibbartem ʾēlay nəkônâ kəʿabdî ʾiyyôb … wayyittēn lāhem ʾăbîhem naḥălâ bətôk ʾăḥêhem"
  morphologicalAndSyntacticAnalysis :=
    "In 2 Chr 15:2-7 Azariah son of Oded addresses King Asa and Judah with symmetrical conditional \
    clauses using Qal imperfect תִּדְרְשֻׁהוּ (‘if you seek him’) -> Niphal יִמָּצֵא (‘he will be \
    found’) versus תַּעַזְבֻהוּ (‘if you forsake him’) -> יַעֲזֹב (‘he will forsake you’), recalls \
    seasons without teaching priest (כֹּהֵן מוֹרֶה, Hiphil participle) or Torah (v. 3), and closes \
    with existential encouragement כִּי יֵשׁ שָׂכָר לִפְעֻלַּתְכֶם (‘for there is a reward for your \
    work’, v. 7). The oracle's syntax states direct covenant reciprocity without an explicit caveat \
    inside vv. 1-7. In Job 42:7-8, by contrast, YHWH twice indicts the friends' retribution \
    orthodoxy via Niphal feminine participle adverbial נְכוֹנָה (‘rightly, truthfully, steadfastly’): \
    כִּי לֹא דִבַּרְתֶּם אֵלַי נְכוֹנָה כְּעַבְדִּי אִיּוֹב, where אֵלַי admits either ‘concerning \
    me’ or ‘directly to me’. In 42:14-15 the narrator names Job's three daughters and states \
    וַיִּתֵּן לָהֶם אֲבִיהֶם נַחֲלָה בְּתוֹךְ אֲחֵיהֶם (‘their father gave them an inheritance \
    among their brothers’, using inclusive masc. pl. suffix לָהֶם as in Num 27:7), extending landed \
    patrimony to daughters even when seven brothers exist (going beyond Num 27:8)."
  secondTempleAndManuscriptEvidence :=
    "In 2 Chr 15:8 each version must be recorded separately: MT refers to 'the prophecy of Oded \
    the prophet' (עֹדֵד הַנָּבִיא) after naming 'Azariah son of Oded' in 15:1; Old Greek \
    (2 Paralipomenon 15:8) similarly reads Αδαδ τοῦ προφήτου (without harmonizing to Azariah); \
    and the Latin Vulgate harmonizes 15:8 to Azariae filii Oded prophetae, while the conditional \
    wording of 15:2-7 aligns across Hebrew and Greek. For Job 42, the Qumran Aramaic targum \
    11QtgJob (11Q10, col. XXXVIII) covers strictly Job 42:9-12 (corroborating Job's intercession, \
    the relatives' visit, and the opening of restoration, while omitting vv. 7-8 in the upper \
    lacuna and terminating before vv. 13-17), so 11Q10 does NOT witness the daughters' inheritance \
    in 42:15. \
    MT and Old Greek Job 42:7-17 independently retain both YHWH's verdict on Job's speech (vv. 7-8) \
    and the daughters' inheritance among their brothers (v. 15), with Old Greek adding a closing \
    postscript (42:17a-e) stating that Job will rise again with those the Lord raises and \
    identifying him with Jobab."
  readingVerdicts :=
    [ { readingId? := some "R.SE2.2CHR.15.1-7.IMMEDIATE_RETRIBUTION_LIMIT"
        readingLabel := "The conditional reward promise in 15:2 and 15:7 does not hold as an exceptionless rule"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Within 2 Chr 15:2-7 itself, the conditional clauses and closing assurance כִּי יֵשׁ \
          שָׂכָר לִפְעֻלַּתְכֶם express straightforward covenantal reciprocity with no internal \
          exception clause; restricting the oracle against exceptionless mechanical retribution \
          draws on genre scoping (a situational address to Asa) and canonical balance with Job, \
          Ecclesiastes, and Lamentations." }
    , { readingId? := some "R.SE3.JOB.42.TRUTHFUL_PROTEST_AND_DAUGHTERS_EQUALITY"
        readingLabel := "YHWH approves Job's speech over the friends' words and the closing grants inheritance to his daughters"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by YHWH's doubled verdict on נְכוֹנָה in 42:7-8 (attested in MT and \
          LXX, while 11QtgJob / 11Q10 col. XXXVIII lines 1-9 covers Job 42:9-12 with v. 12 \
          fragmentary in line 9, corroborating Job's intercession and restoration) and the \
          explicit inheritance notice וַיִּתֵּן לָהֶם אֲבִיהֶם נַחֲלָה בְּתוֹךְ אֲחֵיהֶם in 42:15 \
          (attested in MT and LXX)." }
    , { readingId? := none
        readingLabel := "Treating Job 42:10-13's twofold material restoration as erasing every tension raised by Job's poetic speeches"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Job 42:10-13 reports doubled livestock and new children after Job prays for his friends, \
          yet replacing lost children sits in acknowledged literary tension with the book's earlier \
          critique of mechanical retribution and YHWH's challenge in 40:8." }
    ]
  frictionResolutionSummary :=
    "2 Chronicles 15:1-7 states situational covenant encouragement whose scope cannot be promoted \
    mechanically over Job 42's vindication of honest protest and daughters' equal inheritance. The \
    formal canon theorem shows that an inspired text can genuinely govern its historical context \
    without licensing universal inferences that every inspired utterance acts as an exceptionless \
    timeless rule."
  formalWitnessTheorem :=
    `DDF.CovenantAndCanon.inspiration_does_not_determine_force

private def epistemicSignTestingAndReverentSpeech : PhilologicalDossier where
  dossierId := "PHIL.SC.023"
  hingeOrDomain := "Epistemic testing of signs against covenant truth and reverent restraint in worship"
  title := "Deuteronomy 13:1-11 and Ecclesiastes 5:1-7: fulfilled signs (ʾōt ūmōpēt), testing (mənasseh), and drawing near to listen (lišmōaʿ)"
  sourceIds :=
    [ "SRC.SE1.DEUT.13.1-11"
    , "SRC.SE3.ECCL.5.1-7"
    , "SRC.HISX.LENINGRADENSIS"
    ]
  language := .hebrew
  originalPhrase :=
    "וּבָא הָאוֹת וְהַמּוֹפֵת … לֹא תִשְׁמַע אֶל־דִּבְרֵי הַנָּבִיא הַהוּא … כִּי מְנַסֶּה יְהוָה אֱלֹהֵיכֶם אֶתְכֶם / כִּי הָאֱלֹהִים בַּשָּׁמַיִם וְאַתָּה עַל־הָאָרֶץ עַל־כֵּן יִהְיוּ דְבָרֶיךָ מְעַטִּים"
  transliteration :=
    "ūbāʾ hāʾōt wəhammōpēt … lōʾ tišmaʿ ʾel-dibrē hannābīʾ hahūʾ … kī mənasseh YHWH ʾĕlōhēkem ʾetkem / kî hāʾĕlōhîm baššāmayim wəʾattâ ʿal-hāʾāreṣ ʿal-kēn yihyû dəbāreykā məʿaṭṭîm"
  morphologicalAndSyntacticAnalysis :=
    "Both passages govern hearing (שָׁמַע) and epistemic discernment before God. In MT Deut 13:2-4 \
    (English 13:1-3), the conditional clause explicitly concedes that a prophet's or dreamer's \
    announced אוֹת אוֹ מוֹפֵת (‘sign or wonder’) may come to pass (וּבָא הָאוֹת וְהַמּוֹפֵת), \
    yet bars compliance (לֹא תִשְׁמַע) whenever the speaker urges worship of other gods, naming \
    the speech סָרָה (‘defection/rebellion’, MT 13:6) and glossing the wonder through Piel \
    participle מְנַסֶּה יְהוָה (‘YHWH is testing you’). Fulfilled portents therefore fail as \
    self-authenticating epistemic proof. In MT Eccl 4:17-5:6 (English 5:1-7), Qoheleth places Qal \
    infinitive construct קָרוֹב לִשְׁמֹעַ (‘drawing near to listen’) ahead of fools' sacrifices and \
    grounds verbal restraint (עַל־כֵּן יִהְיוּ דְבָרֶיךָ מְעַטִּים, ‘therefore let your words be \
    few’) directly in the spatial contrast כִּי הָאֱלֹהִים בַּשָּׁמַיִם וְאַתָּה עַל־הָאָרֶץ, \
    followed by optional vow-making coupled with non-delayed fidelity (אַל־תְּאַחֵר לְשַׁלְּמוֹ, \
    Piel infinitive construct, MT 5:3, rejecting excuses of שְׁגָגָה in MT 5:5)."
  secondTempleAndManuscriptEvidence :=
    "At MT Deut 13:10 (English 13:9), a notable textual divergence separates MT and Old Greek: MT \
    reads infinitive absolute plus imperfect כִּי הָרֹג תַּהַרְגֶנּוּ (‘you shall surely kill him’) \
    before stoning by the community, whereas LXX reads ἀναγγέλλων ἀναγγελεῖς περὶ αὐτοῦ (‘you shall \
    surely report about him’, reflecting Hebrew הגד תגיד), pointing toward formal judicial \
    accusation rather than summary killing. The Temple Scroll from Qumran (11Q19 col. LIV) closely \
    reworks Deut 13's sign-testing and loyalty rules. For Ecclesiastes 4:17-5:6, MT preserves only a \
    minor Ketiv/Qere in 4:17 (plural ragleykā / singular ragləkā, ‘guard your foot’), and LXX \
    follows the Hebrew syntax closely, retaining both the heaven-earth contrast and the vow-payment \
    admonition."
  readingVerdicts :=
    [ { readingId? := some "R.SE1.DEUT.13.1-11.EPISTEMIC_SIGN_TESTING"
        readingLabel := "A fulfilled sign does not authorize a prophet who urges worship of other gods"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by the explicit concession וּבָא הָאוֹת וְהַמּוֹפֵת followed by \
          לֹא תִשְׁמַע and causal כִּי מְנַסֶּה יְהוָה in MT Deut 13:2-4 (Eng 13:1-3), subordinating \
          wonders to known covenant truth." }
    , { readingId? := some "R.SE3.ECCL.5.EPISTEMIC_RESTRAINT_IN_WORSHIP"
        readingLabel := "Drawing near to listen and keeping words few matches the distance between God in heaven and mortals on earth"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly follows קָרוֹב לִשְׁמֹעַ (MT 4:17) and the explicit inference particle עַל־כֵּן \
          linking heaven-earth asymmetry to דְבָרֶיךָ מְעַטִּים (MT 5:1), stably attested in MT and LXX." }
    , { readingId? := none
        readingLabel := "Extending Deuteronomy 13:6-11's Israelite capital apostasy statute directly into modern civil coercion"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Deuteronomy 13:2-4 establishes an epistemic truth-priority criterion, whereas 13:6-11's \
          capital sanction sits within Sinai covenant-treason law and already exhibits the MT/LXX \
          variant between killing and formal reporting at 13:9." }
    ]
  frictionResolutionSummary :=
    "Deuteronomy 13 subordinates extraordinary signs to prior covenant fidelity, while Ecclesiastes 5 \
    grounds reverent listening and measured speech in creator-creature distance. In the formal \
    transmission theorem, any later formulation whose intended referent diverges from its authoritative \
    source cannot belong to a faithful received chain."
  formalWitnessTheorem :=
    `DDF.CovenantAndCanon.changed_gospel_excludes_faithful_transmission

private def tieredImpartialJudiciaryAndSeparation : PhilologicalDossier where
  dossierId := "PHIL.SC.024"
  hingeOrDomain := "Tiered judicial delegation, fearless impartiality, anti-bribery norms, and jurisdictional separation"
  title := "Exodus 18:13-27, Deuteronomy 1:16-17, and 2 Chronicles 19:5-11: vetted judges, lōʾ-takkīrū pānīm, and separated royal-priestly jurisdiction"
  sourceIds :=
    [ "SRC.SE1.EXOD.18.13-27"
    , "SRC.SE1.DEUT.1.16-17"
    , "SRC.CC.2CHR.19.6-7"
    , "SRC.SE2.2CHR.19.5-11"
    , "SRC.HISX.LENINGRADENSIS"
    ]
  language := .hebrew
  originalPhrase :=
    "אַנְשֵׁי־חַיִל יִרְאֵי אֱלֹהִים אַנְשֵׁי אֱמֶת שֹׂנְאֵי בָצַע / לֹא־תַכִּירוּ פָנִים בַּמִּשְׁפָּט … כִּי הַמִּשְׁפָּט לֵאלֹהִים הוּא / כִּי לֹא לְאָדָם תִּשְׁפְּטוּ כִּי לַיהוָה … כִּי־אֵין עִם־יְהוָה אֱלֹהֵינוּ עַוְלָה וּמַשֹּׂא פָנִים וּמִקַּח־שֹׁחַד"
  transliteration :=
    "ʾanšē-ḥayil yirʾē ʾĕlōhīm ʾanšē ʾĕmet śōnəʾē bāṣaʿ / lōʾ-takkīrū pānīm bammišpāṭ … kī hammišpāṭ lēʾlōhīm hūʾ / kī lōʾ ləʾādām tišpəṭū kī laYHWH … kī-ʾēn ʿim-YHWH ʾĕlōhēnū ʿawlāh ūmaśśōʾ pānīm ūmiqqaḥ-šōḥad"
  morphologicalAndSyntacticAnalysis :=
    "Three linked judicial charters trace a unified Hebrew constitutional idiom across Exodus, \
    Deuteronomy, and Chronicles. In Exod 18:18 Jethro, priest of Midian, uses Qal infinitive \
    absolute plus imperfect נָבֹל תִּבֹּל (‘you will surely wear out’) to warn against centralized \
    single-judge bottlenecks, advising tiered delegation over thousands, hundreds, fifties, and tens \
    defined by four construct qualifications in 18:21: אַנְשֵׁי־חַיִל (‘capable men’), יִרְאֵי \
    אֱלֹהִים (‘God-fearers’), אַנְשֵׁי אֱמֶת (‘trustworthy men’), and שֹׂנְאֵי בָצַע (‘haters of \
    dishonest gain’). In Deut 1:16-17 Moses recalls his charge to hear disputes including the \
    resident alien (וּבֵין גֵּרוֹ), banning favoritism via Hiphil idiom לֹא־תַכִּירוּ פָנִים \
    (‘do not recognize faces’), equating ranks (כַּקָּטֹן כַּגָּדֹל), forbidding court intimidation \
    via Qal imperfect of גּוּר II (לֹא תָגוּרוּ מִפְּנֵי־אִישׁ, ‘do not dread any person’), and \
    grounding the bench in כִּי הַמִּשְׁפָּט לֵאלֹהִים הוּא (‘for judgment belongs to God’). In \
    2 Chr 19:5-11 Jehoshaphat intensifies that charter by contrasting לֹא לְאָדָם תִּשְׁפְּטוּ \
    with כִּי לַיהוָה (19:6) and nominalizing Deut 10:17 and 16:19 under existential negation \
    אֵין עִם־יְהוָה: עַוְלָה (‘injustice’), construct מַשֹּׂא פָנִים (‘lifting of faces’), and \
    hapax construct מִקַּח־שֹׁחַד (‘taking of a bribe’, 19:7), before separating Jerusalem appellate \
    oversight in 19:11 between chief priest Amariah (דְּבַר־יְהוָה) and governor Zebadiah \
    (דְּבַר־הַמֶּלֶךְ)."
  secondTempleAndManuscriptEvidence :=
    "Pre-Samaritan Qumran scroll 4QpaleoExodᵐ (4Q22) and the Samaritan Pentateuch expand Exod 18:25 \
    by harmonizing it directly with Moses' parallel recollection in Deut 1:9-18, confirming how early \
    scribes read the two judicial charters together. At Deut 1:16-17, MT, SP, 4QDeutʰ (4Q35), and \
    Old Greek (οὐκ ἐπιγνώσῃ πρόσωπον ἐν κρίσει) agree closely on impartial hearing for small, great, \
    and resident alien. At 2 Chr 19:5-11, MT and LXX (2 Paralipomenon 19:5-11, Codices Vaticanus \
    and Alexandrinus) agree on all three negated vices (ἀδικία οὐδὲ θαυμάσαι πρόσωπον οὐδὲ λαβεῖν \
    δῶρα) and on the dual institutional heads in 19:11."
  readingVerdicts :=
    [ { readingId? := some "R.SE1.EXOD.18.13-27.DISTRIBUTED_GOVERNANCE"
        readingLabel := "Moses adopts a Midianite priest's counsel to appoint vetted tiered judges"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by MT Exod 18:18-26 attributing tiered delegation and the four moral \
          qualifications (v. 21) to Jethro's advice accepted by Moses." }
    , { readingId? := some "R.SE1.DEUT.1.16-17.IMPARTIAL_JUDICIAL_CHARTER"
        readingLabel := "Judges must hear small, great, and resident alien without partiality or fear"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly follows וּבֵין גֵּרוֹ, לֹא־תַכִּירוּ פָנִים, כַּקָּטֹן כַּגָּדֹל, and \
          לֹא תָגוּרוּ מִפְּנֵי־אִישׁ grounded in כִּי הַמִּשְׁפָּט לֵאלֹהִים הוּא (MT, SP, 4Q35, LXX)." }
    , { readingId? := some "R.CC.2CHR19.IMPARTIAL_JUDICIAL_INDEPENDENCE"
        readingLabel := "Judges answer to YHWH rather than human patrons and must refuse injustice, favoritism, and bribes"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by the antithesis לֹא לְאָדָם … כִּי לַיהוָה (19:6) and the three \
          negated nouns עַוְלָה, מַשֹּׂא פָנִים, and hapax מִקַּח־שֹׁחַד in 19:7." }
    , { readingId? := some "R.SE2.2CHR.19.5-11.IMPARTIAL_JUDICIARY_AND_SEPARATION"
        readingLabel := "Jehoshaphat bars injustice, partiality, and bribes and divides religious and royal cases"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by the pairing of 19:6-7's anti-bribery charter with 19:11's explicit \
          assignment of YHWH's matters to chief priest Amariah and royal matters to Zebadiah, \
          preserved in both MT and LXX." }
    , { readingId? := none
        readingLabel := "Reducing 2 Chronicles 19:5-11 solely to royal centralization overriding judicial independence"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Jehoshaphat appoints local judges and a Jerusalem appellate bench, yet v. 6 explicitly \
          subordinates every judge to YHWH rather than human patrons and v. 11 partitions priestly \
          and royal jurisdiction rather than merging them." }
    ]
  frictionResolutionSummary :=
    "Exodus 18, Deuteronomy 1, and 2 Chronicles 19 establish distributed vetting, resident-alien \
    equality, anti-intimidation, anti-bribery, and separated jurisdictions so judges do not merely \
    echo human patrons. In the formal conflicted-review theorem, an implicated reviewer who copies \
    the original ruling pointwise reproduces its original errors, whereas an independent review \
    breaks that conflict."
  formalWitnessTheorem :=
    `DDF.LawAndEthics.DueProcessFairHearingAndRecusal.conflicted_review_comparison

private def asylumDueProcessAndGateAdvocacy : PhilologicalDossier where
  dossierId := "PHIL.SC.025"
  hingeOrDomain := "Asylum due process, multi-witness thresholds, anti-ransom law, and active gate advocacy"
  title := "Numbers 35:9-34 and Job 29:11-17: ʿārē miqlāṭ, ban on blood-ransom (kōper), and breaking the wrongdoer's fangs"
  sourceIds :=
    [ "SRC.SE1.NUM.35.9-34"
    , "SRC.SE3.JOB.29.11-17"
    , "SRC.HISX.LENINGRADENSIS"
    ]
  language := .hebrew
  originalPhrase :=
    "עָרֵי מִקְלָט תִּהְיֶינָה לָכֶם … עַד־עָמְדוֹ לִפְנֵי הָעֵדָה לַמִּשְׁפָּט … וְעֵד אֶחָד לֹא־יַעֲנֶה בְנֶפֶשׁ לָמוּת׃ וְלֹא־תִקְחוּ כֹפֶר לְנֶפֶשׁ רֹצֵחַ / כִּי־אֲמַלֵּט עָנִי מְשַׁוֵּעַ … וָאֲשַׁבְּרָה מְתַלְּעוֹת עַוָּל"
  transliteration :=
    "ʿārē miqlāṭ tihyeynāh lākem … ʿad-ʿomdō lipnē hāʿēdāh lammišpāṭ … wəʿēd ʾeḥād lōʾ-yaʿăneh bənepeš lāmūt / wəlōʾ-tiqḥū kōper lənepeš rōṣēaḥ / kî-ʾămallēṭ ʿānî məšawwēaʿ … wāʾăšabbərâ mətalləʿôt ʿawwāl"
  morphologicalAndSyntacticAnalysis :=
    "Numbers 35:9-34 institutes procedural protections separating accidental killing from deliberate \
    homicide. Six עָרֵי מִקְלָט (‘cities of refuge’) shelter any killer acting בִּשְׁגָגָה \
    (‘unintentionally, without malice’), expressly encompassing native Israelite, resident alien, \
    and sojourner alike (35:15). Verse 12 prohibits summary blood-vengeance prior to public hearing \
    (עַד־עָמְדוֹ לִפְנֵי הָעֵדָה לַמִּשְׁפָּט, ‘until he stands before the assembly for judgment’). \
    Verse 30 enforces a multi-witness capital floor (וְעֵד אֶחָד לֹא־יַעֲנֶה בְנֶפֶשׁ לָמוּת, ‘a \
    single witness shall not testify against a person to die’), and vv. 31-32 prohibit wealth-based \
    impunity via לֹא־תִקְחוּ כֹפֶר (‘you shall not accept monetary ransom/buyout’) either for a \
    convicted murderer's life or to shortcut asylum residence. In Job 29:11-17, Job illustrates \
    active gate adjudication using habitual Piel imperfect אֲמַלֵּט (‘I repeatedly rescued’) for \
    the crying poor and helperless orphan (v. 12), clothing imagery for צֶדֶק and מִשְׁפָּט \
    (v. 14), proactive inquiry into an unknown stranger's lawsuit (וְרִב לֹא־יָדַעְתִּי \
    אֶחְקְרֵהוּ, v. 16), and forceful intervention breaking the fangs of the predatory wrongdoer \
    (וָאֲשַׁבְּרָה מְתַלְּעוֹת עַוָּל, v. 17) to release prey."
  secondTempleAndManuscriptEvidence :=
    "Numbers 35:9-34 is highly stable across the Leningrad Codex, Samaritan Pentateuch, Qumran \
    scroll 4QNumᵇ (4Q27, attesting parts of Numbers 35), and Old Greek (which translates עָרֵי \
    מִקְלָט as φυγαδευτήρια, ‘places of refuge’, and כֹּפֶר as λύτρα, ‘ransom’). Unlike several \
    ancient Near Eastern codes that permitted financial composition for homicide depending on social \
    rank, Num 35:31 explicitly bars monetary buyout for murder. For Job 29:11-17, MT and Old Greek \
    agree closely on rescuing the poor from the mighty, assisting the orphan, investigating unknown \
    disputes, and shattering the jaws of the unrighteous."
  readingVerdicts :=
    [ { readingId? := some "R.SE1.NUM.35.9-34.DUE_PROCESS_ANTI_BRIBERY"
        readingLabel := "Asylum cities separate unintentional killing from murder and forbid blood-ransom"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by בִּשְׁגָגָה, universal resident-alien access (35:15), mandatory \
          assembly trial (35:12), the single-witness capital prohibition (35:30), and the absolute \
          ban on כֹּפֶר buyouts (35:31-32), stable across MT, SP, 4Q27, and LXX." }
    , { readingId? := some "R.SE3.JOB.29.ACTIVE_CIVIC_ADVOCACY"
        readingLabel := "Job defines his former gate authority by investigating unknown cases and stopping oppressors"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by habitual Piel אֲמַלֵּט (29:12), proactive inquiry אֶחְקְרֵהוּ \
          into the stranger's case (29:16), and breaking מְתַלְּעוֹת עַוָּל (29:17) in MT and LXX." }
    ]
  frictionResolutionSummary :=
    "Numbers 35 combines protective sanctuary, public assembly hearing, multi-witness capital floors, \
    and a strict ban on monetary buyouts, while Job 29 models proactive investigation on behalf of \
    helpless litigants. In the formal evidentiary-standards model, interim protective intervention \
    triggered by an initial credible report remains fully compatible with higher proof thresholds \
    required for final punitive adjudication."
  formalWitnessTheorem :=
    `DDF.LawAndEthics.BurdenOfProofAndEvidentiaryStandards.ReportModel.single_report_triggers_protection

private def weaponizedLegalismAndBystanderComplicity : PhilologicalDossier where
  dossierId := "PHIL.SC.026"
  hingeOrDomain := "Weaponized legalism, corrupt enacted statutes, and bystander complicity in violence"
  title := "1 Kings 21:1-24, Psalm 94:1-23, and Obadiah 1:10-15: Naboth's rigged trial, ʿāmāl ʿălê-ḥōq, and standing aloof (ʿāmad minneged)"
  sourceIds :=
    [ "SRC.SE2.1KGS.21.1-24"
    , "SRC.SE3.PS.94.1-23"
    , "SRC.CC.OBAD.1.10-15"
    , "SRC.HISX.LENINGRADENSIS"
    ]
  language := .hebrew
  originalPhrase :=
    "חָלִילָה לִּי מֵיהוָה מִתִּתִּי אֶת־נַחֲלַת אֲבֹתַי לָךְ … הֲרָצַחְתָּ וְגַם־יָרָשְׁתָּ / הַיְחָבְרְךָ כִּסֵּא הַוּוֹת יֹצֵר עָמָל עֲלֵי־חֹק / בְּיוֹם עֲמָדְךָ מִנֶּגֶד … גַּם־אַתָּה כְּאַחַד מֵהֶם"
  transliteration :=
    "ḥālīlāh llī mēYHWH mittittī ʾet-naḥălat ʾăbōtay lāk … hărāṣaḥtā wəgam-yārāštā / hayəḥobrəkā kissēʾ hawwôt yōṣēr ʿāmāl ʿălê-ḥōq / bəyôm ʿămādəkā minneged … gam-ʾattâ kəʾaḥad mēhem"
  morphologicalAndSyntacticAnalysis :=
    "Three Hebrew texts expose how formal legal trappings and passive complicity mask violent \
    expropriation. In 1 Kgs 21:3 Naboth grounds his refusal to sell to King Ahab in ancestral land \
    tenure (נַחֲלַת אֲבֹתַי, cf. Lev 25:23). Jezebel uses royal seals, a fast, local elders, and \
    two suborned witnesses accusing Naboth with euphemistic Piel בֵּרַךְ (‘blessed’, i.e. cursed, \
    God and king, vv. 10, 13) to satisfy formal two-witness stoning procedure; Elijah then pierces \
    the procedural sham with the blunt interrogative Qal perfects הֲרָצַחְתָּ וְגַם־יָרָשְׁתָּ \
    (‘have you murdered and also seized possession?’, v. 19). In Ps 94:1-23, invoking אֵל־נְקָמוֹת \
    (‘God of judicial redress’) and שֹׁפֵט הָאָרֶץ (‘Judge of the earth’) against rulers who slay \
    widow, alien, and orphan (v. 6), v. 20 poses the rhetorical question הַיְחָבְרְךָ כִּסֵּא \
    הַוּוֹת יֹצֵר עָמָל עֲלֵי־חֹק (‘can a throne of ruin be allied with you, one that fashions \
    mischief by means of a statute?’), severing enacted ḥōq from divine legitimacy whenever statutes \
    weaponize harm. In Obad 1:10-15 causal מֵחֲמַס אָחִיךָ יַעֲקֹב introduces Qal infinitive \
    construct plus compound preposition בְּיוֹם עֲמָדְךָ מִנֶּגֶד (‘on the day of your standing \
    aloof/opposite’, v. 11), immediately equating passive aloofness and opportunistic looting or \
    fugitive betrayal (eight negated jussives, vv. 12-14) with perpetrator status: גַּם־אַתָּה \
    כְּאַחַד מֵהֶם (‘you also were like one of them’), under proportional recompense כַּאֲשֶׁר \
    עָשִׂיתָ יֵעָשֶׂה לָּךְ (v. 15)."
  secondTempleAndManuscriptEvidence :=
    "In 1 Kings 21, Old Greek (3 Reigns 20:1-24) transposes MT chapters 20 and 21, placing Naboth's \
    vineyard before the Aramean wars while preserving the letters, rigged trial, euphemistic \
    blasphemy charge, and Elijah's indictment verbatim. For Psalm 94, Qumran scroll 4QPsᵇ (4Q84) \
    attests portions of Psalm 94 aligning with MT, and LXX Ps 93:20 translates יֹצֵר עָמָל \
    עֲלֵי־חֹק directly as ὁ πλάσσων κόπον ἐπὶ προστάγματι (‘framing trouble upon an ordinance’). \
    For Obadiah 1:10-15, MT and LXX (Codices Sinaiticus, Vaticanus, and Alexandrinus) agree closely, \
    rendering עֲמָדְךָ מִנֶּגֶד as ἀντιστῆναί σε ἐξ ἐναντίας (‘when you stood opposite’) and v. 15b \
    as ὃν τρόπον ἐποίησας, οὕτως ἔσται σοι."
  readingVerdicts :=
    [ { readingId? := some "R.SE2.1KGS.21.1-24.WEAPONIZED_LAW_AS_STATE_MURDER"
        readingLabel := "Ancestral land law limits the king, and Naboth's rigged trial is indicted as murder"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by נַחֲלַת אֲבֹתַי (21:3), the orchestrated two-witness trial \
          (vv. 8-13), and Elijah's explicit murder-and-seizure indictment הֲרָצַחְתָּ וְגַם־יָרָשְׁתָּ \
          (21:19), preserved across MT and LXX." }
    , { readingId? := some "R.SE3.PS.94.CRITIQUE_OF_LEGALIZED_OPPRESSION"
        readingLabel := "A throne that creates wrongdoing by enacted statute cannot stand in alliance with God"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly follows the rhetorical rejection הַיְחָבְרְךָ כִּסֵּא הַוּוֹת יֹצֵר עָמָל \
          עֲלֵי־חֹק (94:20) in context of v. 6's murder of widow, alien, and orphan, corroborated by \
          4QPsᵇ and LXX Ps 93:20." }
    , { readingId? := some "R.CC.OBAD1.BYSTANDER_COMPLICITY_ETHIC"
        readingLabel := "Standing aloof and profiting during a neighbor's disaster counts Edom as one of the attackers"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by בְּיוֹם עֲמָדְךָ מִנֶּגֶד paired with גַּם־אַתָּה כְּאַחַד מֵהֶם \
          (v. 11), the specific acts of vv. 12-14, and the proportional verdict of v. 15." }
    , { readingId? := none
        readingLabel := "Restricting Obadiah 1:10-15 solely to a localized post-586 BCE Judean-Edomite polemic without broader ethical reach"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Verse 10 addresses Edom specifically as brother Jacob's kin after Jerusalem's sack, yet \
          v. 15a immediately sets the measure inside כִּי־קָרוֹב יוֹם־יְהוָה עַל־כָּל־הַגּוֹיִם \
          (‘for the day of YHWH is near upon all the nations’)." }
    ]
  frictionResolutionSummary :=
    "1 Kings 21, Psalm 94, and Obadiah 1 strip moral cover from rigged courts, oppressive statutes, \
    and opportunistic bystander aloofness alike. In the formal structural-capture theorem, an \
    institutional charter breaks capture if and only if all four safeguards hold jointly: preserved \
    primary records, retaliation-protected filing, non-suppressible review, and civil dispatch."
  formalWitnessTheorem :=
    `DDF.CorruptionAndFormation.InstitutionalSinAndStructuralCapture.breaksCapture_iff_four_safeguards

private def sanctuaryAbuseAndRoyalNeglectInSamuel : PhilologicalDossier where
  dossierId := "PHIL.SC.027"
  hingeOrDomain := "Sanctuary clerical abuse, public victim witness, paternal neglect, and Samuel textual witnesses"
  title := "1 Samuel 2:12-17, 22-25 and 2 Samuel 13:1-22: Shiloh sanctuary abuse, Tamar's protest (nəbālāh), and 4QSamᵃ / Old Greek variants"
  sourceIds :=
    [ "SRC.SE2.1SAM.2.12-17.22-25"
    , "SRC.SE2.2SAM.13.1-22"
    , "SRC.HISX.LENINGRADENSIS"
    ]
  language := .hebrew
  originalPhrase :=
    "כִּי נִאֲצוּ הָאֲנָשִׁים אֵת מִנְחַת יְהוָה … וְלֹא יִשְׁמְעוּ לְקוֹל אֲבִיהֶם כִּי־חָפֵץ יְהוָה לַהֲמִיתָם / אַל־תְּעַנֵּנִי כִּי לֹא־יֵעָשֶׂה כֵן בְּיִשְׂרָאֵל אַל־תַּעֲשֶׂה אֶת־הַנְּבָלָה הַזֹּאת … וַיִּחַר לוֹ מְאֹד"
  transliteration :=
    "kī niʾăṣū hāʾănāšīm ʾēt minḥat YHWH … wəlōʾ yišməʿū ləqōl ʾăbīhem kī-ḥāpēṣ YHWH lahămītām / ʾal-təʿannēnī kī lōʾ-yēʿāśeh kēn bəyiśrāʾēl ʾal-taʿăśeh ʾet-hannəbālāh hazzōʾt … wayyiḥar lō məʾōd"
  morphologicalAndSyntacticAnalysis :=
    "Two narratives in Samuel document unchecked predation by sons of officeholders alongside weak \
    paternal oversight. In 1 Sam 2:12-17 Hophni and Phinehas are called בְּנֵי בְלִיָּעַל (‘sons \
    of worthlessness’) who extort raw sacrificial meat by threat of force (v. 16), summarized by \
    Piel perfect נִאֲצוּ (‘they treated YHWH's offering with contempt’, v. 17). MT 2:22 adds \
    וְאֵת אֲשֶׁר־יִשְׁכְּבוּן אֶת־הַנָּשִׁים הַצֹּבְאוֹת פֶּתַח אֹהֶל מוֹעֵד (‘and how they lay \
    with the women serving at the entrance of the tent of meeting’). In 2:25 their refusal to heed \
    Eli's verbal rebuke is followed by the causal clause כִּי־חָפֵץ יְהוָה לַהֲמִיתָם (‘for YHWH \
    willed/determined to put them to death’), which syntactically raises a genuine hardening-agency \
    tension while standing directly after prolonged, defiant sanctuary abuse. In 2 Sam 13:1-22 \
    Tamar uses Piel עָנָה (אַל־תְּעַנֵּנִי, ‘do not violate/force me’, v. 12; fulfilled in v. 14 \
    וַיְעַנֶּהָ) and brands the act הַנְּבָלָה הַזֹּאת (‘this outrage’, not done in Israel), \
    publicly refusing Absalom's silencing counsel by tearing her sleeved robe, putting ashes on \
    her head, and crying out aloud (v. 19) before remaining שֹׁמֵמָה (‘desolate’, v. 20). MT 13:21 \
    records only that King David heard everything and became very angry (וַיִּחַר לוֹ מְאֹד), \
    taking zero judicial action."
  secondTempleAndManuscriptEvidence :=
    "Both Samuel passages exhibit landmark textual variants shared between Qumran scroll 4QSamᵃ \
    (4Q51) and Old Greek (1-2 Reigns). At 1 Sam 2:22, both 4QSamᵃ and Codex Vaticanus omit the \
    clause reporting sexual misconduct with women serving at the tent entrance (which stands in MT \
    and Lucianic Greek), whereas all witnesses preserve both the forcible seizure of offerings \
    (2:12-17) and the judicial-death clause of 2:25. Conversely, at 2 Sam 13:21, both 4QSamᵃ and \
    Old Greek preserve an explicit explanatory clause absent from MT (likely lost in MT by \
    homoioteleuton or scribal omission): ‘but he did not grieve the spirit of Amnon his son, \
    because he loved him, since he was his firstborn’, directly diagnosing royal paternal favoritism \
    as the root of David's failure to prosecute."
  readingVerdicts :=
    [ { readingId? := some "R.SE2.1SAM.2.12-17.22-25.CLERICAL_ABUSE_JUDICIAL_SENTENCE"
        readingLabel := "Persistent sanctuary wrongdoing brings a settled sentence on Eli's house"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Sustained by the documented pattern of coercive offering extortion (vv. 12-17, in all \
          witnesses) and MT 2:22's sexual exploitation preceding v. 25's settled sentence \
          (כִּי־חָפֵץ יְהוָה לַהֲמִיתָם), while noting honestly the omission at 2:22 in 4QSamᵃ/B \
          and the agency tension of causal כִּי." }
    , { readingId? := some "R.SE2.2SAM.13.1-22.VICTIM_WITNESS_AND_ROYAL_NEGLECT"
        readingLabel := "Tamar names the assault an outrage in Israel while David fails to punish his son"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by Tamar's explicit naming of Piel violation (עָנָה) as נְבָלָה \
          (13:12), her public mourning (13:19-20), David's anger without action in MT 13:21, and \
          the explicit favoritism explanation preserved in 4QSamᵃ and Old Greek 13:21." }
    , { readingId? := none
        readingLabel := "Reading 1 Samuel 2:25's causal כִּי clause as excusing Eli's lack of institutional restraint or erasing his sons' prior guilt"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Hophni and Phinehas practice sustained coercion throughout 2:12-17 prior to 2:25, and \
          1 Sam 3:13 explicitly faults Eli for knowing his sons' abuse without restraining them \
          (וְלֹא כִהָה בָם)." }
    ]
  frictionResolutionSummary :=
    "1 Samuel 2 and 2 Samuel 13 document how internal family loyalty and unrestrained clerical or \
    royal privilege shield perpetrators until catastrophe engulfs the entire house, with 4QSamᵃ \
    and Old Greek sharpening the textual evidence on both episodes. In the formal entrusted-institution \
    theorem, internal control over evidence, authority, or retaliation channels collapses independent \
    accountability into self-policing."
  formalWitnessTheorem :=
    `DDF.Reality.InstitutionsPowerAndAccountability.EntrustedInstitution.control_collapses_accountability

private def torahDignityFloorsAndPetitionedRights : PhilologicalDossier where
  dossierId := "PHIL.SC.028"
  hingeOrDomain := "Non-derogable dignity floors: anti-trafficking, unseen vulnerability, and petitioned inheritance rights"
  title := "Exodus 21:16, Leviticus 19:9-14, and Numbers 27:1-11: capital ban on abduction, protecting deaf and blind, and Zelophehad's daughters"
  sourceIds :=
    [ "SRC.SE1.EXOD.21.16"
    , "SRC.SE1.LEV.19.9-14"
    , "SRC.SE1.NUM.27.1-11"
    , "SRC.HISX.LENINGRADENSIS"
    ]
  language := .hebrew
  originalPhrase :=
    "וְגֹנֵב אִישׁ וּמְכָרוֹ וְנִמְצָא בְיָדוֹ מוֹת יוּמָת / לֹא־תְקַלֵּל חֵרֵשׁ וְלִפְנֵי עִוֵּר לֹא תִתֵּן מִכְשֹׁל וְיָרֵאתָ מֵאֱלֹהֶיךָ / כֵּן בְּנוֹת צְלָפְחָד דֹּבְרֹת … חֻקַּת מִשְׁפָּט"
  transliteration :=
    "wəgōnēb ʾīš ūməkārō wənimṣāʾ bəyādō mōt yūmāt / lōʾ-təqallēl ḥērēš wəlipnē ʿiwwēr lōʾ tittēn mikšōl wəyārēʾtā mēʾĕlōheykā / kēn bənōt ṣəlopḥād dōbərōt … ḥuqqat mišpāṭ"
  morphologicalAndSyntacticAnalysis :=
    "Three Torah statutes establish concrete protective floors for human freedom, concealed \
    vulnerability, and legal standing. In Exod 21:16 Qal active participle גֹּנֵב governs general \
    object אִישׁ (‘a person’), pairing trafficking (וּמְכָרוֹ, ‘and sells him’) or continued \
    possession (וְנִמְצָא בְיָדוֹ, ‘or he is found in his hand’) with the mandatory capital formula \
    מוֹת יוּמָת (Qal infinitive absolute + Hophal imperfect). Unlike Deut 24:7, MT Exod 21:16 \
    names no ethnic restriction. In Lev 19:9-14 the Holiness Code mandates leaving unharvested field \
    edges (פֵּאָה) and gleanings for the poor and resident alien (לֶעָנִי וְלַגֵּר), forbids holding \
    a day-laborer's wages overnight (לֹא־תָלִין פְּעֻלַּת שָׂכִיר אִתְּךָ עַד־בֹּקֶר, v. 13), and \
    bars exploiting undetectable disabilities by cursing a deaf person (חֵרֵשׁ) or placing a \
    מִכְשֹׁל (‘stumbling block’) before a blind person (עִוֵּר, v. 14), grounding accountability \
    beyond human detection in וְיָרֵאתָ מֵאֱלֹהֶיךָ (‘you shall fear your God’). In Num 27:1-11 \
    Mahlah, Noah, Hoglah, Milcah, and Tirzah petition publicly that their father's name not be \
    diminished (לָמָּה יִגָּרַע שֵׁם־אָבִינוּ, v. 4); YHWH endorses their petition with fronted \
    predicate כֵּן בְּנוֹת צְלָפְחָד דֹּבְרֹת (‘rightly do the daughters of Zelophehad speak’, \
    v. 7) and enacts a permanent חֻקַּת מִשְׁפָּט (‘statute of judgment’, v. 11) transferring \
    patrimonial land (נַחֲלָה) to daughters where there is no son."
  secondTempleAndManuscriptEvidence :=
    "At Exod 21:16, MT and the Samaritan Pentateuch apply the capital ban broadly to stealing any \
    person (אִישׁ), whereas Old Greek transposes 21:16 after 21:17 and specifies τινα τῶν υἱῶν \
    Ισραηλ (‘someone of the sons of Israel’), harmonizing Exodus with the narrower ethnic scope of \
    Deut 24:7. Lev 19:9-14 is stable across MT, SP, and LXX (rendering מִכְשֹׁל as σκάνδαλον), \
    whereas fragmentary Qumran witness 4QLev-Numᵃ (4Q23) preserves Lev 19:3-8 elsewhere in the \
    chapter rather than vv. 9-14. At Num 27:7, MT uses masculine-plural pronoun \
    לָהֶם for the five sisters where SP regularizes to feminine להן; MT, SP, 4QNumᵇ (4Q27), and \
    LXX (ὀρθῶς θυγατέρες Σαλπααδ λελαλήκασιν) all attest YHWH's approval and standing statute, \
    subsequently bounded by the tribal-endogamy clause of Num 36:1-12."
  readingVerdicts :=
    [ { readingId? := some "R.SE1.EXOD.21.16.ANTI_TRAFFICKING_BAN"
        readingLabel := "Stealing and selling or holding a person carries the death penalty"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly follows MT Exod 21:16's unrestricted object אִישׁ and capital formula מוֹת \
          יוּמָת covering both sale and possession, noting honestly LXX's harmonization toward \
          Deut 24:7's narrower ethnic wording." }
    , { readingId? := some "R.SE1.LEV.19.9-14.UNSEEN_VULNERABILITY_ETHIC"
        readingLabel := "Gleaning, prompt pay, and protection of the deaf and blind rest on fearing God"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by the contiguous commands for poor, resident alien (לֶעָנִי וְלַגֵּר), \
          day-laborer (שָׂכִיר), deaf (חֵרֵשׁ), and blind (עִוֵּר) concluding with וְיָרֵאתָ \
          מֵאֱלֹהֶיךָ across MT, SP, and LXX (while 4Q23 covers only Lev 19:3-8)." }
    , { readingId? := some "R.SE1.NUM.27.1-11.LEGAL_PRECEDENT_BY_PETITION"
        readingLabel := "The five sisters' public petition wins divine approval and a permanent inheritance statute"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly follows fronted כֵּן בְּנוֹת צְלָפְחָד דֹּבְרֹת (27:7) and the standing \
          statute חֻקַּת מִשְׁפָּט (27:11), stably witnessed in MT, SP, 4Q27, and LXX alongside \
          the later tribal-boundary proviso in Num 36." }
    ]
  frictionResolutionSummary :=
    "Exodus 21:16, Leviticus 19:9-14, and Numbers 27:1-11 establish non-derogable protections \
    against human trafficking, hidden exploitation of laborers and disabled persons, and exclusion \
    from inherited standing. In the formal dignity-floor theorem, whenever one rule breaches a \
    non-derogable floor for even a single bearer while an alternative preserves every floor, the \
    floor-preserving rule is uniquely selected under every welfare ordering."
  formalWitnessTheorem :=
    `DDF.LawAndEthics.HumanDignityRightsAndNonDerogableFloors.FloorSystem.equal_standing_independent_of_utility

private def civilDisobedienceAndCaptiveMercy : PhilologicalDossier where
  dossierId := "PHIL.SC.029"
  hingeOrDomain := "Life-preserving civil disobedience against royal decrees and wartime captive hospitality"
  title := "Exodus 1:15-21 and 2 Kings 6:15-23: midwives preserving life (wattəḥayyeynā) and Elisha's captive-mercy banquet (kērāh)"
  sourceIds :=
    [ "SRC.SE1.EXOD.1.15-21"
    , "SRC.SE2.2KGS.6.15-23"
    , "SRC.HISX.LENINGRADENSIS"
    ]
  language := .hebrew
  originalPhrase :=
    "וַתִּירֶאןָ הַמְיַלְּדֹת אֶת־הָאֱלֹהִים וְלֹא עָשׂוּ כַּאֲשֶׁר דִּבֶּר אֲלֵיהֶן מֶלֶךְ מִצְרַיִם וַתְּחַיֶּיןָ אֶת־הַיְלָדִים / לֹא תַכֶּה … שִׂים לֶחֶם וָמַיִם לִפְנֵיהֶם … וַיִּכְרֶה לָהֶם כֵּרָה גְדוֹלָה"
  transliteration :=
    "wattīreʾnā hamyallədōt ʾet-hāʾĕlōhīm wəlōʾ ʿāśū kaʾăšer dibber ʾălēhen melek miṣrāyim wattəḥayyeynā ʾet-hayəlādīm / lōʾ takkeh … śīm leḥem wāmayim lipnēhem … wayyikreh lāhem kērāh gədōlāh"
  morphologicalAndSyntacticAnalysis :=
    "Both narratives depict refusal to carry out lethal royal violence in favor of preserving life. \
    In Exod 1:17 Qal wayyiqtol 3fp וַתִּירֶאןָ (‘and they feared’) governing אֶת־הָאֱלֹהִים states \
    the explicit motive for Shiphrah and Puah's refusal (וְלֹא עָשׂוּ) of the Egyptian king's \
    infanticide decree and their Piel wayyiqtol action וַתְּחַיֶּיןָ אֶת־הַיְלָדִים (‘they kept \
    the boys alive’, echoed in v. 18). Verses 20-21 report divine approval via Hiphil וַיֵּיטֶב \
    אֱלֹהִים לַמְיַלְּדֹת (‘God dealt well with the midwives’) and granted them households \
    expressly because they feared God (כִּי־יָרְאוּ הַמְיַלְּדֹת אֶת־הָאֱלֹהִים), without \
    separately endorsing or censuring their evasive reply to Pharaoh in v. 19. In 1:15 the phrase \
    לַמְיַלְּדֹת הָעִבְרִיֹּת admits either ‘Hebrew midwives’ or ‘midwives attending Hebrew women’. \
    In 2 Kgs 6:15-23, after Aramean raiders struck with rare plural סַנְוֵרִים (‘dazzling \
    blindness’, elsewhere only Gen 19:11) are led into Samaria, Elisha answers Israel's king with \
    flat Hiphil prohibition לֹא תַכֶּה (‘you shall not strike’) and the rhetorical question \
    הַאֲשֶׁר שָׁבִיתָ בְּחַרְבְּךָ וּבְקַשְׁתְּךָ אַתָּה מַכֶּה (‘would you strike those you \
    captured with your sword and bow?’, appealing either to customary sparing of captives or to \
    divine rather than royal capture), ordering bread, water, and a great feast (hapax כֵּרָה \
    גְדוֹלָה with cognate verb וַיִּכְרֶה, v. 23), after which Aramean raiding bands cease entering \
    Israel."
  secondTempleAndManuscriptEvidence :=
    "In Exod 1:15-21, MT and Samaritan Pentateuch name the two midwives while leaving Pharaoh \
    unnamed; Old Greek renders 1:15 as ταῖς μαίαις τῶν Ἑβραίων (‘the midwives of the Hebrews’, \
    preserving the ethnic-genitive ambiguity) and confirms their God-fearing defiance and reward in \
    1:17-21. In 2 Kgs 6:15-23, Old Greek (4 Reigns 6:15-23) matches MT closely on Elisha's \
    prohibition, the banquet, and the cessation of raiding bands right before Ben-hadad's siege of \
    Samaria in 6:24. Compare enemy-feeding norms later echoed in Prov 25:21-22 and Rom 12:20."
  readingVerdicts :=
    [ { readingId? := some "R.SE1.EXOD.1.15-21.CIVIL_DISOBEDIENCE"
        readingLabel := "The midwives fear God, disobey the king's kill order, and receive divine favor"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by וַתִּירֶאןָ … אֶת־הָאֱלֹהִים, וְלֹא עָשׂוּ, וַתְּחַיֶּיןָ \
          (1:17), and divine approval וַיֵּיטֶב אֱלֹהִים (1:20-21) across MT, SP, and LXX." }
    , { readingId? := some "R.SE2.2KGS.6.15-23.CAPTIVE_MERCY_COUNTER_NORM"
        readingLabel := "Elisha forbids killing captured raiders and feeds them instead, ending the raids"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly follows לֹא תַכֶּה (6:22), the banquet command and execution (כֵּרָה גְדוֹלָה, \
          6:23), and the explicit sequel וְלֹא־יָסְפוּ עוֹד גְּדוּדֵי אֲרָם in both MT and LXX." }
    , { readingId? := none
        readingLabel := "Reading Exodus 1:20-21 as an explicit endorsement of deception or 2 Kings 6:23 as ending all Aramean war permanently"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Exod 1:21 ties divine reward expressly to fearing God without commenting separately on \
          v. 19's report to Pharaoh, and 2 Kgs 6:24 immediately reports Ben-hadad's full siege of \
          Samaria after raiding bands cease in 6:23." }
    ]
  frictionResolutionSummary :=
    "Exodus 1 and 2 Kings 6 affirm concrete refusal of lethal royal violence against newborn boys \
    and helpless captives while keeping casuistry over deception and geopolitical duration honestly \
    bounded. In the formal just-war theorem, targeting distinction and proportionality are mutually \
    non-substitutable conduct limits that no strategic advantage may override."
  formalWitnessTheorem :=
    `DDF.LawAndEthics.JustWarNoncombatantImmunityAndLimits.Witness.neither_conduct_limit_substitutes_for_the_other

private def songUncoercedLoveRefrain : PhilologicalDossier where
  dossierId := "PHIL.SC.030"
  hingeOrDomain := "Voluntary relational consent, uncoerced timing, and prohibitive oath syntax"
  title := "Song of Songs 2:7: prohibitive oath (hišbaʿtî ... ʾim) and love's own willing readiness (ʿad šetteḥpāṣ)"
  sourceIds :=
    [ "SRC.SE3.SONG.2.7"
    , "SRC.HISX.LENINGRADENSIS"
    ]
  language := .hebrew
  originalPhrase :=
    "הִשְׁבַּעְתִּי אֶתְכֶם בְּנוֹת יְרוּשָׁלַם בִּצְבָאוֹת אוֹ בְּאַיְלוֹת הַשָּׂדֶה אִם־תָּעִירוּ וְאִם־תְּעוֹרְרוּ אֶת־הָאַהֲבָה עַד שֶׁתֶּחְפָּץ"
  transliteration :=
    "hišbaʿtî ʾetkem bənôt yərûšālāim biṣbāʾôt ʾô bəʾaylôt haśśādeh ʾim-tāʿîrû wəʾim-təʿôrərû ʾet-hāʾahăbâ ʿad šetteḥpāṣ"
  morphologicalAndSyntacticAnalysis :=
    "Song of Songs 2:7 opens the first of three structural adjuration refrains (repeated at 3:5 \
    and 8:4). Hiphil perfect 1cs הִשְׁבַּעְתִּי (‘I adjure / place under oath’) governs second \
    plural object אֶתְכֶם (masc. pl. used inclusively for בְּנוֹת יְרוּשָׁלַם, ‘daughters of \
    Jerusalem’) and invokes wordplay on gazelles and field does (בִּצְבָאוֹת אוֹ בְּאַיְלוֹת \
    הַשָּׂדֶה, echoing divine epithets YHWH ṣəbāʾôt and ʾēl šadday). Following an oath verb, the \
    repeated conditional particle אִם carries emphatic negative-prohibitive force (‘do not!’), \
    governing the root עוּר doubled across Hiphil (תָּעִירוּ) and Polel (תְּעוֹרְרוּ) stems with \
    direct object אֶת־הָאַהֲבָה (‘love’). The closing temporal clause עַד שֶׁתֶּחְפָּץ joins \
    preposition עַד and relative שֶׁ- to Qal imperfect 3fs pausal תֶּחְפָּץ (from חָפֵץ, ‘desire, \
    delight, please’), agreeing grammatically with feminine הָאַהֲבָה so that love itself is the \
    willing subject whose readiness must not be forced or prematurely manipulated."
  secondTempleAndManuscriptEvidence :=
    "The Leningrad Codex stably preserves the prohibitive oath syntax across all three occurrences \
    (Song 2:7; 3:5; 8:4, where 8:4 shifts to interrogative מַה־תָּעִירוּ with equivalent rhetorical \
    force). Old Greek Song 2:7 translates בִּצְבָאוֹת as ἐν ταῖς δυνάμεσιν (‘by the powers/hosts’), \
    highlighting the auditory resonance with divine host titles, while rendering עַד שֶׁתֶּחְפָּץ \
    as ἕως οὗ θελήσῃ (‘until it wills/pleases’), preserving the feminine volitional subject intact."
  readingVerdicts :=
    [ { readingId? := some "R.SE3.SONG.2.CONSENT_AND_UNCOERCED_TIMING"
        readingLabel := "The oath treats love as something that must not be forced before its own willing readiness"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by oath-prohibition אִם with doubled עוּר (Hiphil and Polel) and \
          the 3fs volitional verb תֶּחְפָּץ (LXX θελήσῃ) making feminine הָאַהֲבָה the subject of \
          willing desire." }
    , { readingId? := none
        readingLabel := "Privacy-restraint reading taking the refrain after Song 2:6 as charging bystanders not to interrupt the lovers' embrace"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Because 2:7 immediately follows the embrace of 2:6, ‘arousing/disturbing’ love can warn \
          bystanders against intruding on the lovers as well as warning against forcing love before \
          willing readiness; both readings exclude coercion." }
    ]
  frictionResolutionSummary :=
    "Song of Songs 2:7 uses solemn prohibitive-oath syntax and feminine volitional agreement \
    (עַד שֶׁתֶּחְפָּץ) to place relational readiness strictly outside external pressure or \
    coercion. In the formal duress theorem, coercion affecting even one party voids any binding \
    agreement regardless of outward assent."
  formalWitnessTheorem :=
    `DDF.LawAndEthics.ContractConsentCoercionAndDuress.duress_voids_agreement

private def romansThirteenServantScopeLimit : PhilologicalDossier where
  dossierId := "PHIL.SC.031"
  hingeOrDomain := "Subordinate civic authority, functional mandate for the good, and conscience limits"
  title := "Romans 13:1-7: hypotassō, theou diakonos eis to agathon, and dia tēn syneidēsin"
  sourceIds :=
    [ "SRC.CC.ROM.13.1-7"
    , "SRC.HIS.P46"
    , "SRC.HIS.SINAITICUS.VATICANUS"
    , "SRC.HISX.ALEXANDRINUS"
    ]
  language := .greek
  originalPhrase :=
    "Πᾶσα ψυχὴ ἐξουσίαις ὑπερεχούσαις ὑποτασσέσθω. … οἱ γὰρ ἄρχοντες οὐκ εἰσὶν φόβος τῷ ἀγαθῷ ἔργῳ ἀλλὰ τῷ κακῷ. … θεοῦ γὰρ διάκονός ἐστίν σοι εἰς τὸ ἀγαθόν. … διὰ τὴν συνείδησιν."
  transliteration :=
    "Pasa psychē exousiais hyperechousais hypotassesthō. … hoi gar archontes ouk eisin phobos tōi agathōi ergōi alla tōi kakōi. … theou gar diakonos estin soi eis to agathon. … dia tēn syneidēsin."
  morphologicalAndSyntacticAnalysis :=
    "In Rom 13:1-7 Paul constructs civic obligation using deliberately bounded subordination and \
    teleological vocabulary. Verse 1 opens with 3rd-singular present middle/passive imperative \
    ὑποτασσέσθω (‘let every person place oneself under / be subject to’) governing dative \
    ἐξουσίαις ὑπερεχούσαις (‘governing authorities’), avoiding absolute worship or unconditional \
    obedience verbs (such as προσκυνέω) and immediately subordinating all human authority under God \
    (οὐ γὰρ ἔστιν ἐξουσία εἰ μὴ ὑπὸ θεοῦ, with perfect passive participle τεταγμέναι εἰσίν). \
    Verses 3-4 define the ruler's office functionally rather than carte blanche: magistrates are \
    not a terror τῷ ἀγαθῷ ἔργῳ ἀλλὰ τῷ κακῷ (‘to the good work, but to the evil’), because each \
    ruler is θεοῦ γὰρ διάκονός ἐστίν σοι εἰς τὸ ἀγαθόν (‘God's servant to you for the good’, \
    paralleled by λειτουργοὶ θεοῦ in v. 6). Verse 5 pairs prudential fear of punishment (διὰ τὴν \
    ὀργήν) with moral judgment (ἀλλὰ καὶ διὰ τὴν συνείδησιν, ‘but also because of conscience’), \
    and v. 7 distributes calibrated civic dues (φόρον, τέλος, φόβον, τιμήν) via aorist imperative \
    ἀπόδοτε (‘pay back what is owed’). At the same time, vv. 1-7 include no explicit revolt clause, \
    leaving tension with unjust regimes to be weighed alongside Acts 5:29 and Rev 13."
  secondTempleAndManuscriptEvidence :=
    "Papyrus P46 (c. 200 CE), Codices Sinaiticus (01), Alexandrinus (02), Vaticanus (03), and \
    Claromontanus (06) all firmly attest Romans 13:1-7. At v. 1 early uncials 01, 02, 03, and 06* \
    read ὑπὸ θεοῦ (‘by God’) over against later Byzantine ἀπὸ θεοῦ, and at v. 3 P46, 01, 02, 03, \
    and 06* preserve singular datives τῷ ἀγαθῷ ἔργῳ … τῷ κακῷ against later pluralization. In late \
    second-century patristic reception, Irenaeus (Adversus Haereses 5.24.1) quotes Rom 13:1-6 \
    directly and interprets governing authorities as a God-appointed check on mutual human injury \
    rather than a moral license for tyranny, while Second-Temple wisdom (Wis 6:1-6) similarly \
    treats royal power as delegated by God and strictly answerable to divine judgment."
  readingVerdicts :=
    [ { readingId? := some "R.CC.ROM13.FUNCTIONAL_SERVANT_SCOPE_LIMIT"
        readingLabel := "Calling the ruler God's servant for the good and invoking conscience places a moral limit on obedience"
        status := .linguisticallyAdmissible
        grammaticalReason :=
          "Directly sustained by functional predicate θεοῦ διάκονός … εἰς τὸ ἀγαθόν (v. 4), the \
          good/evil work criterion (v. 3), the conscience clause διὰ τὴν συνείδησιν (v. 5), and \
          subordinate civic vocabulary (ὑποτάσσω, ἀπόδοτε τὰς ὀφειλάς) rather than worship verbs, \
          stably attested in P46, 01, 02, 03, and Irenaeus." }
    , { readingId? := none
        readingLabel := "Reading Romans 13:1-7 alone as commanding unconditional compliance with evil or idolatrous decrees"
        status := .linguisticallyConstrained
        grammaticalReason :=
          "Verses 1-2 issue universal submission wording without inserting an explicit exception \
          clause in vv. 1-7, yet deriving unlimited compliance overrides v. 3's good-work distinction, \
          v. 4's teleological limit εἰς τὸ ἀγαθόν, and v. 5's appeal to conscience." }
    ]
  frictionResolutionSummary :=
    "Romans 13:1-7 affirms ordered civic submission and tax payment under God-subordinated office \
    while tying the magistrate's mandate explicitly to public good (εἰς τὸ ἀγαθόν) and moral \
    conscience (διὰ τὴν συνείδησιν). In the formal civic-judgments theorem, lawful office \
    authorization, popular demand, and substantive justice are mutually independent: an installed \
    authority can still violate substantive justice unless held to an external moral standard."
  formalWitnessTheorem :=
    `DDF.Reality.InstitutionsPowerAndAccountability.civic_judgments_jointly_independent

/-- Thirty-one primary-language philological dossiers covering soteriology, atonement,
grace, covenant fidelity, perseverance, participation, creation stewardship, lament,
judicial impartiality, anti-capture accountability, and civic bounds, in stable dossier order. -/
def philologySoteriologyCovenantDossiers : List PhilologicalDossier :=
  [ edenJudgmentAndDust
  , abramTrustReckoned
  , sinaiMercyAndVisitation
  , sufferingServantSong
  , romansThreeAtonement
  , romansFiveEphHo
  , romansSixWagesAndGift
  , romansNineVessels
  , ephesiansRecapitulationAndGift
  , firstTimothyUniversalWill
  , hebrewsApostasyWarnings
  , jamesLivingFaith
  , johannineBirthDrawingAndBread
  , firstJohnHilasmosAndLove
  , romansElevenIsraelAndMercy
  , creatorSpeechMakerAndStewardship
  , wombFormationAndSheolDeliverance
  , isaiahCorpseVocabularyHorizon
  , nonAnthropocentricCreationAndAnimalCare
  , divineSolidarityElRoiAndRefuge
  , unresolvedLamentAndImperialServitude
  , reciprocityLimitsAndVindicatedProtest
  , epistemicSignTestingAndReverentSpeech
  , tieredImpartialJudiciaryAndSeparation
  , asylumDueProcessAndGateAdvocacy
  , weaponizedLegalismAndBystanderComplicity
  , sanctuaryAbuseAndRoyalNeglectInSamuel
  , torahDignityFloorsAndPetitionedRights
  , civilDisobedienceAndCaptiveMercy
  , songUncoercedLoveRefrain
  , romansThirteenServantScopeLimit
  , { dossierId := "PHIL.SC.032"
      hingeOrDomain := "Conviction, confession and discernment"
      title := "Repentant grief, reciprocal confession and testing the spirits"
      sourceIds :=
        [ "SRC.SE8.ROM.8.1-4",
          "SRC.SE8.2COR.7.8-11",
          "SRC.SE8.JAS.5.13-20",
          "SRC.NT.PAUL.1THESS.5.19-22",
          "SRC.NT.1JOHN.4.1-6" ]
      language := .greek
      originalPhrase := "οὐδὲν ἄρα νῦν κατάκριμα … ἡ γὰρ κατὰ θεὸν λύπη … ἐξομολογεῖσθε … ἀλλήλοις … πάντα δὲ δοκιμάζετε"
      transliteration := "ouden ara nyn katakrima … hē gar kata theon lypē … exomologeisthe … allēlois … panta de dokimazete"
      morphologicalAndSyntacticAnalysis :=
        "Romans names a judicial sentence with κατάκριμα. In 2 Corinthians λύπη names grief, evaluated by its fruit. James 5:16 pairs reciprocal confession and prayer with ἀλλήλοις and ἀλλήλων. The reciprocity specifies neither an exhaustive inventory nor unlimited access by a third party. Paul commands testing and retaining the good. First John commands testing the spirits and supplies a Christological criterion."
      secondTempleAndManuscriptEvidence :=
        "The shorter ending of Romans 8:1 in SBLGNT leaves the walking clause at 8:4. At 1 John 4:3, 02, 03 and Ψ give the short object τὸν Ἰησοῦν. Sinaiticus expands it by κύριον ἐν σαρκὶ ἐληλυθότα. Both occur in a discourse that addresses a community charged with discernment."
      readingVerdicts :=
        [ { readingId? := some "R.SE8.ROM.8.1-4.NO_CONDEMNATION"
            readingLabel := "Freedom from the sentence is located in Christ"
            status := .linguisticallyAdmissible
            grammaticalReason := "The dative expression identifies those for whom no condemnation is declared." },
          { readingId? := some "R.SE8.2COR.7.8-11.GRIEF_AND_REPENTANCE"
            readingLabel := "The result of grief distinguishes its kinds"
            status := .linguisticallyAdmissible
            grammaticalReason := "The passage lists earnestness and action in v. 11." },
          { readingId? := some "R.SE8.JAS5.RESTORATIVE_RESCUE"
            readingLabel := "The community prays and turns a wanderer back"
            status := .linguisticallyAdmissible
            grammaticalReason := "The reciprocal imperatives in v. 16 precede the conditional return in vv. 19-20." },
          { readingId? := some "R.PAUL.1THESS.5.19-22.TESTED_RECEPTION"
            readingLabel := "Prophetic utterances undergo examination"
            status := .linguisticallyAdmissible
            grammaticalReason := "The ban on despising prophecies is immediately followed by the command to test." },
          { readingId? := some "R.ER.1JOHN4.INCARNATIONAL_EPISTEMIC_TEST"
            readingLabel := "A claim to speak by the Spirit is tested by its confession"
            status := .linguisticallyAdmissible
            grammaticalReason := "δοκιμάζετε governs τὰ πνεύματα, and the following verses supply the test." },
          { readingId? := none
            readingLabel := "James prescribes disclosure of every private fault to every hearer"
            status := .linguisticallyConstrained
            grammaticalReason := "The reciprocal pronoun establishes mutual practice. The text supplies neither universal scope nor a disclosure procedure." },
          { readingId? := some "R.PHIL.SC032.R1"
            readingLabel := "Moral conviction necessarily means crushing judicial condemnation"
            status := .linguisticallyRuledOut
            grammaticalReason := "The grief described produces repentance leading to salvation. Romans 8:1 declares freedom from κατάκριμα for those in Christ." },
          { readingId? := some "R.PHIL.SC032.R2"
            readingLabel := "Subjective prophetic confidence authenticates its own claim to speak by the Spirit"
            status := .linguisticallyRuledOut
            grammaticalReason := "The prohibition on believing every spirit and the imperative to test both presuppose that a confident speaker can be mistaken." } ]
      frictionResolutionSummary := "Grief can issue in repair within standing in Christ. Mutual confession and tested speech retain their stated objects and purposes."
      formalWitnessTheorem := `DDF.UnifiedReality.MindBioAndFormation.ImageConscienceApplauseAndTheosis.conscience_response_boundary }
  ]

theorem philologySoteriologyCovenant_ids_nodup :
    DDF.Sources.listNoDups
      (philologySoteriologyCovenantDossiers.map PhilologicalDossier.dossierId) = true := by
  decide

theorem philologySoteriologyCovenant_count :
    philologySoteriologyCovenantDossiers.length = 32 := by
  decide

theorem philologySoteriologyCovenant_has_pruning :
    0 < countPhilologyStatus philologySoteriologyCovenantDossiers .linguisticallyRuledOut := by
  decide

theorem philologySoteriologyCovenant_status_counts :
    countPhilologyStatus philologySoteriologyCovenantDossiers .linguisticallyRuledOut = 26 ∧
    countPhilologyStatus philologySoteriologyCovenantDossiers .linguisticallyConstrained = 34 ∧
    countPhilologyStatus philologySoteriologyCovenantDossiers .linguisticallyAdmissible = 90 := by
  decide

end DDF.Kernel
