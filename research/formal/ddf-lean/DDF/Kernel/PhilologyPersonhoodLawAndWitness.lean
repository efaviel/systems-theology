import DDF.Kernel.PhilologySchema

/-!
# Original-Language Philological Dossiers: Personhood, Law, Safeguarding, and Witness

Twenty-nine primary-language philological dossiers (`PHIL.PLW.001` through `PHIL.PLW.027`)
analyzing Biblical Hebrew, Moabite, Neo-Babylonian Akkadian, Koine and Classical Greek,
Latin, Arabic, French, and English primary texts, institutional backgrounds, and manuscript
transmission across eight linked axes:
1. Human personhood, embodied continuity, and non-fungible dignity (Gen 1:26-28; Gen 2:7).
2. Evidentiary standards, individual culpability, safeguarding boundaries, and accountable
   office (Deut 19:15-21; Deut 24:16; Ezek 18:4,20; Matt 18:15-17; Luke 17:3-4;
   1 Tim 3:1-13; 1 Tim 5:19-21).
3. Conciliar accountability and institutional capture (Acts 15:1-29; 3 John 9-10).
4. Early resurrection transmission, transformed somatic grammar, and historiographical
   copy-independence bounds (1 Cor 15:3-8; 1 Cor 15:44; Luke 1:1-4).
5. Ancient Near Eastern royal epigraphy, Greco-Roman historiographical testimonia,
   early papyrus nomina sacra, and majuscule/bilingual manuscript stemmatics
   (Mesha Stele; Cyrus Cylinder; Josephus Ant. 18.63-64; Tacitus Ann. 15.44;
   P45; P.Egerton 2; Sinaiticus/Vaticanus; Alexandrinus; Bezae).
6. Second-Temple resurrection hope, anti-docetic and anti-Apollinarian incarnational
   fullness, and patristic/conciliar finality witnesses (2 Macc 7; Wis 3; Ignatius
   Smyrn.; Gregory of Nazianzus; 4 Ezra 7; Arnobius; Origen; Gregory of Nyssa;
   Constantinople 553).
7. Classical Greek, Septuagint, patristic, and medieval metaphysics of ground, time,
   epistemic limit, and voluntary agency (Old Greek Exod 3:14; Clement of Alexandria;
   Plato Republic and Timaeus; Aristotle Metaphysics XII; Basil Hexaemeron; John of
   Damascus; Epictetus; Maximus the Confessor; Ibn Sina; Thomas Aquinas).
8. Early modern and contemporary modality, theodicy, personal continuity, and
   non-aggregative moral standing (Molina; Spinoza; Leibniz; Whitehead; Chrysostom;
   Rawls; Parfit; Scanlon).

Every `formalWitnessTheorem` resolves at compile time via Lean 4 EnvAuditor-verified Lean.Name literals
against standalone formal verification modules.
-/

namespace DDF.Kernel

open DDF.Sources

/-- Twenty-nine primary-language philological dossiers covering personhood, jurisprudence,
safeguarding, institutional governance, somatic resurrection, historical testimony,
manuscript stemmatics, patristic finality, and comparative metaphysics and ethics. -/
def philologyPersonhoodLawWitnessDossiers : List PhilologicalDossier :=
  [ { dossierId := "PHIL.PLW.001"
      hingeOrDomain := "Personhood, Equal Dignity, and Anti-Fungibility"
      title := "Image and likeness in Genesis 1:26-28"
      sourceIds :=
        [ "SRC.OT.GEN.1.26-28"
        , "SRC.OT.TH.GEN.9.5-6"
        , "SRC.HISX.LENINGRADENSIS"
        , "SRC.PREM.BEARER_NONFUNGIBLE_FLOOR"
        ]
      language := .hebrew
      originalPhrase :=
        "נַעֲשֶׂה אָדָם בְּצַלְמֵנוּ כִּדְמוּתֵנוּ ... וַיִּבְרָא אֱלֹהִים אֶת־הָאָדָם בְּצַלְמוֹ בְּצֶלֶם אֱלֹהִים בָּרָא אֹתוֹ זָכָר וּנְקֵבָה בָּרָא אֹתָם"
      transliteration :=
        "na'aseh 'adam be-tsalmenu ki-demutenu ... wayyivra' 'elohim 'et-ha-'adam be-tsalmo be-tselem 'elohim bara' 'oto zakhar u-neqevah bara' 'otam"
      morphologicalAndSyntacticAnalysis :=
        "נַעֲשֶׂה is first common plural Qal yiqtol of עשה. The deliberation gives it volitive force, \
        ‘let us make’. With this final-he root the spelling alone does not distinguish a cohortative. \
        Collective אָדָם is followed by plural וְיִרְדּוּ, ‘let them rule’. In v. 27 singular אֹתוֹ \
        gives way to plural אֹתָם with זָכָר וּנְקֵבָה, ‘male and female’. The image thus belongs to \
        humanity across sex and rank. צֶלֶם can denote an image or effigy, and דְּמוּת a likeness. \
        MT juxtaposes בְּצַלְמֵנוּ, ‘in our image’, and כִּדְמוּתֵנוּ, ‘according to our likeness’. Gen 5:3 reverses the \
        order and prepositions in בִּדְמוּתוֹ כְּצַלְמוֹ. The nouns overlap in use. Gen 9:6 gives \
        image-bearing as a reason for accountability for bloodshed."
      secondTempleAndManuscriptEvidence :=
        "The Samaritan Pentateuch has וכדמותנו with waw where MT has כדמותנו. Greek likewise coordinates \
        the two expressions with καί. In 4Q2 fragment 2, lines 1-2, the image and likeness expressions \
        are editorial restorations. Neither 4QGen-g nor 4QGen-h1 supplies these verses. The Tell \
        Fekheriye bilingual statue uses two corresponding terms for a governor's effigy. Royal and cult \
        images offer comparisons alongside the Egyptian Instruction for Merikare, which calls humankind \
        the creator's images. Sirach 17:3 and Wisdom 2:23 also apply the image to humanity."
      readingVerdicts :=
        [ { readingId? := some "R.PHIL.PLW001.R1"
            readingLabel := "Only rulers, elites or one sex bear the divine image"
            status := .linguisticallyRuledOut
            grammaticalReason :=
              "The plural אֹתָם includes male and female within the collective humanity created in the \
              image. The ruling verb and the blessing address them together." }
        , { readingId? := none
            readingLabel := "Universal image-bearing allows losses to individual bearers in an aggregate decision rule"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "The plurals identify who bears the image. Trading one person's loss against gains to \
              others requires an independent rule for comparing outcomes." }
        , { readingId? := none
            readingLabel := "A later theology distinguishes permanent rational image from a further gift of likeness that can be lost"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "The two expressions overlap in Genesis, including when their order is reversed in 5:3. \
              Distinguishing natural capacity from lost grace requires a theological premise beyond the \
              meanings of צֶלֶם and דְּמוּת." }
        , { readingId? := some "R.OT.GEN.1.26-28.SHARED_IMAGE"
            readingLabel := "Universal image and shared human vocation belonging to humankind across sex and status"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Directly sustained by collective אָדָם glossed as זָכָר וּנְקֵבָה and blessed together in v. 28 prior to institutional or social stratification." }
        , { readingId? := some "R.OTTH.GEN.9.5-6.IMAGE"
            readingLabel := "Image of God as juridical ground of personal inviolability and accountability for bloodshed"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Gen 9:6 directly links the causal particle כִּי and בְּצֶלֶם אֱלֹהִים to mandatory accounting for each individual human victim's lifeblood." }
        , { readingId? := some "R.PREM.ALLOC.BEARER_FLOOR"
            readingLabel := "A normative floor protects each bearer independently of aggregate gains"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "The text attributes the image to each bearer. Specifying a minimum for each person's \
              welfare and giving it priority in decisions are additional ethical commitments." }
        ]
      frictionResolutionSummary :=
        "Genesis identifies whom the image includes. The model starts with a population of at least two, \
        a baseline meeting a specified floor, and an included victim. For positive loss depth and total \
        gain it constructs an outcome in which the total rises and the victim falls below that floor. \
        The floor's normative authority requires a further premise."
      formalWitnessTheorem :=
        `DDF.Reality.JusticeRedressAndFinality.aggregate_gain_can_leave_victim_below_floor }

  , { dossierId := "PHIL.PLW.002"
      hingeOrDomain := "Anthropology, Embodiment, and Resurrection Continuity"
      title := "Genesis 2:7: Hebrew Nephesh Chayyah as Living Animated Embodied Person"
      sourceIds :=
        [ "SRC.OT.GEN.2.7"
        , "SRC.HISX.LENINGRADENSIS"
        , "SRC.PREM.PERSONAL_IDENTITY_CONTINUITY"
        ]
      language := .hebrew
      originalPhrase :=
        "וַיִּיצֶר יְהוָה אֱלֹהִים אֶת־הָאָדָם עָפָר מִן־הָאֲדָמָה וַיִּפַּח בְּאַפָּיו נִשְׁמַת חַיִּים וַיְהִי הָאָדָם לְנֶפֶשׁ חַיָּה"
      transliteration :=
        "wayyitser YHWH 'elohim 'et-ha-'adam 'afar min-ha-'adamah wayyippach be-'appaw nishmat chayyim wayhi ha-'adam le-nefesh chayyah"
      morphologicalAndSyntacticAnalysis :=
        "וַיִּיצֶר and וַיִּפַּח are Qal narrative forms. God forms the human from עָפָר מִן־הָאֲדָמָה, \
        dust from the ground, and breathes נִשְׁמַת חַיִּים into the human's nostrils. וַיְהִי הָאָדָם לְנֶפֶשׁ חַיָּה \
        uses היה with resultative לְ to say what the human became, a living being. Genesis also uses \
        living-creature language of animals in 1:20,24,30 and 2:19. In 1:21 נֶפֶשׁ הַחַיָּה carries \
        the article on the adjective. In corpse contexts Num 6:6 has singular נֶפֶשׁ מֵת and Lev 21:11 \
        plural נַפְשֹׁת מֵת. \
        Each occurrence takes its sense from its own construction."
      secondTempleAndManuscriptEvidence :=
        "MT and the Samaritan Pentateuch attest the result clause. 4Q2 lacks Gen 2:7. Fragment 3 of 4Q7 \
        preserves part of the opening verb, and the concluding phrase is lost. The LXX and 1 Cor 15:45 \
        share εἰς ψυχὴν ζῶσαν. Paul adds ὁ πρῶτος and Ἀδάμ to the description of the human. Gen 35:18 \
        speaks of the departure of נֶפֶשׁ and Wis 3:1 of the righteous souls in God's hand. Ezek 37 is \
        an exilic vision whose own interpretation identifies the bones with the whole house of Israel. \
        Dan 12:2 and 2 Macc 7 supply distinct resurrection parallels."
      readingVerdicts :=
        [ { readingId? := some "R.PHIL.PLW002.R1"
            readingLabel := "The result clause says that the human received an immortal soul"
            status := .linguisticallyRuledOut
            grammaticalReason :=
              "The human is the subject of ‘became’, and לְ introduces the resulting state. Translating \
              this as ‘received an immortal soul’ changes the predicate to receipt of an object and adds \
              immortality." }
        , { readingId? := none
            readingLabel := "The embodied creature also has an independently surviving soul"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "Gen 2:7 describes animation. The departure of נֶפֶשׁ in Gen 35:18 and the souls in Wis \
              3:1 give grounds for comparison. A metaphysical account of postmortem separability needs \
              further premises." }
        , { readingId? := none
            readingLabel := "Eliminative materialism reducing human personhood to fungible inert dust replicable by an arbitrary qualitative copy"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "The narrative describes the shaping of dust and the animation of this creature. It \
              supplies no criterion for identifying a living person with a later qualitative duplicate." }
        , { readingId? := some "R.OT.GEN.2.7.LIVING_BEING"
            readingLabel := "Unified embodied living person constituted by formed dust and given breath"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Directly reproduces the Hebrew syntax of היה לְנֶפֶשׁ חַיָּה and the lexical distribution of נֶפֶשׁ across Genesis 1-2." }
        , { readingId? := some "R.PREM.ONT.NUMERICAL_CONTINUITY"
            readingLabel := "Renewal preserves the numerical identity of the same bearer through death"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "The result clause describes becoming alive. Identifying that bearer across death and \
              renewal requires a continuity criterion beyond the Hebrew predicate." }
        ]
      frictionResolutionSummary :=
        "The formation narrative describes an embodied living creature. In the formal result, a \
        warranted passage from an earthly bearer to a renewed bearer is the hypothesis from which \
        same-bearer identity and a step across the temporal gap follow."
      formalWitnessTheorem :=
        `DDF.Theology.NewCreationResurrectionAndContinuity.Passage.embodied_return_across_gap }

  , { dossierId := "PHIL.PLW.003"
      hingeOrDomain := "Evidentiary Standards, Safeguarding, and Single-Report Protection"
      title := "Establishing a charge in Deuteronomy 19:15-21 and the field case in 22:25-27"
      sourceIds :=
        [ "SRC.OT.DEUT.19.15-21"
        , "SRC.OT.TH.EXOD.23.1-9"
        , "SRC.PREM.STRENGTHENED_SAFEGUARDING"
        ]
      language := .hebrew
      originalPhrase :=
        "לֹא־יָקוּם עֵד אֶחָד בְּאִישׁ לְכָל־עָוֹן וּלְכָל־חַטָּאת ... עַל־פִּי שְׁנֵי עֵדִים אוֹ עַל־פִּי שְׁלֹשָׁה־עֵדִים יָקוּם דָּבָר"
      transliteration :=
        "lo'-yaqum 'ed 'echad be-'ish le-khol-'awon u-le-khol-chatta't ... 'al-pi sheney 'edim 'o 'al-pi sheloshah-'edim yaqum davar"
      morphologicalAndSyntacticAnalysis :=
        "In the bound Deut 19:15-21, יָקוּם דָּבָר concerns establishing a charge on the word of two or \
        three witnesses. One witness cannot establish the offense. In the dispute involving an adverse \
        witness, וְדָרְשׁוּ הַשֹּׁפְטִים הֵיטֵב directs the judges to inquire. The Hiphil infinitive \
        absolute הֵיטֵב specifies the diligence of the inquiry. The separate \
        field case in Deut 22:25-27 stipulates an assault and exempts the woman from punishment. אֵין מוֹשִׁיעַ \
        means ‘no rescuer’, using a Hiphil participle of ישׁע. The number of observers or reporters and \
        the evidence available at trial remain unspecified."
      secondTempleAndManuscriptEvidence :=
        "The Greek rendering of Deut 19:15 retains two or three witnesses. The Temple Scroll (11QTa \
        61:6-12) reworks the statute. CD 9:16-23 discusses keeping individual reports of offenses, and \
        Josephus, Antiquities 4.219, discusses witnesses. These are ancient legal comparanda. Mishnah \
        Makkot 1:7-9 and Sanhedrin 4:1-5 belong to later rabbinic reception in a compilation redacted \
        around 200 CE. Exod 23:1-9 also bears on false testimony and partiality."
      readingVerdicts :=
        [ { readingId? := some "R.OT.DEUT.19.15-21.EMERGENCY_VETO"
            readingLabel := "The judicial corroboration requirement also governs interim protection"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "Deut 19:15 addresses establishment of a punishable charge. The field case gives the \
              woman's innocence and the absence of a rescuer. Applying a witness threshold to emergency \
              action requires an additional policy premise." }
        , { readingId? := some "R.OT.DEUT.19.15-21.CORROBORATION"
            readingLabel := "One person's testimony cannot establish the punishable charge"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "עַל־פִּי שְׁנֵי עֵדִים introduces the required multiplicity of witnesses. A statistical \
              independence assumption or a specific method for testing corroboration would go beyond \
              that requirement." }
        , { readingId? := some "R.OT.DEUT.19.15-21.INQUIRY"
            readingLabel := "Judges must inquire diligently in the dispute over an adverse witness"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "In Deut 19:16-18 the parties appear before the judges, who are directed to investigate \
              the contested testimony before imposing the prescribed sanction." }
        ]
      frictionResolutionSummary :=
        "Deuteronomy 19:15-21 restricts a single witness from establishing a punishable judicial \
        verdict while mandating diligent judicial inquiry (הֵיטֵב), and Deuteronomy 22:25-27 \
        exempts an assaulted woman where no rescuer is present. Stage 1 Hebrew syntax leaves an \
        interim protective response to a single report compatible with the judicial corroboration \
        rule, while any quantitative decision-theoretic posterior or cohort cutoff belongs to Stage 2."
      formalWitnessTheorem :=
        `DDF.LawAndEthics.BurdenOfProofAndEvidentiaryStandards.ReportModel.single_report_triggers_protection }

  , { dossierId := "PHIL.PLW.004"
      hingeOrDomain := "Individual Culpability, Bearer-Specific Justice, and Anti-Scapegoating"
      title := "Deuteronomy 24:16 and Ezekiel 18:4,20: Non-Transferable Personal Liability Against Collective Scapegoating"
      sourceIds :=
        [ "SRC.OT.DEUT.24.16"
        , "SRC.OT.EZEK.18.4-20"
        , "SRC.HISX.LENINGRADENSIS"
        ]
      language := .hebrew
      originalPhrase :=
        "לֹא־יוּמְתוּ אָבוֹת עַל־בָּנִים וּבָנִים לֹא־יוּמְתוּ עַל־אָבוֹת אִישׁ בְּחֶטְאוֹ יוּמָתוּ / הַנֶּפֶשׁ הַחֹטֵאת הִיא תָמוּת"
      transliteration :=
        "lo'-yumetu 'avot 'al-banim u-vanim lo'-yumetu 'al-'avot 'ish be-chet'o yumatu / ha-nefesh ha-chote't hi' tamut"
      morphologicalAndSyntacticAnalysis :=
        "Deuteronomy 24:16 deploys the Hophal imperfect passive לֹא־יוּמְתוּ ('shall not be executed by a court') in tight chiastic symmetry (אָבוֹת עַל־בָּנִים ... וּבָנִים ... עַל־אָבוֹת), where the preposition עַל carries substitutionary/vicarious force ('on account of / in place of'). The concluding statutory principle, אִישׁ בְּחֶטְאוֹ יוּמָתוּ, pairs distributive singular אִישׁ ('each individual') with causal beth plus 3ms suffix בְּחֶטְאוֹ ('for his own sin') and pausal plural verb יוּמָתוּ (constructio ad sensum generalizing to all capital sentences). Ezekiel 18:4 and 18:20 extend the same principle from human courts to divine moral accounting: הַנֶּפֶשׁ הַחֹטֵאת הִיא תָמוּת places the independent 3fs pronoun הִיא in emphatic resumptive focus ('the very person who sins, that person alone shall die'), reinforced by v. 20b בֵּן לֹא־יִשָּׂא בַּעֲוֹן הָאָב ('a son shall not bear the penal culpability of the father'), where נָשָׂא בַּעֲוֹן is the technical priestly-forensic idiom for bearing judicial liability. The grammar explicitly separates personal culpability from kinship status."
      secondTempleAndManuscriptEvidence :=
        "Hammurabi §§116, 210 and 230 give instances of executing a culprit's child for another's act. \
        Middle Assyrian Laws A §55 prescribes sexual retaliation against the assailant's wife. Relevant \
        Hebrew fragments of Deut 24:16 include 4Q34 and 1Q5. In 2 Kings 14:6 Amaziah spares the \
        children, applying the law with כִּי אִם and a singular final verb (qere יוּמָת, ketiv ימות). \
        The parallel in 2 Chr 25:4 uses כִּי and Qal plural יָמוּתוּ in place of the statute's Hophal \
        plural. In the later witness tradition, Onqelos supplies על פום, ‘on the testimony of’. Mishnah \
        Sanhedrin 3:4 lists disqualified relatives, and b. Sanhedrin 27b explicitly derives the witness \
        rule from Deut 24:16."
      readingVerdicts :=
        [ { readingId? := some "R.PHIL.PLW004.R1"
            readingLabel := "Collective or hereditary penal culpability justifying kin execution, blood-line scapegoating, or assigning another actor's guilt to an innocent bearer"
            status := .linguisticallyRuledOut
            grammaticalReason :=
              "The chiastic Hophal ban לֹא־יוּמְתוּ ... עַל, distributive אִישׁ בְּחֶטְאוֹ, emphatic resumptive הִיא in Ezek 18:4,20, and forensic לֹא־יִשָּׂא בַּעֲוֹן explicitly rule out transferring judicial culpability to anyone other than the offending subject." }
        , { readingId? := none
            readingLabel := "Causal-isolation reading denying that one generation's wrongdoing can inflict downstream material or relational harm on descendants"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "Ezek 18:14-17 distinguishes penal culpability (which never transfers) from empirical observation and social aftermath (the righteous son sees all his father's sins and refuses them); non-transferable guilt does not erase downstream injury requiring care and redress." }
        , { readingId? := some "R.OT.DEUT.24.16.PERSONAL_LIABILITY"
            readingLabel := "Strict statutory ban on kin substitution in capital and judicial liability"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Directly follows the Hophal court-execution syntax of Deut 24:16 and its historical application in 2 Kings 14:6." }
        , { readingId? := some "R.OT.EZEK.18.4-20.ACTOR_ACCOUNTABILITY"
            readingLabel := "Bearer-specific moral accountability accruing solely from the subject's own culpable acts"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Ezek 18:4,20 resumes the sinning person with הִיא, and the successive generations in vv. \
              5-20 are assessed for their own conduct." }
        ]
      frictionResolutionSummary :=
        "Deuteronomy bars parent-child substitution in capital punishment, and Ezekiel assigns guilt \
        according to the actor's conduct. In the model a positive liability increment requires the \
        excluded state and a current, culpable act of positive gravity authored by the subject."
      formalWitnessTheorem :=
        `DDF.Reality.JusticeRedressAndFinality.positive_increment_iff }

  , { dossierId := "PHIL.PLW.005"
      hingeOrDomain := "Fraternal reproof and safeguarding"
      title := "Private reproof and the two readings of Matthew 18:15-17"
      sourceIds :=
        [ "SRC.NT.MATT.18.15-17"
        , "SRC.NT.MATT.18.6-10"
        , "SRC.HIS.SINAITICUS.VATICANUS"
        , "SRC.HISX.BEZAE"
        , "SRC.EMP.RESTORATIVE.SHERMAN"
        ]
      language := .greek
      originalPhrase :=
        "Ἐὰν δὲ ἁμαρτήσῃ [εἰς σὲ] ὁ ἀδελφός σου, ὕπαγε ἔλεγξον αὐτὸν μεταξὺ σοῦ καὶ αὐτοῦ μόνου· ἐάν σου ἀκούσῃ, ἐκέρδησας τὸν ἀδελφόν σου"
      transliteration :=
        "Ean de hamartese [eis se] ho adelphos sou, hypage elengxon auton metaxy sou kai autou monou; ean sou akouse, ekerdesas ton adelphon sou"
      morphologicalAndSyntacticAnalysis :=
        "The conditional ἐὰν … ἁμαρτήσῃ introduces wrongdoing by ‘your brother’. Both forms of Matt \
        18:15 retain the singular imperatives ὕπαγε and ἔλεγξον and the private setting μεταξὺ σοῦ καὶ αὐτοῦ μόνου. \
        If the other listens, the brother is gained. Failure to listen leads to witnesses and then the \
        assembly. NA28 brackets εἰς σέ. D and W include ‘against you’, identifying the addressee as the \
        injured party. א and B omit it, allowing another disciple to initiate reproof. The sequence in \
        both forms leaves external reporting, the parties' relative power and the safety of a meeting \
        unspecified."
      secondTempleAndManuscriptEvidence :=
        "Lev 19:17 LXX also commands reproof of a neighbor. In 1QS 5:24-6:1, reproof precedes bringing \
        the matter to the Many. That community rule supplies a procedural parallel without specifying a \
        general safety exception. The bound Bezae profile samples Luke 6:4. Evidence for εἰς σέ comes \
        from D at Matt 18:15 itself. Matt 18:6-10 warns against causing little ones who believe to \
        stumble and against despising them. Sherman and Strang's restorative-justice research concerns \
        the conditions of contemporary practice."
      readingVerdicts :=
        [ { readingId? := some "R.GA.MATT18.15.UNIVERSAL_CONFRONTATION_MISREADING"
            readingLabel := "Private confrontation must precede any external report of the offense"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "Both forms direct the addressee to reprove the other privately. Making that step a \
              prerequisite for external reporting, including in a case of coercion or violence, extends \
              the rule beyond its stated sequence." }
        , { readingId? := some "R.GA.MATT18.15.PRIVATE_DISPUTE_SCOPE_NOT_ABUSE_MEDIATION"
            readingLabel := "The private step applies only where a separate determination of safety permits it"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "In the longer text εἰς σέ identifies the person wronged. Neither that phrase nor ἀδελφός \
              supplies an assessment of safety, power or the kind of offense." }
        , { readingId? := some "R.GA.MATT18.15.COMMUNAL_CORRECTION"
            readingLabel := "On the shorter reading a fellow disciple can initiate reproof without being the injured party"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Omitting εἰς σέ leaves the addressee's relation to the wrong open. The singular private \
              instruction remains in place. A decision to bypass contact requires separate grounds." }
        , { readingId? := some "R.GA.MATT18.6.CHILD_AND_VULNERABLE_PROTECTION"
            readingLabel := "The discourse warns against causing believing little ones to stumble or treating them with contempt"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Matt 18:6-10 grounds concern for these little ones in the warning and prohibition. A \
              particular reporting deadline or contact procedure requires an additional premise." }
        , { readingId? := some "R.EMP.RESTORATIVE.ABUSE_MEDIATION_CONTRAINDICATION"
            readingLabel := "A hazard screen provides independent grounds to avoid a meeting"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "The empirical evidence and the identified hazard supply the grounds for this application. \
              The Greek imperative itself provides no test for coercion or exposure." }
        ]
      frictionResolutionSummary :=
        "The textual variant affects who may initiate reproof. The formal comparison assumes an ongoing \
        hazard at the specified venue. Under that hypothesis compulsory attendance increases exposure \
        relative to protected distance and a meeting route intersects the dangerous routes."
      formalWitnessTheorem :=
        `DDF.LawAndEthics.RestorativeVsRetributiveJurisprudence.mandatory_meeting_violates_safety }

  , { dossierId := "PHIL.PLW.006"
      hingeOrDomain := "Forgiveness vs. Trust Restoration, Access Boundaries, and Fitness for Office"
      title := "Luke 17:3-4 vs. 1 Timothy 3:1-13: Koine Lexical Separation of Personal Release (aphiemi) from Fitness Testing (dokimazo)"
      sourceIds :=
        [ "SRC.NT.LUKE.17.1-4"
        , "SRC.NT.PAUL.1TIM.3.1-13"
        , "SRC.PREM.STRENGTHENED_SAFEGUARDING"
        ]
      language := .greek
      originalPhrase :=
        "προσέχετε ἑαυτοῖς. ἐὰν ἁμάρτῃ ὁ ἀδελφός σου ἐπιτίμησον αὐτῷ, καὶ ἐὰν μετανοήσῃ ἄφες αὐτῷ ... δεῖ οὖν τὸν ἐπίσκοπον ἀνεπίλημπτον εἶναι ... μὴ πλήκτην ... καὶ οὗτοι δὲ δοκιμαζέσθωσαν πρῶτον"
      transliteration :=
        "prosechete heautois. ean hamarte ho adelphos sou epitimeson auto, kai ean metanoese aphes auto ... dei oun ton episkopon anepilempton einai ... me plekten ... kai houtoi de dokimazesthosan proton"
      morphologicalAndSyntacticAnalysis :=
        "In Luke 17:3-4 the imperatives ἐπιτίμησον, ‘rebuke’, and ἄφες αὐτῷ, ‘forgive him’, address the \
        offense and the repentant brother. The command to forgive recurs even after repeated offenses. \
        Its complement and repentance setting give ἀφίημι its local sense. In Mark 5:37 the same verb \
        with an infinitive means ‘allow’ someone to accompany Jesus. In 1 Tim 3:2-7 δεῖ … εἶναι \
        introduces the overseer's qualifications, including ἀνεπίλημπτον, ‘above reproach’, μὴ πλήκτην, \
        ‘no striker’, and good testimony from outsiders. In 3:10 οὗτοι resumes the deacons introduced in \
        3:8. The present passive imperative δοκιμαζέσθωσαν with πρῶτον directs that they be tested \
        before serving."
      secondTempleAndManuscriptEvidence :=
        "C is lacunose in the opening qualifications and cannot witness the sequence continuously. In 1 \
        Tim 3:8 א omits σεμνούς, which A includes. In later reception, 1 Clem 44:3 calls those appointed \
        κατασταθέντας. The testing terms are δεδοκιμασμένοι in 44:2 and δοκιμάσαντες in 42:4. These \
        passages distinguish appointment and testing."
      readingVerdicts :=
        [ { readingId? := some "R.GA.LUKE17.3-4.UNCONDITIONAL_TRUST_RESTORATION_MISREADING"
            readingLabel := "Personal forgiveness in Luke 17:3-4 lexically certifies fitness for office or grants unsupervised access"
            status := .linguisticallyRuledOut
            grammaticalReason :=
              "Here ἄφες αὐτῷ commands forgiveness when the brother repents, including on repeated \
              occasions. The imperative has no complement granting a privilege or certifying fitness. \
              Such a grant would be a further act." }
        , { readingId? := some "R.GA.LUKE17.3-4.FORGIVENESS_DISTINCT_FROM_UNSAFE_ACCESS"
            readingLabel := "Forgiving this offense and restoring trust or access are distinct acts"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Luke directs the hearer to rebuke and then forgive the repentant brother. A decision \
              about privileges can be made separately. The criteria for clearance have to come from \
              elsewhere." }
        , { readingId? := some "R.PAUL.1TIM.3.1-13.ONGOING_FITNESS"
            readingLabel := "Nonviolence, irreproachability and a good reputation with outsiders qualify an overseer"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "First Timothy 3:2-7 explicitly requires these characteristics of the overseer. Good \
              standing with outsiders is a distinct requirement in v. 7." }
        , { readingId? := some "R.PAUL.1TIM.3.1-13.APPOINTMENT_TEST"
            readingLabel := "Deacons are to be tested before they serve"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "In v. 10 οὗτοι refers back to deacons, and πρῶτον orders the testing before service. The \
              overseer's qualifications are stated separately in vv. 2-7." }
        ]
      frictionResolutionSummary :=
        "Luke's command to forgive and the Pastoral qualifications address different acts. For a policy \
        satisfying StrengthenedSuite, the formal theorem equates granted privileges with the supplied \
        clearance set for either value of forgiveness. The policy supplies the clearance conditions."
      formalWitnessTheorem :=
        `DDF.Meta.SafeguardingFormalVerificationSuite.StrengthenedSuite.grant_eq_cleared }

  , { dossierId := "PHIL.PLW.007"
      hingeOrDomain := "Institutional Accountability, Impartial Hearing, and Anti-Shielding of Leaders"
      title := "1 Timothy 5:19-21: Judicial Admission (paradechomai) and the Anti-Partiality Mandate (choris prokrimatos)"
      sourceIds :=
        [ "SRC.NT.1TIM.5.19-21"
        , "SRC.OT.DEUT.19.15-21"
        , "SRC.EMP.SAFEGUARDING.IICSA"
        ]
      language := .greek
      originalPhrase :=
        "Κατὰ πρεσβυτέρου κατηγορίαν μὴ παραδέχου, ἐκτὸς εἰ μὴ ἐπὶ δύο ἢ τριῶν μαρτύρων. τοὺς ἁμαρτάνοντας ἐνώπιον πάντων ἔλεγχε ... ἵνα ταῦτα φυλάξῃς χωρὶς προκρίματος, μηδὲν ποιῶν κατὰ πρόσκλισιν"
      transliteration :=
        "Kata presbyterou kategorian me paradechou, ektos ei me epi dyo e trion martyron. tous hamartanontas enopion panton elengche ... hina tauta phylaxes choris prokrimatos, meden poion kata prosklisin"
      morphologicalAndSyntacticAnalysis :=
        "Κατηγορίαν, ‘an accusation’, is the object of μὴ παραδέχου, a present middle imperative. The \
        addressee may decline to receive or entertain an accusation against an elder except on two or \
        three witnesses. The echo of Deut 19:15 gives an evidentiary condition. No clause fixes a \
        procedural boundary between intake, investigation and sentencing. In v. 20 τοὺς ἁμαρτάνοντας is \
        a present active participle, ‘those sinning’. Aspect alone leaves their office, the stage of \
        adjudication and persistence after a finding open. Ἐνώπιον πάντων requires rebuke ‘before all’. \
        The extent of that audience is debated. The charge in v. 21 concerns prejudgment (χωρὶς προκρίματος) \
        and partial action."
      secondTempleAndManuscriptEvidence :=
        "At 1 Tim 5:20 א reads τοὺς ἁμαρτάνοντας and A reads τοὺς δὲ ἁμαρτάνοντας. At 5:21 the critical text and \
        א have πρόσκλισιν with iota. A and the Robinson-Pierpont Byzantine edition have πρόσκλησιν with \
        eta. The two spellings sound alike in later Greek. The prepositional phrase about prejudgment \
        and the participial instruction about partial action are related injunctions. Orthography alone \
        establishes no different procedure. CD 9:16-22 supplies a comparison for recording individual \
        reports."
      readingVerdicts :=
        [ { readingId? := none
            readingLabel := "An ecclesial decision-maker may decline to entertain an uncorroborated accusation against an elder"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Κατηγορίαν μὴ παραδέχου and the exception for two or three witnesses can govern reception \
              of an ecclesial accusation before any decision on censure." }
        , { readingId? := none
            readingLabel := "The witness condition bars preliminary intake, investigation or civil reporting"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "The object is an accusation against an elder. Extending the condition to recording \
              information, fact-finding or notifying civil authorities requires separate procedural \
              premises." }
        , { readingId? := some "R.ER.1TIM5.CORROBORATED_PUBLIC_ACCOUNTABILITY"
            readingLabel := "The instructions combine a witness condition, rebuke before all and impartiality"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "The three directions occur in vv. 19-21. The participle ‘those sinning’ and the phrase \
              ‘before all’ leave the precise disciplinary stage and audience open." }
        , { readingId? := some "R.ER.1TIM5.GATEKEEPING_MISUSE_WARNING"
            readingLabel := "The demand for impartiality applies to modern handling of complaints against leaders"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "The oath forbids prejudgment and partial action. Deciding how a particular intake or \
              review practice favors insiders requires evidence about that practice." }
        , { readingId? := some "R.EMP.IICSA.EXTERNAL_MANDATORY_REPORTING"
            readingLabel := "Institutional evidence supports a requirement for external reporting"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "IICSA documents recurrent failures and recommends external reporting. This is empirical \
              and policy evidence. The wording of the letter supplies neither a civil reporting \
              procedure nor a universal prediction of internal failure." }
        ]
      frictionResolutionSummary :=
        "The witness condition governs an accusation, and the following instructions require rebuke and \
        impartiality. The formal comparison assumes an implicated reviewer who copies the original \
        ruling pointwise, measurable error events and an independent alternative. Under those \
        assumptions the copied ruling reproduces the original errors."
      formalWitnessTheorem :=
        `DDF.LawAndEthics.DueProcessFairHearingAndRecusal.conflicted_review_comparison }

  , { dossierId := "PHIL.PLW.008"
      hingeOrDomain := "Conciliar Accountability, Public Deliberation, and Institutional Capture"
      title := "Deliberation in Acts 15:1-29 and obstruction in 3 John 9-10"
      sourceIds :=
        [ "SRC.NT.ACTS.15.1-29"
        , "SRC.NT.CR.3JOHN.9-11"
        , "SRC.HISX.BEZAE"
        ]
      language := .greek
      originalPhrase :=
        "ἔδοξεν γὰρ τῷ πνεύματι τῷ ἁγίῳ καὶ ἡμῖν ... ἀλλ᾽ ὁ φιλοπρωτεύων αὐτῶν Διοτρέφης οὐκ ἐπιδέχεται ἡμᾶς ... λόγοις πονηροῖς φλυαρῶν ἡμᾶς ... καὶ ἐκ τῆς ἐκκλησίας ἐκβάλλει"
      transliteration :=
        "edoxen gar to pneumati to hagio kai hemin ... all' ho philoproteuon auton Diotrephes ouk epidechetai hemas ... logois ponerois phlyaron hemas ... kai ek tes ekklesias ekballei"
      morphologicalAndSyntacticAnalysis :=
        "Acts 15:22,25,28 uses ἔδοξεν, aorist of δοκέω, in a form familiar from civic decrees. The \
        account describes debate, testimony, James's appeal to Scripture and a written decision. The \
        apostles and elders with the whole assembly select the emissaries in v. 22. In 3 John 9-10 \
        φιλοπρωτεύων describes Diotrephes as loving first place. The writer accuses him of refusing \
        reception, talking maliciously, hindering those who wish to receive the brothers and expelling \
        people from the assembly. The writer promises to recall his deeds. No episcopal title is given."
      secondTempleAndManuscriptEvidence :=
        "In Acts 15:23 א, A and B name οἱ ἀπόστολοι καὶ οἱ πρεσβύτεροι ἀδελφοί, with ‘brothers’ in \
        apposition. The Byzantine καὶ οἱ ἀδελφοί adds a third group of senders. In 15:20 P45 gives three \
        prohibitions concerning idol pollution, strangled meat and blood. It omits πορνεία and does \
        not preserve 15:29. D omits strangled meat and adds the negative Golden Rule. The bound Bezae \
        profile samples Luke 6:4. D attests its own list at Acts 15:20,29. In 3 John, P74 preserves parts of vv. 6 and \
        12 and lacks vv. 9-10. At v. 9 א and A read ἔγραψά τι, B has second-person ἔγραψας τι, and C \
        lacks τι. The indictment of the conduct in v. 10 survives those variants."
      readingVerdicts :=
        [ { readingId? := some "R.PHIL.PLW008.R1"
            readingLabel := "The writer approves the described slander, obstruction and expulsion"
            status := .linguisticallyRuledOut
            grammaticalReason :=
              "The writer calls the words malicious, promises to recall Diotrephes's deeds and warns \
              the recipient in v. 11 against imitating evil. Approval reverses that evaluation." }
        , { readingId? := none
            readingLabel := "The local congregation is constitutionally autonomous"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "Third John gives no constitutional definition of local office. The deliberative \
              settlement of one controversy in Acts cannot by itself establish a general rule of local \
              autonomy or dependence." }
        , { readingId? := some "R.GA.ACTS15.CONCILIAR_ACCOUNTABILITY"
            readingLabel := "The council supplies a precedent for deliberation, a written decision and delegated messengers"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "The assembly helps select the envoys. The two sender formulas differ over whether the \
              brothers are separately named as senders. The text supplies no requirement for independent \
              auditors or for that constitution in every assembly." }
        , { readingId? := some "R.GA.ACTS15.APOSTOLIC_DECREE_SCOPE"
            readingLabel := "Historically situated apostolic settlement addressing Gentile table-fellowship stipulations"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Acts 15:23 names the regional Gentile addressees. The settlement specifies practices for \
              them, with manuscript variation in the stipulations." }
        , { readingId? := some "R.CR.3JOHN.INSTITUTIONAL_CAPTURE_DIAGNOSIS"
            readingLabel := "The writer diagnoses obstruction through refusal of hospitality, slander and expulsion"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Third John describes and condemns those acts. Identifying a formal control over every \
              route of review requires independent evidence about the institution." }
        , { readingId? := some "R.CR.3JOHN.JURISDICTIONAL_LOCAL_VS_ITINERANT"
            readingLabel := "Jurisdictional friction between emerging local leadership and itinerant emissaries"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "Disagreement over authority can coexist with the writer's moral condemnation. Identifying \
              a particular stage of episcopal development or the powers held by either party requires \
              historical reconstruction." }
        ]
      frictionResolutionSummary :=
        "Acts recounts a corporate decision, and the Elder condemns the treatment of those who offer or \
        seek hospitality. The institutional theorem entails self-policing and loss of independent \
        accountability when one of its defined conditions of budget control, evidence control or a \
        retaliation channel holds."
      formalWitnessTheorem :=
        `DDF.Reality.InstitutionsPowerAndAccountability.EntrustedInstitution.control_collapses_accountability }

  , { dossierId := "PHIL.PLW.009"
      hingeOrDomain := "Early Resurrection Tradition, Oral Transmission Dating, and Lexical Scope of ophthe"
      title := "Reception, transmission and appearance in 1 Corinthians 15:3-8"
      sourceIds :=
        [ "SRC.NT.1COR.15.3-8"
        , "SRC.HIS.CREED.1COR15"
        , "SRC.NT.LUKE.24.36-43"
        , "SRC.HIS.P46"
        ]
      language := .greek
      originalPhrase :=
        "παρέδωκα γὰρ ὑμῖν ἐν πρώτοις, ὃ καὶ παρέλαβον, ὅτι Χριστὸς ἀπέθανεν ὑπὲρ τῶν ἁμαρτιῶν ἡμῶν κατὰ τὰς γραφὰς καὶ ὅτι ἐτάφη καὶ ὅτι ἐγήγερται τῇ ἡμέρᾳ τῇ τρίτῃ κατὰ τὰς γραφὰς καὶ ὅτι ὤφθη Κηφᾷ, εἶτα τοῖς δώδεκα"
      transliteration :=
        "paredoka gar hymin en protois, ho kai parelabon, hoti Christos apethanen hyper ton hamartion hemon kata tas graphas kai hoti etaphe kai hoti egegertai te hemera te trite kata tas graphas kai hoti ophthe Kepha, eita tois dodeka"
      morphologicalAndSyntacticAnalysis :=
        "The aorists παρέλαβον and παρέδωκα place Paul's reception of material before his delivery of it \
        to the Corinthians. The repeated ὅτι clauses recount death, burial, raising and appearance. The \
        perfect passive ἐγήγερται presents Christ as raised, with the result continuing. The naming of \
        Cephas and the plural ‘sins’ do not localize the material. Paul uses Cephas elsewhere and plural \
        ἁμαρτιῶν in Gal 1:4. Gal 1:18-19 dates a visit to Cephas and mentions James without identifying \
        a formula received there. The boundaries of inherited material across vv. 3-8 are disputed. The \
        aorist passive ὤφθη with a dative reports an appearance. Gen 12:7 and Exod 3:2 LXX use it for \
        Niphal forms of ראה. Acts 7:26 is a New Testament Greek comparison. The verb specifies neither \
        touch nor a psychological cause, including when Paul applies it to himself in v. 8."
      secondTempleAndManuscriptEvidence :=
        "The letter attests the proclamation by the mid-50s CE. Avot 1:1 supplies a later rabbinic \
        analogy of receiving and handing on, with no date for Paul's reception. At 1 Cor 15:5 P46, א, A \
        and B read δώδεκα. D* has ἕνδεκα, ‘eleven’, and a corrector restores δώδεκα. The surviving P46 \
        corpus contains nine letters including Hebrews. The Phil 2:6-7 excerpt in its historical profile \
        is on f. 87v. In 1 Cor 15:6 Paul says most of the group are still alive. The letter gives one \
        writer's report about the group."
      readingVerdicts :=
        [ { readingId? := some "R.PHIL.PLW009.R1"
            readingLabel := "The resurrection proclamation attested in Paul's letter first arose after 70 CE"
            status := .linguisticallyRuledOut
            grammaticalReason :=
              "The letter already transmits the core in the mid-50s and presents the material as \
              received before delivery to Corinth. A first invention after 70 CE is chronologically \
              incompatible with that attestation." }
        , { readingId? := some "R.PHIL.PLW009.R2"
            readingLabel := "Lexical overclaim asserting that the bare verb ophthe by itself proves tactile physical contact"
            status := .linguisticallyRuledOut
            grammaticalReason :=
              "Ὤφθη with a dative identifies someone to whom an appearance occurred. A claim about \
              physical contact draws on additional language, such as the invitation to touch in Luke \
              24:39." }
        , { readingId? := some "R.ER.1COR15.EARLY_EYEWITNESS_TRADITION"
            readingLabel := "Paul received the material in the earliest Palestinian community within years of the crucifixion, and it names former skeptics"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "The letter names recipients and gives the order of transmission. A precise date, a city \
              such as Jerusalem or Damascus, and James's prior skepticism require independent historical \
              evidence." }
        , { readingId? := some "R.HIS.CREED15.BODILY_RESURRECTION"
            readingLabel := "The bodily resurrection proclamation originated in the earliest Jerusalem community"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "The burial and raising sequence supports a bodily reading, developed further in 15:35-54. \
              Locating its origin in the earliest Jerusalem community requires separate evidence." }
        , { readingId? := some "R.GA.LUKE24.39.BODILY_CONTINUITY"
            readingLabel := "Cross-textual bodily continuity disambiguation distinguishing the risen Jesus from a disembodied spirit"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Luke 24:39 (ψηλαφήσατέ με καὶ ἴδετε, ὅτι πνεῦμα σάρκα καὶ ὀστέα οὐκ ἔχει) provides the somatic specificity that bare ὤφθη in 1 Cor 15:5-8 leaves lexically open." }
        , { readingId? := some "R.ER.1COR15.VISIONARY_APPEARANCE_MODEL"
            readingLabel := "Visionary-apparition reading grouping earlier appearances with Paul's Damascus revelation"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "Lexically compatible with bare ὤφθη and its reuse in v. 8, yet constrained by the burial-to-rising sequence (ἐτάφη ... ἐγήγερται) and Paul's somatic resurrection argument in 1 Cor 15:35-54." }
        , { readingId? := some "R.HIS.CREED15.BEREAVEMENT_VISION"
            readingLabel := "Subjective bereavement or revelatory vision hypothesis"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "An appearance is compatible with different modes of perception. A bereavement or \
              revelatory mechanism requires historical evidence about the recipients. Their psychology \
              is absent from the verb." }
        ]
      frictionResolutionSummary :=
        "The letter dates the attested core, while the modality of the appearances draws on more than \
        ὤφθη. The formal result compares reporting protocols. For a positive group size and a response \
        probability between one half and one, the modeled literary report carries one factor. \
        Independent interviews carry a larger factor when there is more than one interview."
      formalWitnessTheorem :=
        `DDF.History.HistoricalInferenceAndBayesianTestimony.group_claim_vs_interviews }

  , { dossierId := "PHIL.PLW.010"
      hingeOrDomain := "Resurrection, embodiment and continuity"
      title := "What qualifies the body in 1 Corinthians 15:44?"
      sourceIds :=
        [ "SRC.NT.1COR.15.35-54"
        , "SRC.OT.GEN.2.7"
        , "SRC.HIS.P46"
        , "SRC.PREM.PERSONAL_IDENTITY_CONTINUITY"
        ]
      language := .greek
      originalPhrase :=
        "σπείρεται σῶμα ψυχικόν, ἐγείρεται σῶμα πνευματικόν. εἰ ἔστιν σῶμα ψυχικόν, ἔστιν καὶ πνευματικόν"
      transliteration :=
        "speiretai soma psychikon, egeiretai soma pneumatikon. ei estin soma psychikon, estin kai pneumatikon"
      morphologicalAndSyntacticAnalysis :=
        "Paul pairs σῶμα ψυχικόν and σῶμα πνευματικόν. Both adjectives qualify σῶμα, ‘body’. The suffix \
        -ικός marks relation, and the context must supply the character of that relation. Adjectives in \
        -ινος can denote material, as λίθινος does of stone. In 1 Cor 10:13 ἀνθρώπινος characterizes a \
        temptation as human. Conversely χοϊκός in 15:47 has a material association alongside ἐκ γῆς, \
        ‘from earth’. Neither suffix provides an exclusive rule of composition. Verse 45 draws on the \
        living creature of Gen 2:7 and calls the last Adam life-giving spirit. In 2:14-15 the paired \
        adjectives qualify people, and in 10:3-4 πνευματικός qualifies food and drink. The sowing and \
        raising of a body in 15:42-44 and ‘this perishable’ putting on imperishability in 15:53 support \
        transformation with continuing reference to the bearer."
      secondTempleAndManuscriptEvidence :=
        "At 1 Cor 15:44 P46, א, A, B and C support the conditional εἰ ἔστιν. At 15:49 NA28 prints the \
        future φορέσομεν with B. P46, A and C have the hortatory φορέσωμεν. At 15:51 B says not all \
        sleep and all are changed, C says all sleep and not all are changed, and P46 has negatives in \
        both clauses. The scope of change must be read in the chosen wording. P46 contains nine \
        surviving letters including Hebrews, and Phil 2:6-7 is on f. 87v. Stoic accounts of material \
        pneuma supply a comparison for a pneumatic body. The celestial bodies in 15:40 and ‘flesh and \
        blood’ beside perishability in 15:50 give this proposal a context without defining the body's \
        material."
      readingVerdicts :=
        [ { readingId? := some "R.PHIL.PLW010.R1"
            readingLabel := "The state called σῶμα here has no body of any kind"
            status := .linguisticallyRuledOut
            grammaticalReason :=
              "Both the sown and the raised condition take σῶμα as their head noun. Literal bodilessness \
              removes the referent that πνευματικόν qualifies. A body constituted of pneuma is a \
              different proposal." }
        , { readingId? := some "R.ER.1COR15.PNEUMATIC_SUBSTANCE_MODEL"
            readingLabel := "The renewed body is constituted of refined pneumatic matter"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "The relational adjective allows a pneumatic body. Identifying its constituent matter or \
              positing replacement of mortal flesh adds a physical theory, such as a Stoic account of \
              pneuma." }
        , { readingId? := some "R.ER.1COR15.TRANSFORMED_SOMATIC_CONTINUITY"
            readingLabel := "The body is raised in a transformed condition characterized by the life-giving Spirit"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "The paired predicates of sowing and raising, the comparison of Adam and Christ, and ‘this \
              perishable’ putting on imperishability support the reading. The suffix alone provides no \
              criterion of material or personal identity." }
        ]
      frictionResolutionSummary :=
        "The repeated noun requires embodiment. The mode of embodiment depends on the context and any \
        further physical account. The model separately defines resurrection through same-bearer \
        identity, remembrance, and zero decay and corruption at every renewed age."
      formalWitnessTheorem :=
        `DDF.Theology.NewCreationResurrectionAndContinuity.resurrection_iff }

  , { dossierId := "PHIL.PLW.011"
      hingeOrDomain := "Historiographical Method, Eyewitness Chains, and Copy-Independence Bounds"
      title := "Luke 1:1-4: Greco-Roman Historiographical Preface Conventions and Copy-Independence Epistemic Bounds"
      sourceIds :=
        [ "SRC.NT.LUKE.1.1-4"
        , "SRC.HIS.P66.P75"
        , "SRC.PREM.COPY_DEPENDENCE_TESTIMONY"
        ]
      language := .greek
      originalPhrase :=
        "καθὼς παρέδοσαν ἡμῖν οἱ ἀπ᾽ ἀρχῆς αὐτόπται καὶ ὑπηρέται γενόμενοι τοῦ λόγου, ἔδοξε κἀμοὶ παρηκολουθηκότι ἄνωθεν πᾶσιν ἀκριβῶς καθεξῆς σοι γράψαι"
      transliteration :=
        "kathos paredosan hemin hoi ap' arches autoptai kai hyperetai genomenoi tou logou, edoxe kamoi parekolouthekoti anothen pasin akribos kathexes soi grapsai"
      morphologicalAndSyntacticAnalysis :=
        "Luke 1:1-4 opens with ἐπειδήπερ and closes with a purpose clause addressed to Theophilus. \
        Πολλοί in v. 1 identifies earlier undertakings. In v. 2 the eyewitnesses and servants of the \
        word ‘handed on to us’ (παρέδοσαν ἡμῖν). This distinguishes transmitters and recipients, roles \
        that contemporaries can occupy. It leaves open the narrator's presence at particular events and \
        whether a given passage was copied. The perfect active dative singular παρηκολουθηκότι agrees with κἀμοί and \
        can describe close acquaintance or investigation. Ἄνωθεν, πᾶσιν and ἀκριβῶς qualify the writer's \
        attention to the material, and καθεξῆς describes the order of presentation. The stated aim is \
        that the addressee know the reliability (ἀσφάλεια) of the instruction received."
      secondTempleAndManuscriptEvidence :=
        "Historical and technical prefaces offer comparisons for a writer's account of method, including \
        Josephus, Against Apion 1.53-55. א, A and B preserve Luke's preface. C begins partway through \
        1:2. D reads καθά at 1:2 and περὶ τῶν at 1:4 where the edited text has καθώς and περὶ ὧν. P4 \
        begins at Luke 1:58. P75's surviving Luke starts at 3:18. P66 transmits John. P75's close \
        affinity with B concerns the wording of their shared text. The usual early palaeographical \
        dating of P75 is disputed. Nongbri (JBL 135, 2016, 405-437) argues for a fourth-century date. \
        Dating or locating a common exemplar requires further evidence, as does identifying the \
        evangelists' informants."
      readingVerdicts :=
        [ { readingId? := some "R.PHIL.PLW011.R1"
            readingLabel := "The preface explicitly claims firsthand Galilean authorship of the whole account or guarantees independent Synoptic witnesses"
            status := .linguisticallyRuledOut
            grammaticalReason :=
              "Παρέδοσαν ἡμῖν identifies a role in receiving tradition, and πολλοί acknowledges \
              predecessors. The writer makes neither express claim. The preface leaves open personal \
              observation of particular events and the source of any particular parallel." }
        , { readingId? := some "R.PHIL.PLW011.R2"
            readingLabel := "The preface professes indifference to the reliability of the account"
            status := .linguisticallyRuledOut
            grammaticalReason :=
              "Ἀκριβῶς describes care and ἵνα ἐπιγνῷς … τὴν ἀσφάλειαν states a concern for reliability. \
              That is the writer's stated purpose. Historical accuracy and the presence of elements of a \
              particular genre require other evidence." }
        , { readingId? := some "R.GA.LUKE1.EYEWITNESS_INQUIRY"
            readingLabel := "The narrator describes following or investigating an earlier body of transmitted eyewitness testimony"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Παρέδοσαν ἡμῖν identifies transmission and παρηκολουθηκότι describes the narrator's close \
              acquaintance or inquiry. These roles do not date the narrator to a second generation." }
        , { readingId? := some "R.GA.LUKE1.LITERARY_CREDENTIALS"
            readingLabel := "Greco-Roman literary preface conventions establishing orderly competence without supplying an enumerated interview register"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Reflects the genuine semantic breadth of παρακολουθέω and καθεξῆς in Hellenistic historiography and fachprosa, warning against over-inferring independent interview counts from preface rhetoric alone." }
        , { readingId? := some "R.HIS.P66P75.COPY_DEPENDENCE_BOUND"
            readingLabel := "Manuscript affinity motivates a transmission model involving shared sources"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "Agreement between P75 and B supports textual affinity. A common Egyptian exemplar, a date \
              before 150 CE or a count of intervening copies requires separate genealogical and dating \
              evidence. The preface gives no independent-source count." }
        , { readingId? := some "R.PREM.EPIST.LATENT_COPY_MIX"
            readingLabel := "A model assigns positive probability to copying from a common source"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "Earlier narratives and received testimony make common sourcing possible. A positive \
              latent copying probability is an additional modeling premise. The cited theorem uses a \
              fixed map from reports to sources." }
        , { readingId? := some "R.PREM.EPIST.INDEPENDENT_WITNESSES"
            readingLabel := "A model assumes independent reports with no copying"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "A full product requires independence of the underlying reports under both hypotheses and \
              the stipulated response probabilities. An injective source map alone gives only \
              distinctness. The preface supplies no copying rate." }
        ]
      frictionResolutionSummary :=
        "The preface describes a method and an aim. The formal theorem assumes measurable events, \
        independence under both hypotheses and common response probabilities p and 1-p with 1/2 < p < 1. \
        Under its fixed source map the factor is (p/(1-p)) raised to the number of distinct sources. An \
        injective map makes that number equal to the report count."
      formalWitnessTheorem :=
        `DDF.History.HistoricalInferenceAndBayesianTestimony.observable_factor_by_distinct_sources }

  , { dossierId := "PHIL.PLW.012"
      hingeOrDomain := "Ancient Near Eastern Epigraphy, Historiographical Anchors, and Scope Discipline"
      title := "Mesha Stele (KAI 181) and Cyrus Cylinder (BM 90920): Royal Epigraphy and Policy Scope"
      sourceIds :=
        [ "SRC.HISC.MESHA.STELE"
        , "SRC.HISC.CYRUS.CYLINDER"
        ]
      language := .hebrew
      originalPhrase :=
        "עמרי מלך ישראל ויענו את מאב ימן רבן ... ואקח משם א[ת כ]לי יהוה ואסחב הם לפני כמש | DINGIR.MEŠ a-ši-ib lìb-bi-šu₂-nu a-na aš₂-ri-šu₂-nu ú-ter-ma ú-šar-ma-a šu-bat da-ri₂-a-ta kul-lat UN.MEŠ-šu₂-nu ú-pa-ah-hi-ra-am-ma ú-te-er da-ad₂-mi-šu₂-un"
      transliteration :=
        "ʿmry mlk yśrʾl wyʿnw ʾt mʾb ymn rbn ... wʾqḥ mšm ʾ[t k]ly yhwh wʾsḥb hm lpny kmš | DINGIR.MEŠ a-ši-ib lìb-bi-šu₂-nu a-na aš₂-ri-šu₂-nu ú-ter-ma ú-šar-ma-a šu-bat da-ri₂-a-ta kul-lat UN.MEŠ-šu₂-nu ú-pa-ah-hi-ra-am-ma ú-te-er da-ad₂-mi-šu₂-un"
      morphologicalAndSyntacticAnalysis :=
        "The Mesha Stele is inscribed in Moabite, a Northwest Semitic Canaanite language closely akin \
        to Biblical Hebrew (transcribed in square script here as the lead Semitic witness), while the \
        Cyrus Cylinder is written in Neo-Babylonian Akkadian cuneiform. In KAI 181 lines 4-5, the \
        royal titulary עמרי מלך ישראל ('Omri, king of Israel') precedes the 3ms narrative wayyiqtol \
        ויענו ('and he oppressed', root ענה) with direct-object marker את and plural ימן רבן ('many \
        days', using the Moabite plural ending -n). In lines 17-18, first-person wayyiqtol verbs ואקח \
        ('and I took') and ואסחב הם ('and I dragged them') explicitly name the deity יהוה (YHWH) \
        alongside Moab's god כמש (Chemosh). Because the basalt breaks before ly, epigraphers debate \
        restoring א[ת כ]לי ('vessels') versus א[ת ארא]לי ('altar-hearths'). In BM 90920 lines 30-32, \
        first-person singular Akkadian preterites with sequential -ma (D-stem ú-ter-ma, 'I returned \
        and'; Š-stem ú-šar-ma-a, 'I established'; D-stem with ventive ú-pa-ah-hi-ra-am-ma, 'I gathered \
        and'; D-stem ú-te-er, 'I returned') govern Sumerograms DINGIR.MEŠ ('gods') and UN.MEŠ \
        ('peoples') with permanent dwellings (šu-bat da-ri₂-a-ta) and settlements (da-ad₂-mi-šu₂-un)."
      secondTempleAndManuscriptEvidence :=
        "The Mesha Stele (Louvre AO 5066, ca. 840 BCE) was discovered at Dhiban in 1868 and \
        reconstructed from surviving basalt fragments and Charles Clermont-Ganneau's paper squeeze \
        made before the stone was shattered; line 18 supplies one of the earliest extra-biblical \
        epigraphic attestations of the Tetragrammaton alongside Omri and Israel. The Cyrus Cylinder \
        (British Museum BM 90920, 539 BCE), excavated at Babylon by Hormuzd Rassam in 1879 and joined \
        with two Yale fragments (Schaudig 2001; Finkel 2013), is a Babylonian foundation inscription \
        naming Babylon, Ashur, Susa, Agade, Eshnunna, Zamban, Me-Turnu, Der, and the land of Guti \
        under Marduk's patronage. It never mentions Judah, Jerusalem, or YHWH, so its evidential scope \
        confirms general Achaemenid temple-restoration and repatriation policy rather than naming a \
        Judean edict directly."
      readingVerdicts :=
        [ { readingId? := some "R.HISC.MESHA.YHWH_OMRI_ANCHOR"
            readingLabel := "Ninth-century BCE royal stele independently attests YHWH and Omride Israel"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Lines 4-5 explicitly inscribe עמרי מלך ישראל and line 18 preserves יהוה in ninth-century \
              BCE Moabite royal prose; the lacuna before ly leaves the cultic object ('vessels' versus \
              'altar-hearths') open without disturbing the dynastic and divine names." }
        , { readingId? := some "R.HISC.CYRUS.REPATRIATION_POLICY_FIT"
            readingLabel := "Akkadian cylinder confirms general Achaemenid temple restoration and repatriation policy"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Lines 30-32 directly record in first-person Akkadian preterites the return of cult \
              images to permanent sanctuaries and the repatriation of displaced peoples; because the \
              inscription names Mesopotamian cities under Marduk and omits Judah, Jerusalem, and YHWH, \
              it attests imperial restoration policy in general rather than a specific Judean decree." }
        ]
      frictionResolutionSummary :=
        "Both royal inscriptions supply verified first-millennium BCE primary texts while enforcing \
        strict geographic and lexical scope discipline. The formal witness theorem shows that \
        evidential compounding scales with the number of genuinely distinct underlying sources under \
        a fixed source map rather than mere repetition of a single witness."
      formalWitnessTheorem :=
        `DDF.History.HistoricalInferenceAndBayesianTestimony.observable_factor_by_distinct_sources }

  , { dossierId := "PHIL.PLW.013"
      hingeOrDomain := "Non-Christian Historiographical Witness, Interpolation Criticism, and Source Independence"
      title := "Josephus, Antiquities 18.63-64 and Tacitus, Annals 15.44: Text-Critical Core and Source Provenance"
      sourceIds :=
        [ "SRC.HIS.JOSEPHUS.ANT.18.63"
        , "SRC.HIS.TACITUS.ANN.15.44"
        ]
      language := .greek
      originalPhrase :=
        "Γίνεται δὲ κατὰ τοῦτον τὸν χρόνον Ἰησοῦς σοφὸς ἀνήρ... καὶ αὐτὸν ἐνδείξει τῶν πρώτων ἀνδρῶν παρ᾽ ἡμῖν σταυρῷ ἐπιτετιμηκότος Πιλάτου οὐκ ἐπαύσαντο οἱ τὸ πρῶτον ἀγαπήσαντες... εἰς ἔτι τε νῦν τῶν Χριστιανῶν ἀπὸ τοῦδε ὠνομασμένον οὐκ ἐπέλιπε τὸ φῦλον. | Auctor nominis eius Christus Tiberio imperitante per procuratorem Pontium Pilatum supplicio adfectus erat; repressaque in praesens exitiabilis superstitio rursum erumpebat, non modo per Iudaeam, originem eius mali, sed per urbem etiam."
      transliteration :=
        "Ginetai de kata touton ton chronon Iesous sophos aner ... kai auton endeixei ton proton andron par hemin stauro epitetimekotos Pilatou ouk epausanto hoi to proton agapesantes ... eis eti te nyn ton Christianon apo toude onomasmenon ouk epelipe to phylon. | Auctor nominis eius Christus Tiberio imperitante per procuratorem Pontium Pilatum supplicio adfectus erat; repressaque in praesens exitiabilis superstitio rursum erumpebat, non modo per Iudaeam, originem eius mali, sed per urbem etiam."
      morphologicalAndSyntacticAnalysis :=
        "In Josephus, Antiquities 18.63-64, the historic present Γίνεται ('arises/appears') with \
        κατὰ τοῦτον τὸν χρόνον matches standard Josephan transition syntax. The genitive absolute \
        σταυρῷ ἐπιτετιμηκότος Πιλάτου pairs the perfect active participle of ἐπιτιμάω with dative of \
        penalty σταυρῷ ('when Pilate had sentenced him to the cross') and causal dative ἐνδείξει \
        ('upon indictment of the foremost men among us'). The concluding neuter noun τὸ φῦλον ('the \
        tribe/group') is idiomatic Josephan Greek and rare as a Christian self-designation. All \
        extant Greek codices also include explicit confessional clauses ('if indeed one ought to call \
        him a man', 'he was the Christ', 'appeared alive on the third day'), which sit uneasily with \
        Josephus's non-Christian stance elsewhere. In Tacitus, Annals 15.44, the ablative absolute \
        Tiberio imperitante ('while Tiberius was ruling') frames the pluperfect passive supplicio \
        adfectus erat ('had been executed') via per procuratorem Pontium Pilatum. The contemptuous \
        appositives exitiabilis superstitio ('pernicious superstition') and originem eius mali \
        ('origin of this evil') reflect unmistakably hostile Roman senatorial diction, while the \
        Latin clause itself does not name Tacitus's underlying archival or oral informant."
      secondTempleAndManuscriptEvidence :=
        "Antiquities 18.63-64 stands in all surviving Greek manuscripts (earliest 11th century, \
        Ambrosianus F 128 sup.) and is quoted in the longer form by Eusebius (HE 1.11.7-8). Origen \
        knows Antiquities 20.200 (referencing James, brother of Jesus 'the one called Christ', \
        τοῦ λεγομένου Χριστοῦ) yet states that Josephus did not accept Jesus as Christ (Cels. 1.47; \
        Comm. Matt. 10.17). Each medieval Near Eastern witness must be stated separately: the \
        tenth-century Arabic paraphrase of Agapius of Hierapolis (Kitab al-Unwan) and the \
        twelfth-century Syriac version of Michael the Syrian (Chronicle) both soften the outright \
        confessional clauses ('he was perhaps the Messiah' / 'he was thought to be the Messiah'), \
        yet both still retain Christian appearance/resurrection-report material in differing \
        formulations, and scholarship (A. Whealey, NTS 54, 2008) notes they may share a common \
        Syriac transmission source rather than providing independent uninterpolated Greek witnesses. \
        Tacitus, Annals 15.44 survives in the eleventh-century Medicean II manuscript \
        (Laurentianus 68.2, Monte Cassino). Tacitus calls Pilate procurator rather than the \
        first-century title praefectus attested by the Caesarea inscription, a routine post-Claudian \
        retrospective usage in Roman historiography that neither proves archival inspection nor \
        proves pure Christian oral hearsay."
      readingVerdicts :=
        [ { readingId? := some "R.HIS.JOSEPHUS18.PARTIAL_CORE"
            readingLabel := "Authentic Josephan core with partial Christian interpolation"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "The isolated non-confessional clauses match Josephan Greek vocabulary (σοφὸς ἀνήρ, \
              ἐνδείξει, τὸ φῦλον) and align with Ant. 20.200 and the Agapius and Michael paraphrases, \
              yet every surviving Greek manuscript and Eusebius preserve the fuller confessional form, \
              so recovering a shorter core depends on text-critical excision beyond extant Greek copies." }
        , { readingId? := some "R.HIS.JOSEPHUS18.FULL_INTERPOLATION"
            readingLabel := "Total third- or fourth-century Christian interpolation"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "Origen's silence on a confessional Testimonium and the tonal shift within Book 18's \
              tumult sequence keep total interpolation open, yet excising the entire passage requires \
              explaining away characteristically Josephan Greek idiom and the back-reference to Jesus \
              in Ant. 20.200." }
        , { readingId? := some "R.HIS.TACITUS.INDEPENDENT_ROMAN_WITNESS"
            readingLabel := "Independent hostile Roman confirmation of execution under Pilate"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "The Latin directly attests a hostile Roman report of Christus's execution under \
              Pontius Pilate during Tiberius's reign and Roman Christian presence by 64 CE in diction \
              strongly resistant to Christian interpolation; however, the clause cites no specific \
              senatorial archive, so strict source independence requires external historiographical inference." }
        , { readingId? := some "R.HIS.TACITUS.SECONDARY_CHRISTIAN_HEARSAY"
            readingLabel := "Roman hearsay dependence reducing independent weight"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "Tacitus's use of the post-Claudian title procurator rather than praefectus reflects \
              standard retrospective Roman administrative diction rather than demonstrating Christian \
              oral derivation; attributing his notice purely to Roman Christian hearsay relies on \
              historical inference beyond the Latin text." }
        ]
      frictionResolutionSummary :=
        "Both Greek and Latin notices raise distinct source-critical questions that grammar alone \
        cannot close: Josephus's transmission requires weighing partial against total interpolation \
        without an uninterpolated Greek witness, and Tacitus's hostile prose leaves his exact \
        informant unnamed. The formal witness theorem separates distinct underlying sources from \
        copied reports under a fixed source map."
      formalWitnessTheorem :=
        `DDF.History.HistoricalInferenceAndBayesianTestimony.observable_factor_by_distinct_sources }

  , { dossierId := "PHIL.PLW.014"
      hingeOrDomain := "Early Christian Papyrology, Nomina Sacra Conventions, and Scribal Practice"
      title := "Papyrus P45 and Papyrus Egerton 2: Suspended Nomina Sacra, Staurograms, and Paleographic Dating"
      sourceIds :=
        [ "SRC.HISC.P45"
        , "SRC.HISC.PEGERTON2"
        ]
      language := .greek
      originalPhrase :=
        "ΙΗ ... σταυρωθῆναι (⳨ at Matt 26:2) ... σταυρὸν (⳨ at Luke 14:27) | ἐραυνᾶτε τὰς γραφάς, ἐν αἷς ὑμεῖς δοκεῖτε ζωὴν ἔχειν· ἐκεῖναί εἰσιν αἱ μαρτυροῦσαι περὶ ἐμοῦ ... [nomina sacra: ΘΣ, ΚΣ, ΙΗ, ΠΡΣ, ΜΩ, ΗΣ]"
      transliteration :=
        "IE (two-letter suspended nomen sacrum for Iesous) ... staurothenai (with tau-rho staurogram at Matt 26:2) ... stauron (with tau-rho staurogram at Luke 14:27) | eraunate tas graphas, en hais hymeis dokeite zoen echein; ekeinai eisin hai martyrousai peri emou ... [nomina sacra: ThS, KS, IE, PRS, MO, ES]"
      morphologicalAndSyntacticAnalysis :=
        "Both third- and second-to-third-century Greek papyri exhibit the archaic two-letter \
        suspended nomen sacrum ΙΗ (for Ἰησοῦς, preserving the opening two letters with a supralinear \
        stroke rather than the later contracted form ΙΣ). In P45, the scribe embeds the superimposed \
        tau-rho ligature (⳨, the staurogram) directly within contracted inflected forms of σταυρόω \
        (aorist passive infinitive σταυρωθῆναι at Matt 26:2) and σταυρός (accusative singular \
        σταυρόν at Luke 14:27). In P.Egerton 2, the opening verbal form ἐραυνᾶτε (Koine spelling of \
        ἐρευνᾶτε, ambiguous morphologically between present active indicative and imperative, closely \
        paralleling John 5:39) accompanies a standardized core of Christian nomina sacra marked with \
        supralinear strokes (ΘΣ for θεός, ΚΣ for κύριος, ΙΗ for Ἰησοῦς, ΠΡΣ for πατρός) alongside \
        unusual two-letter suspensions for Old Testament figures (ΜΩ for Moses and ΗΣ for Isaiah)."
      secondTempleAndManuscriptEvidence :=
        "P45 (P.Chester Beatty I, 28 leaves in Dublin, plus the Matthew 25:41-26:39 leaf in Vienna, \
        P.Vindob. G 31974; Kenyon 1933; Hurtado 2006; Roth 2014) preserves thirty leaves of a \
        mid-third-century CE single-column four-Gospel-plus-Acts codex. Paleographers observe that \
        tau-rho monograms already appeared on Herodian coins and non-Christian Greek documentary \
        papyri as abbreviations (for example, for τρόπος or τριάκας), whereas P45 restricts the \
        ligature to forms of the cross-word stem. P.Egerton 2 (British Library, P.Lond.Christ. 1) \
        was joined with P.Koln VI 255 (University of Cologne; Bell and Skeat 1935; Gronewald 1987; \
        Nicklas 2009); paleographic features on the Cologne fragment (such as the apostrophe between \
        doubled consonants) shifted scholarly dating from Bell and Skeat's mid-second century toward \
        ca. 200 CE, while verbal similarities and divergences across its four pericopes leave direct \
        dependence on canonical Gospels versus shared oral-written tradition actively debated."
      readingVerdicts :=
        [ { readingId? := some "R.HISC.P45.SCRIBAL_SHORTHAND_HYPOTHESIS"
            readingLabel := "Tau-rho ligatures may derive from pre-Christian Greek documentary abbreviation habits"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "Pre-Christian documentary papyri and Herodian coinage attest tau-rho abbreviations, \
              making a shorthand lineage paleographically possible; however, P45's selective restriction \
              of ⳨ to contracted forms of σταυρόω and σταυρός leaves mechanical abbreviation versus \
              visual piety underdetermined by the surviving ink alone." }
        , { readingId? := some "R.HISC.PEGERTON2.NOMINA_SACRA_SYSTEM_EARLY"
            readingLabel := "Extra-canonical Gospel confirms wide second-century adoption of core nomina sacra"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "The papyrus physically attests supralinearly marked ΘΣ, ΚΣ, ΙΗ, and ΠΡΣ alongside \
              experimental suspensions ΜΩ and ΗΣ in an extra-canonical Gospel codex, confirming early \
              diffusion and ongoing scribal variation of the convention." }
        , { readingId? := some "R.HISC.PEGERTON2.DATING_AND_DEPENDENCE_DEBATE"
            readingLabel := "Cologne fragment widens paleographic dating and leaves literary dependence open"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Joining P.Koln VI 255 directly motivated paleographic reassessment toward ca. 200 CE, \
              and the blend of exact Johannine wording (ἐραυνᾶτε τὰς γραφάς) with non-canonical narrative \
              detail leaves direct canonical dependence versus overlapping tradition genuinely open." }
        ]
      frictionResolutionSummary :=
        "Early Christian papyri establish concrete scribal conventions (suspended ΙΗ, core nomina \
        sacra, and stem-specific tau-rho ligatures) while underscoring the limits of paleographic \
        dating and authorial-intent inference. The formal witness theorem specifies the stemmatic \
        conditions under which shared indicative errors uniquely recover ancestral readings."
      formalWitnessTheorem :=
        `DDF.History.CanonFormationAndTextualTransmission.recover_archetypal_readings }

  , { dossierId := "PHIL.PLW.015"
      hingeOrDomain := "New Testament Textual Criticism, Stemmatic Divergence, and Bilingual Witness Dependence"
      title := "Codices Sinaiticus, Vaticanus, Alexandrinus, and Bezae: Endings of Mark and Bilingual Variants"
      sourceIds :=
        [ "SRC.HIS.SINAITICUS.VATICANUS"
        , "SRC.HISX.ALEXANDRINUS"
        , "SRC.HISX.BEZAE"
        ]
      language := .greek
      originalPhrase :=
        "ἐξελθοῦσαι ἔφυγον ἀπὸ τοῦ μνημείου, εἶχεν γὰρ αὐτὰς τρόμος καὶ ἔκστασις· καὶ οὐδενὶ οὐδὲν εἶπαν· ἐφοβοῦντο γάρ. | ἀναστὰς δὲ πρωῒ πρώτῃ σαββάτου | εἰ μὲν οἶδας τί ποιεῖς, μακάριος εἶ | si quidem scis quod facis beatus es"
      transliteration :=
        "exelthousai ephygon apo tou mnemeiou, eichen gar autas tromos kai ekstasis; kai oudeni ouden eipan; ephobounto gar. | anastas de prōi prōtē sabbatou | ei men oidas ti poieis, makarios ei | si quidem scis quod facis beatus es"
      morphologicalAndSyntacticAnalysis :=
        "Mark 16:8 closes with imperfect middle ἐφοβοῦντο followed by postpositive causal particle \
        γάρ, an unusual though grammatically attested clause-final position in Greek prose. In \
        Codex Alexandrinus (Mark 16:9), the narrative continues with the masculine singular aorist \
        participle ἀναστάς ('having risen') without naming Jesus as subject even though the women \
        were the grammatical subject of 16:8, and substitutes πρώτῃ σαββάτου for Mark 16:2's μιᾷ \
        τῶν σαββάτων. In Codex Bezae after Luke 6:4, the Greek first-class conditional εἰ μὲν οἶδας \
        τί ποιεῖς, μακάριος εἶ ('if indeed you know what you are doing, blessed are you') is mirrored \
        word-for-word on the facing Old Latin page (si quidem scis quod facis beatus es), with \
        regularized accents, punctuation, and word divisions added in modern transcription."
      secondTempleAndManuscriptEvidence :=
        "Codex Sinaiticus (01 / א, British Library Add. MS 43725 et al.) and Codex Vaticanus \
        (03 / B, Vat. gr. 1209) are fourth-century parchment majuscule pandects (c. 325-360 CE) in \
        continuous scriptio continua; both independently conclude the Gospel of Mark at 16:8 \
        (with Vaticanus leaving a vacant column) and omit John 7:53-8:11. Codex Alexandrinus \
        (02 / A, British Library Royal MS 1 D VIII, fifth century CE) copies Mark 16:8 directly into \
        verses 9-20, documenting the longer ending's circulation in a major Greek codex by the fifth \
        century. Codex Bezae Cantabrigiensis (GA 05 and Old Latin d / VL 5, Cambridge University \
        Library Nn.2.41, late fourth to fifth century CE) places Greek and Latin columns on facing \
        pages; because both sides transmit the same Western Sabbath-worker addition within one \
        bilingual manuscript, they reflect a single physically coupled local text rather than two \
        independent witnesses."
      readingVerdicts :=
        [ { readingId? := some "R.HIS.SINAITICUS_VAT.EXPANSION_DETECTABILITY"
            readingLabel := "Stemmatic detectability of later scribal expansions"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Both fourth-century Alexandrian pandects terminate Mark at 16:8 and omit John \
              7:53-8:11, providing direct manuscript evidence that major textual expansions produce \
              recoverable clade-level divergence patterns across early witnesses." }
        , { readingId? := some "R.HISX.ALEXANDRINUS.LONG_ENDING"
            readingLabel := "The longer ending of Mark was copied with the Gospel"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Codex Alexandrinus runs continuously from Mark 16:8 into 16:9-20, directly dating the \
              longer ending's presence in this Greek witness by the fifth century while leaving its \
              relation to the earliest text to comparative collation." }
        , { readingId? := some "R.HISX.BEZAE.BILINGUAL_VARIANT"
            readingLabel := "The two languages attest one local form of Luke"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "The Greek and Old Latin Sabbath saying stand on facing pages of Codex Bezae, so their \
              physical and textual coupling precludes treating the two columns as independent \
              witnesses to separate lines of transmission." }
        ]
      frictionResolutionSummary :=
        "Comparing fourth- and fifth-century pandects against bilingual Western witnesses illustrates \
        both how major expansions remain detectable across clades and why physically linked columns \
        cannot multiply witness counts. The formal witness theorem proves that crossing innovations \
        in a mixed copying table exclude any single pure tree stemma."
      formalWitnessTheorem :=
        `DDF.History.CanonFormationAndTextualTransmission.MixedCopy.mixed_table_excludes_stemma }

  , { dossierId := "PHIL.PLW.016"
      hingeOrDomain := "Second-Temple Jewish Anthropology, Bodily Restitution, and Scope of Immortality"
      title := "2 Maccabees 7:10-11 and Wisdom of Solomon 3:1-4: Bodily Return and Scoped Immortality"
      sourceIds :=
        [ "SRC.HISX.2MACC.7"
        , "SRC.HISX.WISDOM.SOL"
        ]
      language := .greek
      originalPhrase :=
        "παρ᾽ αὐτοῦ ταῦτα πάλιν ἐλπίζω κομίσασθαι | ἡ ἐλπὶς αὐτῶν ἀθανασίας πλήρης"
      transliteration :=
        "par’ autou tauta palin elpizō komisasthai | hē elpis autōn athanasias plērēs"
      morphologicalAndSyntacticAnalysis :=
        "In 2 Maccabees 7:11, the third martyr states παρ᾽ αὐτοῦ ταῦτα πάλιν ἐλπίζω κομίσασθαι \
        ('from him I hope to receive these back again'). The neuter plural demonstrative accusative \
        ταῦτα looks back directly to the tongue and hands proffered in verse 10, anchoring bodily \
        reference in the sufferer's own limbs; the adverb πάλιν ('again') and aorist middle \
        infinitive κομίσασθαι ('receive back for oneself') express restoration of those very members \
        from God (παρ᾽ αὐτοῦ). In Wisdom of Solomon 3:4, the nominal clause ἡ ἐλπὶς αὐτῶν ἀθανασίας \
        πλήρης ('their hope is full of immortality') couples the feminine subject ἐλπίς with predicate \
        adjective πλήρης governing the objective genitive ἀθανασίας ('immortality'). Crucially, the \
        third-person plural possessive pronoun αὐτῶν has as its antecedent δικαίων ψυχαί ('souls of \
        the righteous') in 3:1, contrasting their destiny with the ungodly in 3:10 rather than \
        predicating intrinsic indestructibility of every soul universally."
      secondTempleAndManuscriptEvidence :=
        "Second Maccabees (second to early first century BCE) is a Greek epitome of the five-book \
        history of Jason of Cyrene (2 Macc 2:23), collated across Greek Septuagint witnesses in \
        Hanhart's Göttingen edition (Maccabaeorum liber II). Wisdom of Solomon (late first century \
        BCE to early first century CE), composed directly in Greek and transmitted in the major \
        Septuagint codices, is edited in Ziegler's Göttingen Septuagint (Sapientia Salomonis). Read \
        side by side, both Hellenistic Jewish Greek witnesses employ ἐλπίς / ἐλπίζω ('hope') for \
        divine post-mortem vindication, yet 2 Maccabees 7 emphasizes somatic restitution of the \
        martyr's own limbs while Wisdom 3 scopes immortality language specifically to the righteous."
      readingVerdicts :=
        [ { readingId? := some "R.HISX.2MACC.7.BODILY_RESTITUTION"
            readingLabel := "The martyr expects his own limbs back"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "The demonstrative ταῦτα in 7:11 refers directly to the hands and tongue extended in \
              7:10, and πάλιν κομίσασθαι expresses receiving back those same bodily members from God." }
        , { readingId? := some "R.HISX.WISDOM.SOL.RIGHTEOUS_HOPE"
            readingLabel := "Immortality is the hope of the righteous"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Possessive αὐτῶν in 3:4 picks up δικαίων ψυχαί from 3:1, narrowing the grammatical \
              scope of ἀθανασίας πλήρης to the righteous rather than asserting universal intrinsic \
              indestructibility of every soul." }
        ]
      frictionResolutionSummary :=
        "Second Maccabees 7 and Wisdom 3 show that Second-Temple Greek hope language distinguishes \
        both bodily continuity of the sufferer and the righteous-scoped promise of immortality from \
        unqualified innate indestructibility. The formal witness theorem establishes that a warranted \
        passage across a temporal gap preserves same-bearer identity between earthly and renewed stages."
      formalWitnessTheorem :=
        `DDF.Theology.NewCreationResurrectionAndContinuity.Passage.embodied_return_across_gap }

  , { dossierId := "PHIL.PLW.017"
      hingeOrDomain := "Early Patristic Christology, Embodied Resurrection, and Anti-Apollinarian Fullness"
      title := "Ignatius (Smyrnaeans 1.1, 3.1-2) and Gregory of Nazianzus (Ep. 101.32): Flesh, Mind, and Assumption"
      sourceIds :=
        [ "SRC.HIS.IGNATIUS.SMYRN"
        , "SRC.HISX.GREGORYNAZ.OR"
        ]
      language := .greek
      originalPhrase :=
        "δοξάζω Ἰησοῦν Χριστὸν τὸν θεὸν τὸν οὕτως ὑμᾶς σοφίσαντα... ἐγὼ γὰρ καὶ μετὰ τὴν ἀνάστασιν ἐν σαρκὶ αὐτὸν οἶδα καὶ πιστεύω ὄντα. καὶ ὅτε πρὸς τοὺς περὶ Πέτρον ἦλθεν, ἔφη αὐτοῖς· Λάβετε, ψηλαφήσατέ με καὶ ἴδετε, ὅτι οὐκ εἰμὶ δαιμόνιον ἀσώματον. | τὸ γὰρ ἀπρόσληπτον ἀθεράπευτον"
      transliteration :=
        "doxazo Iesoun Christon ton theon ton houtos hymas sophisanta ... ego gar kai meta ten anastasin en sarki auton oida kai pisteuo onta. kai hote pros tous peri Petron elthen, ephe autois: Labete, pselaphesate me kai idete, hoti ouk eimi daimonion asomaton. | to gar aproslēpton atherapeuton"
      morphologicalAndSyntacticAnalysis :=
        "In Smyrnaeans 1.1, Ignatius places the articular appositive τὸν θεόν directly beside \
        Ἰησοῦν Χριστόν. In 3.1-2, perfect οἶδα ('I know') and present πιστεύω ('I believe') govern \
        the participial indirect-discourse clause ἐν σαρκὶ αὐτὸν ... ὄντα ('that even after the \
        resurrection he is in the flesh'), followed by three aorist imperatives (Λάβετε, \
        ψηλαφήσατέ με καὶ ἴδετε, 'take, touch me and see') and the explicit negation οὐκ εἰμὶ \
        δαιμόνιον ἀσώματον ('I am not a bodiless spirit', alpha-privative adjective ἀσώματον). In \
        Letter 101.32 to Cledonius (read alongside Theological Oration 29.19), Gregory of Nazianzus \
        condenses his anti-Apollinarian principle into a verbless neuter gnomic clause pairing two \
        alpha-privative verbal adjectives: τὸ γὰρ ἀπρόσληπτον ἀθεράπευτον ('for what is unassumed is \
        unhealed'), immediately followed in 101.32 by the correlative claim that what has been united \
        to God is saved and in 101.33 by reasoning from the whole Adam."
      secondTempleAndManuscriptEvidence :=
        "Ignatius's middle recension (c. 107-115 CE) survives in Greek in Codex Mediceus Laurentianus \
        57.7 (11th century), corroborated by Latin, Syriac, Armenian, and Coptic versions and quoted \
        by Eusebius (HE 3.36.11) and Jerome. Ignatius writes directly against docetic opponents who \
        denied Christ's genuine suffering and fleshly reality (Smyrn. 2.1, 4.2), and his saying \
        closely parallels Luke 24:39 while using the distinct phrase δαιμόνιον ἀσώματον (noted by \
        Origen and Jerome). Gregory's Theological Oration 29 (c. 380 CE) and First Letter to \
        Cledonius 101 (c. 382 CE) are edited in Greek by Gallay (Sources chrétiennes 250 and 208) and \
        directly address Apollinarius's claim that the divine Logos replaced the human rational mind \
        (νοῦς) in the incarnation."
      readingVerdicts :=
        [ { readingId? := some "R.HIS.IGNATIUS_SMYRN.PHYSICAL_CONTINUITY"
            readingLabel := "Early embodied resurrection continuity against docetism"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Ignatius explicitly confesses ἐν σαρκὶ αὐτὸν οἶδα καὶ πιστεύω ὄντα and cites the \
              tactile denial οὐκ εἰμὶ δαιμόνιον ἀσώματον, directly attesting early second-century \
              insistence on bodily post-resurrection continuity." }
        , { readingId? := some "R.HIS.IGNATIUS_SMYRN.APOLOGETIC_MATERIALIZATION"
            readingLabel := "Second-century apologetic materialization of earlier visions"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "Ignatius's anti-docetic polemical context makes rhetorical emphasis on tangibility \
              historically plausible, yet arguing that tactile language originated as a progressive \
              materialization of earlier non-tactile visions requires diachronic reconstruction beyond \
              Ignatius's Greek text." }
        , { readingId? := some "R.HISX.GREGORYNAZ.OR.FULL_ASSUMPTION"
            readingLabel := "Healing requires the assumption of the human mind"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "The maxim τὸ γὰρ ἀπρόσληπτον ἀθεράπευτον is formulated explicitly against Apollinarius's \
              omission of the human rational mind, directly stating that healing whole human nature \
              requires assuming both body and mind." }
        , { readingId? := some "R.HISX.GREGORYNAZ.OR.CORPORATE_HEALING"
            readingLabel := "Union with the common humanity supports hope for all"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "Gregory links union with God to salvation in 101.32 and appeals to the whole Adam in \
              101.33, making corporate restorative hope compatible with his grammar, yet deriving \
              universal individual salvation from assumed shared nature requires additional \
              soteriological premises." }
        ]
      frictionResolutionSummary :=
        "Both Greek patristic witnesses anchor incarnational and resurrection continuity in complete \
        embodied and rational humanity while separating lexical assertion from historical-trajectory \
        and universal-reception inferences. The formal witness theorem demonstrates that shared human \
        nature and representation by a head are consistent with differing trajectories of individual \
        saving reception."
      formalWitnessTheorem :=
        `DDF.ChristologyAndGrace.shared_nature_does_not_settle_reception }

  , { dossierId := "PHIL.PLW.018"
      hingeOrDomain := "Post-Apocalyptic and Patristic Finality: Judicial Threshold and Conditional Mortality"
      title := "4 Ezra 7:33 and Arnobius, Adversus Nationes 2.14: Judgment Boundary and True Death"
      sourceIds :=
        [ "SRC.HISX.4EZRA"
        , "SRC.HIS.ARNOBIUS.ADVNAT"
        ]
      language := .latin
      originalPhrase :=
        "et revelabitur Altissimus super sedem iudicii | ܘܢܬܓܠܐ ܡܪܝܡܐ ܥܠ ܟܘܪܣܝܐ ܕܕܝܢܐ | Haec est hominis mors vera, haec nihil residui faciens; nam illa quae cernitur, animarum est a corporibus diiugatio, non finis abolitionis extremus."
      transliteration :=
        "et revelabitur Altissimus super sedem iudicii | wntglʾ mrymʾ ʿl kwrsyʾ ddynʾ | Haec est hominis mors vera, haec nihil residui faciens; nam illa quae cernitur, animarum est a corporibus diiugatio, non finis abolitionis extremus."
      morphologicalAndSyntacticAnalysis :=
        "In 4 Ezra 7:33, the Latin version's future passive revelabitur and the Syriac version's \
        Ethpeel imperfect wntglʾ ('and shall be revealed') both stand as translations in the text's \
        versional transmission chain (proposed lost Hebrew original -> lost Greek intermediary -> \
        extant Latin and Syriac versions), taking Altissimus / mrymʾ ('the Most High') as subject \
        with spatial enthronement phrase super sedem iudicii / ʿl kwrsyʾ ddynʾ ('upon the seat of \
        judgment'). Standing immediately after the return of the dead in 7:32 and before the Latin \
        clause declaring that mercy and long-suffering pass away, the sequence syntactically marks \
        a judicial transition ending the prior interval of forbearance. In Arnobius, Adversus Nationes \
        2.14, emphatic anaphora (Haec ... haec) with present active participle nihil residui faciens \
        (partitive genitive residui, 'leaving nothing remaining') defines mors vera ('true death'). \
        The explanatory contrast introduced by nam illa quae cernitur ('for that death which is \
        seen') characterizes physical death merely as animarum ... a corporibus diiugatio ('separation \
        of souls from bodies'), explicitly negated as non finis abolitionis extremus ('not the final \
        end of utter abolition')."
      secondTempleAndManuscriptEvidence :=
        "Fourth Ezra (composed after 70 CE, late first to early second century CE) survives only \
        through secondary versions in a multi-stage transmission chain (a proposed lost Hebrew \
        original translated into a lost Greek intermediary, from which derive the Latin Vulgate \
        [Weber and Gryson], the Syriac version [Ambrosian codex B. 21 inf., a Peshitta \
        transmission version rather than a direct Semitic autograph], Ethiopic, Arabic, and \
        Armenian witnesses). The Syriac version also preserves 7:36-105, which was excised from \
        many Latin manuscripts before being recovered in others. Arnobius of Sicca \
        (c. 303-310 CE, North African rhetorician and teacher of Lactantius) survives in a single \
        ninth-century manuscript (Codex Parisinus lat. 1661) and its sixteenth-century Brussels \
        apograph. Book 2 explicitly rejects innate Platonic immortality of the soul, assigning souls \
        an intermediate quality ('mediae qualitatis') capable of permanence only by divine gift or \
        terminal extinction (compare conditionalist themes in Justin Dialogue 5 and Irenaeus Adv. \
        Haer. 2.34.3)."
      readingVerdicts :=
        [ { readingId? := some "R.HISX.4EZRA.JUDICIAL_FINALITY"
            readingLabel := "The enthroned judge ends the interval of forbearance"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Both Latin and Syriac place the revelation of the Most High upon the judgment seat \
              immediately after 7:32, and the Latin continuation stating that mercy passes away \
              directly encodes a temporal threshold on forbearance within Ezra's debate, while \
              transmitted through secondary versions of a lost Semitic original." }
        , { readingId? := some "R.HIS.ARNOBIUS.CONDITIONAL_CESSATION"
            readingLabel := "Patristic conditional immortality and terminal cessation"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Arnobius's contrast between bodily separation (diiugatio) and mors vera, nihil residui \
              faciens, finis abolitionis extremus alongside Book 2's rejection of innate Platonic \
              immortality explicitly witnesses patristic conditional cessation, though preserved in a \
              single medieval Latin manuscript lineage." }
        ]
      frictionResolutionSummary :=
        "Fourth Ezra 7:33 and Arnobius 2.14 document ancient Jewish apocalyptic and North African \
        patristic formulations of judicial finality and conditional cessation without reading innate \
        immortality into the text. The formal witness theorem proves that under a conditional rule, \
        permanent loss occurs if and only if the agent's decisive response is refusal."
      formalWitnessTheorem :=
        `DDF.Rivals.ConditionalImmortalitySteelman.permanent_loss_iff }

  , { dossierId := "PHIL.PLW.019"
      hingeOrDomain := "Patristic Restoration Theories, Privation Ontology, and Sixth-Century Conciliar Scope"
      title := "Origen, Gregory of Nyssa, and Constantinople 553: Apokatastasis Grammar and Conciliar Target"
      sourceIds :=
        [ "SRC.HIS.ORIGEN.DEPRINC"
        , "SRC.HIS.GREGORYNYSSA.DEANIMA"
        , "SRC.HISX.CONSTANTINOPLE.553"
        ]
      language := .greek
      originalPhrase :=
        "Δεῖ γὰρ πάντως ποτὲ ἐξαιρεθῆναι τοῦ ὄντος τὸ κακόν... Ἀνάστασίς ἐστιν ἡ εἰς τὸ ἀρχαῖον τῆς φύσεως ἡμῶν ἀποκατάστασις. | Semper enim similis est finis initiis ... non ut substantia eius, quae a Deo facta est, pereat, sed ut propositum et voluntas inimica, quae non a Deo sed ab ipso processit, intereat. | τὴν μυθώδη προΰπαρξιν τῶν ψυχῶν καὶ τὴν ταύτῃ ἑπομένην τερατώδη ἀποκατάστασιν | quae ex illa consequitur monstruosam restitutionem"
      transliteration :=
        "Dei gar pantos pote exairethenai tou ontos to kakon ... Anastasis estin he eis to archaion tes physeos hemon apokatastasis. | Semper enim similis est finis initiis ... non ut substantia eius, quae a Deo facta est, pereat, sed ut propositum et voluntas inimica, quae non a Deo sed ab ipso processit, intereat. | tēn mythōdē prohyparxin tōn psychōn kai tēn tautē hepomenēn teratōdē apokatastasin | quae ex illa consequitur monstruosam restitutionem"
      morphologicalAndSyntacticAnalysis :=
        "In Gregory of Nyssa's De Anima et Resurrectione (PG 46.101A, 148A), impersonal necessity \
        Δεῖ with emphatic πάντως ('altogether'), indefinite temporal ποτέ ('at some time'), and \
        aorist passive infinitive ἐξαιρεθῆναι ('be removed') with separative genitive τοῦ ὄντος \
        ('from being') expresses the eventual exhaustion of evil (τὸ κακόν), paired with his \
        definition of resurrection as ἡ εἰς τὸ ἀρχαῖον τῆς φύσεως ἡμῶν ἀποκατάστασις ('restoration \
        of our nature to its original condition'). In Origen's De Principiis 1.6.2 and 3.6.5 \
        (preserved complete in Rufinus's Latin), gerundive intellegenda est contrasts non ut \
        substantia eius ... pereat ('not that its substance made by God should perish') with sed ut \
        propositum et voluntas inimica ... intereat ('but that the hostile purpose and will should \
        pass away'). In the first of the fifteen anti-Origenist articles associated with 553, the \
        feminine dative pronoun ταύτῃ governed by attributive participle ἑπομένην (Latin relative \
        clause quae ex illa consequitur) grammatically binds the condemned τερατώδη ἀποκατάστασιν \
        ('monstrous restoration') to τὴν μυθώδη προΰπαρξιν τῶν ψυχῶν ('the fabulous pre-existence \
        of souls')."
      secondTempleAndManuscriptEvidence :=
        "Origen's original Greek Peri Archon (c. 220-230 CE) survives only in fragments (Philocalia, \
        Jerome Ep. 124, and hostile extracts in Justinian's Epistula ad Menam), while the complete \
        work survives in Rufinus of Aquileia's 398 CE Latin translation, which smoothed disputed \
        Trinitarian clauses while retaining the restorative pedagogy. Gregory of Nyssa's Greek \
        dialogue (c. 380-381 CE) is critically edited by A. Spira (GNO III.3, 2014) from abundant \
        Byzantine manuscript families corroborated by Syriac and Armenian traditions, without \
        conciliar censure. For 553, the received text of Constantinople II anathema 11 names Origen, \
        while the fifteen anti-Origenist articles circulate separately from the formal session acts \
        (chiefly in Latin; Mansi IX; Price) with disputed conciliar standing, and Justinian's 543 \
        anathema 9 independently targets temporary punishment."
      readingVerdicts :=
        [ { readingId? := some "R.HIS.ORIGEN.PEDAGOGICAL_APOKATASTASIS"
            readingLabel := "Pedagogical universal restoration preserving God-made substance"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Rufinus's Latin in De Principiis 1.6.2 and 3.6.5 explicitly distinguishes created \
              substantia from hostile propositum et voluntas inimica and links end to beginning, \
              directly attesting pedagogical restoration, with the textual caveat that continuous \
              wording passes through Rufinus's 398 CE translation rather than extant Greek." }
        , { readingId? := some "R.HIS.GREGORYNYSSA.PRIVATION_RESTORATION"
            readingLabel := "Ontological privation argument for purifying restorative consummation"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Gregory's Greek explicitly argues that evil must eventually be excised from being \
              (ἐξαιρεθῆναι τοῦ ὄντος) and defines resurrection as ἀποκατάστασις of human nature, \
              grounded across robust Greek, Syriac, and Armenian manuscript families." }
        , { readingId? := some "R.HISX.CONSTANTINOPLE.553.NON_ORIGENIST_HOPE"
            readingLabel := "Hope for restoration can fall outside the specified system"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Syntactically, article 1 qualifies the condemned restoration by τὴν ταύτῃ ἑπομένην \
              (quae ex illa consequitur) as following from pre-existence of souls; a hope lacking \
              pre-existence lies outside that explicit syntactic qualifier, while its broader standing \
              relative to Justinian's 543 anathema 9 and later reception remains an open historical question." }
        ]
      frictionResolutionSummary :=
        "Primary Greek and Latin syntax separates Origen's mediated pedagogical formula, Gregory of \
        Nyssa's privation-based apokatastasis, and the exact syntactic target of the first 553 \
        anti-Origenist article. The formal witness theorem shows that under unending truthful grace \
        and the premise that withholding requires an apparent substitute, full removal of obstruction \
        yields free consent."
      formalWitnessTheorem :=
        `DDF.Rivals.UniversalReconciliationSteelman.assent_after_purification }

  , { dossierId := "PHIL.PLW.020"
      hingeOrDomain := "Septuagint Translation Semantics, Divine Self-Naming, and Philosophical Propaedeutic"
      title := "Old Greek Exodus 3:14 and Clement of Alexandria (Stromateis I.5.28.1): Being, Presence, and Philosophy"
      sourceIds :=
        [ "SRC.HISX.LXX.PENTA"
        , "SRC.HISX.CLEMENT.ALEX.STROM"
        ]
      language := .greek
      originalPhrase :=
        "ἐγώ εἰμι ὁ ὤν | εἰς δικαιοσύνην Ἕλλησιν ἀναγκαία φιλοσοφία"
      transliteration :=
        "egō eimi ho ōn | eis dikaiosynēn Hellēsin anankaia philosophia"
      morphologicalAndSyntacticAnalysis :=
        "In Old Greek Exodus 3:14, the translator renders the Hebrew paronomastic verbal reply \
        אֶהְיֶה אֲשֶׁר אֶהְיֶה with the emphatic pronoun ἐγώ, present copula εἰμι, and the articular \
        masculine present active participle ὁ ὤν ('the One who is' / 'the Existing One'). Because \
        Greek converts the finite Hebrew imperfect into a substantival participle of εἰμί, the clause \
        both retains narrative continuity with the commissioning promise of active accompaniment in \
        3:12 (ἔσομαι μετὰ σοῦ) and structurally invites an ontological reading of divine being in \
        Hellenistic Greek thought. In Stromateis I.5.28.1, Clement of Alexandria writes the concise \
        verbless predicative clause εἰς δικαιοσύνην Ἕλλησιν ἀναγκαία φιλοσοφία ('philosophy was \
        necessary for the Greeks toward righteousness'), placing the telic phrase εἰς δικαιοσύνην \
        and dative of advantage Ἕλλησιν in initial focus before predicate adjective ἀναγκαία and \
        subject φιλοσοφία."
      secondTempleAndManuscriptEvidence :=
        "Old Greek Exodus (usually dated to the third century BCE) is critically edited from the \
        Septuagint manuscript tradition by J. W. Wevers (Exodus, Göttingen Septuagint); the choice \
        of ὁ ὤν documents a foundational Alexandrian translation decision later engaged by Philo of \
        Alexandria and patristic metaphysics. Clement's Stromateis (late second to early third \
        century CE) survives principally in a single eleventh-century Greek manuscript (Florence, \
        Biblioteca Medicea Laurenziana, Plut. 5.3; edited by Stählin). In the surrounding passage \
        of Book I.5, Clement explicitly situates Greek philosophy before Christ's advent as a \
        preparatory training (προπαιδεία) parallel to the Law's pedagogical role."
      readingVerdicts :=
        [ { readingId? := some "R.HISX.LXX.PENTA.ONTOLOGICAL_NAME"
            readingLabel := "The Greek participle permits an ontological reading"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Rendering the Hebrew verbal formula with the articular present participle ὁ ὤν \
              genuinely enables a Greek ontological reading of divine being, though constructing a \
              full metaphysical system from it requires philosophical premises beyond the verse." }
        , { readingId? := some "R.HISX.LXX.PENTA.COVENANTAL_PRESENCE"
            readingLabel := "The reply identifies the one who accompanies Moses"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Read within Exodus 3:12-15, where God pledges presence with Moses and commissions him \
              with a message, ἐγώ εἰμι ὁ ὤν functions naturally as a pledge of active covenantal \
              presence without requiring a formal substance ontology." }
        , { readingId? := some "R.HISX.CLEMENT.ALEX.STROM.PHILOSOPHICAL_PREPARATION"
            readingLabel := "Greek philosophy can prepare a person for faith"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Clement's clause εἰς δικαιοσύνην Ἕλλησιν ἀναγκαία φιλοσοφία and its immediate context \
              describing preparatory training directly support assigning pre-Christian philosophical \
              inquiry a formative role prior to explicit faith." }
        ]
      frictionResolutionSummary :=
        "Old Greek Exodus 3:14 sustains both a promissory-presence reading in its narrative frame and \
        an ontological reading via ὁ ὤν, while Clement explicitly frames Greek philosophy as \
        preparatory training toward righteousness. The formal witness theorem shows that under \
        grounding adequacy and well-foundedness, every contingent entity traces along a positive path \
        to a self-existent ground."
      formalWitnessTheorem :=
        `DDF.Reality.GroundAndContingency.contingent_reaches_ground }

  , { dossierId := "PHIL.PLW.021"
      hingeOrDomain := "Classical Greek First-Principle Metaphysics: Impersonal Good, Purposive Craft, and Final Causation"
      title := "Plato (Republic VI 509b, Timaeus 29e) and Aristotle (Metaphysics XII 1072a-b): Good, Craft, and Final Cause"
      sourceIds :=
        [ "SRC.HISX.PLATO.REPUBLIC"
        , "SRC.HISX.PLATO.TIMAEUS"
        , "SRC.HISX.ARISTOTLE.METAPHYS"
        ]
      language := .greek
      originalPhrase :=
        "ἐπέκεινα τῆς οὐσίας πρεσβείᾳ καὶ δυνάμει | ἀγαθὸς ἦν, ἀγαθῷ δὲ οὐδεὶς περὶ οὐδενὸς οὐδέποτε ἐγγίγνεται φθόνος | κινεῖ δὴ ὡς ἐρώμενον"
      transliteration :=
        "epekeina tēs ousias presbeia kai dynamei | agathos ēn, agathō de oudeis peri oudenos oudepote engignetai phthonos | kinei dē hōs erōmenon"
      morphologicalAndSyntacticAnalysis :=
        "In Plato, Republic VI 509b, Socrates elevates the Form of the Good via the adverbial \
        preposition ἐπέκεινα ('beyond') governing the genitive τῆς οὐσίας ('being/essence'), \
        qualified by datives of respect πρεσβείᾳ καὶ δυνάμει ('in seniority/dignity and power'), \
        using the sun analogy to make the Good the source of both knowability and being without \
        specifying a personal will or world-selection rule. In Timaeus 29e, Timaeus introduces the \
        Demiurge with imperfect ἀγαθὸς ἦν ('he was good') and triple compound negation οὐδεὶς περὶ \
        οὐδενὸς οὐδέποτε ἐγγίγνεται φθόνος ('in a good being no envy ever arises concerning \
        anything'), grounding the purposive ordering of pre-existing disorder in envy-free goodness \
        while leaving the origin of the disordered material unaddressed by the clause. In Aristotle, \
        Metaphysics XII (Lambda) 7, 1072b3, the present active κινεῖ ('moves') paired with comparative \
        ὡς and neuter present passive participle ἐρώμενον ('as an object of love/desire') defines the \
        unmoved mover's cosmic causation specifically as final attraction, leaving open what other \
        modes of causation belong to it."
      secondTempleAndManuscriptEvidence :=
        "Plato's Republic (c. 380-370 BCE) is witnessed prominently by the ninth-century Parisinus \
        graecus 1807 (edited by S. R. Slings, Oxford Classical Texts). Plato's Timaeus (late fourth \
        century BCE) is preserved in the medieval Greek tradition edited by Burnet (Platonis opera IV) \
        and transmitted to the Latin West in Calcidius's fourth-century CE partial translation and \
        commentary. Aristotle's Metaphysics Book Lambda (before 322 BCE) survives in the Greek \
        manuscript families collated across Bekker pagination (1072a26-1072b4) and Jaeger's Oxford \
        edition (Aristotelis Metaphysica). Together these three loci anchor classical Greek debates \
        over impersonal axiological priority, purposive ordering, and unmoved final causation."
      readingVerdicts :=
        [ { readingId? := some "R.HISX.PLATO.REPUBLIC.GOOD_AS_GROUND"
            readingLabel := "The Good grounds intelligibility and being"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Republic VI 508e-509b explicitly places the Good ἐπέκεινα τῆς οὐσίας as source of both \
              intelligibility and being; deriving a concrete selection rule for one actual world from \
              that axiological priority requires an auxiliary premise beyond the Greek analogy." }
        , { readingId? := some "R.HISX.PLATO.TIMAEUS.BENEVOLENT_CRAFT"
            readingLabel := "The maker's goodness explains the choice of order"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Timaeus 29e explicitly attributes the Demiurge's desire to make things as good as \
              possible to envy-free goodness, furnishing a personal and purposive explanation of \
              cosmic order while leaving the origin of the pre-existing material open." }
        , { readingId? := some "R.HISX.ARISTOTLE.METAPHYS.FINAL_CAUSE"
            readingLabel := "The first mover moves as an object of desire"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "The passive participle in κινεῖ δὴ ὡς ἐρώμενον directly defines teleological attraction \
              by an unmoved object of desire; whether the first mover exercises efficient causation in \
              addition to final causation is left open by this clause." }
        ]
      frictionResolutionSummary :=
        "Classical Greek primary texts clearly distinguish Plato's impersonal axiological priority, \
        his Demiurge's purposive ordering of pre-existing material, and Aristotle's unmoved final \
        cause. The formal witness theorem demonstrates that inspecting a selected trajectory and its \
        utterance record alone cannot uniquely identify whether the ultimate source is a personal \
        promisor or an impersonal selector."
      formalWitnessTheorem :=
        `DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge.Example.source_promise_not_determined_by_selected_record }

  , { dossierId := "PHIL.PLW.022"
      hingeOrDomain := "Patristic Creation Ontology, Temporal Boundary Semantics, and Essence-Existence Epistemic Asymmetry"
      title := "Basil of Caesarea (Hexaemeron I.6) and John of Damascus (Expositio Fidei I.4): Boundary of Time and Epistemic Limit"
      sourceIds :=
        [ "SRC.HISX.BASIL.HEX"
        , "SRC.HISX.JOHNDAMASCUS.FIDE"
        ]
      language := .greek
      originalPhrase :=
        "ἡ τοῦ χρόνου ἀρχὴ οὔπω χρόνος | ἄπειρον οὖν τὸ θεῖον καὶ ἀκατάληπτον"
      transliteration :=
        "hē tou chronou archē oupō chronos | apeiron oun to theion kai akatalēpton"
      morphologicalAndSyntacticAnalysis :=
        "In Homilies on the Hexaemeron I.6, Basil pairs the definite subject ἡ τοῦ χρόνου ἀρχή \
        ('the beginning of time') with the temporal negative adverb οὔπω ('not yet') and anarthrous \
        predicate χρόνος ('time'). Comparing the beginning of time to the dimensionless start of a \
        road or a house, Basil's Greek syntax treats ἀρχή as a non-extended initial boundary rather \
        than an earlier temporal duration preceding creation. In Expositio fidei 4 (traditional book \
        I.4), John of Damascus links two alpha-privative neuter predicate adjectives via inferential \
        οὖν: ἄπειρον ('unbounded/infinite') and ἀκατάληπτον ('ungraspable/incomprehensible'), \
        predicated of the substantival neuter τὸ θεῖον ('the divine'). In the opening of section 4, \
        this grammatical pairing explicitly separates knowing ὅτι ἔστι ('that God is') from \
        comprehending τί ἐστι ('what the divine essence is')."
      secondTempleAndManuscriptEvidence :=
        "Basil's nine Greek Homilies on the Hexaemeron (delivered before his death in 379 CE) are \
        critically edited by S. Giet (Sources chrétiennes 26 bis) and were also rendered early into \
        Latin by Eustathius. John of Damascus's Expositio fidei (first half of the eighth century CE) \
        is critically edited in Greek as a continuous sequence of sections by B. Kotter (Die Schriften \
        des Johannes von Damaskos II), while the medieval Latin reception popularized the four-book \
        division placing this chapter at I.4. Both textual traditions securely transmit Basil's \
        initial-boundary distinction and John's existence-versus-essence epistemic asymmetry."
      readingVerdicts :=
        [ { readingId? := some "R.HISX.BASIL.HEX.BEGINNING_OF_TIME"
            readingLabel := "Creation gives time its beginning"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Basil's clause ἡ τοῦ χρόνου ἀρχὴ οὔπω χρόνος and his road-beginning analogy directly \
              conceptualize a first non-extended boundary of time without requiring a pre-creation \
              temporal interval." }
        , { readingId? := some "R.HISX.JOHNDAMASCUS.FIDE.EPISTEMIC_LIMIT"
            readingLabel := "Existence and essence bear different epistemic burdens"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Expositio fidei I.4 explicitly treats God's existence as evident while declaring τὸ \
              θεῖον ἄπειρον καὶ ἀκατάληπτον, directly distinguishing arguments for existence from \
              creaturely comprehension of divine essence." }
        ]
      frictionResolutionSummary :=
        "Basil's non-extended temporal boundary and John of Damascus's distinction between knowing \
        that a ground exists and comprehending its essence show how patristic Greek guards against \
        both pre-temporal regression and exhaustive conceptual capture. The formal witness theorem \
        proves that a well-founded sustaining relation reaches a self-existent ground without \
        requiring a temporal prelude or exhausting the ground's inner nature."
      formalWitnessTheorem :=
        `DDF.Reality.GroundAndContingency.contingent_reaches_ground }

  , { dossierId := "PHIL.PLW.023"
      hingeOrDomain := "Hellenistic and Patristic Moral Psychology: Locus of Responsibility and Voluntary Deviation"
      title := "Epictetus (Encheiridion 1.1) and Maximus the Confessor (Ambigua 41): What Depends on Us and Voluntary Misuse"
      sourceIds :=
        [ "SRC.HISX.EPICTETUS.ENCHIR"
        , "SRC.HISX.MAXIMUS.AMBIGUA"
        ]
      language := .greek
      originalPhrase :=
        "τῶν ὄντων τὰ μέν ἐστιν ἐφ᾽ ἡμῖν, τὰ δὲ οὐκ ἐφ᾽ ἡμῖν | οἱονεὶ σύνδεσμός τις φυσικός … παρὰ φύσιν ἑκὼν ἀνοήτως κεκίνηται"
      transliteration :=
        "tōn ontōn ta men estin eph’ hēmin, ta de ouk eph’ hēmin | hoionei syndesmos tis physikos … para physin hekōn anoētōs kekinētai"
      morphologicalAndSyntacticAnalysis :=
        "Epictetus's handbook opens with a binary partitive genitive τῶν ὄντων ('of existing things') \
        partitioned by correlative τὰ μέν ... τὰ δέ into two exhaustive classes: ἐφ᾽ ἡμῖν ('up to us \
        / within our power') and οὐκ ἐφ᾽ ἡμῖν ('not up to us'). The immediate examples in 1.1 place \
        judgment (ὑπόληψις), impulse (ὁρμή), desire, and aversion inside the agent's power while \
        assigning body, property, reputation, and office outside it, anchoring responsibility in \
        voluntary interior response rather than external control. In Ambigua to John 41 (PG 91, \
        1305B-1308D), Maximus the Confessor designates humanity as οἱονεὶ σύνδεσμός τις φυσικός \
        ('a kind of natural bond') uniting the divisions of creation, and then characterizes the fall \
        with the perfect middle-passive verb κεκίνηται ('has moved itself / been moved') modified by \
        prepositional phrase παρὰ φύσιν ('contrary to nature'), predicative nominative adjective \
        ἑκών ('willingly/voluntarily'), and adverb ἀνοήτως ('foolishly'). Calling the contrary motion \
        explicitly voluntary (ἑκών) separates natural capacity from its self-directed misuse."
      secondTempleAndManuscriptEvidence :=
        "Arrian compiled Epictetus's Encheiridion in the early to mid-second century CE; G. Boter's \
        critical edition (The Encheiridion of Epictetus and Its Three Christian Adaptations) collates \
        the direct Greek manuscripts alongside Simplicius's sixth-century commentary and Byzantine \
        Christian adaptations, confirming stable transmission of the opening dichotomy. Maximus the \
        Confessor composed the Ambigua to John in the first half of the seventh century CE (usually \
        c. 628-630 CE); both clauses occur in Difficulty 41, critically presented with Greek text and \
        translation in N. Constas (On Difficulties in the Church Fathers, II)."
      readingVerdicts :=
        [ { readingId? := some "R.HISX.EPICTETUS.ENCHIR.RESPONSIBLE_JUDGMENT"
            readingLabel := "Responsibility follows what is up to the agent"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "The opening μέν ... δέ division and its examples in 1.1 explicitly place judgment and \
              impulse within ἐφ᾽ ἡμῖν while excluding reputation and office, directly grounding moral \
              responsibility in the agent's responses even when external outcomes lie outside control." }
        , { readingId? := some "R.HISX.MAXIMUS.AMBIGUA.VOLUNTARY_MISUSE"
            readingLabel := "A unifying power can be turned toward division"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Maximus explicitly qualifies humanity's contrary movement with ἑκών ('voluntarily') \
              and παρὰ φύσιν, directly expressing that possession of a natural unifying capacity does \
              not mechanically determine the will's direction." }
        ]
      frictionResolutionSummary :=
        "Epictetus's partition of what lies within our power and Maximus's attribution of contrary \
        movement to voluntary choice both decouple moral responsibility from external coercion or \
        natural determinism. The formal witness theorem proves that an identical shared past history \
        remains compatible with three distinct future trajectories: open continuation, free \
        reconciliation, or binding refusal."
      formalWitnessTheorem :=
        `DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.same_past_three_futures }

  , { dossierId := "PHIL.PLW.024"
      hingeOrDomain := "Classical Islamic and Latin Scholastic Metaphysics: Contingency, Simplicity, and Subsistent Relations"
      title := "Ibn Sīnā (Al-Shifāʾ I.6) and Thomas Aquinas (Summa Theologiae I, qq. 2, 3, 28, 45): Necessary Being, Simplicity, and Relations"
      sourceIds :=
        [ "SRC.HISX.IBNSINA.SHIFA"
        , "SRC.HISX.AQUINAS.ST"
        ]
      language := .arabic
      originalPhrase :=
        "الواجب الوجود بذاته لا علة له | necesse esse per se non habet causam | Deum esse quinque viis probari potest … Deus nullo modo compositus est, sed est omnino simplex"
      transliteration :=
        "al-wājib al-wujūd bi-dhātihi lā ʿillata lahu | necesse esse per se non habet causam | Deum esse quinque viis probari potest … Deus nullo modo compositus est, sed est omnino simplex"
      morphologicalAndSyntacticAnalysis :=
        "In Ibn Sīnā's Al-Shifāʾ (al-Ilāhiyyāt I.6), the Arabic construct phrase al-wājib al-wujūd \
        ('the Necessary of Existence') modified by bi-dhātihi ('in/by its own essence', rendered into \
        twelfth-century scholastic Latin as necesse esse per se) takes the categorical negation of \
        genus lā ʿillata lahu ('has no cause whatsoever', Latin non habet causam). Across I.6, this \
        syntax contrasts the uncaused Necessary Existent in itself with the possible-in-itself \
        (mumkin al-wujūd bi-dhātihi), whose ontological dependence on an external cause for existence \
        holds regardless of temporal duration. In Thomas Aquinas's Summa theologiae Prima pars, \
        I q. 2 a. 3 opens its respondeo with the indirect statement Deum esse governed by passive \
        probari potest and ablative of means quinque viis ('that God exists can be proved in five \
        ways'), structurally preceding q. 3 on divine simplicity. In I q. 3 a. 7, emphatic negative \
        ablative nullo modo compositus est ('is in no way composite') is adversatively paired via sed \
        with omnino simplex ('altogether simple'), read alongside q. 28 aa. 2-3 (where real relations \
        have the same reality as the essence yet distinguish persons by opposition of origin) and \
        q. 45 a. 6 (where creation belongs to the single common power of the Trinity)."
      secondTempleAndManuscriptEvidence :=
        "Ibn Sīnā composed al-Ilāhiyyāt of Al-Shifāʾ in Arabic in the early eleventh century CE \
        (critically presented in M. Marmura, The Metaphysics of The Healing); its twelfth-century \
        Latin translation (Liber de philosophia prima I-IV, edited by S. van Riet in Avicenna Latinus) \
        directly shaped thirteenth-century Latin scholasticism, including Aquinas's Prima pars \
        (c. 1265-1268 CE; Leonine critical edition, Opera omnia IV). Each Aquinas clause appears in \
        Aquinas's own respondeo after the objections, providing a stable critical text for auditing \
        the interplay between causal existence arguments, anti-composition simplicity, and Trinitarian \
        subsistent relations."
      readingVerdicts :=
        [ { readingId? := some "R.HISX.IBNSINA.SHIFA.MODAL_DEPENDENCE"
            readingLabel := "What is possible in itself depends on a cause"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Both the Arabic of al-Ilāhiyyāt I.6 and its medieval Latin translation explicitly \
              contrast the uncaused Necessary Existent in itself with what is possible in itself and \
              ontologically dependent on a cause, even if temporally eternal." }
        , { readingId? := some "R.HISX.AQUINAS.ST.FIVE_WAYS"
            readingLabel := "Causal arguments precede the inquiry into simplicity"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "The textual order of the Prima pars explicitly places the five routes in q. 2 a. 3 \
              ahead of q. 3's simplicity analysis, allowing causal arguments for a first ground to be \
              evaluated independently before examining further divine attributes." }
        , { readingId? := some "R.HISX.AQUINAS.ST.STRICT_SIMPLICITY"
            readingLabel := "Strict simplicity excludes distinct constituent powers"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "I q. 3 a. 7 explicitly writes Deus nullo modo compositus est, sed est omnino simplex, \
              and q. 28 a. 2 identifies real relations in reality with the divine essence, directly \
              ruling out separately constituted causal powers while leaving broader modal implications \
              to independent philosophical evaluation." }
        , { readingId? := some "R.HISX.AQUINAS.ST.RELATIONAL_AGENCY"
            readingLabel := "Real relations distinguish the persons in one creative act"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "I q. 28 a. 3 locates real personal distinction in opposed relations of origin and \
              q. 45 a. 6 attributes creation to one common divine power acting through Son and Spirit, \
              directly sustaining personal attribution within a single indivisible act." }
        ]
      frictionResolutionSummary :=
        "Ibn Sīnā's Arabic-Latin modal distinction and Aquinas's Prima pars establish the primary \
        scholastic vocabulary for uncaused necessity, anti-composition simplicity, and opposed \
        relations in a single act. The formal witness theorem proves that a relational unity can \
        preserve distinct poles, a unique atomic shared nature, equal rank, and uniform outward \
        action simultaneously without collapsing personal distinctions."
      formalWitnessTheorem :=
        `DDF.Reality.GroundAndContingency.relational_unity_noncollapse }

  , { dossierId := "PHIL.PLW.025"
      hingeOrDomain := "Early Modern Latin Modality: Counterfactual Freedom vs. Strict Necessitarianism"
      title := "Luis de Molina (Concordia IV, disp. 52) and Baruch Spinoza (Ethics I.29, 33): Scientia Media and Modal Collapse"
      sourceIds :=
        [ "SRC.HISC.MOLINA.CONCORDIA"
        , "SRC.HISC.SPINOZA.ETHICS"
        ]
      language := .latin
      originalPhrase :=
        "Tertiam denique mediam scientiam, qua ex altissima et inscrutabili comprehensione cuiusque liberi arbitrii in sua essentia intuitus est, quid pro sua innata libertate, si in hoc vel illo vel etiam infinitis rerum ordinibus collocaretur, acturum esset, cum tamen posset, si vellet, facere reipsa oppositum. | In rerum natura nullum datur contingens, sed omnia ex necessitate divinae naturae determinata sunt ad certo modo existendum, et operandum ... Res nullo alio modo, neque alio ordine a Deo produci potuerunt, quam productae sunt."
      transliteration :=
        "Tertiam denique mediam scientiam, qua ex altissima et inscrutabili comprehensione cuiusque liberi arbitrii in sua essentia intuitus est, quid pro sua innata libertate, si in hoc vel illo vel etiam infinitis rerum ordinibus collocaretur, acturum esset, cum tamen posset, si vellet, facere reipsa oppositum. | In rerum natura nullum datur contingens, sed omnia ex necessitate divinae naturae determinata sunt ad certo modo existendum, et operandum ... Res nullo alio modo, neque alio ordine a Deo produci potuerunt, quam productae sunt."
      morphologicalAndSyntacticAnalysis :=
        "Molina's periodic Latin sentence in Concordia IV, disputation 52, section 9 introduces a \
        third epistemic category (tertiam denique mediam scientiam) between natural knowledge and \
        free knowledge. Deponent perfect intuitus est governs an indirect question with periphrastic \
        future subjunctive acturum esset ('what it would do') nested inside a counterfactual protasis \
        (si in hoc vel illo vel etiam infinitis rerum ordinibus collocaretur, 'if it were placed in \
        this or that or even infinite orders of things') and capped by an explicit concessive \
        libertarian proviso: cum tamen posset, si vellet, facere reipsa oppositum ('even though it \
        could, if it willed, in fact do the opposite'). In stark grammatical antithesis, Spinoza's \
        Ethics Part I Propositions XXIX and XXXIII deploy absolute negatives: nullum datur contingens \
        ('nothing contingent is given in the nature of things'), adversative sed omnia ex necessitate \
        divinae naturae determinata sunt with purpose gerundives ad certo modo existendum, et \
        operandum, and the double negation nullo alio modo, neque alio ordine a Deo produci potuerunt, \
        quam productae sunt ('things could have been produced by God in no other manner and in no \
        other order than they have been produced')."
      secondTempleAndManuscriptEvidence :=
        "Molina published the Concordia in Lisbon in 1588 and revised it in Antwerp in 1595; the \
        Latin text follows J. Rabeneck's critical edition (Ona/Madrid 1953, Disputatio 52, n. 9; \
        translated by A. J. Freddoso 1988). Spinoza's Ethica ordine geometrico demonstrata appeared \
        posthumously in the 1677 Amsterdam Opera Posthuma and is critically established by Carl \
        Gebhardt (Spinoza Opera, Vol. II, 1925, normalizing '&' to 'et' and 'æ' to 'ae'). Together \
        the two Latin treatises define the early modern polarity between pre-volitional counterfactual \
        libertarianism and strict substance-monist modal necessitarianism."
      readingVerdicts :=
        [ { readingId? := some "R.HISC.MOLINA.MIDDLE_KNOWLEDGE_HARMONY"
            readingLabel := "Scientia media harmonizes sovereign providence with libertarian creaturely freedom"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "Molina's counterfactual subjunctive period unambiguously defines pre-volitional divine \
              knowledge of what free agents would do while retaining power to do the opposite; \
              however, claiming that scientia media actually succeeds in harmonizing meticulous \
              providence with libertarian freedom requires contested philosophical premises regarding \
              truthmakers for counterfactuals of creaturely freedom." }
        , { readingId? := some "R.HISC.SPINOZA.MODAL_COLLAPSE_BENCHMARK"
            readingLabel := "Ethics I.29 and I.33 formalize strict necessitarianism eliminating modal contingency"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "The universal negatives nullum datur contingens and nullo alio modo, neque alio ordine \
              with ex necessitate divinae naturae literally and directly formulate strict \
              necessitarianism in Spinoza's Latin text, while the philosophical soundness of his \
              surrounding Part I proofs remains a separate question." }
        ]
      frictionResolutionSummary :=
        "Spinoza's Latin eliminates modal contingency outright, whereas Molina's counterfactual \
        subjunctives preserve alternative possibilities while leaving the metaphysical grounding of \
        pre-volitional counterfactuals contested. The formal witness theorem establishes that enabling \
        grace strictly expands authentic choice while leaving open alternative responses so that free \
        agreement holds exactly when the agent actually assents."
      formalWitnessTheorem :=
        `DDF.Theology.GraceFreedomAndNonCoercivePersuasion.enabling_grace_expands_freedom }

  , { dossierId := "PHIL.PLW.026"
      hingeOrDomain := "Modern Theodicy and Divine Agency: Sufficient Reason, Optimal World, and Dipolar Persuasion"
      title := "Leibniz (Theodicy and Monadology) and Whitehead (Process and Reality): Optimal Selection vs. Persuasive Lure"
      sourceIds :=
        [ "SRC.HISC.LEIBNIZ.THEODICY"
        , "SRC.HISC.WHITEHEAD.PR"
        ]
      language := .english
      originalPhrase :=
        "Et celui de la raison suffisante, en vertu duquel nous considérons qu'aucun fait ne sauroit se trouver vrai ou existant ... sans qu'il y ait une raison suffisante pourquoi il en soit ainsi et non pas autrement ... Et c'est ce qui est la cause de l'existence du meilleur | He does not create the world, he saves it: or, more accurately, he is the poet of the world, with tender patience leading it by his vision of truth, beauty, and goodness."
      transliteration :=
        "Et celui de la raison suffisante, en vertu duquel nous considerons qu'aucun fait ne sauroit se trouver vrai ou existant ... sans qu'il y ait une raison suffisante pourquoi il en soit ainsi et non pas autrement ... Et c'est ce qui est la cause de l'existence du meilleur | He does not create the world, he saves it: or, more accurately, he is the poet of the world, with tender patience leading it by his vision of truth, beauty, and goodness."
      morphologicalAndSyntacticAnalysis :=
        "In Monadologie §§ 32 and 53-55 (composed in French in 1714 and paired with Essais de \
        Theodicee § 8 of 1710), Leibniz states the Principle of Sufficient Reason via an absolute \
        negative conditional (aucun fait ne sauroit se trouver vrai ou existant ... sans qu'il y ait \
        une raison suffisante, using classical conditional sauroit and subjunctive ait) and links it \
        to the superlative substantive le meilleur (glossed parenthetically as optimum in Theodicee \
        § 8: 's'il n'y avoit pas le meilleur (optimum) parmi tous les mondes possibles, Dieu n'en \
        auroit produit aucun'). In Process and Reality Part V, Section II, Whitehead constructs a \
        deliberate antithesis in English present-tense declaratives ('He does not create the world, \
        he saves it'), immediately refined by an explanatory self-correction ('or, more accurately, \
        he is the poet of the world') and participial modifier ('with tender patience leading it by \
        his vision of truth, beauty, and goodness'). The syntax explicitly denies creation from \
        nothing and replaces coercive efficient causation with persuasive aesthetic leadership."
      secondTempleAndManuscriptEvidence :=
        "Leibniz's French texts follow C. I. Gerhardt's standard critical edition (Die philosophischen \
        Schriften, Vol. VI, 1885, pp. 612, 615-616 for the Monadologie, alongside Essais de Theodicee \
        § 8, Amsterdam 1710). Whitehead's wording is verified against the Griffin and Sherburne \
        Corrected Edition of Process and Reality (Free Press 1978, pp. 345-346, corresponding to the \
        original 1929 Macmillan edition p. 526, derived from the 1927-1928 Gifford Lectures). Both \
        passages anchor modern philosophical debates over divine necessity, optimality, persuasive \
        agency, and the problem of evil."
      readingVerdicts :=
        [ { readingId? := some "R.HISC.LEIBNIZ.OPTIMAL_WORLD_THEODICY"
            readingLabel := "PSR and divine goodness jointly entail selection of the best compossible world"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Monadologie §§ 32, 53-55 and Theodicee § 8 explicitly combine universal sufficient \
              reason with divine wisdom and goodness to explain actual existence as le meilleur \
              (optimum); whether a unique upper bound of perfection actually exists is an additional \
              metaphysical assumption Leibniz supplies in § 8." }
        , { readingId? := some "R.HISC.LEIBNIZ.MORAL_NECESSITY_PRESSURE"
            readingLabel := "Best-world optimization faces no-best-world objections and pressure toward necessitarianism"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "This reading states an external critical objection pressed against Leibniz's text \
              rather than a thesis Leibniz affirms, relying on auxiliary philosophical arguments \
              about unbounded perfection hierarchies and the stability of Leibniz's distinction between \
              moral and metaphysical necessity." }
        , { readingId? := some "R.HISC.WHITEHEAD.DIPOLAR_PERSUASIVE_THEISM"
            readingLabel := "Process theism resolves the problem of evil by replacing coercive omnipotence with persuasion"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "Whitehead's prose directly replaces creation from nothing with patient persuasive \
              leadership through ideals of truth, beauty, and goodness; claiming that this move \
              successfully resolves the problem of evil adds an evaluative philosophical conclusion \
              beyond the descriptive text." }
        , { readingId? := some "R.HISC.WHITEHEAD.ESCHATOLOGICAL_ASSURANCE_LIMIT"
            readingLabel := "Abandoning creatio ex nihilo limits guarantees of decisive historical rescue and final victory"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "Whitehead explicitly negates 'He does not create the world', but inferring that \
              abandoning creatio ex nihilo and unilateral override precludes final eschatological \
              vindication or resurrection is a critical consequence drawn by classical philosophical \
              critics rather than an admission stated in the excerpt." }
        ]
      frictionResolutionSummary :=
        "Primary French and English texts cleanly separate Leibniz's sufficient-reason optimality \
        thesis and Whitehead's persuasive-lure model from the substantive philosophical objections \
        pressed against each. The formal witness theorem shows that when a nature account is pure \
        and stable and the will is faithful to that nature, omnibenevolence follows directly."
      formalWitnessTheorem :=
        `DDF.Theology.ClassicalAttributesCoherence.benevolence_of_faithful_will }

  , { dossierId := "PHIL.PLW.027"
      hingeOrDomain := "Personal Continuity, Non-Aggregative Moral Standing, and Duty to the Least Advantaged"
      title := "John Chrysostom (Hom. Matt. 50.3), John Rawls (Theory of Justice), Derek Parfit, and T. M. Scanlon: Bearer Identity and Non-Aggregative Care"
      sourceIds :=
        [ "SRC.HISX.CHRYSOSTOM.HOM"
        , "SRC.HISX.RAWLS.TOJ"
        , "SRC.HISC.PARFIT.SCANLON"
        ]
      language := .english
      originalPhrase :=
        "What fundamentally matters is Relation R, with any cause. | An act is wrong if its performance under the circumstances would be disallowed by any set of principles for the general regulation of behaviour that no one could reasonably reject ... | veil of ignorance … to the greatest benefit of the least advantaged | μὴ περιίδῃς αὐτὸν γυμνόν"
      transliteration :=
        "What fundamentally matters is Relation R, with any cause. | An act is wrong if its performance under the circumstances would be disallowed by any set of principles for the general regulation of behaviour that no one could reasonably reject ... | veil of ignorance … to the greatest benefit of the least advantaged | mē periidēs auton gymnon"
      morphologicalAndSyntacticAnalysis :=
        "Three English analytic philosophical texts are paired with a late fourth-century Antiochene \
        Greek homily addressing the same underlying ethical and ontological nexus: who counts as a \
        moral bearer and what protections cannot be traded away in aggregate. In Reasons and Persons \
        Part III, Parfit uses cleft focalization ('What fundamentally matters') to foreground \
        'Relation R' (psychological connectedness and continuity) with the unrestricted modifier \
        'with any cause', detaching survival value from strict one-to-one numerical identity. In What \
        We Owe to Each Other, Scanlon combines the universal modal negative 'that no one could \
        reasonably reject' with the distributive clause 'depends only on various individuals' reasons \
        for objecting', syntactically barring utilitarian aggregation across distinct persons. In A \
        Theory of Justice §§ 24 and 46, Rawls pairs the informational restriction 'veil of ignorance' \
        with the lexical superlative 'to the greatest benefit of the least advantaged', bounded by \
        prior basic liberties, fair equality of opportunity, and just savings. In Homilies on Matthew \
        50.3, John Chrysostom delivers the Greek aorist active subjunctive prohibition μὴ περιίδῃς \
        αὐτὸν γυμνόν ('do not overlook him naked', 2nd singular of περιοράω with predicative \
        adjective γυμνόν), binding liturgical honor for Christ's body in the church directly to \
        material care for the shivering neighbor outside."
      secondTempleAndManuscriptEvidence :=
        "John Chrysostom preached Homily 50 on Matthew at Antioch c. 390 CE (on Matt 14:34-36 read \
        with Matt 25:35-40; In Matthaeum homilia 50, PG 58, 508-509). John Rawls's A Theory of \
        Justice appeared in 1971 and in his revised Harvard University Press edition in 1999 (§§ 24 \
        and 46). Derek Parfit's Reasons and Persons (Oxford University Press, 1984, Part III, pp. \
        215-217, 262) and T. M. Scanlon's What We Owe to Each Other (Harvard University Press, 1998, \
        pp. 4, 153, 229-230) are paired as contemporary analytic benchmarks on reductionist personal \
        identity and non-aggregative contractualist justification."
      readingVerdicts :=
        [ { readingId? := some "R.HISX.CHRYSOSTOM.HOM.NEIGHBOR_IN_NEED"
            readingLabel := "Care for the poor makes worship answerable to the body"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Chrysostom's direct prohibition μὴ περιίδῃς αὐτὸν γυμνόν explicitly ties liturgical \
              veneration of Christ's body in silk hangings to an active material duty toward the \
              destitute neighbor shivering outside." }
        , { readingId? := some "R.HISX.RAWLS.TOJ.LEAST_ADVANTAGED"
            readingLabel := "Just inequalities must benefit the least advantaged"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Sections 24 and 46 of the revised edition explicitly pair the veil of ignorance with \
              evaluating inequalities by the prospects of the least advantaged, subject to prior basic \
              liberties, fair equality of opportunity, and just savings." }
        , { readingId? := some "R.HISC.SCANLON.NONAGGREGATIVE_JUSTIFICATION"
            readingLabel := "Contractualist reasonable rejectability blocks utilitarian cross-person aggregation"
            status := .linguisticallyAdmissible
            grammaticalReason :=
              "Scanlon's exact English formulation grounds moral wrongness in principles no individual \
              could reasonably reject and restricts justification to individuals' own objections, \
              directly articulating non-aggregative moral standing." }
        , { readingId? := some "R.HISC.PARFIT.BRANCHING_IDENTITY_CHALLENGE"
            readingLabel := "Reductionist Relation R challenges strict numerical identity in branching survival cases"
            status := .linguisticallyConstrained
            grammaticalReason :=
              "Parfit's excerpt directly asserts the priority of Relation R with any cause; extending \
              that claim to displace strict one-to-one numerical identity through branching fission \
              cases relies on Parfit's broader Part III reductionist thought experiments and \
              metaphysical premises rather than purely linguistic analysis." }
        ]
      frictionResolutionSummary :=
        "Chrysostom's Antiochene Greek homily, Rawls's difference principle, and Scanlon's \
        contractualism converge on protecting individual bearers against aggregative sacrifice, \
        while Parfit's Relation R places the metaphysics of individual bearer continuity itself in \
        question. The formal witness theorem proves that under a non-derogable floor system, a single \
        floor breach disqualifies a policy regardless of any utility score assigned to it."
      formalWitnessTheorem :=
        `DDF.LawAndEthics.HumanDignityRightsAndNonDerogableFloors.FloorSystem.equal_standing_independent_of_utility }
  , { dossierId := "PHIL.PLW.028"
      hingeOrDomain := "Image, dominion and garden service"
      title := "Royal dominion and the charge to cultivate and keep"
      sourceIds :=
        [ "SRC.OT.GEN.1.26-28",
          "SRC.OT.TH.GEN.2.15-25",
          "SRC.SE1.NUM.3.7-8",
          "SRC.SE1.NUM.8.26",
          "SRC.OT.WP.PS.8.3-8",
          "SRC.HISC.FEKHERIYE.KAI309",
          "SRC.HISC.GREGORY.HOMOPIF.2.16",
          "SRC.HISC.BASIL.HEX9.6" ]
      language := .hebrew
      originalPhrase := "בְּצַלְמֵנוּ כִּדְמוּתֵנוּ … וְיִרְדּוּ … לְעָבְדָהּ וּלְשָׁמְרָהּ"
      transliteration := "bəṣalmēnû kidmûtēnû … wəyirdû … ləʿobdāh ûləšomrāh"
      morphologicalAndSyntacticAnalysis :=
        "The first-person plural suffixes locate the image in relation to its speaker. The plural verb from רדה assigns rule to humanity. The two infinitives of Genesis 2:15 specify work and custody in the garden. Numbers 3:7-8 pairs שמר with service at the tent. In 8:26 keeping charge remains possible after regular labor ends. The shared verbs make a priestly analogy possible. Each verb also has ordinary uses."
      secondTempleAndManuscriptEvidence :=
        "On the ninth-century bilingual statue, dmwtʾ identifies the likeness in lines 1 and 15 and ṣlm names the very same statue in line 12. This establishes concrete overlap of the nouns. Psalm 8 calls the creatures the work of God's hands. Basil IX.6 asks who speaks the image formula. Gregory II pictures a palace prepared for its occupant and XVI distinguishes created image and uncreated archetype."
      readingVerdicts :=
        [ { readingId? := some "R.OTWP.PS8.HUMBLE_STEWARDSHIP_DOMINION"
            readingLabel := "Delegated rule over the works of God's hands"
            status := .linguisticallyAdmissible
            grammaticalReason := "The second-person suffix in the psalm identifies the works as God's. The human receives the crown and the commission." },
          { readingId? := some "R.HISC.FEKHERIYE.KAI309.IMAGE_AND_LIKENESS"
            readingLabel := "Two image terms can name one royal statue"
            status := .linguisticallyAdmissible
            grammaticalReason := "The same dedicator and object recur under dmwtʾ and ṣlm." },
          { readingId? := none
            readingLabel := "The two garden verbs constitute a technical ordination formula"
            status := .linguisticallyConstrained
            grammaticalReason := "The collocation is echoed in Levitical duty. Neither infinitive by itself marks an office." },
          { readingId? := some "R.PHIL.PLW028.R1"
            readingLabel := "The commission itself requires exhausting the creatures under human rule"
            status := .linguisticallyRuledOut
            grammaticalReason := "רדה assigns authority without prescribing depletion. Genesis 2:15 gives the cultivator an express charge of custody." } ]
      frictionResolutionSummary := "Royal representation and an accountable garden charge fit the texts together. An exclusive priestly office for the first humans remains an inference."
      formalWitnessTheorem := `DDF.UnifiedReality.MindBioAndFormation.ImageConscienceApplauseAndTheosis.embodied_image_separation }
  , { dossierId := "PHIL.PLW.029"
      hingeOrDomain := "Conscience as co-witness"
      title := "Accusation, defense, weakness and searing"
      sourceIds :=
        [ "SRC.NT.ROM.2.14-16",
          "SRC.NT.PAUL.1COR.8.1-5.7-13",
          "SRC.SE8.1TIM.4.1-5" ]
      language := .greek
      originalPhrase := "συμμαρτυρούσης αὐτῶν τῆς συνειδήσεως … ἀσθενὴς οὖσα … κεκαυστηριασμένων τὴν ἰδίαν συνείδησιν"
      transliteration := "symmartyrousēs autōn tēs syneidēseōs … asthenēs ousa … kekaustēriasmenōn tēn idian syneidēsin"
      morphologicalAndSyntacticAnalysis :=
        "In Romans the genitive absolute gives συνείδησις the participle συμμαρτυρούσης. The arguments that accuse or defend are λογισμοί, and God judges in v. 16. In 1 Corinthians 8:7 a weak conscience is defiled, and in v. 12 wounding it is a wrong against a brother. The perfect passive participle at 1 Timothy 4:2 describes speakers whose conscience has been branded."
      secondTempleAndManuscriptEvidence :=
        "In Romans 2:14, 01, 02 and 03 have ποιῶσιν, the Byzantine tradition has ποιῇ, and D* G have ποιοῦσιν. Number and mood affect the protasis, while the conscience clause remains in v. 15. Whether φύσει modifies lacking Torah or doing its requirements bears on the identity of the Gentiles."
      readingVerdicts :=
        [ { readingId? := some "R.ER.ROM2.NATURAL_MORAL_LAW"
            readingLabel := "Conscience can bear moral witness outside possession of Torah"
            status := .linguisticallyAdmissible
            grammaticalReason := "The stated subjects lack νόμος and exhibit an ἔργον τοῦ νόμου." },
          { readingId? := some "R.ER.ROM2.GENTILE_BELIEVERS"
            readingLabel := "The Gentiles are specifically Spirit-renewed believers"
            status := .linguisticallyConstrained
            grammaticalReason := "The heart inscription permits a covenant echo, while the sentence does not identify the whole group as baptized." },
          { readingId? := some "R.PAUL.1COR.8.1-5.7-13.LOVE_LIMITS_RIGHTS"
            readingLabel := "The weak conscience of another constrains conduct"
            status := .linguisticallyAdmissible
            grammaticalReason := "Paul applies τύπτοντες to wounding the brother's weak conscience." },
          { readingId? := some "R.PHIL.PLW029.R1"
            readingLabel := "Conscience is a self-sufficient oracle incapable of error"
            status := .linguisticallyRuledOut
            grammaticalReason := "The judge is distinguished from the co-witness. Weakness and searing are predicated of conscience elsewhere." },
          { readingId? := some "R.PHIL.PLW029.R2"
            readingLabel := "Everyone outside possession of the Sinai law lacks all moral awareness"
            status := .linguisticallyRuledOut
            grammaticalReason := "The Gentiles described lack the law yet exhibit its work, and their conscience bears witness." } ]
      frictionResolutionSummary := "The co-witness has evidential weight and admits error. The clauses leave open the extent and identity of the Gentile group."
      formalWitnessTheorem := `DDF.UnifiedReality.MindBioAndFormation.ImageConscienceApplauseAndTheosis.conscience_response_boundary }
  ]

theorem philologyPersonhoodLawWitness_ids_nodup :
    DDF.Sources.listNoDups (philologyPersonhoodLawWitnessDossiers.map PhilologicalDossier.dossierId) = true := by
  decide

theorem philologyPersonhoodLawWitness_count :
    philologyPersonhoodLawWitnessDossiers.length = 29 := by
  decide

theorem philologyPersonhoodLawWitness_has_pruning :
    0 < countPhilologyStatus philologyPersonhoodLawWitnessDossiers .linguisticallyRuledOut := by
  decide

theorem philologyPersonhoodLawWitness_status_counts :
    countPhilologyStatus philologyPersonhoodLawWitnessDossiers .linguisticallyRuledOut = 13 ∧
    countPhilologyStatus philologyPersonhoodLawWitnessDossiers .linguisticallyConstrained = 38 ∧
    countPhilologyStatus philologyPersonhoodLawWitnessDossiers .linguisticallyAdmissible = 60 := by
  decide

end DDF.Kernel
