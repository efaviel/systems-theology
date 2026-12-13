import DDF.Kernel.PhilologySchema

/-!
# Creation, divine self-naming and Christology

Each verdict applies to the reading as worded. The formal witnesses locate the corresponding
distinction in a model. Historical and linguistic judgments are recorded in the dossier fields.

Hebrew and Aramaic forms follow the [Open Scriptures WLC](https://github.com/openscriptures/morphhb/tree/master/wlc).
The Greek editions are [Rahlfs-Hanhart](https://www.die-bibel.de/en/bible/LXX/GEN.1)
and [Nestle-Aland 28](https://www.die-bibel.de/en/bible/NA28/JHN.1).
Manuscript references can be checked in the [4Q2 archive](https://www.deadseascrolls.org.il/explore-the-archive/manuscript/4Q2-1),
the [IGNTP transcriptions of John](https://itseeweb.cal.bham.ac.uk/iohannes/transcriptions/index.html)
and the [CSNTM inventory of P46](https://images.csntm.org/Manuscripts/GA_P46/P46%20%28CBL%20BP%20II%29.pdf).
-/

namespace DDF.Kernel

private def genesisOpening : PhilologicalDossier where
  dossierId := "PHIL.CG.001"
  hingeOrDomain := "Creation and contingent dependence"
  title := "Genesis 1:1-3 and the scope of the opening clause"
  sourceIds := ["SRC.OT.GEN.1.1-3"]
  language := .hebrew
  originalPhrase := "בְּרֵאשִׁית בָּרָא אֱלֹהִים"
  transliteration := "bərēʾšît bārāʾ ʾĕlōhîm"
  morphologicalAndSyntacticAnalysis :=
    "בְּרֵאשִׁית joins the preposition to a temporal noun without the article. On the absolute \
    reading it modifies the whole clause. On a construct-temporal reading the following finite \
    clause specifies the beginning in question, as in Hosea 1:2. Verse 2 then supplies the scene \
    and the wayyiqtol וַיֹּאמֶר in v. 3 can open the main action. בָּרָא is Qal perfect, third \
    masculine singular, agreeing with אֱלֹהִים. In Biblical Hebrew the active Qal in the sense \
    ‘create’ has a divine subject, as in Isaiah 45:7. The Piel for clearing woodland in Joshua \
    17:15 belongs to a different usage. The two marked objects name heaven and earth."
  secondTempleAndManuscriptEvidence :=
    "The Qumran scroll 4QGenᵇ (4Q2) preserves fragments of the opening. Its consonants supply \
    neither the later Tiberian vowels nor a decision about clause dependence. LXX Genesis 1:1 \
    has ἐν ἀρχῇ ἐποίησεν followed by its subject, then a fresh clause with δέ in v. 2. This \
    gives early evidence for an independent assertion. Compare Holmstedt, VT 58 (2008), \
    56-67, on the relative clause, and Kantor, JBL 144 (2025), on article use in the reading traditions."
  readingVerdicts := [
    { readingId? := none
      readingLabel := "An independent declaration that God created heaven and earth"
      status := .linguisticallyAdmissible
      grammaticalReason := "An adverbial רֵאשִׁית can introduce a finite assertion. Compare \
        מֵרֵאשִׁית in Isaiah 46:10. The Greek translator also understood a main clause." },
    { readingId? := some "R.OT.GEN.1.1-3.ORDERING"
      readingLabel := "A temporal opening to the ordering of the deep"
      status := .linguisticallyAdmissible
      grammaticalReason := "A time noun can govern a clausal complement. With the waters as \
        background in v. 2, the first command concerns light. The age of the waters stays open." },
    { readingId? := some "R.OT.GEN.1.1-3.EX_NIHILO"
      readingLabel := "Creation without antecedent matter"
      status := .linguisticallyConstrained
      grammaticalReason := "This inference takes heaven and earth exhaustively and includes \
        the deep of v. 2 in what God brings into being. The verb identifies the creator while \
        leaving the question of prior material unstated." },
    { readingId? := some "R.PHIL.CG001.R1"
      readingLabel := "בָּרָא itself is pointed as an infinitive construct"
      status := .linguisticallyRuledOut
      grammaticalReason := "The Tiberian form is finite. Genesis 5:1 supplies the contrasting \
        infinitive form בְּרֹא. The temporal analysis of 1:1 can retain its finite verb." }
  ]
  frictionResolutionSummary :=
    "Both parses identify God as creator. An inference to an ultimate ground needs premises \
    about dependence. The formal result explicitly assumes grounding adequacy and well-foundedness."
  formalWitnessTheorem := `DDF.Reality.GroundAndContingency.contingent_reaches_ground

private def exodusName : PhilologicalDossier where
  dossierId := "PHIL.CG.002"
  hingeOrDomain := "Hinge 1, personal fidelity and impersonal selection"
  title := "Exodus 3:14 in the commission of Moses"
  sourceIds := ["SRC.OT.EXOD.3.14"]
  language := .hebrew
  originalPhrase := "אֶהְיֶה אֲשֶׁר אֶהְיֶה"
  transliteration := "ʾehyeh ʾăšer ʾehyeh"
  morphologicalAndSyntacticAnalysis :=
    "Both occurrences of אֶהְיֶה are Qal yiqtol, first common singular, of היה. אֲשֶׁר links \
    the repeated forms. The imperfect allows a prospective ‘I will be’ and, in self-description, \
    ‘I am’. The same form with עִמָּךְ in 3:12 pledges presence with Moses. In 3:14 the quoted \
    first person becomes the sender's self-designation. Verse 15 names YHWH as the God of the \
    ancestors. These shifts distinguish the speaker's self-naming from what Moses tells Israel."
  secondTempleAndManuscriptEvidence :=
    "LXX Exodus 3:12 promises ἔσομαι μετὰ σοῦ. At 3:14 ἐγώ εἰμι ὁ ὤν introduces a masculine \
    singular, substantival present participle, ‘the one who is’. The translator repeats it as \
    the subject of ἀπέσταλκέν με, ‘has sent me’. The present participle leaves timeless \
    immutability an open philosophical question. Philo, Life of Moses 1.75, develops the \
    language of being in his retelling of this very commission."
  readingVerdicts := [
    { readingId? := some "R.OT.EXOD.3.14.PRESENCE"
      readingLabel := "A pledge of faithful presence"
      status := .linguisticallyAdmissible
      grammaticalReason := "The first-person promise of 3:12 gives the repeated yiqtol a \
        prospective reference. Moses can recognize the speaker's identity in the promised rescue." },
    { readingId? := some "R.OT.EXOD.3.14.ASEITY"
      readingLabel := "The speaker exists of himself"
      status := .linguisticallyConstrained
      grammaticalReason := "The Greek name makes an ontological reading natural. Moving from \
        ‘the one who is’ to existence independent of every cause adds a metaphysical premise." },
    { readingId? := none
      readingLabel := "An impersonal principle alone accounts for the name and commission"
      status := .linguisticallyConstrained
      grammaticalReason := "This requires personification across the whole exchange. In both \
        languages a speaker addresses Moses, promises accompaniment and sends him to others." }
  ]
  frictionResolutionSummary :=
    "A self-existent speaker can give a personal pledge. Hinge 1 turns on who undertakes it. \
    The formal witness shows why selecting the same history and preserving the same utterance \
    record can leave authorship of the pledge undecided."
  formalWitnessTheorem :=
    `DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge.Example.source_promise_not_determined_by_selected_record

private def wisdomAcquired : PhilologicalDossier where
  dossierId := "PHIL.CG.003"
  hingeOrDomain := "Wisdom, creation and the identity of the Son"
  title := "Proverbs 8:22-31 and Wisdom's account of her origin"
  sourceIds := ["SRC.OT.PROV.8.22-31", "SRC.NT.JOHN.1.1-18"]
  language := .hebrew
  originalPhrase := "יְהוָה קָנָנִי רֵאשִׁית דַּרְכּוֹ"
  transliteration := "YHWH qānānî rēʾšît darkô"
  morphologicalAndSyntacticAnalysis :=
    "קָנָנִי is Qal perfect, third masculine singular, of קָנָה (qānāh), with a first-person \
    singular object. YHWH acts and Wisdom speaks. Acquisition can result in possession. Eve \
    uses קָנִיתִי at a birth in Genesis 4:1, and קֹנֵה in Genesis 14:19 calls El Elyon maker \
    or possessor of heaven and earth. In Proverbs, רֵאשִׁית דַּרְכּוֹ places Wisdom at the \
    beginning of his course. The repeated חוֹלָלְתִּי, ‘I was brought forth’, in vv. 24-25 \
    gives the verb a generative setting. In vv. 30-31 Wisdom plays and delights beside him. \
    אָמוֹן in v. 30 can designate a skilled artisan or a child in someone's care. The first \
    reading gives Wisdom a part in the work. The second emphasizes intimacy and delight."
  secondTempleAndManuscriptEvidence :=
    "The LXX translator chose ἔκτισέν με, ‘created me’, in v. 22 and γεννᾷ με, ‘begets me’, \
    in v. 25. At v. 30 its ἁρμόζουσα depicts Wisdom fitting things together. Sirach 24:9 \
    likewise puts creation language on Wisdom's lips. The later Arian \
    dispute concerned the speaker's identity. Athanasius, Against the Arians 2.44-47, takes up \
    the Greek wording and refers creation here to the Son's embodied work."
  readingVerdicts := [
    { readingId? := some "R.OT.PROV.8.22-31.PERSONIFICATION"
      readingLabel := "Personified Wisdom tells her own history"
      status := .linguisticallyAdmissible
      grammaticalReason := "The female instructor of 8:1-4 continues in the first person. \
        Birth and play fit the poem's representation of Wisdom as a character." },
    { readingId? := some "R.OT.PROV.8.22-31.CREATED_WISDOM"
      readingLabel := "Wisdom is brought into being before the other works"
      status := .linguisticallyAdmissible
      grammaticalReason := "Birth before the hills supports an origin within the narrated \
        sequence. The Greek aorist ἔκτισεν expressly attributes creation to the Lord." },
    { readingId? := none
      readingLabel := "Arian application of Wisdom's creation to the origin of the Son"
      status := .linguisticallyConstrained
      grammaticalReason := "The Greek supplies the creation verb. Identifying its first-person \
        object with the Son and assigning it to his personal origin are two further decisions." },
    { readingId? := some "R.OT.PROV.8.22-31.ETERNAL_LOGOS"
      readingLabel := "Wisdom beside the creator as a type of the eternal Logos"
      status := .linguisticallyConstrained
      grammaticalReason := "Wisdom's priority and intimacy support the analogy with John 1:1-3. A mediating role draws more \
        support from the artisan reading and ἁρμόζουσα than from the child reading. Eternal generation \
        requires a further identification of Wisdom with the Logos." }
  ]
  frictionResolutionSummary :=
    "The Greek gives the creation reading real lexical support. Applying either creation or \
    eternal generation to the Son requires identifying Wisdom's voice. The model of distinct \
    relations of origin and shared nature supplies one account of the latter interpretation."
  formalWitnessTheorem := `DDF.Reality.GroundAndContingency.relational_unity_noncollapse

private def danielHumanFigure : PhilologicalDossier where
  dossierId := "PHIL.CG.004"
  hingeOrDomain := "Hinge 3, divine prerogative and commissioned rule"
  title := "Daniel 7:13-14 and the service given to the humanlike figure"
  sourceIds := ["SRC.OT.DAN.7.13-14", "SRC.OT.WP.DAN.7.9-10"]
  language := .aramaic
  originalPhrase := "עִם־עֲנָנֵי שְׁמַיָּא כְּבַר אֱנָשׁ אָתֵה הֲוָה … לֵהּ יִפְלְחוּן"
  transliteration := "ʿim-ʿănānê šəmayyāʾ kəbar ʾĕnāš ʾātē hăwā … lēh yipləḥûn"
  morphologicalAndSyntacticAnalysis :=
    "In Dan 7:13 the simile כְּבַר אֱנָשׁ joins comparative preposition כְּ ('like') with \
    construct בַר ('son of') and absolute אֱנָשׁ ('humanity/man'), depicting 'one like a human \
    being'. MT עִם ('with') places the figure with the clouds of heaven (evoking the divine \
    cloud-rider motif, compare Isaiah 19:1). The verbal chain in 7:13-14 distinguishes four \
    separate actions: periphrastic participle אָתֵה הֲוָה ('was coming'), Peal perfect מְטָה \
    ('reached / came up to' the Ancient of Days), Haphel causative 3mp with 3ms object suffix \
    הַקְרְבוּהִי ('they presented / brought him near before him'), and Peil passive יְהִיב \
    ('was given') at 7:14 marking dominion, glory, and kingdom as a conferred grant. לֵהּ is \
    masculine singular ('to him'), and יִפְלְחוּן is Peal imperfect, third masculine plural, of \
    פְּלַח (pəlaḥ), stating that all peoples, nations, and languages serve the recipient."
  secondTempleAndManuscriptEvidence :=
    "Biblical Aramaic spans Daniel 2:4b-7:28, Ezra 4:8-6:18, and Ezra 7:12-26 (alongside the \
    single Aramaic verse Jer 10:11 and two-word place-name in Gen 31:47). The WLC preserves \
    exactly ten verbal forms of פלח in Biblical Aramaic: nine in Daniel (3:12, 14, 17, 18, 28 \
    for service of gods; 6:17, 21 [English 6:16, 20] for service of Daniel's God; 7:14, 27) \
    and one in Ezra (7:24). Token-level recipient and construction checks show that Ezra 7:24's \
    וּפָלְחֵי (masculine plural construct active participle, 'servants of the house of this \
    God') governs an institutional temple complement rather than direct cultic address to a \
    person, while Dan 7:27's singular לֵהּ יִפְלְחוּן leaves the singular recipient open to \
    either the Most High or the collective people of the holy ones. All ten occurrences carry a \
    religious setting, yet recipient identification in Daniel 7 remains exegetically open. At \
    7:13 the textual streams divide on both cloud preposition and Ancient-of-Days relation: MT \
    reads עִם ('with'), Theodotion reads μετά ('with') and ἕως τοῦ παλαιοῦ τῶν ἡμερῶν ('up to \
    the Ancient of Days', marking destination), whereas Old Greek reads ἐπί ('upon' the clouds) \
    and P967 preserves ὡς παλαιὸς ἡμερῶν παρῆν ('was present like an ancient of days', \
    strengthening resemblance to the judge without establishing numerical identity). At 7:14 \
    Old Greek renders יִפְלְחוּן with cultic λατρεύω, while Theodotion uses broader δουλεύσουσιν."
  readingVerdicts := [
    { readingId? := some "R.OT.DAN.7.13-14.HEAVENLY_PREROGATIVE"
      readingLabel := "The figure receives service characteristic of deity"
      status := .linguisticallyAdmissible
      grammaticalReason := "Cloud imagery and universal service converge. In Daniel 3 the \
        recipients of this service are precisely the gods whose worship is at issue." },
    { readingId? := some "R.OT.DAN.7.13-14.COMMISSIONED_AGENT"
      readingLabel := "A ruler commissioned by the heavenly court"
      status := .linguisticallyAdmissible
      grammaticalReason := "In the Aramaic, presentation to the Ancient of Days and the passive grant distinguish giver and \
        recipient. Theodotion also marks the destination. An agency reading must explain the religious \
        character of the honor." },
    { readingId? := some "R.OT.DAN.7.13-14.CORPORATE_HOLY_ONES"
      readingLabel := "The figure represents the holy ones who receive the kingdom"
      status := .linguisticallyAdmissible
      grammaticalReason := "The vision depicts a singular recipient. Its interpretation gives \
        the kingdom to the holy ones in vv. 18 and 27, just as beasts can represent kingdoms." },
    { readingId? := none
      readingLabel := "The service is ordinary political obedience alone"
      status := .linguisticallyConstrained
      grammaticalReason := "Universal dominion gives the service a political dimension. \
        Reducing it to civil allegiance requires explaining the cultic distribution of the verb." }
  ]
  frictionResolutionSummary :=
    "The strongest case for divine prerogative is the kind of service the figure receives. \
    The strongest case for agency is the court's act of giving. Hinge 3 distinguishes shared \
    belief in a creator from the further identification of the commissioned figure."
  formalWitnessTheorem := `DDF.Hinges.CreatorVsCommissionedAgentHinge.identity_commitments

private def wordAtTheBeginning : PhilologicalDossier where
  dossierId := "PHIL.CG.005"
  hingeOrDomain := "Hinge 3, the Word's nature and personal distinction"
  title := "John 1:1-4 and the predicate of the Word"
  sourceIds := ["SRC.NT.JOHN.1.1-18", "SRC.OT.GEN.1.1-3"]
  language := .greek
  originalPhrase := "ὁ λόγος ἦν πρὸς τὸν θεόν, καὶ θεὸς ἦν ὁ λόγος"
  transliteration := "ho logos ēn pros ton theon, kai theos ēn ho logos"
  morphologicalAndSyntacticAnalysis :=
    "The article identifies ὁ λόγος as subject in 1:1c. The fronted θεός is an anarthrous \
    predicate nominative. In 1:1b πρός with the accusative places the Word in relation to God, \
    a relation repeated in v. 2. Colwell (JBL 52, 1933, 12-21) found that predicates judged \
    definite on other grounds often lack the article before the verb. The converse inference \
    fails. Harner (JBL 92, 1973, 75-87, especially 84-85) compares alternative word orders \
    and reads the actual order as primarily qualitative. The predicate says what the Word was. \
    The repeated imperfect ἦν sets the Word at the beginning. The aorist ἐγένετο in v. 3 \
    describes all that came into being through him. At 1:3-4, ὃ γέγονεν can close the creation \
    statement or begin the clause about life, as NA28 punctuates it. Both divisions retain \
    πάντα and οὐδὲ ἕν in the preceding assertion."
  secondTempleAndManuscriptEvidence :=
    "P66 and P75 preserve the order θεὸς ἦν ὁ λόγος. The opening ἐν ἀρχῇ recalls Greek \
    Genesis 1:1. Wisdom 9:1-2 can speak of God making all things by his word and fashioning \
    humanity by his wisdom. That Jewish usage gives an intermediary reading a point of \
    comparison. John's predicate and the exclusion χωρὶς αὐτοῦ … οὐδὲ ἕν add further evidence."
  readingVerdicts := [
    { readingId? := some "R.GA.JOHN1.CREATOR_LOGOS"
      readingLabel := "The Word shares the creator's nature"
      status := .linguisticallyAdmissible
      grammaticalReason := "Qualitative predication preserves the relation in 1:1b. The \
        comprehensive scope of creation through the Word in v. 3 strengthens this reading." },
    { readingId? := some "R.GA.JOHN1.COMMISSIONED_AGENT"
      readingLabel := "The Word is God's preexistent agent"
      status := .linguisticallyConstrained
      grammaticalReason := "πρός and δι᾽ αὐτοῦ sustain distinction and mediation. Assigning \
        the Word an exclusively delegated status also requires an account of θεός and of how \
        everything that came into being did so through him." },
    { readingId? := some "R.PHIL.CG005.R1"
      readingLabel := "John 1:1c explicitly asserts a reversible personal equation with the one named in 1:1b"
      status := .linguisticallyRuledOut
      grammaticalReason := "The articular λόγος is the subject and θεός is its predicate. In 1:1b and v. 2 πρός relates the \
        Word to a personal referent. These clauses give no explicit convertible equation. Anarthrous \
        predicates can be definite, and article placement alone settles neither definiteness nor \
        personal identity." },
    { readingId? := some "R.PHIL.CG005.R2"
      readingLabel := "A crude indefinite ‘a god’ supplied by the missing article itself"
      status := .linguisticallyRuledOut
      grammaticalReason := "Greek has no indefinite article. A bare predicate before the \
        copula also occurs in qualitative and definite predications. Article counting cannot \
        insert a numeral or make the Word one more god in a class." },
    { readingId? := none
      readingLabel := "An indefinite class of lesser divine beings supplied by the interpreter"
      status := .linguisticallyConstrained
      grammaticalReason := "A preverbal predicate can classify a subject, as ‘a prophet’ does \
        in John 4:19. This proposal needs independent evidence for such a class in the prologue \
        and must explain the Word's relation to everything that came into being." },
    { readingId? := some "R.GA.JOHN1.IMPERSONAL_WISDOM"
      readingLabel := "Personified Wisdom acquires a personal embodiment in 1:14"
      status := .linguisticallyConstrained
      grammaticalReason := "Jewish Wisdom poetry supplies a precedent. The reading takes the \
        repeated relation to God figuratively up to the point where the same Word becomes flesh." }
  ]
  frictionResolutionSummary :=
    "Qualitative force strengthens the creator reading while preserving personal distinction. \
    The shared-nature witness models how one nature can belong to distinct persons. The Greek \
    clause supplies neither a count of divine persons nor numerical odds for Hinge 3."
  formalWitnessTheorem := `DDF.Theology.TrinityRelationalOntologyAndSocialAnalogy.one_indivisible_essence

private def uniqueRevealer : PhilologicalDossier where
  dossierId := "PHIL.CG.006"
  hingeOrDomain := "Hinge 3, the unique revealer and the textual form of his title"
  title := "John 1:18 and the witnesses to θεός and υἱός"
  sourceIds := ["SRC.NT.JOHN.1.1-18"]
  language := .greek
  originalPhrase := "μονογενὴς θεός / ὁ μονογενὴς θεός / ὁ μονογενὴς υἱός"
  transliteration := "monogenēs theos / ho monogenēs theos / ho monogenēs huios"
  morphologicalAndSyntacticAnalysis :=
    "The opening Θεόν is the accusative object of seeing. The nominative title names the \
    revealer, resumed by ἐκεῖνος with ἐξηγήσατο. The intervening ὁ ὢν εἰς τὸν κόλπον τοῦ \
    πατρός places him in intimate relation to the Father. The adjective μονογενής combines \
    μονο- (μόνος) and -γενής (compare γένος). Usage establishes ‘only’ or ‘unique of its \
    kind’. In Luke 7:12 it describes an only son. Hebrews 11:17 uses it of Isaac, Abraham's \
    unique son in the line of the promise. Kinship is real in such contexts. The adjective \
    carries no tense and supplies no act of temporal creation. For the range of Greek usage, \
    see Pendrick, NTS 41 (1995), 587-600."
  secondTempleAndManuscriptEvidence :=
    "NA28 prints anarthrous μονογενὴς θεός. P66, א* (Sinaiticus), B (Vaticanus) and C* \
    (Ephraemi) support that form. P75, a corrector of Sinaiticus (א¹) and minuscule 33 support \
    ὁ μονογενὴς θεός. A (Alexandrinus), C³ and much of the later Greek tradition have \
    ὁ μονογενὴς υἱός. Article and noun are separate variants. The contracted sacred names ΘΣ \
    and ΥΣ differ by one letter. The familiar Johannine title ‘only Son’ also offers a route \
    to harmonization. Neither consideration independently fixes the direction of change."
  readingVerdicts := [
    { readingId? := none
      readingLabel := "The earliest recoverable text calls the unique revealer θεός"
      status := .linguisticallyAdmissible
      grammaticalReason := "Both early papyri and the first hands of several majuscules \
        support the noun. Their disagreement over the article leaves that agreement intact." },
    { readingId? := none
      readingLabel := "The original title was ‘the only Son’"
      status := .linguisticallyConstrained
      grammaticalReason := "The υἱός reading is well attested and numerically widespread. \
        Giving it priority requires explaining the early spread of θεός in both article forms." },
    { readingId? := none
      readingLabel := "A unique filial relationship with the Father"
      status := .linguisticallyAdmissible
      grammaticalReason := "The Father's bosom and the language of sonship in 1:14 license \
        a familial sense under either noun. Uniqueness receives its reference from the relation." },
    { readingId? := some "R.PHIL.CG006.R1"
      readingLabel := "μονογενής itself asserts begetting or creation at a point in time"
      status := .linguisticallyRuledOut
      grammaticalReason := "The word is an adjective, distinct from a finite form of γεννάω. \
        Wisdom 7:22 even applies it to the spirit in Wisdom. Supplying an event and dating it \
        would add two pieces of information absent from the word." }
  ]
  frictionResolutionSummary :=
    "The θεός witnesses strengthen the case for a divine designation. Both textual families \
    retain the revealer's relation to the Father. The witness on personal identity distinguishes \
    a shared nature from the identity of the person who reveals."
  formalWitnessTheorem := `DDF.Reality.GroundAndContingency.personal_identity_does_not_factor_through_nature

private def philippianHymn : PhilologicalDossier where
  dossierId := "PHIL.CG.007"
  hingeOrDomain := "Hinge 3, antecedent status, humiliation and exaltation"
  title := "Philippians 2:5-11 and the use of equality with God"
  sourceIds := ["SRC.NT.PHIL.2.5-11", "SRC.OT.ISA.45.5-7", "SRC.OT.GEN.1.26-28"]
  language := .greek
  originalPhrase :=
    "ἐν μορφῇ θεοῦ ὑπάρχων οὐχ ἁρπαγμὸν ἡγήσατο τὸ εἶναι ἴσα θεῷ"
  transliteration := "en morphēi theou hyparchōn ouch harpagmon hēgēsato to einai isa theōi"
  morphologicalAndSyntacticAnalysis :=
    "ὑπάρχων is a present participle. Being in God's form is the circumstance already \
    obtaining when Christ makes his judgment. The double accusative with ἡγήσατο places the \
    articular infinitive τὸ εἶναι ἴσα θεῷ in the object slot and ἁρπαγμόν in the predicate \
    slot. ἴσα functions adverbially with the dative θεῷ. On Roy Hoover's analysis (HTR 64, \
    1971, 95-119), the idiom evaluates an advantage already at one's disposal. Christ declines \
    to exploit his equality. In v. 7 λαβών, ‘taking’, explains how he emptied himself. The \
    reversal in v. 9 has God as the subject who exalts and grants."
  secondTempleAndManuscriptEvidence :=
    "P46, Chester Beatty Biblical Papyrus II, f. 87v, preserves 2:5-11. Hoover compares the \
    related ἅρπαγμα idiom in Heliodorus, Aethiopica 7.20. Its application to Paul's rarer \
    ἁρπαγμός is debated (O'Neill, HTR 81, 1988, 445-449). The bound Isaiah 45:5-7 affirms \
    exclusive deity. The oath comes later in the same oracle, at 45:23. Its Greek \
    ἐμοὶ κάμψει πᾶν γόνυ directs every knee to the speaker. In Philippians 2:10-11 all kneel \
    at Jesus' name and confess his lordship to the Father's glory. At 2:11 P46 and B have \
    ἐξομολογήσηται, the aorist subjunctive governed by ἵνα in the critical text. A and C have \
    the future indicative ἐξομολογήσεται. Both readings retain the confession."
  readingVerdicts := [
    { readingId? := some "R.ER.PHIL2.PREEXISTENT_IDENTITY"
      readingLabel := "Preexistent divine status expressed in the refusal to exploit equality"
      status := .linguisticallyAdmissible
      grammaticalReason := "The participle supplies an antecedent status. On Hoover's reading the \
        idiom concerns an available advantage, and the Isaianic acclamation adds a divine prerogative. \
        The case for preexistence draws on the whole sequence." },
    { readingId? := none
      readingLabel := "Equality is a prize still to be seized under a rival construal of ἁρπαγμός"
      status := .linguisticallyConstrained
      grammaticalReason := "The double accusative predicates ἁρπαγμός of equality with God. Hoover's idiom presupposes an \
        available advantage. Reading the noun as a prize still to be seized requires a different account \
        of that idiom. The syntax identifies the roles and leaves possession open." },
    { readingId? := some "R.ER.PHIL2.ADAM_EXALTATION"
      readingLabel := "An Adamic envoy refuses a prize still to be seized and is exalted"
      status := .linguisticallyConstrained
      grammaticalReason := "The prospective-prize analysis contests Hoover's comparison. \
        It also needs a link between μορφή and the εἰκών of Genesis 1:26. The explicit gift \
        of the name in v. 9 genuinely favors an exaltation reading." },
    { readingId? := some "R.ER.PHIL2.KENOTIC_RELATIONAL"
      readingLabel := "Self-emptying through taking a servant's form"
      status := .linguisticallyAdmissible
      grammaticalReason := "ἑαυτόν is the object of ἐκένωσεν. The participles specify taking \
        a servant's form and entering human likeness. This sustains an account of voluntary \
        humiliation which preserves the subject's identity." }
  ]
  frictionResolutionSummary :=
    "The force of Isaiah's oath falls on the identification of Jesus as the confessed Lord. \
    Exaltation by God and glory to the Father remain features an account of shared identity \
    must explain. The incarnation witness models one subject through genuinely human suffering."
  formalWitnessTheorem := `DDF.Theology.IncarnationTwoNaturesLogicalConsistency.chalcedonian_logical_consistency

private def oneGodOneLord : PhilologicalDossier where
  dossierId := "PHIL.CG.008"
  hingeOrDomain := "Hinge 3, exclusive allegiance and mediation"
  title := "1 Corinthians 8:6 in the language of the Shema"
  sourceIds := ["SRC.NT.1COR.8.6", "SRC.OT.DEUT.6.4-5"]
  language := .greek
  originalPhrase := "εἷς θεὸς ὁ πατήρ … καὶ εἷς κύριος Ἰησοῦς Χριστός … δι᾽ οὗ τὰ πάντα"
  transliteration := "heis theos ho patēr … kai heis kyrios Iēsous Christos … di' hou ta panta"
  morphologicalAndSyntacticAnalysis :=
    "After the many gods and many lords of v. 5, ἀλλ᾽ ἡμῖν introduces two coordinated \
    confessions. Each opens with masculine singular εἷς and identifies its referent in \
    apposition. The Father is the one ἐξ οὗ, ‘from whom’, all things are, and we exist εἰς \
    αὐτόν, ‘for him’. In the edited text Jesus is the one δι᾽ οὗ, ‘through whom’, all things are, and we exist \
    δι᾽ αὐτοῦ. The same τὰ πάντα occurs in both clauses. The change of preposition assigns \
    distinct roles across that common scope."
  secondTempleAndManuscriptEvidence :=
    "The Nash Papyrus (Cambridge MS Or.233) preserves the Hebrew Shema. Deuteronomy 6:4 has \
    יְהוָה אֱלֹהֵינוּ יְהוָה אֶחָד. In the LXX, κύριος ὁ θεὸς ἡμῶν κύριος εἷς ἐστιν puts \
    both titles in one confession. Bauckham, ‘Paul's Christology of Divine Identity’, reads \
    Paul's distribution of θεός and κύριος between Father and Jesus as a reformulation of \
    that confession. Philo, On the Cherubim 125-127, supplies a distinct Jewish parallel for \
    instrumental language about the Logos. P46, f. 47v, and A have δι᾽ οὗ for all things. \
    B reads accusative δι᾽ ὅν, ‘for whose sake’ or ‘because of whom’, there and retains \
    δι᾽ αὐτοῦ for the community. In the Father's clause א initially lacks θεός after εἷς. \
    A corrector supplies θεός."
  readingVerdicts := [
    { readingId? := some "R.ER.1COR8.SHEMA_INCLUSION"
      readingLabel := "Jesus is included within the Shema's identification of the one God"
      status := .linguisticallyAdmissible
      grammaticalReason := "εἷς qualifies each title in a confession of exclusive allegiance. \
        κύριος is the LXX rendering of YHWH in the Shema itself. On Bauckham's reading the \
        second clause locates Jesus within that confession and gives him a role in all creation." },
    { readingId? := some "R.ER.1COR8.SUBORDINATE_AGENT"
      readingLabel := "The one God acts through the one commissioned Lord"
      status := .linguisticallyAdmissible
      grammaticalReason := "In the edited text the Father is the source and διά with the genitive assigns mediation to \
        Jesus for all things and for the community. In B only the latter relation uses the genitive. An \
        agency reading must also account for the repeated ‘one’ and the title κύριος." }
  ]
  frictionResolutionSummary :=
    "The Shema echo gives identity language more weight than διά could carry alone. The \
    prepositions keep an agency reading viable. The Hinge 3 witness distinguishes the evidence \
    for mediation from the evidence for identity without assigning this verse a numerical weight."
  formalWitnessTheorem := `DDF.Hinges.CreatorVsCommissionedAgentHinge.separation_countermodels

private def firstbornOfCreation : PhilologicalDossier where
  dossierId := "PHIL.CG.009"
  hingeOrDomain := "Hinge 3, sovereignty over creation and Wisdom as agent"
  title := "Colossians 1:15-20 and the grounds for calling Christ firstborn"
  sourceIds := ["SRC.NT.COL.1.15-20", "SRC.OT.PROV.8.22-31"]
  language := .greek
  originalPhrase := "πρωτότοκος πάσης κτίσεως, ὅτι ἐν αὐτῷ ἐκτίσθη τὰ πάντα"
  transliteration := "prōtotokos pasēs ktiseōs, hoti en autōi ektisthē ta panta"
  morphologicalAndSyntacticAnalysis :=
    "πρωτότοκος, ‘firstborn’, takes the genitive πάσης κτίσεως. Taken in isolation the \
    genitive can locate a first member within a whole or name the domain of the heir's \
    supremacy. Causal ὅτι in v. 16 gives the author's reason for the title. ἐκτίσθη is an \
    aorist passive with neuter plural subject τὰ πάντα. All things were created in him, \
    including thrones and authorities. The perfect ἔκτισται then describes their standing \
    relation to him as mediator (δι᾽ αὐτοῦ) and goal (εἰς αὐτόν). Verse 17 places him before \
    all things. In v. 18 the more explicit ἐκ τῶν νεκρῶν gives ‘firstborn from the dead’ a \
    resurrection setting, leading into reconciliation through the cross in v. 20."
  secondTempleAndManuscriptEvidence :=
    "Psalm 89:27 (MT 89:28, LXX 88:28) appoints the Davidic king בְּכוֹר, ‘firstborn’, \
    parallel to ‘highest of the kings of the earth’. The LXX has πρωτότοκον with θήσομαι, \
    ‘I will make him’. Royal appointment supplies a precedent for rank. Greek Proverbs 8:22 \
    supplies a different analogy in Wisdom created before the works. In P46, f. 90v ends in \
    1:13 and f. 91r resumes in 1:16. The firstborn title in 1:15 falls in the gap. P46 reads \
    ὅτι πάντα δι᾽ αὐτοῦ in the second half of 1:16. At 1:20 its correction of ΔΙΑ ΤΟΥ to \
    ΔΙ ΑΥΤΟΥ retains the second δι᾽ αὐτοῦ after the reference to the cross."
  readingVerdicts := [
    { readingId? := some "R.ER.COL1.CREATOR_SUPREMACY"
      readingLabel := "The royal firstborn stands over all creation"
      status := .linguisticallyAdmissible
      grammaticalReason := "The royal psalm gives the title to an appointed king. The causal \
        clause in Colossians explains this bearer’s supremacy through the origin of all things \
        in him, through him and for him." },
    { readingId? := some "R.ER.COL1.WISDOM_FIRST_AGENT"
      readingLabel := "The first of created beings mediates the creation of the rest"
      status := .linguisticallyConstrained
      grammaticalReason := "A partitive genitive and the Wisdom analogy support this proposal. \
        It requires restricting the repeated τὰ πάντα to the rest of creation. The Greek gives \
        no explicit exception for the mediator and also calls him the goal of the whole." },
    { readingId? := some "R.PHIL.CG009.R1"
      readingLabel := "‘First-created’ is the expressed lexical title in v. 15"
      status := .linguisticallyRuledOut
      grammaticalReason := "The transmitted adjective is πρωτότοκος. The distinct adjective \
        πρωτόκτιστος would expressly say ‘first-created’. A creature reading has to argue \
        from the genitive and the context for that interpretation." }
  ]
  frictionResolutionSummary :=
    "The causal explanation and the royal comparison favor supremacy. The genitive still \
    affords a first-agent reading at the cost of restricting ‘all things’. The Hinge 3 odds \
    depend on how much better each account predicts this combination of testimony."
  formalWitnessTheorem := `DDF.Hinges.CreatorVsCommissionedAgentHinge.signedOdds_eq

private def romanBenediction : PhilologicalDossier where
  dossierId := "PHIL.CG.010"
  hingeOrDomain := "Hinge 3, divine designation and doxology"
  title := "Romans 9:5 and the attachment of the blessing"
  sourceIds := ["SRC.NT.ROM.9.5"]
  language := .greek
  originalPhrase := "ὁ ὢν ἐπὶ πάντων θεὸς εὐλογητὸς εἰς τοὺς αἰῶνας"
  transliteration := "ho ōn epi pantōn theos eulogētos eis tous aiōnas"
  morphologicalAndSyntacticAnalysis :=
    "The preceding nominative ὁ Χριστός is qualified by τὸ κατὰ σάρκα, marking descent from \
    Israel. The articular masculine singular participle ὁ ὤν can continue in apposition to \
    Χριστός. With a full stop after σάρκα it can instead introduce a fresh subject. Word \
    order favors continuation. In 2 Corinthians 1:3 a free-standing blessing begins \
    Εὐλογητὸς ὁ θεός, whereas Romans 1:25 and 2 Corinthians 11:31 place εὐλογητός later \
    in attached clauses. These are usage parallels for attachment. The position of the \
    adjective by itself does not identify the person blessed."
  secondTempleAndManuscriptEvidence :=
    "Before κατὰ σάρκα, P46 reads ὁ, C reads τά, and A and B read τό. The participial \
    construction that follows still admits different attachments. NA28 prints a comma after \
    σάρκα. Metzger, A Textual Commentary on the Greek New \
    Testament, at Romans 9:5, reports a point after σάρκα in A, B, C and L, from first \
    hands or later correctors. Ancient pointing is sporadic and a point can mark a pause \
    of varying strength. These marks are evidence about readers' phrasing. They do not \
    transmit a uniform authorial sentence boundary."
  readingVerdicts := [
    { readingId? := some "R.ER.ROM9.CHRIST_AS_GOD"
      readingLabel := "Christ is called God over all, blessed forever"
      status := .linguisticallyConstrained
      grammaticalReason := "Continuing with the nearest nominative gives the smoothest \
        attachment and explains the position of εὐλογητός. The predication depends on carrying \
        that subject across the possible pause after σάρκα." },
    { readingId? := some "R.ER.ROM9.FATHER_DOXOLOGY"
      readingLabel := "An independent blessing of God the Father after σάρκα"
      status := .linguisticallyConstrained
      grammaticalReason := "An asyndetic blessing can conclude the catalogue of Israel's \
        privileges with a new subject. Its delayed εὐλογητός is less typical of an independent \
        Pauline blessing, and the reader must infer the shift away from Christ." },
    { readingId? := some "R.ER.ROM9.SPLIT_ACCLAMATION"
      readingLabel := "Christ is over all, followed by a separate blessing of God"
      status := .linguisticallyConstrained
      grammaticalReason := "A break after πάντων keeps ὁ ὤν with Christ and starts a nominal \
        sentence at θεός. This requires a different boundary and a blessing which again places \
        εὐλογητός after its subject." }
  ]
  frictionResolutionSummary :=
    "The syntax favors referring θεός to Christ. The two other attachments use the same \
    words, and the preference is weaker than an unambiguous divine address. Its evidential \
    force in Hinge 3 depends on how the reading bears on the competing identifications."
  formalWitnessTheorem := `DDF.Hinges.CreatorVsCommissionedAgentHinge.exact_discriminating_evidence

private def knowledgeAndGreatness : PhilologicalDossier where
  dossierId := "PHIL.CG.011"
  hingeOrDomain := "Hinge 3, limitation, qualified predication and subordination"
  title := "Mark 13:32 and John 14:28 as evidence of asymmetry"
  sourceIds := ["SRC.NT.SYN.MARK.13.32", "SRC.NT.JA.JOHN.14.15-28", "SRC.HIS.CHALCEDON.451"]
  language := .greek
  originalPhrase := "οὐδὲ ὁ υἱός, εἰ μὴ ὁ πατήρ / ὁ πατὴρ μείζων μού ἐστιν"
  transliteration := "oude ho huios, ei mē ho patēr / ho patēr meizōn mou estin"
  morphologicalAndSyntacticAnalysis :=
    "In Mark, οἶδεν is a perfect form with present sense, ‘knows’. One predicate governs \
    οὐδείς and the οὐδέ series, including the angels and the Son. The topic is the day or \
    hour, and εἰ μή singles out the Father as the exception. In John, μείζων is a nominative \
    comparative predicated of the Father, and μού is the genitive of comparison. Jesus is \
    going to the Father. The final ὅτι clause gives the Father's greatness as a reason for \
    rejoicing. The comparison is real, while its dimension comes from context."
  secondTempleAndManuscriptEvidence :=
    "Sinaiticus and Vaticanus both include the Son in Mark 13:32. The well-known variation \
    over the parallel in Matthew 24:36 is a separate textual question. NA28 prints both the \
    exception in Mark and the comparative in John. At John 14:28 א has ὁ πατήρ μου μείζων μού ἐστιν, \
    with a possessive after πατήρ and a genitive of comparison after μείζων. A and B have \
    only the latter. P66 preserves part of the peace saying in 14:27 and has a lacuna at the \
    comparative in 14:28. The Definition of Chalcedon (451) attributes the properties of two \
    natures to one and the same Son, offering a further way to qualify predication."
  readingVerdicts := [
    { readingId? := some "R.SYN.MARK.13.32.KENOSIS"
      readingLabel := "A genuine limitation in the Son's incarnate life qualified by two natures"
      status := .linguisticallyConstrained
      grammaticalReason := "The plain Greek syntax predicates genuine non-knowledge (οἶδεν) of \
        ὁ υἱός (εἰ μὴ ὁ πατήρ) without stating a two-natures partition in the clause itself; \
        qualifying the predication by nature preserves the verb's plain sense while adding an \
        interpretive distinction beyond the local sentence." },
    { readingId? := some "R.SYN.MARK.13.32.AGENT"
      readingLabel := "The commissioned Son depends on the Father's knowledge"
      status := .linguisticallyAdmissible
      grammaticalReason := "The exception reserves knowledge of this matter to the Father. \
        This supplies direct evidence of epistemic asymmetry at the time of the saying." },
    { readingId? := some "R.JA.JOHN14.ECONOMIC_SUBORDINATION"
      readingLabel := "The Father's greatness concerns the Son's mission and return"
      status := .linguisticallyAdmissible
      grammaticalReason := "The comparative explains why the disciples could rejoice at \
        Jesus' going to the Father. A comparison of standing within that mission fits its setting." },
    { readingId? := some "R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION"
      readingLabel := "The comparison establishes an enduring inequality of nature"
      status := .linguisticallyConstrained
      grammaticalReason := "Rank is a possible dimension of μείζων. Extending the comparison \
        to intrinsic nature for all time requires a premise specifying its dimension and scope." },
    { readingId? := some "R.PHIL.CG011.R1"
      readingLabel := "Mark's verb literally means that the Son knows and merely withholds disclosure"
      status := .linguisticallyRuledOut
      grammaticalReason := "The single predicate οἶδεν concerns knowledge throughout the \
        series. A claim about permission to announce the day would supply a different predicate \
        for the Son and change what the Father's exception singles out." }
  ]
  frictionResolutionSummary :=
    "A creator reading owes an account of real limitation in the one Son. The qualified \
    predications witness permits omniscience through the divine nature and incomplete knowledge \
    through the human nature. A subordinate-agent reading can accept the asymmetry directly."
  formalWitnessTheorem := `DDF.Theology.IncarnationTwoNaturesLogicalConsistency.Frame.qualified_predications

private def hebrewsRadianceAndHeir : PhilologicalDossier where
  dossierId := "PHIL.CG.012"
  hingeOrDomain := "Hinge 3, cosmic sustenance, radiance, and appointed heirship"
  title := "Radiance of glory and sustaining word in Hebrews 1:1-4"
  sourceIds := ["SRC.NT.HEB.1.1-4"]
  language := .greek
  originalPhrase := "ὃς ὢν ἀπαύγασμα τῆς δόξης καὶ χαρακτὴρ τῆς ὑποστάσεως αὐτοῦ, φέρων τε τὰ πάντα τῷ ῥήματι τῆς δυνάμεως αὐτοῦ"
  transliteration := "hos ōn apaugasma tēs doxēs kai charaktēr tēs hypostaseōs autou, pherōn te ta panta tō rhēmati tēs dynameōs autou"
  morphologicalAndSyntacticAnalysis :=
    "Hebrews 1:1-4 unfolds in a single periodic Greek sentence. Verse 2 pairs an aorist verb of \
    appointment (ὃν ἔθηκεν κληρονόμον πάντων, 'whom he appointed heir of all things') with \
    instrumental creation agency (δι᾽ οὗ καὶ ἐποίησεν τοὺς αἰῶνας, 'through whom also he made \
    the ages'). Verse 3 predicates timeless present participles of the Son: ὢν ἀπαύγασμα τῆς \
    δόξης ('being the radiance/effulgence of his glory'), χαρακτὴρ τῆς ὑποστάσεως αὐτοῦ ('exact \
    imprint of his reality/being'), and φέρων τε τὰ πάντα τῷ ῥήματι τῆς δυνάμεως αὐτοῦ \
    ('bearing/sustaining all things by the word of his power'), culminating in enthronement at \
    the right hand of the Majesty and inheriting a name superior to angels (v. 4)."
  secondTempleAndManuscriptEvidence :=
    "P46, Sinaiticus (א), Alexandrinus (A), and Claromontanus (D, 06) solidly attest φέρων \
    ('bearing/sustaining') in v. 3. In Codex Vaticanus (B, 03), the original first hand (B*) \
    wrote φανερῶν ('manifesting'), a corrector changed it to the standard φέρων, and a later \
    hand restored φανερῶν with the famous marginal rebuke ('Fool and knave, leave the old \
    reading alone, do not alter it!'). Wisdom of Solomon 7:26 \
    applies ἀπαύγασμα to personified Wisdom, and Philo uses χαρακτήρ and ὑπόστασις in Logos \
    discussions (De Plantatione 18; De Aeternitate Mundi 88). Consequently, the same Greek \
    period supplies genuine textual ground both for ontological Creator-sustainer identity \
    (reinforced by Heb 1:10-12 applying Ps 102:25-27 to the Son) and for an appointed exalted \
    heir reading anchored in ἔθηκεν (v. 2), δι᾽ οὗ (v. 2), and κεκληρονόμηκεν (v. 4)."
  readingVerdicts := [
    { readingId? := some "R.ER.HEB1.ONTOLOGICAL_RADIANCE"
      readingLabel := "Son shares divine being as eternal radiance, exact imprint, and cosmic sustainer"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in present participles ὤν and φέρων τὰ πάντα, exact-imprint noun \
        χαρακτὴρ τῆς ὑποστάσεως, and the immediately following Psalm 102 Creator address in 1:10-12." },
    { readingId? := some "R.ER.HEB1.APPOINTED_EXALTED_HEIR"
      readingLabel := "Son is appointed heir and instrumental Wisdom-agent enthroned above angels"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Genuinely sustained by aorist appointment ἔθηκεν κληρονόμον (v. 2), instrumental δι᾽ οὗ \
        (v. 2), inherited name κεκληρονόμηκεν (v. 4), and Second Temple Wisdom parallels (Wis 7:26)." }
  ]
  frictionResolutionSummary :=
    "Hebrews 1:1-4 places creator-level cosmic sustenance beside appointed heirship inside one \
    sentence. Both the ontological radiance reading and the appointed-heir reading are admissible \
    at Stage 1 and feed Hinge 3 symmetrically."
  formalWitnessTheorem := `DDF.Hinges.CreatorVsCommissionedAgentHinge.exact_discriminating_evidence

private def revelationThroneWorship : PhilologicalDossier where
  dossierId := "PHIL.CG.013"
  hingeOrDomain := "Hinge 3, exclusive Jewish monotheistic worship and joint cosmic doxology"
  title := "Joint cosmic doxology to God and the Lamb in Revelation 5:11-14"
  sourceIds := ["SRC.NT.REV.5.11-14"]
  language := .greek
  originalPhrase := "τῷ καθημένῳ ἐπὶ τῷ θρόνῳ καὶ τῷ ἀρνίῳ ἡ εὐλογία καὶ ἡ τιμὴ καὶ ἡ δόξα καὶ τὸ κράτος εἰς τοὺς αἰῶνας τῶν αἰώνων"
  transliteration := "tō kathēmenō epi tō thronō kai tō arniō hē eulogia kai hē timē kai hē doxa kai to kratos eis tous aiōnas tōn aiōnōn"
  morphologicalAndSyntacticAnalysis :=
    "Revelation 5:11-14 moves from an angelic sevenfold doxology directed to the Lamb alone \
    (v. 12: ἄξιόν ἐστιν τὸ ἀρνίον τὸ ἐσφαγμένον λαβεῖν ...) to an unrestricted cosmic acclamation \
    by πᾶν κτίσμα ('every creature in heaven and on earth and under the earth and in the sea', \
    v. 13) addressed in coordinated dative directly to τῷ καθημένῳ ἐπὶ τῷ θρόνῳ καὶ τῷ ἀρνίῳ \
    ('to the one seated on the throne and to the Lamb'), followed by the elders falling down and \
    worshiping (ἔπεσαν καὶ προσεκύνησαν, v. 14). Crucially, within the very same apocalypse, \
    angelic messengers twice forbid προσκύνησις directed to themselves with an absolute boundary \
    command: τῷ θεῷ προσκύνησον ('worship God!', Rev 19:10; 22:8-9)."
  secondTempleAndManuscriptEvidence :=
    "Sinaiticus (א), Alexandrinus (A), and uncial 046 firmly attest the joint dative coupling \
    of the Throne-Sitter and the Lamb in v. 13 and the elders' prostration in v. 14 (note that \
    P24 preserves only Rev 5:5-8 and 6:5-8, and Codex Ephraemi C has a lacuna across Rev \
    3:20-5:14, so neither is extant at 5:13; later Byzantine manuscripts expand v. 14 with \
    'him who lives forever and ever', while א and A end concisely with ἔπεσαν καὶ \
    προσεκύνησαν). Across Second Temple Jewish monotheism (Exodus 20:3-5; Isaiah 42:8; Tobit \
    12:16-22; Apocalypse of Zephaniah 6:15; Rev 19:10; 22:9), cosmic cultic worship is reserved \
    exclusively for the Creator. Absorbing Revelation 5:13-14 into a non-Creator agent frame \
    therefore requires introducing an external delegated-worship qualification not stated in \
    the passage itself, accounting for why the Lamb receives worship refused by exalted angels \
    in the same book."
  readingVerdicts := [
    { readingId? := some "R.ER.REV5.JOINT_COSMIC_WORSHIP"
      readingLabel := "Every creature joins in undivided eternal cultic doxology to God and the Lamb"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in universal πᾶν κτίσμα addressing coordinated datives τῷ καθημένῳ \
        ... καὶ τῷ ἀρνίῳ paired with ἔπεσαν καὶ προσεκύνησαν inside a book that forbids angelic \
        proskynesis (Rev 19:10; 22:9)." },
    { readingId? := some "R.ER.REV5.AGENT_CULTIC_EXCEPTION"
      readingLabel := "Commissioned-agent reading qualifying Revelation 5's joint cosmic worship as delegated homage"
      status := .linguisticallyConstrained
      grammaticalReason :=
        "The text applies universal cultic doxology and prostration (προσκύνησις) jointly to the \
        Throne-Sitter and the Lamb without stating a delegated-worship exception in the passage \
        itself, while Revelation twice forbids angelic proskynesis (19:10; 22:8-9); absorbing \
        the scene into a non-Creator agent frame adds an interpretive qualification beyond the \
        local text." }
  ]
  frictionResolutionSummary :=
    "Revelation 5:11-14 supplies unambiguous primary evidence of joint cosmic worship directed to \
    God and the Lamb. At Stage 1, the joint-worship reading is directly sustained by the text \
    while the delegated-worship agent reading remains open as linguistically constrained for \
    Stage 2 comparison."
  formalWitnessTheorem := `DDF.Hinges.CreatorVsCommissionedAgentHinge.exact_discriminating_evidence

private def plinyBithynianHymn : PhilologicalDossier where
  dossierId := "PHIL.CG.014"
  hingeOrDomain := "Hinge 3, independent Roman administrative witness to early Christian worship"
  title := "Antiphonal hymns 'Christo quasi deo' in Pliny the Younger, Epistulae 10.96.7"
  sourceIds := ["SRC.HIS.PLINY.EP.10.96"]
  language := .latin
  originalPhrase := "carmenque Christo quasi deo dicere secum invicem seque sacramento non in scelus aliquod obstringere"
  transliteration := "carmenque Christo quasi deo dicere secum invicem seque sacramento non in scelus aliquod obstringere"
  morphologicalAndSyntacticAnalysis :=
    "Writing as imperial legatus of Pontus-Bithynia to Emperor Trajan around 112 CE, Pliny \
    summarizes testimony extracted from former Christians regarding their pre-dawn weekly \
    assembly (stato die ante lucem convenire): they sing a hymn responsively (carmen ... dicere \
    secum invicem) addressed in the dative to Christ (Christo) qualified by the Latin comparative \
    phrase quasi deo ('as to a god'). The adverbial particle quasi marks Pliny's outsider \
    perspective describing Christian liturgical address in Roman religious terms, immediately \
    preceding their refusal to offer wine and incense before Trajan's statue and the Roman gods \
    (10.96.5-6)."
  secondTempleAndManuscriptEvidence :=
    "Aldus Manutius drew on the lost Paris codex for his 1508 edition of Book 10, including \
    Ep. 10.96. The six Pierpont Morgan leaves (MS M.462, Pi, c. 500 CE, traditionally dated \
    to the sixth century) preserve portions of Books II and III. \
    Tertullian (Apologeticum 2.6-8) summarizes the Bithynian exchange, as does Eusebius \
    (HE 3.33). Pliny \
    provides a strictly independent pagan administrative stream dated c. 112 CE: Christians \
    refused imperial cult sacrifice while singing dawn hymns to Christ as to a deity. At Stage 1, \
    quasi deo admits both divine-identity liturgical worship and an outsider's Roman approximation \
    of exalted-agent veneration, whereas absorbing cultic hymnody to Christ into a non-Creator \
    agent frame requires introducing a delegated-worship qualification not stated in Pliny's \
    letter."
  readingVerdicts := [
    { readingId? := some "R.HIS.PLINY.DIVINE_WORSHIP"
      readingLabel := "Independent Roman witness attests exclusive liturgical hymn worship addressed to Christ by c. 112 CE"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in carmenque Christo quasi deo dicere paired with the same believers' \
        capital refusal to sacrifice to Roman deities or the emperor's image (10.96.5-6)." },
    { readingId? := some "R.HIS.PLINY.EXALTED_AGENT"
      readingLabel := "Outsider Roman phrase 'quasi deo' may reflect pagan assimilation of messianic homage"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Respects the Latin qualifier quasi written by a Roman governor unfamiliar with Jewish \
        monotheistic distinctions between royal homage and divine latreia." },
    { readingId? := some "R.HIS.PLINY.AGENT_CULTIC_EXCEPTION"
      readingLabel := "Commissioned-agent reading qualifying Pliny's 'quasi deo' hymn witness as delegated homage"
      status := .linguisticallyConstrained
      grammaticalReason :=
        "Pliny's letter directly reports responsive dawn hymns addressed Christo quasi deo beside \
        refusal to sacrifice to Roman deities without stating a delegated-worship exception in \
        the passage itself; absorbing this cultic report into a non-Creator agent frame adds an \
        interpretive qualification beyond the local text." }
  ]
  frictionResolutionSummary :=
    "Pliny Ep. 10.96 provides an independent non-Christian stream confirming antiphonal hymns to \
    Christ by c. 112 CE. Both divine-worship and outsider-framing readings stay admissible at \
    Stage 1 while the delegated-worship agent reading remains open as linguistically constrained."
  formalWitnessTheorem := `DDF.Hinges.CreatorVsCommissionedAgentHinge.exact_discriminating_evidence

private def matthewTwentyFourThirtySix : PhilologicalDossier where
  dossierId := "PHIL.CG.015"
  hingeOrDomain := "Hinge 3, epistemic limitation of the Son and synoptic textual criticism"
  title := "The Father alone knows the day and hour (oude ho huios) in Matthew 24:36"
  sourceIds := ["SRC.NT.SYN.MATT.24.36"]
  language := .greek
  originalPhrase := "περὶ δὲ τῆς ἡμέρας ἐκείνης καὶ ὥρας οὐδεὶς οἶδεν, οὐδὲ οἱ ἄγγελοι τῶν οὐρανῶν οὐδὲ ὁ υἱός, εἰ μὴ ὁ πατὴρ μόνος"
  transliteration := "peri de tēs hēmeras ekeinēs kai hōras oudeis oiden, oude hoi angeloi tōn ouranōn oude ho huios, ei mē ho patēr monos"
  morphologicalAndSyntacticAnalysis :=
    "Matthew 24:36 parallels Mark 13:32 with the added adjective μόνος ('alone') qualifying ὁ \
    πατήρ: the single perfect-with-present-sense predicate οἶδεν governs οὐδείς, the angels of \
    heaven, and (in the earliest Alexandrian and Western text) οὐδὲ ὁ υἱός ('nor the Son'), \
    reserving knowledge of the day and hour to the Father alone (εἰ μὴ ὁ πατὴρ μόνος). As in \
    Mark 13:32, the syntax denotes genuine non-knowledge rather than mere refusal to disclose, \
    requiring a Creator model to invoke incarnational kenotic/two-natures qualification while \
    supplying direct epistemic-asymmetry evidence for a commissioned-agent model."
  secondTempleAndManuscriptEvidence :=
    "Unlike Mark 13:32 (where οὐδὲ ὁ υἱός is virtually uncontested), Matthew 24:36 displays a \
    celebrated textual variant: Sinaiticus (א*, corrected out by א^2), Vaticanus (B), Codex \
    Bezae (D), Θ, f^13, and Old Latin witnesses retain οὐδὲ ὁ υἱός, whereas the Byzantine \
    majority (including W, L, and later correctors) omits the clause. Both NA28 and Metzger's \
    Textual Commentary judge inclusion original as the harder reading (lectio difficilior) \
    liable to orthodox doctrinal smoothing (explicitly noted by Jerome, Comm. Matt. 24:36, and \
    Ambrose, De Fide 5.16.193). Notably, even if οὐδὲ ὁ υἱός were omitted, the uncontested \
    qualifier εἰ μὴ ὁ πατὴρ μόνος ('except the Father alone') still isolates the Father."
  readingVerdicts := [
    { readingId? := some "R.SYN.MATT.24.36.KENOSIS"
      readingLabel := "Real incarnate epistemic limitation qualified by a two-natures distinction"
      status := .linguisticallyConstrained
      grammaticalReason :=
        "The plain Greek syntax predicates genuine non-knowledge (οἶδεν) of ὁ υἱός (εἰ μὴ ὁ \
        πατὴρ μόνος) without stating a two-natures partition in the clause itself; qualifying \
        the predication by nature respects the lectio difficilior text while adding an \
        interpretive distinction beyond the local sentence." },
    { readingId? := some "R.SYN.MATT.24.36.AGENT"
      readingLabel := "Knowledge reserved to the Father alone directly reflects commissioned-agent dependence"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in οὐδὲ ὁ υἱός and the emphatic exclusive adjective μόνος attached \
        to ὁ πατήρ, matching the surface syntax of the clause without additional qualification." }
  ]
  frictionResolutionSummary :=
    "Matthew 24:36 reinforces Mark 13:32 with emphatic μόνος and an instructive manuscript \
    history where scribes softened the harder reading. At Stage 1, the direct agent-dependence \
    reading is linguistically admissible while the two-natures kenotic qualification remains \
    open as linguistically constrained for Stage 2 comparison."
  formalWitnessTheorem := `DDF.Theology.IncarnationTwoNaturesLogicalConsistency.Frame.qualified_predications

private def matthewTwentyEightTriadicName : PhilologicalDossier where
  dossierId := "PHIL.CG.016"
  hingeOrDomain := "Hinge 3, singular triadic baptismal name and conferred universal authority"
  title := "Given authority (edothe moi) and the singular Name (eis to onoma) in Matthew 28:18-20"
  sourceIds := ["SRC.NT.MATT.28.18-20"]
  language := .greek
  originalPhrase := "ἐδόθη μοι πᾶσα ἐξουσία ἐν οὐρανῷ καὶ ἐπὶ γῆς ... βαπτίζοντες αὐτοὺς εἰς τὸ ὄνομα τοῦ πατρὸς καὶ τοῦ υἱοῦ καὶ τοῦ ἁγίου πνεύματος"
  transliteration := "edothē moi pasa exousia en ouranō kai epi gēs ... baptizontes autous eis to onoma tou patros kai tou huiou kai tou hagiou pneumatos"
  morphologicalAndSyntacticAnalysis :=
    "Matthew 28:18-20 combines two grammatically striking features within three verses. In v. 18, \
    the divine-passive aorist ἐδόθη μοι πᾶσα ἐξουσία ('all authority in heaven and on earth has \
    been given to me') echoes Daniel 7:14 LXX (ἐδόθη αὐτῷ ἐξουσία), foregrounding conferred \
    messianic rule from the Father. Immediately in v. 19, the baptismal commission uses the \
    singular definite noun εἰς τὸ ὄνομα ('into the single Name') governing three distinct \
    articular genitives coordinated on a single plane: τοῦ πατρὸς καὶ τοῦ υἱοῦ καὶ τοῦ ἁγίου \
    πνεύματος, followed by v. 20's covenant-presence promise ἐγὼ μεθ᾽ ὑμῶν εἰμι ('I am with you', \
    recalling Exod 3:12 and Isa 41:10)."
  secondTempleAndManuscriptEvidence :=
    "Every extant Greek manuscript of Matthew 28:19 (Sinaiticus, Vaticanus, Alexandrinus, \
    Bezae, Washingtonianus) and the early Didache (7.1, 3, c. 100 CE) preserve the singular \
    triadic formula εἰς τὸ ὄνομα τοῦ πατρὸς καὶ τοῦ υἱοῦ καὶ τοῦ ἁγίου πνεύματος. Eusebius \
    sometimes cites a shorter paraphrase ('in my name') in pre-Nicene works while quoting the \
    full triadic text elsewhere (e.g., Contra Marcellum 1.1; Theophania 4.8); no Greek copy \
    omits the triadic clause. Philologically, v. 19's singular shared divine Name paired with \
    v. 20's divine-presence promise sustains high divine-identity Christology, while v. 18's \
    passive ἐδόθη μοι and Daniel 7:14 background genuinely sustain a conferred messianic-rule \
    reading."
  readingVerdicts := [
    { readingId? := some "R.GA.MATT28.19.SHARED_DIVINE_NAME"
      readingLabel := "Singular baptismal Name coordinates Father, Son, and Spirit in shared divine identity and presence"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in singular τὸ ὄνομα governing three coordinated articular genitives \
        plus the divine covenant-presence formula ἐγὼ μεθ᾽ ὑμῶν εἰμι in v. 20." },
    { readingId? := some "R.GA.MATT28.18.CONFERRED_MESSIANIC_RULE"
      readingLabel := "Divine passive 'all authority has been given to me' depicts Danielic conferred messianic agency"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in aorist passive ἐδόθη μοι echoing Daniel 7:14's conferral of \
        dominion upon the Son of Man." }
  ]
  frictionResolutionSummary :=
    "Matthew 28:18-20 juxtaposes conferred Danielic authority with a singular shared triadic Name \
    and unending covenant presence. Both readings stand open at Stage 1 without linguistic \
    pruning."
  formalWitnessTheorem := `DDF.Hinges.CreatorVsCommissionedAgentHinge.exact_discriminating_evidence

private def preNiceneWorshipAndNicaea : PhilologicalDossier where
  dossierId := "PHIL.CG.017"
  hingeOrDomain := "Hinge 3, pre-Nicene epigraphic and patristic worship streams vs. Nicaea 325"
  title := "Polycarp's proskynesis boundary, Alexamenos and Kefar Othnay inscriptions, and Nicene homoousios (325 CE)"
  sourceIds :=
    [ "SRC.HISC.MARTYRIUM.POLYCARPI"
    , "SRC.HISX.ALEXAMENOS.GRAFFITO"
    , "SRC.HISX.KEFAR.OTHNAY.AKEPTOUS"
    , "SRC.HIS.NICAEA.325"
    ]
  language := .greek
  originalPhrase := "τοῦτον μὲν γὰρ υἱὸν ὄντα τοῦ θεοῦ προσκυνοῦμεν / ΑΛΕΞΑΜΕΝΟΣ ΣΕΒΕΤΕ ΘΕΟΝ / ΘΕΩ ΙΥ ΧΩ / ὁμοούσιον τῷ πατρί"
  transliteration := "touton men gar huion onta tou theou proskynoumen / Alexamenos sebete theon / theō Iēsou Christō / homoousion tō patri"
  morphologicalAndSyntacticAnalysis :=
    "Four distinct historical witnesses chart early Christian cultic devotion and its later \
    ontological codification. Martyrdom of Polycarp 17.3 contrasts exclusive cultic worship \
    (προσκυνοῦμεν) directed to Christ as Son of God with reverent love (ἀγαπῶμεν) reserved for \
    martyrs. The Palatine Alexamenos graffito (c. 200 CE) mocks a believer with ΑΛΕΞΑΜΕΝΟΣ \
    ΣΕΒΕΤΕ [σέβεται] ΘΕΟΝ ('Alexamenos worships [his] god') beneath a crucified figure. The \
    third-century Kefar Othnay (Megiddo) mosaic dedicates an eucharistic table ΘΕΩ ΙΥ ΧΩ \
    ('to God Jesus Christ') using standard Christian nomina sacra. Finally, the Creed of Nicaea \
    (325 CE) introduces explicit ontological terminology (θεὸν ἐκ θεοῦ ... ὁμοούσιον τῷ πατρί, \
    'of the same substance with the Father') to exclude Arian creaturehood."
  secondTempleAndManuscriptEvidence :=
    "The Martyrdom of Polycarp survives in Eusebius (HE 4.15) and Greek manuscripts (dated \
    conventionally c. 155-160 CE, though some historians debate third-century editorial shaping). \
    The Alexamenos graffito (Museo Palatino, Rome) and the Kefar Othnay prayer-hall mosaic \
    (excavated by Yotam Tepper and Leah Di Segni, Israel Antiquities Authority, dated c. 230 CE \
    by pottery, coins, and legionary context prior to Constantine) are unedited physical \
    artifacts confirming pre-Nicene divine worship of Christ across hostile Roman graffiti and \
    Christian liturgical space alike. Consequently, reading Nicaea 325 as purely post-325 \
    Hellenistic escalation is constrained by these pre-Nicene witnesses, though the shift from \
    liturgical devotion to philosophical ousia metaphysics remains a live historical debate; \
    similarly, absorbing these cultic witnesses into a non-Creator agent frame requires adding \
    a delegated-worship qualification not stated in the texts or inscriptions themselves."
  readingVerdicts := [
    { readingId? := some "R.HISC.POLYCARP.WORSHIP_BOUNDARY"
      readingLabel := "Smyrnaean witness enforces an exclusive proskynesis boundary between Christ and martyrs"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in the explicit contrast προσκυνοῦμεν vs. ἀγαπῶμεν in Mart. Pol. 17.3 \
        alongside the triadic doxology in 14.3." },
    { readingId? := some "R.HISC.POLYCARP.TEXTUAL_LAYER_CAUTION"
      readingLabel := "Dating and redactional unity of the Martyrdom remain honestly debated in patristic scholarship"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Accurately tracks methodological discussion over possible third-century editorial layers \
        around the mid-second-century core letter." },
    { readingId? := some "R.HISC.POLYCARP.AGENT_CULTIC_EXCEPTION"
      readingLabel := "Commissioned-agent reading qualifying Polycarp's proskynesis boundary as delegated worship"
      status := .linguisticallyConstrained
      grammaticalReason :=
        "Martyrdom of Polycarp 17.3 applies exclusive προσκύνησις to Christ as Son of God while \
        limiting martyrs to ἀγάπη without stating a delegated-worship exception in the passage \
        itself; absorbing this boundary into a non-Creator agent frame adds an interpretive \
        qualification beyond the local text." },
    { readingId? := some "R.HISX.ALEXAMENOS.HOSTILE_DIVINE_WORSHIP_WITNESS"
      readingLabel := "Hostile Roman graffito confirms outsiders recognized Christians worshiped the crucified Jesus as God"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in the Palatine inscription ΑΛΕΞΑΜΕΝΟΣ ΣΕΒΕΤΕ ΘΕΟΝ (c. 200 CE), an \
        unfriendly pre-Nicene material witness." },
    { readingId? := some "R.HISX.ALEXAMENOS.AGENT_CULTIC_EXCEPTION"
      readingLabel := "Commissioned-agent reading qualifying Alexamenos's hostile worship witness as delegated veneration"
      status := .linguisticallyConstrained
      grammaticalReason :=
        "The Palatine inscription directly reads ΑΛΕΞΑΜΕΝΟΣ ΣΕΒΕΤΕ ΘΕΟΝ ('Alexamenos worships \
        [his] god') without indicating any delegated-worship exception in the graffito itself; \
        absorbing this hostile testimony into a non-Creator agent frame adds an interpretive \
        qualification beyond the local inscription." },
    { readingId? := some "R.HISX.KEFAR.OTHNAY.DEDICATORY_DIVINE_ADDRESS"
      readingLabel := "Third-century Megiddo prayer-hall mosaic dedicates its table directly 'to God Jesus Christ'"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in the excavated Greek nomina sacra inscription ΘΕΩ ΙΥ ΧΩ predating \
        Nicaea by nearly a century." },
    { readingId? := some "R.HISX.KEFAR.OTHNAY.AGENT_CULTIC_EXCEPTION"
      readingLabel := "Commissioned-agent reading qualifying Kefar Othnay's 'to God Jesus Christ' mosaic as delegated honor"
      status := .linguisticallyConstrained
      grammaticalReason :=
        "The excavated Megiddo mosaic directly dedicates its table ΘΕΩ ΙΥ ΧΩ ('to God Jesus \
        Christ') without stating a delegated-worship exception in the inscription itself; \
        reconciling this direct divine address with a non-Creator agent frame adds an \
        interpretive qualification beyond the local epigraphic text." },
    { readingId? := some "R.HIS.NICAEA.EXPLICIT_ONTOLOGY"
      readingLabel := "Nicaea 325 codifies pre-existing liturgical divine identity in explicit ontological vocabulary"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Aligns ὁμοούσιον τῷ πατρί with antecedent pre-Nicene worship witnesses including Pliny, \
        Melito, Alexamenos, and Kefar Othnay." },
    { readingId? := some "R.HIS.NICAEA.HELLENISTIC_ESCALATION"
      readingLabel := "Nicaea 325 marks an ontological escalation in Greek metaphysical categories beyond earlier diversity"
      status := .linguisticallyConstrained
      grammaticalReason :=
        "Captures the real terminological innovation of non-biblical ὁμοούσιον while remaining \
        constrained by pre-Nicene divine-worship evidence from c. 112-230 CE." }
  ]
  frictionResolutionSummary :=
    "Physical pre-Nicene epigraphy and patristic liturgy verify divine worship of Christ well \
    before 325 CE while leaving both the explicit-ontology and Hellenistic-escalation assessments \
    of Nicaea openly auditable alongside the linguistically constrained delegated-worship agent \
    readings."
  formalWitnessTheorem := `DDF.Hinges.CreatorVsCommissionedAgentHinge.exact_discriminating_evidence

private def alGhazaliAndUtilitarianTexts : PhilologicalDossier where
  dossierId := "PHIL.CG.018"
  hingeOrDomain := "Comparative philosophical primary texts: willed temporal origination and utilitarian aggregation"
  title := "Al-Ghazali's willed beginning (Tahafut al-Falasifa) and Bentham-Mill aggregate utility"
  sourceIds := ["SRC.HISX.ALGHAZALI.TAHAFUT", "SRC.HISX.BENTHAM.MILL.UTIL"]
  language := .arabic
  originalPhrase := "العالم حادث بإرادة قديمة / the greatest happiness of the greatest number"
  transliteration := "al-ʿālam ḥādiṯ bi-ʾirāda qadīma / the greatest happiness of the greatest number"
  morphologicalAndSyntacticAnalysis :=
    "In Discussion 1 of Tahafut al-Falasifa (c. 1095 CE), al-Ghazali argues that an eternal will \
    (ʾirāda qadīma) can select a finite temporal onset (ḥudūṯ) without requiring an external \
    distinguishing determinant, while Discussion 17 analyzes regular natural sequences as \
    customary divine ordering (ʿāda) rather than logical entailment. In the modern British \
    utilitarian corpus, Jeremy Bentham (Introduction to the Principles of Morals and Legislation, \
    1789, section 1) defines community interest strictly as the arithmetic sum of individual interests, \
    whereas John Stuart Mill (Utilitarianism, 1861, section 2) introduces qualitative distinctions \
    between higher and lower pleasures alongside aggregate welfare."
  secondTempleAndManuscriptEvidence :=
    "Standard critical Arabic editions of al-Ghazali (Bouyges 1927; Marmura 2000) securely \
    transmit both the eternal-will argument for temporal origination and the habitual-course \
    critique of necessary causal connection. Standard critical English editions of Bentham (1789) \
    and Mill (1861) preserve both Bentham's explicit summation formula and Mill's qualitative \
    refinement. Both historical philosophical streams enter DDF profile specifications as explicit \
    declared positions rather than unreviewed labels."
  readingVerdicts := [
    { readingId? := some "R.HISX.ALGHAZALI.TAHAFUT.WILLED_BEGINNING"
      readingLabel := "Eternal will selects a finite temporal beginning without requiring an external trigger"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly reflects al-Ghazali's First Discussion defining eternal will as a capacity \
        distinguishing a thing from its like." },
    { readingId? := some "R.HISX.ALGHAZALI.TAHAFUT.CUSTOMARY_CAUSES"
      readingLabel := "Observed natural regularities reflect habitual sequence rather than logical necessity"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly reflects Discussion 17's critique of necessary connection between observed \
        cause and effect." },
    { readingId? := some "R.HISX.BENTHAM.MILL.UTIL.AGGREGATE_INTEREST"
      readingLabel := "Community welfare is evaluated as the anonymous arithmetic sum of individual utilities"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in Bentham's explicit definition of community interest as the sum \
        of the interests of its several members." },
    { readingId? := some "R.HISX.BENTHAM.MILL.UTIL.QUALITATIVE_UTILITY"
      readingLabel := "Higher qualitative pleasures carry priority over merely quantitative sensation totals"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in Mill's Utilitarianism section 2 distinguishing quality from mere \
        quantity of pleasure." }
  ]
  frictionResolutionSummary :=
    "Reviewing these comparative philosophical primary texts explicitly ensures every non-premise, \
    non-empirical reading declared across all standard DDF and rival profiles passes Stage 1 \
    primary-text review."
  formalWitnessTheorem := `DDF.Reality.GroundAndContingency.contingent_reaches_ground

private def johnFiveLifeAndJudgment : PhilologicalDossier where
  dossierId := "PHIL.CG.019"
  hingeOrDomain := "Hinge 3, shared divine prerogative of life-giving and judgment vs. delegated agency"
  title := "Sovereign life-giving, universal judgment, and equal honor in John 5:17-29"
  sourceIds := ["SRC.NT.JOHN.5.17-29"]
  language := .greek
  originalPhrase :=
    "οὐ δύναται ὁ υἱὸς ποιεῖν ἀφ᾽ ἑαυτοῦ οὐδέν ... ὥσπερ γὰρ ὁ πατὴρ ἐγείρει τοὺς νεκροὺς καὶ ζῳοποιεῖ, οὕτως καὶ ὁ υἱὸς οὓς θέλει ζῳοποιεῖ ... τὴν κρίσιν πᾶσαν δέδωκεν τῷ υἱῷ, ἵνα πάντες τιμῶσι τὸν υἱὸν καθὼς τιμῶσι τὸν πατέρα"
  transliteration :=
    "ou dynatai ho huios poiein aph' heautou ouden ... hōsper gar ho patēr egeirei tous nekrous kai zōopoiei, houtōs kai ho huios hous thelei zōopoiei ... tēn krisin pasan dedōken tōi huiōi, hina pantes timōsi ton huion kathōs timōsi ton patera"
  morphologicalAndSyntacticAnalysis :=
    "Following the Sabbath dispute (v. 17: ὁ πατήρ μου ἕως ἄρτι ἐργάζεται κἀγὼ ἐργάζομαι, \
    provoking the charge of making himself ἴσον ... τῷ θεῷ in v. 18), John 5:19-29 interlaces \
    explicit dependence clauses with divine-level prerogatives inside one speech. On the agency \
    axis, v. 19 states οὐ δύναται ὁ υἱὸς ποιεῖν ἀφ᾽ ἑαυτοῦ οὐδέν ('the Son can do nothing of \
    himself', echoed in v. 30), v. 22 uses the perfect active grant τὴν κρίσιν πᾶσαν δέδωκεν \
    τῷ υἱῷ ('has given all judgment to the Son'), and vv. 26-27 use aorist ἔδωκεν ('granted') \
    for having life in himself and executing judgment as υἱὸς ἀνθρώπου (echoing Daniel 7:13-14). \
    On the divine-prerogative axis, correlative ὥσπερ ... οὕτως parallels the Father's raising \
    of the dead with the Son's sovereign volitional life-giving (οὓς θέλει ζῳοποιεῖ, v. 21; \
    compare Deut 32:39; 1 Sam 2:6; 2 Kgs 5:7), and the purpose clause of v. 23 uses comparative \
    καθώς to mandate matching honor: ἵνα πάντες τιμῶσι τὸν υἱὸν καθὼς τιμῶσι τὸν πατέρα."
  secondTempleAndManuscriptEvidence :=
    "John 5:17-29 is firmly attested without substantive variation affecting either the grant \
    verbs or the equal-honor clause across P66 (c. 200 CE), P75 (early 3rd c.), Sinaiticus (א), \
    Alexandrinus (A), Vaticanus (B), Bezae (D), Washingtonianus (W), and NA28. In Second Temple \
    and rabbinic Judaism, giving life to the dead and universal final judgment are prerogatives \
    reserved to God (Deut 32:39; 2 Kgs 5:7; b. Ta'anit 2a), while Jewish shaliach (authorized \
    envoy) agency idiom and Daniel 7:13-14 supply an established comparative framework for \
    conferred judicial authority. Both grammatical strands coexist verbatim in the earliest text."
  readingVerdicts := [
    { readingId? := some "R.GA.JOHN5.DIVINE_PREROGATIVE"
      readingLabel := "The Son exercises God's life-giving and judicial prerogatives and receives matching honor"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in correlative ὥσπερ ... οὕτως with sovereign volitional οὓς θέλει \
        ζῳοποιεῖ (v. 21), having life ἐν ἑαυτῷ (v. 26), and comparative honor καθὼς τιμῶσι τὸν \
        πατέρα (v. 23)." },
    { readingId? := some "R.GA.JOHN5.DELEGATED_AGENCY"
      readingLabel := "The Father entrusts judgment and life to the dependent Son as his commissioned agent"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly sustained by οὐ δύναται ὁ υἱὸς ποιεῖν ἀφ᾽ ἑαυτοῦ οὐδέν (vv. 19, 30), the \
        giving verbs δέδωκεν (v. 22) and ἔδωκεν (vv. 26-27), and the Danielic Son of Man \
        authorization in v. 27." }
  ]
  frictionResolutionSummary :=
    "John 5:17-29 combines radical filial dependence and explicit divine-grant verbs with \
    sovereign life-giving and equal honor in one discourse. Both divine-prerogative and \
    delegated-agency readings stand open at Stage 1."
  formalWitnessTheorem := `DDF.Hinges.CreatorVsCommissionedAgentHinge.exact_discriminating_evidence

private def johnEightBeforeAbraham : PhilologicalDossier where
  dossierId := "PHIL.CG.020"
  hingeOrDomain := "Hinge 3, absolute ego eimi self-declaration vs. preexistent envoy priority"
  title := "Absolute present ego eimi before Abraham's coming to be in John 8:58"
  sourceIds := ["SRC.NT.JOHN.8.58"]
  language := .greek
  originalPhrase := "ἀμὴν ἀμὴν λέγω ὑμῖν, πρὶν Ἀβραὰμ γενέσθαι ἐγὼ εἰμί"
  transliteration := "amēn amēn legō hymin, prin Abraam genesthai egō eimi"
  morphologicalAndSyntacticAnalysis :=
    "Following the doubled solemn opening ἀμὴν ἀμὴν λέγω ὑμῖν, the temporal clause πρὶν Ἀβραὰμ \
    γενέσθαι pairs accusative subject Ἀβραάμ with the aorist middle infinitive γενέσθαι (of \
    γίνομαι, 'come into being / be born'), contrasting sharply with the main clause's emphatic \
    present active indicative ἐγὼ εἰμί ('I am') lacking any expressed predicate complement and \
    avoiding the past imperfect ἤμην. Lexically and syntactically, this absolute ἐγὼ εἰμί echoes \
    the LXX rendering of YHWH's Hebrew self-declaration אֲנִי הוּא in Deuteronomy 32:39 and \
    Isaiah 41:4, 43:10, 46:4, and 48:12 (as well as John 8:24, 28), reinforced narratively by \
    the listeners taking up stones in v. 59. Yet Greek syntax also allows a present tense after \
    a πρίν clause to denote existence continuing from before a past landmark into the present \
    (compare LXX Ps 89:2 / MT 90:2), and v. 57's question about age and seeing Abraham frames a \
    temporal priority claim that a preexistent-envoy reading can accommodate."
  secondTempleAndManuscriptEvidence :=
    "P66 (c. 200 CE), P75 (early 3rd c.), Sinaiticus (א), Alexandrinus (A, extant from John \
    8:53 onward), Vaticanus (B), Washingtonianus (W), and NA28 solidly attest the exact wording \
    πρὶν Ἀβραὰμ γενέσθαι ἐγὼ εἰμί. (Old Syriac Sinaiticus translates the present idiomatically \
    into Aramaic/Syriac temporal phrasing 'I have been', illustrating translational ambiguity \
    rather than a competing Greek archetype.) Second Temple Jewish texts attest both absolute \
    divine self-declarations in LXX Isaiah and preexistent figures (such as Wisdom or heavenly \
    envoys) existing before the patriarchs, leaving both readings linguistically live."
  readingVerdicts := [
    { readingId? := some "R.GA.JOHN8.58.DIVINE_SELF_IDENTIFICATION"
      readingLabel := "Absolute present ἐγὼ εἰμί contrasted with Abraham's γενέσθαι evokes YHWH's Isaianic self-declaration"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in the stark verb contrast γενέσθαι vs. unpredicated present ἐγὼ \
        εἰμί, LXX Isaiah parallels (41:4; 43:10; 48:12), the preceding absolute sayings in \
        8:24, 28, and the immediate stoning response in 8:59." },
    { readingId? := some "R.GA.JOHN8.58.PREEXISTENT_AGENT"
      readingLabel := "The saying asserts antecedent existence prior to Abraham as a preexistent emissary"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Sustained by the temporal question in v. 57 ('not yet fifty years old') and Greek \
        idiom allowing present tense after πρίν to express enduring antecedent existence without \
        explicitly naming the Creator." }
  ]
  frictionResolutionSummary :=
    "John 8:58's contrast between γενέσθαι and unpredicated ἐγὼ εἰμί strongly evokes LXX divine \
    self-naming while remaining syntactically compatible with preexistent priority over Abraham. \
    Both readings pass Stage 1 openly into Hinge 3."
  formalWitnessTheorem := `DDF.Hinges.CreatorVsCommissionedAgentHinge.exact_discriminating_evidence

private def johnTenFatherAndSonOne : PhilologicalDossier where
  dossierId := "PHIL.CG.021"
  hingeOrDomain := "Hinge 3, neuter hen unity, indestructible keeping, and Psalm 82 citation"
  title := "Father and Son are one (hen esmen) and mutual indwelling in John 10:28-38"
  sourceIds := ["SRC.NT.JOHN.10.28-38"]
  language := .greek
  originalPhrase :=
    "ἐγὼ καὶ ὁ πατὴρ ἕν ἐσμεν ... ἵνα γνῶτε καὶ γινώσκητε ὅτι ἐν ἐμοὶ ὁ πατὴρ κἀγὼ ἐν τῷ πατρί"
  transliteration :=
    "egō kai ho patēr hen esmen ... hina gnōte kai ginōskēte hoti en emoi ho patēr kagō en tōi patri"
  morphologicalAndSyntacticAnalysis :=
    "In John 10:30, the coordinated personal subjects ἐγὼ καὶ ὁ πατήρ govern the first-person \
    plural verb ἐσμεν ('we are') with the neuter singular predicate numeral ἕν ('one unity / \
    one thing'), rather than masculine εἷς ('one person'). The plural verb preserves personal \
    distinction while neuter ἕν predicates unity. Immediately preceding vv. 28-29 ground that \
    unity in shared indestructible keeping of the sheep (οὐχ ἁρπάσει τις αὐτὰ ἐκ τῆς χειρός \
    μου / ἐκ τῆς χειρὸς τοῦ πατρός, echoing Deut 32:39 and Isa 43:13) and granting eternal life, \
    prompting the blasphemy charge of v. 33 (ποιεῖς σεαυτὸν θεόν). In vv. 34-38, however, Jesus \
    answers by citing Psalm 82:6 (θεοί ἐστε, LXX 81:6) in an a fortiori argument, calling \
    himself the one whom the Father consecrated and sent (ὃν ὁ πατὴρ ἡγίασεν καὶ ἀπέστειλεν, \
    v. 36), and appealing to shared works and reciprocal indwelling (ἐν ἐμοὶ ὁ πατὴρ κἀγὼ ἐν \
    τῷ πατρί, v. 38; compare relational ἕν in John 17:11, 21-22)."
  secondTempleAndManuscriptEvidence :=
    "P66, P75, Sinaiticus (א), Alexandrinus (A), Vaticanus (B), Bezae (D), Washingtonianus (W), \
    and NA28 uniformly attest ἐγὼ καὶ ὁ πατὴρ ἕν ἐσμεν in v. 30 and the reciprocal indwelling \
    formula in v. 38. Verse 29 exhibits a well-known gender variant: NA28 prints neuter ὃ \
    δέδωκέν μοι πάντων μεῖζόν ἐστιν ('what my Father has given me is greater than all', \
    following B* and Latin witnesses), whereas א, W, and Byzantine witnesses read masculine ὃς \
    δέδωκέν μοι πάντων μείζων ἐστίν ('my Father, who has given them to me, is greater than \
    all'), with P66 and A showing mixed gender forms; neither variant alters v. 30. Qumran \
    11QMelchizedek (11Q13) independently confirms active Second Temple Jewish debate over \
    Psalm 82's divine-assembly language."
  readingVerdicts := [
    { readingId? := some "R.GA.JOHN10.30.SHARED_DIVINE_IDENTITY"
      readingLabel := "Indestructible keeping, giving eternal life, and reciprocal indwelling express shared divine identity"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in parallel hand-of-God keeping (vv. 28-29), giving eternal life, \
        neuter ἕν preserving distinction within unity (v. 30), and mutual indwelling (v. 38)." },
    { readingId? := some "R.GA.JOHN10.30.UNITY_OF_ACTION"
      readingLabel := "Neuter ἕν, Psalm 82:6, and being consecrated and sent express functional unity of mission"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly sustained by plural ἐσμεν with neuter ἕν (compare John 17:11, 21), the \
        consecrated-and-sent language of v. 36 (ἡγίασεν καὶ ἀπέστειλεν), and appeal to shared \
        works in vv. 37-38." }
  ]
  frictionResolutionSummary :=
    "John 10:28-38 anchors ἕν ἐσμεν both in divine keeping power and mutual indwelling and in \
    a Psalm 82 sent-agent rejoinder. Both shared-identity and unity-of-action readings stand \
    admissible at Stage 1."
  formalWitnessTheorem := `DDF.Theology.TrinityRelationalOntologyAndSocialAnalogy.one_indivisible_essence

private def johnTwentyThomasConfession : PhilologicalDossier where
  dossierId := "PHIL.CG.022"
  hingeOrDomain := "Hinge 3, direct vocative divine address to the risen Jesus"
  title := "Thomas's direct confession (ho kyrios mou kai ho theos mou) in John 20:28"
  sourceIds := ["SRC.NT.JOHN.20.28"]
  language := .greek
  originalPhrase := "ἀπεκρίθη Θωμᾶς καὶ εἶπεν αὐτῷ· ὁ κύριός μου καὶ ὁ θεός μου"
  transliteration := "apekrithē Thōmas kai eipen autōi: ho kyrios mou kai ho theos mou"
  morphologicalAndSyntacticAnalysis :=
    "The narrative introduction ἀπεκρίθη Θωμᾶς καὶ εἶπεν αὐτῷ ('Thomas answered and said to him') \
    explicitly binds the utterance via dative αὐτῷ to the risen Jesus standing before Thomas, \
    blocking attempts to divert the exclamation away from Jesus as an undirected oath. Both \
    ὁ κύριός μου and ὁ θεός μου are articular nominatives functioning as direct vocative \
    address, each carrying its own definite article and possessive pronoun μου coordinated by \
    καί (matching LXX covenant prayer idiom in Ps 34:23 / MT 35:23, ὁ θεός μου καὶ ὁ κύριός \
    μου). In the Gospel's structure, v. 28 forms an inclusio with θεὸς ἦν ὁ λόγος (1:1) and \
    μονογενὴς θεός (1:18), and Jesus accepts Thomas's confession without rebuke in v. 29. \
    Interpreting ὁ θεός μου as a representative title for the unique bearer of the Father's \
    presence draws contextual support from John 14:9 and Jesus' own phrase θεόν μου καὶ θεὸν \
    ὑμῶν in 20:17, yet adds a representational qualification not expressed inside v. 28 itself."
  secondTempleAndManuscriptEvidence :=
    "Sinaiticus (א), Alexandrinus (A), Vaticanus (B), Washingtonianus (W), and NA28 unanimously \
    attest ἀπεκρίθη Θωμᾶς καὶ εἶπεν αὐτῷ· ὁ κύριός μου καὶ ὁ θεός μου (note that P75 ends in \
    John 15 and is not extant for John 20, while P66 preserves only fragmentary leaves in \
    John 20). Beyond LXX Psalm 34:23, contemporary Roman imperial usage attested in Suetonius \
    (Domitian 13.2, Dominus et Deus noster) underscores the sovereign religious weight carried \
    by pairing 'Lord' and 'God' in late first-century Mediterranean discourse."
  readingVerdicts := [
    { readingId? := some "R.GA.JOHN20.28.DIVINE_ADDRESS"
      readingLabel := "Thomas directly confesses the risen Jesus as his Lord and his God"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in speech-addressee dative εἶπεν αὐτῷ governing both articular \
        nominatives of address (ὁ κύριός μου καὶ ὁ θεός μου), unrebuked in v. 29 and forming \
        an inclusio with John 1:1 and 1:18." },
    { readingId? := some "R.GA.JOHN20.28.REPRESENTATIVE_TITLE"
      readingLabel := "Thomas applies ὁ θεός μου to Jesus as the representative bearer of the Father's presence"
      status := .linguisticallyConstrained
      grammaticalReason :=
        "Draws genuine intra-Gospel motivation from John 14:9 and Jesus calling the Father \
        θεόν μου in 20:17, yet remains linguistically constrained because v. 28 itself addresses \
        ὁ θεός μου directly to Jesus (αὐτῷ) without stating a representative-title qualification." }
  ]
  frictionResolutionSummary :=
    "John 20:28 supplies the Fourth Gospel's clearest direct vocative address of θεός to Jesus. \
    The direct divine-address reading is admissible at Stage 1, while the representative-title \
    reading remains open as linguistically constrained for Stage 2 comparison."
  formalWitnessTheorem := `DDF.Hinges.CreatorVsCommissionedAgentHinge.exact_discriminating_evidence

private def markTwoForgivingSins : PhilologicalDossier where
  dossierId := "PHIL.CG.023"
  hingeOrDomain := "Hinge 3, Son of Man authority to forgive sins on earth vs. delegated agency"
  title := "Forgiving sins on earth (aphienai hamartias) and the scribes' question in Mark 2:5-12"
  sourceIds := ["SRC.NT.MARK.2.5-12"]
  language := .greek
  originalPhrase :=
    "τίς δύναται ἀφιέναι ἁμαρτίας εἰ μὴ εἷς ὁ θεός; ... ἵνα δὲ εἰδῆτε ὅτι ἐξουσίαν ἔχει ὁ υἱὸς τοῦ ἀνθρώπου ἀφιέναι ἁμαρτίας ἐπὶ τῆς γῆς"
  transliteration :=
    "tis dynatai aphienai hamartias ei mē heis ho theos? ... hina de eidēte hoti exousian echei ho huios tou anthrōpou aphienai hamartias epi tēs gēs"
  morphologicalAndSyntacticAnalysis :=
    "In Mark 2:5, Jesus pronounces present passive indicative ἀφίενταί σου αἱ ἁμαρτίαι ('your \
    sins are forgiven'), a form often read as a passivum divinum leaving God implicit as agent. \
    In v. 7, however, the scribes treat Jesus' pronouncement as blasphemy (βλασφημεῖ), invoking \
    Shema-echoing exclusivity: τίς δύναται ἀφιέναι ἁμαρτίας εἰ μὴ εἷς ὁ θεός; ('who can \
    forgive sins except the one God?'; compare Exod 34:7; Isa 43:25). Rather than disclaiming \
    personal prerogative, Jesus responds in v. 10 with an active authority claim for the \
    Danielic title ὁ υἱὸς τοῦ ἀνθρώπου: ἐξουσίαν ἔχει ... ἀφιέναι ἁμαρτίας ἐπὶ τῆς γῆς \
    ('has authority to forgive sins on earth'), linking the unseen remission to the public \
    healing of v. 11. At the same time, the passive voice in v. 5, the jurisdiction noun \
    ἐξουσία (often denoting conferred authority, compare Dan 7:14 LXX and Matt 9:8), the \
    qualifier ἐπὶ τῆς γῆς, and the crowd's closing doxology to God (v. 12) genuinely sustain \
    a delegated-agency reading."
  secondTempleAndManuscriptEvidence :=
    "Mark 2:5-12 is solidly attested across Sinaiticus (א), Alexandrinus (A), Vaticanus (B), \
    Ephraemi (C), Bezae (D), Washingtonianus (W), and NA28 (note that P45 begins in Mark at \
    4:36 and is not extant here). Minor variants include present passive ἀφίενται in א, B, and \
    NA28 against later perfect ἀφέωνται in v. 5, and the position of ἐπὶ τῆς γῆς after ἀφιέναι \
    ἁμαρτίας (B, A, C, W, NA28) versus before it (א, D) in v. 10; neither alters the debate. \
    Among Second Temple texts, the Qumran Aramaic Prayer of Nabonidus (4Q242, frags. 1-3 line 4) \
    preserves the surviving sequence וחטאי שבק לה גזר ('and my sins a diviner remitted for him' \
    or 'and he [God] remitted my sins through a diviner', with the grammatical subject of שבק \
    actively disputed between God and the Jewish diviner גזר), highlighting both the rarity and \
    the real Jewish background of mediated-forgiveness discussions."
  readingVerdicts := [
    { readingId? := some "R.GA.MARK2.DIVINE_PREROGATIVE"
      readingLabel := "The healing vindicates the Son of Man's direct exercise of God's exclusive prerogative to forgive sins"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in the scribes' uncontested premise (εἰ μὴ εἷς ὁ θεός, v. 7) met by \
        Jesus claiming active present authority (ἐξουσίαν ἔχει ... ἀφιέναι ἁμαρτίας, v. 10) \
        rather than clarifying himself as a mere prophetic announcer." },
    { readingId? := some "R.GA.MARK2.DELEGATED_AGENCY"
      readingLabel := "God delegates earthly authority to the Son of Man to pronounce divine forgiveness"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Genuinely sustained by the passive declaration ἀφίενται (v. 5), the Danielic conferral \
        register of ἐξουσία ... ἐπὶ τῆς γῆς (v. 10; compare Matt 9:8), and the crowd glorifying \
        God in v. 12." }
  ]
  frictionResolutionSummary :=
    "Mark 2:5-12 juxtaposes the scribes' monotheistic exclusivity premise with the Son of Man's \
    active authority on earth and the crowd's praise of God. Both divine-prerogative and \
    delegated-agency readings pass Stage 1 openly."
  formalWitnessTheorem := `DDF.Hinges.CreatorVsCommissionedAgentHinge.exact_discriminating_evidence

private def titusTwoGreatGodAndSavior : PhilologicalDossier where
  dossierId := "PHIL.CG.024"
  hingeOrDomain := "Hinge 3, Granville Sharp single-article syntax vs. dual-referent Pastoral phrasing"
  title := "Single-article syntax (tou megalou theou kai soteros) in Titus 2:13"
  sourceIds := ["SRC.NT.TITUS.2.13"]
  language := .greek
  originalPhrase :=
    "προσδεχόμενοι τὴν μακαρίαν ἐλπίδα καὶ ἐπιφάνειαν τῆς δόξης τοῦ μεγάλου θεοῦ καὶ σωτῆρος ἡμῶν Ἰησοῦ Χριστοῦ"
  transliteration :=
    "prosdechomenoi tēn makarian elpida kai epiphaneian tēs doxēs tou megalou theou kai sōtēros hēmōn Iēsou Christou"
  morphologicalAndSyntacticAnalysis :=
    "The participle προσδεχόμενοι governs two coordinated feminine accusative nouns (ἐλπίδα καὶ \
    ἐπιφάνειαν) followed by the genitive chain τῆς δόξης τοῦ μεγάλου θεοῦ καὶ σωτῆρος ἡμῶν \
    Ἰησοῦ Χριστοῦ. Three grammatical parses compete in primary scholarship. First, on the \
    single-referent Granville Sharp parse, a single definite article τοῦ governs two singular, \
    personal, non-proper genitive substantives linked by καί (μεγάλου θεοῦ and σωτῆρος), binding \
    both nouns to one referent named in apposition as Ἰησοῦ Χριστοῦ ('our great God and Savior \
    Jesus Christ'; D. B. Wallace, 2009; compare 2 Pet 1:1), reinforced by Pastoral usage applying \
    ἐπιφάνεια ('appearing') solely to Christ (2 Tim 1:10; 4:1, 8; 1 Tim 6:14). Second, on the \
    dual-referent split parse ('of the great God and of our Savior Jesus Christ'), τοῦ μεγάλου \
    θεοῦ names God the Father while σωτῆρος ἡμῶν Ἰησοῦ Χριστοῦ names Christ, appealing to \
    Pastoral salutations distinguishing God and Christ (Titus 1:4; 3:4-6) at the cost of \
    overriding the single shared article. Third, on the glory-apposition parse (proposed by \
    F. J. A. Hort, discussed by E. Abbot, and adopted by G. D. Fee and P. H. Towner), Ἰησοῦ \
    Χριστοῦ stands in remote apposition to τῆς δόξης (or to the whole genitive phrase headed by \
    δόξης): God the Father remains the single referent of τοῦ μεγάλου θεοῦ καὶ σωτῆρος ἡμῶν, \
    while Jesus Christ is the Glory who appears ('the appearing of the Glory of our great God \
    and Savior, namely Jesus Christ'). This third parse preserves both the single shared article \
    and Christ as the appearing figure, while facing M. J. Harris's syntactic objection against \
    remote appositional attachment across the intervening genitive chain."
  secondTempleAndManuscriptEvidence :=
    "Title-construction witnesses and final-name variation must be recorded separately, and this \
    dossier restricts individual manuscript citations at 2:13 to witnesses verified directly from \
    the CNTR collation. The title clause τοῦ μεγάλου θεοῦ καὶ σωτῆρος ἡμῶν is stable without \
    syntactic variation across the directly collated early uncial Pastoral witnesses Codex \
    Sinaiticus (א, 01), Codex Alexandrinus (A, 02), and Codex Ephraemi Rescriptus (C, 04), and \
    stands in the critical edition NA28 (which is an edition rather than a manuscript; P46 and \
    Vaticanus B lack the Pastoral Epistles, and P32 preserves only Titus 1:11-15 and 2:3-8 so \
    is not extant at 2:13). By contrast, the final-name order varies across these collated \
    early uncials: Codex Sinaiticus's first hand (א*, 01) reads Χριστοῦ Ἰησοῦ, whereas Codex \
    Alexandrinus (A, 02) and Codex Ephraemi Rescriptus (C, 04) read Ἰησοῦ Χριστοῦ; later \
    corrector hands and uncollated witnesses are not cited individually here. Hellenistic royal \
    and civic inscriptions (including Ptolemaic and Roman imperial honorifics) frequently \
    combine μέγας θεὸς καὶ σωτήρ under one article for a single ruler or deity, giving the \
    single-referent title construction direct contemporary Greek epigraphic support."
  readingVerdicts := [
    { readingId? := some "R.ER.TITUS2.SHARP_SINGLE_REFERENT"
      readingLabel := "Single-article TSKS syntax identifies Jesus Christ as 'our great God and Savior'"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in single article τοῦ binding singular personal non-proper nouns \
        μεγάλου θεοῦ καὶ σωτῆρος in immediate apposition to Ἰησοῦ Χριστοῦ, reinforced by exclusive \
        Christological use of ἐπιφάνεια in the Pastoral Epistles and Hellenistic epigraphic \
        parallels." },
    { readingId? := some "R.ER.TITUS2.DUAL_REFERENT_GLORY"
      readingLabel := "Dual-referent split reading separates the great God (Father) from our Savior Jesus Christ"
      status := .linguisticallyConstrained
      grammaticalReason :=
        "Draws contextual motivation from Pastoral salutations separating God and Christ \
        (Titus 1:4; 3:4-6), yet remains linguistically constrained because it divides the two \
        titles across a single shared article τοῦ in a personal singular TSKS construction and \
        works against the Pastoral pattern applying ἐπιφάνεια solely to Christ." },
    { readingId? := some "R.ER.TITUS2.CHRIST_AS_GLORY"
      readingLabel := "Glory-apposition reading attaches Ἰησοῦ Χριστοῦ remotely to τῆς δόξης while reserving 'great God and Savior' for the Father"
      status := .linguisticallyConstrained
      grammaticalReason :=
        "Preserves both the single shared article τοῦ on the Father and Christ as the appearing \
        figure (Hort, Abbot, Fee, Towner), yet remains linguistically constrained because remote \
        apposition of Ἰησοῦ Χριστοῦ back to τῆς δόξης (or the δόξης phrase) across τοῦ μεγάλου \
        θεοῦ καὶ σωτῆρος ἡμῶν incurs genuine syntactic distance cost (Harris)." }
  ]
  frictionResolutionSummary :=
    "Titus 2:13's stable title clause across directly collated early uncials (with separate \
    final-name order variation between א* Χριστοῦ Ἰησοῦ and A, C Ἰησοῦ Χριστοῦ) favors the \
    single-referent TSKS reading, while both the dual-referent split reading and the \
    glory-apposition reading (Hort, Fee, Towner) remain open as linguistically constrained rivals \
    for Stage 2 comparison."
  formalWitnessTheorem := `DDF.Hinges.CreatorVsCommissionedAgentHinge.exact_discriminating_evidence

private def revelationOneFirstAndLast : PhilologicalDossier where
  dossierId := "PHIL.CG.025"
  hingeOrDomain := "Hinge 3, transfer of YHWH's Isaianic First-and-Last title and sovereign keys"
  title := "Alpha and Omega, First and Last, and keys of Death and Hades in Revelation 1:8-18"
  sourceIds := ["SRC.NT.REV.1.8-18"]
  language := .greek
  originalPhrase :=
    "Ἐγώ εἰμι τὸ ἄλφα καὶ τὸ ὦ, λέγει κύριος ὁ θεός ... ἐγώ εἰμι ὁ πρῶτος καὶ ὁ ἔσχατος, καὶ ὁ ζῶν, καὶ ἐγενόμην νεκρὸς καὶ ἰδοὺ ζῶν εἰμι εἰς τοὺς αἰῶνας τῶν αἰώνων καὶ ἔχω τὰς κλεῖς τοῦ θανάτου καὶ τοῦ ᾅδου"
  transliteration :=
    "Egō eimi to alpha kai to ō, legei kyrios ho theos ... egō eimi ho prōtos kai ho eschatos, kai ho zōn, kai egenomēn nekros kai idou zōn eimi eis tous aiōnas tōn aiōnōn kai echō tas kleis tou thanatou kai tou hadou"
  morphologicalAndSyntacticAnalysis :=
    "Revelation 1 pairs two emphatic ἐγώ εἰμι self-declarations across its opening vision. In \
    v. 8, κύριος ὁ θεός ... ὁ παντοκράτωρ declares Ἐγώ εἰμι τὸ ἄλφα καὶ τὸ ὦ. In vv. 17-18, \
    the 'one like a son of man' (v. 13, blending Daniel 7:13 with the Ancient of Days' white \
    hair from Daniel 7:9 in v. 14) speaks the exact monotheistic Isaianic self-designation of \
    YHWH: ἐγώ εἰμι ὁ πρῶτος καὶ ὁ ἔσχατος, καὶ ὁ ζῶν ('I am the First and the Last, and the \
    Living One', rendering Hebrew אֲנִי רִאשׁוֹן וַאֲנִי אַחֲרוֹן of Isa 44:6 and 48:12, later \
    combined explicitly with τὸ ἄλφα καὶ τὸ ὦ for the coming Christ in Rev 22:13). Immediately \
    after the divine title ὁ ζῶν, the aorist middle indicative καὶ ἐγενόμην νεκρός ('and I \
    became dead') joins historical human death to eternal divine life (ζῶν εἰμι εἰς τοὺς \
    αἰῶνας τῶν αἰώνων) and sole jurisdiction over Death and Hades (ἔχω τὰς κλεῖς τοῦ θανάτου \
    καὶ τοῦ ᾅδου; compare Deut 32:39; 1 Sam 2:6; Wis 16:13)."
  secondTempleAndManuscriptEvidence :=
    "Sinaiticus (א, 01), Alexandrinus (A, 02), Codex Ephraemi Rescriptus (C, 04, which IS \
    extant across Rev 1:2-3:19), and uncial 046 solidly attest both v. 8 and vv. 17-18. \
    Additionally, P98 (P.IFAO inv. 237b, late 2nd/early 3rd c.) preserves fragmentary lines of \
    Rev 1:13-20, confirming early circulation of the opening Rev 1 vision even where parts of v. 17 \
    sit in lacunae. In v. 8, NA28 retains λέγει κύριος ὁ θεός (א, A, C, 046) without the \
    secondary assimilation ἀρχὴ καὶ τέλος from Rev 21:6; in v. 18, NA28 omits closing ἀμήν (א, \
    A, C) and places θανάτου before ᾅδου (א, A, C, 1611)."
  readingVerdicts := [
    { readingId? := some "R.ER.REV1.SHARED_FIRST_AND_LAST"
      readingLabel := "Risen Christ claims YHWH's Isaianic First-and-Last title and sovereign keys over Death and Hades"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in parallel ἐγώ εἰμι declarations in vv. 8 and 17, direct transfer \
        of Isaiah 44:6 / 48:12's ὁ πρῶτος καὶ ὁ ἔσχατος alongside Daniel 7:9 imagery, and \
        sovereign possession of τὰς κλεῖς τοῦ θανάτου καὶ τοῦ ᾅδου (v. 18)." }
  ]
  frictionResolutionSummary :=
    "Revelation 1:8-18 explicitly transfers Isaiah's exclusive First-and-Last title and power \
    over Death to the slain-and-living Christ, directly grounding the shared-title reading at \
    Stage 1 while retaining real historical death (ἐγενόμην νεκρός) within the same utterance."
  formalWitnessTheorem := `DDF.Hinges.CreatorVsCommissionedAgentHinge.exact_discriminating_evidence

private def ignatiusEphesiansIncarnateGod : PhilologicalDossier where
  dossierId := "PHIL.CG.026"
  hingeOrDomain := "Hinge 3, early second-century patristic incarnation confession vs. rhetorical agency"
  title := "Antithetical divine-human predications in Ignatius of Antioch, Ephesians 7.2 and 18.2"
  sourceIds := ["SRC.HIS.IGNATIUS.EPH"]
  language := .greek
  originalPhrase :=
    "εἷς ἰατρός ἐστιν, σαρκικός τε καὶ πνευματικός, γεννητὸς καὶ ἀγέννητος, ἐν σαρκὶ γενόμενος θεός [var. ἐν ἀνθρώπῳ θεός], ἐν θανάτῳ ζωὴ ἀληθινή, καὶ ἐκ Μαρίας καὶ ἐκ θεοῦ ... ὁ γὰρ θεὸς ἡμῶν Ἰησοῦς ὁ Χριστὸς ἐκυοφορήθη ὑπὸ Μαρίας"
  transliteration :=
    "heis iatros estin, sarkikos te kai pneumatikos, gennētos kai agennētos, en sarki genomenos theos [var. en anthrōpōi theos], en thanatōi zōē alēthinē, kai ek Marias kai ek theou ... ho gar theos hēmōn Iēsous ho Christos ekyophorēthē hypo Marias"
  morphologicalAndSyntacticAnalysis :=
    "In Ephesians 7.2, Ignatius constructs a rhythmic anti-docetic litany pairing contrasting \
    divine and human predicates of one subject (εἷς ἰατρός, 'one physician'): σαρκικός τε καὶ \
    πνευματικός ('fleshly and spiritual'), γεννητὸς καὶ ἀγέννητος ('generated/begotten and \
    ungenerated/unoriginated'), ἐν σαρκὶ γενόμενος θεός (or patristic variant ἐν ἀνθρώπῳ θεός, \
    'God come in flesh' / 'God in man'), ἐν θανάτῳ ζωὴ ἀληθινή, and καὶ ἐκ Μαρίας καὶ ἐκ θεοῦ. \
    In Ephesians 18.2, articular ὁ γὰρ θεὸς ἡμῶν stands directly in apposition to Ἰησοῦς ὁ \
    Χριστός as grammatical subject of aorist passive ἐκυοφορήθη ὑπὸ Μαρίας ('was carried in \
    the womb by Mary'). At the same time, Ignatius consistently distinguishes Christ from God \
    the Father (e.g., Eph. 7.2 closes Ἰησοῦς Χριστὸς ὁ κύριος ἡμῶν; Magn. 7-8 depicts the Son \
    obeying the Father) and writes in poetic liturgical paradox rather than later fourth-century \
    technical substance (οὐσία) terminology."
  secondTempleAndManuscriptEvidence :=
    "The authentic middle recension of the seven Ignatian letters survives in Greek primarily \
    through the 11th-century Codex Mediceus Laurentianus 57.7 (G), corroborated by Latin, \
    Syriac, Armenian, and Coptic versions and early citations in Polycarp (Phil. 13), Irenaeus \
    (Adv. Haer. 5.28.4), and Eusebius (HE 3.36). At Eph. 7.2, Codex Mediceus reads ἐν σαρκὶ \
    γενόμενος θεός, whereas 4th-5th century patristic quotations (Athanasius, De Synodis 47; \
    Theodoret, Eranistes 1) and Syriac/Armenian witnesses read ἐν ἀνθρώπῳ θεός (or θεὸς ἐν \
    ἀνθρώπῳ); all middle-recension streams preserve γεννητὸς καὶ ἀγέννητος and 18.2's ὁ γὰρ \
    θεὸς ἡμῶν Ἰησοῦς ὁ Χριστός (in contrast to the 4th-century expanded long recension, which \
    interpolates post-Nicene phrasing). Conventional scholarly dating places Ignatius under \
    Trajan (c. 107-115 CE), while a minority of patristic historians argue for a mid-second-\
    century date (c. 130-170 CE); either dating precedes Nicaea by more than a century and a half."
  readingVerdicts := [
    { readingId? := some "R.HIS.IGNATIUS_EPH.INCARNATE_GOD"
      readingLabel := "Antithetical pairings and 'our God Jesus Christ' attest pre-Nicene incarnational divine identity"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in paired predicates γεννητὸς καὶ ἀγέννητος, ἐν σαρκὶ γενόμενος \
        θεός / ἐν ἀνθρώπῳ θεός (7.2), and direct apposition ὁ γὰρ θεὸς ἡμῶν Ἰησοῦς ὁ Χριστός \
        (18.2) across the middle recension." },
    { readingId? := some "R.HIS.IGNATIUS_EPH.RHETORICAL_AGENCY"
      readingLabel := "Episcopal rhetoric applies divine epithets functionally without fourth-century substance ontology"
      status := .linguisticallyConstrained
      grammaticalReason :=
        "Accurately notes Ignatius's pre-Nicene poetic register and Father-Son distinction \
        (Magn. 7-8), yet remains linguistically constrained because reducing Eph. 7.2 and 18.2 \
        to rhetorical agency must qualify explicit ἀγέννητος ('unoriginated') and articular \
        ὁ θεὸς ἡμῶν." }
  ]
  frictionResolutionSummary :=
    "Ignatius's middle recension solidly documents direct divine-incarnational predication well \
    before Nicaea while retaining honest scholarly caution regarding recension variants, dating \
    ranges, and pre-technical vocabulary."
  formalWitnessTheorem := `DDF.Theology.IncarnationTwoNaturesLogicalConsistency.chalcedonian_logical_consistency

private def philoLogosMediatingInstrument : PhilologicalDossier where
  dossierId := "PHIL.CG.027"
  hingeOrDomain := "Hinge 3, Second Temple Hellenistic Jewish Logos mediation vs. incarnational rupture"
  title := "Philo's incorporeal Logos and cosmic instrument (organon di' hou) in De Opificio Mundi 20, 24 and De Cherubim 127"
  sourceIds := ["SRC.HIS.PHILO.DEOP", "SRC.HISX.PHILO.CHER.127"]
  language := .greek
  originalPhrase :=
    "οὐδὲν ἂν ἕτερον εἴποι τὸν νοητὸν κόσμον εἶναι ἢ θεοῦ λόγον ἤδη κοσμοποιοῦντος ... αἴτιον μὲν τὸν θεόν, ὑφ᾽ οὗ γέγονεν ... ὄργανον δὲ λόγον θεοῦ δι᾽ οὗ κατεσκευάσθη"
  transliteration :=
    "ouden an heteron eipoi ton noēton kosmon einai ē theou logon ēdē kosmopoiountos ... aition men ton theon, hyph' hou gegonen ... organon de logon theou di' hou kateskeuasthē"
  morphologicalAndSyntacticAnalysis :=
    "In De Opificio Mundi 20 and 24, Philo equates the intelligible architectural pattern of \
    creation (τὸν νοητὸν κόσμον) with θεοῦ λόγον ἤδη κοσμοποιοῦντος ('the Logos of God already \
    engaged in world-making'). In De Cherubim 125-127, Philo deploys Middle-Platonic \
    prepositional metaphysics to separate causes strictly: God is the efficient cause (αἴτιον \
    μὲν τὸν θεόν, ὑφ᾽ οὗ γέγονεν, 'by whom it came to be'), the four elements are the material \
    cause (ἐξ ὧν), and God's Logos is the instrumental cause: ὄργανον δὲ λόγον θεοῦ δι᾽ οὗ \
    κατεσκευάσθη ('the instrument, the Logos of God, through whom/which it was constructed'). \
    Philo's exact Greek formula δι᾽ οὗ supplies an indisputable pre-Christian Jewish parallel \
    for instrumental cosmic mediation (compare 1 Cor 8:6; John 1:3; Heb 1:2). Yet Philo keeps \
    the Logos strictly incorporeal (ἀσώματος), subordinate (elsewhere δεύτερος θεός, Quaest. \
    Gen. 2.62), never an object of cultic worship, and utterly incompatible with bodily \
    incarnation or crucifixion, creating a sharp conceptual rupture with early Christian \
    confession (John 1:14; Rev 5:13)."
  secondTempleAndManuscriptEvidence :=
    "Philo of Alexandria (c. 20 BCE-50 CE; treatises composed c. 20-45 CE) survives via \
    Alexandrian Christian library transmission (Clement, Origen, Eusebius) in 10th-14th century \
    Greek codices (critical edition L. Cohn and P. Wendland, Philonis Alexandrini Opera quae \
    supersunt, vol. 1, 1896), alongside third-century papyrus finds for other Philonic works \
    confirming early textual stability. Because Philo predates all New Testament books, both \
    his instrumental δι᾽ οὗ comparator and his strict refusal of divine embodiment stand on \
    secure first-century Jewish documentary ground."
  readingVerdicts := [
    { readingId? := some "R.HIS.PHILO.MEDIATING_INSTRUMENT"
      readingLabel := "Philo's incorporeal theios logos models a subordinate Hellenistic Jewish mediating blueprint"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in De Opificio Mundi 20, 24 defining the intelligible cosmos as \
        θεοῦ λόγον ἤδη κοσμοποιοῦντος distinct from the supreme Creator." },
    { readingId? := some "R.HIS.PHILO.INCARNATIONAL_RUPTURE"
      readingLabel := "Philo's strictly incorporeal secondary Logos contrasts sharply with crucified incarnate Creator confession"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in Philo's Platonic immaterialism keeping the Logos unembodied and \
        unworshiped, demonstrating conceptual discontinuity with John 1:14 and Christian cult." },
    { readingId? := some "R.HISX.PHILO.CHER.COSMIC_INSTRUMENT_PRECEDENT"
      readingLabel := "De Cherubim 127 provides a direct pre-Christian Jewish Greek precedent for cosmic 'di' hou' mediation"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly attested verbatim in ὄργανον δὲ λόγον θεοῦ δι᾽ οὗ κατεσκευάσθη distinguishing \
        efficient cause (ὑφ᾽ οὗ) from instrumental mediation (δι᾽ οὗ)." }
  ]
  frictionResolutionSummary :=
    "Philo simultaneously supplies a genuine first-century lexical comparator for instrumental \
    Logos mediation (δι᾽ οὗ) and highlights the steep conceptual boundary separating incorporeal \
    Hellenistic intermediaries from incarnational worship. All three readings pass Stage 1."
  formalWitnessTheorem := `DDF.Hinges.CreatorVsCommissionedAgentHinge.separation_countermodels

private def qumranMessianicAndMelchizedek : PhilologicalDossier where
  dossierId := "PHIL.CG.028"
  hingeOrDomain := "Hinge 3, Qumran eschatological agency (4Q521) and heavenly judgment (11QMelchizedek)"
  title := "Messianic wonders in 4Q521 (frags. 2 ii + 4) and delegated heavenly judgment in 11Q13 (11QMelchizedek)"
  sourceIds := ["SRC.HISX.4Q521", "SRC.HISX.11QMELCH"]
  language := .hebrew
  originalPhrase :=
    "כי הש]מים והארץ ישמעו למשיחו ... כי ירפא חללים ומתים יחיה ענוים יבשר [4Q521] / לשנת הרצון למלכי צדק ... אלוהים נצב בעדת אל ... משפטי אל [11Q13]"
  transliteration :=
    "ky hš]mym whʾrṣ yšmʿw lmšyḥw ... ky yrpʾ ḥllym wmtym yḥyh ʿnwym ybśr [4Q521] / lšnt hrṣwn lmlky ṣdq ... ʾlwhym nṣb bʿdt ʾl ... mšpṭy ʾl [11Q13]"
  morphologicalAndSyntacticAnalysis :=
    "In 4Q521 (Messianic Apocalypse, frags. 2 ii + 4), line 1 opens with heaven and earth \
    heeding למשיחו ('his anointed one'). Lines 11-12 combine Psalm 146:7-8 with Isaiah 61:1: \
    line 11 explicitly names אדני ('the Lord') as subject of glorious deeds (יעשה אדני), and \
    line 12 follows with three 3ms imperfect verbs: ירפא חללים ('he will heal the wounded'), \
    ומתים יחיה ('and revive the dead'), and ענוים יבשר ('to the poor he will proclaim good \
    news', paralleling Matt 11:5 / Luke 7:22). Grammatically, אדני in line 11 is the nearest \
    explicit antecedent for line 12's verbs, while line 1's messianic opening and Isaiah 61:1 \
    also permit reading God as acting through his anointed herald. In 11Q13 (11QMelchizedek, \
    col. II), line 9 assigns Isaiah 61:2's year of favor to Melchizedek (לשנת הרצון למלכי צדק) \
    and line 10 introduces Psalm 82:1 (אלוהים נצב בעדת אל, 'Elohim stands in the assembly of \
    El') with כאשר כתוב עליו ('as it is written concerning him'), applying the heavenly-judge \
    title אלוהים to Melchizedek. Yet line 13 explicitly distinguishes Melchizedek from אל \
    (God) by stating that he executes משפטי אל ('the judgments of God') against Belial, with \
    no attribution of cosmic creation or cultic worship to Melchizedek."
  secondTempleAndManuscriptEvidence :=
    "Both 4Q521 (Hasmonean script, early-to-mid 1st c. BCE; E. Puech, DJD XXV, 1998) and 11Q13 \
    (late Hasmonean/early Herodian script, mid-to-late 1st c. BCE; F. Garcia Martinez, E. J. C. \
    Tigchelaar, and A. S. van der Woude, DJD XXIII, 1998) are undisputed pre-Christian Qumran \
    Hebrew scrolls. Physical lacunae require careful reconstruction in line 1 of 4Q521 and the \
    margins of 11Q13 col. II, yet the preserved Hebrew lines solidly establish both genuine \
    Second Temple precedents for exalted heavenly or messianic agents executing divine wonders \
    and judicial decrees and clear textual distinctions preserving God (אדני / אל) as ultimate \
    source."
  readingVerdicts := [
    { readingId? := some "R.HISX.4Q521.MESSIANIC_AGENT"
      readingLabel := "4Q521 connects messianic commission (line 1) with healing, reviving the dead, and heralding good news"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Sustained by line 1's messianic frame (למשיחו) paired with Isaiah 61:1's anointed \
        herald background behind ענוים יבשר in line 12." },
    { readingId? := some "R.HISX.4Q521.DIVINE_SUBJECT"
      readingLabel := "Line 11 explicitly names the Lord (אדני) as the grammatical subject performing line 12's wonders"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in line 11's explicit subject יעשה אדני governing the immediately \
        following 3ms imperfects ירפא, יחיה, and יבשר in line 12." },
    { readingId? := some "R.HISX.11QMELCH.DELEGATED_JUSTICE"
      readingLabel := "11Q13 distinguishes God (אל) from Melchizedek as the heavenly deputy executing God's judgments"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in col. II line 13 naming Melchizedek's task as carrying out משפטי \
        אל ('the judgments of God') against Belial." },
    { readingId? := some "R.HISX.11QMELCH.HEAVENLY_JUDGE"
      readingLabel := "11Q13 applies Psalm 82:1's heavenly אלוהים judge language and Isaiah 61:2's favor to Melchizedek"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in col. II lines 9-10 (לשנת הרצון למלכי צדק and pesher formula \
        כאשר כתוב עליו introducing Psalm 82:1)." }
  ]
  frictionResolutionSummary :=
    "4Q521 and 11Q13 supply authentic pre-Christian Hebrew comparators for exalted eschatological \
    agents while preserving clear grammatical distinctions between commissioned actors and \
    YHWH/El. All four readings pass Stage 1 openly."
  formalWitnessTheorem := `DDF.Hinges.CreatorVsCommissionedAgentHinge.separation_countermodels

private def enochAndPsalmsOfSolomon : PhilologicalDossier where
  dossierId := "PHIL.CG.029"
  hingeOrDomain := "Hinge 3, Second Temple exalted Son of Man judge vs. commissioned human Davidic king"
  title := "Enochic judgment and Chosen Son of Man (1 Enoch 22:4; 46:3-4) and Davidic commission (Psalms of Solomon 17:21)"
  sourceIds := ["SRC.HISX.1ENOCH", "SRC.HISX.PS.SOL.17"]
  language := .greek
  originalPhrase :=
    "ἡ κρίσις ἡ μεγάλη [1 En. 22:4 Greek; Aram. דינא רבא] / ዝንቱ፡ ውእቱ፡ ወልደ፡ ሰብእ [1 En. 46:3 Geʿez] / ἀνάστησον αὐτοῖς τὸν βασιλέα αὐτῶν υἱὸν Δαυιδ [Ps. Sol. 17:21]"
  transliteration :=
    "hē krisis hē megalē [1 En. 22:4; Aram. dynʾ rbʾ] / zəntu wəʾətu walda sabʾ [1 En. 46:3 Geʿez] / anastēson autois ton basilea autōn huion Dauid [Ps. Sol. 17:21]"
  morphologicalAndSyntacticAnalysis :=
    "These two Jewish comparators map distinct tiers of Second Temple eschatological agency. \
    In 1 Enoch 22:3-4 (Book of the Watchers), the spirits of the dead await ἡ κρίσις ἡ μεγάλη \
    (Aramaic דינא רבא, 'the great judgment') inside separated hollows, distinguishing an \
    intermediate state from final judgment. In 1 Enoch 46:3-4 (Similitudes / Parables of Enoch), \
    the Geʿez demonstrative clause zəntu wəʾətu walda sabʾ ('this is the Son of Man') names a \
    chosen heavenly judge (also titled Chosen One and Messiah in chs. 48, 52, 62) who unseats \
    earthly kings and sits on the throne of glory yet remains distinct from the Lord of Spirits \
    who created and named him (chs. 61:8-10; 63:2-4 reserve Creator worship to the Lord of \
    Spirits). In Psalms of Solomon 17:21, the psalmist addresses the Lord with the aorist \
    imperative ἀνάστησον αὐτοῖς τὸν βασιλέα αὐτῶν υἱὸν Δαυιδ ('raise up for them their king, \
    the son of David'), unambiguously separating God as eternal King (vv. 1, 34, 46) from a \
    purely human, sinless Davidic vicegerent (χριστὸς κυρίου, v. 32)."
  secondTempleAndManuscriptEvidence :=
    "Strict textual-transmission boundaries distinguish the sections of 1 Enoch: the Book of \
    the Watchers (chs. 1-36) is attested in pre-Christian Qumran Aramaic scrolls (including \
    4Q206 = 4QEn^e preserving דינא רבא at 22:4) and the 5th-6th century Akhmim Greek codex \
    (Codex Panopolitanus). By contrast, the Similitudes of Enoch (1 Enoch 37-71) are NOT found \
    among any Qumran Aramaic Enoch manuscripts (4Q201-4Q212) and survive in full only in \
    Classical Ethiopic (Geʿez) manuscripts from the 15th century onward (M. A. Knibb, 1978; \
    G. W. E. Nickelsburg and J. C. VanderKam, 2012). While most Enoch scholars date the \
    Similitudes to the late 1st c. BCE or 1st c. CE, their absence at Qumran requires honest \
    dating and translation-chain caution. Psalms of Solomon 17 (composed in Judea after \
    Pompey's 63 BCE conquest, likely from a Hebrew original) survives in medieval Greek \
    manuscripts (10th-16th c.; critical edition R. B. Wright, 2007) and Syriac witnesses, \
    providing a secure first-century BCE baseline for commissioned Davidic kingship."
  readingVerdicts := [
    { readingId? := some "R.HISX.1ENOCH.CHOSEN_JUDGE"
      readingLabel := "Enochic Similitudes depict an exalted heavenly Son of Man judging kings yet distinct from the Lord of Spirits"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in Geʿez 1 Enoch 46:3-4 and 62:2-5 presenting a chosen heavenly \
        judge alongside clear Creator distinction, with honest note of Geʿez transmission and \
        absence from Qumran." },
    { readingId? := some "R.HISX.1ENOCH.INTERMEDIATE_JUDGMENT"
      readingLabel := "Book of the Watchers distinguishes an intermediate holding state from the great final judgment"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly attested in Qumran Aramaic 4Q206 (דינא רבא) and Akhmim Greek (ἡ κρίσις ἡ \
        μεγάλη) at 1 Enoch 22:3-4." },
    { readingId? := some "R.HISX.PS.SOL.17.DAVIDIC_COMMISSION"
      readingLabel := "Psalms of Solomon 17 petitions God to raise up a purely commissioned human Davidic Messiah"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in imperative ἀνάστησον addressed to the Lord for υἱὸν Δαυιδ \
        (17:21) contrasted with God himself as King (vv. 1, 34, 46)." }
  ]
  frictionResolutionSummary :=
    "1 Enoch and Psalms of Solomon 17 document the breadth of Jewish eschatological agency \
    models from a human Davidic king to an exalted heavenly judge, while keeping Qumran absence \
    of the Similitudes transparently noted. All three readings pass Stage 1."
  formalWitnessTheorem := `DDF.Hinges.CreatorVsCommissionedAgentHinge.separation_countermodels

private def targumNeofitiMemra : PhilologicalDossier where
  dossierId := "PHIL.CG.030"
  hingeOrDomain := "Hinge 3, Aramaic Memra comparator for Logos vs. reverential periphrasis and dating limits"
  title := "Aramaic Memra of the Lord in Targum Neofiti 1 (Genesis 1:3 and Exodus 12:42)"
  sourceIds := ["SRC.HISC.TARGUM.NEOFITI.MEMRA"]
  language := .aramaic
  originalPhrase :=
    "ואמר ממרא דיי יהוי נהור והות נהור כגזירת ממריה ... ליליא קדמיא כד אתגלי י״י על עלמא למבריה יתיה ... וממריה די״י והוה נהורא ונהר"
  transliteration :=
    "wʾmr mmrʾ dyy yhwy nhwr whwt nhwr kgzyrt mmryh ... lylyʾ qdmyʾ kd ʾtgly yyy ʿl ʿlmʾ lmbryh ytyh ... wmmryh dyyy whwh nhwrʾ wnhr"
  morphologicalAndSyntacticAnalysis :=
    "In Palestinian Targum Neofiti 1, Aramaic ממרא (mêmrāʾ, emphatic singular from root אמר, \
    'word / utterance / decree') is constructed with the divine name as ממרא דיי ('the Word \
    of the Lord'). At Genesis 1:3, Neofiti expands Hebrew 'and God said' into ואמר ממרא דיי \
    יהוי נהור והות נהור כגזירת ממריה ('and the Memra of the Lord said: Let there be light, \
    and there was light according to the decree of his Memra'), and in the Exodus 12:42 Poem \
    of the Four Nights links creation, light, and divine self-manifestation to ממריה די״י. \
    These associations provide a real Jewish Aramaic exegetical comparator for John 1:1-14's \
    Word-and-light motifs. Conversely, Aramaic philology demonstrates that across the Targums \
    ממרא דיי routinely functions as a reverential anti-anthropomorphic buffer or translational \
    periphrasis for YHWH himself (including pronominal uses such as 'my Memra' for 'I'), \
    rather than naming an independent pre-Christian personal hypostasis."
  secondTempleAndManuscriptEvidence :=
    "Three evidential layers must be kept distinct. (1) Manuscript date: Codex Vaticanus Neofiti \
    1 (rediscovered by A. Diez Macho in 1956; critical edition CSIC 1968-1979) was physically \
    copied in Rome in 1504 CE for Cardinal Egidio da Viterbo. (2) Textual and linguistic layer: \
    its language is Jewish Palestinian (Galilean) Aramaic of roughly the 3rd-4th century CE, \
    distinct from 1st-century Middle Aramaic attested in Judaean Desert manuscripts. (3) Parallel \
    targum witnesses: its Memra expansions align with later Palestinian targum streams (Fragment \
    Targums, Cairo Genizah Palestinian Targum fragments, and Targum Pseudo-Jonathan) alongside \
    Babylonian Targum Onqelos's reverential Memra buffer, whereas the pre-Christian Qumran \
    Aramaic targums (11Q10 Job and 4Q156 Leviticus) do not deploy ממרא as an independent \
    mediating agent. Keeping manuscript date, Galilean linguistic stratum, and parallel targum \
    attestation separate permits comparative study while barring claims that Neofiti proves a \
    pre-Christian personal hypostasis."
  readingVerdicts := [
    { readingId? := some "R.HISC.NEOFITI.ARAMAIC_WORD_MEDIATOR"
      readingLabel := "Palestinian Targum Memra offers a Jewish Aramaic exegetical comparator for Word, creation, and light"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in Targum Neofiti Genesis 1:3 and the Exodus 12:42 Poem of the Four \
        Nights pairing ממרא דיי with creation, light, and covenantal presence." },
    { readingId? := some "R.HISC.NEOFITI.PERIPHRASIS_AND_DATING_LIMIT"
      readingLabel := "Late 1504 CE manuscript date, Galilean dialect, and reverential periphrasis constrain hypostatic claims"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in Codex Neofiti 1's 1504 CE colophon, 3rd-4th c. CE Palestinian \
        Aramaic linguistic stratum, absence of mediating Memra in Qumran targums, and \
        periphrastic buffer usage across the Targum corpus." }
  ]
  frictionResolutionSummary :=
    "Targum Neofiti 1 enriches the Jewish Aramaic background of Word-and-light theology while \
    its 1504 CE copy date and periphrastic usage keep hypostatic claims rigorously bounded. \
    Both readings stand admissible at Stage 1."
  formalWitnessTheorem := `DDF.Hinges.CreatorVsCommissionedAgentHinge.separation_countermodels

private def celsusPlatonicIncarnationObjection : PhilologicalDossier where
  dossierId := "PHIL.CG.031"
  hingeOrDomain := "Hinge 3 and historical testimony, Middle-Platonic incarnation critique and hostile corroboration"
  title := "Middle-Platonic immutability critique and hostile concessions in Celsus (Origen, Contra Celsum 2.55; 4.14; 5.14)"
  sourceIds := ["SRC.HISC.CELSUS.CONTRA"]
  language := .greek
  originalPhrase :=
    "τίς τοῦτο εἶδε; γυνὴ πάροιστρος, ὥς φατε ... ὁ θεὸς ἀγαθός ἐστι καὶ καλὸς καὶ εὐδαίμων ... εἰ δὴ ἐς ἀνθρώπους κάτεισι, μεταβολῆς αὐτῷ δεῖ ... ἀτεχνῶς σκωλήκων ἡ ἐλπίς"
  transliteration :=
    "tis touto eide? gynē paroistros, hōs phate ... ho theos agathos estin kai kalos kai eudaimōn ... ei dē es anthrōpous kateisi, metabolēs autōi dei ... atechnōs skōlēkōn hē elpis"
  morphologicalAndSyntacticAnalysis :=
    "In Contra Celsum 4.14, the Middle-Platonist philosopher Celsus invokes Platonic divine \
    perfection axioms (Plato, Republic 380d-381c: ὁ θεὸς ἀγαθός ἐστι καὶ καλὸς καὶ εὐδαίμων) \
    to argue against Christian incarnation by conditional syllogism: εἰ δὴ ἐς ἀνθρώπους \
    κάτεισι, μεταβολῆς αὐτῷ δεῖ ('if indeed he descends to mortals, he requires change', \
    arguing that any change in a perfect being must be from better to worse). In 5.14, Celsus \
    likewise mocks Christian bodily resurrection as ἀτεχνῶς σκωλήκων ἡ ἐλπίς ('literally the \
    hope of worms'), reflecting classical Platonic disdain for material embodiment. Yet across \
    Books 1-2 (including 2.55: τίς τοῦτο εἶδε; γυνὴ πάροιστρος, ὥς φατε, 'Who saw this? A \
    hysterical woman, as you say', targeting Mary Magdalene), Celsus's hostile polemic \
    independently presupposes and concedes widely known Gospel claims regarding Jesus' \
    crucifixion, reported wonders (attributed by Celsus to Egyptian sorcery), female \
    resurrection witnesses, and Christian divine devotion."
  secondTempleAndManuscriptEvidence :=
    "Celsus's treatise Alethes Logos ('True Doctrine', composed ca. 177-180 CE under Marcus \
    Aurelius) survives exclusively through extensive verbatim quotations preserved in Origen's \
    eight-book refutation Contra Celsum (composed ca. 248 CE in Caesarea; transmitted primarily \
    by the 13th-century Codex Vaticanus Graecus 386 alongside Philocalia extracts and the \
    6th-7th century Tura papyrus fragments covering Books 1-2; critical editions M. Borret, \
    SC 132-227, and M. Marcovich, Brill 2001). Because Origen quotes an explicit adversary to \
    answer him clause by clause, Celsus provides both a primary second-century philosophical \
    objection to divine incarnation and an independent hostile witness to early Christian \
    kerygmatic claims."
  readingVerdicts := [
    { readingId? := some "R.HISC.CELSUS.PLATONIC_INCARNATION_OBJECTION"
      readingLabel := "Middle-Platonic immutability poses a direct classical philosophical objection to divine incarnation"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in Celsus's conditional argument in Contra Celsum 4.14 (εἰ δὴ ἐς \
        ἀνθρώπους κάτεισι, μεταβολῆς αὐτῷ δεῖ) and anti-bodily critique in 5.14." },
    { readingId? := some "R.HISC.CELSUS.HOSTILE_CONCESSION_EVIDENCE"
      readingLabel := "Hostile second-century pagan polemic independently corroborates core Christian crucifixion and witness claims"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in Celsus's adversarial concessions (including Contra Celsum 2.55 \
        mocking the female resurrection witness) presupposing widespread second-century Christian \
        proclamation." }
  ]
  frictionResolutionSummary :=
    "Celsus's preserved fragments document both the genuine classical Platonic philosophical \
    resistance to divine embodiment (which incarnational two-natures accounts must answer) and \
    independent hostile attestation of second-century Christian testimony. Both readings pass \
    Stage 1 openly."
  formalWitnessTheorem := `DDF.Theology.IncarnationTwoNaturesLogicalConsistency.Frame.qualified_predications

private def markFourteenAbba : PhilologicalDossier where
  dossierId := "PHIL.CG.032"
  hingeOrDomain := "Aramaic filial invocation (Abba), emphatic-vocative syntax, and Pauline adoption parallels"
  title := "Aramaic Abba ho pater in Mark 14:36, Romans 8:15, and Galatians 4:6"
  sourceIds := ["SRC.NT.SYN.MARK.14.32-42", "SRC.NT.ROM.8.15", "SRC.NT.PAUL.GAL.4.4-7"]
  language := .aramaic
  originalPhrase :=
    "αββα ὁ πατήρ, πάντα δυνατά σοι … παρένεγκε τὸ ποτήριον τοῦτο ἀπ᾽ ἐμοῦ / ἐν ᾧ κράζομεν· αββα ὁ πατήρ"
  transliteration :=
    "abba ho patēr, panta dynata soi … parenenke to potērion touto ap' emou / en hōi krazomen: abba ho patēr"
  morphologicalAndSyntacticAnalysis :=
    "Greek αββα transliterates the Aramaic masculine singular emphatic (determined) noun אַבָּא \
    (ʾabbāʾ, formally 'the father'), which in Late Western / Galilean Aramaic regularly serves \
    the vocative function ('Father' / 'my Father') alongside its Greek articular nominative-for-\
    vocative gloss ὁ πατήρ. Distinguishing emphatic morphology from vocative function clarifies \
    why Mark 14:36 pairs αββα directly with ὁ πατήρ before the direct petition παρένεγκε τὸ \
    ποτήριον τοῦτο ('remove this cup') and submission of will, and why Romans 8:15 and Galatians \
    4:6 preserve the exact same bilingual cry αββα ὁ πατήρ as the Spirit-enabled prayer of adopted \
    sons and heirs. As James Barr (JTS 39, 1988, 28-47) demonstrated from Aramaic lexical and \
    rabbinic usage, ʾabbāʾ was standard adult family address (used by grown children to fathers \
    and even as a respectful title for senior sages) rather than infant baby-talk; an exclusively \
    infantile 'Daddy' gloss therefore misstates the Aramaic register while obscuring the real \
    filial directness shared across Mark 14:36, Rom 8:15, and Gal 4:6."
  secondTempleAndManuscriptEvidence :=
    "At Mark 14:36, primary uncials Sinaiticus (א, 01), Vaticanus (B, 03), Alexandrinus (A, 02), \
    and Bezae (D, 05), together with critical edition NA28, preserve the bilingual invocation \
    αββα ὁ πατήρ stably (P45 is not extant at Mark 14). Both Pauline parallels (Rom 8:15 in א, \
    A, B, D, NA28; Gal 4:6 in P46, א, A, B, D, NA28) likewise retain untranslated αββα beside \
    ὁ πατήρ, showing that an early Aramaic prayer address crossed directly into Greek-speaking \
    congregations before Paul's major letters. Comparative Aramaic evidence surveyed by Barr \
    (1988), including Targumic and Talmudic attestations (e.g., b. Taʿanit 23b), confirms adult \
    filial and respectful usage rather than exclusively juvenile speech."
  readingVerdicts := [
    { readingId? := some "R.SYN.MARK.14.32-42.PETITION"
      readingLabel := "Gethsemane bilingual invocation αββα ὁ πατήρ pairs direct filial petition with submission of will"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in vocative αββα ὁ πατήρ preceding the imperative παρένεγκε and the \
        closing contrast of wills in Mark 14:36." },
    { readingId? := some "R.ER.ROM8.15.ADOPTION_ABBA_ADDRESS"
      readingLabel := "Aramaic emphatic ʾabbāʾ functions as an adult reverent-intimate filial address in Spirit-led prayer"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly sustained by the emphatic-as-vocative function of ʾabbāʾ paired with ὁ πατήρ \
        and πνεῦμα υἱοθεσίας in Rom 8:15." },
    { readingId? := some "R.PAUL.GAL.4.4-7.ADOPTION_AND_HEIRSHIP"
      readingLabel := "The Spirit's cry αββα ὁ πατήρ in Galatians 4:6 marks adopted filial standing and heirship"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly reflects Gal 4:6's parallel bilingual invocation linking the sending of the \
        Son and Spirit to sonship and heirship." },
    { readingId? := some "R.ER.ROM8.15.INFANTILE_DADDY_GLOSS"
      readingLabel := "Aramaic ʾabbāʾ in Mark 14:36, Rom 8:15, and Gal 4:6 is exclusively infant baby-talk meaning 'Daddy'"
      status := .linguisticallyRuledOut
      grammaticalReason :=
        "Refuted by Aramaic emphatic-to-vocative morphology and documented adult filial and \
        respectful usage of ʾabbāʾ (Barr, JTS 39, 1988); the register is warm, direct adult \
        address rather than exclusively infantile speech." }
  ]
  frictionResolutionSummary :=
    "Distinguishing Aramaic emphatic form from vocative function across Mark 14:36, Romans 8:15, \
    and Galatians 4:6 rules out the exclusively infantile 'Daddy' caricature while preserving \
    direct filial address and early bilingual continuity between Jesus' prayer and Pauline \
    adoption theology."
  formalWitnessTheorem := `DDF.Reality.GroundAndContingency.personal_identity_does_not_factor_through_nature

private def firstCorinthiansMaranatha : PhilologicalDossier where
  dossierId := "PHIL.CG.033"
  hingeOrDomain := "Hinge 3, early Aramaic Christological invocation (Maranatha), word division, and dialect"
  title := "Aramaic invocation Maranatha (imperative vs. perfect word division) in 1 Corinthians 16:22"
  sourceIds := ["SRC.NT.1COR.16.22"]
  language := .aramaic
  originalPhrase := "εἴ τις οὐ φιλεῖ τὸν κύριον, ἤτω ἀνάθεμα. μαράνα θά [ΜΑΡΑΝΑΘΑ]"
  transliteration := "ei tis ou philei ton kyrion, ētō anathema. marana tha [MARANATHA]"
  morphologicalAndSyntacticAnalysis :=
    "Unspaced Greek majuscule ΜΑΡΑΝΑΘΑ transliterates an Aramaic clause built from מָרֵא \
    (mārēʾ, 'lord') plus a 1cp possessive suffix and the verb אֲתָא (ʾătāʾ, 'come'). Because \
    early Greek scriptio continua supplies no word boundary, every grammatical proposal must \
    explicitly account for word division, the 1cp suffix vowel, and Aramaic dialect phonology \
    (see A. Messmer, JBL 139, 2020). Two main divisions remain live. First, the imperative \
    division μαράνα θά (mārānāʾ tāʾ, 'Our Lord, come!') parses mārānāʾ with the longer 1cp \
    suffix -ānāʾ (or linking vowel) followed by Peal masculine singular imperative תָּא (tāʾ, \
    with aphaeresis of initial aleph), matching Rev 22:20 (ἔρχου κύριε Ἰησοῦ). Second, the \
    perfect division μαράν ἀθά (mārān ʾătāʾ, 'Our Lord has come') pairs the shorter standard \
    1cp suffix -ān with Peal 3ms perfect אֲתָא (ʾătāʾ), requiring no extra suffix vowel and \
    expressing realized messianic advent or present liturgical oversight. A third participial \
    proposal (mārānāʾ ʾātēh, 'Our Lord is coming') fits the final Greek alpha less cleanly. \
    Under both live divisions, Aramaic-speaking believers invoke or confess Jesus directly as \
    mārān / mārānāʾ ('Our Lord')."
  secondTempleAndManuscriptEvidence :=
    "Primary Greek uncials Sinaiticus (א, 01), Alexandrinus (A, 02), Vaticanus (B, 03), \
    Claromontanus (D, 06), Augiensis (F, 010), Boernerianus (G, 012), minuscule 1739, and \
    critical edition NA28 stably preserve the unsegmented transliteration μαραναθα (while 01*, \
    02, 03, and 1739 read concise τὸν κύριον in the preceding anathema before later expansions \
    added Ἰησοῦν Χριστόν). Outside 1 Corinthians, Didache 10:6 transmits the same transliterated \
    Aramaic formula μαραναθα in early Eucharistic liturgy, and Rev 22:20 supplies an explicit \
    Greek imperative equivalent (ἔρχου κύριε Ἰησοῦ). Paul's retention of untranslated Aramaic \
    in a letter to Greek-speaking Corinth attests early bilingual liturgical transmission from \
    Aramaic-speaking assemblies."
  readingVerdicts := [
    { readingId? := some "R.ER.1COR16.MARANATHA_IMPERATIVE"
      readingLabel := "Imperative division mārānāʾ tāʾ ('Our Lord, come!') invokes Christ in eschatological prayer"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Well-supported by liturgical parallels in Rev 22:20 (ἔρχου κύριε Ἰησοῦ) and Didache \
        10:6, provided the longer 1cp suffix -ānāʾ (or vocalic juncture) and imperative tāʾ are \
        explicitly accounted for in Aramaic dialect phonology." },
    { readingId? := some "R.ER.1COR16.MARANATHA_PERFECT"
      readingLabel := "Perfect division mārān ʾătāʾ ('Our Lord has come') confesses realized advent or liturgical presence"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Transparently matches the standard shorter 1cp suffix -ān plus Peal 3ms perfect ʾătāʾ \
        within unspaced Greek ΜΑΡΑΝΑΘΑ without needing an extra final vowel on the noun." },
    { readingId? := none
      readingLabel := "Unspaced Greek ΜΑΡΑΝΑΘΑ mechanically dictates one division without suffix and dialect analysis"
      status := .linguisticallyConstrained
      grammaticalReason :=
        "Scriptio continua ΜΑΡΑΝΑΘΑ preserves consonants and vowels without spaces; deciding \
        between imperative mārānāʾ tāʾ and perfect mārān ʾătāʾ requires explicit Aramaic suffix, \
        dialect, and liturgical-context arguments." }
  ]
  frictionResolutionSummary :=
    "Both imperative ('Our Lord, come!') and perfect ('Our Lord has come') divisions of 1 Cor \
    16:22's ΜΑΡΑΝΑΘΑ remain open at Stage 1 with their respective suffix and dialect trade-offs \
    explicitly recorded, while both confirm early Aramaic invocation of Jesus as 'Our Lord'."
  formalWitnessTheorem := `DDF.Hinges.CreatorVsCommissionedAgentHinge.exact_discriminating_evidence

private def hebrewsCreatorCitations : PhilologicalDossier where
  dossierId := "PHIL.CG.034"
  hingeOrDomain := "Hinge 3, the Son as addressee of Creator language"
  title := "The throne and the founding of the earth in Hebrews 1:5-14"
  sourceIds := ["SRC.SE8.HEB.1.5-14", "SRC.NT.HEB.1.1-4"]
  language := .greek
  originalPhrase :=
    "πρὸς δὲ τὸν υἱόν ... ὁ θρόνος σου ὁ θεός ... καί ... σὺ κατ' ἀρχάς, κύριε, τὴν γῆν ἐθεμελίωσας"
  transliteration :=
    "pros de ton huion ... ho thronos sou ho theos ... kai ... sy kat' archas, kyrie, tēn gēn ethemeliōsas"
  morphologicalAndSyntacticAnalysis :=
    "Hebrews contrasts what God says to the angels (v. 7) with what he says to the Son \
    (πρὸς δὲ τὸν υἱόν, v. 8). In Psalm 45:6-7, ὁ θεός has nominative form and can \
    function as a vocative, 'Your throne, O God'. Taking ὁ θεός as the subject of a \
    verbless clause gives the royal reading 'God is your throne'. In v. 10 καί joins \
    a second quotation to the same introduction. The vocative κύριε, emphatic σύ, and \
    second-person singular aorist ἐθεμελίωσας address the one who founded the earth. \
    The heavens are the work of his hands. They perish while he remains (vv. 11-12)."
  secondTempleAndManuscriptEvidence :=
    "The quotations follow Greek Psalm 44:7-8 and Psalm 101:26-28 (English Psalms \
    45:6-7 and 102:25-27). P46, Sinaiticus (ℵ), and Vaticanus (B) witness the \
    sequence from the throne address to the creation address. Verse 13 reintroduces \
    the angels with a new question. Hebrews 1:2 has already named the Son as the one \
    through whom God made the ages."
  readingVerdicts := [
    { readingId? := some "R.PHIL.CG034.R1"
      readingLabel := "Hebrews 1:10-12 turns from the Son to address Psalm 102:25-27 to the Father"
      status := .linguisticallyRuledOut
      grammaticalReason := "Verse 8 names the Son as addressee. Verse 10 adds the \
        quotation with καί and supplies no new addressee before κύριε." },
    { readingId? := some "R.SE8.HEB1.PS45_AND_PS102_APPLIED_TO_SON"
      readingLabel := "The Son is addressed as God in v. 8 and as the Lord who founded the earth in vv. 10-12"
      status := .linguisticallyAdmissible
      grammaticalReason := "The articular nominative permits direct address in v. 8. \
        The second quotation predicates the founding of the earth directly of 'you, Lord'." },
    { readingId? := some "R.SE8.HEB1.ROYAL_NOMINATIVE_VS_VOCATIVE_PARSE"
      readingLabel := "God is the king's throne in v. 8, with the Creator address to the Son still to explain"
      status := .linguisticallyConstrained
      grammaticalReason := "The nominal clause permits 'God is your throne' if the throne \
        is a metaphor for the king's support. This parse leaves the address in vv. 10-12 intact." }
  ]
  frictionResolutionSummary :=
    "The two parses change how the Son is addressed in Psalm 45. Both leave him as \
    the addressee of Psalm 102 in Hebrews. Each account of his relation to the Creator \
    must therefore explain the second quotation."
  formalWitnessTheorem := `DDF.Hinges.CreatorVsCommissionedAgentHinge.exact_discriminating_evidence

private def isaiahCreatorMonotheism : PhilologicalDossier where
  dossierId := "PHIL.CG.035"
  hingeOrDomain := "Creator monotheism and the universal oath in Philippians 2"
  title := "YHWH as sole Creator in Isaiah 40:25-28, 43:10-13, 44:6, and 45:5-7, 18-23"
  sourceIds := ["SRC.OT.ISA.40.25-28", "SRC.SE4.ISA.43.10-13", "SRC.OT.ISA.44.6",
                "SRC.OT.ISA.45.5-7", "SRC.SE4.ISA.45.18-23"]
  language := .hebrew
  originalPhrase :=
    "לְפָנַי לֹא־נוֹצַר אֵל וְאַחֲרַי לֹא יִהְיֶה ... אֲנִי רִאשׁוֹן וַאֲנִי אַחֲרוֹן ... אֵין עוֹד אֱלֹהִים"
  transliteration :=
    "ləpānay lōʾ-nôṣar ʾēl wəʾaḥăray lōʾ yihyeh ... ʾănî riʾšôn waʾănî ʾaḥărôn ... ʾên ʿôd ʾĕlōhîm"
  morphologicalAndSyntacticAnalysis :=
    "Isaiah 40:25-28 asks whom the Holy One resembles, then points to the stars he \
    calls by name. בּוֹרֵא is the masculine singular Qal participle of ברא, naming \
    him as Creator of the ends of the earth (40:28) and of the heavens (45:18). \
    Isaiah 43:10 pairs Niphal perfect נוֹצַר, 'was formed', with Qal imperfect \
    יִהְיֶה, 'will be'. The before and after phrases exclude divine predecessors \
    and successors. In 44:6 the speaker calls himself first and last and denies \
    any god beside him. In 45:5-7 he claims both light and darkness, well-being \
    and calamity. The negative existential אֵין עוֹד אֱלֹהִים in 45:21 extends \
    the claim to every other claimant."
  secondTempleAndManuscriptEvidence :=
    "The Great Isaiah Scroll (1QIsa^a), conventionally dated to the late second \
    century BCE, preserves these passages in Hebrew. In Greek Isaiah 45:23 the \
    speaker swears by himself and declares that every knee will bend and every \
    tongue acknowledge God. Philippians 2:10-11 echoes the paired knee and tongue \
    clauses at the name of Jesus, to the glory of God the Father."
  readingVerdicts := [
    { readingId? := some "R.PHIL.CG035.R1"
      readingLabel := "Isaiah 43-45 demands tribal allegiance while conceding other uncreated gods beside YHWH"
      status := .linguisticallyRuledOut
      grammaticalReason := "The denial in 44:6 extends to any god beside YHWH. The \
        same speaker addresses all the ends of the earth in 45:22 and swears by himself in v. 23." },
    { readingId? := some "R.OT.ISA.40.25-28.INCOMPARABLE_CREATOR"
      readingLabel := "The incomparable Holy One is Creator of the ends of the earth"
      status := .linguisticallyAdmissible
      grammaticalReason := "The question of an equal in 40:25 leads to the maker of \
        the host of heaven in v. 26 and the explicit Creator title in v. 28." },
    { readingId? := some "R.OT.ISA.44.6.SOLE_GOD"
      readingLabel := "The first and the last declares himself the sole God"
      status := .linguisticallyAdmissible
      grammaticalReason := "The repeated אֲנִי in 44:6 identifies one speaker, who \
        concludes וּמִבַּלְעָדַי אֵין אֱלֹהִים, 'apart from me there is no God'." },
    { readingId? := some "R.SE4.ISA.43.10-13.NO_GOD_FORMED_BEFORE_OR_AFTER"
      readingLabel := "No god was formed before YHWH and none will arise after him"
      status := .linguisticallyAdmissible
      grammaticalReason := "לְפָנַי and וְאַחֲרַי set the temporal scope of the two \
        negated verbs in 43:10. Verses 11-13 extend the claim to saving and delivering." },
    { readingId? := some "R.SE4.ISA.45.18-23.CREATOR_MONO_AND_UNIVERSAL_OATH"
      readingLabel := "The sole Creator summons all peoples and swears that every knee will bow"
      status := .linguisticallyAdmissible
      grammaticalReason := "The maker of heaven and earth in 45:18 summons the ends \
        of the earth in v. 22. His oath in v. 23 quantifies over every knee and tongue." }
  ]
  frictionResolutionSummary :=
    "Isaiah gives the Creator's claim universal scope. Philippians takes up that \
    scope when it speaks of homage to Jesus. How Jesus relates to Isaiah's speaker \
    is the further Christological question."
  formalWitnessTheorem := `DDF.Hinges.CreatorVsCommissionedAgentHinge.identity_commitments

private def genesisEarthAgencyAndBasilLaw : PhilologicalDossier where
  dossierId := "PHIL.CG.036"
  hingeOrDomain := "Creation command, creaturely fruitfulness, and enduring natural order"
  title := "Genesis 1:11-14 and Basil, Hexaemeron V.1 & IX.2: earth as commanded agent (tadšēʾ hāʾāreṣ) and enduring natural capacity"
  sourceIds := ["SRC.SE1.GEN.1.11-14", "SRC.HISC.BASIL.HEX5"]
  language := .hebrew
  originalPhrase :=
    "תַּדְשֵׁא הָאָרֶץ דֶּשֶׁא … וַתּוֹצֵא הָאָרֶץ דֶּשֶׁא … לְהַבְדִּיל בֵּין הַיּוֹם וּבֵין הַלָּיְלָה / οἷον νόμος τις ἐγένετο φύσεως, καὶ ἐναπέμεινε τῇ γῇ"
  transliteration :=
    "tadšēʾ hāʾāreṣ dešeʾ … wattōṣēʾ hāʾāreṣ dešeʾ … ləhabdīl bēn hayyōm ūbēn hallāylāh / hoion nomos tis egeneto physeōs, kai enapemeine tēi gēi"
  morphologicalAndSyntacticAnalysis :=
    "In WLC Genesis 1:11, תַּדְשֵׁא (HVhj3fs, Hiphil jussive third feminine singular of דשא) \
    takes הָאָרֶץ ('the earth') as its grammatical subject, and v. 12 narrates fulfillment with \
    וַתּוֹצֵא הָאָרֶץ ('and the earth brought forth') producing seed-bearing plants after their \
    kind. Verse 14 shifts to Hiphil infinitive construct לְהַבְדִּיל ('to distinguish') and \
    appoints the heavenly lights as functional markers for signs, appointed times (מוֹעֲדִים), \
    days, and years."
  secondTempleAndManuscriptEvidence :=
    "Old Greek Genesis 1:11-12 preserves the same subject structure (βλαστησάτω ἡ γῆ ... \
    ἐξήνεγκεν ἡ γῆ). Basil of Caesarea expounds Gen 1:11 directly in Hexaemeron V.1, stating \
    that God's command became οἷον νόμος τις ἐγένετο φύσεως, καὶ ἐναπέμεινε τῇ γῇ ('as it were \
    a law of nature and remained in the earth'), and extends the same observation to animal \
    succession on Gen 1:24 in Hexaemeron IX.2 (ἡ φύσις τῶν ὄντων ἑνὶ προστάγματι κινηθεῖσα)."
  readingVerdicts := [
    { readingId? := some "R.PHIL.CG036.R1"
      readingLabel := "Genesis 1:11-12 narrates God creating plants solely by direct instantaneous placement with no commanded agency for the earth"
      status := .linguisticallyRuledOut
      grammaticalReason := "Verse 11 explicitly addresses the earth as grammatical subject of \
        Hiphil jussive תַּדְשֵׁא and v. 12 reports the earth's active production (וַתּוֹצֵא הָאָרֶץ)." },
    { readingId? := some "R.SE1.GEN.1.11-14.EARTH_BRINGS_FORTH"
      readingLabel := "God commands the earth to produce vegetation and narrates the earth carrying out that command"
      status := .linguisticallyAdmissible
      grammaticalReason := "Directly follows the Hebrew shift from jussive command (v. 11) to \
        wayyiqtol fulfillment with the earth as subject (v. 12)." },
    { readingId? := some "R.SE1.GEN.1.11-14.LIGHTS_MARK_TIMES"
      readingLabel := "The heavenly lights are assigned functional roles as time-markers rather than autonomous deities"
      status := .linguisticallyAdmissible
      grammaticalReason := "Verse 14 names them plain məʾōrōt ('lights') placed ləhabdīl \
        ('to distinguish') day from night and mark signs, seasons, days, and years." },
    { readingId? := some "R.HISC.BASIL.HEX5.ENDURING_NATURAL_LAW"
      readingLabel := "Basil reads Genesis 1:11 as imparting an enduring natural capacity that remains in the earth"
      status := .linguisticallyAdmissible
      grammaticalReason := "Hexaemeron V.1 preserves the explicit qualifier οἷον ('as it were') \
        while treating ongoing fruitfulness as the abiding effect of God's creative command." }
  ]
  frictionResolutionSummary :=
    "Genesis 1:11-14 combines sovereign divine command with real created productivity: God \
    speaks, and the earth actively brings forth seed-bearing life, as Basil explicitly observed \
    in Hexaemeron V.1 and IX.2."
  formalWitnessTheorem :=
    `DDF.UnifiedReality.MetaphysicsAndTheology.SimulationConservatioConcurrenceAndPresence.non_competing_concurrence_witness

private def cosmicOrdinancesLexicalDiscipline : PhilologicalDossier where
  dossierId := "PHIL.CG.037"
  hingeOrDomain := "Hebrew cosmic-ordinance vocabulary vs. Pentateuchal cultic statutes"
  title := "Jeremiah 33:25, Job 38:33, Jeremiah 31:35-36, Jeremiah 5:22, Psalm 148:6, and Ezekiel 46:14: exact Hebrew ordinance formulas"
  sourceIds := ["SRC.SE4.JER.33.25", "SRC.SE3.JOB.38.33", "SRC.SE4.JER.31.35-36",
                "SRC.SE4.JER.5.22", "SRC.SE3.PS.148.6", "SRC.SE4.EZEK.46.14",
                "SRC.SE3.JOB.38.4-5", "SRC.SE3.PS.147.4-5"]
  language := .hebrew
  originalPhrase :=
    "חֻקּוֹת שָׁמַיִם וָאָרֶץ (Jer 33:25) / חֻקּוֹת שָׁמָיִם (Job 38:33) / חֻקֹּת יָרֵחַ וְכוֹכָבִים (Jer 31:35) / חָק־עוֹלָם (Jer 5:22) / חָק־נָתַן וְלֹא יַעֲבוֹר (Ps 148:6)"
  transliteration :=
    "ḥuqqōt šāmayim wāʾāreṣ / ḥuqqôt šāmāyim / ḥuqqōt yārēaḥ wəkōkābīm / ḥoq-ʿōlām / ḥoq-nātan wəlōʾ yaʿăbôr"
  morphologicalAndSyntacticAnalysis :=
    "Full 39-book WLC concordance verification establishes that defective חֻקֹּת עוֹלָם never \
    occurs in MT. All 32 Pentateuchal occurrences of the perpetual-statute formula divide into \
    22 feminine singular constructs (חֻקַּת עוֹלָם) and 10 masculine singular constructs \
    (חָק־עוֹלָם), all cultic; Ezekiel 46:14 provides the sole plural חֻקּוֹת עוֹלָם, also \
    cultic (morning grain offering). Genuine Hebrew cosmic-order phrases are plene חֻקּוֹת \
    שָׁמַיִם וָאָרֶץ (MT Jer 33:25), חֻקּוֹת שָׁמָיִם (Job 38:33), defective חֻקֹּת יָרֵחַ \
    וְכוֹכָבִים resumed by הַחֻקִּים (Jer 31:35-36), shoreline חָק־עוֹלָם (Jer 5:22), and \
    clause-divided לְעוֹלָם ׀ חָק־נָתַן (Ps 148:6). Job 38:4-5 further pairs undageshed dalet \
    בְּיָסְדִי־אָרֶץ with dageshed מְמַדֶּיהָ, while Psalm 147:4-5 repeats מִסְפָּר to contrast \
    counted stars with unnumbered divine understanding."
  secondTempleAndManuscriptEvidence :=
    "Jeremiah 33:14-26 (containing v. 25) is attested in MT / WLC and absent from the shorter \
    Old Greek edition of Jeremiah; Jeremiah 31:35-36 appears at LXX Jeremiah 38:35-36; Psalm \
    147:4-5 appears at LXX Psalm 146:4-5 and is corroborated by 4QPs^d; Psalm 148:6 is attested \
    in 11QPs^a and LXX."
  readingVerdicts := [
    { readingId? := some "R.PHIL.CG037.R1"
      readingLabel := "Unattested defective חֻקֹּת עוֹלָם or Pentateuchal cultic חֻקַּת עוֹלָם is the Hebrew Bible's generic formula for physical laws of nature"
      status := .linguisticallyRuledOut
      grammaticalReason := "Defective חֻקֹּת עוֹלָם is unattested in MT; all 32 Pentateuchal \
        instances (22 fem. sg., 10 masc. sg.) and Ezek 46:14's lone plural חֻקּוֹת עוֹלָם are \
        ritual statutes, whereas cosmic order uses explicit heaven/earth/celestial constructs." },
    { readingId? := some "R.SE4.JER.33.25.HEAVEN_AND_EARTH_ORDINANCES"
      readingLabel := "MT Jeremiah 33:25 names the fixed regularities of heaven and earth as חֻקּוֹת שָׁמַיִם וָאָרֶץ"
      status := .linguisticallyAdmissible
      grammaticalReason := "Exact MT wording in 33:25, cited transparently as an MT oracle \
        absent from the shorter Old Greek edition." },
    { readingId? := some "R.SE3.JOB.38.33.HEAVENLY_ORDINANCES_AND_RULE"
      readingLabel := "Job 38:33 uses חֻקּוֹת שָׁמָיִם for the appointed order of the heavens governing earth"
      status := .linguisticallyAdmissible
      grammaticalReason := "Directly attested in WLC Job 38:33 paired with mišṭārô ('its rule')." },
    { readingId? := some "R.SE4.JER.5.22.SHORELINE_BOUNDARY"
      readingLabel := "Jeremiah 5:22 uses masculine singular חָק־עוֹלָם for the sand boundary holding back the sea"
      status := .linguisticallyAdmissible
      grammaticalReason := "Exact WLC text in 5:22, the lone natural-boundary occurrence of \
        masculine singular חָק־עוֹלָם." },
    { readingId? := some "R.SE4.EZEK.46.14.CULTIC_PLURAL_CONTROL"
      readingLabel := "Ezekiel 46:14 uses the sole biblical plural חֻקּוֹת עוֹלָם for a temple grain-offering statute"
      status := .linguisticallyAdmissible
      grammaticalReason := "Establishes an exact lexical control preventing conflation of \
        cultic ritual statutes with cosmic-law phrases." }
  ]
  frictionResolutionSummary :=
    "Distinguishing cultic perpetual-statute idioms from the Bible's actual cosmic-ordinance \
    phrases (Jer 33:25, Job 38:33, Jer 31:35-36, Jer 5:22, Ps 148:6) keeps theological writing \
    faithful to the real Masoretic wording and manuscript witnesses."
  formalWitnessTheorem :=
    `DDF.Physics.PhysicalLawContingencyAndFineTuning.law_internal_incompleteness

private def hebrewsElevenVisibleOriginScope : PhilologicalDossier where
  dossierId := "PHIL.CG.038"
  hingeOrDomain := "Visible origin, syntactic negation scope, and creation ex nihilo"
  title := "Hebrews 11:3: negation scope of μὴ ἐκ φαινομένων and boundary with explicit patristic ex nihilo"
  sourceIds := ["SRC.NT.HEB.11.1-3", "SRC.HISC.ATHANASIUS.DEINC17"]
  language := .greek
  originalPhrase :=
    "πίστει νοοῦμεν κατηρτίσθαι τοὺς αἰῶνας ῥήματι θεοῦ, εἰς τὸ μὴ ἐκ φαινομένων τὸ βλεπόμενον γεγονέναι"
  transliteration :=
    "pistei nooumen katērtisthai tous aiōnas rhēmati theou, eis to mē ek phainomenōn to blepomenon gegonenai"
  morphologicalAndSyntacticAnalysis :=
    "Hebrews 11:3 uses perfect passive infinitive κατηρτίσθαι ('to have been framed/ordered') \
    with singular τὸ βλεπόμενον ('what is seen'). Two syntactic scopes of μή are attested in \
    Greek grammar: (1) negating the whole predicate ('what is seen did not come into being \
    from things that appear'), matching the printed word order μὴ ἐκ φαινομένων; or (2) \
    construing μή with φαινομένων ('came into being from things unseen', matching Vulgate \
    ut ex invisibilibus visibilia fierent). Neither grammatical decision lexically equates \
    'unseen' with strict philosophical 'nonexistent'."
  secondTempleAndManuscriptEvidence :=
    "P46, Sinaiticus first hand (01*), Alexandrinus (02), and Claromontanus first hand (06*) \
    support singular τὸ βλεπόμενον (Codex Vaticanus is lacunose after Heb 9:14). Explicit \
    terminology for creation out of nothing (ἐξ οὐκ ὄντων) appears directly in 2 Maccabees \
    7:28, Athanasius De Incarnatione §3, and Irenaeus Against Heresies II.10.2 (ex his quae \
    non erant)."
  readingVerdicts := [
    { readingId? := some "R.PHIL.CG038.R1"
      readingLabel := "The Greek words μὴ ἐκ φαινομένων in Hebrews 11:3 lexically equate 'unseen' with strict philosophical nonexistence by grammar alone"
      status := .linguisticallyRuledOut
      grammaticalReason := "φαινομένων denotes what appears/is visible rather than being \
        itself; explicit ex nihilo wording requires canonical synthesis and explicit sources \
        such as Athanasius De Incarnatione §3." },
    { readingId? := some "R.ER.HEB11.GROUNDED_TRUST_EX_NIHILO"
      readingLabel := "Faith as evidence-engaged assurance and creation framed by divine word rather than visible matter"
      status := .linguisticallyAdmissible
      grammaticalReason := "Follows the printed Greek order μὴ ἐκ φαινομένων denying a visible \
        material origin and grounding the ordered ages in God's rhēma." },
    { readingId? := some "R.ER.HEB11.INTELLIGIBLE_SUBSTRATE"
      readingLabel := "Hellenistic reading taking unseen origin as intelligible divine ideas rather than strict philosophical ex nihilo"
      status := .linguisticallyConstrained
      grammaticalReason := "Syntactically possible under the transposed-negation construal \
        (echoed by Vulgate ex invisibilibus), though Hebrews itself names God's spoken word \
        (ῥήματι θεοῦ) rather than Platonic forms." }
  ]
  frictionResolutionSummary :=
    "Stage 1 philology preserves both syntactic scopes of μὴ ἐκ φαινομένων in Hebrews 11:3 \
    without overclaiming grammar alone, while sourcing explicit creation ex nihilo cleanly in \
    canonical synthesis and patristic witnesses (Athanasius De Incarnatione §3; Irenaeus)."
  formalWitnessTheorem :=
    `DDF.UnifiedReality.MetaphysicsAndTheology.SimulationConservatioConcurrenceAndPresence.terminal_host_can_be_grounded

private def athanasiusAugustineTranscendenceAndSustenance : PhilologicalDossier where
  dossierId := "PHIL.CG.039"
  hingeOrDomain := "Patristic transcendence, universal sustaining power, and continuous subsistence"
  title := "Athanasius, De Incarnatione §§17.1-2 and Augustine, De Genesi ad litteram IV.12.22: essence beyond creation, power in all, and immediate subsistence dependence"
  sourceIds := ["SRC.HISC.ATHANASIUS.DEINC17", "SRC.HISC.AUGUSTINE.DEGEN4",
                "SRC.NT.COL.1.15-20", "SRC.NT.HEB.1.1-4"]
  language := .greek
  originalPhrase :=
    "ἐκτὸς μέν ἐστι τοῦ παντὸς κατ’ οὐσίαν, ἐν πᾶσι δέ ἐστι ταῖς ἑαυτοῦ δυνάμεσι ... ἐζωοποίει καὶ τὰ ὅλα / causa subsistendi est omni creaturae ... vel ictu oculi ... omnisque natura concideret"
  transliteration :=
    "ektos men esti tou pantos kat' ousian, en pasi de esti tais heautou dynamesi ... ezōopoiei kai ta hola / causa subsistendi est omni creaturae ... vel ictu oculi ... omnisque natura concideret"
  morphologicalAndSyntacticAnalysis :=
    "Athanasius's exact Greek in De Incarnatione §17.1 pairs two coordinated μέν/δέ clauses: \
    the Word is ἐκτὸς ... τοῦ παντὸς κατ’ οὐσίαν ('outside the whole in respect of essence') \
    and ἐν πᾶσι ... ταῖς ἑαυτοῦ δυνάμεσι ('in all things by his own powers'), applied in §17.2 \
    (ἐζωοποίει καὶ τὰ ὅλα) to show that human embodiment did not restrict cosmic governance. \
    Augustine in De Genesi ad litteram IV.12.22 names God's power causa subsistendi est omni \
    creaturae, contrasting a departing house-builder (structor aedium) with the Creator whose \
    withdrawal would make all nature collapse immediately (vel ictu oculi ... concideret)."
  secondTempleAndManuscriptEvidence :=
    "Both patristic loci expound the New Testament sustenance clauses in Colossians 1:17 \
    (perfect active indicative συνέστηκεν, 'all things hold together in him') and Hebrews 1:3 \
    (present active participle φέρων, attested by P46 fol. 21v, 01, 02, 04, 06, alongside \
    Vaticanus B* first-hand φανερῶν and its famous marginal rebuke)."
  readingVerdicts := [
    { readingId? := some "R.PHIL.CG039.R1"
      readingLabel := "Athanasius in De Incarnatione §17 teaches that the Word is not outside creation or is spatially identical with the cosmos"
      status := .linguisticallyRuledOut
      grammaticalReason := "Section 17.1 explicitly asserts ἐκτὸς μέν ἐστι τοῦ παντὸς κατ’ \
        οὐσίαν ('outside the whole in respect of essence'), ruling out spatial identity or \
        essential collapse while affirming active immanence by power." },
    { readingId? := some "R.HISC.ATHANASIUS.DEINC17.ESSENCE_OUTSIDE_POWER_IN_ALL"
      readingLabel := "Athanasius affirms that the Word is beyond the cosmos in essence and present in all things by his powers"
      status := .linguisticallyAdmissible
      grammaticalReason := "Direct verbatim translation of the coordinated μέν/δέ clause in §17.1." },
    { readingId? := some "R.HISC.ATHANASIUS.DEINC17.INCARNATE_WORD_SUSTAINS_ALL"
      readingLabel := "Athanasius applies §17.1 to the Incarnation: giving life to his human body did not confine the Word from giving life to the universe"
      status := .linguisticallyAdmissible
      grammaticalReason := "Follows §17.2 verbatim (ἐζωοποίει καὶ τὰ ὅλα) in its immediate \
        argument against confining the Logos spatially." },
    { readingId? := some "R.HISC.AUGUSTINE.DEGEN4.SUBSISTENCE_DEPENDENCE"
      readingLabel := "Augustine distinguishes a departing house-builder from the Creator whose power continually causes creatures to subsist"
      status := .linguisticallyAdmissible
      grammaticalReason := "Exact Latin contrast in IV.12.22 between structor aedium and \
        Creatoris potentia as causa subsistendi." }
  ]
  frictionResolutionSummary :=
    "Athanasius (§17.1-2) and Augustine (De Genesi ad litteram IV.12.22) articulate classic \
    Nicene transcendence-with-immanence: God is beyond creation in essence, non-spatially \
    present by sustaining power, and continuously the cause of creaturely subsistence."
  formalWitnessTheorem :=
    `DDF.UnifiedReality.MetaphysicsAndTheology.SimulationConservatioConcurrenceAndPresence.conservatio_concurrence_and_omnipresence_master

/-- The dossiers are ordered by their stable identifiers. -/
def philologyChristologyGroundDossiers : List PhilologicalDossier :=
  [genesisOpening, exodusName, wisdomAcquired, danielHumanFigure, wordAtTheBeginning,
   uniqueRevealer, philippianHymn, oneGodOneLord, firstbornOfCreation, romanBenediction,
   knowledgeAndGreatness, hebrewsRadianceAndHeir, revelationThroneWorship, plinyBithynianHymn,
   matthewTwentyFourThirtySix, matthewTwentyEightTriadicName, preNiceneWorshipAndNicaea,
   alGhazaliAndUtilitarianTexts, johnFiveLifeAndJudgment, johnEightBeforeAbraham,
   johnTenFatherAndSonOne, johnTwentyThomasConfession, markTwoForgivingSins,
   titusTwoGreatGodAndSavior, revelationOneFirstAndLast, ignatiusEphesiansIncarnateGod,
   philoLogosMediatingInstrument, qumranMessianicAndMelchizedek, enochAndPsalmsOfSolomon,
   targumNeofitiMemra, celsusPlatonicIncarnationObjection,
   markFourteenAbba, firstCorinthiansMaranatha, hebrewsCreatorCitations, isaiahCreatorMonotheism,
   genesisEarthAgencyAndBasilLaw, cosmicOrdinancesLexicalDiscipline,
   hebrewsElevenVisibleOriginScope, athanasiusAugustineTranscendenceAndSustenance]

theorem philologyChristologyGround_ids_nodup :
    DDF.Sources.listNoDups (philologyChristologyGroundDossiers.map PhilologicalDossier.dossierId) = true := by decide

theorem philologyChristologyGround_count : 39 ≤ philologyChristologyGroundDossiers.length := by decide

theorem philologyChristologyGround_has_pruning :
    0 < countPhilologyStatus philologyChristologyGroundDossiers .linguisticallyRuledOut := by decide

theorem philologyChristologyGround_status_counts :
    (countPhilologyStatus philologyChristologyGroundDossiers .linguisticallyRuledOut,
     countPhilologyStatus philologyChristologyGroundDossiers .linguisticallyConstrained,
     countPhilologyStatus philologyChristologyGroundDossiers .linguisticallyAdmissible) = (13, 32, 82) := by decide

/-- Verifies that Titus 2:13 (`PHIL.CG.024`) exposes three distinct reviewed reading IDs
covering single-referent TSKS, dual-referent split, and glory-apposition parses. -/
theorem titusTwo_three_distinct_reviewed_readings :
    let ids := titusTwoGreatGodAndSavior.readingVerdicts.filterMap (·.readingId?)
    ids = ["R.ER.TITUS2.SHARP_SINGLE_REFERENT",
           "R.ER.TITUS2.DUAL_REFERENT_GLORY",
           "R.ER.TITUS2.CHRIST_AS_GLORY"] ∧
    DDF.Sources.listNoDups ids = true ∧
    titusTwoGreatGodAndSavior.readingVerdicts.map (·.status) =
      [.linguisticallyAdmissible, .linguisticallyConstrained, .linguisticallyConstrained] := by
  decide

end DDF.Kernel
