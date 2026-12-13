import DDF.Kernel.PhilologySchema

/-!
# Final judgment, creaturely suffering, and renewal

The Hebrew citations follow the Open Scriptures Hebrew Bible's Leningrad text. The New
Testament citations follow the SBL Greek New Testament with MorphGNT parsing.
[Open Scriptures Hebrew Bible](https://github.com/openscriptures/morphhb) and
[MorphGNT](https://github.com/morphgnt/sblgnt).

Greek renderings of the Hebrew scriptures are identified separately. In a bilingual
dossier the language field gives the language of the lead passage. Each formal witness
states a consequence of specified model assumptions. The reasons for each textual
verdict are given with the reading itself.
-/

namespace DDF.Kernel

private def durationAndReferent : PhilologicalDossier where
  dossierId := "PHIL.FS.001"
  hingeOrDomain := "Hinge 4, duration of life and punishment"
  title := "What endures in Daniel 12:2 and Matthew 25:46?"
  sourceIds := ["SRC.OT.DAN.12.2-3", "SRC.NT.MATT.25.41-46", "SRC.HIS.AUGUSTINE.DECD.21"]
  language := .hebrew
  originalPhrase := "לְחַיֵּי עוֹלָם … לְדִרְאוֹן עוֹלָם / εἰς κόλασιν αἰώνιον … εἰς ζωὴν αἰώνιον"
  transliteration := "ləḥayyê ʿôlām … lədirʾôn ʿôlām / eis kolasin aiōnion … eis zōēn aiōnion"
  morphologicalAndSyntacticAnalysis :=
    "In Dan 12:2 the noun עוֹלָם completes two construct expressions, life everlasting and lasting \
    abhorrence. The latter can persist in those who look on (Isa 66:24). Exod 21:6 uses לְעֹלָם of \
    a servant's lifelong service. Ps 90:2 applies the word to God's existence across all time. \
    In Matt 25:46 the two-termination adjective αἰώνιος (aiōnios) agrees with each noun in the \
    accusative feminine singular. Each εἰς phrase gives a destination. Mark 10:30 explicitly \
    locates eternal life in the coming age. Belonging to that age and enduring there can coincide."
  secondTempleAndManuscriptEvidence :=
    "Old Greek Dan 12:2 has life, reproach, and then dispersion and lasting shame. Theodotion \
    distributes the awakened into two groups and joins reproach and lasting shame in the second. \
    Both Greek forms place αἰώνιον with life and with shame. In City of God 21.23 Augustine argues \
    from Matthew's repetition to equal duration. Verona XXVIII (26) witnesses books 11-16 \
    of that work. Its surviving text does not extend to the argument in book 21."
  readingVerdicts := [
    { readingId? := some "R.PHIL.FS001.R1"
      readingLabel := "The adjective by itself gives endless activity to both groups"
      status := .linguisticallyRuledOut
      grammaticalReason :=
        "Neither adjective supplies a verb of experiencing. The modified nouns supply the kind of thing \
        that endures." },
    { readingId? := some "R.PHIL.FS001.R2"
      readingLabel := "The second occurrence means forever and the first means temporarily solely by position"
      status := .linguisticallyRuledOut
      grammaticalReason :=
        "Identical inflection and parallel εἰς phrases give no signal for switching lexical senses \
        between the two clauses." },
    { readingId? := some "R.OT.DAN.12.2-3.AGE_LONG_REVERSAL"
      readingLabel := "The coming age reverses the earthly fortunes of the awakened"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "The two outcomes follow awakening from the dust. The age supplies a common horizon. A subsequent \
        end to disgrace would need further evidence." },
    { readingId? := some "R.GA.MATT25.46.CONDITIONAL_CESSATION"
      readingLabel := "The penalty endures as a permanent loss of life"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Life may endure as lived and a sentence as executed. This gives lasting force to both outcomes \
        with one sense of the adjective." },
    { readingId? := some "R.HIS.AUGUSTINE.SYMMETRIC_ENDLESS_PENALTY"
      readingLabel := "Life and experienced punishment both continue"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "The common modifier and the personal destinations support this construal if the condemned \
        subsist to undergo the penalty." }]
  frictionResolutionSummary :=
    "Symmetry puts a burden on any proposal that judgment simply expires. The Augustinian model \
    spells out what perpetual collection would require under its rules of justice and embodiment, \
    including outstanding desert at each epoch. The adjective supplies no measure of desert."
  formalWitnessTheorem := `DDF.Rivals.AugustinianReformedECT.ect_iff_desert_at_each_epoch

private def permanentResult : PhilologicalDossier where
  dossierId := "PHIL.FS.002"
  hingeOrDomain := "Hinge 4, irreversible judgment"
  title := "An action whose result endures"
  sourceIds := ["SRC.NT.JUDE.7", "SRC.NT.2THESS.1.7-10", "SRC.NT.CR.HEB.5.7-9"]
  language := .greek
  originalPhrase := "πυρὸς αἰωνίου / ὄλεθρον αἰώνιον / σωτηρίας αἰωνίου / κρίματος αἰωνίου / αἰωνίαν λύτρωσιν"
  transliteration := "pyros aiōniou / olethron aiōnion / sōtērias aiōniou / krimatos aiōniou / aiōnian lytrōsin"
  morphologicalAndSyntacticAnalysis :=
    "In the bound passage, Heb 5:7-9, eternal salvation is what Christ secures for those who obey him. \
    Two further passages supply the parallels for judgment and redemption. In Heb 6:2 κρίματος αἰωνίου \
    can name a verdict whose force endures. Heb 9:12 tests the reading against an explicitly completed \
    action. The finite verb εἰσῆλθεν has ἐφάπαξ, once for all, and the aorist middle participle \
    εὑράμενος takes eternal redemption as its object. A completed act can secure an irreversible result. \
    The adjective has no verbal aspect of its own. In 2 Thess 1:9 the accusative ὄλεθρον αἰώνιον \
    specifies the penalty in δίκην τίσουσιν. Destruction can name the resulting ruin."
  secondTempleAndManuscriptEvidence :=
    "Jude 7 presents the cities as an example (πρόκεινται). The critical text and B describe them with \
    δίκην ὑπέχουσαι, ‘undergoing a penalty’. א reads δίκην οὐκ ἔχουσιν, with explicit negation, and A \
    reads ὑπερέχουσαι. In the critical text πυρὸς αἰωνίου can qualify the example or the penalty. Wis \
    10:7 recalls the smoking waste and 2 Pet 2:6 the ashes. In 2 Thess 1:8 א and A have ἐν πυρὶ φλογός. \
    B has ἐν φλογὶ πυρός. At 1:9 A spells the destruction term ὀλέθριον. The echo of Isa 2:19 LXX allows \
    ἀπό to mark either the source of ruin or exclusion from the Lord's presence."
  readingVerdicts := [
    { readingId? := some "R.PHIL.FS002.R1"
      readingLabel := "Eternal redemption and eternal judgment require acts that are never complete"
      status := .linguisticallyRuledOut
      grammaticalReason :=
        "Heb 9:12 presents redemption as obtained through one entry. This counterexample defeats a rule \
        extending the duration of every action named by a noun." },
    { readingId? := some "R.ER.JUDE7.IRREVERSIBLE_EXTINCTION_TYPE"
      readingLabel := "Sodom exemplifies the permanent effect of a completed burning"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "The cities themselves stand as the example. Their ruin remains visible without an urban fire \
        still burning." },
    { readingId? := some "R.ER.JUDE7.ONGOING_PENALTY_TYPE"
      readingLabel := "The inhabitants continue to experience a penalty"
      status := .linguisticallyConstrained
      grammaticalReason :=
        "The participle printed in the critical text and found in B supports this reading if the cities \
        stand for their inhabitants and the penalty outlasts the burning. The explicit negation in א \
        changes the argument." },
    { readingId? := some "R.ER.2THESS1.CONDITIONAL_EXTINCTION"
      readingLabel := "Destruction takes effect as irreversible loss of existence"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "A result reading fits the accusative in apposition to the penalty. The lasting effect can \
        consist in the life lost." },
    { readingId? := some "R.ER.2THESS1.ETERNAL_EXCLUSION"
      readingLabel := "The ruined continue in exclusion from the Lord's presence"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "ὄλεθρος can name a lasting condition of ruin. The separative sense of ἀπό supports exclusion if \
        the persons endure in that condition." },
    { readingId? := some "R.ER.2THESS1.AGE_LONG_PURIFICATION"
      readingLabel := "Judgment eventually removes the persecutors' hostility"
      status := .linguisticallyConstrained
      grammaticalReason :=
        "The persecutors bear the penalty. Identifying only their hostility as destroyed and supplying \
        subsequent healing takes an additional premise." }]
  frictionResolutionSummary :=
    "The Hebrews parallels establish the grammatical possibility of a permanent result. Jude supplies \
    a historical image for it. The conditional model makes permanent loss follow decisive refusal. \
    Whether anyone refuses decisively remains a separate question."
  formalWitnessTheorem := `DDF.Rivals.ConditionalImmortalitySteelman.permanent_loss_iff

private def aimsOfPunishment : PhilologicalDossier where
  dossierId := "PHIL.FS.003"
  hingeOrDomain := "Hinge 4, the purpose of punishment"
  title := "Who benefits from κόλασις?"
  sourceIds := ["SRC.NT.MATT.25.41-46", "SRC.HIS.PHILO.DEOP"]
  language := .greek
  originalPhrase := "κόλασιν αἰώνιον / κόλασις … τιμωρία / ἐπὶ δειναῖς κολάσεσιν"
  transliteration := "kolasin aiōnion / kolasis … timōria / epi deinais kolasesin"
  morphologicalAndSyntacticAnalysis :=
    "Aristotle, Rhetoric 1.10.17 (1369b), distinguishes κόλασις for the sake of the sufferer \
    from τιμωρία for the satisfaction of the punisher. The distinction concerns purpose and \
    licenses a corrective use. Matthew's κόλασιν is the accusative singular of the feminine \
    action noun κόλασις and follows εἰς. It names the penalty \
    to which people go. The judicial separation and the reasons given in 25:41-45 identify the \
    offense. The sentence supplies neither a pruning metaphor nor a clause specifying a cure."
  secondTempleAndManuscriptEvidence :=
    "In 2 Macc 4:38 the execution of Andronicus for murdering Onias is his deserved κόλασις. In 4 Macc \
    8:9 the tyrant threatens the brothers with terrible punishments, κολάσεσιν, and death under torture. \
    Conversely, 2 Macc 6:12 assigns τὰς τιμωρίας a disciplinary purpose for the people. The bound \
    excerpt of Philo, De Opificio Mundi 20 and 24, concerns the creative Logos. In a different passage, \
    On Creation 156, he uses κολάσεις for the penalties in Eden. In Embassy to Gaius 7 he says \
    punishment often corrects offenders and can instruct onlookers. Josephus, Antiquities 16 §4, calls \
    Herod's harsh penalty both κόλασις and τιμωρία in the same assessment."
  readingVerdicts := [
    { readingId? := some "R.PHIL.FS003.R1"
      readingLabel := "Every κόλασις is remedial pruning that heals its recipient"
      status := .linguisticallyRuledOut
      grammaticalReason :=
        "The deserved execution in 2 Macc 4:38 uses the noun for a lethal sanction. Etymology cannot \
        supply Matthew with a promised recovery." },
    { readingId? := some "R.PHIL.FS003.R2"
      readingLabel := "κόλασις can only mean retribution and excludes correction"
      status := .linguisticallyRuledOut
      grammaticalReason :=
        "Aristotle explicitly considers the sufferer's interest, and Philo still specifies correction as \
        a purpose in Jewish Greek." },
    { readingId? := some "R.GA.MATT25.46.RESTORATIVE_PRUNING"
      readingLabel := "The judicial penalty ultimately corrects the person"
      status := .linguisticallyConstrained
      grammaticalReason :=
        "A corrective purpose lies within the attested range. Successful correction in every case \
        requires evidence beyond the choice of noun." },
    { readingId? := some "R.GA.MATT25.46.ECT"
      readingLabel := "The sentence imposes an enduring punitive experience"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Penal usage fits the separation and the repeated αἰώνιον. To understand this as a felt penalty \
        throughout, the condemned must continue as its subjects." }]
  frictionResolutionSummary :=
    "Matthew establishes accountability. A further account of the will explains how correction \
    might end in consent. The formal witness requires the removal of obstruction and a premise \
    about what could still motivate withholding assent."
  formalWitnessTheorem := `DDF.Rivals.UniversalReconciliationSteelman.assent_after_purification

private def wholePersonAndSecondDeath : PhilologicalDossier where
  dossierId := "PHIL.FS.004"
  hingeOrDomain := "Hinge 4, mortality and the grounds of final judgment"
  title := "The whole person, the corpses, and the second death"
  sourceIds := ["SRC.NT.MATT.10.28", "SRC.OT.WP.ISA.66.22-24", "SRC.OT.MAL.4.1-3",
    "SRC.NT.REV.14.9-11", "SRC.NT.REV.20.10-15", "SRC.NT.1COR.15.35-54",
    "SRC.PREM.H4.VOLUNTARY_SEAL_POLICY"]
  language := .greek
  originalPhrase := "καὶ ψυχὴν καὶ σῶμα ἀπολέσαι ἐν γεέννῃ / פִגְרֵי / שֹׁרֶשׁ וְעָנָף / ὁ θάνατος ὁ δεύτερος"
  transliteration := "kai psychēn kai sōma apolesai en geennē / pigrê / šōreš wəʿānāp̄ / ho thanatos ho deuteros"
  morphologicalAndSyntacticAnalysis :=
    "Matt 10:28 contrasts the limits of human killers with the capacity of the one to be feared. \
    Both accusatives depend on ἀπολέσαι, the aorist active infinitive governed by δυνάμενον. \
    ψυχή is within the scope of divine destruction. ἀπόλλυμι can also describe ruin or loss \
    (the lost sheep in Matt 10:6). In Isa 66:24 פִגְרֵי is the plural construct of פֶּגֶר, a \
    corpse. People see the dead rebels. The worm and the fire are the subjects of the enduring \
    activity. Mal 4:1 (MT 3:19) leaves the wicked neither root nor branch. In 1 Tim 6:16 God \
    alone possesses immortality, ὁ μόνος ἔχων ἀθανασίαν. In 1 Cor 15:53 the mortal puts it on."
  secondTempleAndManuscriptEvidence :=
    "In Isa 66:24, 1QIsaᵃ (col. LIV, lines 17-18) preserves the description of the corpses, and the \
    LXX names bodily remains, τὰ κῶλα. Judith 16:17 reuses the worms and fire and adds felt weeping. \
    Rev 14:9-11 explicitly threatens the beast's worshippers with torment and no rest day or \
    night. The ages formula qualifies the rising smoke of their torment. In Rev 20:10 the devil, beast \
    and false prophet undergo unending torment. At 20:12 A has ἐνώπιον τοῦ θρόνου and mentions another \
    book being opened. א has ἐπὶ τοῦ θρόνου and retains the reference to life in a shorter sequence \
    without that opening clause. Verses 14-15 consign Death, Hades and those absent from the book of \
    life to the lake called the second death. In 1 Cor 15:44 A, P46, א, B and C support εἰ ἔστιν. At \
    15:49 NA28 and B have future φορέσομεν, P46, A and C hortatory φορέσωμεν. At 15:51 B says not all \
    sleep and all are changed, C says all sleep and not all are changed, and P46 has a negative in both \
    clauses. The scope of transformation depends on the reading."
  readingVerdicts := [
    { readingId? := some "R.GA.MATT10.28.RUIN_WITHOUT_EXTINCTION"
      readingLabel := "An intrinsically persisting human life can undergo irreversible divine ruin"
      status := .linguisticallyConstrained
      grammaticalReason :=
        "Both ψυχή and body can be destroyed. The lost sheep in Matt 10:6 and 18:12 illustrate a sense \
        of ἀπόλλυμι compatible with persistence. First Timothy 6:16 predicates immortality uniquely of \
        God. An account of intrinsic persistence through ruin requires further argument." },
    { readingId? := some "R.GA.MATT10.28.ONTOLOGICAL_DESTRUCTION"
      readingLabel := "Divine power to destroy both soul and body in Gehenna denotes real conditional cessation of life"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Pairs transitive aorist ἀπολέσαι over both ψυχή and σῶμα with conditional immortality \
        witnesses (1 Tim 6:16; 1 Cor 15:53; Mal 4:1-3), directly sustaining voluntary/conditional \
        cessation as an admissible reading." },
    { readingId? := some "R.PHIL.FS004.R1"
      readingLabel := "The warning exempts ψυχή from the divine ability named by ἀπολέσαι"
      status := .linguisticallyRuledOut
      grammaticalReason :=
        "The one infinitive takes the coordinated objects ψυχήν and σῶμα. The stated power reaches both, \
        whether destruction is understood as ruin or loss of life." },
    { readingId? := some "R.PHIL.FS004.R2"
      readingLabel := "Isaiah's word for the objects on view literally denotes conscious, tormented souls"
      status := .linguisticallyRuledOut
      grammaticalReason :=
        "The Hebrew construct names corpses. The possessive suffix on their worm identifies whose bodies \
        are in view and assigns sensation to no one." },
    { readingId? := some "R.GA.MATT10.28.WARNING_CAPABILITY"
      readingLabel := "The warning establishes power over the whole person"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "The participle of ability warrants the imperative to fear. It leaves the actual fate of \
        particular people open." },
    { readingId? := some "R.ER.REV20.SECOND_DEATH_EXTINCTION"
      readingLabel := "Second death signifies final loss of life"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Death names the fate, and the corpses, stubble, and ashes supply concrete precedents for \
        irreversible destruction." },
    { readingId? := some "R.ER.REV20.ECT_SHARED_FATE"
      readingLabel := "God sustains human beings to share the unending penalty of the devil"
      status := .linguisticallyConstrained
      grammaticalReason :=
        "Rev 14:9-11 describes the human worshippers' experience and the enduring smoke. Rev 20:10 \
        assigns unending torment to three figures. Extending that duration and experience to every \
        person in 20:15 requires another inference." },
    { readingId? := some "R.ER.REV20.REFINING_CRUCIBLE"
      readingLabel := "The lake consumes evil and its human subjects eventually return"
      status := .linguisticallyConstrained
      grammaticalReason :=
        "Death and Hades are personified, so a figurative reading is available. No verb here describes \
        purification or a person's departure from the lake." }]
  frictionResolutionSummary :=
    "Matthew's warning establishes ability. Annihilation and irreversible ruin of a persisting person \
    are both possible senses of destruction. Under the model's policy honoring only voluntary seals, \
    cessation requires a qualified seal. Eventual willing return and perpetual experienced punishment \
    likewise depend on further premises."
  formalWitnessTheorem := `DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.cessation_iff_voluntary_seal

private def adamAndChrist : PhilologicalDossier where
  dossierId := "PHIL.FS.005"
  hingeOrDomain := "Hinge 4, the scope and manner of reconciliation"
  title := "All in Adam, all in Christ, and all things under his feet"
  sourceIds := ["SRC.NT.ROM.5.12-21", "SRC.NT.ROM.5.18-19", "SRC.NT.1COR.15.12-28", "SRC.NT.ACTS.3.21",
    "SRC.NT.COL.1.15-20"]
  language := .greek
  originalPhrase := "εἰς πάντας ἀνθρώπους / πάντες ζῳοποιηθήσονται / πάντα ἐν πᾶσιν / ἀποκαταστάσεως πάντων / ἀποκαταλλάξαι τὰ πάντα"
  transliteration := "eis pantas anthrōpous / pantes zōopoiēthēsontai / panta en pasin / apokatastaseōs pantōn / apokatallaxai ta panta"
  morphologicalAndSyntacticAnalysis :=
    "Rom 5:18 repeats εἰς πάντας ἀνθρώπους in two verbless clauses. Verse 19 repeats οἱ πολλοί \
    and balances an aorist passive, were constituted sinners, with a future passive, will be \
    constituted righteous. In 1 Cor 15:22 each πάντες stands within an Adam or Christ phrase. \
    Verse 23 specifies an order and names those who belong to Christ. In vv. 25-28 enemies, \
    death, and the Son all figure in the account of subjection. The Son's own subjection makes \
    voluntary subjection intelligible. The verb ὑποτάσσω leaves the mode of each enemy's submission open."
  secondTempleAndManuscriptEvidence :=
    "P46 preserves Rom 5:18-19 with local damage. At 5:18 א has ἀνθρώπου written then cancelled after the first ἑνός. At 1 Cor \
    15:24 A reads present-stem παραδιδῷ for handing over the kingdom. Paul brings the enemies of Ps \
    109:1 LXX (MT 110:1) together with the ‘all things’ of Ps 8:7 LXX and excepts the one who subjects \
    them in 1 Cor 15:27. In Acts 3:21 the genitive plural ὧν can refer by attraction to the things \
    promised or refer to the times of restoration. The prophets' announcement of ‘these days’ in 3:24 \
    supports the latter. Col 1:20 pairs earth and heaven in peace through the cross. P46 lacks 1:15, \
    reads ὅτι πάντα δι᾽ αὐτοῦ in 1:16 and retains the second δι᾽ αὐτοῦ after the cross in its corrected \
    1:20. Col 1:23 addresses hearers conditionally, and 2:15 depicts disarmed powers."
  readingVerdicts := [
    { readingId? := some "R.ER.ROM5.UNIVERSAL_SYMMETRY"
      readingLabel := "The two heads act for the same humanity"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "The repeated prepositional phrase has the same wording and the future in v. 19 describes an \
        effective outcome. Extending that effect to each person requires a scope judgment. No recovery rate follows." },
    { readingId? := some "R.ER.ROM5.FAITH_RECEPTION"
      readingLabel := "The recipients in 5:17 receive by faith"
      status := .linguisticallyAdmissible
      grammaticalReason := "Reading λαμβάνοντες alongside 5:1 connects reception with faith. Whether anyone finally refuses and what then follows are separate questions." },
    { readingId? := some "R.ER.ROM5.PROVISIONAL_OFFER"
      readingLabel := "Provision reaches all and is realized in those who receive"
      status := .linguisticallyConstrained
      grammaticalReason :=
        "Those receiving the gift appear in 5:17. Applying that qualification to 5:18 is possible. \
        Verse 19 says that people will be constituted righteous and uses no verb of offering." },
    { readingId? := none
      readingLabel := "The two occurrences of πάντες can embrace the same humanity in death and vivification"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Paul balances all who die in Adam with all who will be made alive in Christ. The future passive \
        ζῳοποιηθήσονται predicates life of the second group. The parallel allows both groups the same \
        extent." },
    { readingId? := some "R.ER.1COR15.UNIVERSAL_VIVIFICATION"
      readingLabel := "Universal vivification and subjection point toward universal free reconciliation"
      status := .linguisticallyConstrained
      grammaticalReason :=
        "The abolition of death and ‘God all in all’ give the argument cosmic scope. Resurrection allows \
        distinct subsequent judgments. A conclusion about the free assent of each person needs more than \
        vivification or subjection." },
    { readingId? := some "R.ER.1COR15.TAGMA_RESTRICTED"
      readingLabel := "Those made alive are all who belong to Christ"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "The phrase in Christ can delimit the second πάντες and v. 23 names his people. This reading must \
        still explain the abolition of death and the comprehensive language of v. 28." },
    { readingId? := some "R.PHIL.FS005.R1"
      readingLabel := "The verb of subjection itself guarantees the willing conversion of every enemy"
      status := .linguisticallyRuledOut
      grammaticalReason :=
        "Underfoot imagery applies even to death, an enemy to be abolished. Subordination expresses an \
        order of authority. The disposition of a personal subject needs its own evidence." },
    { readingId? := some "R.GA.ACTS3.21.NON_COERCIVE_UNIVERSAL_OFFER"
      readingLabel := "Prophetic restoration accompanies a genuine summons to turn"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Whether ὧν identifies the things promised or the times announced, Acts 3:19 calls the hearers \
        to turn and 3:23 warns those who refuse to listen." },
    { readingId? := some "R.GA.ACTS3.21.UNIVERSAL_RESTORATION"
      readingLabel := "The promised restoration includes the eventual willing return of every person"
      status := .linguisticallyConstrained
      grammaticalReason :=
        "ἀποκατάστασις names restoration and πάντων gives it breadth. Neither possible antecedent of ὧν \
        specifies the eventual willing response of every individual." },
    { readingId? := some "R.ER.COL1.COSMIC_RESTORATION"
      readingLabel := "Reconciliation embraces all creation"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "The object τὰ πάντα in 1:20 recalls what was created in 1:16. The earth and heaven pair gives \
        the peace made through the cross cosmic scope." },
    { readingId? := some "R.ER.COL1.PACIFICATION_ORDER"
      readingLabel := "Cosmic peace includes the pacification of hostile powers"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "The defeated powers in 2:15 give a sense in which an entire order can be reconciled while the \
        personal response of each enemy remains a further question." }]
  frictionResolutionSummary :=
    "The parallel clauses support a common human scope for vivification. The formal result requires the \
    background conditions for each will, the exclusion of final clear-eyed refusal, welcome, and \
    noncoercion to conclude universal free reconciliation."
  formalWitnessTheorem := `DDF.Rivals.UniversalReconciliationSteelman.universal_free_reconciliation

private def openGates : PhilologicalDossier where
  dossierId := "PHIL.FS.006"
  hingeOrDomain := "Hinge 4, entry into the renewed city"
  title := "The gates stay open and the city has an outside"
  sourceIds := ["SRC.NT.REV.21.24-27", "SRC.NT.REV.21.1-8", "SRC.NT.CR.REV.22.14-17"]
  language := .greek
  originalPhrase := "οἱ βασιλεῖς τῆς γῆς / οὐ μὴ κλεισθῶσιν / ἔξω / ὁ θέλων λαβέτω"
  transliteration := "hoi basileis tēs gēs / ou mē kleisthōsin / exō / ho thelōn labetō"
  morphologicalAndSyntacticAnalysis :=
    "The kings of the earth gather with the beast for battle in Rev 19:19. After the judgment \
    the same title is nominative in 21:24 and the kings bring their glory into the city. In \
    21:25 οὐ μή with an aorist passive subjunctive emphatically denies the closing of the gates \
    by day, and there is no night. Verse 27 uses οὐ μή again to exclude entry by anything unclean. \
    Rev 21:8 assigns the second death, and 22:15 locates offenders outside. In 22:17 the thirsty \
    are called to come and ὁ θέλων, whoever wills, is invited to take the water freely."
  secondTempleAndManuscriptEvidence :=
    "Isa 60:11-12 LXX keeps the gates open for nations and their kings while announcing ruin for nations \
    that refuse service. At Rev 21:24 the Textus Receptus adds τῶν σωζομένων, ‘of those being saved’. \
    The SBL and Robinson-Pierpont Byzantine editions lack that qualification. At 22:14 א and A read of \
    washing robes, while 046 and many later copies read of doing the commandments. Both identify a \
    qualification for entry. At 22:15 א has ποιῶν καὶ φιλῶν and A has φιλῶν καὶ ποιῶν in the description \
    of falsehood. At 22:17 א and A read aorist imperative λαβέτω. The Textus Receptus has present \
    imperative λαμβανέτω. Both invite the willing to take water and leave the timing of any change of \
    status open."
  readingVerdicts := [
    { readingId? := some "R.PHIL.FS006.R1"
      readingLabel := "Open gates give unqualified entry while defilement persists"
      status := .linguisticallyRuledOut
      grammaticalReason :=
        "The emphatic exclusion in 21:27 is as explicit as the open gates in 21:25, and 22:15 still names \
        those outside." },
    { readingId? := some "R.ER.REV21.POST_JUDGMENT_RESTORATION"
      readingLabel := "Formerly hostile kings enter after judgment"
      status := .linguisticallyConstrained
      grammaticalReason :=
        "The repeated title and reversal of allegiance support a restoration of kingship. Identifying \
        each entrant with an individual judged in 19:19 goes beyond the corporate title." },
    { readingId? := some "R.ER.REV21.REDEEMED_NATIONS_BOUNDARY"
      readingLabel := "The city is secure and the nations entering it are reconciled"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "The absence of night explains the open gates. The Lamb's book in 21:27 supplies the \
        qualification for actual entry." },
    { readingId? := some "R.CR.REV22.OPEN_GATE_POSTJUDGMENT_INVITATION"
      readingLabel := "The invitation can reach those pictured outside"
      status := .linguisticallyConstrained
      grammaticalReason :=
        "The juxtaposition with 22:15 and the unrestricted whoever wills support the proposal. The \
        epilogue also addresses living hearers and gives no timetable for later entry." },
    { readingId? := some "R.CR.REV22.PERMANENT_EXCLUSION_PRESENT_CALL"
      readingLabel := "A final boundary warns those hearing the invitation now"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "The churches addressed in 22:16 can respond to the imperatives in 22:17. A continuing invitation \
        in the hearing community fits the final judicial scene." }]
  frictionResolutionSummary :=
    "The reversal of the kings' role and the moral boundary both survive the textual variant. \
    To infer the return of every individual from a renewed people would also require continuity \
    for every bearer. The witness states that requirement for universal embodied return."
  formalWitnessTheorem := `DDF.Theology.NewCreationResurrectionAndContinuity.universal_restoration_iff

private def proclamationToTheDead : PhilologicalDossier where
  dossierId := "PHIL.FS.007"
  hingeOrDomain := "Hinges 4 and 5, encounter after death and lifetime hiddenness"
  title := "When did the dead hear, and what did the spirits hear?"
  sourceIds := ["SRC.NT.CR.1PET.3.18-22", "SRC.NT.CR.1PET.4.6", "SRC.NT.CR.HEB.9.27-28",
    "SRC.HISX.1ENOCH", "SRC.PREM.H5.POSTMORTEM_RATIO_INVARIANCE"]
  language := .greek
  originalPhrase := "τοῖς ἐν φυλακῇ πνεύμασιν … ἐκήρυξεν / νεκροῖς εὐηγγελίσθη / ἅπαξ ἀποθανεῖν, μετὰ δὲ τοῦτο κρίσις"
  transliteration := "tois en phylakē pneumasin … ekēryxen / nekrois euēngelisthē / hapax apothanein, meta de touto krisis"
  morphologicalAndSyntacticAnalysis :=
    "In 1 Pet 3:18-20 the contrast of flesh and spirit leads to ἐν ᾧ, in which, and πορευθείς, \
    having gone. The aorist active ἐκήρυξεν reports a proclamation without giving its content. \
    The spirits in custody are the dative addressees. Their disobedience is dated to Noah's days. \
    In 4:6 the aorist passive εὐηγγελίσθη expressly names good news. The dative νεκροῖς \
    identifies the recipients but leaves open whether they were dead when they heard or were dead \
    when described. The purpose clause moves from being judged in flesh to living in spirit."
  secondTempleAndManuscriptEvidence :=
    "In the purpose clause of 1 Pet 3:18 P72 and B have ὑμᾶς, A has ἡμᾶς, and א lacks an object pronoun \
    there despite its earlier ὑπὲρ ἡμῶν. P72 has ἐν πνεύματι in the vivification clause. B's bare dative \
    πνεύματι permits readings of sphere or means. The bound Enochic extracts (1 Enoch 22:4 and 46:3) \
    concern judgment and a humanlike figure. The separate Watchers narrative in 12-16 supplies the \
    parallel of judgment proclaimed after a failed petition. In 1 Pet 3:22 πορευθείς recurs at Christ's \
    ascent and the powers are subjected to him. Heb 9:27-28 orders death and judgment alongside Christ's \
    single offering and subsequent appearance. ἅπαξ modifies dying. The sequence leaves the interval and \
    what can be learned at judgment open."
  readingVerdicts := [
    { readingId? := some "R.CR.1PET3.VICTORY_HERALD_TO_WATCHERS"
      readingLabel := "Christ heralds victory to rebellious spirits"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "The Flood setting, the custodial spirits, the two instances of going, and the subjection of \
        powers in 3:22 suit an announcement of victory." },
    { readingId? := some "R.CR.1PET3.NOAHIC_PREINCARNATE_PROCLAMATION"
      readingLabel := "Christ preached through Noah to people now in custody"
      status := .linguisticallyConstrained
      grammaticalReason :=
        "Noah's days explicitly date the refusal. This construction also dates the preaching there and \
        supplies Noah as its human agent." },
    { readingId? := some "R.CR.1PET3.POSTMORTEM_GOSPEL_ENCOUNTER"
      readingLabel := "Christ brought saving news to the human dead"
      status := .linguisticallyConstrained
      grammaticalReason :=
        "The death and vivification sequence supports a subsequent encounter. Reading the spirits as \
        human and the proclamation as an offer of salvation draws on 4:6." },
    { readingId? := some "R.CR.1PET4.6.POSTMORTEM_EVANGELIZATION"
      readingLabel := "Recipients already dead received good news"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Νεκροῖς marks the recipients of εὐηγγελίσθη. They can be described as dead at the time of \
        preaching. The dative itself supplies no date for their deaths." },
    { readingId? := some "R.CR.1PET4.6.DECEASED_BELIEVERS_PRE_DEATH"
      readingLabel := "Believers heard the gospel in life and have since died"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "The living and dead in 4:5 are viewed with respect to judgment. The writer can describe as dead \
        people who heard the good news while alive. The same recipient dative fits this chronology." },
    { readingId? := some "R.PHIL.FS007.R1"
      readingLabel := "Once in Heb 9:27 grammatically limits the opportunities for hearing"
      status := .linguisticallyRuledOut
      grammaticalReason :=
        "The infinitive governed here is ἀποθανεῖν, to die. The matching ἅπαξ in v. 28 qualifies Christ's \
        offering." },
    { readingId? := some "R.CR.HEB9.POSTMORTEM_FINALITY_CUTOFF"
      readingLabel := "Death closes every opportunity for a first adequate encounter"
      status := .linguisticallyConstrained
      grammaticalReason :=
        "The sequence supports final accountability. The cutoff also assumes that judgment cannot itself \
        afford recognition or be preceded by an encounter." },
    { readingId? := some "R.CR.HEB9.SINGULARITY_ANALOGY_NOT_CUTOFF"
      readingLabel := "The analogy establishes a single death followed by judgment"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "καθ᾽ ὅσον in v. 27 is answered by οὕτως καί in v. 28. The comparison concerns the \
        unrepeatability of the decisive events." }]
  frictionResolutionSummary :=
    "Someone dying without adequate clarity could encounter the truth at or before judgment. \
    These clauses give no guarantee about which persons do so. Under Hinge 5, adding a possible \
    unobserved encounter preserves the likelihood ratio of the observed lifetime record."
  formalWitnessTheorem :=
    `DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness.MortalStudy.postmortem_preserves_likelihood_ratio

private def testingByFire : PhilologicalDossier where
  dossierId := "PHIL.FS.008"
  hingeOrDomain := "Hinge 4, testing, purification, and consumption"
  title := "What survives the fire?"
  sourceIds := ["SRC.OT.MAL.3.2-3", "SRC.OT.MAL.4.1-3", "SRC.NT.1COR.3.11-15",
    "SRC.NT.MARK.9.43-49", "SRC.NT.CR.HEB.12.22-29", "SRC.NT.HEB.10.26-31"]
  language := .hebrew
  originalPhrase := "מְצָרֵף וּמְטַהֵר / σωθήσεται … ὡς διὰ πυρός / πυρὶ ἁλισθήσεται / πῦρ καταναλίσκον"
  transliteration := "məṣārēp̄ ûməṭahēr / sōthēsetai … hōs dia pyros / pyri halisthēsetai / pyr katanaliskon"
  morphologicalAndSyntacticAnalysis :=
    "In Mal 3:2-3 the two Piel masculine singular participles depict a refiner purifying silver. \
    The sons of Levi become the explicit human object and resume making offerings. Mal 4:1-3 \
    (MT 3:19-21) changes the material to stubble and the residue to ashes. In 1 Cor 3:13-15 \
    fire tests the quality of each builder's work. The subject shifts from the work that burns \
    to αὐτός, the builder who suffers loss yet will be saved. The ὡς in as through fire marks \
    a comparison. In Heb 12:29 the participle καταναλίσκον characterizes God's fire and grounds \
    the appeal to reverent worship in v. 28. Heb 10:27 specifies adversaries as the object of \
    ἐσθίειν, to devour."
  secondTempleAndManuscriptEvidence :=
    "Mal 3:3 LXX retains the sons of Levi, and Heb 12:29 echoes Deut 4:24 LXX. At Mark 9:49 B reads \
    ἁλισθήσεται, ‘will be salted’, of everyone with fire. D gives the sacrifice salted with salt, \
    echoing Lev 2:13, and A gives both sayings. W has ἀλισγηθήσεται, a future passive of ἀλισγέω, \
    ‘defile’. A purification argument based on salt depends on which text is read. At 1 Cor 3:13 P46 and \
    א omit αὐτό after πῦρ, while A and B include it. At Heb 12:28 P46 corrects ἔχομεν to ἔχωμεν and \
    writes aorist λατρεύσωμεν. א writes ἔχομεν and λατρεύομεν, both with omicron."
  readingVerdicts := [
    { readingId? := some "R.OT.MAL.3.2-3.LEVITES_REFINED"
      readingLabel := "Refining restores the Levites to service"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "The people purified become the people presenting offerings in righteousness. Their continuity \
        through the judgment is explicit." },
    { readingId? := some "R.ER.1COR3.MINISTERIAL_REWARD_LOSS"
      readingLabel := "The builder loses the work and survives the test"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Paul distinguishes what was built, the reward at issue, and the emphatic αὐτός who is saved. The \
        foundation laid in v. 11 limits the immediate application." },
    { readingId? := some "R.GA.MARK9.PURIFYING_SALT_FIRE"
      readingLabel := "Salting with fire can describe a purifying ordeal"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "In B the dative πυρί gives the means of salting. The call to peace and the sacrificial parallel \
        support a formative reading of the salting text. W's verb of defilement supplies different \
        evidence." },
    { readingId? := some "R.OT.MAL.4.1-3.COMPLETE_CONSUMPTION"
      readingLabel := "The burning day consumes the wicked like stubble"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "The wicked become ashes underfoot. The passage supplies no valuable metal surviving its furnace." },
    { readingId? := some "R.ER.1COR3.PURGATIVE_FIRE_PARADIGM"
      readingLabel := "Paul's builder supplies a pattern for eventual purification of persons"
      status := .linguisticallyConstrained
      grammaticalReason :=
        "A saved builder is a real precedent for survival through judgment. Generalizing to every person \
        requires extending the class of builders and the object of testing." },
    { readingId? := some "R.PHIL.FS008.R1"
      readingLabel := "Every person whose work burns in 1 Cor 3:15 is consumed with it"
      status := .linguisticallyRuledOut
      grammaticalReason :=
        "σωθήσεται is future passive singular. Its emphatically named subject survives the very case in \
        which the work burns up." }]
  frictionResolutionSummary :=
    "Levi's restored worship, the builder's escape, and the ashes of stubble have different \
    outcomes. A theology of universal purification must establish that the obstruction to assent \
    actually clears. The witness models repeated grace with an obstruction that persists."
  formalWitnessTheorem := `DDF.Rivals.UniversalReconciliationSteelman.repeated_grace_without_purification

private def goodnessOfCreation : PhilologicalDossier where
  dossierId := "PHIL.FS.009"
  hingeOrDomain := "Hinge 5, pre-human biological history"
  title := "What God calls very good in Genesis 1:31"
  sourceIds := ["SRC.OT.TH.GEN.1.31", "SRC.OT.GEN.1.26-28", "SRC.EMP.BENTON.2022",
    "SRC.PREMX.BIO.PREHUMAN_DEEP_TIME_SUFFERING"]
  language := .hebrew
  originalPhrase := "טוֹב מְאֹד / וּמִלְאוּ אֶת־הָאָרֶץ וְכִבְשֻׁהָ"
  transliteration := "ṭôb məʾōd / ûmilʾû ʾet-hāʾāreṣ wəḵiḇšuhā"
  morphologicalAndSyntacticAnalysis :=
    "In Gen 1:31 God sees the whole of what he has made. After וְהִנֵּה the masculine singular \
    predicate adjective טוֹב evaluates that whole and the adverb מְאֹד intensifies it. The \
    repeated judgments over light, land, vegetation, and living kinds concern an ordered world \
    fitted to sustain life. In 1:28 the verb כָּבַשׁ occurs as a Qal masculine plural imperative \
    with a feminine singular suffix referring to earth, subdue it. The command envisages human \
    work in a world capable of further change. Its object and mood give no date for the first predation."
  secondTempleAndManuscriptEvidence :=
    "Gen 1:31 LXX has καλὰ λίαν, very good, with the neuter plural matching the things made. \
    In 1:28 the Greek κατακυριεύσατε likewise addresses the humans. The plant-food grant in \
    1:29-30 is real evidence for a peaceable ideal. Gen 9:3 later grants humans meat, and Isa \
    11:6-9 pictures predatory animals at peace. Inferring a zoological chronology for every \
    animal from those texts requires treating the original allocation as an exhaustive diet."
  readingVerdicts := [
    { readingId? := some "R.PHIL.FS009.R1"
      readingLabel := "Very good lexically requires an unchanging world free of all predation"
      status := .linguisticallyRuledOut
      grammaticalReason :=
        "טוֹב evaluates what God surveys, and מְאֹד marks degree. Neither word specifies a diet, an \
        immunity from injury, or a first death." },
    { readingId? := some "R.OTTH.GEN.1.31.WHOLE"
      readingLabel := "The whole life-sustaining order is good and can include predation"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "The scope is all that God has made. Ps 104:21 supplies a biblical example of prey-taking within \
        such a providential order." },
    { readingId? := some "R.OTTH.GEN.1.31.PEACE"
      readingLabel := "The food grant describes an initially peaceable animal world"
      status := .linguisticallyConstrained
      grammaticalReason :=
        "The plants given as food in the preceding verses motivate the inference. Universal prehistoric \
        herbivory adds an exclusive and chronological premise to the grant." }]
  frictionResolutionSummary :=
    "The Benton record collects fossil calibrations of animal divergence. Independently, Bengtson \
    and Zhao (1992) document probable predatory borings in late Precambrian Cloudina shells. A \
    divergence date alone cannot measure felt pain. Genesis need not conflict with pre-human \
    mortality. For a model predicting selective prevention, a uniform conditional likelihood \
    ratio cap below one still compounds across a growing record of pre-human injury."
  formalWitnessTheorem :=
    `DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness.PainPanel.selective_prevention_tends_to_zero

private def preyAndCompassion : PhilologicalDossier where
  dossierId := "PHIL.FS.010"
  hingeOrDomain := "Hinge 5, animal suffering and non-selective providence"
  title := "The lions' prey and the animals of Nineveh"
  sourceIds := ["SRC.OT.PS.104.24-30", "SRC.OT.WP.JON.4.10-11",
    "SRC.PREM.H5.NONSELECTIVE_RESERVE_WEIGHT", "SRC.PREMX.BIO.PREHUMAN_DEEP_TIME_SUFFERING"]
  language := .hebrew
  originalPhrase := "הַכְּפִירִים שֹׁאֲגִים לַטָּרֶף / יִגְוָעוּן / וּבְהֵמָה רַבָּה"
  transliteration := "hakkəp̄îrîm šōʾăḡîm laṭṭārep̄ / yiḡwāʿûn / ûḇəhēmāh rabbāh"
  morphologicalAndSyntacticAnalysis :=
    "The bound Ps 104:24-30 describes provision, death and renewal. The lion line comes earlier in the \
    same poem at 104:21. There the young lions roar for prey (שֹׁאֲגִים, Qal plural participle) and seek \
    their food from God. In vv. 27-29 all wait for food, and when breath is withdrawn יִגְוָעוּן, ‘they \
    expire’, precedes their return to dust. Jonah 4:11 has וַאֲנִי לֹא אָחוּס without an interrogative \
    particle. Jonah's pity for the plant and Nineveh's survival favor the rhetorical question ‘Should I \
    not spare?’ A declarative ‘I will not spare’ is also grammatically possible. Both readings name the \
    many animals. Their role in an argument for sparing the city depends on the question reading."
  secondTempleAndManuscriptEvidence :=
    "Ps 103:21 LXX renders the hunt with ἁρπάσαι, ‘to seize’, beside seeking food from God. Verse 29 \
    retains the return to dust. Jonah 4:11 LXX ends with κτήνη πολλά, ‘many animals’. Editorial question \
    punctuation reflects an interpretation of the Hebrew. Job 38:39-41 also asks who provides prey for \
    the lion and food for the raven."
  readingVerdicts := [
    { readingId? := some "R.PHIL.FS010.R1"
      readingLabel := "The psalm places the lion's hunting outside God's provision"
      status := .linguisticallyRuledOut
      grammaticalReason :=
        "The two halves of v. 21 describe the same lions roaring for prey and seeking their food from \
        God. The hymn includes both actions in its praise." },
    { readingId? := some "R.OT.PS.104.24-30.CREATURELY_DEPENDENCE"
      readingLabel := "Feeding, dying, and renewal all belong to creaturely dependence"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "The same second-person address covers the open hand, the removal of breath, and the sending of \
        breath in v. 30. The prey animal's loss remains real." },
    { readingId? := some "R.OTWP.JON4.NONHUMAN_MORAL_CONSIDERABILITY"
      readingLabel := "On the question reading, Nineveh's animals count in the reason for sparing the city"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "On the usual rhetorical reading, the animals form the last term in the appeal from Jonah's pity \
        for a plant. Reading the unmarked clause as a negative declaration changes that inference." },
    { readingId? := some "R.PREM.H5.POSITIVE_RESERVE"
      readingLabel := "The model assigns positive prior weight to a nonselective creation policy"
      status := .linguisticallyConstrained
      grammaticalReason :=
        "Providential feeding includes predation, and the usual reading of Jonah includes the animals in \
        God's concern. A strictly positive mixture weight requires an independent modeling premise." }]
  frictionResolutionSummary :=
    "On an event of positive probability under the rival forecast, the mixture's likelihood ratio is at \
    least its supplied weight w. The bound also permits w = 0. A strictly positive floor requires \
    choosing w > 0. The psalm leaves the fate of an individual prey animal open."
  formalWitnessTheorem :=
    `DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness.reserved_weight_floor

private def creationInLabor : PhilologicalDossier where
  dossierId := "PHIL.FS.011"
  hingeOrDomain := "Hinges 2 and 5, suffering in hope of renewal"
  title := "Creation groans in labor in Romans 8:18-23"
  sourceIds := ["SRC.NT.ROM.8.18-25", "SRC.OT.GEN.3.1-19", "SRC.OT.PS.104.24-30",
    "SRC.PREMX.BIO.PREHUMAN_DEEP_TIME_SUFFERING"]
  language := .greek
  originalPhrase := "τῇ … ματαιότητι … ὑπετάγη … ἐφ᾽ ἑλπίδι / συστενάζει καὶ συνωδίνει / ἐλευθερωθήσεται"
  transliteration := "tē … mataiotēti … hypetagē … eph’ helpidi / systenazei kai synōdinei / eleutherōthēsetai"
  morphologicalAndSyntacticAnalysis :=
    "In Rom 8:20 creation is the subject of ὑπετάγη, third singular aorist passive, subjected \
    to futility (dative). Οὐχ ἑκοῦσα denies that creation chose it. Διὰ τὸν ὑποτάξαντα \
    points to the one responsible without naming the subjector. The aorist presents the event \
    as a whole and gives no date. Ἐφ᾽ ἑλπίδι frames the subjection in hope, specified in v. 21 \
    by the future passive promise of freedom from corruption. The two present verbs in v. 22 \
    describe collective groaning and labor pains up to now. Verse 23 adds believers' own groaning \
    for adoption, the redemption of their bodies."
  secondTempleAndManuscriptEvidence :=
    "MT Isa 26:17-18 pictures frustrated labor as giving birth to wind. The Greek of v. 18 speaks of \
    πνεῦμα σωτηρίας σου, and v. 19 of the dead rising. In Rom 8:21 P46, A and B read ὅτι, while א reads \
    διότι. The connective bears on whether creation's liberation gives the content of hope or the reason \
    for it. P46 omits υἱοθεσίαν in 8:23. The promise of freedom gives the labor its direction. Gen \
    3:17-19 supplies an Adamic intertext, and Ps 104:29-30 connects mortality and renewal. The subjector \
    remains unnamed."
  readingVerdicts := [
    { readingId? := some "R.PHIL.FS011.R1"
      readingLabel := "The two verbs describe only sterile decay with no promised outcome"
      status := .linguisticallyRuledOut
      grammaticalReason :=
        "συνωδίνει evokes labor pains. The future ἐλευθερωθήσεται explicitly directs hope toward \
        liberation of creation itself." },
    { readingId? := some "R.ER.ROM8.PREHUMAN_TELEOLOGICAL"
      readingLabel := "A creation already subject to transience before humanity awaits liberation"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Subjection in hope and a still-future liberation fit pre-human mortality. The temporal phrase up \
        to now tells how long groaning persists, without giving its starting point." },
    { readingId? := some "R.ER.ROM8.ADAMIC_FALL_SUBJECTION"
      readingLabel := "God's subjection of creation is read through the curse on the ground"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Gen 3 supplies a divine response to human sin, and Rom 5 supplies an Adamic frame. Linking them \
        with v. 20 leaves the onset of all biological mortality unspecified." },
    { readingId? := some "R.ER.ROM8.HUMAN_AGENT_SUBJECTOR"
      readingLabel := "Adam or humankind is the one who subjected creation"
      status := .linguisticallyConstrained
      grammaticalReason :=
        "The substantival participle identifies the agent by an act. Naming Adam requires a link to \
        Genesis, and the reading must explain how the subjection carries hope of release." },
    { readingId? := some "R.PREMX.BIO.DEEP_TIME_REPAIR_EPISTEMICALLY_OPEN"
      readingLabel := "Hope of renewal leaves the repair of particular animals open"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Creation as a whole is promised freedom. The collective subject and bodily hope do not describe \
        the later history of each animal that has suffered." }]
  frictionResolutionSummary :=
    "Genesis can call the whole good, the psalm can praise the feeding of lions, and Paul can \
    expect release from corruption while acknowledging present pain. In Hinge 2 future relief \
    leaves the historical injury intact. In Hinge 5 marginalizing over unobserved later \
    restoration preserves the likelihood ratio for the recorded pre-human pain."
  formalWitnessTheorem :=
    `DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness.later_restoration_preserves_pain_ratio

private def guiltAndDisaster : PhilologicalDossier where
  dossierId := "PHIL.FS.012"
  hingeOrDomain := "Hinge 2, horror, accountability, and the limits of explanation"
  title := "Can a disaster identify the guilty?"
  sourceIds := ["SRC.OT.JOB.38.1-42.6", "SRC.OT.WP.JOB.1.6-12", "SRC.NT.SYN.LUKE.13.1-5",
    "SRC.NT.JA.JOHN.9.1-7", "SRC.PREM.H2.RESOLVED_HISTORY_PENALTY"]
  language := .hebrew
  originalPhrase := "מִי זֶה מַחְשִׁיךְ עֵצָה בְמִלִּין בְּלִי־דָעַת / ἁμαρτωλοὶ παρὰ πάντας / οὔτε οὗτος ἥμαρτεν οὔτε οἱ γονεῖς αὐτοῦ"
  transliteration := "mî zeh maḥšîḵ ʿēṣāh bəmillîn bəlî-dāʿat / hamartōloi para pantas / oute houtos hēmarten oute hoi goneis autou"
  morphologicalAndSyntacticAnalysis :=
    "Job 38:2 asks who darkens counsel, with a Hiphil participle followed by words without \
    knowledge. The questions about wild creatures in 38-41 expose the limits of Job's sight. \
    Job 42:3 takes up the question and acknowledges those limits. In Luke 13:1-5 παρά with \
    the accusative makes a comparison. Were the slaughtered Galileans worse sinners, or the \
    people crushed at Siloam greater debtors? Jesus answers οὐχί twice and calls the living \
    to repent. In John 9:1-3 the paired οὔτε clauses reject both proposed causes of this man's \
    congenital blindness. They answer a causal question about this case."
  secondTempleAndManuscriptEvidence :=
    "The prologue commends Job (1:8), and in 2:3 God calls his ruin undeserved. Job 42:7 LXX \
    retains the rebuke of the friends for their speech before God. Greek punctuation also matters \
    in John 9:3-4. Read with v. 3, ἵνα φανερωθῇ can give the manifestation of God's works as a \
    purpose. Attaching the clause forward makes that manifestation the purpose of the work required \
    in v. 4. This is a disputed clause division. Under either punctuation the double denial stands."
  readingVerdicts := [
    { readingId? := some "R.PHIL.FS012.R1"
      readingLabel := "These deaths prove greater guilt, or this blindness proves the sin of the man or his parents"
      status := .linguisticallyRuledOut
      grammaticalReason :=
        "Luke rejects the comparative inference for both murder and a falling tower. John rejects the two \
        explanations offered for this blindness, and Job exposes the friends' error." },
    { readingId? := some "R.OT.JOB.38.1-42.6.EPISTEMIC_LIMIT"
      readingLabel := "Job lacks the knowledge to assign a reason to each loss"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "The interrogatives range over regions and creatures beyond Job's oversight. A limit on his \
        knowledge supplies no hidden offense or morally sufficient explanation for his losses." },
    { readingId? := some "R.SYN.LUKE.13.1-5.VICTIMS"
      readingLabel := "The deaths of the Galileans and those at Siloam do not mark them as worse offenders"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "The repeated denial answers the comparative questions. The condition unless you repent addresses \
        the hearers, who also face accountability." },
    { readingId? := some "R.JA.JOHN9.ANTI_RETRIBUTION_RESTORATIVE"
      readingLabel := "Jesus rejects the two proposed causes of this man's blindness and proceeds to heal him"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Both proposed culprits are excluded as the cause of the blindness. The work Jesus proceeds to do \
        in vv. 6-7 gives a concrete referent to the works of God." },
    { readingId? := some "R.JA.JOHN9.INSTRUMENTAL_TELEOLOGY"
      readingLabel := "The blindness was ordained to provide the occasion for this healing"
      status := .linguisticallyConstrained
      grammaticalReason :=
        "A telic ἵνα clause can support a providential purpose. Divine infliction as the means requires a \
        causal premise beyond the passive verb for the works being manifested." }]
  frictionResolutionSummary :=
    "The disasters in Luke do not rank their victims' guilt, and the blindness in John does not identify \
    the man's or his parents' sin as its cause. Job's losses likewise fail to establish the friends' \
    accusation. The Hinge 2 witness gives a resolved case with positive past loss and hiddenness cost in \
    which the observation still lowers the odds under the specified forecasts."
  formalWitnessTheorem := `DDF.Hinges.EvidentialHorrorAndHiddennessHinge.resolution_with_arbitrary_adverse_factor

private def psalmTwentyTwoLament : PhilologicalDossier where
  dossierId := "PHIL.FS.013"
  hingeOrDomain := "Hinge 2, divine hiddenness and unanswered personal lament"
  title := "Unanswered prayer still addressing 'my God' (eli eli lamah azavtani) in Psalm 22:1-2"
  sourceIds := ["SRC.OT.PS.22.1-2"]
  language := .hebrew
  originalPhrase := "אֵלִי אֵלִי לָמָה עֲזַבְתָּנִי ... אֶקְרָא יוֹמָם וְלֹא תַעֲנֶה וְלַיְלָה וְלֹא־דוּמִיָּה לִי"
  transliteration := "ʾēlî ʾēlî lāmâ ʿăzabtānî ... ʾeqrāʾ yômām wəlōʾ taʿăneh wəlaylâ wəlōʾ-dûmiyyâ lî"
  morphologicalAndSyntacticAnalysis :=
    "Psalm 22:2-3 (English 22:1-2) opens with doubled personal vocative אֵלִי אֵלִי ('my God, \
    my God', masculine singular with 1cs possessive suffix) followed by interrogative לָמָה \
    and Qal perfect 2ms עֲזַבְתָּנִי ('why have you forsaken me?'). Verse 3 (Eng. v. 2) deepens \
    the empirical experience of silence: אֶקְרָא יוֹמָם וְלֹא תַעֲנֶה ('I cry by day, yet you \
    do not answer') and by night without respite (וְלֹא־דוּמִיָּה לִי). The grammar canonizes \
    lived divine silence inside Israel's prayer book without collapsing the personal addressee."
  secondTempleAndManuscriptEvidence :=
    "MT (Codex Leningradensis and the Aleppo Codex) and LXX Psalm 21:2-3 (ὁ θεός ὁ θεός μου ... \
    κεκράξομαι ἡμέρας καὶ οὐκ εἰσακούσῃ) preserve the unanswered cry stably, while the published \
    Judaean Desert Psalms inventory preserves no surviving witness to the opening cry at Psalm \
    22:2-3 (surviving Judaean Desert fragments of Psalm 22 cover later verses of the psalm). Both \
    Mark 15:34 and Matthew 27:46 place its Aramaic/Hebrew opening directly on the lips of the \
    crucified Jesus. The text establishes that real experienced silence and abandonment are \
    explicitly acknowledged inside biblical devotion rather than denied."
  readingVerdicts := [
    { readingId? := some "R.OT.PS.22.1-2.UNANSWERED_ADDRESS"
      readingLabel := "Unanswered prayer registers real lived divine silence while persisting in personal address"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in doubled possessive אֵלִי paired with explicit negation וְלֹא תַעֲנֶה \
        across day and night lament." }
  ]
  frictionResolutionSummary :=
    "Psalm 22:1-2 validates honest empirical acknowledgment of unanswered prayer and hiddenness \
    inside Hinge 2 without claiming that lament itself dissolves the adverse evidential weight of \
    prolonged silence."
  formalWitnessTheorem := `DDF.Hinges.EvidentialHorrorAndHiddennessHinge.resolution_with_arbitrary_adverse_factor

private def revelationThreeDoorInvitation : PhilologicalDossier where
  dossierId := "PHIL.FS.014"
  hingeOrDomain := "Hinge 4, non-coercive invitation and voluntary table fellowship"
  title := "Standing at the door and knocking (hesteka epi ten thyran kai krouo) in Revelation 3:19-20"
  sourceIds := ["SRC.NT.CR.REV.3.19-20"]
  language := .greek
  originalPhrase := "ἰδοὺ ἕστηκα ἐπὶ τὴν θύραν καὶ κρούω· ἐάν τις ἀκούσῃ τῆς φωνῆς μου καὶ ἀνοίξῃ τὴν θύραν, εἰσελεύσομαι πρὸς αὐτόν"
  transliteration := "idou hestēka epi tēn thyran kai krouō; ean tis akousē tēs phōnēs mou kai anoixē tēn thyran, eiseleusomai pros auton"
  morphologicalAndSyntacticAnalysis :=
    "In Revelation 3:19-20, loving reproof (ὅσους ἐὰν φιλῶ ἐλέγχω καὶ παιδεύω) leads into a \
    vivid third-class conditional invitation: perfect ἕστηκα plus present κρούω ('I stand at the \
    door and knock'), followed by ἐάν τις with aorist subjunctives ἀκούσῃ ... καὶ ἀνοίξῃ ('if \
    anyone hears my voice and opens the door'), conditioning table fellowship (δειπνήσω μετ᾽ \
    αὐτοῦ καὶ αὐτὸς μετ᾽ ἐμοῦ) on unforced opening from within. While addressed immediately to \
    the lukewarm church in Laodicea (3:14-19), the indefinite singular ἐάν τις ('if anyone') \
    explicitly individualizes voluntary response."
  secondTempleAndManuscriptEvidence :=
    "Codices Sinaiticus (א, 01) and Alexandrinus (A, 02), together with uncial 046 and critical \
    edition NA28, preserve the door, knocking, conditional opening, and reciprocal meal clauses \
    (with minor connective variations on καί before εἰσελεύσομαι; note that Codex Ephraemi C / 04 \
    is lacunose at Rev 3:20 and cannot be cited here). The Song of Songs 5:2 intertext ('hark, my \
    beloved is knocking, open to me') reinforces relational non-coercion. Both the broader \
    non-coercive relational invitation reading and the specific Laodicean ecclesial renewal \
    reading are directly grounded in the Greek text."
  readingVerdicts := [
    { readingId? := some "R.CR.REV3.NON_COERCIVE_TABLE_INVITATION"
      readingLabel := "Communion waits on uncoerced personal response ('if anyone hears and opens the door')"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in third-class conditional ἐάν τις ἀκούσῃ ... καὶ ἀνοίξῃ conditioning \
        reciprocal dining on voluntary opening rather than forced entry." },
    { readingId? := some "R.CR.REV3.ECCLESIAL_RENEWAL_SPECIFIC"
      readingLabel := "Immediate context addresses covenant renewal within the complacent Laodicean church"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly anchored in the seven-churches epistolary address to Laodicea in Rev 3:14-19." }
  ]
  frictionResolutionSummary :=
    "Revelation 3:19-20 grounds non-coercive invitation grammatically while recognizing its \
    immediate Laodicean ecclesial setting, leaving Hinge 4's question of whether every person \
    eventually opens the door genuinely open."
  formalWitnessTheorem := `DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.cessation_iff_voluntary_seal

private def revelationSevenMultiethnicRedress : PhilologicalDossier where
  dossierId := "PHIL.FS.015"
  hingeOrDomain := "Hinge 2, eschatological consolation, shelter, and wiping away every tear"
  title := "Innumerable multiethnic multitude and wiping away every tear in Revelation 7:9-17"
  sourceIds := ["SRC.NT.CR.REV.7.9-17"]
  language := .greek
  originalPhrase := "ὄχλος πολύς, ὃν ἀριθμῆσαι αὐτὸν οὐδεὶς ἐδύνατο, ἐκ παντὸς ἔθνους καὶ φυλῶν καὶ λαῶν καὶ γλωσσῶν ... καὶ ἐξαλείψει ὁ θεὸς πᾶν δάκρυον ἐκ τῶν ὀφθαλμῶν αὐτῶν"
  transliteration := "ochlos polys, hon arithmēsai auton oudeis edynato, ek pantos ethnous kai phylōn kai laōn kai glōssōn ... kai exaleipsei ho theos pan dakryon ek tōn ophthalmon autōn"
  morphologicalAndSyntacticAnalysis :=
    "Revelation 7:9-17 depicts an uncountable multiethnic assembly (ἐκ παντὸς ἔθνους καὶ φυλῶν \
    καὶ λαῶν καὶ γλωσσῶν) emerging out of great affliction (ἐκ τῆς θλίψεως τῆς μεγάλης, v. 14). \
    Verses 15-17 combine protective sheltering (σκηνώσει ἐπ᾽ αὐτούς), shepherd guidance to \
    springs of living water, and the Isaianic future promise (Isa 25:8) καὶ ἐξαλείψει ὁ θεὸς \
    πᾶν δάκρυον ἐκ τῶν ὀφθαλμῶν αὐτῶν ('and God will wipe away every tear from their eyes'). \
    The text promises ultimate particularized consolation and redress without erasing that real \
    affliction preceded it."
  secondTempleAndManuscriptEvidence :=
    "Codices Sinaiticus (א, 01) and Alexandrinus (A, 02), together with uncial 046, early \
    minuscules (including 1006, 1611, and 2329), and critical edition NA28, stably preserve the \
    fourfold multiethnic scope (v. 9) and the final tear-wiping promise (v. 17) echoing Isaiah \
    25:8 and 49:10 (note that P47 begins at Revelation 9:10 and is not extant in Revelation 7, and \
    Codex Ephraemi C / 04 has only partial coverage in Revelation 7). The combination of sheltering \
    tabernacle presence (σκηνώσει), living-water guidance, and tear-wiping directly reworks \
    Isaianic consolation imagery (Isa 25:8; 49:10; Ezek 37:27) within Second-Temple apocalyptic \
    martyr-consolation diction."
  readingVerdicts := [
    { readingId? := some "R.CR.REV7.MULTIETHNIC_CONSOLATION_AND_REDRESS"
      readingLabel := "Multiethnic sufferers receive promised personal shelter and redress without denying past affliction"
      status := .linguisticallyAdmissible
      grammaticalReason :=
        "Directly grounded in universal fourfold provenance (v. 9), explicit past affliction \
        (v. 14), and future active ἐξαλείψει ... πᾶν δάκρυον (v. 17)." }
  ]
  frictionResolutionSummary :=
    "Revelation 7:9-17 articulates personal multiethnic consolation after real affliction; in \
    Hinge 2, promised future redress remains distinct from explaining away the present likelihood \
    cost of suffering."
  formalWitnessTheorem := `DDF.Hinges.EvidentialHorrorAndHiddennessHinge.resolution_with_arbitrary_adverse_factor

/-- Primary-language verdicts on final judgment and creaturely suffering, in dossier order. -/
def philologyFinalitySufferingDossiers : List PhilologicalDossier :=
  [durationAndReferent, permanentResult, aimsOfPunishment, wholePersonAndSecondDeath,
   adamAndChrist, openGates, proclamationToTheDead, testingByFire, goodnessOfCreation,
   preyAndCompassion, creationInLabor, guiltAndDisaster, psalmTwentyTwoLament,
   revelationThreeDoorInvitation, revelationSevenMultiethnicRedress]

theorem philologyFinalitySuffering_ids_nodup :
    DDF.Sources.listNoDups
      (philologyFinalitySufferingDossiers.map PhilologicalDossier.dossierId) = true := by decide

theorem philologyFinalitySuffering_count : 15 ≤ philologyFinalitySufferingDossiers.length := by decide

theorem philologyFinalitySuffering_has_pruning :
    0 < countPhilologyStatus philologyFinalitySufferingDossiers .linguisticallyRuledOut := by decide

theorem philologyFinalitySuffering_status_counts :
    countPhilologyStatus philologyFinalitySufferingDossiers .linguisticallyRuledOut = 15 ∧
    countPhilologyStatus philologyFinalitySufferingDossiers .linguisticallyConstrained = 19 ∧
    countPhilologyStatus philologyFinalitySufferingDossiers .linguisticallyAdmissible = 40 := by decide

end DDF.Kernel
