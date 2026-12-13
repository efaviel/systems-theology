import DDF.Kernel.PhilologySchema

namespace DDF.Kernel
open DDF.Sources

private def sc37 : PhilologicalDossier where
  dossierId := "PHIL.SC.037"
  hingeOrDomain := "Agency, formation and grace"
  title := "Whose heart becomes heavy? Exodus 4 to 14 and Romans 9:17"
  sourceIds := ["SRC.SE1.EXOD.4.10-21", "SRC.SE8.AG.EXOD.7", "SRC.SE8.AG.EXOD.8", "SRC.SE8.AG.EXOD.9", "SRC.SE1.EXOD.9.12-16", "SRC.SE8.AG.EXOD.10", "SRC.SE8.AG.EXOD.11", "SRC.SE8.AG.EXOD.14", "SRC.NT.PAUL.ROM.9.14-24", "SRC.SE4.JER.18.1-12", "SRC.SE8.AG.2TIM.2", "SRC.HIS.AG.ORIGEN31", "SRC.HIS.AG.NYSSAMOSES", "SRC.HIS.AG.CHRROM16", "SRC.HIS.AG.AUGGRACE", "SRC.HIS.AG.DAMIV"]
  language := .hebrew
  originalPhrase := "חזק … כבד … קשה … וְהַכְבֵּד … ἐβαρύνθη … וְאִכָּבְדָה … הֶעֱמַדְתִּיךָ … διετηρήθης … ἐξήγειρά σε"
  transliteration := "ḥzq, kbd, qšh, wəhakbēd, ebarynthē, wəʾikkābədâ, heʿĕmadtîkā, dietērēthēs, exēgeira se"
  morphologicalAndSyntacticAnalysis := "The predictions at 4:21 (Piel) and 7:3 (Hiphil) precede the reports of a firm heart at 7:13,22, MT 8:15 and 9:35 (Qal חזק), the adjective כבד at 7:14 and Qal כבד at 9:7. English 8:15,19,32 equal MT 8:11,15,28. The Hiphil absolute at MT 8:11 continues Pharaoh’s action. Compare the finite causatives at 8:28 and 9:34, the latter including his servants. YHWH is agent at 9:12, 10:1,20,27, 11:10 and 14:4,8,17. Distinguish retrospective כבד at 10:1, prospective forms and the collective Egyptian heart in 14:17. The Niphal cohortative of כבד at 14:4,17 speaks of glory. A shared root allows wordplay across different constructions."
  secondTempleAndManuscriptEvidence := "Rahlfs at 8:11 shifts to aorist passive ἐβαρύνθη with καρδία as subject. At 9:16 MT has a causative with object suffix, Greek a second singular passive of preservation, Paul a first singular active with σε. These are three textual presentations. Origen III.1, Gregory II.73-76, Chrysostom on Romans 16, Augustine on grace and Damascus IV.19 offer distinct explanations. Jeremiah 18:7-10 and 2 Timothy 2:21 supply conditional comparisons."
  readingVerdicts := 
    [ { readingId? := none, readingLabel := "Multiple grammatical agents",
        status := .linguisticallyAdmissible, grammaticalReason := "Explicit subjects change across the reports." },
      { readingId? := none, readingLabel := "An agentless passive at the relief scene",
        status := .linguisticallyAdmissible, grammaticalReason := "The Greek form profiles the affected heart." },
      { readingId? := none, readingLabel := "One mechanism for every occurrence",
        status := .linguisticallyConstrained, grammaticalReason := "Voice alone cannot identify an implicit agent or decide between permission and efficient causation." } ]
  frictionResolutionSummary := "Keep announcements, narrated changes, attribution and the origin of a disposition distinct."
  formalWitnessTheorem := `DDF.Kernel.TextLogicBridge.hardening_sequence_raw

private def sc38 : PhilologicalDossier where
  dossierId := "PHIL.SC.038"
  hingeOrDomain := "Agency, formation and grace"
  title := "Willing and doing from Romans 7:14 to 8:4"
  sourceIds := ["SRC.NT.PAUL.ROM.7.14-8.4", "SRC.NT.ROM.7.7-13", "SRC.SE8.ROM.8.1-4", "SRC.HIS.AG.AUGROMEARLY", "SRC.HIS.AG.AUGPEL", "SRC.HIS.AG.AUGCONF8"]
  language := .greek
  originalPhrase := "τὸ θέλειν παράκειταί μοι … τὸ δὲ κατεργάζεσθαι τὸ καλὸν οὔ … οὐχ εὑρίσκω"
  transliteration := "to thelein parakeitai moi, to de katergazesthai to kalon ou, ouch heuriskō"
  morphologicalAndSyntacticAnalysis := "Two articular present infinitives contrast willing (θέλω) with accomplishing (κατεργάζομαι). The dative marks the person for whom willing lies ready. παράκειται is third singular. The shorter reading leaves the second predication elliptical. The expanded first singular makes failure to find explicit. The repeated first person in 7:15-25 shifts to the proclamation in 8:1-4. Autobiographical reference, location under Law and a dramatized voice answer different questions."
  secondTempleAndManuscriptEvidence := "NA28 and SBLGNT print the short form, supported by א A B C. Compare the negative plus εὑρίσκω in D Ψ and Byzantine transmission. P46 has no extant Romans 7:18. Its gap after 6:14 reaches 8:15. Augustine’s early Expositio 44-46 and later Contra duas I.17-22 illustrate a change of speaker placement. Prosopopoeia remains a rhetorical hypothesis."
  readingVerdicts := 
    [ { readingId? := none, readingLabel := "Willing without achievement",
        status := .linguisticallyAdmissible, grammaticalReason := "The adversative pair and 7:19 retain the discrepancy in either text." },
      { readingId? := none, readingLabel := "A represented speaker",
        status := .linguisticallyAdmissible, grammaticalReason := "First person permits a staged voice as well as self-report." },
      { readingId? := none, readingLabel := "Present tense fixes the Christian status of Paul",
        status := .linguisticallyConstrained, grammaticalReason := "Tense and person do not settle dramatic identity or the historical situation." } ]
  frictionResolutionSummary := "Neither reading quantifies over all future circumstances. The conflict does not decide impossibility."
  formalWitnessTheorem := `DDF.Kernel.TextLogicBridge.willing_gap_raw

private def sc39 : PhilologicalDossier where
  dossierId := "PHIL.SC.039"
  hingeOrDomain := "Agency, formation and grace"
  title := "Commands, gifts and openings in Paul, Ezekiel and Luke-Acts"
  sourceIds := ["SRC.SE8.PHIL.2.1-4.12-16", "SRC.SE8.AG.PHIL.2", "SRC.SE8.AG.1COR.15", "SRC.SE8.AG.EZEK.18", "SRC.OT.WP.EZEK.36.25-27", "SRC.OT.TH.JOSH.24.14-15", "SRC.SE8.AG.JOSH.24", "SRC.NT.SYN.LUKE.24.13-35", "SRC.SE8.AG.LUKE.24", "SRC.NT.JA.ACTS.16.14-15", "SRC.NT.JA.JOHN.5.31-47", "SRC.NT.JOHN.6.37-44", "SRC.SE7.JOHN.6.60-71", "SRC.HIS.AG.CHRPHIL8", "SRC.HIS.AG.AUGGRACE"]
  language := .greek
  originalPhrase := "κατεργάζεσθε … ὁ ἐνεργῶν … τὸ θέλειν καὶ τὸ ἐνεργεῖν … ἐκοπίασα … σὺν ἐμοί … וַעֲשׂוּ … וְנָתַתִּי … διήνοιξεν"
  transliteration := "katergazesthe, ho energōn, to thelein kai to energein, ekopiasa, syn emoi, waʿăśû, wənātattî, diēnoixen"
  morphologicalAndSyntacticAnalysis := "Philippians 2:12 has a plural imperative. Verse 13 gives its ground with γάρ, God the acting subject and two articular infinitives within the scope of divine operation. In 1 Corinthians 15:10 the first person aorist remains beside the corrective attribution and σύν. Ezekiel juxtaposes plural command and first person promise in different oracles. Joshua 24:15 offers alternatives before the finite first plural declaration. Verse 19 challenges confidence. John 5:40 and 6:44,65 distinguish unwillingness and dependence."
  secondTempleAndManuscriptEvidence := "In MACULA Greek, Luke 24:31 has passive eyes, 32 imperfect opening of Scriptures, 45 aorist opening of mind and Acts 16:14 aorist opening of heart followed by attention. The two latter verbs alone have the identical surface διήνοιξεν in the NT sample. Mark 7:35 uses ἀνοίγω here. Rahlfs offers a lexical comparison, including 4 Kingdoms 6:17,20. Chrysostom on Philippians 8 and Augustine XVII.33 differ on the initiative of willing."
  readingVerdicts := 
    [ { readingId? := none, readingLabel := "Divine action includes willing and working",
        status := .linguisticallyAdmissible, grammaticalReason := "Both infinitives depend on the same participle." },
      { readingId? := none, readingLabel := "Continued personal labor",
        status := .linguisticallyAdmissible, grammaticalReason := "The corrective construction retains the comitative." },
      { readingId? := none, readingLabel := "A fixed causal order for every conversion",
        status := .linguisticallyConstrained, grammaticalReason := "An opening motif and a causal conjunction supply no universal timing law." } ]
  frictionResolutionSummary := "Joint attribution can be read directly. An account of how aid changes ability requires further premises."
  formalWitnessTheorem := `DDF.Kernel.TextLogicBridge.paired_agency_raw

private def sc40 : PhilologicalDossier where
  dossierId := "PHIL.SC.040"
  hingeOrDomain := "Agency, formation and grace"
  title := "John 8:31-36 and the freedom of a perfected will"
  sourceIds := ["SRC.NT.JOHN.8.31-32", "SRC.SE7.JOHN.8.33-47", "SRC.HIS.AG.JUSTIN43", "SRC.HIS.AG.IRENAEUS37", "SRC.HIS.AG.NYSSACAT", "SRC.HIS.AG.AUGLIB", "SRC.HIS.AG.AUGCORR", "SRC.HIS.AG.MAXPYR", "SRC.HIS.AG.CHRPHIL8", "SRC.HIS.AG.DAMII", "SRC.HIS.AG.DAMIV"]
  language := .greek
  originalPhrase := "δοῦλος τῆς ἁμαρτίας … ἐλευθερώσει … ὄντως ἐλεύθεροι … φυσικὸν θέλημα … γνώμη … τρόπος οὖσα χρήσεως"
  transliteration := "doulos tēs hamartias, eleutherōsei, ontōs eleutheroi, physikon thelēma, gnōmē, tropos ousa chrēseōs"
  morphologicalAndSyntacticAnalysis := "Remaining in the word, knowing truth and liberation form a sequence. The one doing sin is described as its slave. The household contrast introduces the Son who frees. The verb and predicate adjective express the theme ἐλευθερία. The abstract noun is a heading for the comparison. The text does not count available alternatives."
  secondTempleAndManuscriptEvidence := "Compare SBLGNT John 8:34-36 with Maximus, Disputation, PG 91, 292-293 and 308-313. Natural willing is distinguished from the manner of its exercise. The shorthand τρόπος χρήσεως summarizes one contextual use of γνώμη. Deliberation under uncertainty cannot be read back as a necessary component of Christ’s human will. Justin, Irenaeus and Gregory defend agency in distinct arguments. Chrysostom and John of Damascus discuss cooperation and choice. Late Augustine distinguishes posse non peccare from non posse peccare in De correptione XII.33."
  readingVerdicts := 
    [ { readingId? := none, readingLabel := "Freedom from dominion",
        status := .linguisticallyAdmissible, grammaticalReason := "The slave and Son contrast specifies the relation." },
      { readingId? := none, readingLabel := "A distinction of faculty and use",
        status := .linguisticallyAdmissible, grammaticalReason := "Maximus distinguishes nature from manner in a Christological debate." },
      { readingId? := none, readingLabel := "A single patristic psychology",
        status := .linguisticallyConstrained, grammaticalReason := "Shared opposition to servitude leaves disagreement on initiative, deliberation and final stability." } ]
  frictionResolutionSummary := "The Eastern accounts of synergy and the late Augustinian account of efficacious grace require distinct arguments."
  formalWitnessTheorem := `DDF.Kernel.TextLogicBridge.son_frees_raw

def agencyDossiers := [sc37, sc38, sc39, sc40]

theorem agencyDossiers_counts :
    agencyDossiers.length = 4 ∧
    countPhilologyStatus agencyDossiers .linguisticallyAdmissible = 8 ∧
    countPhilologyStatus agencyDossiers .linguisticallyConstrained = 4 := by decide

end DDF.Kernel
