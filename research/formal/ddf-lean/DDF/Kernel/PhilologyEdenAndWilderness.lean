import DDF.Kernel.PhilologySchema

/-! Stage 1. The theorem names are resolved by the environment auditor after
the textual work. No downstream model enters this module's imports. -/
namespace DDF.Kernel
open DDF.Sources

private def garden : PhilologicalDossier where
  dossierId := "PHIL.SC.033"
  hingeOrDomain := "Human agency and discernment"
  title := "The garden commission, permission and boundary in Genesis 2:9,15-17"
  sourceIds := ["SRC.OT.GEN.2.9-17", "SRC.SE2.1KGS.3.5-14", "SRC.HIS.THEOPHILUS.AUTOL2.26",
    "SRC.HIS.IRENAEUS.ADVHAER.CH4", "SRC.HIS.GREGORYNAZ.OR38.45", "SRC.HIS.JOHNDAMASCUS.FIDE.2.11"]
  language := .hebrew
  originalPhrase := "לְעָבְדָהּ וּלְשָׁמְרָהּ … אָכֹל תֹּאכֵל … טוֹב וָרָע … לֹא תֹאכַל … מוֹת תָּמוּת"
  transliteration := "ləʿobdāh ûləšomrāh … ʾākōl tōʾkēl … ṭôb wārāʿ … lōʾ tōʾkal … môt tāmût"
  morphologicalAndSyntacticAnalysis :=
    "The narrator names both trees in 2:9. The coordinated Qal infinitives construct in 2:15 each have ל and a 3fs suffix. Retain both objects while leaving the antecedent open. An infinitive absolute before a cognate imperfect strengthens both permission in 2:16 and warning in 2:17. The doubling alone cannot decide the speech act. The second-person command, fronted מן exception and negative imperfect constrain the first. ביום with the suffixed eating infinitive locates the consequence. The TextLogic default reads permission over the restricted domain and a conditional warning, with zero skipped words in the span. Deut 1:39 and Isa 7:15-16 associate discrimination with development. In 2 Sam 14:17 it is royal judgment. The listening heart in 1 Kgs 3:7-12 is explicitly for judging a people. These comparisons delimit several senses of knowing good and evil."
  secondTempleAndManuscriptEvidence :=
    "MT and SP agree on the two doublings. Old Greek βρώσει φάγῃ and plural θανάτῳ ἀποθανεῖσθε retain emphasis with a number shift. The original leaves of Vaticanus through Gen 46:27 are lost. Qumran Digital 4Q2 frg. 1 ii lines 1-4 has damaged infinitives and a partly supplied eating formula. The death formula retains uncertain traces. 4Q8 frg. 2 line 1 (also catalogued 4Q8a) supports only part of that formula. Theophilus, Autolycus II.25 and Irenaeus, AH IV.38 develop infancy and growth. Gregory Nazianzen, Orations 38.12 and 45.8 reads contemplative timing. John of Damascus, Orthodox Faith II.11 connects trial and knowledge. These are diachronic reception witnesses."
  readingVerdicts :=
    [ { readingId? := none, readingLabel := "A generous permission with a particular exception"
        status := .linguisticallyAdmissible, grammaticalReason := "The second מן phrase fronts the excluded object before the prohibition." },
      { readingId? := none, readingLabel := "Practical discrimination"
        status := .linguisticallyAdmissible, grammaticalReason := "The paired terms can denote competence in judgment as in Solomon's request." },
      { readingId? := none, readingLabel := "Permission to eat this particular fruit after maturation"
        status := .linguisticallyConstrained, grammaticalReason := "The timing inference needs an additional account of development. No future grant is expressed." } ]
  frictionResolutionSummary := "As distinguished in DDF v3 chapter 10, Genesis never explicitly promises later permission to eat from this tree. The good of discrimination and the authorization of this act are separate questions."
  formalWitnessTheorem := `DDF.Kernel.TextLogicBridge.garden_raw

private def dialogue : PhilologicalDossier where
  dossierId := "PHIL.SC.034"
  hingeOrDomain := "Reported speech, responsibility and divided vocation"
  title := "Voices, confessions and the guarded way in Genesis 3:1-24"
  sourceIds := ["SRC.OT.GEN.2.9-17", "SRC.OT.GEN.3.1-24", "SRC.HIS.THEOPHILUS.AUTOL2.26",
    "SRC.HIS.IRENAEUS.ADVHAER.CH4"]
  language := .hebrew
  originalPhrase := "עֲרוּמִּים … עָרוּם … אַף כִּי … עֵירֻמִּם … וָאֹכֵל … כָּתְנוֹת עוֹר … לַעֲבֹד … לִשְׁמֹר"
  transliteration := "ʿărûmmîm … ʿārûm … ʾap kî … ʿêrummim … wāʾōkēl … kotnôt ʿôr … laʿăbōd … lišmōr"
  morphologicalAndSyntacticAnalysis :=
    "The sound play across 2:25, 3:1 and 3:7 juxtaposes nakedness and craft. MT אַף כִּי can open a challenge. The corrective reply supports a contextual question. The scope of לֹא with מִכֹּל remains separately contestable. Comparing the attributed forms of 2:16-17 with 3:1 shows the shift from bounded permission to a question about a negative universal. In 3:2-3 the woman reports an additional touching prohibition under her own account. Her פן clause places death in a prevention frame. In 3:4 the serpent directly negates the warning. The pleasing and food vocabulary of 2:9 returns in 3:6. Both speakers close their replies with first-person וָאֹכֵל in 3:12-13 despite shifting responsibility. Clothing with skin in 3:21 specifies material without a narrated sacrificial procedure. The paired verbs of 2:15 separate between human cultivation in 3:23 and guarding the way in 3:24."
  secondTempleAndManuscriptEvidence :=
    "Qumran Digital 4Q10 frg. 5 line 2 records האף֯. Distinguish the extant he, uncertain final pe and supplied [כי אמר אלהים לא]. The question experiment has two minimal supports {S2} and {W1,W2,S1}. Neither uses W3. In 1Q1 frg. 2 lines 1-5 the wording of the replies survives in part. Both occurrences of ואכל are restored there. Eibert Tigchelaar proposes joining 4Q2 frg. 4 to 1 ii at 3:22-24 (doi:10.5281/zenodo.5590071). A proposed placement cannot supply a complete independent ending. Theophilus II.26 treats expulsion medicinally. Irenaeus III.23.6 interprets mortality as bounding sin. These interpretations require premises beyond the verb forms."
  readingVerdicts :=
    [ { readingId? := none, readingLabel := "Contextual question on the MT"
        status := .linguisticallyAdmissible, grammaticalReason := "The woman's answer distinguishes the broad permission from the particular restriction." },
      { readingId? := none, readingLabel := "A grammatically marked question in the fragment"
        status := .linguisticallyAdmissible, grammaticalReason := "The prefixed he and provisional reading of pe support the analysis independently of the supplied continuation." },
      { readingId? := none, readingLabel := "Touching was part of the original recorded prohibition"
        status := .linguisticallyConstrained, grammaticalReason := "The additional verb occurs inside reported speech. An earlier unrecorded instruction would be a further hypothesis." } ]
  frictionResolutionSummary := "Preserve each speaker and the scope of each denial. The structural comparison establishes a difference in representations without deciding an intention to deceive."
  formalWitnessTheorem := `DDF.Kernel.TextLogicBridge.question_frontier

private def wilderness : PhilologicalDossier where
  dossierId := "PHIL.SC.035"
  hingeOrDomain := "Citation, testing and representative action"
  title := "Luke 4:1-13, Matthew 4:1-11 and Romans 5:10-21 and 7:7-13"
  sourceIds := ["SRC.NT.LUKE.4.1-13", "SRC.NT.SYN.MATT.4.1-11", "SRC.NT.ROM.5.12-21",
    "SRC.NT.ROM.5.18-19", "SRC.NT.ROM.7.7-13", "SRC.HIS.IRENAEUS.ADVHAER.CH4"]
  language := .greek
  originalPhrase := "εἰ υἱὸς εἶ … γέγραπται … καὶ ὅτι … εἴρηται … οὐκ ἐκπειράσεις … ἐφ’ ᾧ … ἀφορμήν"
  transliteration := "ei huios ei … gegraptai … kai hoti … eirētai … ouk ekpeiraseis … eph’ hō … aphormēn"
  morphologicalAndSyntacticAnalysis :=
    "A condition with εἰ and indicative frames the challenge to sonship without settling the challenger's belief. Matthew ends on the mountain and Luke at the temple. Perfect passives γέγραπται and εἴρηται frame continuing authority. The coordinated καὶ ὅτι retains Ps 91:12 within the citation begun in 4:10. The second singular future with οὐκ in the reply carries prohibitive force from Deut 6:16. Compare Deut 8:3 and 6:13. Luke 9:16, 22:28-30 and 23:35-39 revisit provision, rule and the demand for self-rescue. These are narrative comparisons. Rom 5:10 contrasts reconciliation through death with salvation in life. The balanced elliptical phrases of 5:18 have zero unread tokens in TextLogic. Rom 7:7-12 makes sin the agent taking an opportunity through the commandment, which remains holy."
  secondTempleAndManuscriptEvidence :=
    "P4 and P75 reach Luke 4:2 in these runs and resume at 4:29 and 4:34 respectively. Neither decides 4:4. The shorter answer ends with ὁ ἄνθρωπος. Compare the expanded answer and Matthew 4:4. Irenaeus AH V.21.1-3 develops recapitulation, a further step beyond direct citation. P46 begins within Rom 5:17. It cannot decide 5:12. In Sinaiticus 5:18 distinguish first-hand ἀνθρώπου from cancellation by dots. The Adam and Christ contrast of 5:14-19 stands independently of that decision."
  readingVerdicts :=
    [ { readingId? := some "R.ER.ROM5.CAUSAL_EPH_HO", readingLabel := "Causal relation"
        status := .linguisticallyAdmissible, grammaticalReason := "The clause can supply the reason for the spread of death." },
      { readingId? := some "R.ER.ROM5.CONSECUTIVE_EPH_HO", readingLabel := "Consecutive relation"
        status := .linguisticallyAdmissible, grammaticalReason := "A result relation is also attested for this construction." },
      { readingId? := none, readingLabel := "A uniform recovery rate follows from Paul's comparison"
        status := .linguisticallyConstrained, grammaticalReason := "Neither the parallel clauses nor the temporal expressions specify a stepwise hazard." } ]
  frictionResolutionSummary := "Direct citations, typological extension, the representative contrast and models of recovery each have separate evidential requirements."
  formalWitnessTheorem := `DDF.Kernel.TextLogicBridge.paul_independent

private def emmaus : PhilologicalDossier where
  dossierId := "PHIL.SC.036"
  hingeOrDomain := "Recognition, continuity and restoration"
  title := "From Eden to Emmaus and Athanasius' same-wood portrait"
  sourceIds := ["SRC.OT.GEN.3.1-24", "SRC.NT.SYN.LUKE.24.13-35", "SRC.HIS.ATHANASIUS.DEINC.6-14"]
  language := .greek
  originalPhrase := "διηνοίχθησαν οἱ ὀφθαλμοὶ … ἔγνωσαν … ἐπέγνωσαν αὐτόν … ἐν τῷ αὐτῷ ξύλῳ"
  transliteration := "diēnoichthēsan hoi ophthalmoi … egnōsan … epegnōsan auton … en tō autō xylō"
  morphologicalAndSyntacticAnalysis :=
    "Gen 3:7 LXX and Luke 24:31 share third plural aorist passive opening and a nominative plural subject. Genesis continues with γινώσκω and a content clause. Luke has ἐπιγινώσκω with the personal object αὐτόν. Compare recognition of nakedness with recognition of the companion after breaking bread. Distinguish four judgments: textual presence, lexical correspondence, literary intention and theological reversal. The last two require interpretive support."
  secondTempleAndManuscriptEvidence :=
    "The ordered διανοίγω, ὀφθαλμός, γινώσκω or ἐπιγινώσκω query has two hits across 30,371 Rahlfs verse units (Gen 3:5,7). The specified passive, nominative and recognition morphology selects only 3:7 there and only Luke 24:31 in 7,939 MACULA Greek verses. The Hebrew analogue selects 3:7 in 23,213 verses. Gen 21:19 LXX uses ἀνοίγω. 2 Kgs 6:17 has διανοίγω and eyes but a different voice and subsequent seeing. Both controls matter. See Dane C. Ortlund, JETS 53 (2010), 717-728. Athanasius, On the Incarnation 6-7 and 13-14, distinguishes repentance and renewal and illustrates renewal with the portrait on the same wood. This is later reception, independent of a claim about Luke's literary dependence."
  readingVerdicts :=
    [ { readingId? := none, readingLabel := "A deliberate echo"
        status := .linguisticallyAdmissible, grammaticalReason := "The eating scene and unusual shared form motivate comparison." },
      { readingId? := none, readingLabel := "Shared biblical recognition idiom"
        status := .linguisticallyAdmissible, grammaticalReason := "Other opening scenes allow recurrence without a specific literary target." },
      { readingId? := none, readingLabel := "Restoration of the same bearer follows from the lexical match"
        status := .linguisticallyConstrained, grammaticalReason := "Bearer identity requires a separate premise. Frequency alone cannot supply it." } ]
  frictionResolutionSummary := "The exact form is rare under this declared query. Rarity is descriptive and does not identify a unique authorial purpose."
  formalWitnessTheorem := `DDF.Kernel.TextLogicBridge.restoration_frontier

def edenDossiers := [garden, dialogue, wilderness, emmaus]

theorem edenDossiers_counts :
    edenDossiers.length = 4 ∧ countPhilologyStatus edenDossiers .linguisticallyAdmissible = 8 ∧
    countPhilologyStatus edenDossiers .linguisticallyConstrained = 4 := by decide

end DDF.Kernel
