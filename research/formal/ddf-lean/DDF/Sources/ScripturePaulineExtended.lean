import DDF.Sources.Schema

/-!
# Greek anchors and readings from the Pauline letters

The passage field names the unit of argument. The NA28 witness note locates the
quoted clauses in order. An ellipsis marks a cut between clauses. Transliterations
mark rough breathing, distinguish ē and ō, and render subscript iota as i.

The readings identify the move from a textual observation to an interpretation.
The two paired records follow the transition from lament to verdict in Romans
and from the unveiled face to the earthen vessel in 2 Corinthians.

The citation harvest has references within 37 of the original 47 passage ranges. The
supplementary ranges are Romans 2:6-11, 4:17 and 7:14-25, 1 Corinthians
1:18-31 and 2:6-16, 2 Corinthians 8:1-15, 11:23-33 and 13:1-5, 1 Timothy
3:1-13 and Philemon 8-21. The food discussion in 1 Corinthians 8 uses the
verses on either side of 8:6, whose confession has its own epistle record.
Galatians 1:18-24 adds Paul's account of meeting Cephas and James in Jerusalem.

The Greek excerpts follow the [Nestle-Aland 28th edition](https://www.die-bibel.de/bibel/NA28).
Manuscript notes follow the [Birmingham transcriptions](https://itseeweb.cal.bham.ac.uk/epistulae/).
-/

namespace DDF.Sources

/-- Excerpts, lexical forms and witnesses for the selected Pauline passages. -/
def paulineExtendedSources : List SourceRecord :=
  [ { id := "SRC.NT.PAUL.ROM.2.6-11"
      title := "God repays each person impartially"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Romans"
          passage := "Romans 2:6-11"
          language := .greek
          originalText :=
            "ἀποδώσει ἑκάστῳ κατὰ τὰ ἔργα αὐτοῦ … οὐ γάρ ἐστιν προσωπολημψία παρὰ τῷ θεῷ"
          transliteration :=
            "apodōsei hekastōi kata ta erga autou … ou gar estin prosōpolēmpsia para tōi theōi"
          keyTerms :=
            [ { headword := "ἀποδίδωμι"
                transliteration := "apodidōmi"
                morphology := "ἀποδώσει, future active indicative, third singular"
                glossRange := ["give back", "repay", "render what is due"] },
              { headword := "προσωπολημψία"
                transliteration := "prosōpolēmpsia"
                morphology := "προσωπολημψία, nominative feminine singular, subject of ἐστιν"
                glossRange := ["partiality", "favoritism on grounds of status"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 2:6, 2:11. The distributive singular in v. 6 stands alongside the categorical denial of favoritism in v. 11."
                stability := "NA28 main text" } ]
          genre := "Judicial pronouncement within a diatribe"
          addresseeScope := "The Roman hearer who judges others. Paul names Jew and Greek in both the adverse and the favorable verdicts." } },
    { id := "SRC.NT.PAUL.ROM.3.21-26"
      title := "God's righteousness and the genitive of faith"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Romans"
          passage := "Romans 3:21-26"
          language := .greek
          originalText :=
            "διὰ πίστεως Ἰησοῦ Χριστοῦ εἰς πάντας τοὺς πιστεύοντας … δικαιούμενοι δωρεὰν τῇ αὐτοῦ χάριτι"
          transliteration :=
            "dia pisteōs Iēsou Christou eis pantas tous pisteuontas … dikaioumenoi dōrean tēi autou chariti"
          keyTerms :=
            [ { headword := "πίστις"
                transliteration := "pistis"
                morphology := "πίστεως, genitive feminine singular governed by διά"
                glossRange := ["faith", "trust", "faithfulness"] },
              { headword := "δικαιόω"
                transliteration := "dikaioō"
                morphology := "δικαιούμενοι, present passive participle, nominative masculine plural"
                glossRange := ["justify", "declare righteous", "vindicate"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 3:22, 3:24. The genitives in v. 22 leave the relation between Christ and faith open. The following substantival participle expressly identifies the believers."
                stability := "NA28 main text" } ]
          genre := "Exposition of divine righteousness using judicial and cultic language"
          addresseeScope := "Jewish and gentile hearers in Rome addressed together after the indictment of universal sin." } },
    { id := "SRC.NT.PAUL.ROM.4.17"
      title := "Abraham trusts the God who gives life to the dead"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Romans"
          passage := "Romans 4:17"
          language := .greek
          originalText :=
            "τοῦ ζῳοποιοῦντος τοὺς νεκροὺς καὶ καλοῦντος τὰ μὴ ὄντα ὡς ὄντα"
          transliteration :=
            "tou zōiopoiountos tous nekrous kai kalountos ta mē onta hōs onta"
          keyTerms :=
            [ { headword := "ζῳοποιέω"
                transliteration := "zōiopoieō"
                morphology := "ζῳοποιοῦντος, present active participle, genitive masculine singular"
                glossRange := ["give life", "make alive"] },
              { headword := "καλέω"
                transliteration := "kaleō"
                morphology := "καλοῦντος, present active participle, genitive masculine singular"
                glossRange := ["call", "summon", "name"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 4:17. Both participles share a genitive referent, God. The neuter plurals in the closing comparison stand as the object and its complement."
                stability := "NA28 main text" } ]
          genre := "Exegesis of the ancestral promise in Genesis"
          addresseeScope := "The Roman assemblies hear how Abraham could become the father of many nations despite the apparent failure of the promise." } },
    { id := "SRC.NT.PAUL.ROM.5.1-11"
      title := "Peace and reconciliation while still enemies"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Romans"
          passage := "Romans 5:1-11"
          language := .greek
          originalText :=
            "Δικαιωθέντες οὖν ἐκ πίστεως εἰρήνην ἔχομεν … ἐχθροὶ ὄντες κατηλλάγημεν τῷ θεῷ"
          transliteration :=
            "Dikaiōthentes oun ek pisteōs eirēnēn echomen … echthroi ontes katēllagēmen tōi theōi"
          keyTerms :=
            [ { headword := "δικαιόω"
                transliteration := "dikaioō"
                morphology := "Δικαιωθέντες, aorist passive participle, nominative masculine plural"
                glossRange := ["justify", "vindicate"] },
              { headword := "καταλλάσσω"
                transliteration := "katallassō"
                morphology := "κατηλλάγημεν, aorist passive indicative, first plural"
                glossRange := ["reconcile", "restore a relationship"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 5:1, 5:10. NA28 prints indicative ἔχομεν in v. 1. The alternative subjunctive ἔχωμεν would make peace the object of an exhortation."
                stability := "NA28 indicative at the disputed verb" },
              { editionOrManuscript := "Vaticanus (03)"
                variantNote := "At 5:1 the first hand writes εχωμεν. A corrector writes εχομεν above the line, the indicative printed by NA28."
                stability := "Variation in verbal mood" } ]
          genre := "Inference from justification followed by an argument from the greater to the lesser"
          addresseeScope := "Paul includes his Roman listeners in the first-person plural account of former enmity and present peace with God." } },
    { id := "SRC.NT.PAUL.ROM.6.1-14"
      title := "Baptismal burial and a new manner of life"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Romans"
          passage := "Romans 6:1-14"
          language := .greek
          originalText :=
            "συνετάφημεν οὖν αὐτῷ διὰ τοῦ βαπτίσματος … ἐν καινότητι ζωῆς περιπατήσωμεν"
          transliteration :=
            "synetaphēmen oun autōi dia tou baptismatos … en kainotēti zōēs peripatēsōmen"
          keyTerms :=
            [ { headword := "συνθάπτω"
                transliteration := "synthaptō"
                morphology := "συνετάφημεν, aorist passive indicative, first plural"
                glossRange := ["bury together with", "share in burial"] },
              { headword := "περιπατέω"
                transliteration := "peripateō"
                morphology := "περιπατήσωμεν, aorist active subjunctive, first plural, in the purpose clause"
                glossRange := ["walk", "conduct one's life"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 6:4. The burial verb and the walking verb occur in distinct clauses of v. 4. The intervening resurrection comparison supplies the purpose of the burial."
                stability := "NA28 main text" } ]
          genre := "Baptismal argument answering a rhetorical objection"
          addresseeScope := "Baptized Roman believers asked whether grace permits remaining under sin's rule." } },
    { id := "SRC.NT.PAUL.ROM.6.23"
      title := "Sin's wages and God's gift"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Romans"
          passage := "Romans 6:23"
          language := .greek
          originalText :=
            "ὀψώνια τῆς ἁμαρτίας θάνατος, τὸ δὲ χάρισμα τοῦ θεοῦ ζωὴ αἰώνιος"
          transliteration :=
            "opsōnia tēs hamartias thanatos, to de charisma tou theou zōē aiōnios"
          keyTerms :=
            [ { headword := "ὀψώνιον"
                transliteration := "opsōnion"
                morphology := "ὀψώνια, nominative neuter plural, used collectively"
                glossRange := ["pay", "rations", "wages"] },
              { headword := "θάνατος"
                transliteration := "thanatos"
                morphology := "θάνατος, predicate nominative masculine singular"
                glossRange := ["death", "loss of life"] },
              { headword := "χάρισμα"
                transliteration := "charisma"
                morphology := "χάρισμα, nominative neuter singular"
                glossRange := ["gift freely given", "gracious bestowal"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 6:23. Two verbless clauses set the wage against the gift. Only the predicate describing life carries the adjective αἰώνιος."
                stability := "NA28 main text" },
              { editionOrManuscript := "Alexandrinus (02)"
                variantNote := "At 6:23 the manuscript has the plural wage term followed by singular death. The second clause places the gift opposite eternal life."
                stability := "Agreement at both predicates" } ]
          genre := "Gnomic conclusion to the extended metaphor of slavery and service"
          addresseeScope := "Roman believers addressed as people who have changed masters. The maxim names the outcome of each allegiance." } },
    { id := "SRC.NT.PAUL.ROM.7.14-8.4"
      title := "The captive speaker and the verdict in Christ"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Romans"
          passage := "Romans 7:14-8:4"
          language := .greek
          originalText :=
            "τίς με ῥύσεται ἐκ τοῦ σώματος τοῦ θανάτου τούτου … Οὐδὲν ἄρα νῦν κατάκριμα τοῖς ἐν Χριστῷ Ἰησοῦ"
          transliteration :=
            "tis me rhysetai ek tou sōmatos tou thanatou toutou … Ouden ara nyn katakrima tois en Christōi Iēsou"
          keyTerms :=
            [ { headword := "ῥύομαι"
                transliteration := "rhyomai"
                morphology := "ῥύσεται, future middle indicative, third singular, with active sense"
                glossRange := ["rescue", "deliver from danger"] },
              { headword := "κατάκριμα"
                transliteration := "katakrima"
                morphology := "κατάκριμα, nominative neuter singular"
                glossRange := ["sentence of condemnation", "adverse verdict"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 7:24, 8:1. NA28 ends 8:1 at the name of Jesus. The walking qualification occurs in 8:4. The two excerpts follow the cry in 7:24 across the thanksgiving in 7:25."
                stability := "NA28 main text" },
              { editionOrManuscript := "Vaticanus (03)"
                variantNote := "At 8:1 the verse ends with the abbreviated names of Christ and Jesus, before the explanatory clause in 8:2."
                stability := "Attests the short ending" } ]
          genre := "First-person lament followed by a judicial declaration"
          addresseeScope := "The Roman assemblies hear the captive speaker's first-person cry and then a verdict concerning those in Christ." } },
    { id := "SRC.NT.PAUL.ROM.8.28-39"
      title := "Conformity to the Son and love under affliction"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Romans"
          passage := "Romans 8:28-39"
          language := .greek
          originalText :=
            "προώρισεν συμμόρφους τῆς εἰκόνος τοῦ υἱοῦ αὐτοῦ … τίς ἡμᾶς χωρίσει ἀπὸ τῆς ἀγάπης τοῦ Χριστοῦ"
          transliteration :=
            "proōrisen symmorphous tēs eikonos tou huiou autou … tis hēmas chōrisei apo tēs agapēs tou Christou"
          keyTerms :=
            [ { headword := "σύμμορφος"
                transliteration := "symmorphos"
                morphology := "συμμόρφους, accusative masculine plural, predicate complement"
                glossRange := ["conformed to", "sharing the form of"] },
              { headword := "χωρίζω"
                transliteration := "chōrizō"
                morphology := "χωρίσει, future active indicative, third singular"
                glossRange := ["separate", "divide", "put apart"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 8:29, 8:35. In v. 29 the adjective identifies the intended outcome of the prior decision. The question in v. 35 introduces specific threats."
                stability := "NA28 main text" } ]
          genre := "Assurance through a chain of divine actions and a sequence of questions"
          addresseeScope := "Roman believers facing the catalogue of dangers in v. 35, including deprivation and persecution." } },
    { id := "SRC.NT.PAUL.ROM.9.14-24"
      title := "The potter, vessels of wrath and vessels of mercy"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Romans"
          passage := "Romans 9:14-24"
          language := .greek
          originalText :=
            "σκεύη ὀργῆς κατηρτισμένα εἰς ἀπώλειαν … σκεύη ἐλέους ἃ προητοίμασεν εἰς δόξαν"
          transliteration :=
            "skeuē orgēs katērtismena eis apōleian … skeuē eleous ha proētoimasen eis doxan"
          keyTerms :=
            [ { headword := "καταρτίζω"
                transliteration := "katartizō"
                morphology := "κατηρτισμένα, perfect middle/passive participle, accusative neuter plural"
                glossRange := ["prepare", "fit out", "put into a suitable condition"] },
              { headword := "προετοιμάζω"
                transliteration := "proetoimazō"
                morphology := "προητοίμασεν, aorist active indicative, third singular"
                glossRange := ["prepare beforehand", "make ready in advance"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 9:22, 9:23. Verse 22 leaves the agent of the participle unexpressed. Verse 23 gives the preparation of the mercy vessels an active verb with God as subject."
                stability := "NA28 main text" },
              { editionOrManuscript := "Alexandrinus (02)"
                variantNote := "At 9:22-23 the transcription retains the participle for the vessels of wrath and the finite active verb for the vessels of mercy."
                stability := "Agreement on the two verbal forms" } ]
          genre := "Diatribe on divine justice using the potter and vessel analogy"
          addresseeScope := "The Roman hearers are invited to locate the calling of both Jews and gentiles within the controversy over Israel." } },
    { id := "SRC.NT.PAUL.ROM.12.1-21"
      title := "Renewed judgment and the renunciation of vengeance"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Romans"
          passage := "Romans 12:1-21"
          language := .greek
          originalText :=
            "μεταμορφοῦσθε τῇ ἀνακαινώσει τοῦ νοὸς … μὴ ἑαυτοὺς ἐκδικοῦντες … νίκα ἐν τῷ ἀγαθῷ τὸ κακόν"
          transliteration :=
            "metamorphousthe tēi anakainōsei tou noos … mē heautous ekdikountes … nika en tōi agathōi to kakon"
          keyTerms :=
            [ { headword := "ἀνακαίνωσις"
                transliteration := "anakainōsis"
                morphology := "ἀνακαινώσει, dative feminine singular, means of transformation"
                glossRange := ["renewal", "renovation"] },
              { headword := "ἐκδικέω"
                transliteration := "ekdikeō"
                morphology := "ἐκδικοῦντες, present active participle, nominative masculine plural, with imperative force"
                glossRange := ["avenge", "exact redress"] },
              { headword := "νικάω"
                transliteration := "nikaō"
                morphology := "νίκα, present active imperative, second singular"
                glossRange := ["conquer", "overcome", "prevail"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 12:2, 12:19, 12:21. The reflexive in v. 19 identifies who would be avenged. The concluding command in v. 21 addresses each hearer in the singular."
                stability := "NA28 main text" },
              { editionOrManuscript := "Alexandrinus (02)"
                variantNote := "At 12:19 the prohibition has the plural reflexive before the participle for taking vengeance."
                stability := "Agreement on the reflexive object" } ]
          genre := "Appeal for embodied worship followed by communal instructions"
          addresseeScope := "Roman believers addressed first as a body with many gifts and then as people responding to injury and hostile neighbors." } },
    { id := "SRC.NT.PAUL.1COR.1.18-31"
      title := "The word of the cross and the end of boasting"
      payload := .scripture
        { testament := "New Testament"
          bookName := "1 Corinthians"
          passage := "1 Corinthians 1:18-31"
          language := .greek
          originalText :=
            "Ὁ λόγος γὰρ ὁ τοῦ σταυροῦ τοῖς μὲν ἀπολλυμένοις μωρία ἐστίν … ὁ καυχώμενος ἐν κυρίῳ καυχάσθω"
          transliteration :=
            "Ho logos gar ho tou staurou tois men apollymenois mōria estin … ho kauchōmenos en kyriōi kauchasthō"
          keyTerms :=
            [ { headword := "μωρία"
                transliteration := "mōria"
                morphology := "μωρία, predicate nominative feminine singular"
                glossRange := ["foolishness", "folly"] },
              { headword := "καυχάομαι"
                transliteration := "kauchaomai"
                morphology := "καυχάσθω, present middle imperative, third singular"
                glossRange := ["boast", "take pride in", "exult"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 1:18, 1:31. The dative participle in v. 18 identifies whose judgment calls the message folly. The imperative in v. 31 redirects the act of boasting."
                stability := "NA28 main text" } ]
          genre := "Argument about the cross concluded by a scriptural citation"
          addresseeScope := "A divided Corinthian assembly inclined to rank its teachers by eloquence, status and perceived wisdom." } },
    { id := "SRC.NT.PAUL.1COR.2.6-16"
      title := "The Spirit searches the depths of God"
      payload := .scripture
        { testament := "New Testament"
          bookName := "1 Corinthians"
          passage := "1 Corinthians 2:6-16"
          language := .greek
          originalText :=
            "τὸ γὰρ πνεῦμα πάντα ἐραυνᾷ, καὶ τὰ βάθη τοῦ θεοῦ … ἡμεῖς δὲ νοῦν Χριστοῦ ἔχομεν"
          transliteration :=
            "to gar pneuma panta eraunai, kai ta bathē tou theou … hēmeis de noun Christou echomen"
          keyTerms :=
            [ { headword := "ἐραυνάω"
                transliteration := "eraunaō"
                morphology := "ἐραυνᾷ, present active indicative, third singular"
                glossRange := ["search", "examine", "explore"] },
              { headword := "νοῦς"
                transliteration := "nous"
                morphology := "νοῦν, accusative masculine singular, object of ἔχομεν"
                glossRange := ["mind", "understanding", "disposition"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 2:10, 2:16. The Spirit is the subject of the searching verb in v. 10. The closing statement of v. 16 uses a first-person plural."
                stability := "NA28 main text" } ]
          genre := "Exposition of revealed wisdom with a citation of Isaiah"
          addresseeScope := "Corinthians who prize wisdom are asked how the crucified Lord could be recognized when the rulers of the age failed to know him." } },
    { id := "SRC.NT.PAUL.1COR.4.1-5"
      title := "Stewards, fidelity and hidden motives"
      payload := .scripture
        { testament := "New Testament"
          bookName := "1 Corinthians"
          passage := "1 Corinthians 4:1-5"
          language := .greek
          originalText :=
            "ὑπηρέτας Χριστοῦ καὶ οἰκονόμους μυστηρίων θεοῦ … ἵνα πιστός τις εὑρεθῇ"
          transliteration :=
            "hypēretas Christou kai oikonomous mystēriōn theou … hina pistos tis heurethēi"
          keyTerms :=
            [ { headword := "οἰκονόμος"
                transliteration := "oikonomos"
                morphology := "οἰκονόμους, accusative masculine plural, predicate of ἡμᾶς after ὡς"
                glossRange := ["steward", "household manager"] },
              { headword := "πιστός"
                transliteration := "pistos"
                morphology := "πιστός, predicate nominative masculine singular"
                glossRange := ["faithful", "trustworthy", "reliable"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 4:1, 4:2. The two accusative plurals in v. 1 describe the same ministers. The ἵνα clause in v. 2 identifies the fidelity required of a steward."
                stability := "NA28 main text" } ]
          genre := "Stewardship analogy in a defense of apostolic ministry"
          addresseeScope := "Corinthian factions assessing Paul and his fellow workers as rival patrons." } },
    { id := "SRC.NT.PAUL.1COR.6.12-20"
      title := "Liberty, domination and the body"
      payload := .scripture
        { testament := "New Testament"
          bookName := "1 Corinthians"
          passage := "1 Corinthians 6:12-20"
          language := .greek
          originalText :=
            "πάντα μοι ἔξεστιν ἀλλ’ οὐκ ἐγὼ ἐξουσιασθήσομαι ὑπό τινος … δοξάσατε δὴ τὸν θεὸν ἐν τῷ σώματι ὑμῶν"
          transliteration :=
            "panta moi exestin all’ ouk egō exousiasthēsomai hypo tinos … doxasate dē ton theon en tōi sōmati hymōn"
          keyTerms :=
            [ { headword := "ἐξουσιάζω"
                transliteration := "exousiazō"
                morphology := "ἐξουσιασθήσομαι, future passive indicative, first singular"
                glossRange := ["be subjected to authority", "be mastered"] },
              { headword := "δοξάζω"
                transliteration := "doxazō"
                morphology := "δοξάσατε, aorist active imperative, second plural"
                glossRange := ["honor", "glorify"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 6:12, 6:20. The repeated formula of permission in v. 12 culminates in a first-person passive. The command about the body in v. 20 is plural."
                stability := "NA28 main text" } ]
          genre := "Reply to a maxim about freedom in an argument about sexual conduct"
          addresseeScope := "Corinthian believers reasoning about sexual union, bodily freedom and belonging to Christ." } },
    { id := "SRC.NT.PAUL.1COR.8.1-5.7-13"
      title := "Knowledge, love and a sibling's conscience"
      payload := .scripture
        { testament := "New Testament"
          bookName := "1 Corinthians"
          passage := "1 Corinthians 8:1-5, 7-13"
          language := .greek
          originalText :=
            "ἡ γνῶσις φυσιοῖ, ἡ δὲ ἀγάπη οἰκοδομεῖ … πρόσκομμα γένηται τοῖς ἀσθενέσιν"
          transliteration :=
            "hē gnōsis physioi, hē de agapē oikodomei … proskomma genētai tois asthenesin"
          keyTerms :=
            [ { headword := "φυσιόω"
                transliteration := "physioō"
                morphology := "φυσιοῖ, present active indicative, third singular"
                glossRange := ["inflate", "puff up with conceit"] },
              { headword := "οἰκοδομέω"
                transliteration := "oikodomeō"
                morphology := "οἰκοδομεῖ, present active indicative, third singular"
                glossRange := ["build up", "strengthen a community"] },
              { headword := "πρόσκομμα"
                transliteration := "proskomma"
                morphology := "πρόσκομμα, predicate nominative neuter singular"
                glossRange := ["obstacle", "stumbling block"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 8:1, 8:9. Verse 1 sets two present verbs in parallel. The potential obstacle in v. 9 belongs to the exercise of a right by the knowledgeable."
                stability := "NA28 main text" } ]
          genre := "Case reasoning about food offered to idols"
          addresseeScope := "Corinthians who know the cultic status of food and siblings whose past worship makes eating it a matter of conscience." } },
    { id := "SRC.NT.PAUL.1COR.10.13"
      title := "A way through testing"
      payload := .scripture
        { testament := "New Testament"
          bookName := "1 Corinthians"
          passage := "1 Corinthians 10:13"
          language := .greek
          originalText :=
            "ποιήσει σὺν τῷ πειρασμῷ καὶ τὴν ἔκβασιν τοῦ δύνασθαι ὑπενεγκεῖν"
          transliteration :=
            "poiēsei syn tōi peirasmōi kai tēn ekbasin tou dynasthai hypenenkein"
          keyTerms :=
            [ { headword := "πειρασμός"
                transliteration := "peirasmos"
                morphology := "πειρασμῷ, dative masculine singular governed by σύν"
                glossRange := ["test", "trial", "temptation"] },
              { headword := "ἔκβασις"
                transliteration := "ekbasis"
                morphology := "ἔκβασιν, accusative feminine singular, object of ποιήσει"
                glossRange := ["exit", "way out", "outcome"] },
              { headword := "ὑποφέρω"
                transliteration := "hypopherō"
                morphology := "ὑπενεγκεῖν, aorist active infinitive complementary to δύνασθαι"
                glossRange := ["bear up under", "endure"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 10:13. The articular infinitive after the promised way out gives its purpose. Its complement is the verb for bearing up under pressure."
                stability := "NA28 main text" } ]
          genre := "Assurance within a warning drawn from Israel's wilderness experience"
          addresseeScope := "Corinthians warned about overconfidence in the face of idolatry, immediately before the directive to flee it." } },
    { id := "SRC.NT.PAUL.1COR.11.17-34"
      title := "A common meal that humiliates those with little"
      payload := .scripture
        { testament := "New Testament"
          bookName := "1 Corinthians"
          passage := "1 Corinthians 11:17-34"
          language := .greek
          originalText :=
            "καταισχύνετε τοὺς μὴ ἔχοντας … μὴ διακρίνων τὸ σῶμα … ἀλλήλους ἐκδέχεσθε"
          transliteration :=
            "kataischynete tous mē echontas … mē diakrinōn to sōma … allēlous ekdechesthe"
          keyTerms :=
            [ { headword := "καταισχύνω"
                transliteration := "kataischynō"
                morphology := "καταισχύνετε, present active indicative, second plural, in a rebuking question"
                glossRange := ["put to shame", "humiliate"] },
              { headword := "διακρίνω"
                transliteration := "diakrinō"
                morphology := "διακρίνων, present active participle, nominative masculine singular"
                glossRange := ["discern", "distinguish", "evaluate"] },
              { headword := "ἐκδέχομαι"
                transliteration := "ekdechomai"
                morphology := "ἐκδέχεσθε, present middle imperative, second plural"
                glossRange := ["wait for", "await"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 11:22, 11:29, 11:33. In v. 29 NA28 ends the participial phrase at τὸ σῶμα. The edition supplies no genitive naming the referent of the body there."
                stability := "NA28 main text" },
              { editionOrManuscript := "P46"
                variantNote := "At 11:29 the papyrus ends the verse with the body, without a possessive qualifier. Its spelling of the preceding participle differs from the normalized edition."
                stability := "Agreement on the unqualified noun" } ]
          genre := "Rebuke of meal practice with a received account of the supper"
          addresseeScope := "The whole Corinthian gathering, especially diners whose private meals leave others hungry at the common table." } },
    { id := "SRC.NT.PAUL.1COR.12.12-27"
      title := "Indispensable members and shared suffering"
      payload := .scripture
        { testament := "New Testament"
          bookName := "1 Corinthians"
          passage := "1 Corinthians 12:12-27"
          language := .greek
          originalText :=
            "ἀσθενέστερα ὑπάρχειν ἀναγκαῖά ἐστιν … συμπάσχει πάντα τὰ μέλη"
          transliteration :=
            "asthenestera hyparchein anankaia estin … sympaschei panta ta melē"
          keyTerms :=
            [ { headword := "ἀναγκαῖος"
                transliteration := "anankaios"
                morphology := "ἀναγκαῖά, predicate nominative neuter plural, agreeing with μέλη"
                glossRange := ["necessary", "indispensable"] },
              { headword := "συμπάσχω"
                transliteration := "sympaschō"
                morphology := "συμπάσχει, present active indicative, third singular, with neuter plural subject"
                glossRange := ["suffer together", "share another's suffering"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 12:22, 12:26. Verse 22 predicates necessity of the apparently weaker members. The singular verb in v. 26 has all the members as its subject."
                stability := "NA28 main text" } ]
          genre := "Extended body analogy concerning the distribution of gifts"
          addresseeScope := "Members of the Corinthian assembly assigning differing honor to one another on the basis of their functions." } },
    { id := "SRC.NT.PAUL.1COR.13.1-11"
      title := "Love endures while knowledge is partial"
      payload := .scripture
        { testament := "New Testament"
          bookName := "1 Corinthians"
          passage := "1 Corinthians 13:1-11"
          language := .greek
          originalText :=
            "Ἡ ἀγάπη οὐδέποτε πίπτει … ἐκ μέρους γὰρ γινώσκομεν καὶ ἐκ μέρους προφητεύομεν"
          transliteration :=
            "Hē agapē oudepote piptei … ek merous gar ginōskomen kai ek merous prophēteuomen"
          keyTerms :=
            [ { headword := "πίπτω"
                transliteration := "piptō"
                morphology := "πίπτει, present active indicative, third singular"
                glossRange := ["fall", "fail", "collapse"] },
              { headword := "μέρος"
                transliteration := "meros"
                morphology := "μέρους, genitive neuter singular governed by ἐκ in an adverbial phrase"
                glossRange := ["part", "portion", "share"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 13:8, 13:9. The double occurrence of ἐκ μέρους in v. 9 qualifies both knowing and prophesying. The time adverb attached to love in v. 8 is unqualified."
                stability := "NA28 main text" } ]
          genre := "Encomium of love within an argument about spiritual gifts"
          addresseeScope := "Corinthians evaluating impressive speech, prophetic gifts, knowledge and costly acts of generosity." } },
    { id := "SRC.NT.PAUL.1COR.14.26-40"
      title := "Discernment, silence and the order of the assembly"
      payload := .scripture
        { testament := "New Testament"
          bookName := "1 Corinthians"
          passage := "1 Corinthians 14:26-40"
          language := .greek
          originalText :=
            "οἱ ἄλλοι διακρινέτωσαν … αἱ γυναῖκες ἐν ταῖς ἐκκλησίαις σιγάτωσαν … πάντα δὲ εὐσχημόνως καὶ κατὰ τάξιν γινέσθω"
          transliteration :=
            "hoi alloi diakrinetōsan … hai gynaikes en tais ekklēsiais sigatōsan … panta de euschēmonōs kai kata taxin ginesthō"
          keyTerms :=
            [ { headword := "διακρίνω"
                transliteration := "diakrinō"
                morphology := "διακρινέτωσαν, present active imperative, third plural"
                glossRange := ["weigh", "evaluate", "distinguish"] },
              { headword := "σιγάω"
                transliteration := "sigaō"
                morphology := "σιγάτωσαν, present active imperative, third plural"
                glossRange := ["be silent", "cease speaking"] },
              { headword := "τάξις"
                transliteration := "taxis"
                morphology := "τάξιν, accusative feminine singular governed by κατά"
                glossRange := ["order", "arrangement"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 14:29, 14:34, 14:40. NA28 prints vv. 34-35 between the directions for prophets and the questions in v. 36. The three excerpts follow that printed order."
                stability := "NA28 verse order" },
              { editionOrManuscript := "P46"
                variantNote := "The sequence at 14:33-36 places the two verses about women immediately after 14:33. Codex Claromontanus (06) places them after 14:40."
                stability := "Variation in verse order" } ]
          genre := "Procedural directions for prophecy, tongues and questions in worship"
          addresseeScope := "The Corinthian gathering, including interpreters, prophets, other hearers and the women addressed in vv. 34-35." } },
    { id := "SRC.NT.PAUL.2COR.3.17-18.4.4-18"
      title := "Unveiled faces and treasure in earthen vessels"
      payload := .scripture
        { testament := "New Testament"
          bookName := "2 Corinthians"
          passage := "2 Corinthians 3:17-18, 4:4-18"
          language := .greek
          originalText :=
            "τὴν δόξαν κυρίου κατοπτριζόμενοι τὴν αὐτὴν εἰκόνα μεταμορφούμεθα … τὸν θησαυρὸν τοῦτον ἐν ὀστρακίνοις σκεύεσιν"
          transliteration :=
            "tēn doxan kyriou katoptrizomenoi tēn autēn eikona metamorphoumetha … ton thēsauron touton en ostrakinois skeuesin"
          keyTerms :=
            [ { headword := "κατοπτρίζω"
                transliteration := "katoptrizō"
                morphology := "κατοπτριζόμενοι, present middle participle, nominative masculine plural"
                glossRange := ["behold in a mirror", "reflect as in a mirror"] },
              { headword := "μεταμορφόω"
                transliteration := "metamorphoō"
                morphology := "μεταμορφούμεθα, present passive indicative, first plural"
                glossRange := ["be transformed", "be changed in form"] },
              { headword := "ὀστράκινος"
                transliteration := "ostrakinos"
                morphology := "ὀστρακίνοις, dative neuter plural modifying σκεύεσιν"
                glossRange := ["earthen", "made of fired clay"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 3:18, 4:7. The middle participle in 3:18 takes glory as its object. The earthen-vessel image in 4:7 follows the light and face imagery of 4:6."
                stability := "NA28 main text" } ]
          genre := "Exposition of Moses' veil followed by a defense of frail apostolic ministry"
          addresseeScope := "Corinthians hear first about all who have unveiled faces and then about the exposed lives of the ministers who preached to them." } },
    { id := "SRC.NT.PAUL.2COR.8.1-15"
      title := "The collection and reciprocity in material need"
      payload := .scripture
        { testament := "New Testament"
          bookName := "2 Corinthians"
          passage := "2 Corinthians 8:1-15"
          language := .greek
          originalText :=
            "τὸ ὑμῶν περίσσευμα εἰς τὸ ἐκείνων ὑστέρημα … ὅπως γένηται ἰσότης"
          transliteration :=
            "to hymōn perisseuma eis to ekeinōn hysterēma … hopōs genētai isotēs"
          keyTerms :=
            [ { headword := "περίσσευμα"
                transliteration := "perisseuma"
                morphology := "περίσσευμα, nominative neuter singular in an elliptical clause"
                glossRange := ["surplus", "abundance", "what is left over"] },
              { headword := "ὑστέρημα"
                transliteration := "hysterēma"
                morphology := "ὑστέρημα, accusative neuter singular governed by εἰς"
                glossRange := ["shortfall", "deficiency", "need"] },
              { headword := "ἰσότης"
                transliteration := "isotēs"
                morphology := "ἰσότης, nominative feminine singular, subject of γένηται"
                glossRange := ["equality", "fair balance"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 8:14. Verse 14 reverses the possessors of surplus and lack in its second clause. Its final purpose clause names the intended balance."
                stability := "NA28 main text" } ]
          genre := "Appeal to complete a collection, illustrated by the distribution of manna"
          addresseeScope := "Corinthians urged to finish a previously pledged contribution for believers in need, with the Macedonians offered as an example." } },
    { id := "SRC.NT.PAUL.2COR.10.3-5"
      title := "The targets of the siege metaphor"
      payload := .scripture
        { testament := "New Testament"
          bookName := "2 Corinthians"
          passage := "2 Corinthians 10:3-5"
          language := .greek
          originalText :=
            "πρὸς καθαίρεσιν ὀχυρωμάτων, λογισμοὺς καθαιροῦντες … αἰχμαλωτίζοντες πᾶν νόημα εἰς τὴν ὑπακοὴν τοῦ Χριστοῦ"
          transliteration :=
            "pros kathairesin ochyrōmatōn, logismous kathairountes … aichmalōtizontes pan noēma eis tēn hypakoēn tou Christou"
          keyTerms :=
            [ { headword := "λογισμός"
                transliteration := "logismos"
                morphology := "λογισμοὺς, accusative masculine plural, object of καθαιροῦντες"
                glossRange := ["reasonings", "arguments", "calculations"] },
              { headword := "αἰχμαλωτίζω"
                transliteration := "aichmalōtizō"
                morphology := "αἰχμαλωτίζοντες, present active participle, nominative masculine plural"
                glossRange := ["take captive", "lead into captivity"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 10:4, 10:5. NA28 places the participle about demolishing arguments at the end of v. 4. The object of taking captive in v. 5 is a thought."
                stability := "NA28 main text" } ]
          genre := "Military metaphor within an apostolic defense"
          addresseeScope := "Corinthian hearers assessing the charge that Paul's ministry operates by merely human measures." } },
    { id := "SRC.NT.PAUL.2COR.11.23-33"
      title := "An apostle's boast in weakness"
      payload := .scripture
        { testament := "New Testament"
          bookName := "2 Corinthians"
          passage := "2 Corinthians 11:23-33"
          language := .greek
          originalText :=
            "ἡ μέριμνα πασῶν τῶν ἐκκλησιῶν … τὰ τῆς ἀσθενείας μου καυχήσομαι"
          transliteration :=
            "hē merimna pasōn tōn ekklēsiōn … ta tēs astheneias mou kauchēsomai"
          keyTerms :=
            [ { headword := "μέριμνα"
                transliteration := "merimna"
                morphology := "μέριμνα, nominative feminine singular, in apposition to the daily pressure"
                glossRange := ["concern", "anxiety", "care"] },
              { headword := "ἀσθένεια"
                transliteration := "astheneia"
                morphology := "ἀσθενείας, genitive feminine singular after substantival τά"
                glossRange := ["weakness", "frailty", "incapacity"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 11:28, 11:30. The genitive of all the churches in v. 28 gives the scope of the concern. The future verb in v. 30 states what the speaker will boast of."
                stability := "NA28 main text" } ]
          genre := "Ironic self-commendation through a hardship catalogue and an escape narrative"
          addresseeScope := "Corinthians comparing Paul's credentials with those of rival ministers who commend themselves." } },
    { id := "SRC.NT.PAUL.2COR.13.1-5"
      title := "Corroboration and the reversal of the test"
      payload := .scripture
        { testament := "New Testament"
          bookName := "2 Corinthians"
          passage := "2 Corinthians 13:1-5"
          language := .greek
          originalText :=
            "ἐπὶ στόματος δύο μαρτύρων καὶ τριῶν σταθήσεται πᾶν ῥῆμα … ἑαυτοὺς δοκιμάζετε"
          transliteration :=
            "epi stomatos dyo martyrōn kai triōn stathēsetai pan rhēma … heautous dokimazete"
          keyTerms :=
            [ { headword := "μάρτυς"
                transliteration := "martys"
                morphology := "μαρτύρων, genitive masculine plural dependent on στόματος"
                glossRange := ["witness", "one who gives testimony"] },
              { headword := "δοκιμάζω"
                transliteration := "dokimazō"
                morphology := "δοκιμάζετε, present active imperative, second plural"
                glossRange := ["test", "examine for genuineness", "approve after testing"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 13:1, 13:5. The paired numerals in v. 1 belong to the witness formula. The emphatic reflexives in v. 5 redirect the proposed examination."
                stability := "NA28 main text" } ]
          genre := "Warning before an apostolic visit drawing on Deuteronomic testimony"
          addresseeScope := "Corinthians asking for proof of Christ speaking in Paul while unresolved wrongdoing awaits his third visit." } },
    { id := "SRC.NT.PAUL.GAL.1.18-24"
      title := "Paul visits Cephas and meets James in Jerusalem"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Galatians"
          passage := "Galatians 1:18-24"
          language := .greek
          originalText :=
            "μετὰ ἔτη τρία ἀνῆλθον εἰς Ἱεροσόλυμα ἱστορῆσαι Κηφᾶν καὶ ἐπέμεινα πρὸς αὐτὸν ἡμέρας δεκαπέντε … εἰ μὴ Ἰάκωβον τὸν ἀδελφὸν τοῦ κυρίου"
          transliteration :=
            "meta etē tria anēlthon eis Hierosolyma historēsai Kēphan kai epemeina pros auton hēmeras dekapente … ei mē Iakōbon ton adelphon tou kyriou"
          keyTerms :=
            [ { headword := "ἱστορέω"
                transliteration := "historeō"
                morphology := "ἱστορῆσαι, aorist active infinitive of purpose after ἀνῆλθον, with Cephas as its personal object"
                glossRange := ["visit to get acquainted", "seek information in person"] },
              { headword := "ἀδελφός"
                transliteration := "adelphos"
                morphology := "Accusative singular in apposition to James, qualified by the genitive τοῦ κυρίου"
                glossRange := ["brother", "kinsman"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28, Galatians 1:18-19"
                variantNote := "Paul gives the interval before the visit and the length of his stay in v. 18. He identifies James by his relationship to the Lord in v. 19."
                stability := "NA28 main text" },
              { editionOrManuscript := "P46, Sinaiticus (ℵ*, 01), Vaticanus (B, 03)"
                variantNote := "These witnesses read Κηφᾶν in v. 18. A later corrector of Sinaiticus and other witnesses give Πέτρον."
                stability := "The alternate name leaves the duration and the identification of James intact." } ]
          genre := "Autobiographical account of the first Jerusalem visit after Paul's call"
          addresseeScope := "Paul recounts the visit for the Galatian assemblies, then distinguishes his two named contacts from the Judean churches that knew him by report." } },
    { id := "SRC.NT.PAUL.GAL.2.11-21"
      title := "A public challenge over a divided table"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Galatians"
          passage := "Galatians 2:11-21"
          language := .greek
          originalText :=
            "κατὰ πρόσωπον αὐτῷ ἀντέστην … οὐκ ὀρθοποδοῦσιν πρὸς τὴν ἀλήθειαν τοῦ εὐαγγελίου … εἶπον τῷ Κηφᾷ ἔμπροσθεν πάντων"
          transliteration :=
            "kata prosōpon autōi antestēn … ouk orthopodousin pros tēn alētheian tou euangeliou … eipon tōi Kēphai emprosthen pantōn"
          keyTerms :=
            [ { headword := "ἀνθίστημι"
                transliteration := "anthistēmi"
                morphology := "ἀντέστην, aorist active indicative, first singular, intransitive"
                glossRange := ["oppose", "resist", "stand against"] },
              { headword := "ὀρθοποδέω"
                transliteration := "orthopodeō"
                morphology := "ὀρθοποδοῦσιν, present active indicative, third plural"
                glossRange := ["walk straight", "act consistently with a standard"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 2:11, 2:14. The first-person verb in v. 11 concerns Paul's opposition. The plural in v. 14 extends the charge of inconsistent conduct beyond Cephas."
                stability := "NA28 main text" },
              { editionOrManuscript := "Sinaiticus (01)"
                variantNote := "At 2:14 the transcription names Cephas and retains the phrase locating Paul's words before everyone."
                stability := "Agreement on the public setting" } ]
          genre := "Autobiographical confrontation leading into an argument about justification"
          addresseeScope := "Galatian assemblies hear Paul's account of Cephas, Barnabas and gentile table companions at Antioch." } },
    { id := "SRC.NT.PAUL.GAL.3.1-14"
      title := "The Spirit, the curse and Abraham's blessing"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Galatians"
          passage := "Galatians 3:1-14"
          language := .greek
          originalText :=
            "Χριστὸς ἡμᾶς ἐξηγόρασεν ἐκ τῆς κατάρας τοῦ νόμου … τὴν ἐπαγγελίαν τοῦ πνεύματος λάβωμεν διὰ τῆς πίστεως"
          transliteration :=
            "Christos hēmas exēgorasen ek tēs kataras tou nomou … tēn epangelian tou pneumatos labōmen dia tēs pisteōs"
          keyTerms :=
            [ { headword := "ἐξαγοράζω"
                transliteration := "exagorazō"
                morphology := "ἐξηγόρασεν, aorist active indicative, third singular"
                glossRange := ["redeem", "buy free"] },
              { headword := "κατάρα"
                transliteration := "katara"
                morphology := "κατάρας, genitive feminine singular governed by ἐκ"
                glossRange := ["curse", "imprecation"] },
              { headword := "ἐπαγγελία"
                transliteration := "epangelia"
                morphology := "ἐπαγγελίαν, accusative feminine singular, object of λάβωμεν"
                glossRange := ["promise", "pledged benefit"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 3:13, 3:14. Verse 13 identifies what Christ buys people out of. Two clauses introduced by ἵνα in v. 14 identify the blessing and the reception of the Spirit."
                stability := "NA28 main text" } ]
          genre := "Appeal to remembered experience followed by a chain of scriptural citations"
          addresseeScope := "Galatians who received the Spirit and are now weighing reliance on works of the law." } },
    { id := "SRC.NT.PAUL.GAL.4.4-7"
      title := "The sending of Son and Spirit and the status of heirs"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Galatians"
          passage := "Galatians 4:4-7"
          language := .greek
          originalText :=
            "ἵνα τοὺς ὑπὸ νόμον ἐξαγοράσῃ, ἵνα τὴν υἱοθεσίαν ἀπολάβωμεν … εἰ δὲ υἱός, καὶ κληρονόμος διὰ θεοῦ"
          transliteration :=
            "hina tous hypo nomon exagorasēi, hina tēn huiothesian apolabōmen … ei de huios, kai klēronomos dia theou"
          keyTerms :=
            [ { headword := "υἱοθεσία"
                transliteration := "huiothesia"
                morphology := "υἱοθεσίαν, accusative feminine singular, object of ἀπολάβωμεν"
                glossRange := ["adoption", "placement in the status of a son"] },
              { headword := "κληρονόμος"
                transliteration := "klēronomos"
                morphology := "κληρονόμος, predicate nominative singular, masculine in the son analogy"
                glossRange := ["heir", "one entitled to an inheritance"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 4:5, 4:7. The two purpose clauses of v. 5 are followed in v. 7 by a singular address. Its final phrase identifies God as the source of heirship."
                stability := "NA28 main text" } ]
          genre := "Familial and legal analogy interpreting two divine sendings"
          addresseeScope := "Galatian believers addressed collectively in the argument and individually in its conclusion about heirship." } },
    { id := "SRC.NT.PAUL.GAL.5.1-25"
      title := "Freedom practiced as service through love"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Galatians"
          passage := "Galatians 5:1-25"
          language := .greek
          originalText :=
            "διὰ τῆς ἀγάπης δουλεύετε ἀλλήλοις … Εἰ ζῶμεν πνεύματι, πνεύματι καὶ στοιχῶμεν"
          transliteration :=
            "dia tēs agapēs douleuete allēlois … Ei zōmen pneumati, pneumati kai stoichōmen"
          keyTerms :=
            [ { headword := "δουλεύω"
                transliteration := "douleuō"
                morphology := "δουλεύετε, present active imperative, second plural"
                glossRange := ["serve as a slave", "render service"] },
              { headword := "στοιχέω"
                transliteration := "stoicheō"
                morphology := "στοιχῶμεν, present active subjunctive, first plural, hortatory"
                glossRange := ["keep in step", "follow a standard"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 5:13, 5:25. The reciprocal pronoun in v. 13 distributes service across the group. Verse 25 repeats the dative of Spirit in both halves of the sentence."
                stability := "NA28 main text" } ]
          genre := "Exhortation joining liberation language to catalogues of deeds and fruit"
          addresseeScope := "Communities in Galatia negotiating circumcision, mutual hostility and what it means to live by the Spirit." } },
    { id := "SRC.NT.PAUL.GAL.6.1-10"
      title := "Gentle restoration and the distribution of burdens"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Galatians"
          passage := "Galatians 6:1-10"
          language := .greek
          originalText :=
            "καταρτίζετε τὸν τοιοῦτον ἐν πνεύματι πραΰτητος … Ἀλλήλων τὰ βάρη βαστάζετε … ἕκαστος γὰρ τὸ ἴδιον φορτίον βαστάσει"
          transliteration :=
            "katartizete ton toiouton en pneumati praÿtētos … Allēlōn ta barē bastazete … hekastos gar to idion phortion bastasei"
          keyTerms :=
            [ { headword := "καταρτίζω"
                transliteration := "katartizō"
                morphology := "καταρτίζετε, present active imperative, second plural"
                glossRange := ["restore", "set right", "put in order"] },
              { headword := "βάρος"
                transliteration := "baros"
                morphology := "βάρη, accusative neuter plural, object of βαστάζετε"
                glossRange := ["weight", "burden"] },
              { headword := "φορτίον"
                transliteration := "phortion"
                morphology := "φορτίον, accusative neuter singular, object of βαστάσει"
                glossRange := ["load", "burden", "that which one carries"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 6:1, 6:2, 6:5. The reciprocal possessive in v. 2 differs from the distributive singular in v. 5. The two burden nouns have overlapping senses."
                stability := "NA28 main text" } ]
          genre := "Communal exhortation with contrasting instructions about burden-bearing"
          addresseeScope := "Galatian believers restoring someone caught in a transgression and considering their own conduct and resources." } },
    { id := "SRC.NT.PAUL.EPH.2.1-22"
      title := "The gift of salvation and a common household"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Ephesians"
          passage := "Ephesians 2:1-22"
          language := .greek
          originalText :=
            "Τῇ γὰρ χάριτί ἐστε σεσῳσμένοι διὰ πίστεως … κτισθέντες ἐν Χριστῷ Ἰησοῦ ἐπὶ ἔργοις ἀγαθοῖς … συμπολῖται τῶν ἁγίων καὶ οἰκεῖοι τοῦ θεοῦ"
          transliteration :=
            "Tēi gar chariti este sesōismenoi dia pisteōs … ktisthentes en Christōi Iēsou epi ergois agathois … sympolitai tōn hagiōn kai oikeioi tou theou"
          keyTerms :=
            [ { headword := "σῴζω"
                transliteration := "sōizō"
                morphology := "σεσῳσμένοι, perfect passive participle, nominative masculine plural, with ἐστε"
                glossRange := ["save", "rescue", "bring to safety"] },
              { headword := "κτίζω"
                transliteration := "ktizō"
                morphology := "κτισθέντες, aorist passive participle, nominative masculine plural"
                glossRange := ["create", "bring into being"] },
              { headword := "συμπολίτης"
                transliteration := "sympolitēs"
                morphology := "συμπολῖται, predicate nominative masculine plural"
                glossRange := ["fellow citizen", "one sharing citizenship"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 2:8, 2:10, 2:19. The periphrastic perfect of v. 8 presents a resulting state. The neuter demonstrative τοῦτο in the rest of that verse follows two feminine nouns, grace and faith."
                stability := "NA28 main text" },
              { editionOrManuscript := "Vaticanus (03)"
                variantNote := "At 2:8 the clause about saving grace is followed by the neuter demonstrative and the noun for gift."
                stability := "Agreement on the demonstrative" } ]
          genre := "Recollection of grace followed by a declaration of reconciliation"
          addresseeScope := "Hearers addressed especially as gentiles formerly outside the covenants, now joined with other believers in one household." } },
    { id := "SRC.NT.PAUL.EPH.3.14-21"
      title := "A prayer to know love that surpasses knowledge"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Ephesians"
          passage := "Ephesians 3:14-21"
          language := .greek
          originalText :=
            "καταλαβέσθαι σὺν πᾶσιν τοῖς ἁγίοις … γνῶναί τε τὴν ὑπερβάλλουσαν τῆς γνώσεως ἀγάπην τοῦ Χριστοῦ"
          transliteration :=
            "katalabesthai syn pasin tois hagiois … gnōnai te tēn hyperballousan tēs gnōseōs agapēn tou Christou"
          keyTerms :=
            [ { headword := "καταλαμβάνω"
                transliteration := "katalambanō"
                morphology := "καταλαβέσθαι, aorist middle infinitive dependent on ἐξισχύσητε"
                glossRange := ["grasp", "comprehend", "take hold of"] },
              { headword := "ὑπερβάλλω"
                transliteration := "hyperballō"
                morphology := "ὑπερβάλλουσαν, present active participle, accusative feminine singular, modifying ἀγάπην"
                glossRange := ["exceed", "surpass", "go beyond"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 3:18, 3:19. The phrase about all the saints in v. 18 qualifies the act of grasping. The comparative genitive in v. 19 specifies what Christ's love surpasses."
                stability := "NA28 main text" } ]
          genre := "Intercessory prayer ending in a corporate doxology"
          addresseeScope := "The letter's hearers, whose participation with all the saints is explicit in the petition." } },
    { id := "SRC.NT.PAUL.EPH.4.1-14"
      title := "Gifts equip the saints for a mature body"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Ephesians"
          passage := "Ephesians 4:1-14"
          language := .greek
          originalText :=
            "πρὸς τὸν καταρτισμὸν τῶν ἁγίων εἰς ἔργον διακονίας … ἵνα μηκέτι ὦμεν νήπιοι"
          transliteration :=
            "pros ton katartismon tōn hagiōn eis ergon diakonias … hina mēketi ōmen nēpioi"
          keyTerms :=
            [ { headword := "καταρτισμός"
                transliteration := "katartismos"
                morphology := "καταρτισμὸν, accusative masculine singular governed by πρός"
                glossRange := ["equipment", "preparation", "training"] },
              { headword := "διακονία"
                transliteration := "diakonia"
                morphology := "διακονίας, genitive feminine singular qualifying ἔργον"
                glossRange := ["service", "ministry"] },
              { headword := "νήπιος"
                transliteration := "nēpios"
                morphology := "νήπιοι, predicate nominative masculine plural"
                glossRange := ["infant", "immature person"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 4:12, 4:14. The shift from πρός to εἰς in v. 12 bears on the relation between equipping and ministry. The first-person plural in v. 14 includes the speaker."
                stability := "NA28 main text" } ]
          genre := "Appeal for unity followed by a list of gifts and a growth metaphor"
          addresseeScope := "Hearers called to maintain a common life, including named ministers and the saints who receive their work." } },
    { id := "SRC.NT.PAUL.EPH.5.1-14"
      title := "Light, discernment and exposure of fruitless works"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Ephesians"
          passage := "Ephesians 5:1-14"
          language := .greek
          originalText :=
            "ὡς τέκνα φωτὸς περιπατεῖτε … μὴ συγκοινωνεῖτε τοῖς ἔργοις τοῖς ἀκάρποις τοῦ σκότους, μᾶλλον δὲ καὶ ἐλέγχετε"
          transliteration :=
            "hōs tekna phōtos peripateite … mē synkoinōneite tois ergois tois akarpois tou skotous, mallon de kai elenchete"
          keyTerms :=
            [ { headword := "συγκοινωνέω"
                transliteration := "synkoinōneō"
                morphology := "συγκοινωνεῖτε, present active imperative, second plural, with μή"
                glossRange := ["share in", "participate together in"] },
              { headword := "ἐλέγχω"
                transliteration := "elenchō"
                morphology := "ἐλέγχετε, present active imperative, second plural"
                glossRange := ["expose", "bring to light", "reprove"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 5:8, 5:11. The dative phrase in v. 11 identifies the works in which readers must decline participation. The following imperative gives their positive response."
                stability := "NA28 main text" } ]
          genre := "Moral exhortation using walking, light and fruit imagery"
          addresseeScope := "The community addressed as beloved children in v. 1 and children of light in v. 8." } },
    { id := "SRC.NT.PAUL.EPH.6.10-18"
      title := "The opponents named in the armor passage"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Ephesians"
          passage := "Ephesians 6:10-18"
          language := .greek
          originalText :=
            "οὐκ ἔστιν ἡμῖν ἡ πάλη πρὸς αἷμα καὶ σάρκα … πρὸς τοὺς κοσμοκράτορας τοῦ σκότους τούτου … ἐν τοῖς ἐπουρανίοις"
          transliteration :=
            "ouk estin hēmin hē palē pros haima kai sarka … pros tous kosmokratoras tou skotous toutou … en tois epouraniois"
          keyTerms :=
            [ { headword := "πάλη"
                transliteration := "palē"
                morphology := "πάλη, nominative feminine singular, subject of ἔστιν"
                glossRange := ["wrestling", "struggle"] },
              { headword := "κοσμοκράτωρ"
                transliteration := "kosmokratōr"
                morphology := "κοσμοκράτορας, accusative masculine plural governed by πρός"
                glossRange := ["world ruler", "cosmic potentate"] },
              { headword := "ἐπουράνιος"
                transliteration := "epouranios"
                morphology := "ἐπουρανίοις, dative neuter plural, substantival with the article"
                glossRange := ["heavenly", "belonging to the heavenly realm"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 6:12. The order in the first expression is blood and flesh. The repeated πρός introduces a series of opponents ending in the heavenly realm."
                stability := "NA28 main text" },
              { editionOrManuscript := "P46"
                variantNote := "At 6:12 the papyrus addresses the hearers in the second person and has a shorter catalogue. It retains both blood and flesh and the world rulers of this darkness."
                stability := "Core contrast attested with local variation" } ]
          genre := "Closing exhortation using extended armor imagery"
          addresseeScope := "The letter addresses the gathered believers in the plural and closes the passage by asking for prayer for all the saints." } },
    { id := "SRC.NT.PAUL.PHIL.1.21-24"
      title := "Desire to depart and the community's need"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Philippians"
          passage := "Philippians 1:21-24"
          language := .greek
          originalText :=
            "εἰς τὸ ἀναλῦσαι καὶ σὺν Χριστῷ εἶναι … ἀναγκαιότερον δι’ ὑμᾶς"
          transliteration :=
            "eis to analysai kai syn Christōi einai … anankaioteron di’ hymas"
          keyTerms :=
            [ { headword := "ἀναλύω"
                transliteration := "analyō"
                morphology := "ἀναλῦσαι, aorist active infinitive after the articular construction εἰς τό"
                glossRange := ["depart", "break camp", "die"] },
              { headword := "ἀναγκαῖος"
                transliteration := "anankaios"
                morphology := "ἀναγκαιότερον, comparative neuter singular, predicate of the articular infinitive ἐπιμένειν"
                glossRange := ["necessary", "indispensable"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 1:23, 1:24. The two coordinated infinitives in v. 23 express what the speaker desires. The comparative in v. 24 takes the needs of the hearers as its measure."
                stability := "NA28 main text" } ]
          genre := "Deliberation in a prison letter"
          addresseeScope := "Philippian believers hear a prisoner weigh his own desire against the benefit his continued presence brings them." } },
    { id := "SRC.NT.PAUL.PHIL.3.7-21"
      title := "Loss, heavenly citizenship and bodily transformation"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Philippians"
          passage := "Philippians 3:7-21"
          language := .greek
          originalText :=
            "ἡγοῦμαι πάντα ζημίαν εἶναι … τὸ πολίτευμα ἐν οὐρανοῖς ὑπάρχει … μετασχηματίσει τὸ σῶμα τῆς ταπεινώσεως ἡμῶν"
          transliteration :=
            "hēgoumai panta zēmian einai … to politeuma en ouranois hyparchei … metaschēmatisei to sōma tēs tapeinōseōs hēmōn"
          keyTerms :=
            [ { headword := "ζημία"
                transliteration := "zēmia"
                morphology := "ζημίαν, predicate accusative feminine singular with εἶναι"
                glossRange := ["loss", "forfeit", "disadvantage"] },
              { headword := "πολίτευμα"
                transliteration := "politeuma"
                morphology := "πολίτευμα, nominative neuter singular, subject of ὑπάρχει"
                glossRange := ["commonwealth", "civic belonging", "citizenship"] },
              { headword := "μετασχηματίζω"
                transliteration := "metaschēmatizō"
                morphology := "μετασχηματίσει, future active indicative, third singular"
                glossRange := ["transform", "change the form of"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 3:8, 3:20, 3:21. The commonwealth in v. 20 has a present-tense verb. The future verb in v. 21 concerns the body described as presently humiliated."
                stability := "NA28 main text" } ]
          genre := "Autobiographical revaluation followed by a civic analogy and a promise"
          addresseeScope := "Philippians invited to imitate Paul and his companions as they await the Savior from heaven." } },
    { id := "SRC.NT.PAUL.PHIL.4.4-9"
      title := "Guarded hearts and practiced attention"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Philippians"
          passage := "Philippians 4:4-9"
          language := .greek
          originalText :=
            "φρουρήσει τὰς καρδίας ὑμῶν καὶ τὰ νοήματα ὑμῶν … ταῦτα λογίζεσθε … ταῦτα πράσσετε"
          transliteration :=
            "phrourēsei tas kardias hymōn kai ta noēmata hymōn … tauta logizesthe … tauta prassete"
          keyTerms :=
            [ { headword := "φρουρέω"
                transliteration := "phroureō"
                morphology := "φρουρήσει, future active indicative, third singular"
                glossRange := ["guard", "keep watch over", "protect"] },
              { headword := "λογίζομαι"
                transliteration := "logizomai"
                morphology := "λογίζεσθε, present middle imperative, second plural"
                glossRange := ["consider", "take into account", "ponder"] },
              { headword := "πράσσω"
                transliteration := "prassō"
                morphology := "πράσσετε, present active imperative, second plural"
                glossRange := ["practice", "do", "carry out"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 4:7, 4:8, 4:9. Peace is the subject of the future in v. 7. Verses 8 and 9 end their directions with parallel plural imperatives."
                stability := "NA28 main text" } ]
          genre := "Concluding instructions on prayer, attention and imitation"
          addresseeScope := "Members of the Philippian community called to gentleness and to practices they have heard and seen in Paul." } },
    { id := "SRC.NT.PAUL.COL.2.6-15"
      title := "The canceled bond and the defeat of the powers"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Colossians"
          passage := "Colossians 2:6-15"
          language := .greek
          originalText :=
            "ἐξαλείψας τὸ καθ’ ἡμῶν χειρόγραφον … ἀπεκδυσάμενος τὰς ἀρχὰς καὶ τὰς ἐξουσίας"
          transliteration :=
            "exaleipsas to kath’ hēmōn cheirographon … apekdysamenos tas archas kai tas exousias"
          keyTerms :=
            [ { headword := "ἐξαλείφω"
                transliteration := "exaleiphō"
                morphology := "ἐξαλείψας, aorist active participle, nominative masculine singular"
                glossRange := ["wipe away", "erase", "cancel"] },
              { headword := "χειρόγραφον"
                transliteration := "cheirographon"
                morphology := "χειρόγραφον, accusative neuter singular, object of ἐξαλείψας"
                glossRange := ["handwritten document", "bond", "record of indebtedness"] },
              { headword := "ἀπεκδύομαι"
                transliteration := "apekdyomai"
                morphology := "ἀπεκδυσάμενος, aorist middle participle, nominative masculine singular"
                glossRange := ["strip off", "divest", "strip of power"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 2:14, 2:15. In v. 14 the handwritten document is the object of erasure. The objects of the middle participle in v. 15 are the rulers and authorities."
                stability := "NA28 main text" } ]
          genre := "Exhortation grounded in baptismal participation and a triumph image"
          addresseeScope := "Colossian hearers warned about being taken captive by teaching that appeals to human tradition and cosmic elements." } },
    { id := "SRC.NT.PAUL.COL.3.1-17"
      title := "Putting on compassion and teaching one another"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Colossians"
          passage := "Colossians 3:1-17"
          language := .greek
          originalText :=
            "σπλάγχνα οἰκτιρμοῦ χρηστότητα ταπεινοφροσύνην πραΰτητα μακροθυμίαν … ἐν πάσῃ σοφίᾳ διδάσκοντες καὶ νουθετοῦντες ἑαυτούς"
          transliteration :=
            "splanchna oiktirmou chrēstotēta tapeinophrosynēn praÿtēta makrothymian … en pasēi sophiai didaskontes kai nouthetountes heautous"
          keyTerms :=
            [ { headword := "οἰκτιρμός"
                transliteration := "oiktirmos"
                morphology := "οἰκτιρμοῦ, genitive masculine singular qualifying σπλάγχνα"
                glossRange := ["compassion", "mercy", "pity"] },
              { headword := "νουθετέω"
                transliteration := "noutheteō"
                morphology := "νουθετοῦντες, present active participle, nominative masculine plural"
                glossRange := ["admonish", "counsel", "warn"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 3:12, 3:16. Verse 12 places compassion at the head of the clothing list. The reflexive plural in v. 16 has reciprocal force with the paired participles."
                stability := "NA28 main text" } ]
          genre := "Baptismal clothing imagery followed by directions for communal speech and song"
          addresseeScope := "Colossians addressed as already raised with Christ, living among people of different ethnic and social origins." } },
    { id := "SRC.NT.PAUL.1THESS.4.13-18"
      title := "The dead share fully in the Lord's coming"
      payload := .scripture
        { testament := "New Testament"
          bookName := "1 Thessalonians"
          passage := "1 Thessalonians 4:13-18"
          language := .greek
          originalText :=
            "οἱ νεκροὶ ἐν Χριστῷ ἀναστήσονται πρῶτον … ἅμα σὺν αὐτοῖς ἁρπαγησόμεθα"
          transliteration :=
            "hoi nekroi en Christōi anastēsontai prōton … hama syn autois harpagēsometha"
          keyTerms :=
            [ { headword := "ἀνίστημι"
                transliteration := "anistēmi"
                morphology := "ἀναστήσονται, future middle indicative, third plural, intransitive"
                glossRange := ["rise", "stand up", "rise from the dead"] },
              { headword := "ἁρπάζω"
                transliteration := "harpazō"
                morphology := "ἁρπαγησόμεθα, future passive indicative, first plural"
                glossRange := ["be caught up", "be taken suddenly"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 4:16, 4:17. The sequence runs from πρῶτον in v. 16 to ἔπειτα in v. 17. The ensuing phrase joins the living with the very people whose fate prompted the question."
                stability := "NA28 main text" } ]
          genre := "Bereavement instruction using an apocalyptic announcement"
          addresseeScope := "Thessalonian believers grieving members who have died before the expected arrival of the Lord." } },
    { id := "SRC.NT.PAUL.1THESS.5.19-22"
      title := "Testing prophecy and holding fast to the good"
      payload := .scripture
        { testament := "New Testament"
          bookName := "1 Thessalonians"
          passage := "1 Thessalonians 5:19-22"
          language := .greek
          originalText :=
            "προφητείας μὴ ἐξουθενεῖτε … πάντα δὲ δοκιμάζετε, τὸ καλὸν κατέχετε"
          transliteration :=
            "prophēteias mē exoutheneite … panta de dokimazete, to kalon katechete"
          keyTerms :=
            [ { headword := "ἐξουθενέω"
                transliteration := "exoutheneō"
                morphology := "ἐξουθενεῖτε, present active imperative, second plural, with μή"
                glossRange := ["despise", "treat as of no account"] },
              { headword := "δοκιμάζω"
                transliteration := "dokimazō"
                morphology := "δοκιμάζετε, present active imperative, second plural"
                glossRange := ["examine", "test for approval"] },
              { headword := "κατέχω"
                transliteration := "katechō"
                morphology := "κατέχετε, present active imperative, second plural"
                glossRange := ["hold fast", "retain", "keep"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 5:20, 5:21. The δέ of v. 21 follows the prohibition of despising prophecy. Testing and retaining the good are consecutive plural imperatives."
                stability := "NA28 main text" } ]
          genre := "Short communal imperatives in the close of a letter"
          addresseeScope := "The Thessalonian assembly receiving prophetic utterances and charged with discerning their worth." } },
    { id := "SRC.NT.PAUL.1TIM.3.1-13"
      title := "Gentleness, outside testimony and tested officeholders"
      payload := .scripture
        { testament := "New Testament"
          bookName := "1 Timothy"
          passage := "1 Timothy 3:1-13"
          language := .greek
          originalText :=
            "μὴ πλήκτην, ἀλλ’ ἐπιεικῆ ἄμαχον … μαρτυρίαν καλὴν ἔχειν ἀπὸ τῶν ἔξωθεν … δοκιμαζέσθωσαν πρῶτον"
          transliteration :=
            "mē plēktēn, all’ epieikē amachon … martyrian kalēn echein apo tōn exōthen … dokimazesthōsan prōton"
          keyTerms :=
            [ { headword := "πλήκτης"
                transliteration := "plēktēs"
                morphology := "πλήκτην, accusative masculine singular, predicate in the overseer's qualifications"
                glossRange := ["striker", "violent person", "bully"] },
              { headword := "ἐπιεικής"
                transliteration := "epieikēs"
                morphology := "ἐπιεικῆ, accusative masculine singular, predicate adjective"
                glossRange := ["gentle", "forbearing", "considerate"] },
              { headword := "δοκιμάζω"
                transliteration := "dokimazō"
                morphology := "δοκιμαζέσθωσαν, present passive imperative, third plural, concerning deacons"
                glossRange := ["be examined", "be tested for fitness"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / Sinaiticus (א) / Alexandrinus (A) / Ephraemi Rescriptus (C)"
                variantNote := "The overseer's qualifications in 3:2-7 depend on δεῖ in 3:2. C is lacunose in the opening qualifications. In 3:8, א omits σεμνούς ('dignified'), which A includes. In 3:10, οὗτοι resumes the deacons introduced in 3:8. They are the ones to be tested first."
                stability := "The adjective in 3:8 varies. The plural command to test in 3:10 concerns the deacons." } ]
          genre := "Pastoral qualification lists for overseers and deacons"
          addresseeScope := "Timothy and the community considering candidates for oversight and diaconal service. Outsiders also supply testimony about an overseer." } },
    { id := "SRC.NT.PAUL.2TIM.3.14-17"
      title := "Sacred writings, divine breath and equipment for good work"
      payload := .scripture
        { testament := "New Testament"
          bookName := "2 Timothy"
          passage := "2 Timothy 3:14-17"
          language := .greek
          originalText :=
            "πᾶσα γραφὴ θεόπνευστος καὶ ὠφέλιμος … πρὸς πᾶν ἔργον ἀγαθὸν ἐξηρτισμένος"
          transliteration :=
            "pasa graphē theopneustos kai ōphelimos … pros pan ergon agathon exērtismenos"
          keyTerms :=
            [ { headword := "θεόπνευστος"
                transliteration := "theopneustos"
                morphology := "θεόπνευστος, nominative feminine singular, adjective agreeing with γραφή"
                glossRange := ["God-breathed", "inspired by God"] },
              { headword := "ὠφέλιμος"
                transliteration := "ōphelimos"
                morphology := "ὠφέλιμος, nominative feminine singular, adjective agreeing with γραφή"
                glossRange := ["beneficial", "useful", "profitable"] },
              { headword := "ἐξαρτίζω"
                transliteration := "exartizō"
                morphology := "ἐξηρτισμένος, perfect passive participle, nominative masculine singular"
                glossRange := ["equip fully", "furnish for a task"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 3:16, 3:17. The clause in v. 16 has no expressed copula. The two adjectives stand on either side of καί. The following purpose clause names the equipped person."
                stability := "NA28 main text" } ]
          genre := "Personal charge appealing to inherited instruction and sacred writings"
          addresseeScope := "Timothy is reminded of the writings he has known from childhood and of the people from whom he learned them." } },
    { id := "SRC.NT.PAUL.PHLM.8-21"
      title := "A voluntary good and the welcome of Onesimus"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Philemon"
          passage := "Philemon 8-21"
          language := .greek
          originalText :=
            "ἀλλὰ κατὰ ἑκούσιον … οὐκέτι ὡς δοῦλον ἀλλ’ ὑπὲρ δοῦλον, ἀδελφὸν ἀγαπητόν … προσλαβοῦ αὐτὸν ὡς ἐμέ"
          transliteration :=
            "alla kata hekousion … ouketi hōs doulon all’ hyper doulon, adelphon agapēton … proslabou auton hōs eme"
          keyTerms :=
            [ { headword := "ἑκούσιος"
                transliteration := "hekousios"
                morphology := "ἑκούσιον, accusative neuter singular, substantival after κατά"
                glossRange := ["voluntary", "willing", "of one's own accord"] },
              { headword := "δοῦλος"
                transliteration := "doulos"
                morphology := "δοῦλον, accusative masculine singular in the description of Onesimus"
                glossRange := ["slave", "enslaved person"] },
              { headword := "προσλαμβάνω"
                transliteration := "proslambanō"
                morphology := "προσλαβοῦ, aorist middle imperative, second singular"
                glossRange := ["receive", "welcome", "take to oneself"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28"
                variantNote := "Quoted from 1:14, 1:16, 1:17. Verse 16 uses ὡς in the first description of status. Verse 17 makes Paul himself the point of comparison for the welcome requested."
                stability := "NA28 main text" },
              { editionOrManuscript := "Alexandrinus (02)"
                variantNote := "At vv. 14, 16 and 17 the manuscript preserves the appeal to what is voluntary, the designation beloved brother and the comparison to Paul himself."
                stability := "Agreement on the three expressions" } ]
          genre := "Personal letter of intercession heard by a house assembly"
          addresseeScope := "Philemon is the singular hearer asked to receive Onesimus. The opening greeting includes Apphia, Archippus and the church meeting in the house." } } ]

/-- Interpretive bridges keyed to the excerpts and their surrounding arguments. -/
def paulineExtendedReadings : List ReadingOption :=
  [ { readingId := "R.PAUL.ROM.2.6-11.IMPARTIAL_REPAYMENT"
      sourceId := "SRC.NT.PAUL.ROM.2.6-11"
      label := "A common criterion for Jew and Greek"
      originalBasis :=
        "The repeated ordering of Jew and Greek in vv. 9-10 applies to both outcomes. The dative ἑκάστῳ assigns recompense to each person."
      formalParameterTag := "judgment.criterion.deeds"
      isContested := false },
    { readingId := "R.PAUL.ROM.3.21-26.FAITH_IN_CHRIST"
      sourceId := "SRC.NT.PAUL.ROM.3.21-26"
      label := "Faith directed toward Christ"
      originalBasis :=
        "Reading Ἰησοῦ Χριστοῦ as the object of πίστεως connects the phrase to the people who believe in the next clause. The free justification of v. 24 grounds their standing."
      formalParameterTag := "justification.faith.objective_genitive"
      isContested := true },
    { readingId := "R.PAUL.ROM.3.21-26.FIDELITY_OF_CHRIST"
      sourceId := "SRC.NT.PAUL.ROM.3.21-26"
      label := "Christ's own fidelity"
      originalBasis :=
        "Taking Christ as the subject of the fidelity distinguishes his saving obedience from the believing recipients in v. 22. His death in v. 25 supplies the narrative setting."
      formalParameterTag := "justification.faith.subjective_genitive"
      isContested := true },
    { readingId := "R.PAUL.ROM.4.17.PROMISSORY_CALL"
      sourceId := "SRC.NT.PAUL.ROM.4.17"
      label := "The promiser can give life where human capacity fails"
      originalBasis :=
        "The participles make God the agent of both life and calling. Abraham's aged body and Sarah's barrenness in v. 19 give the assertion a concrete test."
      formalParameterTag := "promise.abraham.divine_agency"
      isContested := false },
    { readingId := "R.PAUL.ROM.5.1-11.PRIOR_RECONCILIATION"
      sourceId := "SRC.NT.PAUL.ROM.5.1-11"
      label := "Reconciliation begins amid enmity"
      originalBasis :=
        "The temporal force of ἐχθροὶ ὄντες places reconciliation during hostility. Paul reasons from that costly act to confidence in the life of the risen Son."
      formalParameterTag := "reconciliation.initiative.former_enemies"
      isContested := false },
    { readingId := "R.PAUL.ROM.6.1-14.EMBODIED_ALLEGIANCE"
      sourceId := "SRC.NT.PAUL.ROM.6.1-14"
      label := "Baptismal union reorients bodily action"
      originalBasis :=
        "The ἵνα clause moves from shared burial to a new walk. Offering one's members to God in v. 13 specifies what that walk entails."
      formalParameterTag := "baptism.participation.new_conduct"
      isContested := false },
    { readingId := "R.PAUL.ROM.6.23.CESSATION"
      sourceId := "SRC.NT.PAUL.ROM.6.23"
      label := "Death as final cessation of life"
      originalBasis :=
        "The ordinary mortal sense of θάνατος and its opposition to the gift of enduring life support a terminal loss of life. On this reading continued existence depends on God's gift."
      formalParameterTag := "judgment.death.cessation"
      isContested := true },
    { readingId := "R.PAUL.ROM.6.23.SEPARATION"
      sourceId := "SRC.NT.PAUL.ROM.6.23"
      label := "Death as spiritual separation from God"
      originalBasis :=
        "The chapter already describes people as alive or dead relative to a master in v. 11. This reading takes death as enduring estrangement and life in Christ as communion with God."
      formalParameterTag := "judgment.death.spiritual_separation"
      isContested := true },
    { readingId := "R.PAUL.ROM.7.14-8.4.CAPTIVE_SPEAKER"
      sourceId := "SRC.NT.PAUL.ROM.7.14-8.4"
      label := "Recognizing the good leaves the speaker in need of rescue"
      originalBasis :=
        "In 7:23 captivity persists alongside assent to the law. The question τίς με ῥύσεται asks for a deliverer and receives a thanksgiving to God in 7:25."
      formalParameterTag := "agency.conflict.need_for_rescue"
      isContested := false },
    { readingId := "R.PAUL.ROM.7.14-8.4.NO_CONDEMNATION"
      sourceId := "SRC.NT.PAUL.ROM.7.14-8.4"
      label := "The verdict in Christ answers the cry for rescue"
      originalBasis :=
        "The emphatic Οὐδέν introduces the verdict. In 8:3 God condemns sin in the flesh, shifting the object of condemnation from the captive to the power that held the captive."
      formalParameterTag := "justification.verdict.in_christ"
      isContested := false },
    { readingId := "R.PAUL.ROM.8.28-39.GOOD_AS_CONFORMITY"
      sourceId := "SRC.NT.PAUL.ROM.8.28-39"
      label := "The good promised under affliction takes the shape of the Son"
      originalBasis :=
        "Verse 29 identifies the familial pattern that follows the good of v. 28. The dangers in vv. 35-39 remain real while their power to sever Christ's love is denied."
      formalParameterTag := "providence.good.conformity_to_son"
      isContested := false },
    { readingId := "R.PAUL.ROM.9.14-24.CORPORATE_VOCATION"
      sourceId := "SRC.NT.PAUL.ROM.9.14-24"
      label := "Corporate election for a historical vocation"
      originalBasis :=
        "The named peoples in v. 24 and the shared lump of clay in v. 21 frame the vessels as communities assigned roles in God's saving purpose. The grammar leaves room for differing responses to that vocation."
      formalParameterTag := "election.subject.corporate_vocation"
      isContested := true },
    { readingId := "R.PAUL.ROM.9.14-24.DOUBLE_PREDESTINATION"
      sourceId := "SRC.NT.PAUL.ROM.9.14-24"
      label := "Double predestination of individuals"
      originalBasis :=
        "The potter's authority over each vessel and the destinations of ruin and glory can be read as determining individual destinies. Assigning the preparation of both sets to God is an inference from the analogy."
      formalParameterTag := "election.subject.individual_double_predestination"
      isContested := true },
    { readingId := "R.PAUL.ROM.12.1-21.CIVIL_PROTECTION"
      sourceId := "SRC.NT.PAUL.ROM.12.1-21"
      label := "Renouncing private vengeance permits reporting for protection"
      originalBasis :=
        "The reflexive limits the ban to avenging oneself. Feeding an enemy in v. 20 exemplifies active good. Reporting harm to protect others fits this reading alongside the public duty described in 13:4."
      formalParameterTag := "ethics.nonretaliation.civil_protection"
      isContested := true },
    { readingId := "R.PAUL.ROM.12.1-21.NONREPORTING"
      sourceId := "SRC.NT.PAUL.ROM.12.1-21"
      label := "Leaving redress to God extends to declining to report"
      originalBasis :=
        "This reading treats a complaint that triggers punishment as vengeance by proxy. Its extension from personal repayment to passive non-reporting is an inference. The text names neither an investigative process nor a duty of silence."
      formalParameterTag := "ethics.nonretaliation.passive_nonreporting"
      isContested := true },
    { readingId := "R.PAUL.1COR.1.18-31.REVERSED_HONOR"
      sourceId := "SRC.NT.PAUL.1COR.1.18-31"
      label := "The cross changes what the community can boast about"
      originalBasis :=
        "In vv. 26-29 the hearers' own calling illustrates the reversal announced in v. 18. The citation in v. 31 gives the Lord as the ground for boasting."
      formalParameterTag := "community.honor.cross"
      isContested := false },
    { readingId := "R.PAUL.1COR.2.6-16.RECEIVED_DISCERNMENT"
      sourceId := "SRC.NT.PAUL.1COR.2.6-16"
      label := "Discernment depends on the Spirit who discloses divine wisdom"
      originalBasis :=
        "The depths in v. 10 belong to God. The plural confession in v. 16 credits a received mind, while the rulers' failure in v. 8 illustrates the limits of prestige as a guide."
      formalParameterTag := "knowledge.revelation.spirit"
      isContested := false },
    { readingId := "R.PAUL.1COR.4.1-5.STEWARD_FIDELITY"
      sourceId := "SRC.NT.PAUL.1COR.4.1-5"
      label := "Stewards answer for fidelity while the Lord discloses motives"
      originalBasis :=
        "The manager handles another's property and must be found trustworthy. Verse 5 reserves disclosure of hidden intentions for the Lord's coming."
      formalParameterTag := "leadership.assessment.stewardship"
      isContested := false },
    { readingId := "R.PAUL.1COR.6.12-20.LIBERTY_AND_MASTERY"
      sourceId := "SRC.NT.PAUL.1COR.6.12-20"
      label := "An appeal to permission must answer the question of mastery"
      originalBasis :=
        "Paul follows the permission formula with a refusal to be mastered. Being bought at a price in v. 20 gives bodily action an obligation of allegiance."
      formalParameterTag := "ethics.liberty.bodily_allegiance"
      isContested := false },
    { readingId := "R.PAUL.1COR.8.1-5.7-13.LOVE_LIMITS_RIGHTS"
      sourceId := "SRC.NT.PAUL.1COR.8.1-5.7-13"
      label := "A right can be relinquished to protect another's conscience"
      originalBasis :=
        "The building image in v. 1 sets the test for freedom. In vv. 10-13 a knowledgeable diner's example can draw another into conduct that wounds that person's conscience."
      formalParameterTag := "ethics.conscience.voluntary_restraint"
      isContested := false },
    { readingId := "R.PAUL.1COR.10.13.ENDURABLE_TEST"
      sourceId := "SRC.NT.PAUL.1COR.10.13"
      label := "Divine fidelity makes endurance possible in the test"
      originalBasis :=
        "The exit comes with the testing and enables endurance. The wilderness examples and the appeal to flee idolatry in v. 14 identify the danger in this argument."
      formalParameterTag := "perseverance.testing.endurance"
      isContested := false },
    { readingId := "R.PAUL.1COR.11.17-34.TABLE_EQUITY"
      sourceId := "SRC.NT.PAUL.1COR.11.17-34"
      label := "Discerning the body requires honoring and providing for the poor at the table"
      originalBasis :=
        "The humiliation in v. 22 and the reciprocal instruction to wait in v. 33 frame the body in v. 29 as the gathered people. On this reading a meal that leaves the poor hungry fails its own test."
      formalParameterTag := "supper.body.communal_equity"
      isContested := true },
    { readingId := "R.PAUL.1COR.11.17-34.SACRAMENTAL_DISCERNMENT"
      sourceId := "SRC.NT.PAUL.1COR.11.17-34"
      label := "Discerning the body means recognizing Christ in the supper"
      originalBasis :=
        "The words over the bread in v. 24 and accountability for the body and blood in v. 27 supply a eucharistic referent for v. 29. This reading also takes the command to wait for others as binding."
      formalParameterTag := "supper.body.sacramental_discernment"
      isContested := true },
    { readingId := "R.PAUL.1COR.12.12-27.INDISPENSABLE_MEMBERS"
      sourceId := "SRC.NT.PAUL.1COR.12.12-27"
      label := "Apparent weakness calls for honor and mutual care"
      originalBasis :=
        "The members judged weak are called necessary. Greater honor in v. 24 serves the purpose in v. 25 that the members care for each other."
      formalParameterTag := "community.membership.shared_suffering"
      isContested := false },
    { readingId := "R.PAUL.1COR.13.1-11.PARTIAL_KNOWLEDGE"
      sourceId := "SRC.NT.PAUL.1COR.13.1-11"
      label := "Partial knowledge calls for humility in the use of gifts"
      originalBasis :=
        "The parallel phrases in v. 9 include the speaker in the limits of present knowledge. The transition from childhood in v. 11 illustrates the provisional character of these capacities."
      formalParameterTag := "knowledge.gifts.partiality"
      isContested := false },
    { readingId := "R.PAUL.1COR.14.26-40.ORDERED_PARTICIPATION"
      sourceId := "SRC.NT.PAUL.1COR.14.26-40"
      label := "Silence regulates turns and particular kinds of speech"
      originalBasis :=
        "Tongue speakers and prophets also fall silent under stated conditions in vv. 28 and 30. Verse 35 mentions questions, while 11:5 assumes women pray and prophesy. These details support a contextual limit."
      formalParameterTag := "assembly.speech.contextual_order"
      isContested := true },
    { readingId := "R.PAUL.1COR.14.26-40.GENERAL_SILENCE"
      sourceId := "SRC.NT.PAUL.1COR.14.26-40"
      label := "A general restriction on women's speech in the assembled church"
      originalBasis :=
        "This reading gives the plural imperative in v. 34 its widest scope and takes the appeal to the law as a standing rule. It must reconcile that scope with the women praying and prophesying in 11:5."
      formalParameterTag := "assembly.speech.general_restriction"
      isContested := true },
    { readingId := "R.PAUL.2COR.3.17-18.4.4-18.BEHOLDING"
      sourceId := "SRC.NT.PAUL.2COR.3.17-18.4.4-18"
      label := "Beholding glory changes those who see"
      originalBasis :=
        "On the mirror-viewing sense of κατοπτριζόμενοι the unveiled face is that of a beholder. The passive μεταμορφούμεθα attributes the resulting change to an agency the closing words associate with the Spirit."
      formalParameterTag := "transformation.glory.beholding"
      isContested := true },
    { readingId := "R.PAUL.2COR.3.17-18.4.4-18.REFLECTING"
      sourceId := "SRC.NT.PAUL.2COR.3.17-18.4.4-18"
      label := "Transformed faces reflect the Lord's glory"
      originalBasis :=
        "On the reflective sense of the middle verb the face recalls the radiance of Moses in 3:7-13. The language of illumination in 4:6 extends that reading into ministry."
      formalParameterTag := "transformation.glory.reflecting"
      isContested := true },
    { readingId := "R.PAUL.2COR.3.17-18.4.4-18.FRAGILE_MINISTRY"
      sourceId := "SRC.NT.PAUL.2COR.3.17-18.4.4-18"
      label := "Vulnerable messengers can carry a treasure whose power belongs to God"
      originalBasis :=
        "The purpose clause of 4:7 assigns the exceptional power to God. The catalogue of afflictions and the renewal of 4:16 allow vulnerability and effective ministry to coexist."
      formalParameterTag := "ministry.power.fragile_vessels"
      isContested := false },
    { readingId := "R.PAUL.2COR.8.1-15.RECIPROCAL_PROVISION"
      sourceId := "SRC.NT.PAUL.2COR.8.1-15"
      label := "Present surplus meets another community's need under a rule that can run both ways"
      originalBasis :=
        "The exchange of possessive pronouns in v. 14 makes the parties' positions reversible. The manna quotation in v. 15 gives the goal a measure in sufficiency."
      formalParameterTag := "economics.collection.reciprocity"
      isContested := false },
    { readingId := "R.PAUL.2COR.10.3-5.ARGUMENTS_AS_TARGET"
      sourceId := "SRC.NT.PAUL.2COR.10.3-5"
      label := "The siege imagery identifies reasonings as the objects of demolition"
      originalBasis :=
        "The general strongholds of v. 4 receive specific objects in the participial clauses. Paul's defense concerns arguments raised against knowledge of God and the direction of thought toward Christ."
      formalParameterTag := "ministry.persuasion.arguments"
      isContested := false },
    { readingId := "R.PAUL.2COR.11.23-33.COSTLY_CARE"
      sourceId := "SRC.NT.PAUL.2COR.11.23-33"
      label := "Concern for vulnerable congregations belongs among apostolic credentials"
      originalBasis :=
        "After bodily hardships Paul names a daily concern for the churches. His identification with the weak in v. 29 and his basket escape in v. 33 give content to the boast."
      formalParameterTag := "leadership.credentials.weakness_and_care"
      isContested := false },
    { readingId := "R.PAUL.2COR.13.1-5.RECIPROCAL_SCRUTINY"
      sourceId := "SRC.NT.PAUL.2COR.13.1-5"
      label := "People who ask for proof must also examine their own standing"
      originalBasis :=
        "The demand for δοκιμή in v. 3 returns as δοκιμάζετε in v. 5. The citation of the witness rule in v. 1 gives the coming encounter a public evidentiary frame."
      formalParameterTag := "accountability.evidence.self_examination"
      isContested := false },
    { readingId := "R.PAUL.GAL1.HISTORESAI_JERUSALEM_CONSULTATION"
      sourceId := "SRC.NT.PAUL.GAL.1.18-24"
      label := "Paul made a deliberate visit to Cephas and stayed fifteen days"
      originalBasis :=
        "The purpose infinitive ἱστορῆσαι identifies meeting Cephas as the reason Paul went to Jerusalem. He gives the duration as ἡμέρας δεκαπέντε and leaves the content of their conversations unspecified."
      formalParameterTag := "history.gal1.cephas_visit"
      isContested := false },
    { readingId := "R.PAUL.GAL1.JAMES_LORD_BROTHER_WITNESS"
      sourceId := "SRC.NT.PAUL.GAL.1.18-24"
      label := "Paul names James, the Lord's brother, as someone he saw in Jerusalem"
      originalBasis :=
        "The first-person εἶδον and the exception εἰ μὴ Ἰάκωβον locate the encounter in Paul's own account. The following apposition identifies which James he means. Paul affirms the truth of what he is writing in v. 20."
      formalParameterTag := "history.gal1.james_identification"
      isContested := false },
    { readingId := "R.PAUL.GAL.2.11-21.PUBLIC_ACCOUNTABILITY"
      sourceId := "SRC.NT.PAUL.GAL.2.11-21"
      label := "Shared harm warrants public accountability even for an apostle"
      originalBasis :=
        "Fear prompted Cephas's withdrawal in v. 12, and others joined the hypocrisy in v. 13. The phrase ἔμπροσθεν πάντων places the correction before the group affected by the exclusion."
      formalParameterTag := "accountability.leaders.public_correction"
      isContested := true },
    { readingId := "R.PAUL.GAL.2.11-21.BOUNDED_PRECEDENT"
      sourceId := "SRC.NT.PAUL.GAL.2.11-21"
      label := "The Antioch confrontation sets a narrower precedent"
      originalBasis :=
        "Paul presents a public separation that pressured gentiles to Judaize. This reading limits the procedural precedent to a comparable public crisis touching the gospel and gives other disputes their own procedures."
      formalParameterTag := "accountability.leaders.specific_public_crisis"
      isContested := true },
    { readingId := "R.PAUL.GAL.2.11-21.PARTICIPATION_IN_CHRIST"
      sourceId := "SRC.NT.PAUL.GAL.2.11-21"
      label := "The controversy over the table turns on the source of life and standing"
      originalBasis :=
        "Verses 15-16 reason about justification across the ethnic division. Paul's first-person confession in vv. 19-20 locates his life in the Son who loved him and gave himself."
      formalParameterTag := "justification.life.union_with_christ"
      isContested := false },
    { readingId := "R.PAUL.GAL.3.1-14.GENTILE_BLESSING"
      sourceId := "SRC.NT.PAUL.GAL.3.1-14"
      label := "Redemption from the curse opens the Abrahamic blessing to the nations"
      originalBasis :=
        "The experience of receiving the Spirit in v. 2 reappears as the second purpose in v. 14. The first purpose names the gentiles as recipients of Abraham's blessing."
      formalParameterTag := "covenant.abraham.spirit_for_nations"
      isContested := false },
    { readingId := "R.PAUL.GAL.4.4-7.ADOPTION_AND_HEIRSHIP"
      sourceId := "SRC.NT.PAUL.GAL.4.4-7"
      label := "God's action confers an heir's standing and a filial voice"
      originalBasis :=
        "The sending of the Son in v. 4 is matched by the sending of the Son's Spirit in v. 6. The cry to the Father expresses the status that v. 7 calls an inheritance."
      formalParameterTag := "covenant.adoption.heirship"
      isContested := false },
    { readingId := "R.PAUL.GAL.5.1-25.FREEDOM_IN_SERVICE"
      sourceId := "SRC.NT.PAUL.GAL.5.1-25"
      label := "Freedom takes social form in voluntary mutual service"
      originalBasis :=
        "The cry of freedom in v. 1 leads to the service imperative in v. 13. Love and self-control in the fruit list of vv. 22-23 illustrate how a community keeps in step."
      formalParameterTag := "ethics.freedom.reciprocal_service"
      isContested := false },
    { readingId := "R.PAUL.GAL.6.1-10.CARE_AND_RESPONSIBILITY"
      sourceId := "SRC.NT.PAUL.GAL.6.1-10"
      label := "Restoration combines mutual help with personal responsibility"
      originalBasis :=
        "Gentleness and self-watchfulness qualify the act of restoration in v. 1. The change from one another in v. 2 to each in v. 5 lets reciprocal care coexist with scrutiny of one's own work."
      formalParameterTag := "accountability.restoration.shared_burdens"
      isContested := false },
    { readingId := "R.PAUL.EPH.2.1-22.GIFT_GROUNDED_STANDING"
      sourceId := "SRC.NT.PAUL.EPH.2.1-22"
      label := "The gift is the whole saving event and precedes good performance"
      originalBasis :=
        "The neuter τοῦτο can sum up salvation by grace through faith. Verses 9-10 exclude works as its source and then identify prepared good works as the path for those already created in Christ."
      formalParameterTag := "justification.gift.whole_event"
      isContested := true },
    { readingId := "R.PAUL.EPH.2.1-22.FAITH_AS_GIFT"
      sourceId := "SRC.NT.PAUL.EPH.2.1-22"
      label := "The gift includes the very act of trusting"
      originalBasis :=
        "On a narrower construal τοῦτο singles out believing as a conceptual act despite the gender of πίστις. God's provision of faith then grounds the standing from which the good works of v. 10 follow."
      formalParameterTag := "justification.gift.faith_specifically"
      isContested := true },
    { readingId := "R.PAUL.EPH.2.1-22.SHARED_CITIZENSHIP"
      sourceId := "SRC.NT.PAUL.EPH.2.1-22"
      label := "Grace extends to a common citizenship across a former boundary"
      originalBasis :=
        "The address to those once far away in vv. 11-13 culminates in the second-person declaration of v. 19. Shared access in one Spirit in v. 18 explains how they now belong together."
      formalParameterTag := "community.reconciliation.fellow_citizens"
      isContested := false },
    { readingId := "R.PAUL.EPH.3.14-21.CORPORATE_COMPREHENSION"
      sourceId := "SRC.NT.PAUL.EPH.3.14-21"
      label := "Knowledge of Christ's love is shared and remains inexhaustible"
      originalBasis :=
        "The petition asks for real knowledge in the company of all the saints while describing its object as exceeding knowledge. The preceding request for strength locates its possibility in the Spirit."
      formalParameterTag := "knowledge.love.common_participation"
      isContested := false },
    { readingId := "R.PAUL.EPH.4.1-14.EQUIPPED_COMMUNITY"
      sourceId := "SRC.NT.PAUL.EPH.4.1-14"
      label := "Equipped saints carry out the work of ministry"
      originalBasis :=
        "Read in sequence, the first purpose phrase in v. 12 equips the saints for the service named in the next. The goal of common maturity in v. 13 suits a ministry shared by the body."
      formalParameterTag := "leadership.equipping.common_ministry"
      isContested := true },
    { readingId := "R.PAUL.EPH.4.1-14.GIFTS_DIRECT_SERVICE"
      sourceId := "SRC.NT.PAUL.EPH.4.1-14"
      label := "The named ministers have several coordinated tasks"
      originalBasis :=
        "The successive prepositional phrases in v. 12 can each depend on the giving in v. 11. This gives the named ministers direct responsibility for equipping, service and building up the body."
      formalParameterTag := "leadership.equipping.coordinated_tasks"
      isContested := true },
    { readingId := "R.PAUL.EPH.5.1-14.BRING_DEEDS_TO_LIGHT"
      sourceId := "SRC.NT.PAUL.EPH.5.1-14"
      label := "Walking in light entails bringing fruitless deeds to light"
      originalBasis :=
        "The call to test what pleases the Lord in v. 10 leads into the two imperatives of v. 11. Goodness, righteousness and truth in v. 9 give the practice its moral criteria."
      formalParameterTag := "ethics.discernment.exposure"
      isContested := false },
    { readingId := "R.PAUL.EPH.6.10-18.STRUCTURAL_POWERS"
      sourceId := "SRC.NT.PAUL.EPH.6.10-18"
      label := "Spiritual opposition can take institutional form"
      originalBasis :=
        "The collective titles for rulers and authorities invite a reading that sees supra-individual patterns of domination expressing the powers. The explicit exclusion of flesh and blood guards against making a human group the enemy."
      formalParameterTag := "ethics.powers.structural_expression"
      isContested := true },
    { readingId := "R.PAUL.EPH.6.10-18.PERSONAL_POWERS"
      sourceId := "SRC.NT.PAUL.EPH.6.10-18"
      label := "The principal opponents are personal spiritual powers"
      originalBasis :=
        "The reference to the devil in v. 11 and the heavenly location in v. 12 support a personal, superhuman referent. Prayer, truth and peace in vv. 14-18 shape the community's response."
      formalParameterTag := "ethics.powers.personal_spirits"
      isContested := true },
    { readingId := "R.PAUL.EPH.6.10-18.HUMAN_SCAPEGOATING"
      sourceId := "SRC.NT.PAUL.EPH.6.10-18"
      label := "Identifying human enemies as proxies for the powers"
      originalBasis :=
        "A proxy reading transfers hostility toward the powers to people believed to serve them. That transfer requires an additional premise and conflicts with the express exclusion of blood and flesh as the opponent."
      formalParameterTag := "ethics.powers.human_proxy_inference"
      isContested := true },
    { readingId := "R.PAUL.PHIL.1.21-24.GAIN_AND_SERVICE"
      sourceId := "SRC.NT.PAUL.PHIL.1.21-24"
      label := "The good of remaining can be measured by another community's need"
      originalBasis :=
        "The paired desires give death its sense as gain through being with Christ. The comparative in v. 24 weighs continued life by the service Paul can still render the Philippians."
      formalParameterTag := "vocation.life.service_to_others"
      isContested := false },
    { readingId := "R.PAUL.PHIL.3.7-21.EMBODIED_HOPE"
      sourceId := "SRC.NT.PAUL.PHIL.3.7-21"
      label := "Heavenly belonging directs hope toward a transformed body"
      originalBasis :=
        "Past advantages counted as loss in vv. 7-8 yield to a new civic allegiance. The Savior expected from heaven in v. 20 acts upon the believers' body in v. 21."
      formalParameterTag := "resurrection.hope.transformed_body"
      isContested := false },
    { readingId := "R.PAUL.PHIL.4.4-9.PRACTICED_ATTENTION"
      sourceId := "SRC.NT.PAUL.PHIL.4.4-9"
      label := "Prayer, considered attention and repeated action belong together"
      originalBasis :=
        "Petitions with thanksgiving in v. 6 precede the promise that peace will guard hearts and thoughts. The two concluding imperatives direct thought toward worthy things and action toward what was learned."
      formalParameterTag := "formation.attention.practice"
      isContested := false },
    { readingId := "R.PAUL.COL.2.6-15.CANCELED_INDEBTEDNESS"
      sourceId := "SRC.NT.PAUL.COL.2.6-15"
      label := "The cross removes an adverse bond and publicly defeats hostile powers"
      originalBasis :=
        "The erasure of the document develops the forgiveness of trespasses in v. 13. Its removal and the public display in v. 15 give juridical and political images for the same saving action."
      formalParameterTag := "redemption.cross.canceled_debt"
      isContested := false },
    { readingId := "R.PAUL.COL.3.1-17.MUTUAL_FORMATION"
      sourceId := "SRC.NT.PAUL.COL.3.1-17"
      label := "The virtues of the new self shape how the whole community teaches"
      originalBasis :=
        "The clothing command in v. 12 and mutual forgiveness in v. 13 frame the teaching and admonition of v. 16. The reciprocal object distributes responsibility through the gathering."
      formalParameterTag := "formation.community.reciprocal_instruction"
      isContested := false },
    { readingId := "R.PAUL.1THESS.4.13-18.NO_PRECEDENCE"
      sourceId := "SRC.NT.PAUL.1THESS.4.13-18"
      label := "The living have no priority over the dead at the coming"
      originalBasis :=
        "The dead rise first and those still alive are gathered together with them. Verse 18 gives that sequence a pastoral use in mutual consolation."
      formalParameterTag := "resurrection.community.reunion"
      isContested := false },
    { readingId := "R.PAUL.1THESS.5.19-22.TESTED_RECEPTION"
      sourceId := "SRC.NT.PAUL.1THESS.5.19-22"
      label := "Prophetic speech receives a hearing and remains subject to testing"
      originalBasis :=
        "The command concerning prophecies gives the immediate occasion for testing everything. The movement from testing to keeping the good and avoiding evil supplies criteria for reception."
      formalParameterTag := "discernment.prophecy.test_and_retain"
      isContested := false },
    { readingId := "R.PAUL.1TIM.3.1-13.ONGOING_FITNESS"
      sourceId := "SRC.NT.PAUL.1TIM.3.1-13"
      label := "Nonviolence and accountability remain conditions of office"
      originalBasis :=
        "The description of an overseer rules out a striker and requires gentleness and outside testimony. Read as continuing qualifications, these criteria make credible evidence of violence relevant to continued service."
      formalParameterTag := "office.accountability.continuing_qualification"
      isContested := true },
    { readingId := "R.PAUL.1TIM.3.1-13.APPOINTMENT_TEST"
      sourceId := "SRC.NT.PAUL.1TIM.3.1-13"
      label := "The lists directly govern appointment and testing of candidates"
      originalBasis :=
        "The aspiration in v. 1 introduces qualifications for an overseer. For deacons, v. 10 expressly orders testing before service. This reading derives procedures for later disciplinary findings from other instructions."
      formalParameterTag := "office.accountability.entry_screening"
      isContested := true },
    { readingId := "R.PAUL.2TIM.3.14-17.PREDICATIVE_INSPIRATION"
      sourceId := "SRC.NT.PAUL.2TIM.3.14-17"
      label := "Every scripture is God-breathed and useful"
      originalBasis :=
        "Supplying a copula makes both adjectives predicates of γραφή. The four uses in v. 16 and the purpose in v. 17 explain the practical force of the second predicate."
      formalParameterTag := "scripture.syntax.paired_predicates"
      isContested := true },
    { readingId := "R.PAUL.2TIM.3.14-17.ATTRIBUTIVE_INSPIRATION"
      sourceId := "SRC.NT.PAUL.2TIM.3.14-17"
      label := "Every God-breathed scripture is also useful"
      originalBasis :=
        "Taking θεόπνευστος attributively and καί adverbially makes usefulness the predicate. The argument then concerns the training supplied by writings Timothy already recognizes as sacred."
      formalParameterTag := "scripture.syntax.attributive_inspiration"
      isContested := true },
    { readingId := "R.PAUL.PHLM.8-21.MANUMISSIVE_APPEAL"
      sourceId := "SRC.NT.PAUL.PHLM.8-21"
      label := "Voluntary manumission as the implied end of the appeal"
      originalBasis :=
        "A brother in the flesh as well as in the Lord is to be received like Paul. Requesting a voluntary good in v. 14 and expecting even more in v. 21 can subvert chattel hierarchy through an appeal for release."
      formalParameterTag := "slavery.kinship.voluntary_manumission"
      isContested := true },
    { readingId := "R.PAUL.PHLM.8-21.KINSHIP_WITHIN_STATUS"
      sourceId := "SRC.NT.PAUL.PHLM.8-21"
      label := "Fraternal reception without a specified legal act"
      originalBasis :=
        "The ὡς construction changes how Philemon is to receive Onesimus. The letter offers to assume a debt and names no act of manumission. This reading leaves civil status open while requiring a brother's welcome."
      formalParameterTag := "slavery.kinship.legal_status_unspecified"
      isContested := true } ]

theorem paulineExtendedSources_valid : sourceIdsValid paulineExtendedSources = true := by decide

theorem paulineExtendedReadings_valid :
    readingsValid paulineExtendedSources paulineExtendedReadings = true := by decide

theorem paulineExtendedSources_count : 42 ≤ paulineExtendedSources.length := by decide

end DDF.Sources
