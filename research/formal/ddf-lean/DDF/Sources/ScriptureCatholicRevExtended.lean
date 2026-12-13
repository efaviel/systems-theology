import DDF.Sources.Schema

/-!
# Hebrews, Catholic Epistles, and Revelation Extended Primary Source Anchors

Standalone, original-language (NA28 Greek) extended primary source registry and
explicit multi-sided interpretive reading bridges for Hebrews, James, 1-2 Peter,
1-3 John, Jude, and Revelation.

All source IDs use the `SRC.NT.CR.*` prefix and all reading IDs use the `R.CR.*`
prefix, remaining completely disjoint from `ScriptureEpistlesRev.lean` and
`ScripturePaulineExtended.lean`.

Coverage spans seven canonical sections:
1. Hebrews: sharing flesh and blood, sympathetic high priesthood, apostasy warnings,
   death and judgment, fatherly discipline, consuming fire, and watchful leaders.
2. James: divine goodness and testing, care for orphans and widows, faith and works,
   stricter judgment for teachers, wisdom from above, and sins of omission.
3. 1 Peter: living hope in trial, costly redemption, freedom not used as a pretext for evil,
   non-retaliatory suffering, gentle reasoned defense, proclamation to imprisoned spirits
   and the dead, and willing, non-domineering eldership.
4. 2 Peter: sharing in the divine nature, eyewitness testimony over devised myths, and
   intermediate custody before judgment.
5. 1 John: sensory witness to the Word of life, atonement for the whole world, love in deed,
   perfected love casting out fear, and eternal life in the Son.
6. 3 John and Jude: Diotrephes seeking preeminence and measured mercy toward doubters.
7. Revelation: faithfulness unto death, knocking at the door, creation by God's will,
   multi-ethnic consolation, victory by blood and testimony, the beast and its mark,
   Babylon's trade in human lives, the Rider on the white horse, and the closing invitation.

Contested passages carry explicit rival `ReadingOption` entries so primary Greek
evidence remains cleanly separated from competing interpretive readings.
-/

namespace DDF.Sources

/-- Extended NA28 Greek Scripture anchors for Hebrews, the Catholic Epistles, and Revelation. -/
def catholicRevExtendedSources : List SourceRecord :=
  [ -- ==========================================================================
    -- 1. Hebrews
    -- ==========================================================================
    { id := "SRC.NT.CR.HEB.2.9-18"
      title := "Hebrews 2:9-18: Incarnational Solidarity, Tasting Death for All, and Aiding the Tested"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Hebrews"
          passage := "Hebrews 2:9-18"
          language := .greek
          originalText :=
            "τὸν δὲ βραχύ τι παρ᾽ ἀγγέλους ἠλαττωμένον βλέπομεν Ἰησοῦν διὰ τὸ πάθημα τοῦ θανάτου δόξῃ καὶ τιμῇ ἐστεφανωμένον, ὅπως χάριτι θεοῦ ὑπὲρ παντὸς γεύσηται θανάτου. ... Ἐπεὶ οὖν τὰ παιδία κεκοινώνηκεν αἵματος καὶ σαρκός, καὶ αὐτὸς παραπλησίως μετέσχεν τῶν αὐτῶν, ἵνα διὰ τοῦ θανάτου καταργήσῃ τὸν τὸ κράτος ἔχοντα τοῦ θανάτου, τοῦτ᾽ ἔστιν τὸν διάβολον, καὶ ἀπαλλάξῃ τούτους, ὅσοι φόβῳ θανάτου διὰ παντὸς τοῦ ζῆν ἔνοχοι ἦσαν δουλείας. ... ὅθεν ὤφειλεν κατὰ πάντα τοῖς ἀδελφοῖς ὁμοιωθῆναι, ἵνα ἐλεήμων γένηται καὶ πιστὸς ἀρχιερεὺς τὰ πρὸς τὸν θεὸν εἰς τὸ ἱλάσκεσθαι τὰς ἁμαρτίας τοῦ λαοῦ. ἐν ᾧ γὰρ πέπονθεν αὐτὸς πειρασθείς, δύναται τοῖς πειραζομένοις βοηθῆσαι."
          transliteration :=
            "ton de brachy ti par' angelous elattomenon blepomen Iesoun dia to pathema tou thanatou doxe kai time estephanomenon, hopos chariti theou hyper pantos geusetai thanatou. ... Epei oun ta paidia kekoinoneken haimatos kai sarkos, kai autos paraplesios meteschen ton auton, hina dia tou thanatou katargese ton to kratos echonta tou thanatou, tout' estin ton diabolon, kai apallaxe toutous, hosoi phobo thanatou dia pantos tou zen enochoi esan douleias. ... hothen opheilen kata panta tois adelphois homoiothenai, hina eleemon genetai kai pistos archiereus ta pros ton theon eis to hilaskesthai tas hamartias tou laou. en ho gar peponthen autos peirastheis, dynatai tois peirazomenois boethesai."
          keyTerms :=
            [ { headword := "γεύομαι θανάτου"
                transliteration := "geuomai thanatou"
                morphology := "aor. mid. subj. 3rd sg. (γεύσηται) + masc. sg. gen."
                glossRange := ["taste death", "experience death fully", "undergo mortal death"] },
              { headword := "καταργέω"
                transliteration := "katargeo"
                morphology := "aor. act. subj. 3rd sg. (καταργήσῃ)"
                glossRange := ["render powerless", "nullify", "break the dominion of"] },
              { headword := "ἀπαλλάσσω"
                transliteration := "apallasso"
                morphology := "aor. act. subj. 3rd sg. (ἀπαλλάξῃ)"
                glossRange := ["deliver", "release", "set free from bondage"] },
              { headword := "πειράζω / βοηθέω"
                transliteration := "peirazo / boetheo"
                morphology := "aor. pass. ptcp. (πειρασθείς) and aor. act. inf. (βοηθῆσαι)"
                glossRange := ["having been tested through suffering", "run to the aid of those being tested"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / P46 (c. 200 CE) / Codex Sinaiticus (01) / Codex Vaticanus (03) / Codex Alexandrinus (02)"
                variantNote := "In v. 9, NA28 prints χάριτι θεοῦ ('by the grace of God', attested by P46, 01, 02, 03, 04, 06), while a famous minority variant χωρὶς θεοῦ ('apart from God') appears in 0243, 1739*, Origen, Ambrose, and the Syriac Peshitta."
                stability := "High stability in vv. 14-18; major christological variant in v. 9" },
              { editionOrManuscript := "P13 (P.Oxy. 657, 3rd c.) / Codex Ephraemi (04) / Codex Claromontanus (06)"
                variantNote := "P13 begins at Heb 2:14 and corroborates αἵματος καὶ σαρκός (blood before flesh, reverse of common idiom) and the liberation clause in vv. 14-18."
                stability := "Strong early papyrus and uncial support" } ]
          genre := "Homiletic christological exposition grounded in Psalm 8"
          addresseeScope := "Jewish-Christian believers confronting mortality, shame, and temptation to drift from confession" } },
    { id := "SRC.NT.CR.HEB.4.12-16"
      title := "Hebrews 4:12-16: Penetrating Word of God and Sympathetic High Priest"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Hebrews"
          passage := "Hebrews 4:12-16"
          language := .greek
          originalText :=
            "Ζῶν γὰρ ὁ λόγος τοῦ θεοῦ καὶ ἐνεργὴς καὶ τομώτερος ὑπὲρ πᾶσαν μάχαιραν δίστομον καὶ διϊκνούμενος ἄχρι μερισμοῦ ψυχῆς καὶ πνεύματος, ἁρμῶν τε καὶ μυελῶν, καὶ κριτικὸς ἐνθυμήσεων καὶ ἐννοιῶν καρδίας· ... οὐ γὰρ ἔχομεν ἀρχιερέα μὴ δυνάμενον συμπαθῆσαι ταῖς ἀσθενείαις ἡμῶν, πεπειρασμένον δὲ κατὰ πάντα καθ᾽ ὁμοιότητα χωρὶς ἁμαρτίας. προσερχώμεθα οὖν μετὰ παρρησίας τῷ θρόνῳ τῆς χάριτος, ἵνα λάβωμεν ἔλεος καὶ χάριν εὕρωμεν εἰς εὔκαιρον βοήθειαν."
          transliteration :=
            "Zon gar ho logos tou theou kai energes kai tomoteros hyper pasan machairan distomon kai diiknoumenos achri merismou psyches kai pneumatos, harmon te kai myelon, kai kritikos enthymeseon kai ennoion kardias; ... ou gar echomen archierea me dynamenon sympathesai tais astheneiais hemon, pepeirasmenon de kata panta kath' homoioteta choris hamartias. proserchometha oun meta parresias to throno tes charitos, hina labomen eleos kai charin heuromen eis eukairon boetheian."
          keyTerms :=
            [ { headword := "κριτικός"
                transliteration := "kritikos"
                morphology := "masc. sg. nom. adj. (NT hapax)"
                glossRange := ["discerning", "able to judge", "scrutinizing"] },
              { headword := "συμπαθέω"
                transliteration := "sympatheo"
                morphology := "aor. act. inf. (συμπαθῆσαι)"
                glossRange := ["sympathize with", "suffer alongside", "share felt solidarity with"] },
              { headword := "χωρὶς ἁμαρτίας"
                transliteration := "choris hamartias"
                morphology := "prep. + fem. sg. gen."
                glossRange := ["without sin", "apart from sin", "without yielding to moral corruption"] },
              { headword := "παρρησία"
                transliteration := "parresia"
                morphology := "fem. sg. gen. (παρρησίας)"
                glossRange := ["boldness", "candid freedom of speech", "unafraid confidence"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / P46 (c. 200 CE) / Codex Sinaiticus (01) / Codex Vaticanus (03) / Codex Alexandrinus (02)"
                variantNote := "Uniformly attested across P46, P13, 01, 02, 03, 04, and 06; minor orthographic variation on ἔλεος (neuter, NA28) vs ἔλεον (masculine) in v. 16."
                stability := "Very high stability" } ]
          genre := "Homiletic transition uniting covenantal accountability with priestly consolation"
          addresseeScope := "Hearers tempted to conceal inward doubt or despair under social pressure" } },
    { id := "SRC.NT.CR.HEB.5.7-9"
      title := "Hebrews 5:7-9: Loud Cries, Tears, and Learning Obedience Through Suffering"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Hebrews"
          passage := "Hebrews 5:7-9"
          language := .greek
          originalText :=
            "ὃς ἐν ταῖς ἡμέραις τῆς σαρκὸς αὐτοῦ δεήσεις τε καὶ ἱκετηρίας πρὸς τὸν δυνάμενον σῴζειν αὐτὸν ἐκ θανάτου μετὰ κραυγῆς ἰσχυρᾶς καὶ δακρύων προσενέγκας καὶ εἰσακουσθεὶς ἀπὸ τῆς εὐλαβείας, καίπερ ὢν υἱός, ἔμαθεν ἀφ᾽ ὧν ἔπαθεν τὴν ὑπακοήν, καὶ τελειωθεὶς ἐγένετο πᾶσιν τοῖς ὑπακούουσιν αὐτῷ αἴτιος σωτηρίας αἰωνίου."
          transliteration :=
            "hos en tais hemerais tes sarkos autou deeseis te kai hiketerias pros ton dynamenon sozein auton ek thanatou meta krauges ischyras kai dakryon prosenengkas kai eisakoustheis apo tes eulabeias, kaiper on hyios, emathen aph' hon epathen ten hypakoen, kai teleiotheis egeneto pasin tois hypakouousin auto aitios soterias aioniou."
          keyTerms :=
            [ { headword := "ἱκετηρία"
                transliteration := "hiketeria"
                morphology := "fem. pl. acc. (ἱκετηρίας, NT hapax)"
                glossRange := ["supplications", "urgent entreaties", "olive-branch appeals for mercy"] },
              { headword := "εὐλάβεια"
                transliteration := "eulabeia"
                morphology := "fem. sg. gen. (εὐλαβείας)"
                glossRange := ["reverent submission", "godly piety", "anxious dread or fear"] },
              { headword := "μανθάνω / πάσχω"
                transliteration := "manthano / pascho"
                morphology := "aor. act. ind. 3rd sg. paronomasia (ἔμαθεν ... ἔπαθεν)"
                glossRange := ["learned through what he suffered", "classical pathei mathos motif"] },
              { headword := "τελειόω"
                transliteration := "teleioo"
                morphology := "aor. pass. ptcp. nom. sg. masc. (τελειωθείς)"
                glossRange := ["made complete", "vocationally consecrated", "brought to appointed goal"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / P46 (c. 200 CE) / Codex Sinaiticus (01) / Codex Vaticanus (03) / Codex Alexandrinus (02)"
                variantNote := "Firmly established across P46, 01, 02, 03, 04, and 06; the preposition ἀπὸ in εἰσακουσθεὶς ἀπὸ τῆς εὐλαβείας carries a genuine semantic ambiguity between causal ('because of his reverence') and separative ('heard and delivered from fear')."
                stability := "Very high textual stability; prepositional semantics debated" } ]
          genre := "High-priestly christological exposition evoking Gethsemane and passion lament"
          addresseeScope := "Suffering congregation learning that real anguish and unanswered rescue from dying do not contradict faithful sonship" } },
    { id := "SRC.NT.CR.HEB.6.4-8"
      title := "Hebrews 6:4-8: Impossibility of Renewing Apostates to Repentance"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Hebrews"
          passage := "Hebrews 6:4-8"
          language := .greek
          originalText :=
            "Ἀδύνατον γὰρ τοὺς ἅπαξ φωτισθέντας, γευσαμένους τε τῆς δωρεᾶς τῆς ἐπουρανίου καὶ μετόχους γενηθέντας πνεύματος ἁγίου καὶ καλὸν γευσαμένους θεοῦ ῥῆμα δυνάμεις τε μέλλοντος αἰῶνος, καὶ παραπεσόντας, πάλιν ἀνακαινίζειν εἰς μετάνοιαν, ἀνασταυροῦντας ἑαυτοῖς τὸν υἱὸν τοῦ θεοῦ καὶ παραδειγματίζοντας. ... ἐκφέρουσα δὲ ἀκάνθας καὶ τριβόλους ἀδόκιμος καὶ κατάρας ἐγγύς, ἧς τὸ τέλος εἰς καῦσιν."
          transliteration :=
            "Adynaton gar tous hapax photisthentas, geusamenous te tes doreas tes epouraniou kai metochous genethentas pneumatos hagiou kai kalon geusamenous theou rhema dynameis te mellontos aionos, kai parapesontas, palin anakainizein eis metanoian, anastaurountas heautois ton hyion tou theou kai paradeigmatizontas. ... ekpherousa de akanthas kai tribolous adokimos kai kataras engys, hes to telos eis kausin."
          keyTerms :=
            [ { headword := "ἀδύνατος"
                transliteration := "adynatos"
                morphology := "neut. sg. nom. (Ἀδύνατον)"
                glossRange := ["impossible", "unable", "beyond capacity"] },
              { headword := "παραπίπτω"
                transliteration := "parapipto"
                morphology := "aor. act. ptcp. acc. pl. masc. (παραπεσόντας, NT hapax)"
                glossRange := ["fall away", "commit apostasy", "repudiate allegiance"] },
              { headword := "ἀνακαινίζω"
                transliteration := "anakainizo"
                morphology := "pres. act. inf. (ἀνακαινίζειν, NT hapax)"
                glossRange := ["renew again", "restore anew"] },
              { headword := "ἀνασταυρόω"
                transliteration := "anastauroo"
                morphology := "pres. act. ptcp. acc. pl. masc. (ἀνασταυροῦντας, NT hapax)"
                glossRange := ["crucify again", "hold up on a cross anew"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / P46 (c. 200 CE) / Codex Sinaiticus (01) / Codex Vaticanus (03) / Codex Alexandrinus (02)"
                variantNote := "Uniformly attested across P46, 01, 02, 03, 04, and 06; present participles ἀνασταυροῦντας and παραδειγματίζοντας may carry temporal ('while they continue crucifying') or causal force."
                stability := "Very high textual stability; major soteriological crux" } ]
          genre := "Homiletic covenant-warning pericope with agricultural parable"
          addresseeScope := "Community warned against deliberate public renunciation of Christ, followed immediately by assurance in Heb 6:9" } },
    { id := "SRC.NT.CR.HEB.7.23-28"
      title := "Hebrews 7:23-28: Unchanging Priesthood Able to Save Completely"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Hebrews"
          passage := "Hebrews 7:23-28"
          language := .greek
          originalText :=
            "ὁ δὲ διὰ τὸ μένειν αὐτὸν εἰς τὸν αἰῶνα ἀπαράβατον ἔχει τὴν ἱερωσύνην· ὅθεν καὶ σῴζειν εἰς τὸ παντελὲς δύναται τοὺς προσερχομένους δι᾽ αὐτοῦ τῷ θεῷ, πάντοτε ζῶν εἰς τὸ ἐντυγχάνειν ὑπὲρ αὐτῶν. ... τοῦτο γὰρ ἐποίησεν ἐφάπαξ ἑαυτὸν ἀνενέγκας."
          transliteration :=
            "ho de dia to menein auton eis ton aiona aparabaton echei ten hierosynen; hothen kai sozein eis to panteles dynatai tous proserchomenous di' autou to theo, pantote zon eis to entynchanein hyper auton. ... touto gar epoiesen ephapax heauton anenengkas."
          keyTerms :=
            [ { headword := "ἀπαράβατος"
                transliteration := "aparabatos"
                morphology := "fem. sg. acc. adj. (ἀπαράβατον, NT hapax)"
                glossRange := ["permanent", "non-transferable", "inviolable and enduring"] },
              { headword := "εἰς τὸ παντελές"
                transliteration := "eis to panteles"
                morphology := "prep. + neut. sg. acc. adj."
                glossRange := ["completely", "utterly", "for all time", "to the very end"] },
              { headword := "ἐντυγχάνω"
                transliteration := "entynchano"
                morphology := "pres. act. inf. (ἐντυγχάνειν)"
                glossRange := ["intercede", "appeal on behalf of", "advocate"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / P46 (c. 200 CE) / Codex Sinaiticus (01) / Codex Vaticanus (03) / Codex Alexandrinus (02)"
                variantNote := "Uniformly preserved across P46, 01, 02, 03, 06, and 04 (04 extends through Heb 7:26); minor variation in v. 27 on προσενέγκας vs ἀνενέγκας (01, 02, 03, NA28)."
                stability := "Very high stability" } ]
          genre := "Melchizedekian midrashic exposition contrasting mortal and immortal priesthoods"
          addresseeScope := "Jewish-Christian audience assured that Christ's death-conquering life guarantees perpetual mediation" } },
    { id := "SRC.NT.CR.HEB.9.27-28"
      title := "Hebrews 9:27-28: Appointed Once to Die, Then Judgment, and Christ's Once-for-All Offering"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Hebrews"
          passage := "Hebrews 9:27-28"
          language := .greek
          originalText :=
            "καὶ καθ᾽ ὅσον ἀπόκειται τοῖς ἀνθρώποις ἅπαξ ἀποθανεῖν, μετὰ δὲ τοῦτο κρίσις, οὕτως καὶ ὁ Χριστός, ἅπαξ προσενεχθεὶς εἰς τὸ πολλῶν ἀνενεγκεῖν ἁμαρτίας, ἐκ δευτέρου χωρὶς ἁμαρτίας ὀφθήσεται τοῖς αὐτὸν ἀπεκδεχομένοις εἰς σωτηρίαν."
          transliteration :=
            "kai kath' hoson apokeitai tois anthropois hapax apothanein, meta de touto krisis, houtos kai ho Christos, hapax prosenechtheis eis to pollon anenengkein hamartias, ek deuterou choris hamartias ophthesetai tois auton apekdechomenois eis soterian."
          keyTerms :=
            [ { headword := "ἀπόκειμαι"
                transliteration := "apokeimai"
                morphology := "pres. mid. ind. 3rd sg. (ἀπόκειται)"
                glossRange := ["is appointed", "is laid up", "is reserved"] },
              { headword := "ἅπαξ"
                transliteration := "hapax"
                morphology := "numerical adv. (repeated symmetrically in vv. 27 and 28)"
                glossRange := ["once", "once for all", "singularly without repetition"] },
              { headword := "κρίσις"
                transliteration := "krisis"
                morphology := "fem. sg. nom. (anarthrous)"
                glossRange := ["judgment", "judicial evaluation", "verdict"] },
              { headword := "ἀπεκδέχομαι"
                transliteration := "apekdechomai"
                morphology := "pres. mid. ptcp. dat. pl. masc. (ἀπεκδεχομένοις)"
                glossRange := ["eagerly await", "expect earnestly"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / P46 (c. 200 CE) / Codex Sinaiticus (01) / Codex Alexandrinus (02) / Codex Ephraemi (04) / Codex Claromontanus (06)"
                variantNote := "Codex Vaticanus (03) breaks off at Heb 9:14; P46, 01, 02, 04, and 06 solidly establish the comparative καθ᾽ ὅσον ... οὕτως structure and symmetrical ἅπαξ."
                stability := "High stability in P46 and all extant uncials" } ]
          genre := "Homiletic typological comparison of human mortality and Christ's singular atonement"
          addresseeScope := "Hearers tempted to seek repeated sacrificial atonement, contrasting once-for-all sacrifice with annual Levitical offerings" } },
    { id := "SRC.NT.CR.HEB.10.19-25"
      title := "Hebrews 10:19-25: Bold Access, Mutual Care, and Provocation to Love and Good Works"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Hebrews"
          passage := "Hebrews 10:19-25"
          language := .greek
          originalText :=
            "Ἔχοντες οὖν, ἀδελφοί, παρρησίαν εἰς τὴν εἴσοδον τῶν ἁγίων ἐν τῷ αἵματι Ἰησοῦ ... καὶ κατανοῶμεν ἀλλήλους εἰς παροξυσμὸν ἀγάπης καὶ καλῶν ἔργων, μὴ ἐγκαταλείποντες τὴν ἐπισυναγωγὴν ἑαυτῶν, καθὼς ἔθος τισίν, ἀλλὰ παρακαλοῦντες, καὶ τοσούτῳ μᾶλλον ὅσῳ βλέπετε ἐγγίζουσαν τὴν ἡμέραν."
          transliteration :=
            "Echontes oun, adelphoi, parresian eis ten eisodon ton hagion en to haimati Iesou ... kai katanoomen allelous eis paroxysmon agapes kai kalon ergon, me enkataleipontes ten episynagogen heauton, kathos ethos tisin, alla parakalountes, kai tosouto mallon hoso blepete engizousan ten hemeran."
          keyTerms :=
            [ { headword := "κατανοέω"
                transliteration := "katanoeo"
                morphology := "pres. act. subj. 1st pl. hortatory (κατανοῶμεν)"
                glossRange := ["consider carefully", "pay attentive thought to", "watch out for"] },
              { headword := "παροξυσμός"
                transliteration := "paroxysmos"
                morphology := "masc. sg. acc. (παροξυσμόν)"
                glossRange := ["spurring on", "provocation", "stirring up"] },
              { headword := "ἐπισυναγωγή"
                transliteration := "episynagoge"
                morphology := "fem. sg. acc. (ἐπισυναγωγήν)"
                glossRange := ["assembling together", "communal gathering"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / P46 (c. 200 CE) / P13 (3rd c.) / Codex Sinaiticus (01) / Codex Alexandrinus (02) / Codex Claromontanus (06)"
                variantNote := "Vaticanus (03) is lacunose after Heb 9:14; P13 covers vv. 19-22 and Codex Ephraemi (04) covers vv. 19-24, with P46, 01, 02, and 06 confirming all of vv. 19-25."
                stability := "Very high stability" } ]
          genre := "Homiletic paraenesis transitioning from cultic exposition to communal resilience"
          addresseeScope := "Vulnerable house-church assemblies where some members were withdrawing from regular shared gathering" } },
    { id := "SRC.NT.CR.HEB.11.6"
      title := "Hebrews 11:6: Seeking God in Confidence That He Exists and Rewards Seekers"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Hebrews"
          passage := "Hebrews 11:6"
          language := .greek
          originalText :=
            "χωρὶς δὲ πίστεως ἀδύνατον εὐαρεστῆσαι· πιστεῦσαι γὰρ δεῖ τὸν προσερχόμενον τῷ θεῷ ὅτι ἔστιν καὶ τοῖς ἐκζητοῦσιν αὐτὸν μισθαποδότης γίνεται."
          transliteration :=
            "choris de pisteos adynaton euarestesai; pisteusai gar dei ton proserchomenon to theo hoti estin kai tois ekzetousin auton misthapodotes ginetai."
          keyTerms :=
            [ { headword := "εὐαρεστέω"
                transliteration := "euaresteo"
                morphology := "aor. act. inf. (εὐαρεστῆσαι)"
                glossRange := ["please", "be well-pleasing to"] },
              { headword := "ἐκζητέω"
                transliteration := "ekzeteo"
                morphology := "pres. act. ptcp. dat. pl. masc. (ἐκζητοῦσιν)"
                glossRange := ["earnestly seek", "search out diligently"] },
              { headword := "μισθαποδότης"
                transliteration := "misthapodotes"
                morphology := "masc. sg. nom. (NT hapax)"
                glossRange := ["rewarder", "one who faithfully repays or responds"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / P46 (c. 200 CE) / P13 (3rd c.) / Codex Sinaiticus (01) / Codex Alexandrinus (02) / Codex Claromontanus (06)"
                variantNote := "Unanimously attested across P46, P13, 01, 02, and 06 (03 lacunose); minor word-order variant αὐτῷ after προσερχόμενον appears only in scattered late witnesses."
                stability := "Very high stability" } ]
          genre := "Encomium of faith commenting on Enoch's walk with God"
          addresseeScope := "Audience reminded of the trust required to draw near to God, believing that he exists and rewards those who earnestly seek him" } },
    { id := "SRC.NT.CR.HEB.12.1-11"
      title := "Hebrews 12:1-11: Endurance, Looking to Jesus, and Formative Discipline Yielding Righteous Peace"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Hebrews"
          passage := "Hebrews 12:1-11"
          language := .greek
          originalText :=
            "ἀφορῶντες εἰς τὸν τῆς πίστεως ἀρχηγὸν καὶ τελειωτὴν Ἰησοῦν, ὃς ἀντὶ τῆς προκειμένης αὐτῷ χαρᾶς ὑπέμεινεν σταυρὸν αἰσχύνης καταφρονήσας ἐν δεξιᾷ τε τοῦ θρόνου τοῦ θεοῦ κεκάθικεν. ... εἰς παιδείαν ὑπομένετε· ὡς υἱοῖς ὑμῖν προσφέρεται ὁ θεός· ... πᾶσα δὲ παιδεία πρὸς μὲν τὸ παρὸν οὐ δοκεῖ χαρᾶς εἶναι ἀλλὰ λύπης, ὕστερον δὲ καρπὸν εἰρηνικὸν τοῖς δι᾽ αὐτῆς γεγυμνασμένοις ἀποδίδωσιν δικαιοσύνης."
          transliteration :=
            "aphorontes eis ton tes pisteos archegon kai teleioten Iesoun, hos anti tes prokeimenes auto charas hypemeinen stauron aischynes kataphronesas en dexia te tou thronou tou theou kekathiken. ... eis paideian hypomenete; hos hyiois hymin prospheretai ho theos; ... pasa de paideia pros men to paron ou dokei charas einai alla lypes, hysteron de karpon eirenikon tois di' autes gegymnasmenois apodidosin dikaiosynes."
          keyTerms :=
            [ { headword := "ἀρχηγός / τελειωτής"
                transliteration := "archegos / teleiotes"
                morphology := "masc. sg. acc. paired titles (τελειωτής is NT hapax)"
                glossRange := ["pioneer and perfecter", "founder and completer"] },
              { headword := "παιδεία"
                transliteration := "paideia"
                morphology := "fem. sg. acc. and nom."
                glossRange := ["formative upbringing", "child-training", "pedagogical discipline"] },
              { headword := "γυμνάζω"
                transliteration := "gymnazo"
                morphology := "perf. pass. ptcp. dat. pl. masc. (γεγυμνασμένοις)"
                glossRange := ["trained", "exercised through arduous practice"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / P46 (c. 200 CE) / P13 (3rd c.) / Codex Sinaiticus (01) / Codex Alexandrinus (02) / Codex Claromontanus (06)"
                variantNote := "In v. 7, NA28 prints εἰς παιδείαν ὑπομένετε ('endure for the sake of discipline', P46^c, P13, 01, 02, 06) rather than conditional εἰ παιδείαν ('if you endure discipline', Majority). P46* skipped 12:6b-7a by homoeoteleuton. A corrector supplied the omission in the margin. Verse 2 reads perfect κεκάθικεν (P46, 01, 02, 06, NA28)."
                stability := "High stability across early papyri and uncials" } ]
          genre := "Athletic and parental-formation paraenesis echoing Proverbs 3:11-12"
          addresseeScope := "Weary believers enduring social hostility without yet shedding blood (v. 4), invited to frame endurance formatively" } },
    { id := "SRC.NT.CR.HEB.12.22-29"
      title := "Hebrews 12:22-29: Heavenly Zion, Unshakeable Kingdom, and God as Consuming Fire"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Hebrews"
          passage := "Hebrews 12:22-29"
          language := .greek
          originalText :=
            "ἀλλὰ προσεληλύθατε Σιὼν ὄρει καὶ πόλει θεοῦ ζῶντος, Ἰερουσαλὴμ ἐπουρανίῳ ... Ἔτι ἅπαξ ἐγὼ σείσω οὐ μόνον τὴν γῆν ἀλλὰ καὶ τὸν οὐρανόν. τὸ δὲ Ἔτι ἅπαξ δηλοῖ τῶν σαλευομένων μετάθεσιν ὡς πεποιημένων, ἵνα μείνῃ τὰ μὴ σαλευόμενα. διὸ βασιλείαν ἀσάλευτον παραλαμβάνοντες ἔχωμεν χάριν, δι᾽ ἧς λατρεύωμεν εὐαρέστως τῷ θεῷ μετὰ εὐλαβείας καὶ δέους· καὶ γὰρ ὁ θεὸς ἡμῶν πῦρ καταναλίσκον."
          transliteration :=
            "alla proselelythate Sion orei kai polei theou zontos, Ierousalem epouranio ... Eti hapax ego seiso ou monon ten gen alla kai ton ouranon. to de Eti hapax deloi ton saleuomenon metathesin hos pepoiemenon, hina meine ta me saleuomena. dio basileian asaleuton paralambanontes echomen charin, di' hes latreuomen euarestos to theo meta eulabeias kai deous; kai gar ho theos hemon pyr katanaliskon."
          keyTerms :=
            [ { headword := "μετάθεσις"
                transliteration := "metathesis"
                morphology := "fem. sg. acc. (μετάθεσιν)"
                glossRange := ["removal", "transformation", "change of order"] },
              { headword := "ἀσάλευτος"
                transliteration := "asaleutos"
                morphology := "fem. sg. acc. adj. (ἀσάλευτον)"
                glossRange := ["unshakeable", "immovable", "permanently secure"] },
              { headword := "πῦρ καταναλίσκον"
                transliteration := "pyr katanaliskon"
                morphology := "neut. sg. nom. + pres. act. ptcp. (quoting LXX Deut 4:24; καταναλίσκω is NT hapax)"
                glossRange := ["consuming fire", "devouring holiness", "purifying blaze"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / P46 (c. 200 CE) / Codex Sinaiticus (01) / Codex Alexandrinus (02) / Codex Ephraemi (04) / Codex Claromontanus (06)"
                variantNote := "In v. 28, NA28 prints ἔχωμεν ('let us have') and λατρεύωμεν ('let us worship'). P46 corrects ἔχομεν to ἔχωμεν and writes the aorist subjunctive λατρεύσωμεν. א has the omicron spellings ἔχομεν and λατρεύομεν. NA28 reads εὐλαβείας καὶ δέους where the Byzantine text has αἰδοῦς καὶ εὐλαβείας."
                stability := "The witnesses differ in the spelling of both verbs, the stem of the worship verb, and the nouns in v. 28." } ]
          genre := "Apocalyptic covenantal contrast between Mount Sinai and heavenly Zion"
          addresseeScope := "Worshipping community summoned to reverent fidelity before the final cosmic shaking" } },
    { id := "SRC.NT.CR.HEB.13.1-8"
      title := "Hebrews 13:1-8: Hospitality to Strangers, Solidarity with Prisoners, and Christ Unchanging"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Hebrews"
          passage := "Hebrews 13:1-8"
          language := .greek
          originalText :=
            "Ἡ φιλαδελφία μενέτω. τῆς φιλοξενίας μὴ ἐπιλανθάνεσθε, διὰ ταύτης γὰρ ἔλαθόν τινες ξενίσαντες ἀγγέλους. μιμνῄσκεσθε τῶν δεσμίων ὡς συνδεδεμένοι, τῶν κακουχουμένων ὡς καὶ αὐτοὶ ὄντες ἐν σώματι. ... ἀφιλάργυρος ὁ τρόπος, ἀρκούμενοι τοῖς παροῦσιν· ... Ἰησοῦς Χριστὸς ἐχθὲς καὶ σήμερον ὁ αὐτὸς καὶ εἰς τοὺς αἰῶνας."
          transliteration :=
            "He philadelphia meneto. tes philoxenias me epilanthanesthe, dia tautes gar elathon tines xenisantes angelous. mimneskesthe ton desmion hos syndedemenoi, ton kakouchoumenon hos kai autoi ontes en somati. ... aphilargyros ho tropos, arkoumenoi tois parousin; ... Iesous Christos echthes kai semeron ho autos kai eis tous aionas."
          keyTerms :=
            [ { headword := "φιλοξενία"
                transliteration := "philoxenia"
                morphology := "fem. sg. gen. (φιλοξενίας)"
                glossRange := ["hospitality to strangers", "welcoming the outsider"] },
              { headword := "συνδέω"
                transliteration := "syndeo"
                morphology := "perf. pass. ptcp. nom. pl. masc. (συνδεδεμένοι, NT hapax)"
                glossRange := ["bound together with", "as co-prisoners in solidarity"] },
              { headword := "ἀφιλάργυρος"
                transliteration := "aphilargyros"
                morphology := "masc. sg. nom. adj."
                glossRange := ["free from love of money", "uncorrupted by greed"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / P46 (c. 200 CE) / Codex Sinaiticus (01) / Codex Alexandrinus (02) / Codex Ephraemi (04) / Codex Claromontanus (06)"
                variantNote := "Strongly uniform across P46, 01, 02, 04, and 06 (03 lacunose); v. 8 forms an uncontested christological maxim anchoring the surrounding ethical commands."
                stability := "Very high stability" } ]
          genre := "Concluding epistolary ethical exhortation and confessional maxim"
          addresseeScope := "Christian households practicing tangible care for traveling strangers, prisoners, and mistreated members" } },
    { id := "SRC.NT.CR.HEB.13.17"
      title := "Hebrews 13:17: Heeding Watchful Leaders Who Must Give an Account"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Hebrews"
          passage := "Hebrews 13:17"
          language := .greek
          originalText :=
            "Πείθεσθε τοῖς ἡγουμένοις ὑμῶν καὶ ὑπείκετε, αὐτοὶ γὰρ ἀγρυπνοῦσιν ὑπὲρ τῶν ψυχῶν ὑμῶν ὡς λόγον ἀποδώσοντες, ἵνα μετὰ χαρᾶς τοῦτο ποιῶσιν καὶ μὴ στενάζοντες· ἀλυσιτελὲς γὰρ ὑμῖν τοῦτο."
          transliteration :=
            "Peithesthe tois hegoumenois hymon kai hypeikete, autoi gar agrypnousin hyper ton psychon hymon hos logon apodosontes, hina meta charas touto poiosin kai me stenazontes; alysiteles gar hymin touto."
          keyTerms :=
            [ { headword := "πείθω"
                transliteration := "peitho"
                morphology := "pres. mid./pass. impv. 2nd pl. (Πείθεσθε)"
                glossRange := ["be persuaded by", "trust", "heed", "obey"] },
              { headword := "ὑπείκω"
                transliteration := "hypeiko"
                morphology := "pres. act. impv. 2nd pl. (ὑπείκετε, NT hapax)"
                glossRange := ["yield", "defer", "submit cooperatively"] },
              { headword := "λόγον ἀποδίδωμι"
                transliteration := "logon apodidomi"
                morphology := "masc. sg. acc. + fut. act. ptcp. (λόγον ἀποδώσοντες)"
                glossRange := ["render an account", "give an accounting before God"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / P46 (c. 200 CE) / Codex Sinaiticus (01) / Codex Alexandrinus (02) / Codex Ephraemi (04) / Codex Claromontanus (06)"
                variantNote := "Unanimously attested across P46, 01, 02, 04, and 06 (03 lacunose); note choice of πείθεσθε ('be persuaded/trust') paired with ὑπείκετε ('yield')."
                stability := "Very high stability" } ]
          genre := "Ecclesial governance paraenesis"
          addresseeScope := "Local assembly urged to heed and yield to watchful leaders who keep guard over their souls as those who will give an account" } },

    -- ==========================================================================
    -- 2. James
    -- ==========================================================================
    { id := "SRC.NT.CR.JAS.1.13-17"
      title := "James 1:13-17: God Tempts No One and Gives Every Good Gift Without Shadow of Turning"
      payload := .scripture
        { testament := "New Testament"
          bookName := "James"
          passage := "James 1:13-17"
          language := .greek
          originalText :=
            "Μηδεὶς πειραζόμενος λεγέτω ὅτι ἀπὸ θεοῦ πειράζομαι· ὁ γὰρ θεὸς ἀπείραστός ἐστιν κακῶν, πειράζει δὲ αὐτὸς οὐδένα. ἕκαστος δὲ πειράζεται ὑπὸ τῆς ἰδίας ἐπιθυμίας ἐξελκόμενος καὶ δελεαζόμενος· ... πᾶσα δόσις ἀγαθὴ καὶ πᾶν δώρημα τέλειον ἄνωθέν ἐστιν καταβαῖνον ἀπὸ τοῦ πατρὸς τῶν φώτων, παρ᾽ ᾧ οὐκ ἔνι παραλλαγὴ ἢ τροπῆς ἀποσκίασμα."
          transliteration :=
            "Medeis peirazomenos legeto hoti apo theou peirazomai; ho gar theos apeirastos estin kakon, peirazei de autos oudena. hekastos de peirazetai hypo tes idias epithymias exelkomenos kai deleazomenos; ... pasa dosis agathe kai pan dorema teleion anothen estin katabainon apo tou patros ton photon, par' ho ouk eni parallage e tropes aposkiasma."
          keyTerms :=
            [ { headword := "ἀπείραστος"
                transliteration := "apeirastos"
                morphology := "masc. sg. nom. verbal adj. (NT hapax)"
                glossRange := ["untemptable by evil", "inaccessible to moral corruption", "untried by evil"] },
              { headword := "δελεάζω"
                transliteration := "deleazo"
                morphology := "pres. pass. ptcp. nom. sg. masc. (δελεαζόμενος)"
                glossRange := ["lured by bait", "enticed", "trapped"] },
              { headword := "παραλλαγή / ἀποσκίασμα"
                transliteration := "parallage / aposkiasma"
                morphology := "fem. sg. nom. and neut. sg. nom. astronomical terms (both NT hapax)"
                glossRange := ["variation or shift", "shadow cast by turning"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / Codex Sinaiticus (01) / Codex Vaticanus (03) / Codex Alexandrinus (02) / Codex Ephraemi (04)"
                variantNote := "In v. 17, NA28 prints ἢ τροπῆς ἀποσκίασμα (01^2, 02, 04, Majority) while 01* and 03 read genitive τροπῆς ἀποσκιάσματος; P23 (early 3rd c.) preserves fragments of Jas 1:10-12 and 15-18 supporting the main text."
                stability := "High stability; minor case variant on astronomical phrase in v. 17" } ]
          genre := "Wisdom diatribe and theological principle on divine moral goodness"
          addresseeScope := "Jewish-Christian diaspora assemblies warned not to blame God for moral solicitation or evil desire" } },
    { id := "SRC.NT.CR.JAS.1.26-27"
      title := "James 1:26-27: Bridled Speech and Pure Religion Visiting Orphans and Widows"
      payload := .scripture
        { testament := "New Testament"
          bookName := "James"
          passage := "James 1:26-27"
          language := .greek
          originalText :=
            "Εἴ τις δοκεῖ θρησκὸς εἶναι μὴ χαλιναγωγῶν γλῶσσαν αὐτοῦ ἀλλὰ ἀπατῶν καρδίαν αὐτοῦ, τούτου μάταιος ἡ θρησκεία. θρησκεία καθαρὰ καὶ ἀμίαντος παρὰ τῷ θεῷ καὶ πατρὶ αὕτη ἐστίν, ἐπισκέπτεσθαι ὀρφανοὺς καὶ χήρας ἐν τῇ θλίψει αὐτῶν, ἄσπιλον ἑαυτὸν τηρεῖν ἀπὸ τοῦ κόσμου."
          transliteration :=
            "Ei tis dokei threskos einai me chalinagogon glossan autou alla apaton kardian autou, toutou mataios he threskeia. threskeia kathara kai amiantos para to theo kai patri haute estin, episkeptesthai orphanous kai cheras en te thlipsei auton, aspilon heauton terein apo tou kosmou."
          keyTerms :=
            [ { headword := "θρησκεία"
                transliteration := "threskeia"
                morphology := "fem. sg. nom."
                glossRange := ["religious observance", "cultic devotion", "worship practice"] },
              { headword := "χαλιναγωγέω"
                transliteration := "chalinagogeo"
                morphology := "pres. act. ptcp. nom. sg. masc. (χαλιναγωγῶν)"
                glossRange := ["bridle", "rein in", "exercise disciplined restraint over"] },
              { headword := "ἐπισκέπτομαι"
                transliteration := "episkeptomai"
                morphology := "pres. mid. inf. (ἐπισκέπτεσθαι)"
                glossRange := ["visit attentively", "care for in person", "look after"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / Codex Sinaiticus (01) / Codex Vaticanus (03) / Codex Alexandrinus (02) / Codex Ephraemi (04)"
                variantNote := "Uniform across 01, 02, 03, and 04; NA28 omits ἐν ὑμῖν after εἶναι in v. 26 (present in Majority) and retains article τῷ before θεῷ in v. 27 (01, 02, 03, 04)."
                stability := "Very high stability" } ]
          genre := "Prophetic wisdom criterion testing liturgical sincerity"
          addresseeScope := "Diaspora congregations measured by speech restraint, protection of orphans and widows, and refusal of worldly corruption" } },
    { id := "SRC.NT.CR.JAS.2.14-26"
      title := "James 2:14-26: Faith Without Embodied Works Is Dead and Cannot Save"
      payload := .scripture
        { testament := "New Testament"
          bookName := "James"
          passage := "James 2:14-26"
          language := .greek
          originalText :=
            "Τί τὸ ὄφελος, ἀδελφοί μου, ἐὰν πίστιν λέγῃ τις ἔχειν ἔργα δὲ μὴ ἔχῃ; μὴ δύναται ἡ πίστις σῶσαι αὐτόν; ... οὕτως καὶ ἡ πίστις, ἐὰν μὴ ἔχῃ ἔργα, νεκρά ἐστιν καθ᾽ ἑαυτήν. ... σὺ πιστεύεις ὅτι εἷς ἐστιν ὁ θεός, καλῶς ποιεῖς· καὶ τὰ δαιμόνια πιστεύουσιν καὶ φρίσσουσιν. ... ὁρᾶτε ὅτι ἐξ ἔργων δικαιοῦται ἄνθρωπος καὶ οὐκ ἐκ πίστεως μόνον."
          transliteration :=
            "Ti to ophelos, adelphoi mou, ean pistin lege tis echein erga de me eche? me dynatai he pistis sosai auton? ... houtos kai he pistis, ean me eche erga, nekra estin kath' heauten. ... sy pisteueis hoti heis estin ho theos, kalos poieis; kai ta daimonia pisteuousin kai phrissousin. ... horate hoti ex ergon dikaioutai anthropos kai ouk ek pisteos monon."
          keyTerms :=
            [ { headword := "πίστις"
                transliteration := "pistis"
                morphology := "fem. sg. nom. with anaphoric article (ἡ πίστις, 'that [bare] faith')"
                glossRange := ["faith", "allegiance", "bare intellectual assent"] },
              { headword := "φρίσσω"
                transliteration := "phrisso"
                morphology := "pres. act. ind. 3rd pl. (φρίσσουσιν, NT hapax)"
                glossRange := ["shudder", "bristle in dread"] },
              { headword := "δικαιόω"
                transliteration := "dikaioo"
                morphology := "pres. pass. ind. 3rd sg. (δικαιοῦται)"
                glossRange := ["is justified", "is shown to be righteous", "is vindicated"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / Codex Sinaiticus (01) / Codex Vaticanus (03) / Codex Alexandrinus (02) / Codex Ephraemi (04)"
                variantNote := "In v. 18, NA28 prints χωρὶς τῶν ἔργων ('apart from works', 01, 02, 03, 04*) over Majority ἐκ τῶν ἔργων; in v. 19, NA28 follows 01 and 02 (εἷς ἐστιν ὁ θεός) alongside 03 (εἷς ὁ θεός ἐστιν); v. 24 omits τοίνυν (01, 02, 03, 04)."
                stability := "High textual stability; major interpretive crux when compared with Paul's letters" } ]
          genre := "Diatribe dialogue contesting verbal orthodoxy divorced from mercy"
          addresseeScope := "Assemblies where economic neglect of needy siblings coexisted with orthodox monotheistic slogans" } },
    { id := "SRC.NT.CR.JAS.3.1-18"
      title := "James 3:1-18: Stricter Judgment of Teachers, Image-Bearing Dignity, and Wisdom from Above"
      payload := .scripture
        { testament := "New Testament"
          bookName := "James"
          passage := "James 3:1-18"
          language := .greek
          originalText :=
            "Μὴ πολλοὶ διδάσκαλοι γίνεσθε, ἀδελφοί μου, εἰδότες ὅτι μεῖζον κρίμα λημψόμεθα. ... ἐν αὐτῇ εὐλογοῦμεν τὸν κύριον καὶ πατέρα καὶ ἐν αὐτῇ καταρώμεθα τοὺς ἀνθρώπους τοὺς καθ᾽ ὁμοίωσιν θεοῦ γεγονότας· ... ἡ δὲ ἄνωθεν σοφία πρῶτον μὲν ἁγνή ἐστιν, ἔπειτα εἰρηνική, ἐπιεικής, εὐπειθής, μεστὴ ἐλέους καὶ καρπῶν ἀγαθῶν, ἀδιάκριτος, ἀνυπόκριτος. καρπὸς δὲ δικαιοσύνης ἐν εἰρήνῃ σπείρεται τοῖς ποιοῦσιν εἰρήνην."
          transliteration :=
            "Me polloi didaskaloi ginesthe, adelphoi mou, eidotes hoti meizon krima lempsometha. ... en aute eulogoumen ton kyrion kai patera kai en aute katarometha tous anthropous tous kath' homoiosin theou gegonotas; ... he de anothen sophia proton men hagne estin, epeita eirenike, epieikes, eupeithes, meste eleous kai karpon agathon, adiakritos, anhypokritos. karpos de dikaiosynes en eirene speiretai tois poiousin eirenen."
          keyTerms :=
            [ { headword := "μεῖζον κρίμα"
                transliteration := "meizon krima"
                morphology := "neut. sg. acc. comparative adj. + noun"
                glossRange := ["stricter judgment", "greater condemnation", "heavier sentence"] },
              { headword := "καθ᾽ ὁμοίωσιν θεοῦ"
                transliteration := "kath' homoiosin theou"
                morphology := "prep. + fem. sg. acc. echoing LXX Gen 1:26"
                glossRange := ["according to the likeness of God", "bearing enduring divine image"] },
              { headword := "εὐπειθής"
                transliteration := "eupeithes"
                morphology := "fem. sg. nom. adj. (NT hapax)"
                glossRange := ["open to reason", "willing to yield to evidence", "compliant to truth"] },
              { headword := "ἀνυπόκριτος"
                transliteration := "anhypokritos"
                morphology := "fem. sg. nom. adj."
                glossRange := ["without hypocrisy", "sincere", "unfeigned"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / P100 (3rd-4th c.) / Codex Sinaiticus (01) / Codex Vaticanus (03) / Codex Alexandrinus (02) / Codex Ephraemi (04)"
                variantNote := "In v. 9, NA28 prints τὸν κύριον καὶ πατέρα (01, 02, 03, 04) over Majority τὸν θεὸν καὶ πατέρα; P100 (P.Oxy. 4449) attests vv. 13-18 closely matching the Alexandrian text."
                stability := "High stability with early papyrus P100 support for vv. 13-18" } ]
          genre := "Wisdom paraenesis on speech ethics, teaching office, and rival wisdoms"
          addresseeScope := "Diaspora teachers and rival factions warned that harsh ambition contradicts heavenly wisdom" } },
    { id := "SRC.NT.CR.JAS.4.13-17"
      title := "James 4:13-17: Boasting About Tomorrow, Human Frailty, and Sins of Omission"
      payload := .scripture
        { testament := "New Testament"
          bookName := "James"
          passage := "James 4:13-17"
          language := .greek
          originalText :=
            "οἵτινες οὐκ ἐπίστασθε τὸ τῆς αὔριον ποία ἡ ζωὴ ὑμῶν· ἀτμὶς γάρ ἐστε ἡ πρὸς ὀλίγον φαινομένη, ἔπειτα καὶ ἀφανιζομένη· ἀντὶ τοῦ λέγειν ὑμᾶς· ἐὰν ὁ κύριος θελήσῃ, καὶ ζήσομεν καὶ ποιήσομεν τοῦτο ἢ ἐκεῖνο. ... εἰδότι οὖν καλὸν ποιεῖν καὶ μὴ ποιοῦντι, ἁμαρτία αὐτῷ ἐστιν."
          transliteration :=
            "hoitines ouk epistasthe to tes aurion poia he zoe hymon; atmis gar este he pros oligon phainomene, epeita kai aphanizomene; anti tou legein hymas: ean ho kyrios thelese, kai zesomen kai poiesomen touto e ekeino. ... eidoti oun kalon poiein kai me poiounti, hamartia auto estin."
          keyTerms :=
            [ { headword := "ἀτμίς"
                transliteration := "atmis"
                morphology := "fem. sg. nom."
                glossRange := ["mist", "vapor", "fleeting breath"] },
              { headword := "ἐὰν ὁ κύριος θελήσῃ"
                transliteration := "ean ho kyrios thelese"
                morphology := "third-class conditional clause (aor. act. subj.)"
                glossRange := ["if the Lord wills", "subject to divine providence"] },
              { headword := "καλὸν ποιεῖν"
                transliteration := "kalon poiein"
                morphology := "neut. sg. acc. + pres. act. inf."
                glossRange := ["to do the right or noble thing", "to enact known good"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / P100 (3rd-4th c.) / Codex Sinaiticus (01) / Codex Vaticanus (03) / Codex Alexandrinus (02)"
                variantNote := "Codex Ephraemi (04) breaks off at Jas 4:2; P100, 01, 02, and 03 cover vv. 13-17, with v. 14 showing minor variation between 2nd pl. ἐστε (03, NA28) and 3rd sg. ἐστιν (02, Majority)."
                stability := "High stability in v. 17; minor verb-person variant in v. 14" } ]
          genre := "Prophetic woe against mercantile presumption concluding with a moral maxim"
          addresseeScope := "Prosperous merchants and community members tempted toward presumptuous self-sufficiency and passive omission" } },

    -- ==========================================================================
    -- 3. 1 Peter
    -- ==========================================================================
    { id := "SRC.NT.CR.1PET.1.3-9"
      title := "1 Peter 1:3-9: Living Hope Through Resurrection and Love for the Unseen Christ"
      payload := .scripture
        { testament := "New Testament"
          bookName := "1 Peter"
          passage := "1 Peter 1:3-9"
          language := .greek
          originalText :=
            "Εὐλογητὸς ὁ θεὸς καὶ πατὴρ τοῦ κυρίου ἡμῶν Ἰησοῦ Χριστοῦ, ὁ κατὰ τὸ πολὺ αὐτοῦ ἔλεος ἀναγεννήσας ἡμᾶς εἰς ἐλπίδα ζῶσαν δι᾽ ἀναστάσεως Ἰησοῦ Χριστοῦ ἐκ νεκρῶν ... ἵνα τὸ δοκίμιον ὑμῶν τῆς πίστεως πολυτιμότερον χρυσίου τοῦ ἀπολλυμένου διὰ πυρὸς δὲ δοκιμαζομένου εὑρεθῇ εἰς ἔπαινον καὶ δόξαν καὶ τιμὴν ἐν ἀποκαλύψει Ἰησοῦ Χριστοῦ· ὃν οὐκ ἰδόντες ἀγαπᾶτε, εἰς ὃν ἄρτι μὴ ὁρῶντες πιστεύοντες δὲ ἀγαλλιᾶσθε χαρᾷ ἀνεκλαλήτῳ καὶ δεδοξασμένῃ."
          transliteration :=
            "Eulogetos ho theos kai pater tou kyriou hemon Iesou Christou, ho kata to poly autou eleos anagennesas hemas eis elpida zosan di' anastaseos Iesou Christou ek nekron ... hina to dokimion hymon tes pisteos polytimoteron chrysiou tou apollymenou dia pyros de dokimazomenou heurethe eis epainon kai doxan kai timen en apokalypsei Iesou Christou; hon ouk idontes agapate, eis hon arti me horontes pisteuontes de agalliasthe chara aneklaleto kai dedoxasmene."
          keyTerms :=
            [ { headword := "ἀναγεννάω"
                transliteration := "anagennao"
                morphology := "aor. act. ptcp. nom. sg. masc. (ἀναγεννήσας)"
                glossRange := ["give new birth", "beget anew", "regenerate"] },
              { headword := "δοκίμιον"
                transliteration := "dokimion"
                morphology := "neut. sg. nom."
                glossRange := ["genuineness", "tested quality", "proven reliability"] },
              { headword := "ἀνεκλάλητος"
                transliteration := "aneklaletos"
                morphology := "fem. sg. dat. adj. (ἀνεκλαλήτῳ, NT hapax)"
                glossRange := ["inexpressible", "beyond words", "unspeakable"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / P72 (3rd-4th c.) / Codex Sinaiticus (01) / Codex Vaticanus (03) / Codex Alexandrinus (02) / Codex Ephraemi (04)"
                variantNote := "In v. 8, NA28 prints ἰδόντες ('having [not] seen', P72, 01, 02, 03*, 04) over Majority εἰδότες ('having [not] known'); v. 3 and v. 7 are remarkably stable across all Alexandrian witnesses."
                stability := "Very high stability" } ]
          genre := "Epistolary berakah (blessing) framing suffering and unseen devotion"
          addresseeScope := "Gentile and Jewish believers scattered across northern Asia Minor who had never seen the earthly Jesus" } },
    { id := "SRC.NT.CR.1PET.1.18-21"
      title := "1 Peter 1:18-21: Ransomed by Precious Blood Foreknown Before Creation"
      payload := .scripture
        { testament := "New Testament"
          bookName := "1 Peter"
          passage := "1 Peter 1:18-21"
          language := .greek
          originalText :=
            "εἰδότες ὅτι οὐ φθαρτοῖς, ἀργυρίῳ ἢ χρυσίῳ, ἐλυτρώθητε ἐκ τῆς ματαίας ὑμῶν ἀναστροφῆς πατροπαραδότου ἀλλὰ τιμίῳ αἵματι ὡς ἀμνοῦ ἀμώμου καὶ ἀσπίλου Χριστοῦ, προεγνωσμένου μὲν πρὸ καταβολῆς κόσμου, φανερωθέντος δὲ ἐπ᾽ ἐσχάτου τῶν χρόνων δι᾽ ὑμᾶς."
          transliteration :=
            "eidotes hoti ou phthartois, argyrio e chrysio, elytrothete ek tes mataias hymon anastrophes patroparadotou alla timio haimati hos amnou amomou kai aspilou Christou, proegnosmenou men pro kataboles kosmou, phanerothentos de ep' eschatou ton chronon di' hymas."
          keyTerms :=
            [ { headword := "λυτρόομαι"
                transliteration := "lytroomai"
                morphology := "aor. pass. ind. 2nd pl. (ἐλυτρώθητε)"
                glossRange := ["be ransomed", "be liberated by payment of redemption price"] },
              { headword := "πατροπαράδοτος"
                transliteration := "patroparadotos"
                morphology := "fem. sg. gen. adj. (πατροπαραδότου, NT hapax)"
                glossRange := ["handed down from ancestors", "inherited by tradition"] },
              { headword := "προγινώσκω"
                transliteration := "proginosko"
                morphology := "perf. pass. ptcp. gen. sg. masc. (προεγνωσμένου)"
                glossRange := ["foreknown", "chosen beforehand", "purposed in advance"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / P72 (3rd-4th c.) / Codex Sinaiticus (01) / Codex Vaticanus (03) / Codex Alexandrinus (02) / Codex Ephraemi (04)"
                variantNote := "In v. 20, singular ἐπ᾽ ἐσχάτου τῶν χρόνων (P72, 01, 02, 03, 04, NA28) is superior to plural ἐπ᾽ ἐσχάτων (Majority); the Passover-lamb redemption phrasing in v. 19 is unanimous."
                stability := "Very high stability" } ]
          genre := "Epistolary holiness exhortation grounded in exodus-redemption typology"
          addresseeScope := "Asia Minor converts called out of inherited futile cultural patterns into reverent life" } },
    { id := "SRC.NT.CR.1PET.2.9-17"
      title := "1 Peter 2:9-17: Royal Priesthood, Freedom Not Used as a Pretext for Evil, and Honor for All"
      payload := .scripture
        { testament := "New Testament"
          bookName := "1 Peter"
          passage := "1 Peter 2:9-17"
          language := .greek
          originalText :=
            "ὑμεῖς δὲ γένος ἐκλεκτόν, βασίλειον ἱεράτευμα, ἔθνος ἅγιον, λαὸς εἰς περιποίησιν, ὅπως τὰς ἀρετὰς ἐξαγγείλητε τοῦ ἐκ σκότους ὑμᾶς καλέσαντος εἰς τὸ θαυμαστὸν αὐτοῦ φῶς· ... ὡς ἐλεύθεροι καὶ μὴ ὡς ἐπικάλυμμα ἔχοντες τῆς κακίας τὴν ἐλευθερίαν ἀλλ᾽ ὡς θεοῦ δοῦλοι. πάντας τιμήσατε, τὴν ἀδελφότητα ἀγαπᾶτε, τὸν θεὸν φοβεῖσθε, τὸν βασιλέα τιμᾶτε."
          transliteration :=
            "hymeis de genos eklekton, basileion hierateuma, ethnos hagion, laos eis peripoiesin, hopos tas aretas exangeilete tou ek skotous hymas kalesantos eis to thaumaston autou phos; ... hos eleutheroi kai me hos epikalymma echontes tes kakias ten eleutherian all' hos theou douloi. pantas timesate, ten adelphoteta agapate, ton theon phobeisthe, ton basilea timate."
          keyTerms :=
            [ { headword := "βασίλειον ἱεράτευμα"
                transliteration := "basileion hierateuma"
                morphology := "neut. sg. nom. echoing LXX Exod 19:6"
                glossRange := ["royal priesthood", "kingly priestly community"] },
              { headword := "ἐπικάλυμμα"
                transliteration := "epikalymma"
                morphology := "neut. sg. acc. (NT hapax)"
                glossRange := ["cloak", "pretext", "covering to conceal evil"] },
              { headword := "φοβέομαι / τιμάω"
                transliteration := "phobeomai / timao"
                morphology := "paired present imperatives (τὸν θεὸν φοβεῖσθε, τὸν βασιλέα τιμᾶτε)"
                glossRange := ["revere God alone", "render ordinary human honor to the ruler"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / P72 (3rd-4th c.) / Codex Sinaiticus (01) / Codex Vaticanus (03) / Codex Alexandrinus (02) / Codex Ephraemi (04)"
                variantNote := "Firmly uniform across P72, 01, 02, 03, and 04; note the sharp tense shift in v. 17 from aorist πάντας τιμήσατε ('honor all people') to three sustained present imperatives."
                stability := "Very high stability" } ]
          genre := "Covenantal identity charter and civic-ethics household code introduction"
          addresseeScope := "Resident-alien churches under Roman provincial observation, distinguishing reverence owed to God from honor owed to the emperor while forbidding misuse of freedom" } },
    { id := "SRC.NT.CR.1PET.2.21-25"
      title := "1 Peter 2:21-25: Christ's Pattern of Non-Retaliation and Entrusting to the Just Judge"
      payload := .scripture
        { testament := "New Testament"
          bookName := "1 Peter"
          passage := "1 Peter 2:21-25"
          language := .greek
          originalText :=
            "εἰς τοῦτο γὰρ ἐκλήθητε, ὅτι καὶ Χριστὸς ἔπαθεν ὑπὲρ ὑμῶν ὑμῖν ὑπολιμπάνων ὑπογραμμὸν ἵνα ἐπακολουθήσητε τοῖς ἴχνεσιν αὐτοῦ· ὃς ἁμαρτίαν οὐκ ἐποίησεν οὐδὲ εὑρέθη δόλος ἐν τῷ στόματι αὐτοῦ, ὃς λοιδορούμενος οὐκ ἀντελοιδόρει, πάσχων οὐκ ἠπείλει, παρεδίδου δὲ τῷ κρίνοντι δικαίως."
          transliteration :=
            "eis touto gar eklethete, hoti kai Christos epathen hyper hymon hymin hypolimpanon hypogrammon hina epakolouthesete tois ichnesin autou; hos hamartian ouk epoiesen oude heurethe dolos en to stomati autou, hos loidoroumenos ouk anteloidorei, paschon ouk epeilei, paredidou de to krinonti dikaios."
          keyTerms :=
            [ { headword := "ὑπογραμμός"
                transliteration := "hypogrammos"
                morphology := "masc. sg. acc. (ὑπογραμμόν, NT hapax)"
                glossRange := ["writing copy", "pattern to trace over", "example"] },
              { headword := "ἀντιλοιδορέω"
                transliteration := "antiloidoreo"
                morphology := "impf. act. ind. 3rd sg. (ἀντελοιδόρει, NT hapax)"
                glossRange := ["revile in return", "retaliate with verbal abuse"] },
              { headword := "παραδίδωμι"
                transliteration := "paradidomi"
                morphology := "impf. act. ind. 3rd sg. (παρεδίδου)"
                glossRange := ["kept entrusting himself", "handed over his cause"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / P72 (3rd-4th c.) / Codex Vaticanus (03) / Codex Alexandrinus (02)"
                variantNote := "In v. 21, NA28 prints ἔπαθεν ὑπὲρ ὑμῶν ('suffered for you', P72, 02, 03) over ἀπέθανεν ὑπὲρ ἡμῶν ('died for us', 01, 04); vv. 22-23 echo LXX Isaiah 53:9 with high stability across all witnesses."
                stability := "High stability; verb and pronoun variant in v. 21" } ]
          genre := "Christological passion hymn woven into household-ethics exhortation"
          addresseeScope := "Vulnerable household servants and persecuted believers instructed to renounce deceit and retaliatory threats" } },
    { id := "SRC.NT.CR.1PET.3.15-16"
      title := "1 Peter 3:15-16: Reasoned Defense of Hope with Gentleness, Reverence, and Good Conscience"
      payload := .scripture
        { testament := "New Testament"
          bookName := "1 Peter"
          passage := "1 Peter 3:15-16"
          language := .greek
          originalText :=
            "κύριον δὲ τὸν Χριστὸν ἁγιάσατε ἐν ταῖς καρδίαις ὑμῶν, ἕτοιμοι ἀεὶ πρὸς ἀπολογίαν παντὶ τῷ αἰτοῦντι ὑμᾶς λόγον περὶ τῆς ἐν ὑμῖν ἐλπίδος, ἀλλὰ μετὰ πραΰτητος καὶ φόβου, συνείδησιν ἔχοντες ἀγαθήν."
          transliteration :=
            "kyrion de ton Christon hagiasate en tais kardiais hymon, hetoimoi aei pros apologian panti to aitounti hymas logon peri tes en hymin elpidos, alla meta prautetos kai phobou, syneidesin echontes agathen."
          keyTerms :=
            [ { headword := "ἀπολογία"
                transliteration := "apologia"
                morphology := "fem. sg. acc. (ἀπολογίαν)"
                glossRange := ["reasoned defense", "rational reply", "account before questioners"] },
              { headword := "πραΰτης"
                transliteration := "prautes"
                morphology := "fem. sg. gen. (πραΰτητος)"
                glossRange := ["gentleness", "humility", "meekness"] },
              { headword := "συνείδησις ἀγαθή"
                transliteration := "syneidesis agathe"
                morphology := "fem. sg. acc. phrase"
                glossRange := ["clear conscience", "uncompromised moral integrity"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / P72 (3rd-4th c.) / Codex Sinaiticus (01) / Codex Vaticanus (03) / Codex Alexandrinus (02) / Codex Ephraemi (04)"
                variantNote := "Crucial christological reading in v. 15: P72, 01, 02, 03, and 04 unanimously read κύριον δὲ τὸν Χριστόν (NA28), transferring LXX Isaiah 8:13's sanctification of YHWH directly to Christ, whereas Majority manuscripts assimilate to τὸν θεόν."
                stability := "Very high stability in earliest witnesses; Majority assimilation in v. 15" } ]
          genre := "Epistolary instruction on giving a reasoned defense and maintaining good conduct"
          addresseeScope := "Minority Christian communities questioned by suspicious neighbors and civic officials in Asia Minor" } },
    { id := "SRC.NT.CR.1PET.3.18-22"
      title := "1 Peter 3:18-22: Made Alive in Spirit and Proclamation to the Spirits in Prison"
      payload := .scripture
        { testament := "New Testament"
          bookName := "1 Peter"
          passage := "1 Peter 3:18-22"
          language := .greek
          originalText :=
            "ὅτι καὶ Χριστὸς ἅπαξ περὶ ἁμαρτιῶν ἔπαθεν, δίκαιος ὑπὲρ ἀδίκων, ἵνα ὑμᾶς προσαγάγῃ τῷ θεῷ θανατωθεὶς μὲν σαρκὶ ζῳοποιηθεὶς δὲ πνεύματι· ἐν ᾧ καὶ τοῖς ἐν φυλακῇ πνεύμασιν πορευθεὶς ἐκήρυξεν, ἀπειθήσασίν ποτε ὅτε ἀπεξεδέχετο ἡ τοῦ θεοῦ μακροθυμία ἐν ἡμέραις Νῶε κατασκευαζομένης κιβωτοῦ ... ὅς ἐστιν ἐν δεξιᾷ [τοῦ] θεοῦ πορευθεὶς εἰς οὐρανὸν ὑποταγέντων αὐτῷ ἀγγέλων καὶ ἐξουσιῶν καὶ δυνάμεων."
          transliteration :=
            "hoti kai Christos hapax peri hamartion epathen, dikaios hyper adikon, hina hymas prosagage to theo thanatotheis men sarki zoopoietheis de pneumati; en ho kai tois en phylake pneumasin poreutheis ekeryxen, apeithesasin pote hote apexedecheto he tou theou makrothymia en hemerais Noe kataskeuazomenes kibotou ... hos estin en dexia [tou] theou poreutheis eis ouranon hypotagenton auto angelon kai exousion kai dynameon."
          keyTerms :=
            [ { headword := "ζῳοποιέω"
                transliteration := "zoopoieo"
                morphology := "aor. pass. ptcp. nom. sg. masc. (ζῳοποιηθείς)"
                glossRange := ["made alive", "quickened in or by the Spirit"] },
              { headword := "φυλακή"
                transliteration := "phylake"
                morphology := "fem. sg. dat. (φυλακῇ)"
                glossRange := ["prison", "place of custody or confinement", "realm of the detained"] },
              { headword := "κηρύσσω"
                transliteration := "kerysso"
                morphology := "aor. act. ind. 3rd sg. (ἐκήρυξεν)"
                glossRange := ["proclaimed", "heralded publicly", "preached the message"] },
              { headword := "πνεῦμα"
                transliteration := "pneuma"
                morphology := "neut. pl. dat. (πνεύμασιν)"
                glossRange := ["spirits of the departed", "disembodied human spirits", "rebellious angelic spirits"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / P72 (3rd-4th c.) / Codex Sinaiticus (01) / Codex Vaticanus (03) / Codex Alexandrinus (02) / Codex Ephraemi (04)"
                variantNote := "In v. 18, NA28 and B read ἔπαθεν, while P72, א and A read ἀπέθανεν. In the purpose clause P72 and B read ὑμᾶς, A reads ἡμᾶς, and א lacks the object pronoun. In the vivification clause P72 explicitly reads ἐν πνεύματι, while B has the bare dative πνεύματι. In v. 20, NA28 reads ἀπεξεδέχετο."
                stability := "The purpose clause varies in its object. The bare dative in B leaves open whether it denotes sphere or means." } ]
          genre := "Christological kerygmatic confession and baptismal-typological exposition"
          addresseeScope := "Suffering churches assured that Christ's death and resurrection extend sovereign proclamation across mortal and cosmic boundaries" } },
    { id := "SRC.NT.CR.1PET.4.6"
      title := "1 Peter 4:6: The Gospel Proclaimed Even to the Dead"
      payload := .scripture
        { testament := "New Testament"
          bookName := "1 Peter"
          passage := "1 Peter 4:6"
          language := .greek
          originalText :=
            "εἰς τοῦτο γὰρ καὶ νεκροῖς εὐηγγελίσθη ἵνα κριθῶσιν μὲν κατὰ ἀνθρώπους σαρκὶ ζῶσιν δὲ κατὰ θεὸν πνεύματι."
          transliteration :=
            "eis touto gar kai nekrois euengelisthe hina krithosin men kata anthropous sarki zosin de kata theon pneumati."
          keyTerms :=
            [ { headword := "νεκρός"
                transliteration := "nekros"
                morphology := "masc. pl. dat. anarthrous (νεκροῖς)"
                glossRange := ["to the dead", "to those who have died", "to the physically deceased"] },
              { headword := "εὐαγγελίζομαι"
                transliteration := "euangelizomai"
                morphology := "aor. pass. ind. 3rd sg. impersonal (εὐηγγελίσθη)"
                glossRange := ["the gospel was preached", "good news was proclaimed"] },
              { headword := "κρίνω / ζάω"
                transliteration := "krino / zao"
                morphology := "aor. pass. subj. (κριθῶσιν) contrasted via μέν ... δέ with pres. act. subj. (ζῶσιν)"
                glossRange := ["judged in flesh according to human terms", "live in Spirit according to God"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / P72 (3rd-4th c.) / Codex Sinaiticus (01) / Codex Vaticanus (03) / Codex Alexandrinus (02)"
                variantNote := "Codex Ephraemi (04) ends at 1 Pet 4:5; P72, 01, 02, and 03 preserve the wording of v. 6 unanimously without substantive textual variation."
                stability := "Very high textual stability; major postmortem interpretive crux" } ]
          genre := "Epistolary eschatological defense following v. 5's judge of the living and the dead"
          addresseeScope := "Churches wrestling with the fate of deceased persons under the universal judgment of God" } },
    { id := "SRC.NT.CR.1PET.5.1-4"
      title := "1 Peter 5:1-4: Fellow-Elder Shepherding Willingly, Without Greed or Domination"
      payload := .scripture
        { testament := "New Testament"
          bookName := "1 Peter"
          passage := "1 Peter 5:1-4"
          language := .greek
          originalText :=
            "Πρεσβυτέρους οὖν ἐν ὑμῖν παρακαλῶ ὁ συμπρεσβύτερος καὶ μάρτυς τῶν τοῦ Χριστοῦ παθημάτων ... ποιμάνατε τὸ ἐν ὑμῖν ποίμνιον τοῦ θεοῦ [ἐπισκοποῦντες] μὴ ἀναγκαστῶς ἀλλὰ ἑκουσίως κατὰ θεόν, μηδὲ αἰσχροκερδῶς ἀλλὰ προθύμως, μηδ᾽ ὡς κατακυριεύοντες τῶν κλήρων ἀλλὰ τύποι γινόμενοι τοῦ ποιμνίου."
          transliteration :=
            "Presbyterous oun en hymin parakalo ho sympresbyteros kai martys ton tou Christou pathematon ... poimanate to en hymin poimnion tou theou [episkopountes] me anankastos alla hekousios kata theon, mede aischrokerdos alla prothymos, med' hos katakyrieuontes ton kleron alla typoi ginomenoi tou poimniou."
          keyTerms :=
            [ { headword := "συμπρεσβύτερος"
                transliteration := "sympresbyteros"
                morphology := "masc. sg. nom. (NT hapax)"
                glossRange := ["fellow elder", "co-presbyter", "collegiate peer"] },
              { headword := "αἰσχροκερδῶς"
                transliteration := "aischrokerdos"
                morphology := "adv. (NT hapax)"
                glossRange := ["for shameful financial gain", "greedily", "for corrupt profit"] },
              { headword := "κατακυριεύω"
                transliteration := "katakyrieuo"
                morphology := "pres. act. ptcp. nom. pl. masc. (κατακυριεύοντες)"
                glossRange := ["lord it over", "domineer over", "exercise mastery over"] },
              { headword := "τύπος"
                transliteration := "typos"
                morphology := "masc. pl. nom. (τύποι)"
                glossRange := ["examples", "patterns", "imprints to imitate"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / P72 (3rd-4th c.) / Codex Sinaiticus (01) / Codex Vaticanus (03) / Codex Alexandrinus (02)"
                variantNote := "In v. 2, NA28 brackets ἐπισκοποῦντες (present in P72, 01^2, 02, Majority; omitted by 01*, 03) and retains κατὰ θεόν (P72, 01, 02, vs omission in 03); the three ethical antitheses in vv. 2-3 are unanimous."
                stability := "High stability in ethical prohibitions; minor participial bracket in v. 2" } ]
          genre := "Collegiate pastoral charter addressed from a fellow elder"
          addresseeScope := "Elders shepherding congregations across Asia Minor, exhorted to serve willingly and by example rather than for shameful gain or by lording it over those allotted to them" } },

    -- ==========================================================================
    -- 4. 2 Peter
    -- ==========================================================================
    { id := "SRC.NT.CR.2PET.1.3-8"
      title := "2 Peter 1:3-8: Participation in the Divine Nature and Cumulative Virtue Formation"
      payload := .scripture
        { testament := "New Testament"
          bookName := "2 Peter"
          passage := "2 Peter 1:3-8"
          language := .greek
          originalText :=
            "Ὡς πάντα ἡμῖν τῆς θείας δυνάμεως αὐτοῦ τὰ πρὸς ζωὴν καὶ εὐσέβειαν δεδωρημένης ... δι᾽ ὧν τὰ τίμια καὶ μέγιστα ἡμῖν ἐπαγγέλματα δεδώρηται, ἵνα διὰ τούτων γένησθε θείας κοινωνοὶ φύσεως ἀποφυγόντες τῆς ἐν τῷ κόσμῳ ἐν ἐπιθυμίᾳ φθορᾶς. καὶ αὐτὸ τοῦτο δὲ σπουδὴν πᾶσαν παρεισενέγκαντες ἐπιχορηγήσατε ἐν τῇ πίστει ὑμῶν τὴν ἀρετήν, ἐν δὲ τῇ ἀρετῇ τὴν γνῶσιν."
          transliteration :=
            "Hos panta hemin tes theias dynameos autou ta pros zoen kai eusebeian dedoremenes ... di' hon ta timia kai megista hemin epangelmata dedoretai, hina dia touton genesthe theias koinonoi physeos apophygontes tes en to kosmo en epithymia phthoras. kai auto touto de spouden pasan pareisenenkantes epichoregesate en te pistei hymon ten areten, en de te arete ten gnosin."
          keyTerms :=
            [ { headword := "θείας κοινωνοὶ φύσεως"
                transliteration := "theias koinonoi physeos"
                morphology := "gen. fem. sg. + masc. pl. nom. predicate phrase"
                glossRange := ["sharers in the divine nature", "participants in God's incorruptible life"] },
              { headword := "φθορά"
                transliteration := "phthora"
                morphology := "fem. sg. gen. (φθορᾶς)"
                glossRange := ["corruption", "moral and mortal decay"] },
              { headword := "ἐπιχορηγέω"
                transliteration := "epichoregeo"
                morphology := "aor. act. impv. 2nd pl. (ἐπιχορηγήσατε)"
                glossRange := ["supply lavishly", "supplement diligently", "support in sequence"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / P72 (3rd-4th c.) / Codex Sinaiticus (01) / Codex Vaticanus (03) / Codex Alexandrinus (02) / Codex Ephraemi (04)"
                variantNote := "At 1:4, 01 reads τὰ τίμια ἡμῖν καὶ μέγιστα. In 03 and P72 τίμια precedes μέγιστα (P72: τίμια καὶ μέγιστα ἐπαγγέλματα ὑμῖν). The order in 04 and TR is τὰ μέγιστα ἡμῖν καὶ τίμια, and 02 has τὰ μέγιστα καὶ τίμια ὑμῖν."
                stability := "Very high stability" } ]
          genre := "Testamentary epistolary proem with Hellenistic virtue sorites"
          addresseeScope := "Believers urged to supplement their faith with moral excellence, knowledge, and steadfast virtue" } },
    { id := "SRC.NT.CR.2PET.1.16-21"
      title := "2 Peter 1:16-21: Rejection of Clever Myths, Eyewitness Testimony, and Spirit-Borne Prophecy"
      payload := .scripture
        { testament := "New Testament"
          bookName := "2 Peter"
          passage := "2 Peter 1:16-21"
          language := .greek
          originalText :=
            "Οὐ γὰρ σεσοφισμένοις μύθοις ἐξακολουθήσαντες ἐγνωρίσαμεν ὑμῖν τὴν τοῦ κυρίου ἡμῶν Ἰησοῦ Χριστοῦ δύναμιν καὶ παρουσίαν ἀλλ᾽ ἐπόπται γενηθέντες τῆς ἐκείνου μεγαλειότητος. ... τοῦτο πρῶτον γινώσκοντες ὅτι πᾶσα προφητεία γραφῆς ἰδίας ἐπιλύσεως οὐ γίνεται· οὐ γὰρ θελήματι ἀνθρώπου ἠνέχθη προφητεία ποτέ, ἀλλὰ ὑπὸ πνεύματος ἁγίου φερόμενοι ἐλάλησαν ἀπὸ θεοῦ ἄνθρωποι."
          transliteration :=
            "Ou gar sesophismenois mythois exakolouthesantes egnorisamen hymin ten tou kyriou hemon Iesou Christou dynamin kai parousian all' epoptai genethentes tes ekeinou megaleiotetos. ... touto proton ginoskontes hoti pasa propheteia graphes idias epilyseos ou ginetai; ou gar thelemati anthropou enechthe propheteia pote, alla hypo pneumatos hagiou pheromenoi elalesan apo theou anthropoi."
          keyTerms :=
            [ { headword := "σεσοφισμένοι μῦθοι"
                transliteration := "sesophismenoi mythoi"
                morphology := "perf. pass. ptcp. + masc. pl. dat."
                glossRange := ["cleverly devised myths", "fabricated legends", "sophistical tales"] },
              { headword := "ἐπόπτης"
                transliteration := "epoptes"
                morphology := "masc. pl. nom. (ἐπόπται, NT hapax)"
                glossRange := ["eyewitnesses", "direct beholders"] },
              { headword := "ἐπίλυσις"
                transliteration := "epilysis"
                morphology := "fem. sg. gen. (ἐπιλύσεως, NT hapax)"
                glossRange := ["interpretation", "unfolding", "private prophetic origination"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / P72 (3rd-4th c.) / Codex Vaticanus (03) / Codex Sinaiticus (01) / Codex Alexandrinus (02) / Codex Ephraemi (04)"
                variantNote := "In v. 21, NA28 reads ἀπὸ θεοῦ ἄνθρωποι (P72, 03, 1739) over οἱ ἅγιοι θεοῦ ἄνθρωποι (01, 02, 04, Majority); v. 16 and v. 20 are unanimous across all major witnesses."
                stability := "High stability; minor noun-modifier variant in v. 21" } ]
          genre := "Apostolic farewell testament defending expectation of Christ's coming and the divine origin of prophecy"
          addresseeScope := "Churches answering skeptics who dismissed the apostolic proclamation as invented myth" } },
    { id := "SRC.NT.CR.2PET.2.4-9"
      title := "2 Peter 2:4-9: Angels Cast to Tartarus, Rescue of the Godly, and Reserved Judgment"
      payload := .scripture
        { testament := "New Testament"
          bookName := "2 Peter"
          passage := "2 Peter 2:4-9"
          language := .greek
          originalText :=
            "Εἰ γὰρ ὁ θεὸς ἀγγέλων ἁμαρτησάντων οὐκ ἐφείσατο ἀλλὰ σιροῖς ζόφου ταρταρώσας παρέδωκεν εἰς κρίσιν τηρουμένους ... οἶδεν κύριος εὐσεβεῖς ἐκ πειρασμοῦ ῥύεσθαι, ἀδίκους δὲ εἰς ἡμέραν κρίσεως κολαζομένους τηρεῖν."
          transliteration :=
            "Ei gar ho theos angelon hamartesanton ouk epheisato alla sirois zophou tartarosas paredoken eis krisin teroumenous ... oiden kyrios eusebeis ek peirasmou rhyesthai, adikous de eis hemeran kriseos kolazomenous terein."
          keyTerms :=
            [ { headword := "σιρός"
                transliteration := "siros"
                morphology := "masc. pl. dat. (σιροῖς, NT hapax)"
                glossRange := ["pits", "subterranean caverns", "dungeons of gloom"] },
              { headword := "ταρταρόω"
                transliteration := "tartaroo"
                morphology := "aor. act. ptcp. nom. sg. masc. (ταρταρώσας, NT hapax)"
                glossRange := ["cast into Tartarus", "confine in the lowest abyss"] },
              { headword := "κολάζω / τηρέω"
                transliteration := "kolazo / tereo"
                morphology := "pres. pass. ptcp. (κολαζομένους) + pres. act. inf. (τηρεῖν)"
                glossRange := ["keep under punishment", "hold in custody until judgment day"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / P72 (3rd-4th c.) / Codex Sinaiticus (01) / Codex Vaticanus (03) / Codex Alexandrinus (02) / Codex Ephraemi (04)"
                variantNote := "Celebrated variant in v. 4: NA28 prints σιροῖς ('pits/caverns', attested by 01*, 02, 03, 04, and P72 spelling σειροῖς), whereas 01^2 and Majority manuscripts read σειραῖς ('chains', assimilated to Jude 6's δεσμοῖς)."
                stability := "High Alexandrian consensus on σιροῖς; Majority assimilation to chains" } ]
          genre := "Polemical conditional sentence citing Second Temple judgment paradigms"
          addresseeScope := "Believers confronted by exploitative false teachers denying future divine accountability" } },

    -- ==========================================================================
    -- 5. 1 John
    -- ==========================================================================
    { id := "SRC.NT.CR.1JOHN.1.1-9"
      title := "1 John 1:1-9: Sensory Incarnational Witness, God Is Light, and Truthful Confession"
      payload := .scripture
        { testament := "New Testament"
          bookName := "1 John"
          passage := "1 John 1:1-9"
          language := .greek
          originalText :=
            "Ὃ ἦν ἀπ᾽ ἀρχῆς, ὃ ἀκηκόαμεν, ὃ ἑωράκαμεν τοῖς ὀφθαλμοῖς ἡμῶν, ὃ ἐθεασάμεθα καὶ αἱ χεῖρες ἡμῶν ἐψηλάφησαν περὶ τοῦ λόγου τῆς ζωῆς ... ὅτι ὁ θεὸς φῶς ἐστιν καὶ σκοτία ἐν αὐτῷ οὐκ ἔστιν οὐδεμία. ... ἐὰν εἴπωμεν ὅτι ἁμαρτίαν οὐκ ἔχομεν, ἑαυτοὺς πλανῶμεν καὶ ἡ ἀλήθεια οὐκ ἔστιν ἐν ἡμῖν. ἐὰν ὁμολογῶμεν τὰς ἁμαρτίας ἡμῶν, πιστός ἐστιν καὶ δίκαιος, ἵνα ἀφῇ ἡμῖν τὰς ἁμαρτίας καὶ καθαρίσῃ ἡμᾶς ἀπὸ πάσης ἀδικίας."
          transliteration :=
            "Ho en ap' arches, ho akekoamen, ho heorakamen tois ophthalmois hemon, ho etheasametha kai hai cheires hemon epselaphesan peri tou logou tes zoes ... hoti ho theos phos estin kai skotia en auto ouk estin oudemia. ... ean eipomen hoti hamartian ouk echomen, heautous planomen kai he aletheia ouk estin en hemin. ean homologomen tas hamartias hemon, pistos estin kai dikaios, hina aphe hemin tas hamartias kai katharise hemas apo pases adikias."
          keyTerms :=
            [ { headword := "ψηλαφάω"
                transliteration := "pselaphao"
                morphology := "aor. act. ind. 3rd pl. (ἐψηλάφησαν)"
                glossRange := ["touched with hands", "handled palpably", "verified tactilely"] },
              { headword := "φῶς"
                transliteration := "phos"
                morphology := "neut. sg. nom."
                glossRange := ["light", "moral purity", "radiant truthfulness without darkness"] },
              { headword := "ὁμολογέω"
                transliteration := "homologeo"
                morphology := "pres. act. subj. 1st pl. (ὁμολογῶμεν)"
                glossRange := ["confess candidly", "acknowledge openly without evasion"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / Codex Sinaiticus (01) / Codex Vaticanus (03) / Codex Alexandrinus (02) / Codex Ephraemi (04)"
                variantNote := "Uniformly preserved across 01, 02, 03, and 04; only minor pronoun variation appears in v. 4 (ἡμῶν in 01, 03, NA28 vs ὑμῶν in 02, 04, Majority)."
                stability := "Very high stability" } ]
          genre := "Johannine epistolary prologue and antiphonal ethical test"
          addresseeScope := "Johannine churches fractured by docetic secessionists claiming sinless enlightenment" } },
    { id := "SRC.NT.CR.1JOHN.2.2"
      title := "1 John 2:2: Atoning Sacrifice Not Only for Ours but for the Whole World"
      payload := .scripture
        { testament := "New Testament"
          bookName := "1 John"
          passage := "1 John 2:2"
          language := .greek
          originalText :=
            "καὶ αὐτὸς ἱλασμός ἐστιν περὶ τῶν ἁμαρτιῶν ἡμῶν, οὐ περὶ τῶν ἡμετέρων δὲ μόνον ἀλλὰ καὶ περὶ ὅλου τοῦ κόσμου."
          transliteration :=
            "kai autos hilasmos estin peri ton hamartion hemon, ou peri ton hemeteron de monon alla kai peri holou tou kosmou."
          keyTerms :=
            [ { headword := "ἱλασμός"
                transliteration := "hilasmos"
                morphology := "masc. sg. nom. (only here and 1 John 4:10 in NT)"
                glossRange := ["atoning sacrifice", "expiation", "propitiation", "reconciling means"] },
              { headword := "ὅλος ὁ κόσμος"
                transliteration := "holos ho kosmos"
                morphology := "masc. sg. gen. (ὅλου τοῦ κόσμου)"
                glossRange := ["the whole world", "all humanity without exception", "global peoples"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / Codex Sinaiticus (01) / Codex Vaticanus (03) / Codex Alexandrinus (02) / Codex Ephraemi (04)"
                variantNote := "Unanimously attested across 01, 02, 03, 04, and Majority; the contrast οὐ περὶ τῶν ἡμετέρων δὲ μόνον ἀλλὰ καὶ περὶ ὅλου τοῦ κόσμου is textually undisputed."
                stability := "Very high textual stability; major atonement-scope crux" } ]
          genre := "Pastoral assurance grounding forgiveness in Christ's universal advocacy"
          addresseeScope := "Believers reassured against despair after sin while explicitly rejecting sectarian limitation of Christ's atonement" } },
    { id := "SRC.NT.CR.1JOHN.3.16-18"
      title := "1 John 3:16-18: Love Defined by Self-Giving and Tested by Material Solidarity"
      payload := .scripture
        { testament := "New Testament"
          bookName := "1 John"
          passage := "1 John 3:16-18"
          language := .greek
          originalText :=
            "Ἐν τούτῳ ἐγνώκαμεν τὴν ἀγάπην, ὅτι ἐκεῖνος ὑπὲρ ἡμῶν τὴν ψυχὴν αὐτοῦ ἔθηκεν· καὶ ἡμεῖς ὀφείλομεν ὑπὲρ τῶν ἀδελφῶν τὰς ψυχὰς θεῖναι. ὃς δ᾽ ἂν ἔχῃ τὸν βίον τοῦ κόσμου καὶ θεωρῇ τὸν ἀδελφὸν αὐτοῦ χρείαν ἔχοντα καὶ κλείσῃ τὰ σπλάγχνα αὐτοῦ ἀπ᾽ αὐτοῦ, πῶς ἡ ἀγάπη τοῦ θεοῦ μένει ἐν αὐτῷ; Τεκνία, μὴ ἀγαπῶμεν λόγῳ μηδὲ τῇ γλώσσῃ ἀλλὰ ἐν ἔργῳ καὶ ἀληθείᾳ."
          transliteration :=
            "En touto egnokamen ten agapen, hoti ekeinos hyper hemon ten psychen autou etheken; kai hemeis opheilomen hyper ton adelphon tas psychas theinai. hos d' an eche ton bion tou kosmou kai theore ton adelphon autou chreian echonta kai kleise ta splanchna autou ap' autou, pos he agape tou theou menei en auto? Teknia, me agapomen logo mede te glosse alla en ergo kai aletheia."
          keyTerms :=
            [ { headword := "τὴν ψυχὴν τίθημι"
                transliteration := "ten psychen tithemi"
                morphology := "aor. act. ind. (ἔθηκεν) and aor. act. inf. (θεῖναι)"
                glossRange := ["lay down one's life", "give oneself sacrificially"] },
              { headword := "βίος"
                transliteration := "bios"
                morphology := "masc. sg. acc. (τὸν βίον)"
                glossRange := ["livelihood", "material goods", "worldly means of subsistence"] },
              { headword := "σπλάγχνον"
                transliteration := "splanchnon"
                morphology := "neut. pl. acc. (τὰ σπλάγχνα)"
                glossRange := ["compassion", "inward pity", "heart of mercy"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / Codex Sinaiticus (01) / Codex Vaticanus (03) / Codex Alexandrinus (02) / Codex Ephraemi (04)"
                variantNote := "Uniformly attested across 01, 02, 03, and 04; NA28 omits the later clarifying gloss τοῦ θεοῦ after ἀγάπην in v. 16."
                stability := "Very high stability" } ]
          genre := "Johannine christological definition and material ethical test"
          addresseeScope := "Congregations instructed that genuine love is shown in concrete material help rather than in words or speech alone" } },
    { id := "SRC.NT.CR.1JOHN.4.7-21"
      title := "1 John 4:7-21: God Is Love, Incarnate Sending, and Perfect Love Casting Out Fear"
      payload := .scripture
        { testament := "New Testament"
          bookName := "1 John"
          passage := "1 John 4:7-21"
          language := .greek
          originalText :=
            "Ἀγαπητοί, ἀγαπῶμεν ἀλλήλους, ὅτι ἡ ἀγάπη ἐκ τοῦ θεοῦ ἐστιν ... ὁ μὴ ἀγαπῶν οὐκ ἔγνω τὸν θεόν, ὅτι ὁ θεὸς ἀγάπη ἐστίν. ... ἐν τούτῳ ἐστὶν ἡ ἀγάπη, οὐχ ὅτι ἡμεῖς ἠγαπήκαμεν τὸν θεόν, ἀλλ᾽ ὅτι αὐτὸς ἠγάπησεν ἡμᾶς καὶ ἀπέστειλεν τὸν υἱὸν αὐτοῦ ἱλασμὸν περὶ τῶν ἁμαρτιῶν ἡμῶν. ... φόβος οὐκ ἔστιν ἐν τῇ ἀγάπῃ, ἀλλ᾽ ἡ τελεία ἀγάπη ἔξω βάλλει τὸν φόβον, ὅτι ὁ φόβος κόλασιν ἔχει ... ἐάν τις εἴπῃ ὅτι ἀγαπῶ τὸν θεὸν καὶ τὸν ἀδελφὸν αὐτοῦ μισῇ, ψεύστης ἐστίν."
          transliteration :=
            "Agapetoi, agapomen allelous, hoti he agape ek tou theou estin ... ho me agapon ouk egno ton theon, hoti ho theos agape estin. ... en touto estin he agape, ouch hoti hemeis egapekamen ton theon, all' hoti autos egapesen hemas kai apesteilen ton hyion autou hilasmon peri ton hamartion hemon. ... phobos ouk estin en te agape, all' he teleia agape exo ballei ton phobon, hoti ho phobos kolasin echei ... ean tis eipe hoti agapo ton theon kai ton adelphon autou mise, pseustes estin."
          keyTerms :=
            [ { headword := "ὁ θεὸς ἀγάπη ἐστίν"
                transliteration := "ho theos agape estin"
                morphology := "definite subject + anarthrous predicate nom."
                glossRange := ["God is love", "love characterizes God's own nature"] },
              { headword := "τελεία ἀγάπη"
                transliteration := "teleia agape"
                morphology := "fem. sg. nom. adj. + noun"
                glossRange := ["perfected love", "mature completed love"] },
              { headword := "κόλασις"
                transliteration := "kolasis"
                morphology := "fem. sg. acc. (κόλασιν)"
                glossRange := ["punishment", "chastisement", "torment of anticipated penalty"] },
              { headword := "ψεύστης"
                transliteration := "pseustes"
                morphology := "masc. sg. nom."
                glossRange := ["liar", "false speaker"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / P9 (3rd c.) / Codex Sinaiticus (01) / Codex Vaticanus (03) / Codex Alexandrinus (02)"
                variantNote := "Codex Ephraemi (04) is lacunose after 1 John 4:2; P9 (P.Oxy. 402) preserves vv. 11-12 and 14-17; in v. 10, NA28 prefers perfect ἠγαπήκαμεν (03) over aorist ἠγαπήσαμεν (01, 02, Majority)."
                stability := "Very high stability in vv. 8, 18, and 20" } ]
          genre := "Epistolary meditation uniting God's nature as love, the sending of the Son, and the practical test of loving one's brother or sister"
          addresseeScope := "Johannine assemblies replacing fear-driven compliance and fraternal hatred with mature mutual love" } },
    { id := "SRC.NT.CR.1JOHN.5.11-13"
      title := "1 John 5:11-13: Eternal Life Given in the Son and Grounded Assurance"
      payload := .scripture
        { testament := "New Testament"
          bookName := "1 John"
          passage := "1 John 5:11-13"
          language := .greek
          originalText :=
            "καὶ αὕτη ἐστὶν ἡ μαρτυρία, ὅτι ζωὴν αἰώνιον ἔδωκεν ὁ θεὸς ἡμῖν, καὶ αὕτη ἡ ζωὴ ἐν τῷ υἱῷ αὐτοῦ ἐστιν. ὁ ἔχων τὸν υἱὸν ἔχει τὴν ζωήν· ὁ μὴ ἔχων τὸν υἱὸν τοῦ θεοῦ τὴν ζωὴν οὐκ ἔχει. Ταῦτα ἔγραψα ὑμῖν ἵνα εἰδῆτε ὅτι ζωὴν ἔχετε αἰώνιον, τοῖς πιστεύουσιν εἰς τὸ ὄνομα τοῦ υἱοῦ τοῦ θεοῦ."
          transliteration :=
            "kai haute estin he martyria, hoti zoen aionion edoken ho theos hemin, kai haute he zoe en to hyio autou estin. ho echon ton hyion echei ten zoen; ho me echon ton hyion tou theou ten zoen ouk echei. Tauta egrapsa hymin hina eidete hoti zoen echete aionion, tois pisteuousin eis to onoma tou hyiou tou theou."
          keyTerms :=
            [ { headword := "μαρτυρία"
                transliteration := "martyria"
                morphology := "fem. sg. nom."
                glossRange := ["testimony", "authoritative witness"] },
              { headword := "ζωὴ αἰώνιος"
                transliteration := "zoe aionios"
                morphology := "fem. sg. acc. (ζωὴν αἰώνιον)"
                glossRange := ["eternal life", "life of the coming age", "unending relational life"] },
              { headword := "οἶδα"
                transliteration := "oida"
                morphology := "perf. act. subj. 2nd pl. (εἰδῆτε)"
                glossRange := ["know with settled assurance", "be confident"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / Codex Sinaiticus (01) / Codex Vaticanus (03) / Codex Alexandrinus (02)"
                variantNote := "In v. 13, 01, 02, and 03 establish the concise NA28 text (omitting the Majority repetition 'and that you may continue to believe'); in v. 11, NA28 follows 03 word order ἔδωκεν ὁ θεὸς ἡμῖν."
                stability := "High stability in Alexandrian uncials" } ]
          genre := "Epistolary purpose statement summarizing divine testimony and life in Christ"
          addresseeScope := "Shaken believers needing clear assurance of eternal life after community schism" } },

    -- ==========================================================================
    -- 6. 3 John and Jude
    -- ==========================================================================
    { id := "SRC.NT.CR.3JOHN.9-11"
      title := "3 John 9-11: Diotrephes Loving to Be First and Expelling Members from the Church"
      payload := .scripture
        { testament := "New Testament"
          bookName := "3 John"
          passage := "3 John 9-11"
          language := .greek
          originalText :=
            "Ἔγραψά τι τῇ ἐκκλησίᾳ· ἀλλ᾽ ὁ φιλοπρωτεύων αὐτῶν Διοτρέφης οὐκ ἐπιδέχεται ἡμᾶς. διὰ τοῦτο, ἐὰν ἔλθω, ὑπομνήσω αὐτοῦ τὰ ἔργα ἃ ποιεῖ λόγοις πονηροῖς φλυαρῶν ἡμᾶς, καὶ μὴ ἀρκούμενος ἐπὶ τούτοις οὔτε αὐτὸς ἐπιδέχεται τοὺς ἀδελφοὺς καὶ τοὺς βουλομένους κωλύει καὶ ἐκ τῆς ἐκκλησίας ἐκβάλλει. Ἀγαπητέ, μὴ μιμοῦ τὸ κακὸν ἀλλὰ τὸ ἀγαθόν."
          transliteration :=
            "Egrapsa ti te ekklesia; all' ho philoproteuon auton Diotrephes ouk epidechetai hemas. dia touto, ean eltho, hypomneso autou ta erga ha poiei logois ponerois phlyaron hemas, kai me arkoumenos epi toutois oute autos epidechetai tous adelphous kai tous boulomenous kolyei kai ek tes ekklesias ekballei. Agapete, me mimou to kakon alla to agathon."
          keyTerms :=
            [ { headword := "φιλοπρωτεύω"
                transliteration := "philoproteuo"
                morphology := "pres. act. ptcp. nom. sg. masc. (φιλοπρωτεύων, NT hapax)"
                glossRange := ["love to be first", "seek dominant preeminence", "crave top rank"] },
              { headword := "φλυαρέω"
                transliteration := "phlyareo"
                morphology := "pres. act. ptcp. nom. sg. masc. (φλυαρῶν, NT hapax)"
                glossRange := ["spread malicious nonsense", "slander unjustly", "defame"] },
              { headword := "ἐκβάλλω"
                transliteration := "ekballo"
                morphology := "pres. act. ind. 3rd sg. (ἐκβάλλει)"
                glossRange := ["cast out", "expel", "put out of the assembly"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / P74 / Sinaiticus (א) / Alexandrinus (A) / Vaticanus (B) / Ephraemi Rescriptus (C)"
                variantNote := "P74 preserves portions of vv. 6 and 12 and lacks vv. 9-10. In v. 9, א and A read ἔγραψά τι ('I wrote something'), B reads ἔγραψας τι ('you wrote something'), and C omits τι."
                stability := "The reference to writing varies in v. 9. The accusation of slander and expulsion follows in v. 10." } ]
          genre := "Personal apostolic letter confronting local ecclesial power abuse"
          addresseeScope := "Gaius and faithful hospitality providers resisting a domineering local church gatekeeper" } },
    { id := "SRC.NT.CR.JUDE.22-23"
      title := "Jude 22-23: Measured Mercy Toward Doubters and Urgent Rescue from Fire"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Jude"
          passage := "Jude 22-23"
          language := .greek
          originalText :=
            "καὶ οὓς μὲν ἐλεᾶτε διακρινομένους, οὓς δὲ σῴζετε ἐκ πυρὸς ἁρπάζοντες, οὓς δὲ ἐλεᾶτε ἐν φόβῳ μισοῦντες καὶ τὸν ἀπὸ τῆς σαρκὸς ἐσπιλωμένον χιτῶνα."
          transliteration :=
            "kai hous men eleate diakrinomenous, hous de sozete ek pyros harpazontes, hous de eleate en phobo misountes kai ton apo tes sarkos espilomenon chitona."
          keyTerms :=
            [ { headword := "ἐλεάω"
                transliteration := "eleao"
                morphology := "pres. act. impv. 2nd pl. (ἐλεᾶτε)"
                glossRange := ["show mercy to", "treat with compassion"] },
              { headword := "διακρίνομαι"
                transliteration := "diakrinomai"
                morphology := "pres. mid. ptcp. acc. pl. masc. (διακρινομένους)"
                glossRange := ["those who doubt", "those who waver", "those who dispute"] },
              { headword := "ἁρπάζω"
                transliteration := "harpazo"
                morphology := "pres. act. ptcp. nom. pl. masc. (ἁρπάζοντες)"
                glossRange := ["snatching out urgently", "rescuing rapidly"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / Codex Sinaiticus (01) / Codex Alexandrinus (02) / Codex Ephraemi (04)"
                variantNote := "Famous textual crux: NA28 prints the three-clause sequence attested by 01 and 02 (with ἐλέγχετε in 02, 04 vs ἐλεᾶτε in 01), whereas P72, Codex Vaticanus (03), and Clement of Alexandria preserve shorter two-clause forms."
                stability := "Major textual variant between two-clause and three-clause structures" },
              { editionOrManuscript := "P72 (3rd-4th c.) / Codex Vaticanus (03)"
                variantNote := "Vaticanus (03) reads a two-clause form beginning ἐλεᾶτε διακρινομένους and combining rescue from fire with fearing mercy; P72 abbreviates further with ἐκ πυρὸς ἁρπάσατε."
                stability := "Early witnesses diverge on clause count while preserving mercy and rescue" } ]
          genre := "Concluding pastoral directives inside a polemical epistle"
          addresseeScope := "Churches distinguishing bewildered doubters deserving gentleness from entrenched corruptors requiring boundary vigilance" } },

    -- ==========================================================================
    -- 7. Revelation
    -- ==========================================================================
    { id := "SRC.NT.CR.REV.2.8-11"
      title := "Revelation 2:8-11: Faithful Unto Death, Crown of Life, and Immunity from the Second Death"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Revelation"
          passage := "Revelation 2:8-11"
          language := .greek
          originalText :=
            "Τάδε λέγει ὁ πρῶτος καὶ ὁ ἔσχατος, ὃς ἐγένετο νεκρὸς καὶ ἔζησεν· Οἶδά σου τὴν θλῖψιν καὶ τὴν πτωχείαν, ἀλλὰ πλούσιος εἶ ... μηδὲν φοβοῦ ἃ μέλλεις πάσχειν. ... γίνου πιστὸς ἄχρι θανάτου, καὶ δώσω σοι τὸν στέφανον τῆς ζωῆς. ... ὁ νικῶν οὐ μὴ ἀδικηθῇ ἐκ τοῦ θανάτου τοῦ δευτέρου."
          transliteration :=
            "Tade legei ho protos kai ho eschatos, hos egeneto nekros kai ezesen: Oida sou ten thlipsin kai ten ptocheian, alla plousios ei ... meden phobou ha melleis paschein. ... ginou pistos achri thanatou, kai doso soi ton stephanon tes zoes. ... ho nikon ou me adikethe ek tou thanatou tou deuterou."
          keyTerms :=
            [ { headword := "θλῖψις / πτωχεία"
                transliteration := "thlipsis / ptocheia"
                morphology := "fem. sg. acc. paired nouns"
                glossRange := ["affliction and crushing poverty", "economic marginalization"] },
              { headword := "στέφανος τῆς ζωῆς"
                transliteration := "stephanos tes zoes"
                morphology := "masc. sg. acc. + fem. sg. gen."
                glossRange := ["crown of life", "victor's wreath consisting of eternal life"] },
              { headword := "ὁ θάνατος ὁ δεύτερος"
                transliteration := "ho thanatos ho deuteros"
                morphology := "masc. sg. gen. (τοῦ θανάτου τοῦ δευτέρου)"
                glossRange := ["the second death", "final eschatological ruin"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / Codex Alexandrinus (02) / Codex Sinaiticus (01) / Codex Ephraemi (04)"
                variantNote := "Codex Vaticanus (03) lacks Revelation; in v. 9, 01, 02, and 04 omit τὰ ἔργα καὶ (later Majority expansion), sharpening the immediate commendation of Smyrna's affliction and poverty."
                stability := "High stability in primary Revelation uncials" } ]
          genre := "Prophetic imperial-edict-style letter to an afflicted church"
          addresseeScope := "Impoverished believers in Smyrna facing imprisonment and potential martyrdom without any rebuke" } },
    { id := "SRC.NT.CR.REV.3.19-20"
      title := "Revelation 3:19-20: Loving Reproof and Knocking at the Door for Table Fellowship"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Revelation"
          passage := "Revelation 3:19-20"
          language := .greek
          originalText :=
            "ἐγὼ ὅσους ἐὰν φιλῶ ἐλέγχω καὶ παιδεύω· ζήλευε οὖν καὶ μετανόησον. ἰδοὺ ἕστηκα ἐπὶ τὴν θύραν καὶ κρούω· ἐάν τις ἀκούσῃ τῆς φωνῆς μου καὶ ἀνοίξῃ τὴν θύραν, [καὶ] εἰσελεύσομαι πρὸς αὐτὸν καὶ δειπνήσω μετ᾽ αὐτοῦ καὶ αὐτὸς μετ᾽ ἐμοῦ."
          transliteration :=
            "ego hosous ean philo elencho kai paideuo; zeleue oun kai metanoeson. idou hesteka epi ten thyran kai krouo; ean tis akouse tes phones mou kai anoixe ten thyran, [kai] eiseleusomai pros auton kai deipneso met' autou kai autos met' emou."
          keyTerms :=
            [ { headword := "ἐλέγχω / παιδεύω"
                transliteration := "elencho / paideuo"
                morphology := "pres. act. ind. 1st sg. paired verbs"
                glossRange := ["reprove and discipline", "expose truthfully and train"] },
              { headword := "κρούω"
                transliteration := "krouo"
                morphology := "pres. act. ind. 1st sg. (continuous knocking)"
                glossRange := ["keep knocking", "appeal persistently at the door"] },
              { headword := "δειπνέω"
                transliteration := "deipneo"
                morphology := "fut. act. ind. 1st sg. (δειπνήσω)"
                glossRange := ["dine with", "share intimate evening meal fellowship"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / Codex Alexandrinus (02) / Codex Sinaiticus (01) / Codex Ephraemi (04) / Codex 046"
                variantNote := "04 extends through Rev 3:19; NA28 reads present imperative ζήλευε (01, 02, 04) over aorist ζήλωσον (Majority) and brackets apodotic καὶ before εἰσελεύσομαι (present in 01, 02; omitted in 046, Majority)."
                stability := "High stability" } ]
          genre := "Prophetic letter climaxing with Song-of-Songs table-fellowship imagery"
          addresseeScope := "Self-satisfied wealthy church in Laodicea summoned from complacency to voluntary renewed intimacy" } },
    { id := "SRC.NT.CR.REV.4.8-11"
      title := "Revelation 4:8-11: Trisagion and Creation Existing by the Sovereign Will of God"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Revelation"
          passage := "Revelation 4:8-11"
          language := .greek
          originalText :=
            "ἅγιος ἅγιος ἅγιος κύριος ὁ θεὸς ὁ παντοκράτωρ, ὁ ἦν καὶ ὁ ὢν καὶ ὁ ἐρχόμενος. ... Ἄξιος εἶ, ὁ κύριος καὶ ὁ θεὸς ἡμῶν, λαβεῖν τὴν δόξαν καὶ τὴν τιμὴν καὶ τὴν δύναμιν, ὅτι σὺ ἔκτισας τὰ πάντα καὶ διὰ τὸ θέλημά σου ἦσαν καὶ ἐκτίσθησαν."
          transliteration :=
            "hagios hagios hagios kyrios ho theos ho pantokrator, ho en kai ho on kai ho erchomenos. ... Axios ei, ho kyrios kai ho theos hemon, labein ten doxan kai ten timen kai ten dynamin, hoti sy ektisas ta panta kai dia to thelema sou esan kai ektisthesan."
          keyTerms :=
            [ { headword := "παντοκράτωρ"
                transliteration := "pantokrator"
                morphology := "masc. sg. nom."
                glossRange := ["Almighty", "Ruler of all", "sovereign Lord of hosts"] },
              { headword := "θέλημα"
                transliteration := "thelema"
                morphology := "neut. sg. acc. (διὰ τὸ θέλημά σου)"
                glossRange := ["will", "deliberate purpose", "sovereign wish"] },
              { headword := "ἦσαν καὶ ἐκτίσθησαν"
                transliteration := "esan kai ektisthesan"
                morphology := "impf. act. ind. 3rd pl. + aor. pass. ind. 3rd pl."
                glossRange := ["they existed and were created", "they came into being by divine will"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / Codex Alexandrinus (02) / Codex Sinaiticus (01) / Codex 046"
                variantNote := "03 and 04 lack Rev 4; in v. 11, NA28 prints ἦσαν ('they existed', 01, 02, 1611, 2053) over Majority εἰσίν ('they are'), while διὰ τὸ θέλημά σου is unanimous."
                stability := "High stability in primary uncials 01 and 02" } ]
          genre := "Heavenly throne-room liturgy countering Roman imperial acclamations"
          addresseeScope := "Seven Asian churches reminded that every created reality exists solely by the personal will of the holy Creator" } },
    { id := "SRC.NT.CR.REV.7.9-17"
      title := "Revelation 7:9-17: Innumerable Multi-Ethnic Multitude, Shepherding Lamb, and Wiping Every Tear"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Revelation"
          passage := "Revelation 7:9-17"
          language := .greek
          originalText :=
            "Μετὰ ταῦτα εἶδον, καὶ ἰδοὺ ὄχλος πολύς, ὃν ἀριθμῆσαι αὐτὸν οὐδεὶς ἐδύνατο, ἐκ παντὸς ἔθνους καὶ φυλῶν καὶ λαῶν καὶ γλωσσῶν ... οὗτοί εἰσιν οἱ ἐρχόμενοι ἐκ τῆς θλίψεως τῆς μεγάλης καὶ ἔπλυναν τὰς στολὰς αὐτῶν καὶ ἐλεύκαναν αὐτὰς ἐν τῷ αἵματι τοῦ ἀρνίου. ... ὅτι τὸ ἀρνίον τὸ ἀνὰ μέσον τοῦ θρόνου ποιμανεῖ αὐτοὺς καὶ ὁδηγήσει αὐτοὺς ἐπὶ ζωῆς πηγὰς ὑδάτων, καὶ ἐξαλείψει ὁ θεὸς πᾶν δάκρυον ἐκ τῶν ὀφθαλμῶν αὐτῶν."
          transliteration :=
            "Meta tauta eidon, kai idou ochlos polys, hon arithmesai auton oudeis edynato, ek pantos ethnous kai phylon kai laon kai glosson ... houtoi eisin hoi erchomenoi ek tes thlipseos tes megales kai eplynan tas stolas auton kai eleukanan autas en to haimati tou arniou. ... hoti to arnion to ana meson tou thronou poimanei autous kai hodegesei autous epi zoes pegas hydaton, kai exaleipsei ho theos pan dakryon ek ton ophthalmon auton."
          keyTerms :=
            [ { headword := "ὄχλος πολύς"
                transliteration := "ochlos polys"
                morphology := "masc. sg. nom. phrase"
                glossRange := ["great multitude", "innumerable international throng"] },
              { headword := "ποιμαίνω"
                transliteration := "poimaino"
                morphology := "fut. act. ind. 3rd sg. (ποιμανεῖ)"
                glossRange := ["will shepherd", "will tend and guide personally"] },
              { headword := "ἐξαλείφω"
                transliteration := "exaleipho"
                morphology := "fut. act. ind. 3rd sg. (ἐξαλείψει, echoing Isa 25:8)"
                glossRange := ["will wipe away completely", "efface every tear"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / Codex Alexandrinus (02) / Codex Sinaiticus (01) / Codex Ephraemi (04) / Codex 046"
                variantNote := "04 is extant for vv. 9-14 and 17; in v. 17, 01, 02, 04, and NA28 read ζωῆς πηγὰς ὑδάτων ('springs of waters of life') over Majority ζώσας πηγὰς ὑδάτων ('living springs of water')."
                stability := "Very high stability" } ]
          genre := "Apocalyptic interlude vision of redeemed sufferers before the throne"
          addresseeScope := "Persecuted churches assured of multi-ethnic redemption and personal divine consolation after great tribulation" } },
    { id := "SRC.NT.CR.REV.12.10-11"
      title := "Revelation 12:10-11: Accuser Cast Down and Victory Through Blood and Faithful Testimony"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Revelation"
          passage := "Revelation 12:10-11"
          language := .greek
          originalText :=
            "ὅτι ἐβλήθη ὁ κατήγωρ τῶν ἀδελφῶν ἡμῶν, ὁ κατηγορῶν αὐτοὺς ἐνώπιον τοῦ θεοῦ ἡμῶν ἡμέρας καὶ νυκτός. καὶ αὐτοὶ ἐνίκησαν αὐτὸν διὰ τὸ αἷμα τοῦ ἀρνίου καὶ διὰ τὸν λόγον τῆς μαρτυρίας αὐτῶν καὶ οὐκ ἠγάπησαν τὴν ψυχὴν αὐτῶν ἄχρι θανάτου."
          transliteration :=
            "hoti eblethe ho kategor ton adelphon hemon, ho kategoron autous enopion tou theou hemon hemeras kai nyktos. kai autoi enikesan auton dia to haima tou arniou kai dia ton logon tes martyrias auton kai ouk egapesan ten psychen auton achri thanatou."
          keyTerms :=
            [ { headword := "κατήγωρ"
                transliteration := "kategor"
                morphology := "masc. sg. nom. Semitic loanword (NT hapax)"
                glossRange := ["accuser", "prosecutor", "adversarial slanderer"] },
              { headword := "νικάω"
                transliteration := "nikao"
                morphology := "aor. act. ind. 3rd pl. (ἐνίκησαν)"
                glossRange := ["conquered", "overcame through sacrificial fidelity"] },
              { headword := "μαρτυρία"
                transliteration := "martyria"
                morphology := "fem. sg. gen. (μαρτυρίας)"
                glossRange := ["testimony", "truthful witness unto death"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / P47 (late 3rd c.) / Codex Alexandrinus (02) / Codex Sinaiticus (01) / Codex Ephraemi (04)"
                variantNote := "P47 covers Rev 9:10-17:2 and confirms ἐβλήθη (with 01, 02, 04, NA28 vs Majority κατεβλήθη); NA28 prints rare loanword κατήγωρ (02) over standard Greek κατήγορος (P47, 01, 04, Majority)."
                stability := "Very high stability; orthographic loanword variant in v. 10" } ]
          genre := "Heavenly victory hymn celebrating triumph through the Lamb's blood and faithful witness"
          addresseeScope := "Asian churches redefining victory not as violent dominance but as truthful witness anchored in the Lamb's sacrifice" } },
    { id := "SRC.NT.CR.REV.13.1-18"
      title := "Revelation 13:1-18: The Beast from the Sea, Deceptive Signs, and the Mark Required to Buy or Sell"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Revelation"
          passage := "Revelation 13:1-18"
          language := .greek
          originalText :=
            "καὶ ἔδωκεν αὐτῷ ὁ δράκων τὴν δύναμιν αὐτοῦ καὶ τὸν θρόνον αὐτοῦ καὶ ἐξουσίαν μεγάλην. ... καὶ ἐδόθη αὐτῷ ποιῆσαι πόλεμον μετὰ τῶν ἁγίων καὶ νικῆσαι αὐτούς ... ἵνα μή τις δύνηται ἀγοράσαι ἢ πωλῆσαι εἰ μὴ ὁ ἔχων τὸ χάραγμα, τὸ ὄνομα τοῦ θηρίου ἢ τὸν ἀριθμὸν τοῦ ὀνόματος αὐτοῦ. Ὧδε ἡ σοφία ἐστίν· ὁ ἔχων νοῦν ψηφισάτω τὸν ἀριθμὸν τοῦ θηρίου, ἀριθμὸς γὰρ ἀνθρώπου ἐστίν· καὶ ὁ ἀριθμὸς αὐτοῦ ἑξακόσιοι ἑξήκοντα ἕξ."
          transliteration :=
            "kai edoken auto ho drakon ten dynamin autou kai ton thronon autou kai exousian megalen. ... kai edothe auto poiesai polemon meta ton hagion kai nikesai autous ... hina me tis dynetai agorasai e polesai ei me ho echon to charagma, to onoma tou theriou e ton arithmon tou onomatos autou. Hode he sophia estin; ho echon noun psephisato ton arithmon tou theriou, arithmos gar anthropou estin; kai ho arithmos autou hexakosioi hexekonta hex."
          keyTerms :=
            [ { headword := "θηρίον"
                transliteration := "therion"
                morphology := "neut. sg. gen. (τοῦ θηρίου)"
                glossRange := ["wild beast", "apocalyptic idolatrous empire echoing Daniel 7"] },
              { headword := "χάραγμα"
                transliteration := "charagma"
                morphology := "neut. sg. acc."
                glossRange := ["stamp", "imperial seal or brand", "economic allegiance mark"] },
              { headword := "ψηφίζω"
                transliteration := "psephizo"
                morphology := "aor. act. impv. 3rd sg. (ψηφισάτω)"
                glossRange := ["calculate", "reckon by gematria"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / P47 (late 3rd c.) / Codex Sinaiticus (01) / Codex Alexandrinus (02)"
                variantNote := "In v. 7, the clause καὶ ἐδόθη αὐτῷ ποιῆσαι πόλεμον ... νικῆσαι αὐτούς is omitted by homoioteleuton in P47, 02, and 04 but retained by 01, 046, 1611, and NA28; P47 (χξς), 01, and 02 attest 666 in v. 18."
                stability := "High stability with famous numerical variant in v. 18" },
              { editionOrManuscript := "P115 (P.Oxy. 4499, c. 300 CE) / Codex Ephraemi (04) / Irenaeus"
                variantNote := "Both P115 (χις) and Codex Ephraemi (ἑξακόσιοι δέκα ἕξ) preserve the ancient variant 616 in v. 18, matching Latin-form Nero Caesar (Nero Qsr without final nun) in gematria."
                stability := "Important early numerical variant (666 vs 616)" } ]
          genre := "Apocalyptic political-theological unmasking echoing Daniel 7"
          addresseeScope := "Seven churches of Asia resisting forced worship of the beast and exclusion from buying and selling" } },
    { id := "SRC.NT.CR.REV.18.1-24"
      title := "Revelation 18:1-24: Fall of Babylon, Commodification of Human Lives, and Call to Non-Complicity"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Revelation"
          passage := "Revelation 18:1-24"
          language := .greek
          originalText :=
            "Ἔπεσεν ἔπεσεν Βαβυλὼν ἡ μεγάλη ... Ἐξέλθατε ὁ λαός μου ἐξ αὐτῆς, ἵνα μὴ συγκοινωνήσητε ταῖς ἁμαρτίαις αὐτῆς ... καὶ ἵππων καὶ ῥεδῶν καὶ σωμάτων, καὶ ψυχὰς ἀνθρώπων. ... καὶ ἐν αὐτῇ αἷμα προφητῶν καὶ ἁγίων εὑρέθη καὶ πάντων τῶν ἐσφαγμένων ἐπὶ τῆς γῆς."
          transliteration :=
            "Epesen epesen Babylon he megale ... Exelthate ho laos mou ex autes, hina me synkoinonesete tais hamartiais autes ... kai hippon kai rhedon kai somaton, kai psychas anthropon. ... kai en aute haima propheton kai hagion heurethe kai panton ton esphagmenon epi tes ges."
          keyTerms :=
            [ { headword := "συγκοινωνέω"
                transliteration := "synkoinoneo"
                morphology := "aor. act. subj. 2nd pl. (συγκοινωνήσητε)"
                glossRange := ["participate together in", "become complicit with"] },
              { headword := "σώματα"
                transliteration := "somata"
                morphology := "neut. pl. gen. (σωμάτων)"
                glossRange := ["bodies", "enslaved human cargo"] },
              { headword := "ψυχαὶ ἀνθρώπων"
                transliteration := "psychai anthropon"
                morphology := "fem. pl. acc. (ψυχὰς ἀνθρώπων, abrupt case shift from genitive list)"
                glossRange := ["human souls", "human persons trafficked as commodities"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / Codex Alexandrinus (02) / Codex Sinaiticus (01) / Codex Ephraemi (04) / Codex 046"
                variantNote := "04 is extant for Rev 18:2-24 (03 and P47 lack Rev 18); the jarring grammatical shift from genitive cargo list (σωμάτων) to accusative ψυχὰς ἀνθρώπων in v. 13 is preserved across 01, 02, 04, and NA28, highlighting moral horror."
                stability := "Very high stability" } ]
          genre := "Prophetic taunt-dirge modeled on Ezekiel 27 and Jeremiah 51"
          addresseeScope := "Urban churches inside Roman commercial networks summoned to come out of Babylon and avoid sharing in her luxury trade and traffic in enslaved human beings" } },
    { id := "SRC.NT.CR.REV.19.11-16"
      title := "Revelation 19:11-16: Faithful and True Rider, Blood-Dipped Robe, and Sword of His Mouth"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Revelation"
          passage := "Revelation 19:11-16"
          language := .greek
          originalText :=
            "Καὶ εἶδον τὸν οὐρανὸν ἠνεῳγμένον, καὶ ἰδοὺ ἵππος λευκός, καὶ ὁ καθήμενος ἐπ᾽ αὐτὸν [καλούμενος] πιστὸς καὶ ἀληθινός, καὶ ἐν δικαιοσύνῃ κρίνει καὶ πολεμεῖ. ... καὶ περιβεβλημένος ἱμάτιον βεβαμμένον αἵματι, καὶ κέκληται τὸ ὄνομα αὐτοῦ ὁ λόγος τοῦ θεοῦ. ... καὶ ἐκ τοῦ στόματος αὐτοῦ ἐκπορεύεται ῥομφαία ὀξεῖα ... καὶ ἔχει ἐπὶ τὸ ἱμάτιον καὶ ἐπὶ τὸν μηρὸν αὐτοῦ ὄνομα γεγραμμένον· βασιλεὺς βασιλέων καὶ κύριος κυρίων."
          transliteration :=
            "Kai eidon ton ouranon eneogmenon, kai idou hippos leukos, kai ho kathemenos ep' auton [kaloumenos] pistos kai alethinos, kai en dikaiosyne krinei kai polemei. ... kai peribeblemenos himation bebammenon haimati, kai kekletai to onoma autou ho logos tou theou. ... kai ek tou stomatos autou ekporeuetai rhomphaia oxeia ... kai echei epi to himation kai epi ton meron autou onoma gegrammenon: basileus basileon kai kyrios kyrion."
          keyTerms :=
            [ { headword := "πιστὸς καὶ ἀληθινός"
                transliteration := "pistos kai alethinos"
                morphology := "masc. sg. nom. paired epithets"
                glossRange := ["Faithful and True", "trustworthy and genuine"] },
              { headword := "βάπτω"
                transliteration := "bapto"
                morphology := "perf. pass. ptcp. acc. sg. neut. (βεβαμμένον)"
                glossRange := ["dipped in blood", "already dyed before engagement"] },
              { headword := "ῥομφαία ὀξεῖα"
                transliteration := "rhomphaia oxeia"
                morphology := "fem. sg. nom. issuing from the mouth (echoing Isa 11:4)"
                glossRange := ["sharp sword of spoken verdict", "judicial word of truth"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / Codex Alexandrinus (02) / Codex Sinaiticus (01) / Codex 046"
                variantNote := "03, 04, and P47 are absent for Rev 19:11-16; in v. 13, NA28 prints βεβαμμένον ('dipped', 02, 046, Majority) over ῥεραντισμένον / περαμμένον ('sprinkled', 01*, Origen, echoing Isa 63:3); v. 11 brackets καλούμενος."
                stability := "High stability; notable participle variant in v. 13" } ]
          genre := "Apocalyptic parousia epiphany transforming divine-warrior imagery"
          addresseeScope := "Suffering Asian assemblies assured that ultimate sovereignty belongs to the truthful Word rather than violent empires" } },
    { id := "SRC.NT.CR.REV.22.14-17"
      title := "Revelation 22:14-17: Washed Robes, Those Outside the Gates, and the Unending Call 'Come'"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Revelation"
          passage := "Revelation 22:14-17"
          language := .greek
          originalText :=
            "Μακάριοι οἱ πλύνοντες τὰς στολὰς αὐτῶν, ἵνα ἔσται ἡ ἐξουσία αὐτῶν ἐπὶ τὸ ξύλον τῆς ζωῆς καὶ τοῖς πυλῶσιν εἰσέλθωσιν εἰς τὴν πόλιν. ἔξω οἱ κύνες καὶ οἱ φάρμακοι καὶ οἱ πόρνοι καὶ οἱ φονεῖς καὶ οἱ εἰδωλολάτραι καὶ πᾶς φιλῶν καὶ ποιῶν ψεῦδος. ... Καὶ τὸ πνεῦμα καὶ ἡ νύμφη λέγουσιν· ἔρχου. καὶ ὁ ἀκούων εἰπάτω· ἔρχου. καὶ ὁ διψῶν ἐρχέσθω, ὁ θέλων λαβέτω ὕδωρ ζωῆς δωρεάν."
          transliteration :=
            "Makarioi hoi plynontes tas stolas auton, hina estai he exousia auton epi to xylon tes zoes kai tois pylosin eiselthosin eis ten polin. exo hoi kynes kai hoi pharmakoi kai hoi pornoi kai hoi phoneis kai hoi eidololatrai kai pas philon kai poion pseudos. ... Kai to pneuma kai he nymphe legousin: erchou. kai ho akouon eipato: erchou. kai ho dipson erchestho, ho thelon labeto hydor zoes dorean."
          keyTerms :=
            [ { headword := "πλύνω"
                transliteration := "plyno"
                morphology := "pres. act. ptcp. nom. pl. masc. (οἱ πλύνοντες)"
                glossRange := ["those who wash their robes", "purified through the Lamb's blood"] },
              { headword := "ἔξω"
                transliteration := "exo"
                morphology := "locative adv. functioning as verbless predicate"
                glossRange := ["outside", "excluded beyond the city gates"] },
              { headword := "ὁ θέλων"
                transliteration := "ho thelon"
                morphology := "pres. act. ptcp. nom. sg. masc."
                glossRange := ["whoever is willing", "the one who freely desires"] },
              { headword := "δωρεάν"
                transliteration := "dorean"
                morphology := "adv."
                glossRange := ["without price", "freely as pure gift"] } ]
          witnesses :=
            [ { editionOrManuscript := "NA28 / Codex Alexandrinus (02) / Codex Sinaiticus (01) / Codex 046"
                variantNote := "In v. 14, א, A and NA28 read οἱ πλύνοντες τὰς στολὰς αὐτῶν ('those who wash their robes'). The commandments reading is οἱ ποιοῦντες τὰς ἐντολὰς αὐτοῦ. In v. 15, א reads ποιῶν καὶ φιλῶν and A reads φιλῶν καὶ ποιῶν. In v. 17, א and A have the aorist imperative λαβέτω, while the Textus Receptus has the present imperative λαμβανέτω."
                stability := "The qualification for entry, the order of doing and loving falsehood, and the form of the invitation vary. The imperative leaves the timing of the invitation open." } ]
          genre := "Concluding apocalyptic beatitude, boundary warning, and liturgical invitation"
          addresseeScope := "Hearing churches closing the canon with moral exclusion of falsehood placed immediately beside the open call to drink freely" } } ]

/-- Interpretive readings keyed to `catholicRevExtendedSources`.
Contested passages carry rival `ReadingOption` entries separating primary Greek text
from competing exegetical conclusions. -/
def catholicRevExtendedReadings : List ReadingOption :=
  [ -- ==========================================================================
    -- 1. Hebrews
    -- ==========================================================================
    { readingId := "R.CR.HEB2.INCARNATIONAL_SOLIDARITY_HORRORS"
      sourceId := "SRC.NT.CR.HEB.2.9-18"
      label := "Incarnational solidarity in mortal blood and testing to break death's terror and aid sufferers"
      originalBasis := "παραπλησίως μετέσχεν αἵματος καὶ σαρκός ... ἐν ᾧ γὰρ πέπονθεν αὐτὸς πειρασθείς, δύναται τοῖς πειραζομένοις βοηθῆσαι"
      formalParameterTag := "hinge2.solidarity.incarnational_suffering_participation"
      isContested := false },
    { readingId := "R.CR.HEB2.UNIVERSAL_TASTING_OF_DEATH"
      sourceId := "SRC.NT.CR.HEB.2.9-18"
      label := "Universal-scope reading: Christ tasted death on behalf of every individual human person"
      originalBasis := "Singular distributive ὑπὲρ παντὸς γεύσηται θανάτου ('for everyone') paired with liberation of all enslaved by fear of death"
      formalParameterTag := "hinge4.atonement.heb2_universal_death_tasting"
      isContested := true },
    { readingId := "R.CR.HEB2.COVENANTAL_SONS_SCOPE"
      sourceId := "SRC.NT.CR.HEB.2.9-18"
      label := "Corporate-covenantal scope: Christ's death acts specifically for the 'many sons' and 'seed of Abraham'"
      originalBasis := "Immediate context of Heb 2:10-16 defining beneficiaries as πολλοὺς υἱούς, τοῖς ἀδελφοῖς, and σπέρματος Ἀβραάμ"
      formalParameterTag := "hinge4.atonement.heb2_covenantal_seed_scope"
      isContested := true },
    { readingId := "R.CR.HEB2.FORSAKENNESS_VARIANT_CHORIS"
      sourceId := "SRC.NT.CR.HEB.2.9-18"
      label := "Forsakenness-variant reading: 'apart from God' highlights Christ's experience of abandonment in death"
      originalBasis := "Early minority reading χωρὶς θεοῦ (0243, 1739*, Origen, Peshitta) echoing Mark 15:34 versus majority χάριτι θεοῦ"
      formalParameterTag := "hinge2.hiddenness.heb2_choris_theou_solidarity"
      isContested := true },
    { readingId := "R.CR.HEB4.TRANSPARENT_SCRUTINY_AND_SYMPATHY"
      sourceId := "SRC.NT.CR.HEB.4.12-16"
      label := "God's penetrating discernment of the heart paired with a sinless, sympathetic high priest invites bold approach to the throne of grace"
      originalBasis := "κριτικὸς ἐνθυμήσεων καὶ ἐννοιῶν καρδίας directly joined to δυνάμενον συμπαθῆσαι ... χωρὶς ἁμαρτίας and μετὰ παρρησίας"
      formalParameterTag := "epistemology.honesty.scrutiny_and_sympathetic_access"
      isContested := false },
    { readingId := "R.CR.HEB5.REVERENT_SUBMISSION_RESURRECTION"
      sourceId := "SRC.NT.CR.HEB.5.7-9"
      label := "Reverent-submission reading: Christ's loud cries and tears were answered through resurrection out of death"
      originalBasis := "εἰσακουσθεὶς ἀπὸ τῆς εὐλαβείας ('heard because of his godly reverence') and vocational perfection (τελειωθείς) via ἔμαθεν ἀφ᾽ ὧν ἔπαθεν"
      formalParameterTag := "hinge2.suffering.heb5_non_docetic_anguish_and_vindication"
      isContested := true },
    { readingId := "R.CR.HEB5.DELIVERED_FROM_DREAD"
      sourceId := "SRC.NT.CR.HEB.5.7-9"
      label := "Deliverance-from-fear reading: Christ was heard and freed from mortal dread while walking into the cross"
      originalBasis := "Separative sense of ἀπὸ τῆς εὐλαβείας ('rescued from anxious fear') parallel to LXX Ps 22:21 and Gethsemane strengthening"
      formalParameterTag := "hinge2.suffering.heb5_delivered_from_mortal_dread"
      isContested := true },
    { readingId := "R.CR.HEB6.IRREVERSIBLE_HARDENING_SEAL"
      sourceId := "SRC.NT.CR.HEB.6.4-8"
      label := "Postmortem-finality and willful-hardening reading: settled apostasy after full illumination seals off renewal"
      originalBasis := "Ἀδύνατον ... παραπεσόντας πάλιν ἀνακαινίζειν εἰς μετάνοιαν read as marking an irreversible threshold of settled apostasy"
      formalParameterTag := "hinge4.seal.heb6_irreversible_willful_hardening"
      isContested := true },
    { readingId := "R.CR.HEB6.HUMAN_INABILITY_DIVINE_GRACE"
      sourceId := "SRC.NT.CR.HEB.6.4-8"
      label := "Bounded human-restoration reading: active infinitive limits human or temporal renewal while leaving postmortem or divine grace open"
      originalBasis := "Active ἀνακαινίζειν ('for teachers/community to renew') and ongoing present participles ἀνασταυροῦντας ('while continuing to crucify') do not foreclose future divine grace"
      formalParameterTag := "hinge4.grace.heb6_human_inability_open_divine_encounter"
      isContested := true },
    { readingId := "R.CR.HEB6.COVENANTAL_PERSEVERANCE_WARNING"
      sourceId := "SRC.NT.CR.HEB.6.4-8"
      label := "Hypothetical-means warning reading: severe warning guards genuine believers and exposes merely external participation"
      originalBasis := "Immediate reassurance in Heb 6:9 ('we are convinced of better things concerning you') treating vv. 4-6 as covenantal means of perseverance"
      formalParameterTag := "finality.grace.heb6_warning_means_of_perseverance"
      isContested := true },
    { readingId := "R.CR.HEB7.PERPETUAL_INTERCESSORY_MEDIATION"
      sourceId := "SRC.NT.CR.HEB.7.23-28"
      label := "Indestructible priestly life guarantees complete, unbroken mediation for all who draw near"
      originalBasis := "ἀπαράβατον ἔχει τὴν ἱερωσύνην ... σῴζειν εἰς τὸ παντελὲς δύναται ... πάντοτε ζῶν εἰς τὸ ἐντυγχάνειν"
      formalParameterTag := "christology.priesthood.perpetual_complete_salvation"
      isContested := false },
    { readingId := "R.CR.HEB9.POSTMORTEM_FINALITY_CUTOFF"
      sourceId := "SRC.NT.CR.HEB.9.27-28"
      label := "Immediate postmortem finality cutoff: physical death closes all salvific opportunity prior to judgment"
      originalBasis := "ἀπόκειται τοῖς ἀνθρώποις ἅπαξ ἀποθανεῖν, μετὰ δὲ τοῦτο κρίσις read as a strict temporal rule excluding postmortem saving encounter"
      formalParameterTag := "hinge4.postmortem.heb9_strict_death_finality_cutoff"
      isContested := true },
    { readingId := "R.CR.HEB9.SINGULARITY_ANALOGY_NOT_CUTOFF"
      sourceId := "SRC.NT.CR.HEB.9.27-28"
      label := "Singularity-analogy reading: compares unrepeatable human death with Christ's once-for-all sacrifice without barring postmortem encounter"
      originalBasis := "Comparative frame καθ᾽ ὅσον ... ἅπαξ ... οὕτως καὶ ὁ Χριστός, ἅπαξ προσενεχθείς argues against repeated offerings, leaving open what occurs between death and final κρίσις"
      formalParameterTag := "hinge5.postmortem.heb9_singularity_analogy_encounter_open"
      isContested := true },
    { readingId := "R.CR.HEB10.MUTUAL_FORMATION_COMMUNITY"
      sourceId := "SRC.NT.CR.HEB.10.19-25"
      label := "Regular gathering together and attentive mutual encouragement sustain love, good works, and perseverance"
      originalBasis := "κατανοῶμεν ἀλλήλους εἰς παροξυσμὸν ἀγάπης καὶ καλῶν ἔργων, μὴ ἐγκαταλείποντες τὴν ἐπισυναγωγὴν ἑαυτῶν"
      formalParameterTag := "ecclesiology.formation.embodied_mutual_encouragement"
      isContested := false },
    { readingId := "R.CR.HEB11.6.MINIMAL_SEEKER_EPISTEMOLOGY"
      sourceId := "SRC.NT.CR.HEB.11.6"
      label := "Inclusive seeker threshold: honest response to divine reality and goodness suffices to begin seeking God under partial light"
      originalBasis := "πιστεῦσαι γὰρ δεῖ τὸν προσερχόμενον τῷ θεῷ ὅτι ἔστιν καὶ τοῖς ἐκζητοῦσιν αὐτὸν μισθαποδότης γίνεται"
      formalParameterTag := "hinge5.hiddenness.heb11_minimal_seeker_responsiveness"
      isContested := true },
    { readingId := "R.CR.HEB11.6.EXPLICIT_COVENANT_TRUST"
      sourceId := "SRC.NT.CR.HEB.11.6"
      label := "Explicit covenant-trust reading: pleasing God requires trust specifically in God's revealed redemptive promise"
      originalBasis := "Embedded in Hebrews 11's sequence of revealed promises (Abel, Enoch, Noah, Abraham) culminating in Christ (Heb 12:2)"
      formalParameterTag := "epistemology.faith.heb11_explicit_covenant_trust"
      isContested := true },
    { readingId := "R.CR.HEB12.FORMATIVE_PEDAGOGY_NON_SADISTIC"
      sourceId := "SRC.NT.CR.HEB.12.1-11"
      label := "Formative pedagogy reading: God redeems endured hostility into righteous peace without authoring arbitrary cruelty"
      originalBasis := "εἰς παιδείαν ὑπομένετε (enduring external social hostility of v. 4) contrasted with arbitrary human fathers (v. 10) and aimed at καρπὸν εἰρηνικὸν δικαιοσύνης"
      formalParameterTag := "hinge2.suffering.heb12_formative_non_sadistic_pedagogy"
      isContested := true },
    { readingId := "R.CR.HEB12.DIVINE_SOVEREIGN_CHASTISEMENT"
      sourceId := "SRC.NT.CR.HEB.12.1-11"
      label := "Direct providential chastisement reading: God actively ordains corrective suffering to train children in holiness"
      originalBasis := "Direct quotation of Prov 3:11-12 ('whom the Lord loves he disciplines') treated as active divine administration of hardship"
      formalParameterTag := "hinge2.suffering.heb12_direct_providential_chastisement"
      isContested := true },
    { readingId := "R.CR.HEB12.CONSUMING_FIRE_DESTRUCTION"
      sourceId := "SRC.NT.CR.HEB.12.22-29"
      label := "Destructive-judgment reading: God as consuming fire annihilates unrepentant rebels and all shakeable orders"
      originalBasis := "Direct citation of LXX Deut 4:24 (ὁ θεὸς ἡμῶν πῦρ καταναλίσκον) closing a warning against refusing the heavenly speaker"
      formalParameterTag := "hinge4.judgment.heb12_consuming_fire_destruction"
      isContested := true },
    { readingId := "R.CR.HEB12.CONSUMING_FIRE_PURIFYING_HOLINESS"
      sourceId := "SRC.NT.CR.HEB.12.22-29"
      label := "Purifying-holiness reading: God's consuming fire burns away shakeable illusion and impurity so the unshakeable kingdom endures"
      originalBasis := "Purpose clause ἵνα μείνῃ τὰ μὴ σαλευόμενα links the cosmic shaking and divine fire to refining preservation of what belongs to God's kingdom"
      formalParameterTag := "hinge4.restoration.heb12_consuming_fire_purifying_holiness"
      isContested := true },
    { readingId := "R.CR.HEB13.EMBODIED_HOSPITALITY_AND_FIDELITY"
      sourceId := "SRC.NT.CR.HEB.13.1-8"
      label := "Tangible hospitality to strangers and embodied solidarity with prisoners grounded in Christ's unchanging character"
      originalBasis := "φιλοξενίας μὴ ἐπιλανθάνεσθε ... μιμνῄσκεσθε τῶν δεσμίων ὡς συνδεδεμένοι ... Ἰησοῦς Χριστὸς ἐχθὲς καὶ σήμερον ὁ αὐτός"
      formalParameterTag := "ethics.solidarity.hospitality_and_prisoner_care"
      isContested := false },
    { readingId := "R.CR.HEB13.17.ACCOUNTABLE_PERSUASIVE_TRUST"
      sourceId := "SRC.NT.CR.HEB.13.17"
      label := "Watchful-stewardship reading: heeding leaders is grounded in their vigilance over souls and the account they must render to God"
      originalBasis := "Πείθεσθε ('be persuaded/trust') conditioned by αὐτοὶ γὰρ ἀγρυπνοῦσιν ... ὡς λόγον ἀποδώσοντες excludes blind authoritarian obedience"
      formalParameterTag := "safeguarding.ecclesial.heb13_accountable_persuasive_leadership"
      isContested := true },
    { readingId := "R.CR.HEB13.17.STRUCTURED_ECCLESIAL_DEFERENCE"
      sourceId := "SRC.NT.CR.HEB.13.17"
      label := "Ordered deference reading: congregations owe practical submission to recognized leaders for peaceful governance"
      originalBasis := "Paired imperatives Πείθεσθε ... καὶ ὑπείκετε warn that resisting leaders brings spiritual harm (ἀλυσιτελὲς γὰρ ὑμῖν)"
      formalParameterTag := "ecclesiology.governance.heb13_structured_deference"
      isContested := true },

    -- ==========================================================================
    -- 2. James
    -- ==========================================================================
    { readingId := "R.CR.JAS1.MORAL_PURITY_OF_DIVINE_AGENCY"
      sourceId := "SRC.NT.CR.JAS.1.13-17"
      label := "Strict divine goodness boundary: God neither undergoes evil temptation nor solicits anyone to evil, giving only good gifts"
      originalBasis := "ὁ γὰρ θεὸς ἀπείραστός ἐστιν κακῶν, πειράζει δὲ αὐτὸς οὐδένα ... πᾶσα δόσις ἀγαθὴ ... παρ᾽ ᾧ οὐκ ἔνι παραλλαγή"
      formalParameterTag := "hinge1.goodness.jas1_god_tempts_no_one_pure_good"
      isContested := false },
    { readingId := "R.CR.JAS1.RELIGION_TESTED_BY_VULNERABLE_CARE"
      sourceId := "SRC.NT.CR.JAS.1.26-27"
      label := "Outward religious observance is exposed as worthless by unbridled speech, whereas pure religion cares for orphans and widows in distress"
      originalBasis := "μάταιος ἡ θρησκεία contrasted with θρησκεία καθαρὰ ... ἐπισκέπτεσθαι ὀρφανοὺς καὶ χήρας ἐν τῇ θλίψει αὐτῶν"
      formalParameterTag := "safeguarding.vulnerable.jas1_pure_religion_falsifiability"
      isContested := false },
    { readingId := "R.CR.JAS2.DEMONSTRATIVE_FAITH_COMPLEMENT"
      sourceId := "SRC.NT.CR.JAS.2.14-26"
      label := "Evidential-vindication reading: works vindicate genuine living faith versus dead verbal assent, harmonizing with Paul"
      originalBasis := "Anaphoric ἡ πίστις ('that bare profession', v. 14) and demon-belief parallel (v. 19) define δικαιοῦται as showing faith to be genuine"
      formalParameterTag := "soteriology.faith.jas2_demonstrative_vindication_complement"
      isContested := true },
    { readingId := "R.CR.JAS2.SYNERGISTIC_FINAL_JUSTIFICATION"
      sourceId := "SRC.NT.CR.JAS.2.14-26"
      label := "Synergistic reading: enacted mercy and faithful deeds genuinely cooperate with faith in final justification"
      originalBasis := "Explicit denial ἐξ ἔργων δικαιοῦται ἄνθρωπος καὶ οὐκ ἐκ πίστεως μόνον (v. 24) joined to Abraham's faith perfected by works (v. 22)"
      formalParameterTag := "soteriology.faith.jas2_synergistic_final_justification"
      isContested := true },
    { readingId := "R.CR.JAS3.TEACHER_ACCOUNTABILITY_AND_EPISTEMIC_WISDOM"
      sourceId := "SRC.NT.CR.JAS.3.1-18"
      label := "Stricter judgment for teachers, respect for every person made in God's likeness, and peaceable, open-to-reason wisdom from above"
      originalBasis := "μεῖζον κρίμα λημψόμεθα, καθ᾽ ὁμοίωσιν θεοῦ γεγονότας, and ἄνωθεν σοφία characterized as εἰρηνική, ἐπιεικής, εὐπειθής, ἀνυπόκριτος"
      formalParameterTag := "epistemology.virtue.jas3_accountable_teaching_and_open_wisdom"
      isContested := false },
    { readingId := "R.CR.JAS4.CONTINGENT_HUMILITY_AND_OMISSION"
      sourceId := "SRC.NT.CR.JAS.4.13-17"
      label := "Humility about tomorrow's plans before God's will joined to guilt for failing to do known good"
      originalBasis := "οὐκ ἐπίστασθε τὸ τῆς αὔριον ... ἀτμὶς γάρ ἐστε paired with εἰδότι οὖν καλὸν ποιεῖν καὶ μὴ ποιοῦντι, ἁμαρτία αὐτῷ ἐστιν"
      formalParameterTag := "ethics.accountability.jas4_humility_and_omission_culpability"
      isContested := false },

    -- ==========================================================================
    -- 3. 1 Peter
    -- ==========================================================================
    { readingId := "R.CR.1PET1.RESURRECTION_HOPE_IN_HIDDENNESS"
      sourceId := "SRC.NT.CR.1PET.1.3-9"
      label := "Living hope through Christ's resurrection sustains tested faith and love for the unseen Christ during present trials"
      originalBasis := "ἐλπίδα ζῶσαν δι᾽ ἀναστάσεως ... ὃν οὐκ ἰδόντες ἀγαπᾶτε, εἰς ὃν ἄρτι μὴ ὁρῶντες πιστεύοντες"
      formalParameterTag := "hinge5.hiddenness.1pet1_unseen_devotion_and_resurrection_hope"
      isContested := false },
    { readingId := "R.CR.1PET1.COSTLY_REDEMPTION_PRECREATION_PLAN"
      sourceId := "SRC.NT.CR.1PET.1.18-21"
      label := "Costly liberation from inherited futility rests on God's pre-creational redemptive purpose manifested in Christ"
      originalBasis := "τιμίῳ αἵματι ὡς ἀμνοῦ ἀμώμου ... προεγνωσμένου μὲν πρὸ καταβολῆς κόσμου"
      formalParameterTag := "christology.redemption.1pet1_precreation_costly_ransom"
      isContested := false },
    { readingId := "R.CR.1PET2.ANTI_COVERUP_FREEDOM_AND_DEMOTED_EMPIRE"
      sourceId := "SRC.NT.CR.1PET.2.9-17"
      label := "Forbids using freedom as a cloak for evil and reserves fear for God while assigning ordinary human honor to the emperor"
      originalBasis := "μὴ ὡς ἐπικάλυμμα ἔχοντες τῆς κακίας τὴν ἐλευθερίαν ... τὸν θεὸν φοβεῖσθε, τὸν βασιλέα τιμᾶτε"
      formalParameterTag := "safeguarding.civic.1pet2_anti_coverup_and_demoted_empire"
      isContested := false },
    { readingId := "R.CR.1PET2.NON_RETALIATORY_FIDELITY"
      sourceId := "SRC.NT.CR.1PET.2.21-25"
      label := "Following Christ's example of refusing deceit, verbal retaliation, and threats under unjust suffering, entrusting judgment to the one who judges justly"
      originalBasis := "λοιδορούμενος οὐκ ἀντελοιδόρει, πάσχων οὐκ ἠπείλει, παρεδίδου δὲ τῷ κρίνοντι δικαίως"
      formalParameterTag := "ethics.nonretaliation.1pet2_cruciform_pattern_and_just_judge"
      isContested := false },
    { readingId := "R.CR.1PET3.GENTLE_EPISTEMIC_APOLOGIA"
      sourceId := "SRC.NT.CR.1PET.3.15-16"
      label := "Revering Christ as Lord paired with readiness to give a gentle, respectful defense of hope with a good conscience"
      originalBasis := "κύριον δὲ τὸν Χριστὸν ἁγιάσατε (echoing LXX Isa 8:13) joined to πρὸς ἀπολογίαν ... μετὰ πραΰτητος καὶ φόβου, συνείδησιν ἀγαθήν"
      formalParameterTag := "epistemology.apologia.1pet3_gentle_reasoned_defense"
      isContested := false },
    { readingId := "R.CR.1PET3.POSTMORTEM_GOSPEL_ENCOUNTER"
      sourceId := "SRC.NT.CR.1PET.3.18-22"
      label := "Postmortem-encounter reading: Christ proclaimed saving news to detained human spirits after death"
      originalBasis := "θανατωθεὶς μὲν σαρκὶ ζῳοποιηθεὶς δὲ πνεύματι· ἐν ᾧ καὶ τοῖς ἐν φυλακῇ πνεύμασιν πορευθεὶς ἐκήρυξεν linked with 1 Pet 4:6"
      formalParameterTag := "hinge5.postmortem.1pet3_proclamation_delayed_encounter"
      isContested := true },
    { readingId := "R.CR.1PET3.NOAHIC_PREINCARNATE_PROCLAMATION"
      sourceId := "SRC.NT.CR.1PET.3.18-22"
      label := "Noahic-era reading: Christ preached in the Spirit through Noah to contemporaries now in prison, leaving no postmortem conversion"
      originalBasis := "Augustinian synthesis attaching πορευθεὶς ἐκήρυξεν temporally to ἐν ἡμέραις Νῶε κατασκευαζομένης κιβωτοῦ"
      formalParameterTag := "hinge4.postmortem.1pet3_noahic_era_preincarnate_preaching"
      isContested := true },
    { readingId := "R.CR.1PET3.VICTORY_HERALD_TO_WATCHERS"
      sourceId := "SRC.NT.CR.1PET.3.18-22"
      label := "Enochic victory-herald reading: the ascending Christ proclaimed triumphant lordship over imprisoned rebellious angelic spirits"
      originalBasis := "Second Temple usage of πνεύματα ἐν φυλακῇ (1 Enoch 10-15) paired with v. 22's subjection of ἀγγέλων καὶ ἐξουσιῶν καὶ δυνάμεων"
      formalParameterTag := "christology.victory.1pet3_triumph_herald_to_watchers"
      isContested := true },
    { readingId := "R.CR.1PET4.6.POSTMORTEM_EVANGELIZATION"
      sourceId := "SRC.NT.CR.1PET.4.6"
      label := "Postmortem-evangelization reading: the gospel was proclaimed to the physically dead so they may live to God in Spirit"
      originalBasis := "Anarthrous νεκροῖς εὐηγγελίσθη immediately following 'living and dead' in v. 5, supporting proclamation of good news to those already dead"
      formalParameterTag := "hinge5.postmortem.1pet4_6_gospel_proclaimed_to_dead"
      isContested := true },
    { readingId := "R.CR.1PET4.6.DECEASED_BELIEVERS_PRE_DEATH"
      sourceId := "SRC.NT.CR.1PET.4.6"
      label := "Deceased-believers reading: refers to Christians who heard the gospel during life and later died physically before the Parousia"
      originalBasis := "Reassures Asia Minor churches that believers who suffered physical death ('judged in flesh according to humans') still live to God"
      formalParameterTag := "eschatology.vindication.1pet4_6_predeath_believers_vindicated"
      isContested := true },
    { readingId := "R.CR.1PET4.6.SPIRITUALLY_DEAD_METAPHOR"
      sourceId := "SRC.NT.CR.1PET.4.6"
      label := "Spiritual-death metaphor reading: takes 'the dead' figuratively for spiritually dead living hearers of apostolic preaching"
      originalBasis := "Augustinian reading assimilating νεκροῖς to Eph 2:1 while avoiding postmortem evangelization"
      formalParameterTag := "eschatology.soteriology.1pet4_6_spiritually_dead_metaphor"
      isContested := true },
    { readingId := "R.CR.1PET5.NON_DOMINEERING_ACCOUNTABLE_ELDERS"
      sourceId := "SRC.NT.CR.1PET.5.1-4"
      label := "Non-domineering eldership reading: forbids shepherding under compulsion, for shameful gain, or by lording it over the flock, calling elders to lead by example"
      originalBasis := "Peter writes as ὁ συμπρεσβύτερος forbidding μὴ ἀναγκαστῶς, μηδὲ αἰσχροκερδῶς, and μηδ᾽ ὡς κατακυριεύοντες τῶν κλήρων"
      formalParameterTag := "safeguarding.ecclesial.1pet5_non_domineering_accountable_elders"
      isContested := true },
    { readingId := "R.CR.1PET5.BENEVOLENT_HIERARCHY_ETHOS"
      sourceId := "SRC.NT.CR.1PET.5.1-4"
      label := "Benevolent-hierarchy reading: preserves formal jurisdictional oversight over allotted congregations while reforming pastoral character"
      originalBasis := "Retaining ἐπισκοποῦντες and τῶν κλήρων ('allotted portions') as recognized oversight exercised willingly and humbly"
      formalParameterTag := "ecclesiology.governance.1pet5_benevolent_hierarchical_ethos"
      isContested := true },

    -- ==========================================================================
    -- 4. 2 Peter
    -- ==========================================================================
    { readingId := "R.CR.2PET1.PARTICIPATORY_THEOSIS_ETHICS"
      sourceId := "SRC.NT.CR.2PET.1.3-8"
      label := "Participatory theosis reading: moral and eschatological sharing in God's incorruptible life without collapsing Creator-creature distinction"
      originalBasis := "θείας κοινωνοὶ φύσεως linked directly to escaping φθορά and cultivating cumulative virtues (ἀρετή, γνῶσις)"
      formalParameterTag := "soteriology.formation.2pet1_participatory_theosis"
      isContested := true },
    { readingId := "R.CR.2PET1.ETHICAL_IMMORTALITY_IDIOM"
      sourceId := "SRC.NT.CR.2PET.1.3-8"
      label := "Hellenistic-idiom reading: uses philosophical language strictly to express ethical renewal and future incorruptibility"
      originalBasis := "Hellenistic Jewish parallels (Philo, Josephus) where sharing divine attributes denotes moral likeness and freedom from decay"
      formalParameterTag := "soteriology.formation.2pet1_ethical_incorruptibility_idiom"
      isContested := true },
    { readingId := "R.CR.2PET1.EYEWITNESS_AND_PROPHETIC_ORIGIN"
      sourceId := "SRC.NT.CR.2PET.1.16-21"
      label := "Eyewitness and prophetic-origin reading: grounds proclamation in direct eyewitness testimony and prophecy borne along by the Holy Spirit rather than devised myths"
      originalBasis := "Οὐ γὰρ σεσοφισμένοις μύθοις ... ἀλλ᾽ ἐπόπται paired with ὑπὸ πνεύματος ἁγίου φερόμενοι ἐλάλησαν ἀπὸ θεοῦ"
      formalParameterTag := "epistemology.revelation.2pet1_eyewitness_and_divine_origin"
      isContested := true },
    { readingId := "R.CR.2PET1.COMMUNAL_INTERPRETIVE_AUTHORITY"
      sourceId := "SRC.NT.CR.2PET.1.16-21"
      label := "Communal-interpretation reading: bars private, isolated interpretation of scriptural prophecy apart from apostolic teaching"
      originalBasis := "Taking ἰδίας ἐπιλύσεως ('one's own private interpretation') as a rule against isolated, self-invented reading of prophecy"
      formalParameterTag := "epistemology.hermeneutics.2pet1_anti_private_interpretation"
      isContested := true },
    { readingId := "R.CR.2PET2.INTERMEDIATE_CUSTODY_UNTIL_JUDGMENT"
      sourceId := "SRC.NT.CR.2PET.2.4-9"
      label := "Reserved-custody reading: angelic rebels and unrighteous persons are held in intermediate detention awaiting the Day of Judgment"
      originalBasis := "σιροῖς ζόφου ... εἰς κρίσιν τηρουμένους and εἰς ἡμέραν κρίσεως ... τηρεῖν distinguish intermediate detention from final verdict"
      formalParameterTag := "eschatology.intermediate.2pet2_reserved_custody_until_judgment"
      isContested := true },
    { readingId := "R.CR.2PET2.ONGOING_INTERMEDIATE_PENALTY"
      sourceId := "SRC.NT.CR.2PET.2.4-9"
      label := "Active-intermediate-penalty reading: present participle portrays conscious retributive punishment already beginning before final judgment"
      originalBasis := "Present passive participle κολαζομένους ('being punished') joined to τηρεῖν indicating active intermediate affliction"
      formalParameterTag := "eschatology.intermediate.2pet2_active_intermediate_penalty"
      isContested := true },

    -- ==========================================================================
    -- 5. 1 John
    -- ==========================================================================
    { readingId := "R.CR.1JOHN1.EMBODIED_WITNESS_AND_TRUTHFUL_CONFESSION"
      sourceId := "SRC.NT.CR.1JOHN.1.1-9"
      label := "Sensory witness by hearing, sight, and touch to the Word of life coupled with open confession of sin before God who is light"
      originalBasis := "ἀκηκόαμεν ... ἑωράκαμεν ... ἐψηλάφησαν paired with ὁ θεὸς φῶς ἐστιν and ἐὰν ὁμολογῶμεν τὰς ἁμαρτίας ἡμῶν"
      formalParameterTag := "epistemology.incarnation.1john1_sensory_witness_and_confession"
      isContested := false },
    { readingId := "R.CR.1JOHN2.2.UNIVERSAL_ATONEMENT_SCOPE"
      sourceId := "SRC.NT.CR.1JOHN.2.2"
      label := "Universal atonement provision: Christ's atoning work reaches the entire human race without exclusion, inviting free reception"
      originalBasis := "Explicit expansion οὐ περὶ τῶν ἡμετέρων δὲ μόνον ἀλλὰ καὶ περὶ ὅλου τοῦ κόσμου extending Christ's atoning work to the whole world"
      formalParameterTag := "hinge4.atonement.1john2_universal_scope_conditional_reception"
      isContested := true },
    { readingId := "R.CR.1JOHN2.2.DEFINITE_GLOBAL_ELECT"
      sourceId := "SRC.NT.CR.1JOHN.2.2"
      label := "Global-elect reading: 'whole world' denotes believers across every nation beyond the author's community, preserving definite atonement"
      originalBasis := "Reading ὅλου τοῦ κόσμου in parallel with John 11:52 (scattered children of God) rather than universalistic automatic salvation"
      formalParameterTag := "hinge4.atonement.1john2_definite_global_elect"
      isContested := true },
    { readingId := "R.CR.1JOHN2.2.EXPIATION_VS_PROPITIATION"
      sourceId := "SRC.NT.CR.1JOHN.2.2"
      label := "Lexical expiation-versus-propitiation crux: debates whether hilasmos centers on sin-cleansing or wrath-averting reconciliation"
      originalBasis := "LXX usage of ἱλασμός / ἐξιλάσκομαι (Lev 16 mercy seat cleansing) weighed against classical Greek wrath-placation idioms"
      formalParameterTag := "soteriology.atonement.1john2_hilasmos_expiation_propitiation"
      isContested := true },
    { readingId := "R.CR.1JOHN3.MATERIAL_FALSIFIABILITY_OF_LOVE"
      sourceId := "SRC.NT.CR.1JOHN.3.16-18"
      label := "Claims to love are contradicted when someone possessing worldly means closes their heart to a brother or sister in need"
      originalBasis := "τὸν βίον τοῦ κόσμου ... κλείσῃ τὰ σπλάγχνα αὐτοῦ ... μὴ ἀγαπῶμεν λόγῳ μηδὲ τῇ γλώσσῃ ἀλλὰ ἐν ἔργῳ καὶ ἀληθείᾳ"
      formalParameterTag := "ethics.solidarity.1john3_material_falsifiability_of_love"
      isContested := false },
    { readingId := "R.CR.1JOHN4.LOVE_ONTOLOGY_NON_COERCIVE"
      sourceId := "SRC.NT.CR.1JOHN.4.7-21"
      label := "Divine-nature-as-love reading: because God is love, perfected love drives out fear of punishment and exposes claims to love God while hating a brother or sister as lies"
      originalBasis := "ὁ θεὸς ἀγάπη ἐστίν, ἡ τελεία ἀγάπη ἔξω βάλλει τὸν φόβον ὅτι ὁ φόβος κόλασιν ἔχει, and hatred exposing the claimant as ψεύστης"
      formalParameterTag := "hinge1.love.1john4_non_coercive_love_ontology"
      isContested := true },
    { readingId := "R.CR.1JOHN4.COVENANTAL_ASSURANCE_AT_JUDGMENT"
      sourceId := "SRC.NT.CR.1JOHN.4.7-21"
      label := "Judgment-day assurance reading: perfected love removes punitive dread specifically for believers abiding in Christ"
      originalBasis := "Immediate link to 1 John 4:17 (παρρησίαν ἔχωμεν ἐν τῇ ἡμέρᾳ τῆς κρίσεως) distinguishing covenant assurance from abolishing judgment"
      formalParameterTag := "hinge4.judgment.1john4_believer_assurance_at_judgment"
      isContested := true },
    { readingId := "R.CR.1JOHN5.CONDITIONAL_LIFE_IN_THE_SON"
      sourceId := "SRC.NT.CR.1JOHN.5.11-13"
      label := "Conditional-immortality reading: unending life is a gift located exclusively in union with the Son rather than innate soul immortality"
      originalBasis := "ζωὴν αἰώνιον ἔδωκεν ὁ θεὸς ... ὁ ἔχων τὸν υἱὸν ἔχει τὴν ζωήν· ὁ μὴ ἔχων ... τὴν ζωὴν οὐκ ἔχει"
      formalParameterTag := "hinge4.judgment.1john5_conditional_life_in_the_son"
      isContested := true },
    { readingId := "R.CR.1JOHN5.QUALITATIVE_FELLOWSHIP_LIFE"
      sourceId := "SRC.NT.CR.1JOHN.5.11-13"
      label := "Qualitative-fellowship reading: eternal life denotes present and enduring communion with God without directly settling whether the lost cease to exist"
      originalBasis := "Johannine equivalence between knowing God (John 17:3) and possessing eternal life already in the present (ζωὴν ἔχετε αἰώνιον)"
      formalParameterTag := "soteriology.assurance.1john5_qualitative_fellowship_life"
      isContested := true },

    -- ==========================================================================
    -- 6. 3 John and Jude
    -- ==========================================================================
    { readingId := "R.CR.3JOHN.INSTITUTIONAL_CAPTURE_DIAGNOSIS"
      sourceId := "SRC.NT.CR.3JOHN.9-11"
      label := "Domineering-leadership reading: exposes Diotrephes' love of preeminence shown through malicious slander, refusal of hospitality, and expelling church members"
      originalBasis := "ὁ φιλοπρωτεύων αὐτῶν Διοτρέφης ... λόγοις πονηροῖς φλυαρῶν ... τοὺς βουλομένους κωλύει καὶ ἐκ τῆς ἐκκλησίας ἐκβάλλει"
      formalParameterTag := "safeguarding.ecclesial.3john_institutional_capture_diagnosis"
      isContested := true },
    { readingId := "R.CR.3JOHN.JURISDICTIONAL_LOCAL_VS_ITINERANT"
      sourceId := "SRC.NT.CR.3JOHN.9-11"
      label := "Jurisdictional-conflict reading: reflects early friction between emerging local episcopal authority and itinerant Johannine emissaries"
      originalBasis := "Historical reconstruction viewing Diotrephes's refusal of visiting brothers as a boundary dispute over local congregation control"
      formalParameterTag := "ecclesiology.history.3john_local_vs_itinerant_jurisdiction"
      isContested := true },
    { readingId := "R.CR.JUDE22.GRADUATED_PASTORAL_MERCY_FOR_DOUBT"
      sourceId := "SRC.NT.CR.JUDE.22-23"
      label := "Three-clause pastoral reading: calls for mercy toward those who waver, urgent snatching of others from the fire, and cautious mercy mixed with fear"
      originalBasis := "NA28 three-clause text (01, 02): οὓς μὲν ἐλεᾶτε διακρινομένους, οὓς δὲ σῴζετε ἐκ πυρὸς ἁρπάζοντες, οὓς δὲ ἐλεᾶτε ἐν φόβῳ"
      formalParameterTag := "safeguarding.pastoral.jude22_graduated_mercy_for_doubters"
      isContested := true },
    { readingId := "R.CR.JUDE22.TWO_CLAUSE_CORRECTION_VARIANT"
      sourceId := "SRC.NT.CR.JUDE.22-23"
      label := "Two-clause refutation reading: early variant calls for refuting or convincing disputants while snatching endangered members from fire"
      originalBasis := "P72, Vaticanus (03), and Majority variations using two clauses and/or ἐλέγχετε ('convince/refute') for disputers"
      formalParameterTag := "epistemology.apologia.jude22_two_clause_refutation_variant"
      isContested := true },

    -- ==========================================================================
    -- 7. Revelation
    -- ==========================================================================
    { readingId := "R.CR.REV2.MARTYRIAL_FIDELITY_NOT_PROSPERITY"
      sourceId := "SRC.NT.CR.REV.2.8-11"
      label := "Commends impoverished, afflicted faithfulness unto death with the promise of the crown of life and safety from the second death"
      originalBasis := "Οἶδά σου τὴν θλῖψιν καὶ τὴν πτωχείαν, ἀλλὰ πλούσιος εἶ ... πιστὸς ἄχρι θανάτου ... οὐ μὴ ἀδικηθῇ ἐκ τοῦ θανάτου τοῦ δευτέρου"
      formalParameterTag := "hinge2.suffering.rev2_martyrial_fidelity_anti_prosperity"
      isContested := false },
    { readingId := "R.CR.REV3.NON_COERCIVE_TABLE_INVITATION"
      sourceId := "SRC.NT.CR.REV.3.19-20"
      label := "Voluntary-welcome reading: Christ stands at the door knocking and promises shared meal fellowship to anyone who hears his voice and opens"
      originalBasis := "ἕστηκα ἐπὶ τὴν θύραν καὶ κρούω· ἐάν τις ἀκούσῃ τῆς φωνῆς μου καὶ ἀνοίξῃ ... δειπνήσω μετ᾽ αὐτοῦ"
      formalParameterTag := "hinge4.freedom.rev3_non_coercive_voluntary_welcome"
      isContested := true },
    { readingId := "R.CR.REV3.ECCLESIAL_RENEWAL_SPECIFIC"
      sourceId := "SRC.NT.CR.REV.3.19-20"
      label := "Corporate-ecclesial renewal reading: addresses a lukewarm covenanted church rather than formulating a general theory of libertarian conversion"
      originalBasis := "Context of Rev 3:14-19 rebuking the church at Laodicea whom Christ already loves (ὅσους ἐὰν φιλῶ)"
      formalParameterTag := "ecclesiology.renewal.rev3_laodicean_corporate_restoration"
      isContested := true },
    { readingId := "R.CR.REV4.VOLITIONAL_CREATION_CONTINGENCY"
      sourceId := "SRC.NT.CR.REV.4.8-11"
      label := "All things exist and were created by the sovereign will of the Lord God Almighty"
      originalBasis := "σὺ ἔκτισας τὰ πάντα καὶ διὰ τὸ θέλημά σου ἦσαν καὶ ἐκτίσθησαν"
      formalParameterTag := "hinge1.creation.rev4_volitional_personal_contingency"
      isContested := false },
    { readingId := "R.CR.REV7.MULTIETHNIC_CONSOLATION_AND_REDRESS"
      sourceId := "SRC.NT.CR.REV.7.9-17"
      label := "Severe historical affliction receives personal eschatological redress as the slaughtered Lamb shepherds every nation and wipes every tear"
      originalBasis := "ἐκ παντὸς ἔθνους ... ἐκ τῆς θλίψεως τῆς μεγάλης ... τὸ ἀρνίον ποιμανεῖ αὐτοὺς ... ἐξαλείψει ὁ θεὸς πᾶν δάκρυον"
      formalParameterTag := "hinge2.redress.rev7_multiethnic_consolation_and_shepherding"
      isContested := false },
    { readingId := "R.CR.REV12.CRUCIFORM_TRUTHFUL_CONQUEST"
      sourceId := "SRC.NT.CR.REV.12.10-11"
      label := "Victory over the accuser comes through the blood of the Lamb and faithful testimony even unto death"
      originalBasis := "ἐνίκησαν αὐτὸν διὰ τὸ αἷμα τοῦ ἀρνίου καὶ διὰ τὸν λόγον τῆς μαρτυρίας αὐτῶν"
      formalParameterTag := "ethics.witness.rev12_cruciform_truthful_conquest"
      isContested := false },
    { readingId := "R.CR.REV13.IMPERIAL_COERCION_COUNTER_ROM13"
      sourceId := "SRC.NT.CR.REV.13.1-18"
      label := "Canonical counterweight to Romans 13: unmasks self-deifying empire enforcing idolatrous conformity via economic blacklisting"
      originalBasis := "Beast empowered by the dragon controlling ἀγοράσαι ἢ πωλῆσαι via χάραγμα, with 666/616 gematria decoding Nero Caesar"
      formalParameterTag := "ethics.civil_law.rev13_imperial_coercion_counterweight"
      isContested := true },
    { readingId := "R.CR.REV13.FUTURIST_ENDTIME_POLITY"
      sourceId := "SRC.NT.CR.REV.13.1-18"
      label := "Futurist apocalyptic reading: projects the beast, false prophet, and economic mark onto a final global totalitarian regime"
      originalBasis := "Universal scope clauses (every tribe, people, language, and nation) read as exceeding first-century Roman provincial administration"
      formalParameterTag := "eschatology.apocalyptic.rev13_futurist_global_polity"
      isContested := true },
    { readingId := "R.CR.REV18.ANTI_EXPLOITATION_ECONOMIC_INDICTMENT"
      sourceId := "SRC.NT.CR.REV.18.1-24"
      label := "Prophetic indictment of Babylon's luxury trade that traffics in human bodies and lives, calling God's people to come out and avoid sharing in her sins"
      originalBasis := "Ἐξέλθατε ... ἵνα μὴ συγκοινωνήσητε paired with the climactic cargo indictment καὶ σωμάτων, καὶ ψυχὰς ἀνθρώπων"
      formalParameterTag := "ethics.economics.rev18_babylon_anti_exploitation_indictment"
      isContested := false },
    { readingId := "R.CR.REV19.TRUTH_SWORD_AND_SELF_GIVEN_BLOOD"
      sourceId := "SRC.NT.CR.REV.19.11-16"
      label := "Word-sword reading: the Rider's robe is already dipped in blood before battle and the sharp sword proceeds from his mouth as spoken verdict"
      originalBasis := "ἱμάτιον βεβαμμένον αἵματι prior to engagement, titled ὁ λόγος τοῦ θεοῦ, wielding only ῥομφαία ὀξεῖα ἐκ τοῦ στόματος"
      formalParameterTag := "christology.victory.rev19_cruciform_truth_sword"
      isContested := true },
    { readingId := "R.CR.REV19.ISAIAH63_DIVINE_WARRIOR_JUDGMENT"
      sourceId := "SRC.NT.CR.REV.19.11-16"
      label := "Divine-warrior judgment reading: echoes Isaiah 63's winepress of wrath as decisive eschatological overthrow of violent oppressors"
      originalBasis := "Direct intertextual pairing of blood-dipped garment (v. 13), iron rod, and winepress of wrath (v. 15) from Isa 63:1-6 and Ps 2:9"
      formalParameterTag := "eschatology.judgment.rev19_isaiah63_divine_warrior"
      isContested := true },
    { readingId := "R.CR.REV22.OPEN_GATE_POSTJUDGMENT_INVITATION"
      sourceId := "SRC.NT.CR.REV.22.14-17"
      label := "Open-gate invitation reading: placing those excluded outside the gates immediately before 'let the one who wishes take the water of life freely' leaves the possibility of later repentance open"
      originalBasis := "Juxtaposition of ἔξω οἱ ... (v. 15) with ever-open gates (Rev 21:25) and the Spirit-and-Bride call ὁ θέλων λαβέτω ὕδωρ ζωῆς δωρεάν (v. 17)"
      formalParameterTag := "hinge4.restoration.rev22_open_gate_postjudgment_invitation"
      isContested := true },
    { readingId := "R.CR.REV22.PERMANENT_EXCLUSION_PRESENT_CALL"
      sourceId := "SRC.NT.CR.REV.22.14-17"
      label := "Final-exclusion and present-call reading: v. 15 states permanent eschatological exclusion while v. 17 urges present hearers to repent now"
      originalBasis := "Verbless exclusion boundary ἔξω for persistent deceivers (φιλῶν καὶ ποιῶν ψεῦδος) paired with epistolary-liturgical appeal to Asian churches prior to v. 20's Parousia"
      formalParameterTag := "hinge4.judgment.rev22_permanent_exclusion_present_call"
      isContested := true } ]

/-- Every source ID in `catholicRevExtendedSources` is non-empty and unique. -/
theorem catholicRevExtendedSources_valid : sourceIdsValid catholicRevExtendedSources = true := by
  decide

/-- Every reading in `catholicRevExtendedReadings` has a unique non-empty ID and resolves to a source in `catholicRevExtendedSources`. -/
theorem catholicRevExtendedReadings_valid :
    readingsValid catholicRevExtendedSources catholicRevExtendedReadings = true := by
  decide

/-- `catholicRevExtendedSources` contains at least 40 extended Hebrews, Catholic Epistles, and Revelation anchors. -/
theorem catholicRevExtendedSources_count : 40 ≤ catholicRevExtendedSources.length := by
  decide

end DDF.Sources
