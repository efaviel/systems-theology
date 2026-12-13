import DDF.Sources.Schema
import DDF.Sources.HistoricalAgency

/-!
# Primary Historical, Patristic, Archaeological, and Textual-Transmission Sources

Standalone primary registry of non-Christian Roman/Jewish/Syriac testimonies,
early pre-Pauline tradition and Apostolic Fathers, patristic Christological and
eschatological-finality witnesses, archaeological inscriptions, and biblical
manuscript stemmatics entering the DDF formal kernel.

All primary records preserve short authentic original-language excerpts (Greek,
Latin, Hebrew, Aramaic, Syriac), scholarly transliterations, and explicit
transmission notes. Contested interpretive mappings into formal parameters are
separated transparently into `historicalReadings`.
-/

namespace DDF.Sources

/-- Primary historical, patristic, archaeological, and textual-transmission anchors. -/
def historicalSources : List SourceRecord :=
  [ -- ========================================================================
    -- Non-Christian 1st-2nd Century Witnesses
    -- ========================================================================
    { id := "SRC.HIS.TACITUS.ANN.15.44"
      title := "Tacitus, Annals 15.44 (Execution of Christus under Pontius Pilate)"
      payload := .historical
        { witness := "Publius Cornelius Tacitus, Annales 15.44"
          dateRange := "c. 116 CE (recounting events of 64 CE and c. 30 CE)"
          language := .latin
          originalExcerpt :=
            "Auctor nominis eius Christus Tiberio imperitante per procuratorem Pontium Pilatum supplicio adfectus erat; repressaque in praesens exitiabilis superstitio rursum erumpebat, non modo per Iudaeam, originem eius mali, sed per urbem etiam."
          transliteration :=
            "Auctor nominis eius Christus Tiberio imperitante per procuratorem Pontium Pilatum supplicio adfectus erat; repressaque in praesens exitiabilis superstitio rursum erumpebat, non modo per Iudaeam, originem eius mali, sed per urbem etiam."
          transmissionNotes :=
            "Extant in the eleventh-century Medicean II manuscript (Laurentianus 68.2, Monte Cassino). Tacitus applies the later title procurator to Pilate rather than the first-century title praefectus attested on the Caesarea inscription, reflecting routine administrative anachronism in Roman historiography. The overtly hostile tone (exitiabilis superstitio) weighs strongly against Christian interpolation." } }
  , { id := "SRC.HIS.JOSEPHUS.ANT.18.63"
      title := "Josephus, Antiquities 18.63-64 (Testimonium Flavianum)"
      payload := .historical
        { witness := "Flavius Josephus, Antiquitates Judaicae 18.3.3 (18.63-64)"
          dateRange := "c. 93-94 CE"
          language := .greek
          originalExcerpt :=
            "Γίνεται δὲ κατὰ τοῦτον τὸν χρόνον Ἰησοῦς σοφὸς ἀνήρ... καὶ αὐτὸν ἐνδείξει τῶν πρώτων ἀνδρῶν παρ᾽ ἡμῖν σταυρῷ ἐπιτετιμηκότος Πιλάτου οὐκ ἐπαύσαντο οἱ τὸ πρῶτον ἀγαπήσαντες... εἰς ἔτι τε νῦν τῶν Χριστιανῶν ἀπὸ τοῦδε ὠνομασμένον οὐκ ἐπέλιπε τὸ φῦλον."
          transliteration :=
            "Ginetai de kata touton ton chronon Iesous sophos aner ... kai auton endeixei ton proton andron par hemin stauro epitetimekotos Pilatou ouk epausanto hoi to proton agapesantes ... eis eti te nyn ton Christianon apo toude onomasmenon ouk epelipe to phylon."
          transmissionNotes :=
            "Preserved in all surviving Greek manuscripts (earliest 11th century, Ambrosianus F 128 sup.) and quoted by Eusebius (HE 1.11.7-8), alongside an Arabic paraphrase in Agapius of Hierapolis (10th century) and a Syriac version in Michael the Syrian lacking the explicit Christian confessions. Mainstream scholarship views the extant Greek as partially interpolated by a Christian copyist over an authentic Josephan core, while a minority hypothesis argues for total interpolation; the excerpt above isolates the least contested clauses." } }
  , { id := "SRC.HIS.JOSEPHUS.ANT.20.200"
      title := "Josephus, Antiquities 20.200 (Execution of James, Brother of Jesus)"
      payload := .historical
        { witness := "Flavius Josephus, Antiquitates Judaicae 20.9.1 (20.200)"
          dateRange := "c. 93-94 CE (recounting events of 62 CE)"
          language := .greek
          originalExcerpt :=
            "καθίζει συνέδριον κριτῶν καὶ παραγαγὼν εἰς αὐτὸ τὸν ἀδελφὸν Ἰησοῦ τοῦ λεγομένου Χριστοῦ, Ἰάκωβος ὄνομα αὐτῷ, καί τινας ἑτέρους, ὡς παρανομησάντων κατηγορίαν ποιησάμενος παρέδωκε λευσθησομένους."
          transliteration :=
            "kathizei synedrion kriton kai paragagon eis auto ton adelphon Iesou tou legomenou Christou, Iakobos onoma auto, kai tinas heterous, hos paranomesanton kategorian poiesamenos paredoke leusthesomenous."
          transmissionNotes :=
            "Unanimously attested in the Greek manuscript tradition of Antiquities Book 20 and corroborated by Origen (Contra Celsum 1.47; Comm. Matt. 10.17). The matter-of-fact identification 'Jesus who is called Christ' (tou legomenou Christou) and unembellished reference to James contrast sharply with Christian hagiography and enjoy near-universal scholarly authenticity." } }
  , { id := "SRC.HIS.PLINY.EP.10.96"
      title := "Pliny the Younger, Epistulae 10.96 (Bithynian Christian Worship Report)"
      payload := .historical
        { witness := "Gaius Plinius Caecilius Secundus, Epistulae 10.96.7"
          dateRange := "c. 112 CE"
          language := .latin
          originalExcerpt :=
            "Adfirmabant autem hanc fuisse summam vel culpae suae vel erroris, quod essent soliti stato die ante lucem convenire, carmenque Christo quasi deo dicere secum invicem seque sacramento non in scelus aliquod obstringere."
          transliteration :=
            "Adfirmabant autem hanc fuisse summam vel culpae suae vel erroris, quod essent soliti stato die ante lucem convenire, carmenque Christo quasi deo dicere secum invicem seque sacramento non in scelus aliquod obstringere."
          transmissionNotes :=
            "Preserved from the lost Parisian codex of Book 10 printed by Aldus Manutius (1508); the six-leaf Pierpont Morgan fragment (MS M.462, c. 500 CE) witnesses Books II and III of the letter tradition rather than 10.96, while Tertullian's summary (Apologeticum 2.6-8, late 2nd century) independently attests early circulation of the Bithynian exchange and its predawn Christ-song ('quasi deo') alongside Trajan's rescript (Ep. 10.97)." } }
  , { id := "SRC.HIS.SUETONIUS.CLAUD.25.4"
      title := "Suetonius, Life of Claudius 25.4 (Expulsion of Jews from Rome)"
      payload := .historical
        { witness := "Gaius Suetonius Tranquillus, De Vita Caesarum, Divus Claudius 25.4"
          dateRange := "c. 121 CE (recounting events of c. 49 CE)"
          language := .latin
          originalExcerpt :=
            "Iudaeos impulsore Chresto assidue tumultuantis Roma expulit."
          transliteration :=
            "Iudaeos impulsore Chresto assidue tumultuantis Roma expulit."
          transmissionNotes :=
            "Preserved in the ninth-century Codex Memmianus (Parisinus lat. 6115). The spelling Chresto reflects common Latin iotacistic confusion between the common personal name Chrestus and the title Christus (cf. Tertullian, Apologeticum 3.5; Tacitus, Annales 15.44) and aligns chronologically with Claudius's edict noted in Acts 18:2 (c. 49 CE), though a minority reading takes Chrestus as an unrelated Roman agitator." } }
  , { id := "SRC.HIS.LUCIAN.PEREGR.11"
      title := "Lucian of Samosata, Passing of Peregrinus 11 (Satirical Pagan Witness)"
      payload := .historical
        { witness := "Lucian of Samosata, De Morte Peregrini 11"
          dateRange := "c. 165-170 CE"
          language := .greek
          originalExcerpt :=
            "τὸν μέγαν γοῦν ἐκεῖνον ἔτι σέβουσι ἄνθρωπον τὸν ἐν τῇ Παλαιστίνῃ ἀνασκολοπισθέντα, ὅτι καινὴν ταύτην τελετὴν εἰσήγαγεν ἐς τὸν βίον."
          transliteration :=
            "ton megan goun ekeinon eti sebousi anthropon ton en te Palaistine anaskolopisthenta, hoti kainen tauten teleten eisegagen es ton bion."
          transmissionNotes :=
            "Preserved in the medieval Lucian manuscript tradition (beta family, e.g. Vaticanus gr. 90, 10th century). Writing as an unsympathetic Greek satirist, Lucian independently corroborates second-century Christian worship of a crucified founder in Palestine, egalitarian brotherhood, disregard for death, and communal aid for imprisoned believers." } }
  , { id := "SRC.HIS.MARA.SARAPION"
      title := "Mara bar Sarapion, Letter to His Son (Wise King of the Jews)"
      payload := .historical
        { witness := "Mara bar Sarapion, Syriac Letter to Sarapion (BL Add. MS 14658)"
          dateRange := "Late 1st to 3rd century CE (post-73 CE terminus post quem; contested)"
          language := .syriac
          originalExcerpt :=
            "ܐܘ ܝܗܘܕܝܐ ܡܢ ܩܛܠܗ ܕܡܠܟܗܘܢ ܚܟܝܡܐ"
          transliteration :=
            "aw yehudaye men qetleh dmalkhon hakkima (English rendering: 'Or the Jews from the execution of their wise king?')"
          transmissionNotes :=
            "Extant in a single seventh-century Syriac manuscript (British Library Add. MS 14658, fols. 179v-182r), first edited by W. Cureton (1855). The author invokes Stoic moral ideals and places the 'wise king' alongside Socrates and Pythagoras without naming Jesus or using Christian titles; scholarly dates span from shortly after 73 CE (annexation of Commagene) to a 2nd-3rd century rhetorical exercise." } }

    -- ========================================================================
    -- Early Pre-Pauline Tradition and Apostolic Fathers
    -- ========================================================================
  , { id := "SRC.HIS.CREED.1COR15"
      title := "Pre-Pauline Kerygmatic Formula (1 Corinthians 15:3-5)"
      payload := .historical
        { witness := "Pre-Pauline Jerusalem Formula cited by Paul, 1 Corinthians 15:3-5"
          dateRange := "c. 30-35 CE (oral tradition received by Paul; written c. 53-55 CE)"
          language := .greek
          originalExcerpt :=
            "παρέδωκα γὰρ ὑμῖν ἐν πρώτοις, ὃ καὶ παρέλαβον, ὅτι Χριστὸς ἀπέθανεν ὑπὲρ τῶν ἁμαρτιῶν ἡμῶν κατὰ τὰς γραφὰς καὶ ὅτι ἐτάφη καὶ ὅτι ἐγήγερται τῇ ἡμέρᾳ τῇ τρίτῃ κατὰ τὰς γραφὰς καὶ ὅτι ὤφθη Κηφᾷ εἶτα τοῖς δώδεκα."
          transliteration :=
            "paredoka gar hymin en protois, ho kai parelabon, hoti Christos apethanen hyper ton hamartion hemon kata tas graphas kai hoti etaphe kai hoti egegertai te hemera te trite kata tas graphas kai hoti ophthe Kepha eita tois dodeka."
          transmissionNotes :=
            "Attested in P46 (c. 200 CE), Sinaiticus, Vaticanus, and Alexandrinus with negligible variation. Employs technical rabbinic transmission verbs (paralambano / paradidomi, paralleling qibbel / masar), Semiticized phrasing, and the Aramaic name Cephas; widely dated within a few years of the crucifixion (c. 30-35 CE), prior to Paul's Jerusalem visit in Galatians 1:18." } }
  , { id := "SRC.HIS.1CLEMENT"
      title := "1 Clement 42.1 and 47.1 (Apostolic Commission and Pauline Memory)"
      payload := .historical
        { witness := "Clement of Rome, First Epistle to the Corinthians (1 Clement) 42.1, 47.1"
          dateRange := "c. 95-97 CE (conventional Domitianic dating; minority 69-70 CE)"
          language := .greek
          originalExcerpt :=
            "οἱ ἀπόστολοι ἡμῖν εὐηγγελίσθησαν ἀπὸ τοῦ κυρίου Ἰησοῦ Χριστοῦ, Ἰησοῦς ὁ Χριστὸς ἀπὸ τοῦ θεοῦ ἐξεπέμφθη... ἀναλάβετε τὴν ἐπιστολὴν τοῦ μακαρίου Παύλου τοῦ ἀποστόλου."
          transliteration :=
            "hoi apostoloi hemin euengelisthesan apo tou kyriou Iesou Christou, Iesous ho Christos apo tou theou exepemphthe ... analabete ten epistolen tou makariou Paulou tou apostolou."
          transmissionNotes :=
            "Preserved in Codex Alexandrinus (5th c., lacking 57.7-63.4), Codex Hierosolymitanus (1056 CE), an early Latin translation (2nd-3rd c.), Syriac, and Coptic versions. Independently attests the Roman martyrdoms of Peter and Paul (1 Clem. 5), early presbyteral oversight, and recognized authority of Paul's Corinthian correspondence within one generation." } }
  , { id := "SRC.HIS.IGNATIUS.SMYRN"
      title := "Ignatius of Antioch, Letter to the Smyrnaeans 1.1 and 3.1-2 (Embodied Resurrection)"
      payload := .historical
        { witness := "Ignatius of Antioch, Epistula ad Smyrnaeos 1.1, 3.1-2"
          dateRange := "c. 107-115 CE"
          language := .greek
          originalExcerpt :=
            "δοξάζω Ἰησοῦν Χριστὸν τὸν θεὸν τὸν οὕτως ὑμᾶς σοφίσαντα... ἐγὼ γὰρ καὶ μετὰ τὴν ἀνάστασιν ἐν σαρκὶ αὐτὸν οἶδα καὶ πιστεύω ὄντα. καὶ ὅτε πρὸς τοὺς περὶ Πέτρον ἦλθεν, ἔφη αὐτοῖς· Λάβετε, ψηλαφήσατέ με καὶ ἴδετε, ὅτι οὐκ εἰμὶ δαιμόνιον ἀσώματον."
          transliteration :=
            "doxazo Iesoun Christon ton theon ton houtos hymas sophisanta ... ego gar kai meta ten anastasin en sarki auton oida kai pisteuo onta. kai hote pros tous peri Petron elthen, ephe autois: Labete, pselaphesate me kai idete, hoti ouk eimi daimonion asomaton."
          transmissionNotes :=
            "Middle recension preserved in Codex Mediceus Laurentianus 57.7 (11th c.), supplemented by Latin, Syriac, Armenian, and Coptic versions and quoted by Eusebius (HE 3.36.11) and Jerome. Explicitly combines divine confession ('Jesus Christ the God') with anti-docetic insistence on post-resurrection bodily tangibility ('in the flesh')." } }
  , { id := "SRC.HIS.IGNATIUS.EPH"
      title := "Ignatius of Antioch, Letter to the Ephesians 7.2 and 18.2 (Pre-Nicene High Christology)"
      payload := .historical
        { witness := "Ignatius of Antioch, Epistula ad Ephesios 7.2, 18.2"
          dateRange := "c. 107-115 CE"
          language := .greek
          originalExcerpt :=
            "εἷς ἰατρός ἐστιν, σαρκικός τε καὶ πνευματικός, γεννητὸς καὶ ἀγέννητος, ἐν ἀνθρώπῳ θεός, ἐν θανάτῳ ζωὴ ἀληθινή, καὶ ἐκ Μαρίας καὶ ἐκ θεοῦ... ὁ γὰρ θεὸς ἡμῶν Ἰησοῦς ὁ Χριστὸς ἐκυοφορήθη ὑπὸ Μαρίας."
          transliteration :=
            "heis iatros estin, sarkikos te kai pneumatikos, gennetos kai agennetos, en anthropo theos, en thanato zoe alethine, kai ek Marias kai ek theou ... ho gar theos hemon Iesous ho Christos ekyophorethe hypo Marias."
          transmissionNotes :=
            "Middle recension preserved in Codex Mediceus (11th c., reading 'en sarki genomenos theos' at 7.2), while fourth- and fifth-century patristic citations (Athanasius, De Synodis 47; Theodoret, Eranistes 1) and Syriac/Armenian witnesses read 'en anthropo theos' (also cited in the order 'theos en anthropo' / θεὸς ἐν ἀνθρώπῳ). All manuscript streams preserve the antithetical pairing of divine and human predicates in Christ two centuries before Nicaea." } }
  , { id := "SRC.HIS.POLYCARP.PHIL"
      title := "Polycarp of Smyrna, Letter to the Philippians 2.1 and 3.2 (Apostolic Continuity)"
      payload := .historical
        { witness := "Polycarp of Smyrna, Epistula ad Philippenses 2.1, 3.2"
          dateRange := "c. 110-135 CE"
          language := .greek
          originalExcerpt :=
            "πιστεύοντες εἰς τὸν ἐγείραντα τὸν κύριον ἡμῶν Ἰησοῦν Χριστὸν ἐκ νεκρῶν καὶ δόντα αὐτῷ δόξαν καὶ θρόνον ἐκ δεξιῶν αὐτοῦ· ᾧ ὑπετάγη τὰ πάντα ἐπουράνια καὶ ἐπίγεια... οὔτε γὰρ ἐγὼ οὔτε ἄλλος ὅμοιος ἐμοὶ δύναται κατακολουθῆσαι τῇ σοφίᾳ τοῦ μακαρίου καὶ ἐνδόξου Παύλου."
          transliteration :=
            "pisteuontes eis ton egeiranta ton kyrion hemon Iesoun Christon ek nekron kai donta auto doxan kai thronon ek dexion autou; ho hypetage ta panta epourania kai epigeia ... oute gar ego oute allos homoios emoi dynatai katakolouthesai te sophia tou makariou kai endoxou Paulou."
          transmissionNotes :=
            "Sections 1-9 survive in Greek codices (10th-11th centuries, supplemented by Eusebius HE 3.36.13-15 for sections 9 and 13), and the complete text survives in an early Latin translation. Polycarp interweaves phrases from 1 Peter, Pauline letters (explicitly referencing Paul's letters to Philippi), and Synoptic sayings, linking the Asian Johannine circle (per Irenaeus, Adv. Haer. 3.3.4) with second-century congregational memory." } }
  , { id := "SRC.HIS.DIDACHE"
      title := "Didache 7.1 (Early Triadic Baptismal Formula and Community Manual)"
      payload := .historical
        { witness := "Didache (Teaching of the Twelve Apostles) 7.1"
          dateRange := "c. 70-120 CE (composite manual reflecting late 1st-century Syrian practice)"
          language := .greek
          originalExcerpt :=
            "Περὶ δὲ τοῦ βαπτίσματος, οὕτω βαπτίσατε· ταῦτα πάντα προειπόντες, βαπτίσατε εἰς τὸ ὄνομα τοῦ πατρὸς καὶ τοῦ υἱοῦ καὶ τοῦ ἁγίου πνεύματος ἐν ὕδατι ζῶντι."
          transliteration :=
            "Peri de tou baptismatos, houto baptisate; tauta panta proeipontes, baptisate eis to onoma tou patros kai tou huiou kai tou hagiou pneumatos en hydati zonti."
          transmissionNotes :=
            "Complete Greek text rediscovered by Philotheos Bryennios in Codex Hierosolymitanus (H54, copied 1056 CE), corroborated by P.Oxy. 1782 (4th c.), Coptic fragments (5th c.), and Book 7 of the Apostolic Constitutions. Attests early triadic baptismal naming, Matthean-form Lord's Prayer liturgy, eucharistic thanksgiving, and ethical catechesis." } }
  , { id := "SRC.HIS.JUSTIN.1APOL"
      title := "Justin Martyr, First Apology 66.3 and 67.3 (Memoirs of the Apostles)"
      payload := .historical
        { witness := "Justin Martyr, Apologia Prima (1 Apology) 66.3, 67.3"
          dateRange := "c. 155-157 CE"
          language := .greek
          originalExcerpt :=
            "οἱ γὰρ ἀπόστολοι ἐν τοῖς γενομένοις ὑπ᾽ αὐτῶν ἀπομνημονεύμασιν, ἃ καλεῖται εὐαγγέλια, οὕτως παρέδωκαν ἐντετάλθαι αὐτοῖς... καὶ τῇ τοῦ ἡλίου λεγομένῃ ἡμέρᾳ πάντων κατὰ πόλεις ἢ ἀγροὺς μενόντων ἐπὶ τὸ αὐτὸ συνέλευσις γίνεται, καὶ τὰ ἀπομνημονεύματα τῶν ἀποστόλων ἢ τὰ συγγράμματα τῶν προφητῶν ἀναγινώσκεται."
          transliteration :=
            "hoi gar apostoloi en tois genomenois hyp auton apomnemoneumasin, ha kaleitai euangelia, houtos paredokan entetalthai autois ... kai te tou heliou legomene hemera panton kata poleis e agrous menonton epi to auto syneleusis ginetai, kai ta apomnemoneumata ton apostolon e ta syngrammata ton propheton anaginosketai."
          transmissionNotes :=
            "Preserved primarily in Codex Parisinus graecus 450 (copied 1364 CE) and corroborated by Eusebius (HE 4.11-18). Documents mid-second-century Sunday liturgical reading of written Gospels ('memoirs of the apostles') on par with the Hebrew prophets, alongside appeals to Roman administrative memory regarding Jesus's crucifixion under Pilate (1 Apol. 35, 48)." } }
  , { id := "SRC.HIS.IRENAEUS.ADVHAER"
      title := "Irenaeus of Lyons, Against Heresies 3.11.8 and 3.18.1 (Fourfold Gospel and Recapitulation)"
      payload := .historical
        { witness := "Irenaeus of Lyons, Adversus Haereses 3.11.8, 3.18.1"
          dateRange := "c. 180-185 CE"
          language := .greek
          originalExcerpt :=
            "οὔτε δὲ πλείονα τὸν ἀριθμὸν τούτων, οὔτε πάλιν ἐλάττονα ἐνδέχεται εἶναι τὰ εὐαγγέλια... ἔδωκεν ἡμῖν τετράμορφον τὸ εὐαγγέλιον, ἑνὶ δὲ πνεύματι συνεχόμενον... ὅτε ἐσαρκώθη καὶ ἄνθρωπος ἐγένετο, τὴν μακρὰν τῶν ἀνθρώπων ἔκθεσιν ἐν ἑαυτῷ ἀνεκεφαλαιώσατο."
          transliteration :=
            "oute de pleiona ton arithmon touton, oute palin elattona endechetai einai ta euangelia ... edoken hemin tetramorphon to euangelion, heni de pneumati synechomenon ... hote esarkothe kai anthropos egeneto, ten makran ton anthropon ekthesin en heauto anekephalaiosato."
          transmissionNotes :=
            "Composed in Greek; preserved in full through an early literal Latin translation (c. 200-380 CE, Codex Claromontanus and Arundelianus) and Books 4-5 in Armenian, alongside extensive Greek fragments in Eusebius, Epiphanius, and catenae (including 3.11.8 and 3.18.1; cf. Latin 5.pref: 'factus est quod sumus nos, uti nos perficeret esse quod est ipse'). Establishes fourfold Gospel reception across Gaul, Rome, and Asia Minor by c. 180 CE." } }
  , { id := "SRC.HIS.TERTULLIAN.APOL"
      title := "Tertullian, Apologeticum 21.11 and 50.13 (Substance Unity and Martyr Witness)"
      payload := .historical
        { witness := "Quintus Septimius Florens Tertullianus, Apologeticum 21.11, 50.13"
          dateRange := "c. 197 CE"
          language := .latin
          originalExcerpt :=
            "Hunc ex Deo prolatum didicimus et prolatione generatum et idcirco Filium Dei et Deum dictum ex unitate substantiae... plures efficimur, quotiens metimur a vobis: semen est sanguis Christianorum."
          transliteration :=
            "Hunc ex Deo prolatum didicimus et prolatione generatum et idcirco Filium Dei et Deum dictum ex unitate substantiae ... plures efficimur, quotiens metimur a vobis: semen est sanguis Christianorum."
          transmissionNotes :=
            "Preserved in two ancient recensions, the Fulda tradition (lost 9th-10th c. codex collated by Modius and Junius) and the Vulgate family (earliest 9th c., Codex Parisinus lat. 1623). Introduces Latin Trinitarian vocabulary (unitas substantiae; cf. Adversus Praxean 2) and documents Roman provincial trial procedures and rapid Christian expansion under persecution." } }
  , { id := "SRC.HIS.MURATORIAN"
      title := "Muratorian Fragment (Early Western New Testament Canon List)"
      payload := .historical
        { witness := "Canon Muratorianus (Biblioteca Ambrosiana J 101 sup., fols. 10r-11r)"
          dateRange := "c. 170-200 CE (traditional Roman dating; minority 4th-century proposal)"
          language := .latin
          originalExcerpt :=
            "Tertio euangelii librum secando Lucan ... Quarti euangeliorum Iohannis ex decipolis ... Epistulae autem Pauli, quae a quo loco uel qua ex causa directae sint, uolentibus intellegere ipse declarant."
          transliteration :=
            "Tertium evangelii librum secundum Lucam ... Quartum evangeliorum Iohannes ex discipulis ... Epistulae autem Pauli, quae a quo loco vel qua ex causa directae sint, volentibus intellegere ipsae declarant."
          transmissionNotes :=
            "Extant in an eighth-century Bobbio Latin codex containing a rough translation from a lost Greek original. Recognizes Luke and John (presupposing Matthew and Mark in the lost opening), Acts, thirteen Pauline letters, Jude, two Johannine epistles, and Revelation, while rejecting pseudepigraphal Marcionite and Gnostic texts and distinguishing public liturgical canon from private edifying works such as the Shepherd of Hermas." } }

    -- ========================================================================
    -- Patristic Christological and Finality Trilemma Witnesses
    -- ========================================================================
  , { id := "SRC.HIS.NICAEA.325"
      title := "First Council of Nicaea (325 CE), Creed (Homoousios Confession)"
      payload := .historical
        { witness := "Symbolum Nicaenum (First Ecumenical Council, Nicaea)"
          dateRange := "325 CE"
          language := .greek
          originalExcerpt :=
            "Πιστεύομεν εἰς ἕνα θεὸν πατέρα παντοκράτορα... καὶ εἰς ἕνα κύριον Ἰησοῦν Χριστόν, τὸν υἱὸν τοῦ θεοῦ, γεννηθέντα ἐκ τοῦ πατρὸς μονογενῆ, τουτέστιν ἐκ τῆς οὐσίας τοῦ πατρός, θεὸν ἐκ θεοῦ, φῶς ἐκ φωτός, θεὸν ἀληθινὸν ἐκ θεοῦ ἀληθινοῦ, γεννηθέντα οὐ ποιηθέντα, ὁμοούσιον τῷ πατρί."
          transliteration :=
            "Pisteuomen eis hena theon patera pantokratora ... kai eis hena kyrion Iesoun Christon, ton huion tou theou, gennethenta ek tou patros monogene, toutestin ek tes ousias tou patros, theon ek theou, phos ek photos, theon alethinon ek theou alethinou, gennethenta ou poiethenta, homoousion to patri."
          transmissionNotes :=
            "Preserved independently in the contemporary letters of Eusebius of Caesarea and Athanasius (De Decretis 33) and in the Acts of Chalcedon (451 CE). Explicitly excludes creaturely or commissioned-agent subordinationism ('begotten not made', 'of one substance with the Father') and appends anathemas against Arian temporal origination claims." } }
  , { id := "SRC.HIS.ATHANASIUS.DEINC"
      title := "Athanasius of Alexandria, On the Incarnation 54.3 (Divine Logos and Restoration)"
      payload := .historical
        { witness := "Athanasius of Alexandria, De Incarnatione Verbi 54.3"
          dateRange := "c. 318-337 CE"
          language := .greek
          originalExcerpt :=
            "Αὐτὸς γὰρ ἐνηνθρώπησεν, ἵνα ἡμεῖς θεοποιηθῶμεν· καὶ αὐτὸς ἐφανέρωσεν ἑαυτὸν διὰ σώματος, ἵνα ἡμεῖς τοῦ ἀοράτου πατρὸς ἔννοιαν λάβωμεν."
          transliteration :=
            "Autos gar enenthropesen, hina hemeis theopoiethomen; kai autos ephanerosen heauton dia somatos, hina hemeis tou aoratou patros ennoian labomen."
          transmissionNotes :=
            "Survives in long and short Greek recensions (e.g. Codex Seguerianus, 10th c.; Codex Athous Dochiariou 78, 11th c.) alongside Syriac, Coptic, and Armenian translations. Connects the contingency of created nature (which tends toward dissolution apart from the Logos) directly to the Incarnation, bodily death, and resurrection as restoring incorruptibility." } }
  , { id := "SRC.HIS.CHALCEDON.451"
      title := "Council of Chalcedon (451 CE), Definition of Faith (Two Natures in One Hypostasis)"
      payload := .historical
        { witness := "Definitio Fidei Chalcedonensis (Fourth Ecumenical Council, Session 5)"
          dateRange := "451 CE"
          language := .greek
          originalExcerpt :=
            "ἕνα καὶ τὸν αὐτὸν Χριστόν, υἱόν, κύριον, μονογενῆ, ἐν δύο φύσεσιν ἀσυγχύτως, ἀτρέπτως, ἀδιαιρέτως, ἀχωρίστως γνωριζόμενον, οὐδαμοῦ τῆς τῶν φύσεων διαφορᾶς ἀνῃρημένης διὰ τὴν ἕνωσιν, σωζομένης δὲ μᾶλλον τῆς ἰδιότητος ἑκατέρας φύσεως καὶ εἰς ἓν πρόσωπον καὶ μίαν ὑπόστασιν συντρεχούσης."
          transliteration :=
            "hena kai ton auton Christon, huion, kyrion, monogene, en dyo physesin asynchytos, atreptos, adiairetos, achoristos gnorizomenon, oudamou tes ton physeon diaphoras aneremenes dia ten henosin, sozomenes de mallon tes idiotetos hekateras physeos kai eis hen prosopon kai mian hypostasin syntrechouses."
          transmissionNotes :=
            "Preserved in the official Greek and Latin conciliar Acts (ACO II.1.2 and II.3.2, October 451 CE). The four privative adverbs ('without confusion, without change, without division, without separation') establish formal constraints excluding both Eutychian fusion and Nestorian two-subject division, while triggering lasting miaphysite divergence over 'en dyo physesin' versus Cyrillian 'ek dyo physeon'." } }
  , { id := "SRC.HIS.ORIGEN.DEPRINC"
      title := "Origen of Alexandria, On First Principles 1.6.2 and 3.6.5 (Apokatastasis)"
      payload := .historical
        { witness := "Origen of Alexandria, De Principiis (Peri Archon) 1.6.2, 3.6.5"
          dateRange := "c. 220-230 CE (Rufinus Latin translation 398 CE)"
          language := .latin
          originalExcerpt :=
            "Semper enim similis est finis initiis; et ideo sicut unus omnium finis, ita unum omnium intellegi debet initium... destructio novissimi inimici ita intellegenda est, non ut substantia eius, quae a Deo facta est, pereat, sed ut propositum et voluntas inimica, quae non a Deo sed ab ipso processit, intereat."
          transliteration :=
            "Semper enim similis est finis initiis; et ideo sicut unus omnium finis, ita unum omnium intellegi debet initium ... destructio novissimi inimici ita intellegenda est, non ut substantia eius, quae a Deo facta est, pereat, sed ut propositum et voluntas inimica, quae non a Deo sed ab ipso processit, intereat."
          transmissionNotes :=
            "Composed originally in Greek (Peri Archon, developing the concept of apokatastasis / ἀποκατάστασις), which survives only in fragments (Philocalia, Jerome Ep. 124, and hostile extracts in Justinian's Epistula ad Menam). The complete text survives in Rufinus of Aquileia's 398 CE Latin translation, which smoothed disputed Trinitarian phrasing while preserving the pedagogical restorative horizon. Later sixth-century condemnations (553 CE) targeted specific Origenist tenets such as pre-existence of souls and cyclic falls." } }
  , { id := "SRC.HIS.GREGORYNYSSA.DEANIMA"
      title := "Gregory of Nyssa, On the Soul and the Resurrection (Purifying Restorative Consummation)"
      payload := .historical
        { witness := "Gregory of Nyssa, De Anima et Resurrectione (PG 46.101A, 148A; GNO III.3)"
          dateRange := "c. 380-381 CE"
          language := .greek
          originalExcerpt :=
            "Δεῖ γὰρ πάντως ποτὲ ἐξαιρεθῆναι τοῦ ὄντος τὸ κακόν... Ἀνάστασίς ἐστιν ἡ εἰς τὸ ἀρχαῖον τῆς φύσεως ἡμῶν ἀποκατάστασις."
          transliteration :=
            "Dei gar pantos pote exairethenai tou ontos to kakon ... Anastasis estin he eis to archaion tes physeos hemon apokatastasis."
          transmissionNotes :=
            "Critical Greek text edited by A. Spira (GNO III.3, 2014) from abundant Byzantine manuscript families, corroborated by Syriac and Armenian traditions. Unlike Origen's disputed pre-existence hypotheses, Gregory (a principal architect of Constantinople 381) grounds purifying post-mortem refinement and eventual apokatastasis in evil's ontological status as finite privation against God's unbounded goodness, without conciliar censure." } }
  , { id := "SRC.HIS.ARNOBIUS.ADVNAT"
      title := "Arnobius of Sicca, Against the Nations 2.14 (Conditional Mortality and Cessation)"
      payload := .historical
        { witness := "Arnobius of Sicca, Adversus Nationes 2.14"
          dateRange := "c. 303-310 CE"
          language := .latin
          originalExcerpt :=
            "Haec est hominis mors vera, haec nihil residui faciens; nam illa quae cernitur, animarum est a corporibus diiugatio, non finis abolitionis extremus."
          transliteration :=
            "Haec est hominis mors vera, haec nihil residui faciens; nam illa quae cernitur, animarum est a corporibus diiugatio, non finis abolitionis extremus."
          transmissionNotes :=
            "Survives in a single ninth-century manuscript (Codex Parisinus lat. 1661) and its sixteenth-century Brussels apograph. Authored by a North African rhetorician and teacher of Lactantius, Book 2 rejects innate Platonic immortality of the soul ('mediae qualitatis') and articulates an explicit patristic witness to conditional immortality and final cessation of the impenitent (cf. conditionalist motifs in Ignatius, Justin Dialogue 5, and Irenaeus Adv. Haer. 2.34.3)." } }
  , { id := "SRC.HIS.AUGUSTINE.DECD.21"
      title := "Augustine of Hippo, City of God 21.23 (Defense of Endless Conscious Punishment)"
      payload := .historical
        { witness := "Aurelius Augustinus, De Civitate Dei 21.23"
          dateRange := "c. 426 CE"
          language := .latin
          originalExcerpt :=
            "Dicere autem in hoc uno eodemque sensu: 'Vita aeterna sine fine erit, supplicium aeternum finem habebit', multum absurdum est. Unde, quia vita aeterna sanctorum sine fine erit, et supplicium aeternum quibus erit sine fine procul dubio erit."
          transliteration :=
            "Dicere autem in hoc uno eodemque sensu: 'Vita aeterna sine fine erit, supplicium aeternum finem habebit', multum absurdum est. Unde, quia vita aeterna sanctorum sine fine erit, et supplicium aeternum quibus erit sine fine procul dubio erit."
          transmissionNotes :=
            "Augustine argues in 21.23 that the parallel expressions for punishment and life in Matthew 25:46 imply equal duration. Verona, Biblioteca Capitolare XXVIII (26), preserves books 11-16. Its surviving text supplies no witness to 21.23. Augustine discusses the misericordes in 21.17 and bodily endurance in fire in 21.2-9." } }
  , { id := "SRC.HIS.PHILO.DEOP"
      title := "Philo of Alexandria, On the Creation of the World 20 and 24 (Second-Temple Logos Background)"
      payload := .historical
        { witness := "Philo of Alexandria, De Opificio Mundi 20, 24"
          dateRange := "c. 20-45 CE"
          language := .greek
          originalExcerpt :=
            "τὴν ἐκ τῶν ἰδεῶν συσταθεῖσαν πόλιν οὐκ ἂν ἕτερον ἔχειν τόπον ἢ τὸν θεῖον λόγον τὸν ταῦτα διακοσμήσαντα... οὐδὲν ἂν ἕτερον εἴποι τὸν νοητὸν κόσμον εἶναι ἢ θεοῦ λόγον ἤδη κοσμοποιοῦντος."
          transliteration :=
            "ten ek ton ideon systatheisan polin ouk an heteron echein topon e ton theion logon ton tauta diakosmesanta ... ouden an heteron eipoi ton noeton kosmon einai e theou logon ede kosmopoiountos."
          transmissionNotes :=
            "Preserved via Alexandrian Christian transmission (3rd-century papyri and 10th-14th century codices; critical edition Cohn-Wendland). Supplies a primary Second-Temple Hellenistic Jewish comparator for Creator-versus-commissioned-agent comparisons: Philo conceives the Logos as an incorporeal intelligible blueprint and mediating instrument (elsewhere styled 'deuteros theos' or archangelic agent) without incarnation, crucifixion, or personal co-equality with the Father." } }

    -- ========================================================================
    -- Archaeology and Textual-Transmission Stemmatics
    -- ========================================================================
  , { id := "SRC.HIS.DSS.1QISAA"
      title := "Great Isaiah Scroll (1QIsa-a, Qumran Cave 1, Isaiah 40:3 and 53:11)"
      payload := .historical
        { witness := "Dead Sea Scrolls, Great Isaiah Scroll (1QIsa-a, Shrine of the Book, Jerusalem)"
          dateRange := "Second century BCE by palaeography. The Arizona AMS sample DSS-50 yielded calibrated ranges of 356 to 291 BCE and 250 to 103 BCE at two sigma, and 335 to 122 BCE at one sigma."
          language := .hebrew
          originalExcerpt :=
            "קול קורא במדבר פנו דרך יהוה ... מעמל נפשו יראה אור"
          transliteration :=
            "qol qore bammidbar pannu derekh YHWH ... me-amal naphsho yireh or"
          transmissionNotes :=
            "Complete 7.34-meter parchment scroll of all 66 divisions of Isaiah, predating the Leningrad Codex (1008 CE) by over a millennium. Demonstrates high macro-level consonantal stability alongside fuller Qumran plene orthography, scribal corrections, and instructive minor stemmatic variants such as 'or' (light) at Isaiah 53:11 shared with 1QIsa-b, 4QIsa-d, and the Septuagint against MT." } }
  , { id := "SRC.HIS.TELDAN"
      title := "Tel Dan Stele (Aramaic Royal Inscription Naming 'House of David')"
      payload := .historical
        { witness := "Tel Dan Basalt Stele, Fragment A, Lines 8-9 (Israel Museum, IAA 1993-3162)"
          dateRange := "c. 840-800 BCE (Iron Age IIB)"
          language := .aramaic
          originalExcerpt :=
            "[...] מלך ישראל [...] [מ]לך ביתדוד"
          transliteration :=
            "[...] mlk ysr'l [...] [m]lk bytdwd ('king of Israel ... king of the house of David')"
          transmissionNotes :=
            "Biran and Naveh excavated the fragments at Tel Dan in 1993 and 1994. Fragment A was reused in a wall. B1 lay in debris 0.80 m above the pavement. B2 was reused in paving at the wall base. These secondary contexts postdate the inscription. The stele is widely attributed to Hazael of Aram-Damascus. Fragment A preserves the dynastic designation bytdwd ('House of David') alongside a reference to the king of Israel." } }
  , { id := "SRC.HIS.PILATE.STONE"
      title := "Caesarea Maritima Pontius Pilate Dedication Inscription"
      payload := .historical
        { witness := "Pilate Limestone Dedication Block (Caesarea Maritima, Israel Museum IAA 1961-529)"
          dateRange := "c. 26-36 CE"
          language := .latin
          originalExcerpt :=
            "[...]S TIBERIEVM / [PO]NTIVS PILATVS / [PRAEF]ECTVS IVDA[EAE]"
          transliteration :=
            "[...]s Tiberieum / [Po]ntius Pilatus / [Praef]ectus Iuda[eae]"
          transmissionNotes :=
            "Excavated in 1961 by Antonio Frova in secondary reuse as a staircase step in the Roman theater at Caesarea Maritima (CIIP II 1277). Confirms both the historical identity of Pontius Pilate and his exact equestrian office title 'Praefectus Iudaeae' under Tiberius (26-36 CE), refining Tacitus's later use of 'procurator'." } }
  , { id := "SRC.HIS.CAIAPHAS.OSSUARY"
      title := "Caiaphas Family Limestone Ossuary (Jerusalem Peace Forest Tomb)"
      payload := .historical
        { witness := "Jerusalem Peace Forest Tomb Ossuary No. 6 (Israel Museum, IAA 1990-5057)"
          dateRange := "1st century CE (prior to 70 CE)"
          language := .aramaic
          originalExcerpt :=
            "יהוסף בר קיפא"
          transliteration :=
            "Yehosef bar Qayafa (also inscribed Yehosef bar Qafa)"
          transmissionNotes :=
            "Discovered in 1990 in an undisturbed Second-Temple rock-cut burial cave in the Peace Forest south of Jerusalem containing twelve ossuaries (CIIP I.1 461; Reich 1992). Matches the full name 'Joseph who is called Caiaphas' attested by Josephus (Ant. 18.35, 18.95) for the high priest of 18-36 CE, while scholars note debate over vocalization (Qayafa vs Qofa) and whether the interred 60-year-old male was the high priest himself or a close relative." } }
  , { id := "SRC.HIS.P52"
      title := "Papyrus Rylands Greek 457 (P52, John 18:31-33, 37-38)"
      payload := .historical
        { witness := "P52 (P.Ryl. Gr. 457, John Rylands Library, Manchester)"
          dateRange := "Conventional early dating places P52 at c. 125-175 CE. Nongbri (2020) extends the range of possible dates into the third century CE."
          language := .greek
          originalExcerpt :=
            "... ἡμεῖν οὐκ ἔξεστιν [ἀποκτεῖναι] οὐδένα· ἵνα ὁ λόγος ... ἐκ τῆς ἀληθείας ... ἐγὼ οὐδεμίαν ..."
          transliteration :=
            "... hemein ouk exestin [apokteinai] oudena; hina ho logos ... ek tes aletheias ... ego oudemian ..."
          transmissionNotes :=
            "This double-sided papyrus codex fragment from Egypt, published by C. H. Roberts in 1935, preserves John 18:31-33 on the recto and 18:37-38 on the verso. Brent Nongbri (2020, New Testament Studies 66, 471-499, DOI:10.1017/S0028688520000089) identifies comparable hands extending into the third century CE and assigns no hard numerical upper bound to the fragment's date." } }
  , { id := "SRC.HIS.P46"
      title := "Chester Beatty Papyrus II (P46, Early Pauline Letter Corpus Codex)"
      payload := .historical
        { witness := "P46 (P.Chester Beatty II / P.Mich. inv. 6238, Dublin and Ann Arbor)"
          dateRange := "c. 175-225 CE (conventional paleographic dating)"
          language := .greek
          originalExcerpt :=
            "ὃς ἐν μορφῇ θεοῦ ὑπάρχων οὐχ ἁρπαγμὸν ἡγήσατο τὸ εἶναι ἴσα θεῷ, ἀλλὰ ἑαυτὸν ἐκένωσεν μορφὴν δούλου λαβών"
          transliteration :=
            "hos en morphe theou hyparchon ouch harpagmon hegesato to einai isa theo, alla heauton ekenosen morphen doulou labon"
          transmissionNotes :=
            "The 86 surviving leaves of this single-quire papyrus codex preserve portions of nine letters including Hebrews (Romans, Hebrews, 1-2 Corinthians, Ephesians, Galatians, Philippians, Colossians and 1 Thessalonians). The excerpt from Philippians 2:6-7 is on folio 87v. The codex uses nomina sacra and contains scribal omissions and transpositions." } }
  , { id := "SRC.HIS.P66.P75"
      title := "Bodmer Papyri P66 and P75 (Early Extensive Gospel Codices)"
      payload := .historical
        { witness := "P66 (P.Bodmer II, Geneva) and P75 (P.Bodmer XIV-XV / Hanna Papyrus 1, Vatican Library)"
          dateRange := "P66 and P75 have traditionally been dated to around 200 CE. Palaeographic comparanda extend into the fourth century. Nongbri (2016) argues for a fourth-century production date for P75."
          language := .greek
          originalExcerpt :=
            "Ἐν ἀρχῇ ἦν ὁ λόγος, καὶ ὁ λόγος ἦν πρὸς τὸν θεόν, καὶ θεὸς ἦν ὁ λόγος... μονογενὴς θεὸς ὁ ὢν εἰς τὸν κόλπον τοῦ πατρὸς ἐκεῖνος ἐξηγήσατο."
          transliteration :=
            "En arche en ho logos, kai ho logos en pros ton theon, kai theos en ho logos ... monogenes theos ho on eis ton kolpon tou patros ekeinos exegesato."
          transmissionNotes :=
            "P66 preserves much of John and contains frequent scribal corrections. P75 preserves portions of Luke and John and agrees closely with Vaticanus (B) in much of their shared text. Dating a common exemplar requires evidence independent of that agreement." } }
  , { id := "SRC.HIS.SINAITICUS.VATICANUS"
      title := "Codex Sinaiticus (01 / Aleph) and Codex Vaticanus (03 / B)"
      payload := .historical
        { witness := "Codex Sinaiticus (British Library Add. MS 43725 et al.) and Codex Vaticanus (Vat. gr. 1209)"
          dateRange := "c. 325-360 CE (4th-century parchment majuscule pandect codices)"
          language := .greek
          originalExcerpt :=
            "ἐξελθοῦσαι ἔφυγον ἀπὸ τοῦ μνημείου, εἶχεν γὰρ αὐτὰς τρόμος καὶ ἔκστασις· καὶ οὐδενὶ οὐδὲν εἶπαν· ἐφοβοῦντο γάρ."
          transliteration :=
            "exelthousai ephygon apo tou mnemeiou, eichen gar autas tromos kai ekstasis; kai oudeni ouden eipan; ephobounto gar."
          transmissionNotes :=
            "Fourth-century parchment pandect codices preserving Greek Old Testament (Septuagint) and New Testament books in continuous scriptio continua. Both major Alexandrian witnesses independently end the Gospel of Mark at 16:8 (excerpted above, with Vaticanus leaving a blank column) and omit John 7:53-8:11, anchoring stemmatic reconstruction of early textual clades while showing transparent detection of later scribal expansions." } }
  , { id := "SRC.HIS.ATHANASIUS.DEINC.6-14"
      title := "Athanasius, On the Incarnation, corruption and the portrait"
      payload := .historical
        { witness := "De incarnatione Verbi 6-7 and 13-14, especially 14.1 (ed. C. Kannengiesser, SC 199)"
          dateRange := "Fourth century CE"
          language := .greek
          originalExcerpt := "ἐν τῷ αὐτῷ ξύλῳ"
          transliteration := "en tō autō xylō"
          transmissionNotes := "Greek text of the portrait analogy. In 6-7 repentance alone cannot undo corruption. In 13-14 the one whose image was painted returns so the artist can renew the likeness on the same panel. Material continuity illustrates the issue of bearer continuity in K.FIN.004. The analogy gives no rate of renewal." } }
  , { id := "SRC.HIS.IRENAEUS.ADVHAER.CH4"
      title := "Irenaeus on Eve, the tree of life and recapitulation"
      payload := .historical
        { witness := "Adversus haereses III.22.4, III.23.6 and V.21.1-3 (SC 211, 153)"
          dateRange := "Late second century CE"
          language := .latin
          originalExcerpt := "Sic autem et Evae inoboedientiae nodus solutionem accepit per oboedientiam Mariae."
          transliteration := "Sic autem et Evae inoboedientiae nodus solutionem accepit per oboedientiam Mariae."
          transmissionNotes := "The continuous Latin translation preserves the argument of the Greek work. III.22.4 pairs Eve and Mary. III.23.6 interprets exclusion from the tree as mercy preventing endless sin. V.21.1-3 reads the hungry Christ's refusal in the wilderness as undoing Adam's disobedience over food." } }
  , { id := "SRC.HIS.THEOPHILUS.AUTOL2.26"
      title := "Theophilus of Antioch on the divine question"
      payload := .historical
        { witness := "Ad Autolycum II.26 (Greek, ed. R. M. Grant, Oxford Early Christian Texts)"
          dateRange := "Late second century CE"
          language := .greek
          originalExcerpt := "ἀφορμὴν ἐδίδου αὐτῷ μετανοίας καὶ ἐξομολογήσεως"
          transliteration := "aphormēn edidou autō metanoias kai exomologēseōs"
          transmissionNotes := "Theophilus interprets the call to Adam in Gen 3:9 as patience giving occasion for repentance and confession. The claim concerns the purpose of the question and leaves the actual reply to be read separately." } }
  , { id := "SRC.HIS.GREGORYNAZ.OR38.45"
      title := "Gregory of Nazianzus on the timing of contemplation"
      payload := .historical
        { witness := "Orations 38.12 (Theophany) and 45.8 (Pascha), PG 36"
          dateRange := "Late fourth century CE"
          language := .greek
          originalExcerpt := "θεωρία γὰρ ἦν τὸ φυτόν"
          transliteration := "theōria gar ēn to phyton"
          transmissionNotes := "The two Greek festival orations reuse the same interpretation. Gregory proposes contemplation as the tree's meaning and connects its proper use to maturity of habit, comparing solid food and milk. The parallel is authorial reuse." } }
  , { id := "SRC.HIS.JOHNDAMASCUS.FIDE.2.11"
      title := "John of Damascus on paradise, obedience and self-knowledge"
      payload := .historical
        { witness := "Expositio fidei II.11, chapter 25 in the continuous numbering (ed. B. Kotter, PTS 12)"
          dateRange := "Eighth century CE"
          language := .greek
          originalExcerpt := "Περὶ παραδείσου … τὸ ξύλον τῆς γνώσεως"
          transliteration := "Peri paradeisou … to xylon tēs gnōseōs"
          transmissionNotes := "In the Greek chapter on paradise the tree tests obedience and gives knowledge of one's own nature. John relates the benefit of such awareness to maturity and the danger of bodily preoccupation to inexperience. Compare Gregory's use of the food analogy." } }
  ] ++ historicalAgency

/-- Competing scholarly and formal interpretive mappings of key historical,
patristic, archaeological, and textual-transmission anchors. -/
def historicalReadings : List ReadingOption :=
  [
    { readingId := "R.HIS.ATHANASIUS.DEINC.PARTICIPATORY_DEIFICATION"
      sourceId := "SRC.HIS.ATHANASIUS.DEINC"
      label := "The Son becomes human and humans receive deification"
      originalBasis := "In De incarnatione 54.3, ἐνηνθρώπησεν names the action of the Word, and the passive θεοποιηθῶμεν names its purpose for us."
      formalParameterTag := "formation.participatory_deification"
      isContested := false },

    { readingId := "R.HIS.IRENAEUS.ADVHAER.RECAPITULATED_HUMAN_LIFE"
      sourceId := "SRC.HIS.IRENAEUS.ADVHAER"
      label := "Human life is gathered up in the incarnate Word"
      originalBasis := "In III.18.1 the Word recapitulates human history in himself. IV.38 develops the capacity of the creature to receive divine gifts."
      formalParameterTag := "formation.recapitulated_human_life"
      isContested := false },
 -- Testimonium Flavianum authenticity debate
    { readingId := "R.HIS.JOSEPHUS18.PARTIAL_CORE"
      sourceId := "SRC.HIS.JOSEPHUS.ANT.18.63"
      label := "Authentic Josephan core with partial Christian interpolation"
      originalBasis :=
        "Non-confessional clauses ('sophos aner', condemnation by Pilate at Jewish leaders' instigation, continuing 'tribe of Christians') match Josephan Greek style, the Agapius Arabic paraphrase, and Ant. 20.200."
      formalParameterTag := "history.testimony.josephus_partial_core"
      isContested := true }
  , { readingId := "R.HIS.JOSEPHUS18.FULL_INTERPOLATION"
      sourceId := "SRC.HIS.JOSEPHUS.ANT.18.63"
      label := "Total third- or fourth-century Christian interpolation"
      originalBasis :=
        "Silence of Origen (who knew Ant. 20.200 but states Josephus did not accept Jesus as Christ) and structural disruption of the Book 18 tumult sequence support discounting Ant. 18.63 entirely."
      formalParameterTag := "history.testimony.josephus_total_interpolation"
      isContested := true }

    -- Tacitus witness independence vs hearsay dependence
  , { readingId := "R.HIS.TACITUS.INDEPENDENT_ROMAN_WITNESS"
      sourceId := "SRC.HIS.TACITUS.ANN.15.44"
      label := "Independent hostile Roman confirmation of execution under Pilate"
      originalBasis :=
        "Senatorial access and contemptuous vocabulary ('exitiabilis superstitio') provide independent confirmation of Jesus's execution under Pontius Pilate during Tiberius's reign and Roman presence by 64 CE."
      formalParameterTag := "history.testimony.tacitus_independent_core"
      isContested := true }
  , { readingId := "R.HIS.TACITUS.SECONDARY_CHRISTIAN_HEARSAY"
      sourceId := "SRC.HIS.TACITUS.ANN.15.44"
      label := "Roman hearsay dependence reducing independent weight"
      originalBasis :=
        "Use of the anachronistic title 'procurator' rather than 'praefectus' indicates Tacitus could have drawn on second-century Christian oral reports in Rome rather than direct imperial records."
      formalParameterTag := "history.testimony.tacitus_hearsay_bound"
      isContested := true }

    -- Pliny and Ignatius: Creator worship vs commissioned-agent veneration
  , { readingId := "R.HIS.PLINY.DIVINE_WORSHIP"
      sourceId := "SRC.HIS.PLINY.EP.10.96"
      label := "Early cultic divine-identity worship of Christ"
      originalBasis :=
        "Antiphonal dawn hymns addressed 'Christo quasi deo' in Bithynia by c. 112 CE place Christ inside exclusive liturgical devotion reserved for God in Jewish monotheism."
      formalParameterTag := "hinge3.selfRevelation.early_cultic_worship"
      isContested := true }
  , { readingId := "R.HIS.PLINY.EXALTED_AGENT"
      sourceId := "SRC.HIS.PLINY.EP.10.96"
      label := "Outsider Roman framing of exalted-agent veneration"
      originalBasis :=
        "Pliny's pagan qualifier 'quasi deo' ('as to a god') may assimilate messianic homage toward a commissioned royal mediator into familiar Roman hero-cult or emperor-cult categories."
      formalParameterTag := "hinge3.commissionedAgent.veneration_reframe"
      isContested := true }
  , { readingId := "R.HIS.PLINY.AGENT_CULTIC_EXCEPTION"
      sourceId := "SRC.HIS.PLINY.EP.10.96"
      label := "Commissioned-agent cultic-exception clause absorbs Pliny's 'quasi deo' hymn witness (15-bit agent spec)"
      originalBasis :=
        "Reads 'carmenque Christo quasi deo dicere' under an explicit ad hoc cultic-latreia exception clause added to the strict-agent specification."
      formalParameterTag := "hinge3.commissionedAgent.cultic_exception_clause"
      isContested := true }
  , { readingId := "R.HIS.IGNATIUS_EPH.INCARNATE_GOD"
      sourceId := "SRC.HIS.IGNATIUS.EPH"
      label := "Pre-Nicene ontological Incarnation confession"
      originalBasis :=
        "Antithetical pairings ('gennetos kai agennetos', 'en anthropo theos', 'ho gar theos hemon Iesous ho Christos') demonstrate explicit divine-identity Christology in Antioch and Asia Minor by c. 110 CE."
      formalParameterTag := "hinge3.selfRevelation.ignatian_high_christology"
      isContested := true }
  , { readingId := "R.HIS.IGNATIUS_EPH.RHETORICAL_AGENCY"
      sourceId := "SRC.HIS.IGNATIUS.EPH"
      label := "Functional or rhetorical divine-agency epithet"
      originalBasis :=
        "Early episcopal rhetoric applies divine epithets to God's supreme plenipotentiary bearer without yet deploying a formal Nicene substance ontology."
      formalParameterTag := "hinge3.commissionedAgent.functional_divine_title"
      isContested := true }

    -- Pre-Pauline creed and Ignatius Smyrnaeans: bodily resurrection vs vision rival
  , { readingId := "R.HIS.CREED15.BODILY_RESURRECTION"
      sourceId := "SRC.HIS.CREED.1COR15"
      label := "Earliest Jerusalem proclamation of bodily resurrection vindication"
      originalBasis :=
        "The structured fourfold sequence ('apethanen', 'etaphe', 'egegertai te hemera te trite', 'ophthe') dating to c. 30-35 CE links burial directly to third-day bodily raising corroborated by individual and group witnesses."
      formalParameterTag := "history.resurrection.bodily_vindication"
      isContested := true }
  , { readingId := "R.HIS.CREED15.BEREAVEMENT_VISION"
      sourceId := "SRC.HIS.CREED.1COR15"
      label := "Subjective bereavement or revelatory vision hypothesis"
      originalBasis :=
        "The passive verb 'ophthe' without explicit mention of an empty tomb in 1 Cor 15:3-5 can be read as ecstatic visionary experiences analogous to Paul's later Damascus encounter."
      formalParameterTag := "history.resurrection.bereavement_vision_rival"
      isContested := true }
  , { readingId := "R.HIS.IGNATIUS_SMYRN.PHYSICAL_CONTINUITY"
      sourceId := "SRC.HIS.IGNATIUS.SMYRN"
      label := "Early embodied resurrection continuity against docetism"
      originalBasis :=
        "Ignatius's explicit testimony ('en sarki auton oida', 'ouk eimi daimonion asomaton') preserves early apostolic insistence on tangible post-resurrection embodiment."
      formalParameterTag := "theology.resurrection.embodied_continuity"
      isContested := true }
  , { readingId := "R.HIS.IGNATIUS_SMYRN.APOLOGETIC_MATERIALIZATION"
      sourceId := "SRC.HIS.IGNATIUS.SMYRN"
      label := "Second-century apologetic materialization of earlier visions"
      originalBasis :=
        "Heightened tactile language ('pselaphesate me') may represent progressive materializing apologetics formulated to counter early Gnostic docetism rather than the earliest stratum."
      formalParameterTag := "history.resurrection.apologetic_materialization"
      isContested := true }

    -- Philo Logos, Nicaea 325, and Chalcedon 451: ontological continuity vs Hellenization
  , { readingId := "R.HIS.PHILO.MEDIATING_INSTRUMENT"
      sourceId := "SRC.HIS.PHILO.DEOP"
      label := "Philonic Logos as subordinate incorporeal intermediary precedent"
      originalBasis :=
        "Philo's 'theios logos' functions as an intelligible blueprint and mediating instrument ('deuteros theos') distinct from the supreme God, illustrating non-incarnate Second-Temple agency vocabulary."
      formalParameterTag := "hinge3.commissionedAgent.philonic_logos_precedent"
      isContested := true }
  , { readingId := "R.HIS.PHILO.INCARNATIONAL_RUPTURE"
      sourceId := "SRC.HIS.PHILO.DEOP"
      label := "Structural rupture between Philonic Logos and Christian Incarnation"
      originalBasis :=
        "Because Philo keeps the Logos strictly incorporeal and secondary, early Christian confession of a crucified incarnate Creator-Logos represents a conceptual discontinuity rather than Philonic assimilation."
      formalParameterTag := "hinge3.selfRevelation.incarnational_rupture"
      isContested := true }
  , { readingId := "R.HIS.NICAEA.EXPLICIT_ONTOLOGY"
      sourceId := "SRC.HIS.NICAEA.325"
      label := "Conciliar disambiguation of pre-existing Creator Christology"
      originalBasis :=
        "The clauses 'gennethenta ou poiethenta' and 'homoousion to patri' translate first-century divine-identity worship into unambiguous ontological boundaries against Arian subordinationism."
      formalParameterTag := "hinge3.selfRevelation.nicene_disambiguation"
      isContested := true }
  , { readingId := "R.HIS.NICAEA.HELLENISTIC_ESCALATION"
      sourceId := "SRC.HIS.NICAEA.325"
      label := "Fourth-century Hellenistic metaphysical escalation"
      originalBasis :=
        "Adopting non-biblical Greek substance terminology ('ousia', 'homoousios') under imperial sponsorship shifted early Jewish messianic agency into a later Platonic-metaphysical register."
      formalParameterTag := "hinge3.commissionedAgent.hellenistic_escalation"
      isContested := true }
  , { readingId := "R.HIS.CHALCEDON.NON_CONTRADICTORY_BOUNDS"
      sourceId := "SRC.HIS.CHALCEDON.451"
      label := "Negative boundary constraints for coherent two-natures predication"
      originalBasis :=
        "The four privative adverbs ('asynchytos, atreptos, adiairetos, achoristos') rule out substance confusion and split-subject bifurcation while indexing properties to respective natures in one hypostasis."
      formalParameterTag := "theology.incarnation.chalcedonian_bounds"
      isContested := true }
  , { readingId := "R.HIS.CHALCEDON.DUAL_PREDICATION_TENSION"
      sourceId := "SRC.HIS.CHALCEDON.451"
      label := "Unresolved metaphysical tension in simultaneous divine-human predication"
      originalBasis :=
        "Assigning mutually exclusive divine and finite predicates to a single personal subject leaves an unresolved conceptual antinomy despite apophatic conciliar guardrails."
      formalParameterTag := "theology.incarnation.dual_predication_tension"
      isContested := true }

    -- Patristic finality trilemma divergence (Universalism vs Conditionalism vs ECT)
  , { readingId := "R.HIS.ORIGEN.PEDAGOGICAL_APOKATASTASIS"
      sourceId := "SRC.HIS.ORIGEN.DEPRINC"
      label := "Pedagogical universal restoration preserving God-made substance"
      originalBasis :=
        "De Principiis 1.6.2 and 3.6.5 interpret final destruction as elimination of hostile will ('propositum et voluntas inimica') rather than annihilation of created substance, anticipating universal reconciliation."
      formalParameterTag := "finality.universal_restoration.origen_pedagogical"
      isContested := true }
  , { readingId := "R.HIS.GREGORYNYSSA.PRIVATION_RESTORATION"
      sourceId := "SRC.HIS.GREGORYNYSSA.DEANIMA"
      label := "Ontological privation argument for purifying restorative consummation"
      originalBasis :=
        "De Anima et Resurrectione (PG 46.101A, 148A) argues that because evil is finite non-being lacking independent subsistence, purifying refinement eventually exhausts evil and restores human nature to God."
      formalParameterTag := "finality.universal_restoration.nyssen_privation"
      isContested := true }
  , { readingId := "R.HIS.ARNOBIUS.CONDITIONAL_CESSATION"
      sourceId := "SRC.HIS.ARNOBIUS.ADVNAT"
      label := "Patristic conditional immortality and terminal cessation"
      originalBasis :=
        "Adversus Nationes 2.14 denies natural Platonic immortality ('mediae qualitatis') and describes final judgment as 'mors vera, nihil residui faciens' (true death leaving nothing behind)."
      formalParameterTag := "finality.conditional_immortality.arnobius_cessation"
      isContested := true }
  , { readingId := "R.HIS.AUGUSTINE.SYMMETRIC_ENDLESS_PENALTY"
      sourceId := "SRC.HIS.AUGUSTINE.DECD.21"
      label := "Classical Western symmetry argument for endless conscious punishment"
      originalBasis :=
        "De Civitate Dei 21.23 insists that parallel occurrences of 'aeternum' ('aionios') in Matthew 25:46 require unending conscious punishment symmetric with unending blessedness."
      formalParameterTag := "finality.endless_punishment.augustine_symmetry"
      isContested := true }

    -- Archaeological anchors and manuscript stemmatics vs copy-dependence bounds
  , { readingId := "R.HIS.TELDAN.DYNASTIC_CORROBORATION"
      sourceId := "SRC.HIS.TELDAN"
      label := "Extrabiblical confirmation of a historical Davidic dynasty"
      originalBasis :=
        "The ninth-century BCE Aramaic compound 'bytdwd' parallel to 'mlk ysr'l' anchors a historical Davidic royal lineage in Iron Age Judah while leaving monarchic scale to independent archaeological assessment."
      formalParameterTag := "history.archaeology.davidic_dynasty_anchor"
      isContested := false }
  , { readingId := "R.HIS.PILATE_STONE.PREFECT_TITLE"
      sourceId := "SRC.HIS.PILATE.STONE"
      label := "Primary epigraphic confirmation of Pilate's equestrian prefecture"
      originalBasis :=
        "The Caesarea limestone dedication '[Po]ntius Pilatus [Praef]ectus Iuda[eae]' directly verifies Pilate's historical office and exact first-century administrative title under Tiberius."
      formalParameterTag := "history.archaeology.pilate_prefect_anchor"
      isContested := false }
  , { readingId := "R.HIS.1QISAA.MACRO_STABILITY"
      sourceId := "SRC.HIS.DSS.1QISAA"
      label := "Millennial macro-level consonantal stability of Isaiah"
      originalBasis :=
        "The Great Isaiah Scroll, dated palaeographically to the second century BCE, agrees with the Leningrad Codex of 1008 CE across 66 divisions. This agreement bounds hypotheses of sweeping post-Christian textual alteration of messianic passages."
      formalParameterTag := "transmission.stemmatics.ot_macro_stability"
      isContested := false }
  , { readingId := "R.HIS.1QISAA.PLURIFORM_TEXT_STREAMS"
      sourceId := "SRC.HIS.DSS.1QISAA"
      label := "Second-Temple textual pluriformity prior to Masoretic standardization"
      originalBasis :=
        "Agreements of 1QIsa-a with 1QIsa-b and the Septuagint against MT (such as 'or' at Isaiah 53:11), plus fuller plene orthography, show multiple living text streams rather than monolithic uniformity."
      formalParameterTag := "transmission.stemmatics.ot_pluriform_streams"
      isContested := true }
  , { readingId := "R.HIS.P52.EARLY_SECOND_CENTURY"
      sourceId := "SRC.HIS.P52"
      label := "Early second-century terminus constraining Johannine composition"
      originalBasis :=
        "Traditional paleographic placement of P52 around c. 125 CE in provincial Egypt implies first-century composition and rapid Mediterranean diffusion of the Fourth Gospel."
      formalParameterTag := "transmission.stemmatics.p52_narrow_terminus"
      isContested := true }
  , { readingId := "R.HIS.P52.WIDE_SECOND_CENTURY_WINDOW"
      sourceId := "SRC.HIS.P52"
      label := "Methodologically wide paleographic window for P52"
      originalBasis :=
        "Nongbri (2020) identifies paleographic parallels in both the second and third centuries CE, leaving the latest plausible date open."
      formalParameterTag := "transmission.stemmatics.p52_wide_window"
      isContested := true }
  , { readingId := "R.HIS.P66P75.EARLY_ARCHETYPE_FIDELITY"
      sourceId := "SRC.HIS.P66.P75"
      label := "Textual continuity between P75 and Vaticanus"
      originalBasis :=
        "P75 and Vaticanus agree closely in their shared text, including the θεός reading at John 1:18. The interval over which their wording was transmitted depends on how the manuscripts and their antecedents are dated."
      formalParameterTag := "transmission.stemmatics.nt_archetype_fidelity"
      isContested := true }
  , { readingId := "R.HIS.P66P75.COPY_DEPENDENCE_BOUND"
      sourceId := "SRC.HIS.P66.P75"
      label := "Shared wording and the limits of inference about copying"
      originalBasis :=
        "P75 agrees closely with Vaticanus. That agreement alone cannot establish that a common exemplar predates 150 CE. Its place and date, the number of intervening copies and the independence of the narrators' informants each require separate evidence."
      formalParameterTag := "transmission.stemmatics.copy_dependence_bound"
      isContested := true }
  , { readingId := "R.HIS.SINAITICUS_VAT.EXPANSION_DETECTABILITY"
      sourceId := "SRC.HIS.SINAITICUS.VATICANUS"
      label := "Stemmatic detectability of later scribal expansions"
      originalBasis :=
        "Termination of Mark at 16:8 and omission of John 7:53-8:11 in both fourth-century pandects show that substantial later interpolations leave recoverable phylogenetic signatures across manuscript clades."
      formalParameterTag := "transmission.stemmatics.interpolation_detectability"
      isContested := true }
  ]

/-- All historical source identifiers are non-empty and pairwise distinct. -/
theorem historicalSources_valid : sourceIdsValid historicalSources = true := by
  decide

/-- All historical reading identifiers are unique, non-empty, and resolve to known sources. -/
theorem historicalReadings_valid :
    readingsValid historicalSources historicalReadings = true := by
  decide

/-- Exact counts for the historical source registry and its reading options. -/
theorem historicalSources_nonempty : historicalSources.length = 54 ∧ historicalReadings.length = 34 := by
  decide

end DDF.Sources
