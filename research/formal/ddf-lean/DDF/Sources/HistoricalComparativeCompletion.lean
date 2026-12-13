import DDF.Sources.Schema

/-!
# Historical, Archaeological, Papyrological, and Comparative-Philosophy Sources

Standalone registry extending the primary historical and comparative corpus with
39 primary witnesses across four domains:
- Biblical archaeology, Roman provincial chronology, and Qumran Deuteronomy scrolls.
- Pre-Nicene liturgical, patristic, papyrological, Aramaic, and ancient skeptical texts.
- Primary comparative worldview and philosophical benchmark texts.
- Egyptian and West Semitic inscriptions, excavated synagogues and burials,
  sanctuary healing accounts, and an Alexandrian canon list.

For texts presented in translation (including Egyptian, Moabite, Akkadian, French,
and Sanskrit), the record pairs the original script or scholarly romanization with
an English translation using `|` and assigns `.english`, following the
convention of `HistoricalExtended.lean`. Square brackets `[...]` mark epigraphic or
papyrological lacunae and restorations; unpreserved text is never fabricated.
-/

namespace DDF.Sources

/-- Thirty-nine primary historical, archaeological, Qumran, patristic, papyrological,
Aramaic, and comparative-philosophy witnesses. -/
def historicalComparativeSources : List SourceRecord :=
  [
    { id := "SRC.HISC.FEKHERIYE.KAI309"
      title := "Hadad-yisʿi's statue from Tell Fekheriye"
      payload := .historical
        { witness := "KAI 309, Aramaic face, lines 1, 12 and 15. Abou-Assaf, Bordreuil and Millard, La statue de Tell Fekheryé (1982)."
          dateRange := "Ninth century BCE, conventional palaeographic dating"
          language := .aramaic
          originalExcerpt := "דמותא זי הדיסעי … צלמ הדיסעי … דמותא זאת עבד"
          transliteration := "dmwtʾ zy hdysʿy … ṣlm hdysʿy … dmwtʾ zʾt ʿbd"
          transmissionNotes := "Old Aramaic and Akkadian occupy different faces of the same statue. The square-script transcription follows DEAPS, KAI 309. The three excerpts follow inscription order and preserve consonantal spelling." } },

    { id := "SRC.HISC.IRENAEUS.VISION.GROWTH"
      title := "Irenaeus on seeing God and the growth of an infant"
      payload := .historical
        { witness := "Adversus haereses IV.20.7 and IV.38.1-4, Sources chrétiennes 100, Latin version and Greek fragment at IV.38.1."
          dateRange := "Late second century CE"
          language := .latin
          originalExcerpt := "Gloria enim Dei vivens homo, vita autem hominis visio Dei. … infans enim fuit."
          transliteration := "Gloria enim Dei vivens homo, vita autem hominis visio Dei. … infans enim fuit."
          transmissionNotes := "The first clause is from IV.20.7. The second belongs to the feeding comparison in IV.38.1, where the Greek fragment reads νήπιος γὰρ ἦν (nēpios gar ēn). Sections 2-4 distinguish the capacity of the recipient from the power of the giver." } },

    { id := "SRC.HISC.IRENAEUS.LAW.CREATION"
      title := "Irenaeus on the law and the renewed creation"
      payload := .historical
        { witness := "Adversus haereses IV.13.1-4 and V.32.1, Latin version, Sources chrétiennes 100 and 153."
          dateRange := "Late second century CE"
          language := .latin
          originalExcerpt := "naturalia Legis … non dissolvit, sed extendit et implevit … in conditione hac, quae renovatur"
          transliteration := "naturalia Legis … non dissolvit, sed extendit et implevit … in conditione hac, quae renovatur"
          transmissionNotes := "The first two excerpts belong to IV.13.1 on the commandments in the Sermon on the Mount. The last comes from V.32.1 on the resurrection of the righteous in the creation in which they labored." } },

    { id := "SRC.HISC.THEOPHILUS.AUTOL2.25"
      title := "Theophilus on Adam's capacity for knowledge"
      payload := .historical
        { witness := "Ad Autolycum II.25, Greek text, PG 6, 1092-1093."
          dateRange := "Late second century CE"
          language := .greek
          originalExcerpt := "νήπιος ἦν … πρῶτον γάλακτι ἀνατρέφεται … ἐπὶ τὴν στερεὰν τροφὴν ἔρχεται"
          transliteration := "nēpios ēn … prōton galakti anatrephetai … epi tēn stereān trophēn erchetai"
          transmissionNotes := "Theophilus compares Adam's age to a child's transition from milk to solid food. The chapter first calls knowledge good when used appropriately." } },

    { id := "SRC.HISC.GREGORY.HOMOPIF.2.16"
      title := "Gregory of Nyssa on a royal dwelling and created likeness"
      payload := .historical
        { witness := "De hominis opificio II.1-2 and XVI, Greek text, PG 44."
          dateRange := "Late fourth century CE, shortly after Basil's death"
          language := .greek
          originalExcerpt := "βασίλειον καταγωγὴν τῷ μέλλοντι βασιλεύειν … ἐν τῷ ἀκτίστῳ καὶ τῷ κτιστῷ"
          transliteration := "basileion katagōgēn tōi mellonti basileuein … en tōi aktistōi kai tōi ktistōi"
          transmissionNotes := "II depicts the provision of the world for the human ruler. XVI locates a difference between archetype and image in uncreated and created being and describes mutability in the latter." } },

    { id := "SRC.HISC.BASIL.HEX9.6"
      title := "Basil on the divine address in Genesis 1:26"
      payload := .historical
        { witness := "Hexaemeron IX.6, Greek text, PG 29, 204-208."
          dateRange := "Fourth century CE"
          language := .greek
          originalExcerpt := "Ποιήσωμεν ἄνθρωπον κατ᾽ εἰκόνα ἡμετέραν"
          transliteration := "Poiēsōmen anthrōpon kat’ eikona hēmeteran"
          transmissionNotes := "Basil asks to whom the plural address is spoken and identifies the Son as the Father's living image. He reserves fuller exposition of human creation for another occasion." } },

    { id := "SRC.HISC.CHRYSOSTOM.1COR16"
      title := "Chrysostom on the saints judging the world and angels"
      payload := .historical
        { witness := "In epistulam I ad Corinthios homilia XVI, especially §3, PG 61, 133-134."
          dateRange := "Late fourth century CE"
          language := .greek
          originalExcerpt := "οἱ ἅγιοι τὸν κόσμον κρινοῦσιν … Οὐ γὰρ εἶπεν, Ἐφ᾽ ὑμῶν, ἀλλ᾽, Ἐν ὑμῖν"
          transliteration := "hoi hagioi ton kosmon krinousin … ou gar eipen, eph’ hymōn, all’, en hymin"
          transmissionNotes := "Expounding 1 Corinthians 6:2-3, Chrysostom contrasts the two prepositions, appeals to the queen of the South and Nineveh, and takes the angels in v. 3 as evil powers." } },

    { id := "SRC.HISC.AUGUSTINE.CIV20.22"
      title := "Augustine on judgment with Christ and the vision of God"
      payload := .historical
        { witness := "De civitate Dei XX.9 and XXII.29-30, Latin text, CCSL 48."
          dateRange := "Early fifth century CE, completed c. 426/427"
          language := .latin
          originalExcerpt := "iam nunc regnarent cum illo sancti eius … Ibi vacabimus et videbimus, videbimus et amabimus, amabimus et laudabimus."
          transliteration := "iam nunc regnarent cum illo sancti eius … Ibi vacabimus et videbimus, videbimus et amabimus, amabimus et laudabimus."
          transmissionNotes := "XX.9 distinguishes the saints' present reign and the church's seats of judgment from the final court. XXII.29 considers how the risen see God, and XXII.30 closes with seeing, loving and praising." } },
 -- ========================================================================
    -- A. Biblical Archaeology, Chronology, and Qumran Witnesses (6)
    -- ========================================================================
    { id := "SRC.HISC.KETEF.HINNOM"
      title := "Ketef Hinnom Silver Amulet Scrolls KH1 and KH2 (Priestly Blessing)"
      payload := .historical
        { witness :=
            "Ketef Hinnom silver plaques KH1 (lines 14-18) and KH2 (lines 5-12), Tomb 24, " ++
            "Jerusalem (Israel Museum IAA 1979-1010, 1979-1011; Barkay, Vaughn, Lundberg, and " ++
            "Zuckerman, BASOR 334, 2004, pp. 41-71)"
          dateRange :=
            "Late 7th to early 6th century BCE (ca. 600 BCE, late pre-exilic Paleo-Hebrew " ++
            "palaeography and Tomb 24 ceramic horizon)"
          language := .hebrew
          originalExcerpt :=
            "[י]ברך [יה]וה [ו]ישמרך יאר יה[וה] פניו א[ליך] ... וישם [לך] של[ו]ם"
          transliteration :=
            "[y]brk [yh]wh [w]ysmrk y'r yh[wh] pnyw '[lyk] ... wysm [lk] sl[w]m"
          transmissionNotes :=
            "Incised in Paleo-Hebrew script on two tiny rolled silver plaques excavated by " ++
            "Gabriel Barkay in 1979 and re-edited with high-resolution West Semitic Research " ++
            "imaging in BASOR 334 (2004). KH1 also preserves covenant-and-mercy wording " ++
            "echoing Deuteronomy 7:9 before the blessing, while KH2 presents a condensed " ++
            "apotropaic form of the Numbers 6:24-26 Priestly Blessing ending in peace (slwm). " ++
            "Square brackets reflect damaged areas in the silver surface." } }
  , { id := "SRC.HISC.MESHA.STELE"
      title := "Mesha Stele / Moabite Stone (Louvre AO 5066, KAI 181)"
      payload := .historical
        { witness :=
            "Mesha Basalt Stele from Dhiban (Dibon), lines 4-5 and 17-18 (Louvre AO 5066; " ++
            "KAI 181; Moabite transcribed in square script with English translation)"
          dateRange :=
            "ca. 840 BCE (Iron Age IIB, reign of King Mesha of Moab following Omri and Ahab)"
          language := .english
          originalExcerpt :=
            "עמרי מלך ישראל ויענו את מאב ימן רבן ... ואקח משם א[ת כ]לי יהוה ואסחב הם לפני כמש | " ++
            "Omri was king of Israel, and he oppressed Moab many days ... and I took from there " ++
            "the [ves]sels of YHWH and dragged them before Chemosh"
          transliteration :=
            "ʿmry mlk yśrʾl wyʿnw ʾt mʾb ymn rbn ... wʾqḥ mšm ʾ[t k]ly yhwh wʾsḥb hm lpny kmš | " ++
            "Omri was king of Israel, and he oppressed Moab many days ... and I took from there " ++
            "the [ves]sels of YHWH and dragged them before Chemosh"
          transmissionNotes :=
            "Discovered at Dhiban in 1868 and reconstructed from surviving basalt fragments and " ++
            "Charles Clermont-Ganneau's paper squeeze prior to its shattering. Line 18 provides " ++
            "one of the earliest extra-biblical attestations of the Tetragrammaton (YHWH) " ++
            "alongside Omri and Israel (lines 4-5). Because the stone breaks before the letters " ++
            "ly in line 17-18, some epigraphers restore ʾ[t ʾrʾ]ly ('altar-hearths') rather than " ++
            "ʾ[t k]ly ('vessels'). Moabite is a Northwest Semitic Canaanite language closely " ++
            "akin to Hebrew." } }
  , { id := "SRC.HISC.CYRUS.CYLINDER"
      title := "Cyrus Cylinder (BM 90920, Babylonian Restoration Policy)"
      payload := .historical
        { witness :=
            "Cyrus Barrel Cylinder from Babylon, lines 30-32 (British Museum BM 90920; " ++
            "Schaudig 2001; Finkel 2013; Akkadian transliteration with English translation)"
          dateRange :=
            "539 BCE (composed shortly after the Achaemenid entry into Babylon in October 539 BCE)"
          language := .english
          originalExcerpt :=
            "DINGIR.MEŠ a-ši-ib lìb-bi-šu₂-nu a-na aš₂-ri-šu₂-nu ú-ter-ma ú-šar-ma-a šu-bat " ++
            "da-ri₂-a-ta kul-lat UN.MEŠ-šu₂-nu ú-pa-ah-hi-ra-am-ma ú-te-er da-ad₂-mi-šu₂-un | " ++
            "I returned the gods who lived in them to their places and made permanent sanctuaries " ++
            "for them; I gathered all their peoples and returned them to their settlements"
          transliteration :=
            "DINGIR.MEŠ a-ši-ib lìb-bi-šu₂-nu a-na aš₂-ri-šu₂-nu ú-ter-ma ú-šar-ma-a šu-bat " ++
            "da-ri₂-a-ta kul-lat UN.MEŠ-šu₂-nu ú-pa-ah-hi-ra-am-ma ú-te-er da-ad₂-mi-šu₂-un | " ++
            "I returned the gods who lived in them to their places and made permanent sanctuaries " ++
            "for them; I gathered all their peoples and returned them to their settlements"
          transmissionNotes :=
            "Excavated at Babylon by Hormuzd Rassam in 1879 and joined with two Yale fragments " ++
            "(Finkel 2013). Important scope limitation: the Akkadian foundation inscription names " ++
            "Babylon, Ashur, Susa, Agade, Eshnunna, Zamban, Me-Turnu, Der, and the land of Guti " ++
            "under Marduk's patronage, and it never mentions Judah, Jerusalem, or YHWH. Its " ++
            "historical value for biblical comparison lies in confirming broader Achaemenid " ++
            "imperial policy of temple restoration and population repatriation." } }
  , { id := "SRC.HISC.GALLIO.DELPHI"
      title := "Gallio Inscription at Delphi (SIG^3 801D / FD III 4, 286)"
      payload := .historical
        { witness :=
            "Letter of Emperor Claudius to Delphi, Temple of Apollo limestone fragments " ++
            "(SIG^3 801D; Fouilles de Delphes III 4, 286; Plassart 1970; Oliver 1989 no. 31)"
          dateRange :=
            "52 CE (Claudius's 26th imperial acclamation, January to August 52 CE, anchoring " ++
            "Gallio's Achaian proconsulship to 51-52 CE)"
          language := .greek
          originalExcerpt :=
            "Τιβέρ[ιος Κλαύδιος Καῖσ]αρ Σ[εβαστ]ὸς Γ[ερμανικός ... αὐτοκράτωρ τ]ὸ κϛʹ ... " ++
            "[Λ(ούκιος) Ἰού]νιος Γαλλίων ὁ φ[ίλος] μου κα[ὶ ἀνθύ]πατος"
          transliteration :=
            "Tiber[ios Klaudios Kais]ar S[ebast]os G[ermanikos ... autokrator t]o 26 ... " ++
            "[L(oukios) Iou]nios Gallion ho ph[ilos] mou ka[i anthy]patos"
          transmissionNotes :=
            "Preserved in nine fragmentary limestone pieces housed at the Delphi Archaeological " ++
            "Museum and edited definitively by Andre Plassart (FD III 4, 286, 1970). The " ++
            "preserved numeral 26 (κϛʹ) for Claudius's imperatorial acclamation falls between " ++
            "January and August 52 CE. Although Plassart's revised join omits the earlier " ++
            "conjectural restoration 'of Achaia' after anthypatos, Delphi belonged to the " ++
            "senatorial province of Achaia, identifying Lucius Junius Gallio as proconsul of " ++
            "Achaia and providing the primary external chronological anchor for Acts 18:12 and " ++
            "Pauline chronology." } }
  , { id := "SRC.HISC.4QDEUTJ.32.8"
      title := "Qumran Scroll 4QDeut-j (4Q37), Deuteronomy 32:8 ('Sons of God')"
      payload := .historical
        { witness :=
            "4QDeut^j (4Q37), Column XII, fragment 34, line 14 (J. A. Duncan, DJD XIV, 1995, " ++
            "pp. 75-91), compared with Old Greek Rahlfs 848 (P.Fouad 266b)"
          dateRange :=
            "ca. 50 CE (mid-1st century CE Herodian script for 4Q37; P.Fouad 266b dated 1st " ++
            "century BCE)"
          language := .hebrew
          originalExcerpt :=
            "[למספר] בני אלוהים"
          transliteration :=
            "[lmspr] bny ʾlwhym"
          transmissionNotes :=
            "Critically, the Qumran Hebrew witness to Deuteronomy 32:8 is 4QDeut^j (4Q37), NOT " ++
            "4QDeut^q (4Q44, which preserves only Deut 32:37-43). In Col. XII frag. 34, 4Q37 " ++
            "attests plene 'bny ʾlwhym' ('sons of God'), agreeing with the 1st-century BCE Old " ++
            "Greek papyrus Rahlfs 848 (P.Fouad 266b, reading 'υἱῶν θεοῦ', adopted by Wevers in " ++
            "the Gottingen Septuagint) against later LXX codices ('ἀγγέλων θεοῦ') and the " ++
            "Masoretic Text ('בני ישראל', 'sons of Israel')." } }
  , { id := "SRC.HISC.4QDEUTQ.32.43"
      title := "Qumran Scroll 4QDeut-q (4Q44), Deuteronomy 32:43 (Expanded Song of Moses)"
      payload := .historical
        { witness :=
            "4QDeut^q (4Q44), fragment 5 ii, lines 6-7 for the opening cola " ++
            "(P. W. Skehan and E. Ulrich, DJD XIV, 1995, pp. 137-142)"
          dateRange :=
            "Late 1st century BCE to early 1st century CE (late Hasmonean or early Herodian hand)"
          language := .hebrew
          originalExcerpt :=
            "הרנינו שמים עמו והשתחוו לו כל אלהים כי דם בניו יקום ונקם ישיב לצריו ולמשנאיו ישלם " ++
            "ויכפר אדמת עמו"
          transliteration :=
            "hrnynw šmym ʿmw whštḥww lw kl ʾlhym ky dm bnyw yqwm wnqm yšyb lṣryw wlmśnʾyw yšlm " ++
            "wykpr ʾdmt ʿmw"
          transmissionNotes :=
            "4QDeut^q (4Q44) preserves only Deuteronomy 32:37-43 (it does not contain Deut 32:8, " ++
            "which is preserved in 4QDeut^j = 4Q37). In verse 43, line 6 reads הרנינו שמים עמו " ++
            "and line 7 reads והשתחוו לו כל אלהים. Its six-colon ending of verse 43 stands " ++
            "between the shorter four-colon Masoretic Text and the expanded eight-colon Greek " ++
            "Septuagint, supplying pre-Christian Hebrew corroboration for the heavenly-worship " ++
            "colon ('and bow down to him, all gods / divine beings') echoed in LXX Deut 32:43 " ++
            "and Hebrews 1:6." } }

    -- ========================================================================
    -- B. Pre-Nicene, Papyrological, Aramaic, and Ancient Skeptic Witnesses (6)
    -- ========================================================================
  , { id := "SRC.HISC.MELITO.PERIPASCHA"
      title := "Melito of Sardis, Peri Pascha 96 and 104 (Pre-Nicene Creator-Incarnation Liturgy)"
      payload := .historical
        { witness :=
            "Melito of Sardis, Peri Pascha (On Pascha), sections 96 and 104 (S. G. Hall, Oxford " ++
            "Early Christian Texts, 1979; P.Bodmer XIII and P.Chester Beatty XII)"
          dateRange := "ca. 160-170 CE (Quartodeciman Paschal homily at Sardis)"
          language := .greek
          originalExcerpt :=
            "ὁ κρεμάσας τὴν γῆν κρέμαται, ὁ πήξας τοὺς οὐρανοὺς πέπηκται, ὁ στηρίξας τὰ πάντα " ++
            "ἐπὶ ξύλου ἐστήρικται· ὁ δεσπότης παρύβρισται, ὁ θεὸς πεφόνευται ... οὗτός ἐστιν ὁ " ++
            "ποιήσας τὸν οὐρανὸν καὶ τὴν γῆν"
          transliteration :=
            "ho kremasas ten gen krematai, ho pexas tous ouranous pepektai, ho sterixas ta panta " ++
            "epi xylou esteriktai; ho despotes parybristai, ho theos pephoneutai ... houtos estin " ++
            "ho poiesas ton ouranon kai ten gen"
          transmissionNotes :=
            "Rediscovered in 20th-century Greek papyri (P.Chester Beatty XII / P.Mich. 5553, " ++
            "4th c.; P.Bodmer XIII, 3rd-4th c.) alongside Coptic, Syriac, Latin, and Georgian " ++
            "versions. Hall's critical edition reads the vivid present passive 'krematai' " ++
            "(often paraphrased with aorist 'ekremasthe') followed by perfect passives, directly " ++
            "identifying the crucified figure with the Creator of heaven and earth more than a " ++
            "century and a half before Nicaea." } }
  , { id := "SRC.HISC.MARTYRIUM.POLYCARPI"
      title := "Martyrdom of Polycarp 14.3 and 17.3 (Liturgical Worship Boundary)"
      payload := .historical
        { witness :=
            "Martyrium Polycarpi (Letter of the Smyrnaeans) 14.3 and 17.3 (M. W. Holmes, " ++
            "The Apostolic Fathers, 3rd ed., 2007; Eusebius, HE 4.15)"
          dateRange :=
            "ca. 155-160 CE (traditional Smyrnaean letter shortly after Polycarp's death; " ++
            "later 3rd-century redactional hypotheses also debated)"
          language := .greek
          originalExcerpt :=
            "διʼ οὗ σοὶ σὺν αὐτῷ καὶ πνεύματι ἁγίῳ δόξα καὶ νῦν καὶ εἰς τοὺς μέλλοντας αἰῶνας ... " ++
            "τοῦτον μὲν γὰρ υἱὸν ὄντα τοῦ θεοῦ προσκυνοῦμεν, τοὺς δὲ μάρτυρας ὡς μαθητὰς καὶ " ++
            "μιμητὰς τοῦ κυρίου ἀγαπῶμεν"
          transliteration :=
            "di' hou soi syn auto kai pneumati hagio doxa kai nyn kai eis tous mellontas aionas " ++
            "... touton men gar huion onta tou theou proskynoumen, tous de martyras hos mathetas " ++
            "kai mimetas tou kyriou agapomen"
          transmissionNotes :=
            "Transmitted in Greek minuscule codices (including Moscow Synod. 159 and Jerusalem " ++
            "Sepulcri 1), an early Latin translation, and extensive excerpts in Eusebius " ++
            "(HE 4.15). Section 14.3 offers a triadic doxology in Polycarp's final prayer, while " ++
            "17.3 draws an explicit lexical boundary between cultic worship (proskyneo) given to " ++
            "Christ as Son of God and affection (agapao) given to honored human martyrs." } }
  , { id := "SRC.HISC.CELSUS.CONTRA"
      title := "Celsus, Alethes Logos in Origen's Contra Celsum (Pagan Philosophical Critique)"
      payload := .historical
        { witness :=
            "Celsus, Alethes Logos (True Doctrine), excerpts preserved in Origen, Contra Celsum " ++
            "2.55, 4.14, and 5.14 (M. Borret, SC 132-227; M. Marcovich, Brill 2001)"
          dateRange :=
            "ca. 177-180 CE (Celsus's original treatise, preserved via Origen's reply ca. 248 CE)"
          language := .greek
          originalExcerpt :=
            "τίς τοῦτο εἶδε; γυνὴ πάροιστρος, ὥς φατε ... ὁ θεὸς ἀγαθός ἐστι καὶ καλὸς καὶ " ++
            "εὐδαίμων ... εἰ δὴ ἐς ἀνθρώπους κάτεισι, μεταβολῆς αὐτῷ δεῖ ... ἀτεχνῶς σκωλήκων " ++
            "ἡ ἐλπίς"
          transliteration :=
            "tis touto eide? gyne paroistros, hos phate ... ho theos agathos estin kai kalos kai " ++
            "eudaimon ... ei de es anthropous kateisi, metaboles auto dei ... atechnos skolekon " ++
            "he elpis"
          transmissionNotes :=
            "Celsus's treatise survives solely through extensive verbatim quotations in Origen's " ++
            "Contra Celsum (principal Greek witness Codex Vaticanus graecus 386, 13th c., " ++
            "supplemented by the 6th-7th c. Tura Papyrus). Represents the strongest surviving " ++
            "second-century pagan Middle-Platonic philosophical critique of Christian " ++
            "incarnation (4.14), miracles, eyewitness resurrection testimony (2.55), and bodily " ++
            "resurrection ('the hope of worms', 5.14)." } }
  , { id := "SRC.HISC.P45"
      title := "Papyrus P45 (Chester Beatty I + Vienna Leaf: Suspension IH and Staurogram)"
      payload := .historical
        { witness :=
            "P45 (P.Chester Beatty I, Dublin, at Luke 14:27; P.Vindob. G 31974, Austrian " ++
            "National Library, Vienna, at Matthew 26:2; Kenyon 1933; Roth 2014; Hurtado 2006)"
          dateRange := "ca. 250 CE (mid-3rd century CE paleographic dating)"
          language := .greek
          originalExcerpt :=
            "ΙΗ ... σταυρωθῆναι (⳨ at Matt 26:2) ... σταυρὸν (⳨ at Luke 14:27)"
          transliteration :=
            "IE (two-letter suspended nomen sacrum for Iesous) ... staurothenai (with tau-rho " ++
            "staurogram at Matt 26:2) ... stauron (with tau-rho staurogram at Luke 14:27)"
          transmissionNotes :=
            "Thirty surviving leaves of a single-column early four-Gospel-plus-Acts codex, with " ++
            "28 leaves in Dublin and the Matthew 25:41-26:39 leaf in Vienna (P.Vindob. G 31974). " ++
            "P45 consistently employs the archaic two-letter suspended nomen sacrum ΙΗ for Jesus " ++
            "and embeds the superimposed tau-rho staurogram (⳨) inside contracted forms of " ++
            "stauroo at Matt 26:2 and stauros at Luke 14:27 (confirmed in detail by Dieter T. " ++
            "Roth 2014 and analyzed by Larry Hurtado 2006)." } }
  , { id := "SRC.HISC.PEGERTON2"
      title := "Papyrus Egerton 2 (P.Lond.Christ. 1 + P.Koln VI 255: Early Nomina Sacra)"
      payload := .historical
        { witness :=
            "P.Egerton 2 (British Library, P.Lond.Christ. 1) joined with P.Koln VI 255 " ++
            "(University of Cologne), Fragments 1-2 (Bell and Skeat 1935; Gronewald 1987; " ++
            "Nicklas 2009)"
          dateRange :=
            "ca. 150-200 CE (Bell and Skeat proposed mid-2nd century; Gronewald and P.Koln VI " ++
            "255 favor ca. 200 CE)"
          language := .greek
          originalExcerpt :=
            "ἐραυνᾶτε τὰς γραφάς, ἐν αἷς ὑμεῖς δοκεῖτε ζωὴν ἔχειν· ἐκεῖναί εἰσιν αἱ μαρτυροῦσαι " ++
            "περὶ ἐμοῦ ... [nomina sacra: ΘΣ, ΚΣ, ΙΗ, ΠΡΣ, ΜΩ, ΗΣ]"
          transliteration :=
            "eraunate tas graphas, en hais hymeis dokeite zoen echein; ekeinai eisin hai " ++
            "martyrousai peri emou ... [nomina sacra: ThS, KS, IE, PRS, MO, ES]"
          transmissionNotes :=
            "Extra-canonical Greek Gospel codex preserving four brief narratives parallel to " ++
            "Johannine and Synoptic traditions. Its scribe consistently marks core Christian " ++
            "nomina sacra with supralinear strokes, including ΘΣ (Theos), ΚΣ (Kyrios), ΙΗ " ++
            "(suspended Iesous), and ΠΡΣ (Patros, 'Father'), while also extending unusual " ++
            "suspensions to biblical figures ΜΩ (Moses) and ΗΣ (Isaiah), illustrating both " ++
            "early standardization and transitional experimentation." } }
  , { id := "SRC.HISC.TARGUM.NEOFITI.MEMRA"
      title := "Targum Neofiti 1, Genesis 1:3 and Exodus 12:42 (Aramaic Memra of the Lord)"
      payload := .historical
        { witness :=
            "Codex Vaticanus Neofiti 1, Genesis 1:3 and Exodus 12:42 (Poem of the Four Nights), " ++
            "edited by A. Diez Macho (CSIC, 1968-1979); trans. M. McNamara (Aramaic Bible 1A, 2)"
          dateRange :=
            "Manuscript copied 1504 CE in Rome for Egidio da Viterbo; Palestinian Aramaic " ++
            "targumic tradition generally dated 2nd to 4th century CE with earlier oral roots"
          language := .aramaic
          originalExcerpt :=
            "ואמר ממרא דיי יהוי נהור והות נהור כגזירת ממריה ... ליליא קדמיא כד אתגלי י״י על " ++
            "עלמא למבריה יתיה ... וממריה די״י והוה נהורא ונהר"
          transliteration :=
            "wʾmr mmrʾ dyy yhwy nhwr whwt nhwr kgzyrt mmryh ... lylyʾ qdmyʾ kd ʾtgly yyy ʿl " ++
            "ʿlmʾ lmbryh ytyh ... wmmryh dyyy whwh nhwrʾ wnhr"
          transmissionNotes :=
            "Rediscovered in the Vatican Library by Alejandro Diez Macho in 1956, Neofiti 1 " ++
            "preserves a complete Palestinian Targum to the Pentateuch in Jewish Palestinian " ++
            "Aramaic. Both Genesis 1:3 and the Exodus 12:42 Poem of the Four Nights speak of " ++
            "the Memra ('Word') of the Lord acting in creation and shining as light, providing " ++
            "a major Jewish Aramaic comparator for Johannine Logos mediation while requiring " ++
            "caution regarding manuscript date and the difference between reverential " ++
            "periphrasis and distinct personal hypostasis." } }

    -- ========================================================================
    -- C. Comparative Worldview Primary Philosophy Texts (6)
    -- ========================================================================
  , { id := "SRC.HISC.SPINOZA.ETHICS"
      title := "Baruch Spinoza, Ethics Part I, Propositions 29 and 33 (Modal Necessitarianism)"
      payload := .historical
        { witness :=
            "Benedictus de Spinoza, Ethica ordine geometrico demonstrata, Pars I, Propositio " ++
            "XXIX and Propositio XXXIII (C. Gebhardt, Spinoza Opera, Vol. II, 1925)"
          dateRange := "1677 CE (published posthumously in Opera Posthuma, Amsterdam)"
          language := .latin
          originalExcerpt :=
            "In rerum natura nullum datur contingens, sed omnia ex necessitate divinae naturae " ++
            "determinata sunt ad certo modo existendum, et operandum ... Res nullo alio modo, " ++
            "neque alio ordine a Deo produci potuerunt, quam productae sunt."
          transliteration :=
            "In rerum natura nullum datur contingens, sed omnia ex necessitate divinae naturae " ++
            "determinata sunt ad certo modo existendum, et operandum ... Res nullo alio modo, " ++
            "neque alio ordine a Deo produci potuerunt, quam productae sunt."
          transmissionNotes :=
            "Printed from Spinoza's Latin manuscript in the 1677 Opera Posthuma and established " ++
            "critically by Carl Gebhardt (normalized spelling 'et' for '&' and 'ae' for 'æ'). " ++
            "Propositions 29 and 33 formulate the classic philosophical benchmark of strict " ++
            "substance monism and modal necessitarianism, collapsing possible worlds into a " ++
            "single necessary emanation of divine nature." } }
  , { id := "SRC.HISC.LEIBNIZ.THEODICY"
      title := "Gottfried Wilhelm Leibniz, Theodicy and Monadology (PSR and Optimal World)"
      payload := .historical
        { witness :=
            "G. W. Leibniz, Essais de Theodicee § 8 and Monadologie §§ 32, 53-55 (C. I. " ++
            "Gerhardt, Die philosophischen Schriften, Vol. VI, 1885; French with English)"
          dateRange :=
            "1710 CE (Essais de Theodicee, Amsterdam) and 1714 CE (Monadologie, composed in Vienna)"
          language := .english
          originalExcerpt :=
            "Et celui de la raison suffisante, en vertu duquel nous considérons qu'aucun fait ne " ++
            "sauroit se trouver vrai ou existant ... sans qu'il y ait une raison suffisante " ++
            "pourquoi il en soit ainsi et non pas autrement ... Et c'est ce qui est la cause de " ++
            "l'existence du meilleur | And that of sufficient reason, by virtue of which we " ++
            "consider that no fact can be real or existing without a sufficient reason why it " ++
            "should be thus and not otherwise ... And this is the cause of the existence of the " ++
            "best"
          transliteration :=
            "Et celui de la raison suffisante, en vertu duquel nous considerons qu'aucun fait ne " ++
            "sauroit se trouver vrai ou existant ... sans qu'il y ait une raison suffisante " ++
            "pourquoi il en soit ainsi et non pas autrement ... Et c'est ce qui est la cause de " ++
            "l'existence du meilleur | And that of sufficient reason, by virtue of which we " ++
            "consider that no fact can be real or existing without a sufficient reason why it " ++
            "should be thus and not otherwise ... And this is the cause of the existence of the " ++
            "best"
          transmissionNotes :=
            "French text follows C. I. Gerhardt's edition of the Monadologie (GP VI, pp. 612, " ++
            "615-616), paired with Essais de Theodicee § 8 ('s'il n'y avoit pas le meilleur " ++
            "(optimum) parmi tous les mondes possibles, Dieu n'en auroit produit aucun'). " ++
            "Provides the classic rationalist benchmark uniting the Principle of Sufficient " ++
            "Reason with best-of-all-possible-worlds theodicy." } }
  , { id := "SRC.HISC.SANKARA.BSB"
      title := "Adi Sankara, Brahmasutrabhashya I.1.1-2 (Advaita Non-Dualism)"
      payload := .historical
        { witness :=
            "Adi Sankara, Brahmasutrabhashya (Sarirakamimamsabhashya), Adhyasabhashya and " ++
            "I.1.1-2 (Anandasrama Sanskrit Series; trans. G. Thibaut / Swami Gambhirananda; " ++
            "Sanskrit with English)"
          dateRange := "ca. 8th century CE (commonly dated ca. 700-750 or 788-820 CE)"
          language := .english
          originalExcerpt :=
            "अस्यानर्थहेतोः प्रहाणायात्मैकत्वविद्याप्रतिपत्तये सर्वे वेदान्ता आरभ्यन्ते । " ++
            "अथातो ब्रह्मजिज्ञासा । जन्माद्यस्य यतः | For the removal of this cause of evil, for " ++
            "attaining the knowledge of the unity of the Self, all the Vedanta texts are " ++
            "commenced. Now, therefore, the inquiry into Brahman. (Brahman is that) from which " ++
            "the origin, sustenance, and dissolution of this universe proceed."
          transliteration :=
            "asyānarthahetoḥ prahāṇāyātmaikatvavidyāpratipattaye sarve vedāntā ārabhyante. " ++
            "athāto brahmajijñāsā. janmādyasya yataḥ | For the removal of this cause of evil, " ++
            "for attaining the knowledge of the unity of the Self, all the Vedanta texts are " ++
            "commenced. Now, therefore, the inquiry into Brahman. (Brahman is that) from which " ++
            "the origin, sustenance, and dissolution of this universe proceed."
          transmissionNotes :=
            "Quotes Sankara's programmatic conclusion to the Adhyasabhashya introducing sutra " ++
            "I.1.1 together with Badarayana's opening aphorisms I.1.1-2 commented on by Sankara. " ++
            "Scholarly attribution note: the famous summary maxim 'brahma satyam jagan mithya, " ++
            "jivo brahmaiva naparah' ('Brahman is real, the world is apparent, the individual " ++
            "soul is none other than Brahman') distills Advaita teaching from later didactic " ++
            "works attributed to Sankara (such as Brahmajnanavalimala) rather than appearing " ++
            "verbatim in Brahmasutrabhashya I.1.1-2." } }
  , { id := "SRC.HISC.MOLINA.CONCORDIA"
      title := "Luis de Molina, Concordia Part IV, Disputation 52 (Scientia Media)"
      payload := .historical
        { witness :=
            "Luis de Molina, Liberi arbitrii cum gratiae donis, divina praescientia, " ++
            "providentia, praedestinatione et reprobatione Concordia, Pars IV, Disputatio 52, " ++
            "sec. 9 (Lisbon 1588; critical ed. J. Rabeneck, Ona/Madrid 1953; trans. A. J. Freddoso 1988)"
          dateRange := "1588 CE (first edition Lisbon; revised Antwerp 1595)"
          language := .latin
          originalExcerpt :=
            "Tertiam denique mediam scientiam, qua ex altissima et inscrutabili comprehensione " ++
            "cuiusque liberi arbitrii in sua essentia intuitus est, quid pro sua innata " ++
            "libertate, si in hoc vel illo vel etiam infinitis rerum ordinibus collocaretur, " ++
            "acturum esset, cum tamen posset, si vellet, facere reipsa oppositum."
          transliteration :=
            "Tertiam denique mediam scientiam, qua ex altissima et inscrutabili comprehensione " ++
            "cuiusque liberi arbitrii in sua essentia intuitus est, quid pro sua innata " ++
            "libertate, si in hoc vel illo vel etiam infinitis rerum ordinibus collocaretur, " ++
            "acturum esset, cum tamen posset, si vellet, facere reipsa oppositum."
          transmissionNotes :=
            "Latin text follows Johannes Rabeneck's critical edition of the 1595 revised " ++
            "Concordia (Disputatio 52, n. 9). Distinguishes middle knowledge (scientia media) " ++
            "between natural knowledge of necessary truths and free knowledge of decreed " ++
            "actualities, anchoring modern philosophical debate over counterfactuals of " ++
            "creaturely freedom and divine providence." } }
  , { id := "SRC.HISC.WHITEHEAD.PR"
      title := "Alfred North Whitehead, Process and Reality Part V, Section II (Dipolar Theism)"
      payload := .historical
        { witness :=
            "Alfred North Whitehead, Process and Reality: An Essay in Cosmology, Part V, " ++
            "Section II ('God and the World'), Corrected Edition (D. R. Griffin and D. W. " ++
            "Sherburne, Free Press, 1978, pp. 345-346; orig. Macmillan 1929, p. 526)"
          dateRange := "1929 CE (Gifford Lectures 1927-1928; corrected edition 1978)"
          language := .english
          originalExcerpt :=
            "He does not create the world, he saves it: or, more accurately, he is the poet of " ++
            "the world, with tender patience leading it by his vision of truth, beauty, and " ++
            "goodness."
          transliteration :=
            "He does not create the world, he saves it: or, more accurately, he is the poet of " ++
            "the world, with tender patience leading it by his vision of truth, beauty, and " ++
            "goodness."
          transmissionNotes :=
            "Wording verified against the Griffin and Sherburne corrected edition (p. 346, " ++
            "corresponding to 1929 edition p. 526). Part V, Section II develops Whitehead's " ++
            "dipolar conception of God's primordial and consequent natures, rejecting coercive " ++
            "imperial omnipotence and creatio ex nihilo in favor of persuasive creative lure " ++
            "and sympathetic reception of actual occasions." } }
  , { id := "SRC.HISC.PARFIT.SCANLON"
      title := "Derek Parfit, Reasons and Persons Part III, and T. M. Scanlon, What We Owe to Each Other"
      payload := .historical
        { witness :=
            "Derek Parfit, Reasons and Persons, Part III (Oxford University Press, 1984, " ++
            "pp. 215-217, 262) | T. M. Scanlon, What We Owe to Each Other (Harvard University " ++
            "Press, 1998, pp. 4, 153, 229-230)"
          dateRange := "1984 CE (Parfit) and 1998 CE (Scanlon)"
          language := .english
          originalExcerpt :=
            "What fundamentally matters is Relation R, with any cause. | An act is wrong if its " ++
            "performance under the circumstances would be disallowed by any set of principles " ++
            "for the general regulation of behaviour that no one could reasonably reject ... " ++
            "the justifiability of a moral principle depends only on various individuals' " ++
            "reasons for objecting to that principle and alternatives to it."
          transliteration :=
            "What fundamentally matters is Relation R, with any cause. | An act is wrong if its " ++
            "performance under the circumstances would be disallowed by any set of principles " ++
            "for the general regulation of behaviour that no one could reasonably reject ... " ++
            "the justifiability of a moral principle depends only on various individuals' " ++
            "reasons for objecting to that principle and alternatives to it."
          transmissionNotes :=
            "Pairs two foundational contemporary analytic benchmarks separated by '|'. Parfit's " ++
            "Part III challenges strict numerical identity through psychological-continuity " ++
            "and branching fission thought experiments (Relation R), while Scanlon's " ++
            "contractualism articulates non-aggregative moral justification based on individual " ++
            "reasonable rejectability rather than utilitarian summation of benefits." } }

    -- ========================================================================
    -- D. Ancient Inscriptions, Excavated Sites, and Canon Lists (10)
    -- ========================================================================
  , { id := "SRC.HISC.SOLEB.SHASU.YHW"
      title := "The Shasu of YHW in the temple of Amenhotep III at Soleb"
      payload := .historical
        { witness := "Temple of Amenhotep III, Soleb, Nubia, hypostyle hall, column IV, topographical name ring (Schiff Giorgini et al., Soleb V)"
          dateRange := "14th century BCE, reign of Amenhotep III (ca. 1400 BCE in round numbers)"
          language := .english
          originalExcerpt := "t3 š3św yhw3 | land of the Shasu of YHW"
          transliteration := "t3 š3św yhw3 | land of the Shasu of YHW"
          transmissionNotes :=
            "The hieroglyphic ring places yhw3 in a list of Shasu lands. The geographical setting " ++
            "allows a place-name, possibly formed from a tribal or divine name. Identifying it " ++
            "with the biblical name YHWH depends on that further inference." } }
  , { id := "SRC.HISC.MERNEPTAH.STELE"
      title := "Merneptah's victory stele, line 27"
      payload := .historical
        { witness := "Cairo CG 34025 (JE 31408), victory hymn of Merneptah from Thebes, line 27 (Niccacci, La Stèle d'Israël, 1997, p. 64)"
          dateRange := "Year five of Merneptah, ca. 1208/1207 BCE"
          language := .english
          originalExcerpt := "Ysr3r fk(w) bn prt.f | Israel is laid waste, its seed is not"
          transliteration := "Ysr3r fk(w) bn prt.f | Israel is laid waste, its seed is not"
          transmissionNotes :=
            "The scribe marks Israel with a people determinative and marks neighboring " ++
            "city-states as places. Hasel (BASOR 296, " ++
            "1994) takes prt as grain in a campaign report. Rainey (IEJ 51, 2001) reads offspring." } }
  , { id := "SRC.HISC.DEIR.ALLA.BALAAM"
      title := "Balaam son of Beor and the divine assembly at Deir 'Alla"
      payload := .historical
        { witness := "Tell Deir 'Alla, Jordan Valley, ink on wall plaster, Combination I (Hoftijzer and van der Kooij, Aramaic Texts from Deir 'Alla, 1976)"
          dateRange := "Iron Age II, ca. 825-800 BCE"
          language := .aramaic
          originalExcerpt := "לבלעם בר בער ... פעלת אלהן ... שדין מועד"
          transliteration := "lblʿm br bʿr ... pʿlt ʾlhn ... šdyn mwʿd"
          transmissionNotes :=
            "The editors assembled the broken plaster into combinations. Combination I names " ++
            "Balaam son of Beor and recounts a council of divine beings. The first edition " ++
            "classified the local West Semitic dialect as Aramaic. The plural šdyn (shaddayin) " ++
            "supplies a cognate for comparison with Hebrew Shaddai." } }
  , { id := "SRC.HISC.KUNTILLET.AJRUD"
      title := "Blessings from Kuntillet Ajrud (Horvat Teman)"
      payload := .historical
        { witness := "Pithos A (3.1), Pithos B (3.6), and benchroom wall plaster (4.1.1), in Ahituv, Eshel, and Meshel, Kuntillet 'Ajrud (IES, 2012)"
          dateRange := "Ca. 800 BCE. Comparative tomb inscription at Khirbet el-Qom, ca. 750-700 BCE."
          language := .hebrew
          originalExcerpt := "ליהוה שמרן ולאשרתה ... ליהוה תמן ולאש[רת]ה"
          transliteration := "lyhwh šmrn wlʾšrth ... lyhwh tmn wlʾš[rt]h"
          transmissionNotes :=
            "The excerpts are from 3.1 and 3.6 respectively. Pithos A invokes YHWH of Samaria " ++
            "and his ʾăšērâ, Pithos B YHWH of Teman and his ʾăšērâ. Fragmentary plaster 4.1.1 " ++
            "comes from the benchroom doorway. Khirbet el-Qom provides a separate Judahite " ++
            "comparison for the blessing. The referent of the suffixed noun is disputed." } }
  , { id := "SRC.HISC.ELEPHANTINE.PAPYRI"
      title := "The YHW temple petition and donation account from Elephantine"
      payload := .historical
        { witness := "Porten and Yardeni, Textbook of Aramaic Documents (TAD A4.7, Berlin P.13495, and TAD C3.15, Berlin P.13488A+B)"
          dateRange := "407 BCE petition and ca. 400 BCE temple donation list, Persian Egypt"
          language := .aramaic
          originalExcerpt := "אגורא זי יהו אלהא ... | ליהו ... לאשמביתאל ... לענתביתאל"
          transliteration := "ʾgwrʾ zy yhw ʾlhʾ ... | lyhw ... lʾšmbytʾl ... lʿntbytʾl"
          transmissionNotes :=
            "The petition asks Bagavahya, governor of Judah, for support in rebuilding the " ++
            "temple of YHW at Elephantine. The separate account records silver apportioned to " ++
            "YHW, Eshembethel, and Anathbethel. Each side of the divider quotes its own papyrus." } }
  , { id := "SRC.HISC.THEODOTOS.SYNAGOGUE"
      title := "Theodotos synagogue dedication from Jerusalem"
      payload := .historical
        { witness := "CIIP I.1 no. 9, Greek limestone plaque from the City of David, Jerusalem"
          dateRange := "Late Second Temple period, before 70 CE"
          language := .greek
          originalExcerpt := "ᾠκοδόμησε τὴν συναγωγὴν εἰς ἀν[άγν]ωσ[ιν] νόμου καὶ εἰς [δ]ιδαχ[ὴ]ν ἐντολῶν, καὶ τ[ὸ]ν ξενῶνα"
          transliteration := "ōikodomēse tēn synagōgēn eis an[agn]ōs[in] nomou kai eis [d]idach[ē]n entolōn, kai t[o]n xenōna"
          transmissionNotes :=
            "The dedication names Theodotos, son of Vettenos, priest and synagogue head. " ++
            "He records building a synagogue for reading the Law and teaching the commandments, " ++
            "with lodging for visitors from abroad." } }
  , { id := "SRC.HISC.YEHOHANAN.HEELBONE"
      title := "Yehohanan's nailed heel bone and family ossuary"
      payload := .historical
        { witness := "Giv'at ha-Mivtar tomb, Jerusalem, inscribed ossuary and right calcaneus (Zias and Sekeles, IEJ 35, 1985, pp. 22-27)"
          dateRange := "First century CE, Roman Judea"
          language := .hebrew
          originalExcerpt := "יהוחנן"
          transliteration := "yhwḥnn"
          transmissionNotes :=
            "The name is on the ossuary. The evidence for crucifixion is the iron nail still " ++
            "passing through the right heel bone among the remains. Its recovery in a family " ++
            "tomb documents secondary burial for this crucified man." } }
  , { id := "SRC.HISC.MAGDALA.SYNAGOGUES"
      title := "The first-century synagogues at Magdala (Migdal), Galilee"
      payload := .historical
        { witness :=
            "Zapata-Meza, Garza Díaz-Barriga, and Sanz-Rincón, 'Atiqot 90 (2018), pp. 83-126, " ++
            "DOI:10.70967/2948-040X.1829 (settlement excavations). Avshalom-Gorni, Najar, and " ++
            "Talgam, Ancient Synagogues Revealed 1981-2022 (IES, 2023), pp. 78-88 (northern " ++
            "synagogue). University of Haifa, Migdal excavations report (2022, second synagogue)."
          dateRange := "First century CE, late Second Temple period"
          language := .english
          originalExcerpt := "a relief of a seven-branched candelabra (Menorah)"
          transliteration := "a relief of a seven-branched candelabra (Menorah)"
          transmissionNotes :=
            "The English excerpt describes the carving on the Magdala Stone in the University " ++
            "of Haifa excavation announcement. The stone came from the synagogue uncovered in " ++
            "2009. Excavation in 2021 identified a second synagogue elsewhere in the town." } }
  , { id := "SRC.HISC.EPIDAURUS.IAMATA"
      title := "The iamata of the sanctuary of Asclepius at Epidaurus"
      payload := .historical
        { witness := "IG IV^2 1, 121-124, four Greek healing stelae (L. R. LiDonnici, The Epidaurian Miracle Inscriptions, 1995)"
          dateRange := "Fourth century BCE"
          language := .greek
          originalExcerpt := "[ἰά]ματα τοῦ Ἀπόλλωνος καὶ τοῦ Ἀσκλαπιοῦ"
          transliteration := "[ia]mata tou Apollōnos kai tou Asklapiou"
          transmissionNotes :=
            "The heading on Stele A introduces healings of Apollo and Asclepius. The surviving " ++
            "stelae preserve roughly seventy cases edited for display by the sanctuary priests. " ++
            "Stele A, case 4, tells of Ambrosia's recovery of sight. Stele B, case 22 in the " ++
            "continuous numbering, relates Hermon's relapse after he withheld his offering " ++
            "and his recovery on returning to the sanctuary." } }
  , { id := "SRC.HISC.ATHANASIUS.FESTAL39"
      title := "Athanasius of Alexandria, Festal Letter 39"
      payload := .historical
        { witness := "Festal Letter 39, §§4-7 (Greek excerpt, PG 26, and Coptic fragments, including the fragment edited by David Brakke, HTR 103, 2010)"
          dateRange := "367 CE"
          language := .greek
          originalExcerpt := "Ἱερεμίας, καὶ σὺν αὐτῷ Βαρούχ, Θρῆνοι, Ἐπιστολή ... Εὐαγγέλια τέσσαρα ... Ἰωάννου Ἀποκάλυψις"
          transliteration := "Hieremias, kai syn autōi Barouch, Thrēnoi, Epistolē ... Euangelia tessara ... Iōannou Apokalypsis"
          transmissionNotes :=
            "The Greek excerpt preserves both canon lists and the books appointed for reading " ++
            "to newcomers. Coptic fragments preserve more of the letter's setting. The New " ++
            "Testament list runs from the four Gospels through Revelation, with Hebrews among " ++
            "the fourteen letters counted under Paul." } }
  , { id := "SRC.HISC.ATHANASIUS.DEINC17"
      title := "Athanasius of Alexandria, De Incarnatione Verbi §§2-5, 17.1-2 (Essence Outside, Power In All)"
      payload := .historical
        { witness := "Athanasius of Alexandria, De Incarnatione Verbi §§2-5, 17.1-2 (PG 25 / Thomson edition)"
          dateRange := "c. 318-337 CE"
          language := .greek
          originalExcerpt :=
            "ἐξ οὐκ ὄντων (§3) ... ἐκτὸς μέν ἐστι τοῦ παντὸς κατ’ οὐσίαν, ἐν πᾶσι δέ ἐστι ταῖς ἑαυτοῦ δυνάμεσι (§17.1) ... ἐζωοποίει καὶ τὰ ὅλα (§17.2)"
          transliteration :=
            "ex ouk ontōn (§3) ... ektos men esti tou pantos kat' ousian, en pasi de esti tais heautou dynamesi (§17.1) ... ezōopoiei kai ta hola (§17.2)"
          transmissionNotes :=
            "Section 3 asserts creation from things that are not (ἐξ οὐκ ὄντων) through the Word. " ++
            "Section 17.1 states verbatim that the Word is outside the whole in respect of essence " ++
            "and in all things by his own powers; §17.2 applies this to the Incarnation, affirming " ++
            "that while giving life to his human body the Word was also giving life to the universe." } }
  , { id := "SRC.HISC.BASIL.HEX5"
      title := "Basil of Caesarea, Homilies on the Hexaemeron V.1 and IX.2 (Enduring Natural Law of Creation)"
      payload := .historical
        { witness := "Basil of Caesarea, Homiliae in Hexaemeron V.1 (on Gen 1:11) and IX.2 (on Gen 1:24), SC 26 bis"
          dateRange := "c. 370-379 CE"
          language := .greek
          originalExcerpt :=
            "οἷον νόμος τις ἐγένετο φύσεως, καὶ ἐναπέμεινε τῇ γῇ (V.1) ... ἡ φύσις τῶν ὄντων ἑνὶ προστάγματι κινηθεῖσα (IX.2)"
          transliteration :=
            "hoion nomos tis egeneto physeōs, kai enapemeine tēi gēi (V.1) ... hē physis tōn ontōn heni prostagmati kinētheisa (IX.2)"
          transmissionNotes :=
            "In Homily V.1 on Genesis 1:11, Basil says the Creator's first command became as it " ++
            "were a law of nature and remained in the earth, giving it enduring power to generate " ++
            "and bear fruit. In Homily IX.2 on Genesis 1:24, he applies the same principle to " ++
            "living creatures producing their like across generations." } }
  , { id := "SRC.HISC.AUGUSTINE.DEGEN4"
      title := "Augustine of Hippo, De Genesi ad litteram IV.12.22 (Builder vs. Sustaining Creator)"
      payload := .historical
        { witness := "Augustine of Hippo, De Genesi ad litteram IV.12.22 (CSEL 28.1)"
          dateRange := "401-415 CE"
          language := .latin
          originalExcerpt :=
            "Creatoris potentia ... causa subsistendi est omni creaturae ... Neque enim, sicut structor aedium cum fabricaverit, abscedit ... ita mundus vel ictu oculi stare poterit, si ei Deus regimen sui subtraxerit, omnisque natura concideret."
          transliteration :=
            "Creatoris potentia ... causa subsistendi est omni creaturae ... Neque enim, sicut structor aedium cum fabricaverit, abscedit ... ita mundus vel ictu oculi stare poterit, si ei Deus regimen sui subtraxerit, omnisque natura concideret."
          transmissionNotes :=
            "Augustine contrasts a house-builder who departs while the finished house continues " ++
            "standing with the Creator whose power is the continuous cause of subsistence for every " ++
            "creature: if God withdrew his governing support, the world could not stand even for " ++
            "the blink of an eye and all nature would collapse." } }
  ]

/-- Multi-sided interpretive and comparative mappings separating primary witness texts
from contested historical, textual, and philosophical inferences. -/
def historicalComparativeReadings : List ReadingOption :=
  [
    { readingId := "R.HISC.FEKHERIYE.KAI309.IMAGE_AND_LIKENESS"
      sourceId := "SRC.HISC.FEKHERIYE.KAI309"
      label := "Hadad-yisʿi's statue from Tell Fekheriye"
      originalBasis := "The same dedicated object is named by dmwtʾ in lines 1 and 15 and ṣlm in line 12. The overlap provides a lexical parallel to Genesis 1:26."
      formalParameterTag := "formation.image_and_likeness"
      isContested := false },

    { readingId := "R.HISC.IRENAEUS.VISION.GROWTH.MATURING_RECIPIENT"
      sourceId := "SRC.HISC.IRENAEUS.VISION.GROWTH"
      label := "Irenaeus on seeing God and the growth of an infant"
      originalBasis := "Vision gives life in IV.20.7. In IV.38 an infant's capacity to receive nourishment develops in time."
      formalParameterTag := "formation.maturing_recipient"
      isContested := false },

    { readingId := "R.HISC.IRENAEUS.LAW.CREATION.CONTINUITY"
      sourceId := "SRC.HISC.IRENAEUS.LAW.CREATION"
      label := "Irenaeus on the law and the renewed creation"
      originalBasis := "Christ extends the demands of the law to inward dispositions. V.32.1 locates the promised inheritance within the creation undergoing renewal."
      formalParameterTag := "formation.continuity"
      isContested := false },

    { readingId := "R.HISC.THEOPHILUS.AUTOL2.25.CHILDLIKE_GROWTH"
      sourceId := "SRC.HISC.THEOPHILUS.AUTOL2.25"
      label := "Theophilus on Adam's capacity for knowledge"
      originalBasis := "νήπιος describes the recipient's age. The contrast between milk and solid food concerns readiness for knowledge."
      formalParameterTag := "formation.childlike_growth"
      isContested := false },

    { readingId := "R.HISC.GREGORY.HOMOPIF.2.16.ROYAL_CREATED_IMAGE"
      sourceId := "SRC.HISC.GREGORY.HOMOPIF.2.16"
      label := "Gregory of Nyssa on a royal dwelling and created likeness"
      originalBasis := "The dwelling precedes its royal occupant. A creature's capacity for movement leaves room for growth in likeness while the distinction of natures holds."
      formalParameterTag := "formation.royal_created_image"
      isContested := false },

    { readingId := "R.HISC.BASIL.HEX9.6.DIVINE_ADDRESS"
      sourceId := "SRC.HISC.BASIL.HEX9.6"
      label := "Basil on the divine address in Genesis 1:26"
      originalBasis := "The speaker's plural address establishes the theological setting of humanity's vocation. Genesis 1:26-28 supplies the dominion clause."
      formalParameterTag := "formation.divine_address"
      isContested := false },

    { readingId := "R.HISC.CHRYSOSTOM.1COR16.JUDGMENT_BY_COMPARISON"
      sourceId := "SRC.HISC.CHRYSOSTOM.1COR16"
      label := "Chrysostom on the saints judging the world and angels"
      originalBasis := "The saints' conduct supplies a comparison in judgment. Chrysostom uses this reading in Paul's argument about settling ordinary disputes."
      formalParameterTag := "formation.judgment_by_comparison"
      isContested := false },

    { readingId := "R.HISC.AUGUSTINE.CIV20.22.REIGN_AND_VISION"
      sourceId := "SRC.HISC.AUGUSTINE.CIV20.22"
      label := "Augustine on judgment with Christ and the vision of God"
      originalBasis := "The saints' reign has present and future horizons. Seeing and loving characterize their lasting end."
      formalParameterTag := "formation.reign_and_vision"
      isContested := false },
 -- Ketef Hinnom
    { readingId := "R.HISC.KETEF.PREEXILIC_BLESSING"
      sourceId := "SRC.HISC.KETEF.HINNOM"
      label := "Pre-exilic Paleo-Hebrew plaques attest the Priestly Blessing formula ca. 600 BCE"
      originalBasis :=
        "KH1 and KH2 preserve the divine name YHWH and verbatim blessing clauses matching " ++
        "Numbers 6:24-26 in a secure late Iron Age burial context predating the Babylonian exile."
      formalParameterTag := "archaeology.ketef_hinnom.preexilic_blessing_formula"
      isContested := false }
  , { readingId := "R.HISC.KETEF.APOTROPAIC_NOT_FULL_TORAH"
      sourceId := "SRC.HISC.KETEF.HINNOM"
      label := "Amulet witness confirms liturgical blessing tradition without dating final Pentateuchal redaction"
      originalBasis :=
        "KH2 condenses the blessing inside a protective amuletic formula, proving early " ++
        "circulation of the Priestly Blessing without settling the redactional date of the " ++
        "complete Book of Numbers."
      formalParameterTag := "archaeology.ketef_hinnom.scope_boundary_redaction"
      isContested := true }

    -- Mesha Stele
  , { readingId := "R.HISC.MESHA.YHWH_OMRI_ANCHOR"
      sourceId := "SRC.HISC.MESHA.STELE"
      label := "Ninth-century BCE royal stele independently attests YHWH and Omride Israel"
      originalBasis :=
        "Lines 4-5 name Omri king of Israel and line 18 explicitly names YHWH in Moabite " ++
        "royal epigraphy from ca. 840 BCE, corroborating Iron Age Levantine political and " ++
        "cultic history."
      formalParameterTag := "archaeology.mesha.yhwh_and_omri_epigraphy"
      isContested := false }
  , { readingId := "R.HISC.MESHA.REGIONAL_HENOTHEISM_LIMIT"
      sourceId := "SRC.HISC.MESHA.STELE"
      label := "Moabite royal theology portrays YHWH as a defeated rival national deity"
      originalBasis :=
        "Mesha drags cultic objects of YHWH before Chemosh, documenting regional royal " ++
        "patron-deity rhetoric and lacuna uncertainty ('vessels' vs 'altar-hearths') rather " ++
        "than philosophical monotheism."
      formalParameterTag := "archaeology.mesha.regional_patron_rhetoric"
      isContested := true }

    -- Cyrus Cylinder
  , { readingId := "R.HISC.CYRUS.REPATRIATION_POLICY_FIT"
      sourceId := "SRC.HISC.CYRUS.CYLINDER"
      label := "Akkadian cylinder confirms general Achaemenid temple restoration and repatriation policy"
      originalBasis :=
        "Lines 30-32 explicitly report Cyrus restoring ruined sanctuaries and returning " ++
        "displaced peoples to their settlements, supplying a concrete imperial parallel to " ++
        "post-exilic return narratives."
      formalParameterTag := "archaeology.cyrus.achaemenid_repatriation_policy"
      isContested := false }
  , { readingId := "R.HISC.CYRUS.NO_JUDAH_MENTION"
      sourceId := "SRC.HISC.CYRUS.CYLINDER"
      label := "Cylinder addresses Mesopotamian shrines under Marduk and never names Judah"
      originalBasis :=
        "BM 90920 is a Babylonian foundation deposit celebrating Marduk and naming Tigris " ++
        "region cities; treating it as a direct copy of an edict for Jerusalem exceeds the " ++
        "inscribed text."
      formalParameterTag := "archaeology.cyrus.no_judah_direct_reference"
      isContested := false }

    -- Gallio Inscription
  , { readingId := "R.HISC.GALLIO.PAULINE_CHRONOLOGY_ANCHOR"
      sourceId := "SRC.HISC.GALLIO.DELPHI"
      label := "Delphi inscription fixes Gallio's Achaian proconsulship to 51-52 CE"
      originalBasis :=
        "Claudius's 26th imperatorial acclamation (early-to-mid 52 CE) names Lucius Junius " ++
        "Gallio as proconsul over Delphi's province, providing the firmest external " ++
        "chronological anchor for Acts 18:12 and Paul's mission timeline."
      formalParameterTag := "chronology.gallio.pauline_51_52_anchor"
      isContested := false }
  , { readingId := "R.HISC.GALLIO.CHRONOLOGICAL_RANGE_LIMIT"
      sourceId := "SRC.HISC.GALLIO.DELPHI"
      label := "Epigraphic date anchors office tenure without independently attesting Paul's hearing"
      originalBasis :=
        "Because the limestone fragments address Delphic depopulation and contain lacunae, " ++
        "the inscription establishes Gallio's office window (51-52 CE, with minor debate over " ++
        "52-53 CE) rather than documenting proceedings in Corinth."
      formalParameterTag := "chronology.gallio.scope_limit_office_only"
      isContested := true }

    -- 4QDeut^j (4Q37)
  , { readingId := "R.HISC.4QDEUTJ.SONS_OF_GOD_PRIORITY"
      sourceId := "SRC.HISC.4QDEUTJ.32.8"
      label := "4QDeut-j and Old Greek Rahlfs 848 support 'sons of God' as the earlier Deut 32:8 text"
      originalBasis :=
        "The independent convergence of 4Q37 ('bny ʾlwhym') and 1st-century BCE Greek papyrus " ++
        "Rahlfs 848 ('υἱῶν θεοῦ') strongly favors textual priority over the later Masoretic " ++
        "reading 'sons of Israel'."
      formalParameterTag := "textual.qumran.4qdeutj_sons_of_god_priority"
      isContested := true }
  , { readingId := "R.HISC.4QDEUTJ.DIVINE_COUNCIL_VS_MONO"
      sourceId := "SRC.HISC.4QDEUTJ.32.8"
      label := "Theological import of 'sons of God' is contested between angelic council and archaic polytheism"
      originalBasis :=
        "Historians divide over whether Elyon apportioning nations to the 'sons of God' " ++
        "reflects subordinate heavenly council imagery under YHWH (as rendered by later LXX " ++
        "'angels of God') or an older pre-monotheistic West Semitic stratum."
      formalParameterTag := "textual.qumran.4qdeutj_divine_council_debate"
      isContested := true }

    -- 4QDeut^q (4Q44)
  , { readingId := "R.HISC.4QDEUTQ.HEBREW_VORLAGE_FOR_HEB1"
      sourceId := "SRC.HISC.4QDEUTQ.32.43"
      label := "4QDeut-q supplies a pre-Christian Hebrew basis for LXX Deut 32:43 echoed in Hebrews 1:6"
      originalBasis :=
        "The second colon ('and bow down to him, all gods') proves that the Greek worship " ++
        "command cited in Hebrews 1:6 stems from an authentic ancient Hebrew textual stream " ++
        "rather than a Christian scribal invention."
      formalParameterTag := "textual.qumran.4qdeutq_hebrew_vorlage_heb1"
      isContested := false }
  , { readingId := "R.HISC.4QDEUTQ.SCOPE_AND_EXPANSION_LIMIT"
      sourceId := "SRC.HISC.4QDEUTQ.32.43"
      label := "4QDeut-q covers only Deut 32:37-43 and has six cola rather than the eight-colon LXX"
      originalBasis :=
        "4Q44 cannot be cited for Deut 32:8 (which belongs to 4Q37) and preserves an " ++
        "intermediate six-colon structure, illustrating pluriform textual transmission across " ++
        "MT, Qumran, and LXX."
      formalParameterTag := "textual.qumran.4qdeutq_pluriform_scope_limit"
      isContested := false }

    -- Melito of Sardis
  , { readingId := "R.HISC.MELITO.PRENICENE_CREATOR_LITURGY"
      sourceId := "SRC.HISC.MELITO.PERIPASCHA"
      label := "Second-century Paschal homily identifies the crucified Christ with the Creator God"
      originalBasis :=
        "Sections 96 and 104 explicitly predicate hanging the earth, fixing the heavens, and " ++
        "'God is murdered' of the crucified Lord in liturgical proclamation ca. 160-170 CE."
      formalParameterTag := "christology.prenicene.melito_creator_liturgy"
      isContested := true }
  , { readingId := "R.HISC.MELITO.RHETORICAL_MODALISM_DEBATE"
      sourceId := "SRC.HISC.MELITO.PERIPASCHA"
      label := "Poetic antithesis lacks later hypostatic definitions and invites modalist readings"
      originalBasis :=
        "Some patristic historians view Melito's unguarded 'God is murdered' rhetoric as " ++
        "reflecting early Asianic monarchian or proto-modalist diction rather than mature " ++
        "Nicene or Chalcedonian two-natures theology."
      formalParameterTag := "christology.prenicene.melito_rhetorical_caution"
      isContested := true }
  , { readingId := "R.HISC.MELITO.AGENT_CULTIC_EXCEPTION"
      sourceId := "SRC.HISC.MELITO.PERIPASCHA"
      label := "Commissioned-agent cultic-exception clause absorbs Melito's Paschal creator liturgy (15-bit agent spec)"
      originalBasis :=
        "Reads Melito's Peri Pascha 96 and 104 under an explicit ad hoc cultic-latreia " ++
        "exception clause added to the strict-agent specification."
      formalParameterTag := "hinge3.commissionedAgent.cultic_exception_clause"
      isContested := true }

    -- Martyrdom of Polycarp
  , { readingId := "R.HISC.POLYCARP.WORSHIP_BOUNDARY"
      sourceId := "SRC.HISC.MARTYRIUM.POLYCARPI"
      label := "Smyrnaean witness enforces an exclusive cultic worship boundary between Christ and martyrs"
      originalBasis :=
        "Section 17.3 reserves proskynesis for Christ as Son of God while confining honor " ++
        "for Polycarp and the martyrs to love (agape), complemented by the triadic doxology " ++
        "in 14.3."
      formalParameterTag := "christology.liturgy.polycarp_worship_boundary"
      isContested := false }
  , { readingId := "R.HISC.POLYCARP.AGENT_CULTIC_EXCEPTION"
      sourceId := "SRC.HISC.MARTYRIUM.POLYCARPI"
      label := "Commissioned-agent cultic-exception clause absorbs Polycarp's proskynesis boundary (15-bit agent spec)"
      originalBasis :=
        "Reads Martyrdom of Polycarp 14.3 and 17.3 under an explicit ad hoc cultic-latreia " ++
        "exception clause added to the strict-agent specification."
      formalParameterTag := "hinge3.commissionedAgent.cultic_exception_clause"
      isContested := true }
  , { readingId := "R.HISC.POLYCARP.TEXTUAL_LAYER_CAUTION"
      sourceId := "SRC.HISC.MARTYRIUM.POLYCARPI"
      label := "Dating and redactional unity of the Martyrdom remain contested in critical scholarship"
      originalBasis :=
        "While most historians date the core letter to ca. 155-160 CE, critical proposals " ++
        "(such as Candida Moss) argue that parts of the narrative and apologetic anti-cult " ++
        "commentary reflect third-century editorial shaping."
      formalParameterTag := "christology.liturgy.polycarp_redaction_debate"
      isContested := true }

    -- Celsus
  , { readingId := "R.HISC.CELSUS.PLATONIC_INCARNATION_OBJECTION"
      sourceId := "SRC.HISC.CELSUS.CONTRA"
      label := "Middle-Platonic immutability poses a deep philosophical objection to incarnation and bodily rising"
      originalBasis :=
        "Celsus argues in Contra Celsum 4.14 and 5.14 that divine perfection excludes descent " ++
        "into mutable flesh and that bodily resurrection contradicts rational liberation of " ++
        "the soul."
      formalParameterTag := "philosophy.ancient_skeptic.celsus_immutability_critique"
      isContested := true }
  , { readingId := "R.HISC.CELSUS.HOSTILE_CONCESSION_EVIDENCE"
      sourceId := "SRC.HISC.CELSUS.CONTRA"
      label := "Hostile pagan polemic independently corroborates second-century Christian core kerygma"
      originalBasis :=
        "Even while mocking female resurrection witnesses (2.55) and attributing wonders to " ++
        "sorcery, Celsus presupposes widely known Gospel narratives of Jesus's crucifixion, " ++
        "miracle reports, and resurrection proclamation."
      formalParameterTag := "history.hostile_witness.celsus_corroboration"
      isContested := true }

    -- P45
  , { readingId := "R.HISC.P45.STAUROGRAM_VISUAL_DEVOTION"
      sourceId := "SRC.HISC.P45"
      label := "Archaic IH suspension and tau-rho staurogram reflect early visual cross-centered piety"
      originalBasis :=
        "Hurtado and Roth argue that embedding the tau-rho compendium specifically in words " ++
        "for cross and crucifixion at Matt 26:2 and Luke 14:27 functions as the earliest " ++
        "pictographic visual emblem of the crucified Christ."
      formalParameterTag := "papyrology.p45.staurogram_visual_piety"
      isContested := true }
  , { readingId := "R.HISC.P45.SCRIBAL_SHORTHAND_HYPOTHESIS"
      sourceId := "SRC.HISC.P45"
      label := "Tau-rho ligatures may derive from pre-Christian Greek documentary abbreviation habits"
      originalBasis :=
        "Paleographers note that tau-rho monograms already appeared on Herodian coins and " ++
        "non-Christian Greek papyri as standard shorthand (e.g. for triakas or tropos), " ++
        "cautioning against assuming uniform pictographic intent for every copyist."
      formalParameterTag := "papyrology.p45.documentary_ligature_alternative"
      isContested := true }

    -- P.Egerton 2
  , { readingId := "R.HISC.PEGERTON2.NOMINA_SACRA_SYSTEM_EARLY"
      sourceId := "SRC.HISC.PEGERTON2"
      label := "Extra-canonical Gospel confirms wide second-century adoption of core nomina sacra"
      originalBasis :=
        "Core contractions ΘΣ, ΚΣ, ΙΗ, and ΠΡΣ appear routinely alongside experimental " ++
        "abbreviations ΜΩ and ΗΣ, showing that Christian scribal reverence for divine titles " ++
        "and Jesus spanned beyond canonical codices."
      formalParameterTag := "papyrology.pegerton2.nomina_sacra_spread"
      isContested := false }
  , { readingId := "R.HISC.PEGERTON2.DATING_AND_DEPENDENCE_DEBATE"
      sourceId := "SRC.HISC.PEGERTON2"
      label := "Cologne fragment widens paleographic dating and leaves literary dependence open"
      originalBasis :=
        "Joining P.Koln VI 255 prompted reassessment toward ca. 200 CE, and scholars remain " ++
        "divided on whether P.Egerton 2 drew from canonical John and the Synoptics or " ++
        "reflected overlapping oral-written traditions."
      formalParameterTag := "papyrology.pegerton2.date_and_source_debate"
      isContested := true }

    -- Targum Neofiti 1
  , { readingId := "R.HISC.NEOFITI.ARAMAIC_WORD_MEDIATOR"
      sourceId := "SRC.HISC.TARGUM.NEOFITI.MEMRA"
      label := "Palestinian Targum Memra offers a Jewish Aramaic background for Johannine Logos"
      originalBasis :=
        "Genesis 1:3 and the Exodus 12:42 Poem of the Four Nights associate the Memra of the " ++
        "Lord with creation, light, and covenantal presence, paralleling John 1:1-14 within " ++
        "synagogue scripture translation."
      formalParameterTag := "second_temple.aramaic.memra_logos_comparator"
      isContested := true }
  , { readingId := "R.HISC.NEOFITI.PERIPHRASIS_AND_DATING_LIMIT"
      sourceId := "SRC.HISC.TARGUM.NEOFITI.MEMRA"
      label := "Late manuscript date and reverential-periphrasis usage limit hypostatic readings"
      originalBasis :=
        "Because Codex Neofiti 1 was copied in 1504 CE and Memra often functions as a " ++
        "translation buffer for YHWH's direct speech or action, many scholars resist treating " ++
        "targumic Memra as a distinct pre-Christian personal hypostasis."
      formalParameterTag := "second_temple.aramaic.memra_periphrasis_caution"
      isContested := true }

    -- Spinoza
  , { readingId := "R.HISC.SPINOZA.MODAL_COLLAPSE_BENCHMARK"
      sourceId := "SRC.HISC.SPINOZA.ETHICS"
      label := "Ethics I.29 and I.33 formalize strict necessitarianism eliminating modal contingency"
      originalBasis :=
        "Denying any contingent entity in nature and asserting that things could be produced " ++
        "in no other manner or order defines the classical benchmark for full modal collapse."
      formalParameterTag := "comparative.spinoza.strict_necessitarianism"
      isContested := false }
  , { readingId := "R.HISC.SPINOZA.COMPATIBILIST_MODERATION_READING"
      sourceId := "SRC.HISC.SPINOZA.ETHICS"
      label := "Moderate readings distinguish intrinsic essence from finite modal determination"
      originalBasis :=
        "Some Spinoza commentators distinguish necessity of divine essence from finite causal " ++
        "chains (natura naturata) to debate whether finite modes allow for relative epistemic or " ++
        "structural contingency."
      formalParameterTag := "comparative.spinoza.finite_mode_nuance"
      isContested := true }

    -- Leibniz
  , { readingId := "R.HISC.LEIBNIZ.OPTIMAL_WORLD_THEODICY"
      sourceId := "SRC.HISC.LEIBNIZ.THEODICY"
      label := "PSR and divine goodness jointly entail selection of the best compossible world"
      originalBasis :=
        "Monadology §§ 32 and 53-55 combine universal sufficient reason with divine wisdom " ++
        "and goodness to explain actual existence as the optimal balance of order and richness."
      formalParameterTag := "comparative.leibniz.psr_best_world"
      isContested := true }
  , { readingId := "R.HISC.LEIBNIZ.MORAL_NECESSITY_PRESSURE"
      sourceId := "SRC.HISC.LEIBNIZ.THEODICY"
      label := "Best-world optimization faces no-best-world objections and pressure toward necessitarianism"
      originalBasis :=
        "Critics argue that if perfection has no upper bound no unique optimum exists, and " ++
        "that moral necessity from an essential divine nature blurs Leibniz's distinction " ++
        "from Spinozistic modal collapse."
      formalParameterTag := "comparative.leibniz.moral_necessity_critique"
      isContested := true }

    -- Adi Sankara
  , { readingId := "R.HISC.SANKARA.ADVAITA_NONDUAL_BENCHMARK"
      sourceId := "SRC.HISC.SANKARA.BSB"
      label := "Advaita Vedanta grounds liberation in strict non-dual identity of Atman and Brahman"
      originalBasis :=
        "Sankara's Adhyasabhashya frames multiplicity and bondage as beginningless " ++
        "superimposition (adhyasa) dispelled by knowledge of the non-dual unity of the Self."
      formalParameterTag := "comparative.sankara.advaita_nondualism"
      isContested := false }
  , { readingId := "R.HISC.SANKARA.TWO_LEVELS_REALITY_NUANCE"
      sourceId := "SRC.HISC.SANKARA.BSB"
      label := "Two-tier ontology preserves empirical causality while subordinating it to non-duality"
      originalBasis :=
        "Sankara distinguishes empirical transaction (vyavaharika, where Brahman in I.1.2 is " ++
        "cosmic origin and moral duty holds) from ultimate non-dual reality (paramarthika), " ++
        "differentiating Advaita from crude subjective idealism."
      formalParameterTag := "comparative.sankara.vyavaharika_paramarthika_distinction"
      isContested := true }

    -- Luis de Molina
  , { readingId := "R.HISC.MOLINA.MIDDLE_KNOWLEDGE_HARMONY"
      sourceId := "SRC.HISC.MOLINA.CONCORDIA"
      label := "Scientia media harmonizes sovereign providence with libertarian creaturely freedom"
      originalBasis :=
        "Concordia IV disp. 52 posits pre-volitional divine knowledge of what any free agent " ++
        "would freely do in any feasible circumstance, enabling meticulous providence without " ++
        "causal determinism."
      formalParameterTag := "comparative.molina.scientia_media_providence"
      isContested := true }
  , { readingId := "R.HISC.MOLINA.GROUNDING_OBJECTION_CHALLENGE"
      sourceId := "SRC.HISC.MOLINA.CONCORDIA"
      label := "Grounding objection questions truthmakers for pre-creation counterfactuals of freedom"
      originalBasis :=
        "Philosophical critics argue that contingent truths about unactualized libertarian " ++
        "choices lack a pre-creative ontological ground prior to either divine decree or the " ++
        "agent's actual choice."
      formalParameterTag := "comparative.molina.grounding_objection"
      isContested := true }

    -- Alfred North Whitehead
  , { readingId := "R.HISC.WHITEHEAD.DIPOLAR_PERSUASIVE_THEISM"
      sourceId := "SRC.HISC.WHITEHEAD.PR"
      label := "Process theism resolves the problem of evil by replacing coercive omnipotence with persuasion"
      originalBasis :=
        "Process and Reality Part V, Section II depicts God as leading the world with tender " ++
        "patience through persuasive ideals while sharing creaturely experience in the " ++
        "consequent nature."
      formalParameterTag := "comparative.whitehead.dipolar_persuasion"
      isContested := true }
  , { readingId := "R.HISC.WHITEHEAD.ESCHATOLOGICAL_ASSURANCE_LIMIT"
      sourceId := "SRC.HISC.WHITEHEAD.PR"
      label := "Abandoning creatio ex nihilo limits guarantees of decisive historical rescue and final victory"
      originalBasis :=
        "Because God neither creates the world from nothing nor overrides autonomous actual " ++
        "occasions, classical critics note that process theism cannot guarantee final " ++
        "eschatological vindication or resurrection."
      formalParameterTag := "comparative.whitehead.eschatological_limit"
      isContested := true }

    -- Parfit and Scanlon
  , { readingId := "R.HISC.PARFIT.BRANCHING_IDENTITY_CHALLENGE"
      sourceId := "SRC.HISC.PARFIT.SCANLON"
      label := "Reductionist Relation R challenges strict numerical identity in branching survival cases"
      originalBasis :=
        "Parfit argues in Reasons and Persons Part III that psychological connectedness and " ++
        "continuity (Relation R), which can branch in fission cases, rather than strict " ++
        "one-to-one numerical identity, is what fundamentally matters in survival."
      formalParameterTag := "comparative.parfit.relation_r_branching"
      isContested := true }
  , { readingId := "R.HISC.SCANLON.NONAGGREGATIVE_JUSTIFICATION"
      sourceId := "SRC.HISC.PARFIT.SCANLON"
      label := "Contractualist reasonable rejectability blocks utilitarian cross-person aggregation"
      originalBasis :=
        "Scanlon grounds moral wrongness in principles no individual could reasonably reject, " ++
        "evaluating objections one person at a time rather than sacrificing a minority for " ++
        "aggregated small benefits to many."
      formalParameterTag := "comparative.scanlon.contractualist_nonaggregation"
      isContested := true }

    -- Soleb
  , { readingId := "R.HISC.SOLEB.SHASU_YHW_EARLIEST_ATTESTATION"
      sourceId := "SRC.HISC.SOLEB.SHASU.YHW"
      label := "Soleb may preserve the earliest external trace of the name YHWH"
      originalBasis :=
        "If Egyptian yhw3 represents a name related to YHWH, the Soleb ring places that " ++
        "name among the Shasu lands already in the reign of Amenhotep III."
      formalParameterTag := "archaeology.soleb.early_yhw_attestation"
      isContested := true }
  , { readingId := "R.HISC.SOLEB.TOPONYM_VS_THEONYM_DEBATE"
      sourceId := "SRC.HISC.SOLEB.SHASU.YHW"
      label := "The origin of the geographical designation yhw3 is disputed"
      originalBasis :=
        "The ring labels a land associated with Shasu. A place-name, a tribal name given to " ++
        "a territory, and a place named for a deity each fit that geographical function."
      formalParameterTag := "archaeology.soleb.origin_of_toponym"
      isContested := true }

    -- Merneptah
  , { readingId := "R.HISC.MERNEPTAH.ISRAEL_PEOPLE_DETERMINATIVE"
      sourceId := "SRC.HISC.MERNEPTAH.STELE"
      label := "The Egyptian scribe classifies Israel as a people"
      originalBasis :=
        "In line 27 the seated man and woman with plural strokes classify Israel as a " ++
        "population. The neighboring entries for Ashkelon, Gezer, and Yanoam carry place signs."
      formalParameterTag := "archaeology.merneptah.people_determinative"
      isContested := false }
  , { readingId := "R.HISC.MERNEPTAH.SEED_GRAIN_VS_OFFSPRING"
      sourceId := "SRC.HISC.MERNEPTAH.STELE"
      label := "Merneptah's victory claim turns on the sense of prt"
      originalBasis :=
        "Hasel takes bn prt.f as a boast of destroying Israel's grain supply. Rainey takes " ++
        "seed as offspring, making the same line a boast about the people's posterity."
      formalParameterTag := "archaeology.merneptah.seed_referent"
      isContested := true }

    -- Deir 'Alla
  , { readingId := "R.HISC.DEIR_ALLA.SHADDAYIN_WEST_SEMITIC_COGNATE"
      sourceId := "SRC.HISC.DEIR.ALLA.BALAAM"
      label := "The shaddayin supply a pre-exilic West Semitic cognate of Shaddai"
      originalBasis :=
        "Combination I puts plural šdyn alongside ʾlhn in a divine assembly. The shared " ++
        "consonants place the Hebrew title in an attested regional vocabulary of divine names."
      formalParameterTag := "philology.deir_alla.shaddai_cognate"
      isContested := false }
  , { readingId := "R.HISC.DEIR_ALLA.POLYTHEISTIC_CONTEXT_LIMIT"
      sourceId := "SRC.HISC.DEIR.ALLA.BALAAM"
      label := "The local divine council limits what the cognate can establish about Israel"
      originalBasis :=
        "At Deir 'Alla several divine beings assemble and address Balaam. Equating one of " ++
        "them with the singular covenant speaker of Genesis 17 requires evidence beyond šdyn."
      formalParameterTag := "philology.deir_alla.council_context"
      isContested := true }

    -- Kuntillet Ajrud
  , { readingId := "R.HISC.KUNTILLET_AJRUD.IRON_AGE_SYNCRETISM_EVIDENCE"
      sourceId := "SRC.HISC.KUNTILLET.AJRUD"
      label := "Iron Age blessings invoke YHWH together with his asherah"
      originalBasis :=
        "The blessing on Pithos A names Samaria, the one on Pithos B names Teman. Both join " ++
        "a regional designation of YHWH to the suffixed expression conventionally read 'his asherah'."
      formalParameterTag := "archaeology.kuntillet_ajrud.blessing_formulas"
      isContested := false }
  , { readingId := "R.HISC.KUNTILLET_AJRUD.ASHERAH_CULT_OBJECT_VS_CONSORT"
      sourceId := "SRC.HISC.KUNTILLET.AJRUD"
      label := "His asherah may denote a cultic symbol or a consort goddess"
      originalBasis :=
        "The possessive suffix in ʾšrth lends itself to a wooden cult object belonging to " ++
        "YHWH. The paired invocation has also been read as a blessing by YHWH and a consort."
      formalParameterTag := "archaeology.kuntillet_ajrud.asherah_referent"
      isContested := true }

    -- Elephantine
  , { readingId := "R.HISC.ELEPHANTINE.PERSIAN_ERA_YHW_TEMPLE"
      sourceId := "SRC.HISC.ELEPHANTINE.PAPYRI"
      label := "The petition documents a Persian-period YHW temple in Egypt"
      originalBasis :=
        "In TAD A4.7 the priests name the temple of YHW at Elephantine, report its destruction, " ++
        "and ask Bagavahya to support its rebuilding on its former site."
      formalParameterTag := "archaeology.elephantine.yhw_temple"
      isContested := false }
  , { readingId := "R.HISC.ELEPHANTINE.SYNCRETISTIC_DONATION_LIST"
      sourceId := "SRC.HISC.ELEPHANTINE.PAPYRI"
      label := "The distribution of silver may reflect worship of several deities"
      originalBasis :=
        "TAD C3.15 assigns sums to YHW, Eshembethel, and Anathbethel. The accounts distinguish " ++
        "three recipients but give no account of their relationship in the donors' worship."
      formalParameterTag := "archaeology.elephantine.donation_recipients"
      isContested := true }

    -- Theodotos
  , { readingId := "R.HISC.THEODOTOS.PRE70_JERUSALEM_SYNAGOGUE"
      sourceId := "SRC.HISC.THEODOTOS.SYNAGOGUE"
      label := "A Greek dedication attests a synagogue in Jerusalem before 70 CE"
      originalBasis :=
        "The City of David plaque identifies Theodotos as a synagogue head and credits him " ++
        "with building the synagogue during the late Second Temple period."
      formalParameterTag := "archaeology.theodotos.jerusalem_synagogue"
      isContested := false }
  , { readingId := "R.HISC.THEODOTOS.TORAH_READING_AND_HOSPITALITY"
      sourceId := "SRC.HISC.THEODOTOS.SYNAGOGUE"
      label := "Reading Torah, teaching commandments, and housing visitors belong to one foundation"
      originalBasis :=
        "Two purpose phrases name reading the Law and teaching the commandments. The same " ++
        "dedication names a xenōn, a guesthouse, and specifies accommodation for people from abroad."
      formalParameterTag := "archaeology.theodotos.torah_and_hospitality"
      isContested := false }

    -- Yehohanan
  , { readingId := "R.HISC.YEHOHANAN.CRUCIFIED_BURIAL_POSSIBILITY"
      sourceId := "SRC.HISC.YEHOHANAN.HEELBONE"
      label := "A crucified man could receive honorable family burial in Roman Judea"
      originalBasis :=
        "The nail retained in the right calcaneus and the recovery of that bone in a named " ++
        "family ossuary document crucifixion and secondary burial in the same case."
      formalParameterTag := "archaeology.yehohanan.family_burial_possible"
      isContested := false }
  , { readingId := "R.HISC.YEHOHANAN.FREQUENCY_UNDERDETERMINED"
      sourceId := "SRC.HISC.YEHOHANAN.HEELBONE"
      label := "The frequency of family burial after crucifixion remains undetermined"
      originalBasis :=
        "One identified burial supplies a case. Estimating a rate would also require the " ++
        "number of crucified people and the likelihood that each burial left identifiable remains."
      formalParameterTag := "archaeology.yehohanan.burial_frequency"
      isContested := true }

    -- Magdala
  , { readingId := "R.HISC.MAGDALA.FIRST_CENTURY_GALILEAN_SYNAGOGUES"
      sourceId := "SRC.HISC.MAGDALA.SYNAGOGUES"
      label := "Two excavated synagogues attest first-century assembly buildings in Galilee"
      originalBasis :=
        "Excavations at two locations in Migdal identified public halls with benches. Both " ++
        "belong to the town's late Second Temple occupation."
      formalParameterTag := "archaeology.magdala.first_century_synagogues"
      isContested := false }
  , { readingId := "R.HISC.MAGDALA.LOCAL_WORSHIP_CONTEXT"
      sourceId := "SRC.HISC.MAGDALA.SYNAGOGUES"
      label := "The menorah carving places Temple imagery inside a Galilean assembly hall"
      originalBasis :=
        "The seven-branched menorah appears in relief on the stone found inside the first " ++
        "synagogue. Its findspot places a familiar Temple image within the town's worship setting."
      formalParameterTag := "archaeology.magdala.local_worship"
      isContested := false }

    -- Epidaurus
  , { readingId := "R.HISC.EPIDAURUS.CURATED_SANCTUARY_HEALING_ARCHIVE"
      sourceId := "SRC.HISC.EPIDAURUS.IAMATA"
      label := "The Epidaurian stelae present a sanctuary-edited collection of healing accounts"
      originalBasis :=
        "Ambrosia's recovery (A, case 4) and Hermon's relapse and return (B, case 22) were " ++
        "both chosen for display. Even the relapse has a place in the priests' account of the offering due."
      formalParameterTag := "archive.epidaurus.sanctuary_selection"
      isContested := false }
  , { readingId := "R.HISC.EPIDAURUS.RETRODICTIVE_SELECTION_LIMIT"
      sourceId := "SRC.HISC.EPIDAURUS.IAMATA"
      label := "Selective retention limits retrodictive estimates from the healing stelae"
      originalBasis :=
        "The inscriptions count preserved narratives. They give neither the total number of " ++
        "petitioners nor the share of each kind of outcome selected for display. Bounding a " ++
        "healing rate from this archive requires independent bounds on that selection."
      formalParameterTag := "archive.epidaurus.retrodictive_selection_bound"
      isContested := true }

    -- Athanasius
  , { readingId := "R.HISC.ATHANASIUS.TWENTY_SEVEN_NT_CANON_LIST"
      sourceId := "SRC.HISC.ATHANASIUS.FESTAL39"
      label := "Festal Letter 39 lists the twenty-seven books of the New Testament"
      originalBasis :=
        "Section 5 enumerates four Gospels, Acts, seven catholic letters, fourteen letters " ++
        "under Paul's name including Hebrews, and the Revelation of John."
      formalParameterTag := "canon.athanasius.nt_twenty_seven"
      isContested := false }
  , { readingId := "R.HISC.ATHANASIUS.OT_AND_INSTRUCTIONAL_NUANCE"
      sourceId := "SRC.HISC.ATHANASIUS.FESTAL39"
      label := "Athanasius groups books under Jeremiah and gives newcomers a separate reading list"
      originalBasis :=
        "Section 4 groups Baruch, Lamentations, and the Letter of Jeremiah with Jeremiah. " ++
        "Section 7 lists Wisdom, Sirach, Esther, Judith, Tobit, the Didache, and the Shepherd " ++
        "of Hermas for instruction outside the canonical enumeration."
      formalParameterTag := "canon.athanasius.instructional_books"
      isContested := false }

    -- Athanasius De Incarnatione 17
  , { readingId := "R.HISC.ATHANASIUS.DEINC17.ESSENCE_OUTSIDE_POWER_IN_ALL"
      sourceId := "SRC.HISC.ATHANASIUS.DEINC17"
      label := "Athanasius affirms that the Word is beyond the cosmos in essence and present in all things by his powers"
      originalBasis :=
        "De Incarnatione §17.1 states verbatim ἐκτὸς μέν ἐστι τοῦ παντὸς κατ’ οὐσίαν, ἐν πᾶσι " ++
        "δέ ἐστι ταῖς ἑαυτοῦ δυνάμεσι, holding both essential transcendence and universal sustaining activity."
      formalParameterTag := "patristics.athanasius.essence_outside_power_in_all"
      isContested := false }
  , { readingId := "R.HISC.ATHANASIUS.DEINC17.INCARNATE_WORD_SUSTAINS_ALL"
      sourceId := "SRC.HISC.ATHANASIUS.DEINC17"
      label := "Athanasius applies §17.1 to the Incarnation: giving life to his human body did not confine the Word from giving life to the universe"
      originalBasis :=
        "De Incarnatione §17.2 states that even while animating his assumed body, the Word " ++
        "ἐζωοποίει καὶ τὰ ὅλα ('was giving life also to the universe'), after affirming creation " ++
        "ἐξ οὐκ ὄντων in §3."
      formalParameterTag := "patristics.athanasius.incarnate_word_sustains_universe"
      isContested := false }

    -- Basil Hexaemeron V.1 & IX.2
  , { readingId := "R.HISC.BASIL.HEX5.ENDURING_NATURAL_LAW"
      sourceId := "SRC.HISC.BASIL.HEX5"
      label := "Basil reads Genesis 1:11 as imparting an enduring natural capacity that remains in the earth"
      originalBasis :=
        "Hexaemeron V.1 describes God's command to the earth as οἷον νόμος τις ἐγένετο φύσεως, " ++
        "καὶ ἐναπέμεινε τῇ γῇ ('became as it were a law of nature and remained in the earth'), " ++
        "continuing to empower seed-bearing growth."
      formalParameterTag := "patristics.basil.enduring_natural_law_in_earth"
      isContested := false }
  , { readingId := "R.HISC.BASIL.HEX5.GENERATIVE_SUCCESSION"
      sourceId := "SRC.HISC.BASIL.HEX5"
      label := "Basil extends Genesis 1:24 to ongoing biological succession across generations"
      originalBasis :=
        "Hexaemeron IX.2 writes ἡ φύσις τῶν ὄντων ἑνὶ προστάγματι κινηθεῖσα ('the nature of " ++
        "existing things set in motion by one command'), illustrating living kinds reproducing " ++
        "through God-given nature."
      formalParameterTag := "patristics.basil.generative_succession_by_command"
      isContested := false }

    -- Augustine De Genesi ad litteram IV.12.22
  , { readingId := "R.HISC.AUGUSTINE.DEGEN4.SUBSISTENCE_DEPENDENCE"
      sourceId := "SRC.HISC.AUGUSTINE.DEGEN4"
      label := "Augustine distinguishes a departing house-builder from the Creator whose power continually causes creatures to subsist"
      originalBasis :=
        "De Genesi ad litteram IV.12.22 calls the Creator's power causa subsistendi est omni " ++
        "creaturae and contrasts a structor aedium who departs while the house stands with the " ++
        "world that could not stand vel ictu oculi if God withdrew his governance."
      formalParameterTag := "patristics.augustine.continuous_subsistence_dependence"
      isContested := false }
  , { readingId := "R.HISC.AUGUSTINE.DEGEN4.WITHDRAWAL_COLLAPSE"
      sourceId := "SRC.HISC.AUGUSTINE.DEGEN4"
      label := "Augustine states that withdrawal of divine governance would cause all nature to collapse immediately"
      originalBasis :=
        "The concluding clause of IV.12.22 reads si ei Deus regimen sui subtraxerit, omnisque " ++
        "natura concideret ('if God withdrew his government from it, all nature would collapse')."
      formalParameterTag := "patristics.augustine.withdrawal_immediate_collapse"
      isContested := false }
  ]

theorem historicalComparativeSources_valid :
    sourceIdsValid historicalComparativeSources = true := by
  decide

theorem historicalComparativeReadings_valid :
    readingsValid historicalComparativeSources historicalComparativeReadings = true := by
  decide

theorem historicalComparativeSources_count :
    historicalComparativeSources.length = 39 ∧ historicalComparativeReadings.length = 72 := by
  decide

end DDF.Sources
