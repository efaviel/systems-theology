import DDF.Sources.Schema

/-!
# Historical witnesses and their readings

The witness field identifies the passage and the order of any parallel texts. A vertical
bar separates versions or authors. In a multilingual record the language tag identifies
one of the quoted versions. Where the schema lacks the original language, the record
pairs its text and romanization with an identified Hebrew, Latin or English translation.

Unpointed scroll excerpts use consonantal transliteration. Accents and word divisions in
Greek are editorial. Text already in Roman script retains its spelling in transliteration.
-/

namespace DDF.Sources

/-- Historical witnesses with dated texts, passage references and evidence for transmission. -/
def historicalExtendedSources : List SourceRecord :=
  [
    -- Jewish literature and ancient versions
    { id := "SRC.HISX.4Q521"
      title := "Messianic Apocalypse"
      payload := .historical
        { witness := "4Q521, fragments 2 ii + 4, lines 1 and 11-12 (excerpt from line 12)"
          dateRange := "First century BCE, commonly dated near its beginning (copy)"
          language := .hebrew
          originalExcerpt := "כי ירפא חללים ומתים יחיה ענוים יבשר"
          transliteration := "ky yrpʾ ḥllym wmtym yḥyh ʿnwym ybśr"
          transmissionNotes :=
            "The Cave 4 Hebrew fragments preserve the verbs for healing, reviving and announcing good " ++
            "news together. The reference to his anointed one occurs in the damaged first line. See É. " ++
            "Puech, DJD XXV, 4Q521." } },
    { id := "SRC.HISX.1QS"
      title := "Rule of the Community, the two spirits"
      payload := .historical
        { witness := "1QS IV 23, within the instruction in III 13 to IV 26"
          dateRange := "Late second to early first century BCE (Cave 1 copy)"
          language := .hebrew
          originalExcerpt := "יריבו רוחי אמת ועול בלבב גבר"
          transliteration := "yrybw rwḥy ʾmt wʿwl blbb gbr"
          transmissionNotes :=
            "The Cave 1 scroll places the struggle of truth and perversity in a person's heart. Compare " ++
            "the overlapping Hebrew of 4Q257, fragment 6, line 2. Other Cave 4 copies preserve " ++
            "different arrangements of the Rule." } },
    { id := "SRC.HISX.11QMELCH"
      title := "Melchizedek and the jubilee"
      payload := .historical
        { witness := "11Q13 (11QMelchizedek), column II, line 9, read with lines 6-14"
          dateRange := "First century BCE (copy)"
          language := .hebrew
          originalExcerpt := "לשנת הרצון למלכי צדק"
          transliteration := "lšnt hrṣwn lmlky ṣdq"
          transmissionNotes :=
            "The Cave 11 commentary connects jubilee legislation with Isaiah 61 and Psalm 82. The " ++
            "excerpt follows the preserved words of line 9 with uncertainty marks omitted. The adjacent " ++
            "damaged lines require editorial joins and supplements. See DJD XXIII, 11Q13." } },
    { id := "SRC.HISX.1ENOCH"
      title := "Enochic judgment and the Son of Man"
      payload := .historical
        { witness := "1 Enoch 22:4 (Aramaic and Greek) and 46:3 (Geʿez)"
          dateRange :=
            "Watchers, third to second century BCE. Parables, often placed near the turn of the era, with disputed bounds."
          language := .aramaic
          originalExcerpt := "דינא רבא | ἡ κρίσις ἡ μεγάλη | ዝንቱ፡ ውእቱ፡ ወልደ፡ ሰብእ"
          transliteration := "dynʾ rbʾ | hē krisis hē megalē | zəntu wəʾətu walda sabʾ"
          transmissionNotes :=
            "Aramaic 4Q206 and the Akhmim Greek codex attest the great judgment in the Book of the " ++
            "Watchers. The Son of Man phrase belongs to the separate Parables in the Ethiopic " ++
            "collection. The identified Qumran Enoch fragments preserve other sections. See Milik, The " ++
            "Books of Enoch, and Knibb, The Ethiopic Book of Enoch." } },
    { id := "SRC.HISX.2MACC.7"
      title := "Second Maccabees, the third brother's hands"
      payload := .historical
        { witness := "2 Maccabees 7:10-11, the third brother's answer in verse 11"
          dateRange := "Second to early first century BCE (Greek epitome)"
          language := .greek
          originalExcerpt := "παρ᾽ αὐτοῦ ταῦτα πάλιν ἐλπίζω κομίσασθαι"
          transliteration := "par’ autou tauta palin elpizō komisasthai"
          transmissionNotes :=
            "The speaker holds out his hands in verse 10, supplying a referent for the demonstrative in " ++
            "verse 11. The narrator identifies the work as an epitome of Jason of Cyrene at 2:23. " ++
            "Hanhart's Göttingen edition of Maccabaeorum liber II collates its Greek witnesses." } },
    { id := "SRC.HISX.WISDOM.SOL"
      title := "Wisdom of Solomon, hope of immortality"
      payload := .historical
        { witness := "Wisdom of Solomon 3:1-4, especially 3:4"
          dateRange := "Late first century BCE to early first century CE (dating approximate)"
          language := .greek
          originalExcerpt := "ἡ ἐλπὶς αὐτῶν ἀθανασίας πλήρης"
          transliteration := "hē elpis autōn athanasias plērēs"
          transmissionNotes :=
            "Composed in Greek and transmitted in the Septuagint codices, this passage addresses the " ++
            "fate of the righteous who appear to have died. See Ziegler, Sapientia Salomonis, Göttingen " ++
            "Septuagint." } },
    { id := "SRC.HISX.4EZRA"
      title := "Fourth Ezra, the judge's throne"
      payload := .historical
        { witness := "4 Ezra 7:33, Latin and Syriac versions of the Jewish apocalypse"
          dateRange := "Late first to early second century CE (composition after 70 CE)"
          language := .latin
          originalExcerpt := "et revelabitur Altissimus super sedem iudicii | ܘܢܬܓܠܐ ܡܪܝܡܐ ܥܠ ܟܘܪܣܝܐ ܕܕܝܢܐ"
          transliteration := "et revelabitur Altissimus super sedem iudicii | wntglʾ mrymʾ ʿl kwrsyʾ ddynʾ"
          transmissionNotes :=
            "Latin and Syriac preserve the judgment scene through a Greek intermediary. The proposed " ++
            "Hebrew original is lost. The Syriac also spans 7:36-105, missing from many Latin copies " ++
            "but recovered in others. See the Vulgate edition of Weber and Gryson and the Syriac " ++
            "Ambrosian codex B. 21 inf." } },
    { id := "SRC.HISX.PS.SOL.17"
      title := "Psalms of Solomon, petition for a Davidic king"
      payload := .historical
        { witness := "Psalms of Solomon 17:21 (Greek numbering)"
          dateRange := "First century BCE, often read against the Roman intervention of 63 BCE"
          language := .greek
          originalExcerpt := "ἀνάστησον αὐτοῖς τὸν βασιλέα αὐτῶν υἱὸν Δαυιδ"
          transliteration := "anastēson autois ton basilea autōn huion Dauid"
          transmissionNotes :=
            "The psalm survives in Greek and Syriac manuscript traditions. A Hebrew antecedent is often " ++
            "proposed. The wording cited is Greek and the speaker addresses the Lord. See R. B. Wright, " ++
            "The Psalms of Solomon, critical edition." } },
    { id := "SRC.HISX.LXX.PENTA"
      title := "Greek Pentateuch, the divine name at the bush"
      payload := .historical
        { witness := "Old Greek Exodus 3:14, rendering the Hebrew reply to Moses"
          dateRange := "Third century BCE (usual date of the Greek Pentateuch)"
          language := .greek
          originalExcerpt := "ἐγώ εἰμι ὁ ὤν"
          transliteration := "egō eimi ho ōn"
          transmissionNotes :=
            "The translator renders the Hebrew verbal formula with a finite verb and a substantival " ++
            "participle. Wevers, Exodus, Göttingen Septuagint, edits the Old Greek from the manuscript " ++
            "tradition. The wording documents a translation decision at this verse." } },
    { id := "SRC.HISX.BABYLONIAN.TALMUD.SANH"
      title := "Babylonian Talmud, resurrection and the world to come"
      payload := .historical
        { witness := "b. Sanhedrin 90a, opening mishnah and ensuing discussion"
          dateRange :=
            "Mishnaic formulation c. 200 CE. Babylonian discussion and redaction c. fifth to seventh centuries CE."
          language := .hebrew
          originalExcerpt := "האומר אין תחיית המתים מן התורה"
          transliteration := "hāʾōmēr ʾēn təḥiyyat hammētīm min hattôrāh"
          transmissionNotes :=
            "The quoted clause is the Hebrew mishnah embedded in a tractate with Babylonian Aramaic " ++
            "discussion. The folio number follows the printed Bavli. The following discussion asks why " ++
            "denial affects one's share and proceeds to scriptural arguments for resurrection." } },

    -- Patristic, conciliar and medieval texts
    { id := "SRC.HISX.CLEMENT.ALEX.STROM"
      title := "Clement of Alexandria on Greek philosophy"
      payload := .historical
        { witness := "Stromateis I.5.28.1"
          dateRange := "Late second to early third century CE"
          language := .greek
          originalExcerpt := "εἰς δικαιοσύνην Ἕλλησιν ἀναγκαία φιλοσοφία"
          transliteration := "eis dikaiosynēn Hellēsin anankaia philosophia"
          transmissionNotes :=
            "Clement situates Greek philosophy before Christ's coming and calls it a preparation for " ++
            "faith. The principal Greek witness is Florence, Biblioteca Medicea Laurenziana, Plut. 5.3. " ++
            "See Stählin's edition of the Stromateis." } },
    { id := "SRC.HISX.BASIL.HEX"
      title := "Basil of Caesarea on the beginning of time"
      payload := .historical
        { witness := "Homilies on the Hexaemeron I.6"
          dateRange := "Fourth century CE, before Basil's death in 379"
          language := .greek
          originalExcerpt := "ἡ τοῦ χρόνου ἀρχὴ οὔπω χρόνος"
          transliteration := "hē tou chronou archē oupō chronos"
          transmissionNotes :=
            "The Greek homily compares the beginning of time with the beginning of a road. Eustathius " ++
            "also translated the homilies into Latin. The Greek collection of nine homilies is edited " ++
            "by Giet, Sources chrétiennes 26 bis." } },
    { id := "SRC.HISX.GREGORYNAZ.OR"
      title := "Gregory of Nazianzus on the humanity assumed by Christ"
      payload := .historical
        { witness := "Theological Oration 29.19 and First Letter to Cledonius 101.32 (quoted)"
          dateRange := "Oration c. 380 CE, letter c. 382 CE"
          language := .greek
          originalExcerpt := "τὸ γὰρ ἀπρόσληπτον ἀθεράπευτον"
          transliteration := "to gar aproslēpton atherapeuton"
          transmissionNotes :=
            "The clause is from the first letter to Cledonius in the controversy over Christ's human " ++
            "mind. Gallay edits the Greek letters in Sources chrétiennes 208 and the orations in volume " ++
            "250. Williams and Wickham translate both in On God and Christ." } },
    { id := "SRC.HISX.CHRYSOSTOM.HOM"
      title := "John Chrysostom on the naked body of Christ"
      payload := .historical
        { witness := "Homilies on Matthew 50.3, on Matthew 14:34-36 and 25:35-40"
          dateRange := "Late fourth century CE, usually placed at Antioch c. 390"
          language := .greek
          originalExcerpt := "μὴ περιίδῃς αὐτὸν γυμνόν"
          transliteration := "mē periidēs auton gymnon"
          transmissionNotes :=
            "In the Greek homily the question about honoring Christ's body leads from silk in the " ++
            "church to a person shivering outside. See In Matthaeum homilia 50, PG 58, 508-509." } },
    { id := "SRC.HISX.MAXIMUS.AMBIGUA"
      title := "Maximus the Confessor on creation and human choice"
      payload := .historical
        { witness := "Ambigua to John, difficulty 41 (PG 91, 1305B to 1308D)"
          dateRange := "First half of the seventh century CE, usually c. 628-630"
          language := .greek
          originalExcerpt := "οἱονεὶ σύνδεσμός τις φυσικός … παρὰ φύσιν ἑκὼν ἀνοήτως κεκίνηται"
          transliteration := "hoionei syndesmos tis physikos … para physin hekōn anoētōs kekinētai"
          transmissionNotes :=
            "The two clauses occur in the same difficulty. The first names humanity's place among the " ++
            "divisions of creation. The second describes the voluntary misuse of its unifying power. " ++
            "See the Greek text and translation in Constas, On Difficulties in the Church Fathers, II." } },
    { id := "SRC.HISX.JOHNDAMASCUS.FIDE"
      title := "John of Damascus on knowing God"
      payload := .historical
        { witness := "Expositio fidei 4 (traditional book I.4)"
          dateRange := "First half of the eighth century CE"
          language := .greek
          originalExcerpt := "ἄπειρον οὖν τὸ θεῖον καὶ ἀκατάληπτον"
          transliteration := "apeiron oun to theion kai akatalēpton"
          transmissionNotes :=
            "Kotter, Die Schriften des Johannes von Damaskos II, edits the Greek in a continuous series " ++
            "of sections. The four-book division is familiar from the Latin tradition. Both systems " ++
            "locate this distinction between knowing that God is and grasping divine essence." } },
    { id := "SRC.HISX.CONSTANTINOPLE.381"
      title := "Constantinople I, the creed on the Holy Spirit"
      payload := .historical
        { witness := "Creed attributed to the 150 fathers, Spirit clause, as read at Chalcedon"
          dateRange := "Attributed to 381 CE, with conciliar attestation in 451 CE"
          language := .greek
          originalExcerpt := "τὸ σὺν πατρὶ καὶ υἱῷ συμπροσκυνούμενον καὶ συνδοξαζόμενον"
          transliteration := "to syn patri kai huiō symproskynoumenon kai syndoxazomenon"
          transmissionNotes :=
            "The Chalcedonian acts transmit the Greek confession attributed to Constantinople alongside " ++
            "the creed of Nicaea. Its Spirit clause places worship and glorification together. See " ++
            "Tanner, Decrees of the Ecumenical Councils, I, under Constantinople I." } },
    { id := "SRC.HISX.CONSTANTINOPLE.553"
      title := "Constantinople II and the anti-Origenist anathemas"
      payload := .historical
        { witness :=
            "First of the fifteen anti-Origenist articles associated with 553, Greek and Latin (compare conciliar anathema 11)"
          dateRange := "Sixth century CE, with distinct proceedings in 543 and 553"
          language := .greek
          originalExcerpt :=
            "τὴν μυθώδη προΰπαρξιν τῶν ψυχῶν καὶ τὴν ταύτῃ ἑπομένην τερατώδη ἀποκατάστασιν | quae ex illa consequitur monstruosam restitutionem"
          transliteration :=
            "tēn mythōdē prohyparxin tōn psychōn kai tēn tautē hepomenēn teratōdē apokatastasin | quae ex illa consequitur monstruosam restitutionem"
          transmissionNotes :=
            "The received text of the council's anathema 11 names Origen. The fifteen articles " ++
            "circulate separately from the formal session acts, preserved chiefly in Latin, and their " ++
            "precise conciliar standing is disputed. Justinian's 543 anathema 9 explicitly addresses " ++
            "temporary punishment. See the texts in Mansi IX and the discussion in Price, The Acts of " ++
            "the Council of Constantinople of 553. Percival translates both sets of articles at " ++
            "https://www.newadvent.org/fathers/3812.htm." } },
    { id := "SRC.HISX.AQUINAS.ST"
      title := "Thomas Aquinas on five ways, simplicity and relations"
      payload :=
        let excerpt :=
          "Deum esse quinque viis probari potest … Deus nullo modo compositus est, sed est omnino simplex"
        .historical
          { witness :=
              "Summa theologiae I, q. 2 a. 3 and q. 3 a. 7 (both respondeo), read with q. 28 aa. 2-3 and q. 45 a. 6"
            dateRange := "Prima pars c. 1265-1268 CE"
            language := .latin
            originalExcerpt := excerpt
            transliteration := excerpt
            transmissionNotes :=
              "The clauses come from two different articles in the Latin Prima pars. Each occurs in " ++
              "Aquinas's own response after the objections. The Leonine edition, Opera omnia IV, " ++
              "contains both passages and the later treatment of the relations. The Latin of q. 3 is at " ++
              "https://www.corpusthomisticum.org/sth1003.html." } },
    { id := "SRC.HISX.MAIMONIDES.GUIDE"
      title := "Maimonides on negative attributes"
      payload := .historical
        { witness := "Dalālat al-ḥāʾirīn I.58, Judeo-Arabic with Samuel ibn Tibbon's Hebrew version"
          dateRange := "Guide c. 1185-1191 CE, Ibn Tibbon's translation completed in 1204"
          language := .hebrew
          originalExcerpt := "וצף אללה עז וג'ל באלסואלב הו אלוצף אלצחיח | בשלילות הוא התאור האמיתי"
          transliteration :=
            "waṣf Allāh ʿazza wa-jalla bi-l-sawālib huwa al-waṣf al-ṣaḥīḥ | bišlilōt huʾ hat-tēʾūr hāʾamittī"
          transmissionNotes :=
            "The first phrase is Arabic in Hebrew letters. The second is from Ibn Tibbon's Hebrew " ++
            "translation. Compare the Judeo-Arabic text in Munk, Le Guide des égarés, I.58. The shared " ++
            "script masks a difference of language." } },
    { id := "SRC.HISX.ALGHAZALI.TAHAFUT"
      title := "Al-Ghazālī on willing a beginning and on customary causation"
      payload := .historical
        { witness :=
            "Tahāfut al-falāsifa, discussions 1 and 17, Arabic with Marmura's English for the final clause"
          dateRange := "Late eleventh century CE, completed c. 1095"
          language := .english
          originalExcerpt :=
            "إن العالم حدث بإرادة قديمة … الاقتران بين ما يعتقد في العادة سببا وما يعتقد مسببا ليس ضروريا عندنا | is not necessary, according to us"
          transliteration :=
            "inna al-ʿālama ḥadatha bi-irādatin qadīma … al-iqtirān bayna mā yuʿtaqadu fī al-ʿādati sababan wa-mā yuʿtaqadu musabbaban laysa ḍarūriyyan ʿindanā | is not necessary, according to us"
          transmissionNotes :=
            "The first passage is an objection to the philosophers' case for an eternal world. The " ++
            "second opens the discussion of customary causal conjunction. The Arabic text and the " ++
            "quoted English appear in Marmura's parallel edition, The Incoherence of the Philosophers." } },
    { id := "SRC.HISX.IBNSINA.SHIFA"
      title := "Ibn Sīnā on the Necessary Existent"
      payload := .historical
        { witness := "Al-Shifāʾ, al-Ilāhiyyāt I.6, Arabic with the Latin Liber de philosophia prima I.6"
          dateRange := "Early eleventh century CE, with a twelfth-century Latin translation"
          language := .arabic
          originalExcerpt := "الواجب الوجود بذاته لا علة له | necesse esse per se non habet causam"
          transliteration :=
            "al-wājib al-wujūd bi-dhātihi lā ʿillata lahu | necesse esse per se non habet causam"
          transmissionNotes :=
            "The Arabic contrasts what is necessary in itself with what is possible in itself. The " ++
            "accompanying Latin excerpt comes from the medieval translation, which uses per se. " ++
            "Compare Marmura's Arabic text, The Metaphysics of The Healing, with van Riet's Avicenna " ++
            "Latinus, Liber de philosophia prima I-IV." } },

    -- Classical, comparative and modern philosophy
    { id := "SRC.HISX.PLATO.TIMAEUS"
      title := "Plato, the maker's goodness"
      payload := .historical
        { witness := "Timaeus 29e, read with 28a to 30a"
          dateRange := "Fourth century BCE, usually assigned to Plato's later dialogues"
          language := .greek
          originalExcerpt := "ἀγαθὸς ἦν, ἀγαθῷ δὲ οὐδεὶς περὶ οὐδενὸς οὐδέποτε ἐγγίγνεται φθόνος"
          transliteration := "agathos ēn, agathō de oudeis peri oudenos oudepote engignetai phthonos"
          transmissionNotes :=
            "Burnet, Platonis opera IV, edits the medieval Greek tradition. Calcidius's late antique " ++
            "Latin translation also covers this part of Timaeus's speech. The passage explains the " ++
            "maker's choice of order by reference to his goodness." } },
    { id := "SRC.HISX.PLATO.REPUBLIC"
      title := "Plato, the Good in the analogy of the sun"
      payload := .historical
        { witness := "Republic VI, 508e to 509b, especially 509b"
          dateRange := "Fourth century BCE, commonly dated c. 380-370"
          language := .greek
          originalExcerpt := "ἐπέκεινα τῆς οὐσίας πρεσβείᾳ καὶ δυνάμει"
          transliteration := "epekeina tēs ousias presbeia kai dynamei"
          transmissionNotes :=
            "Socrates compares the Good's role in knowing and being to the sun's role in sight and " ++
            "growth. Parisinus graecus 1807 is a major Greek witness to the Republic. See Slings, " ++
            "Platonis Rempublicam, at 509b." } },
    { id := "SRC.HISX.ARISTOTLE.METAPHYS"
      title := "Aristotle, the unmoved mover"
      payload := .historical
        { witness := "Metaphysics XII (Lambda) 7, 1072a26 to 1072b4"
          dateRange := "Fourth century BCE, before 322"
          language := .greek
          originalExcerpt := "κινεῖ δὴ ὡς ἐρώμενον"
          transliteration := "kinei dē hōs erōmenon"
          transmissionNotes :=
            "The Greek participle presents the mover as an object of love. Book Lambda survives in the " ++
            "Greek manuscript tradition of the Metaphysics. The Bekker reference identifies the clause " ++
            "across editions, including Jaeger's Aristotelis Metaphysica." } },
    { id := "SRC.HISX.ARISTOTLE.EN"
      title := "Aristotle, human flourishing and virtue"
      payload := .historical
        { witness := "Nicomachean Ethics I.7, 1098a16-18"
          dateRange := "Fourth century BCE, before 322"
          language := .greek
          originalExcerpt := "τὸ ἀνθρώπινον ἀγαθὸν ψυχῆς ἐνέργεια γίνεται κατ᾽ ἀρετήν"
          transliteration := "to anthrōpinon agathon psychēs energeia ginetai kat’ aretēn"
          transmissionNotes :=
            "Bywater's Aristotelis Ethica Nicomachea edits the Greek text. In the same paragraph " ++
            "Aristotle qualifies the account of flourishing by the completeness of a life. The Bekker " ++
            "reference fixes the place in the function argument." } },
    { id := "SRC.HISX.EPICTETUS.ENCHIR"
      title := "Epictetus, what depends on us"
      payload := .historical
        { witness := "Encheiridion 1.1, compiled by Arrian"
          dateRange := "Early to mid-second century CE"
          language := .greek
          originalExcerpt := "τῶν ὄντων τὰ μέν ἐστιν ἐφ᾽ ἡμῖν, τὰ δὲ οὐκ ἐφ᾽ ἡμῖν"
          transliteration := "tōn ontōn ta men estin eph’ hēmin, ta de ouk eph’ hēmin"
          transmissionNotes :=
            "Arrian distilled Epictetus's teaching into a handbook. Simplicius's commentary and later " ++
            "Christian adaptations supplement the direct Greek manuscripts. Boter's edition, The " ++
            "Encheiridion of Epictetus and Its Three Christian Adaptations, distinguishes these " ++
            "witnesses." } },
    { id := "SRC.HISX.MARCUSAURELIUS.MED"
      title := "Marcus Aurelius, reason shared among rational creatures"
      payload := .historical
        { witness := "Meditations VII.9"
          dateRange := "Second century CE, composed before 180"
          language := .greek
          originalExcerpt := "λόγος κοινὸς πάντων τῶν νοερῶν ζῴων"
          transliteration := "logos koinos pantōn tōn noerōn zōōn"
          transmissionNotes :=
            "The Greek meditation places shared reason alongside one cosmos and one law. Vaticanus " ++
            "graecus 1950 and the lost exemplar behind Xylander's 1559 printing are major witnesses. " ++
            "See Farquharson, The Meditations of the Emperor Marcus Antoninus." } },
    { id := "SRC.HISX.NAGARJUNA.MMK"
      title := "Nāgārjuna, dependent origination and emptiness"
      payload := .historical
        { witness := "Mūlamadhyamakakārikā 24.18ab, Sanskrit with Garfield's English from Tibetan"
          dateRange := "Second to third century CE"
          language := .english
          originalExcerpt :=
            "यः प्रतीत्यसमुत्पादः शून्यतां तां प्रचक्ष्महे | Whatever is dependently co-arisen / That is explained to be emptiness"
          transliteration :=
            "yaḥ pratītyasamutpādaḥ śūnyatāṃ tāṃ pracakṣmahe | Whatever is dependently co-arisen / That is explained to be emptiness"
          transmissionNotes :=
            "The Sanskrit verse is transmitted with Candrakīrti's Prasannapadā and is printed here in " ++
            "Devanagari. Compare de Jong's Sanskrit edition and Garfield's Tibetan-based The " ++
            "Fundamental Wisdom of the Middle Way. The second half treats dependent designation and the " ++
            "middle path." } },
    { id := "SRC.HISX.PALI.ANATTALAKKHANA"
      title := "The discourse on the characteristic of non-self"
      payload := .historical
        { witness := "Anattalakkhaṇa Sutta, Saṃyutta Nikāya 22.59 (PTS S III 66), Pāli with Bodhi's English"
          dateRange := "Oral transmission in the last centuries BCE, with later redaction and copies"
          language := .english
          originalExcerpt := "रूपं, भिक्खवे, अनत्ता | Bhikkhus, form is nonself"
          transliteration := "rūpaṃ, bhikkhave, anattā | Bhikkhus, form is nonself"
          transmissionNotes :=
            "The opening predicate about form recurs for feeling, perception, formations and " ++
            "consciousness. Devanagari and the Roman transcription represent the same Pāli, transmitted " ++
            "in several scripts. Compare the PTS Saṃyutta Nikāya III and Bodhi, The Connected " ++
            "Discourses of the Buddha." } },
    { id := "SRC.HISX.KANT.KPV"
      title := "Immanuel Kant, postulates of practical reason"
      payload :=
        let excerpt :=
          "Diese Postulate sind die der Unsterblichkeit, der Freiheit … und des Daseins Gottes | These postulates are those of immortality, freedom positively considered … and the existence of God"
        .historical
          { witness :=
              "Kritik der praktischen Vernunft, Dialectic, Akademie 5:132, German with T. K. Abbott's English"
            dateRange := "First published in German in 1788 CE"
            language := .english
            originalExcerpt := excerpt
            transliteration := excerpt
            transmissionNotes :=
              "The Akademie edition gives the German list in the discussion of the highest good. The " ++
              "omitted words specify freedom as the causality of a being in the intelligible world. " ++
              "Abbott's translation supplies the English clause. See " ++
              "https://korpora.org/Kant/aa05/132.html." } },
    { id := "SRC.HISX.HUME.ENQUIRY.10"
      title := "David Hume on testimony to miracles"
      payload :=
        let excerpt :=
          "that its falsehood would be more miraculous, than the fact"
        .historical
          { witness :=
              "An Enquiry concerning Human Understanding, section X, part I, paragraph 13 (SBN 115-116)"
            dateRange := "First published in 1748 CE, wording from the 1777 edition"
            language := .english
            originalExcerpt := excerpt
            transliteration := excerpt
            transmissionNotes :=
              "The essay appeared in Philosophical Essays concerning Human Understanding and was " ++
              "retained in the retitled Enquiry. The 1777 text of section X.13 compares the report " ++
              "being false with the event occurring. Part II adds historical judgments about testimony. " ++
              "The English text is at https://davidhume.org/texts/e/10." } },
    { id := "SRC.HISX.BENTHAM.MILL.UTIL"
      title := "Jeremy Bentham and John Stuart Mill on the public standard of utility"
      payload :=
        let excerpt :=
          "the sum of the interests of the several members who compose it | that of all concerned"
        .historical
          { witness :=
              "Bentham, An Introduction to the Principles of Morals and Legislation I.4, and Mill, Utilitarianism II"
            dateRange :=
              "Bentham printed in 1780 and published in 1789 CE. Mill serialized in 1861 and issued in book form in 1863."
            language := .english
            originalExcerpt := excerpt
            transliteration := excerpt
            transmissionNotes :=
              "These clauses come from separate English works. Bentham defines the interest of a " ++
              "community. Mill's phrase identifies whose happiness counts, within a discussion that " ++
              "also distinguishes pleasures by quality." } },
    { id := "SRC.HISX.RAWLS.TOJ"
      title := "John Rawls, the veil and the difference principle"
      payload :=
        let excerpt :=
          "veil of ignorance … to the greatest benefit of the least advantaged"
        .historical
          { witness := "A Theory of Justice, §§24 and 46, revised edition"
            dateRange := "First English edition 1971 CE, revised English edition 1999"
            language := .english
            originalExcerpt := excerpt
            transliteration := excerpt
            transmissionNotes :=
              "Section 24 supplies the information restriction in the original position. Section 46 " ++
              "states the distributive condition alongside fair equality of opportunity and just " ++
              "savings. Both excerpts follow the revised Harvard edition." } },

    -- Sayings collections and biblical manuscripts
    { id := "SRC.HISX.GOSPEL.THOMAS"
      title := "Gospel of Thomas, interpreting the sayings"
      payload := .historical
        { witness := "Nag Hammadi Codex II, tractate 2, saying 1, page 32 lines 12-14"
          dateRange :=
            "Coptic copy, fourth century CE. Greek fragments of the collection, c. 200 to third century CE."
          language := .coptic
          originalExcerpt := "ⲡⲉⲧⲁϩⲉ ⲉⲑⲉⲣⲙⲏⲛⲉⲓⲁ ⲛ̄ⲛⲉⲉⲓϣⲁϫⲉ ϥⲛⲁϫⲓϯⲡⲉ ⲁⲛ ⲙ̄ⲡⲙⲟⲩ"
          transliteration := "petahe e-thermēneia n̄-neeišaje f-na-jitipe an m̄-p-mou"
          transmissionNotes :=
            "The Sahidic manuscript gives the saying at the head of the collection. P.Oxy. 654 " ++
            "preserves part of the corresponding Greek opening. Its lacunae and the differences among " ++
            "the surviving Greek sayings limit reconstruction of an earlier form. See Layton, Nag " ++
            "Hammadi Codex II, 2-7." } },
    { id := "SRC.HISX.ALEXANDRINUS"
      title := "Codex Alexandrinus, the longer ending of Mark"
      payload := .historical
        { witness := "Greek majuscule A (GA 02), Mark 16:9, British Library, Royal MS 1 D VIII"
          dateRange := "Fifth century CE (copy)"
          language := .greek
          originalExcerpt := "ἀναστὰς δὲ πρωῒ πρώτῃ σαββάτου"
          transliteration := "anastas de prōi prōtē sabbatou"
          transmissionNotes :=
            "The New Testament volume continues from Mark 16:8 into verses 9-20. The excerpt adds " ++
            "accents and word divisions to the majuscule text. The British Library manuscript and the " ++
            "British Museum facsimile identify the witness independently of a modern eclectic Greek " ++
            "text." } },
    { id := "SRC.HISX.BEZAE"
      title := "Codex Bezae, the Sabbath worker"
      payload := .historical
        { witness := "Codex Bezae Cantabrigiensis, GA 05 and Old Latin d (VL 5), after Luke 6:4"
          dateRange := "Late fourth to fifth century CE (copy)"
          language := .greek
          originalExcerpt := "εἰ μὲν οἶδας τί ποιεῖς, μακάριος εἶ | si quidem scis quod facis beatus es"
          transliteration := "ei men oidas ti poieis, makarios ei | si quidem scis quod facis beatus es"
          transmissionNotes :=
            "Cambridge University Library, Nn.2.41, places Greek and Old Latin on facing pages. Both " ++
            "sides give this Sabbath saying. The addition is a characteristic Western reading. Accents, " ++
            "punctuation and word division are normalized." } },
    { id := "SRC.HISX.LENINGRADENSIS"
      title := "Leningrad Codex, the pointed opening of Genesis"
      payload := .historical
        { witness := "St Petersburg, National Library of Russia, Evr. I B 19a, Genesis 1:1"
          dateRange := "1008/1009 CE by the colophon (commonly dated 1008 CE)"
          language := .hebrew
          originalExcerpt := "בְּרֵאשִׁית בָּרָא אֱלֹהִים"
          transliteration := "bərēʾšît bārāʾ ʾĕlōhîm"
          transmissionNotes :=
            "Samuel ben Jacob's codex preserves the consonants, Tiberian pointing, cantillation and " ++
            "Masorah together. This excerpt retains vowel points and omits cantillation. Biblia " ++
            "Hebraica Stuttgartensia takes this manuscript as its base text." } },
    -- Hinge 3 Second-Temple and early epigraphic/liturgical witnesses
    { id := "SRC.HISX.PHILO.CHER.127"
      title := "Philo of Alexandria, De cherubim 127 (Logos as cosmic instrument)"
      payload := .historical
        { witness := "Philo of Alexandria, De cherubim 127 (Cohn-Wendland)"
          dateRange := "First half of the 1st century CE"
          language := .greek
          originalExcerpt := "ὄργανον δὲ λόγον θεοῦ δι’ οὗ κατεσκευάσθη"
          transliteration := "organon de logon theou di' hou kateskeuasthe"
          transmissionNotes :=
            "Philosophical exegesis distinguishing God as cause from God's Logos as the instrument " ++
            "through which the cosmos was constructed. Supplies a direct first-century Jewish " ++
            "comparator for cosmic 'through whom' mediation without personal incarnation or cult " ++
            "addressed to the instrument." } },
    { id := "SRC.HISX.KEFAR.OTHNAY.AKEPTOUS"
      title := "Kefar Othnay (Megiddo) Christian prayer-hall mosaic inscription of Akeptous"
      payload := .historical
        { witness := "Kefar Othnay (Legio / Megiddo), western inscription of the southern mosaic panel"
          dateRange := "3rd century CE (c. 230 CE proposed by excavators Tepper & Di Segni; later 3rd-century installation also debated)"
          language := .greek
          originalExcerpt := "Θ(ε)ῷ Ἰ(ησο)ῦ Χ(ριστ)ῷ"
          transliteration := "Theo Iesou Christo (abbreviated nomina sacra ΘΩ ΙΥ ΧΩ)"
          transmissionNotes :=
            "Excavated mosaic dedication in which the donor Akeptous offers a table as a memorial " ++
            "to God Jesus Christ (Tepper and Di Segni, IAA 2006, pp. 35-36). Physically attests " ++
            "local dedicatory address to Jesus as God in the dative without describing sacrificial " ++
            "ritual or settling first-century chronology." } },
    { id := "SRC.HISX.POXY.1786"
      title := "Oxyrhynchus Christian Hymn with Musical Notation (P.Oxy. XV 1786)"
      payload := .historical
        { witness := "P.Oxy. XV 1786, lines 3-5 (Grenfell and Hunt 1922; Cosgrove 2011)"
          dateRange := "Late 3rd century CE"
          language := .greek
          originalExcerpt := "[π]ατερα χʼ υιον χʼ αγιον πνευμα"
          transliteration := "[p]atera kh' huion kh' hagion pneuma"
          transmissionNotes :=
            "Written on the reverse of a grain account with ancient Greek vocal musical notation " ++
            "and repeated amen. Physically documents triadic liturgical singing in the late third " ++
            "century as a later reception witness rather than first-century evidence." } },
    { id := "SRC.HISX.ALEXAMENOS.GRAFFITO"
      title := "Palatine Hill Alexamenos Graffito (Rome)"
      payload := .historical
        { witness := "Palatine Hill Paedagogium graffito, Rome (discovered 1857; Palatine Museum)"
          dateRange := "ca. 200 CE (late 2nd to early 3rd century CE, Severan period)"
          language := .greek
          originalExcerpt := "ΑΛΕΞΑΜΕΝΟϹ ϹΕΒΕΤΕ ΘΕΟΝ"
          transliteration := "Alexamenos sebete theon (normalized: Alexamenos sebetai theon)"
          transmissionNotes :=
            "Hostile Roman wall inscription depicting a youth venerating a crucified donkey-headed " ++
            "figure with the caption 'Alexamenos worships [his] god' (phonetic itacism sebete for " ++
            "sebetai). Supplies an independent, non-Christian epigraphic witness that outsiders in " ++
            "Rome around 200 CE recognized ordinary Christians as worshiping a crucified figure as " ++
            "theos (God)." } }
  ]

/-- Explicit interpretive options, each tied to a passage in the source list. -/
def historicalExtendedReadings : List ReadingOption :=
  [
    -- Jewish literature and ancient versions
    { readingId := "R.HISX.4Q521.MESSIANIC_AGENT"
      sourceId := "SRC.HISX.4Q521"
      label := "The anointed one carries out the works"
      originalBasis :=
        "Heaven and earth heed God's anointed in column II line 1. Carrying that agent forward into " ++
        "line 12 makes healing the wounded, raising the dead and addressing the poor signs of a " ++
        "messianic commission."
      formalParameterTag := "hinge3.commissionedAgent.messianic_healing"
      isContested := true },
    { readingId := "R.HISX.4Q521.DIVINE_SUBJECT"
      sourceId := "SRC.HISX.4Q521"
      label := "The Lord acts in the messianic age"
      originalBasis :=
        "Line 11 expressly names the Lord as the one who will do wonders. Keeping that subject for the " ++
        "verbs in line 12 assigns the works to God and leaves the anointed one's part in performing " ++
        "them open."
      formalParameterTag := "hinge3.agency.divine_subject_of_wonders"
      isContested := true },
    { readingId := "R.HISX.1QS.DIVIDED_HEART"
      sourceId := "SRC.HISX.1QS"
      label := "Two spirits contend in one heart"
      originalBasis :=
        "The same heart hosts the struggle in IV 23, while IV 18-21 sets a limit to perversity at the " ++
        "visitation. A model of moral formation can allow divided allegiance in the present and " ++
        "purification at judgment."
      formalParameterTag := "formation.moral_agency.contending_dispositions"
      isContested := true },
    { readingId := "R.HISX.11QMELCH.HEAVENLY_JUDGE"
      sourceId := "SRC.HISX.11QMELCH"
      label := "Melchizedek exercises heavenly judgment"
      originalBasis :=
        "The year of favor in II 9 belongs to Melchizedek. Line 10 introduces Psalm 82 as something " ++
        "written about him. Reading the psalm's judge as his designation allows a heavenly agent to " ++
        "exercise a divine judicial prerogative."
      formalParameterTag := "hinge3.agency.heavenly_judge"
      isContested := true },
    { readingId := "R.HISX.11QMELCH.DELEGATED_JUSTICE"
      sourceId := "SRC.HISX.11QMELCH"
      label := "Melchizedek executes God's judgments"
      originalBasis :=
        "Line 13 describes Melchizedek carrying out God's judgments against Belial. Possession of the " ++
        "judgments supplies a textual reason to distinguish the authority that issues them from the " ++
        "figure who executes them."
      formalParameterTag := "hinge3.commissionedAgent.delegated_judgment"
      isContested := true },
    { readingId := "R.HISX.1ENOCH.INTERMEDIATE_JUDGMENT"
      sourceId := "SRC.HISX.1ENOCH"
      label := "The dead await a further judgment"
      originalBasis :=
        "In 22:3-4 the hollows receive the dead for an appointed interval. The great judgment marks its " ++
        "endpoint, yielding distinct intermediate and final states in a model of the afterlife."
      formalParameterTag := "finality.intermediate_state.appointed_judgment"
      isContested := false },
    { readingId := "R.HISX.1ENOCH.CHOSEN_JUDGE"
      sourceId := "SRC.HISX.1ENOCH"
      label := "A chosen figure confronts rulers"
      originalBasis :=
        "In the Ethiopic Parables the Son of Man is identified in 46:3 and displaces earthly rulers in " ++
        "46:4. This supplies a Jewish precedent for a chosen eschatological agent. Dating that " ++
        "precedent depends on the Parables themselves."
      formalParameterTag := "hinge3.commissionedAgent.enochic_son_of_man"
      isContested := true },
    { readingId := "R.HISX.2MACC.7.BODILY_RESTITUTION"
      sourceId := "SRC.HISX.2MACC.7"
      label := "The martyr expects his own limbs back"
      originalBasis :=
        "The demonstrative in 7:11 points to the bodily members the third brother offers in 7:10. His " ++
        "expectation that God will return them supports a resurrection model with continuity of the " ++
        "embodied sufferer."
      formalParameterTag := "history.resurrection.martyr_bodily_identity"
      isContested := false },
    { readingId := "R.HISX.WISDOM.SOL.RIGHTEOUS_HOPE"
      sourceId := "SRC.HISX.WISDOM.SOL"
      label := "Immortality is the hope of the righteous"
      originalBasis :=
        "The possessive in 3:4 picks up the righteous of 3:1. An inference about their future therefore " ++
        "has a narrower evidential scope than a premise that every soul is intrinsically " ++
        "indestructible."
      formalParameterTag := "finality.immortality.scope_of_promise"
      isContested := true },
    { readingId := "R.HISX.4EZRA.JUDICIAL_FINALITY"
      sourceId := "SRC.HISX.4EZRA"
      label := "The enthroned judge ends the interval of forbearance"
      originalBasis :=
        "The Latin and Syriac enthronement in 7:33 follows the return of the dead in 7:32. The Latin " ++
        "then speaks of mercy passing. This sequence supports a temporal boundary on opportunities to " ++
        "respond in Ezra's debate about justice."
      formalParameterTag := "hinge4.finality.judicial_boundary"
      isContested := true },
    { readingId := "R.HISX.PS.SOL.17.DAVIDIC_COMMISSION"
      sourceId := "SRC.HISX.PS.SOL.17"
      label := "God appoints the Davidic king"
      originalBasis :=
        "The petition asks the Lord to raise up a son of David for the people. Its grammar " ++
        "distinguishes the king from the addressee and supplies a baseline for comparing claims about " ++
        "messianic authority."
      formalParameterTag := "hinge3.commissionedAgent.davidic_kingship"
      isContested := false },
    { readingId := "R.HISX.LXX.PENTA.ONTOLOGICAL_NAME"
      sourceId := "SRC.HISX.LXX.PENTA"
      label := "The Greek participle permits an ontological reading"
      originalBasis :=
        "The translator uses a present participle with the article at Exodus 3:14. That form can be " ++
        "read as naming God by being itself, a move available to later Greek metaphysics."
      formalParameterTag := "metaphysics.divine_name.ontological_reading"
      isContested := true },
    { readingId := "R.HISX.LXX.PENTA.COVENANTAL_PRESENCE"
      sourceId := "SRC.HISX.LXX.PENTA"
      label := "The reply identifies the one who accompanies Moses"
      originalBasis :=
        "God promises to be with Moses in 3:12 and charges him with a message in 3:14-15. Within that " ++
        "exchange the name can function as a pledge of presence while leaving a theory of divine being " ++
        "open."
      formalParameterTag := "metaphysics.divine_name.promissory_presence"
      isContested := true },
    { readingId := "R.HISX.BABYLONIAN.TALMUD.SANH.TORAH_AND_RESURRECTION"
      sourceId := "SRC.HISX.BABYLONIAN.TALMUD.SANH"
      label := "Denial of resurrection bears on one's share"
      originalBasis :=
        "The opening mishnah singles out denial of resurrection from the Torah. The ensuing discussion " ++
        "relates denial to loss of a share in resurrection. The redacted tractate supplies a rabbinic " ++
        "boundary for comparison with earlier Jewish expectations."
      formalParameterTag := "history.resurrection.rabbinic_boundary"
      isContested := false },

    -- Patristic, conciliar and medieval texts
    { readingId := "R.HISX.CLEMENT.ALEX.STROM.PHILOSOPHICAL_PREPARATION"
      sourceId := "SRC.HISX.CLEMENT.ALEX.STROM"
      label := "Greek philosophy can prepare a person for faith"
      originalBasis :=
        "In I.5 Clement assigns philosophy a role in the Greeks' pursuit of righteousness and later " ++
        "calls it preparatory training. This allows reasoning outside the community to contribute to " ++
        "formation before explicit faith."
      formalParameterTag := "epistemology.revelation.philosophical_preparation"
      isContested := true },
    { readingId := "R.HISX.BASIL.HEX.BEGINNING_OF_TIME"
      sourceId := "SRC.HISX.BASIL.HEX"
      label := "Creation gives time its beginning"
      originalBasis :=
        "Basil reasons that the beginning of a road has no length as a road. Applying his analogy to " ++
        "Genesis makes a first temporal boundary intelligible without requiring an earlier interval for " ++
        "the act of creation."
      formalParameterTag := "metaphysics.creation.temporal_boundary"
      isContested := true },
    { readingId := "R.HISX.GREGORYNAZ.OR.FULL_ASSUMPTION"
      sourceId := "SRC.HISX.GREGORYNAZ.OR"
      label := "Healing requires the assumption of the human mind"
      originalBasis :=
        "The letter applies the maxim to the human mind excluded by Apollinarius. If a complete human " ++
        "nature is to be healed, body and rational mind must both belong to the humanity Christ " ++
        "assumes."
      formalParameterTag := "theology.incarnation.full_rational_humanity"
      isContested := true },
    { readingId := "R.HISX.GREGORYNAZ.OR.CORPORATE_HEALING"
      sourceId := "SRC.HISX.GREGORYNAZ.OR"
      label := "Union with the common humanity supports hope for all"
      originalBasis :=
        "The next sentence connects union with God to salvation, and 101.33 reasons from the whole " ++
        "Adam. Taking humanity corporately gives restorative hope a Christological basis that extends " ++
        "to everyone sharing that nature."
      formalParameterTag := "hinge4.restoration.common_humanity"
      isContested := true },
    { readingId := "R.HISX.GREGORYNAZ.OR.SCOPE_OF_ASSUMPTION"
      sourceId := "SRC.HISX.GREGORYNAZ.OR"
      label := "The maxim settles which faculties Christ assumes"
      originalBasis :=
        "The immediate dispute concerns what belongs to Christ's humanity. Moving from the healing of " ++
        "every human faculty to the final healing of every person adds a premise about each person's " ++
        "participation in that union."
      formalParameterTag := "hinge4.finality.nature_person_distinction"
      isContested := true },
    { readingId := "R.HISX.CHRYSOSTOM.HOM.NEIGHBOR_IN_NEED"
      sourceId := "SRC.HISX.CHRYSOSTOM.HOM"
      label := "Care for the poor makes worship answerable to the body"
      originalBasis :=
        "Chrysostom addresses a worshipper able to offer costly cloth while Christ is naked outside. " ++
        "Honoring the body in the liturgy creates a corresponding obligation to use wealth to meet a " ++
        "neighbor's bodily need."
      formalParameterTag := "ethics.wealth.duty_to_the_poor"
      isContested := false },
    { readingId := "R.HISX.MAXIMUS.AMBIGUA.COSMIC_MEDIATION"
      sourceId := "SRC.HISX.MAXIMUS.AMBIGUA"
      label := "Humanity can bring the divisions of creation together"
      originalBasis :=
        "In difficulty 41 the human being shares in the extremes it mediates. The incarnation then " ++
        "accomplishes the unification humanity failed to enact. This makes creaturely participation " ++
        "part of the account of cosmic reconciliation."
      formalParameterTag := "theology.creation.maximian_mediation"
      isContested := true },
    { readingId := "R.HISX.MAXIMUS.AMBIGUA.VOLUNTARY_MISUSE"
      sourceId := "SRC.HISX.MAXIMUS.AMBIGUA"
      label := "A unifying power can be turned toward division"
      originalBasis :=
        "Maximus explicitly calls the contrary movement voluntary. A will can exercise a natural " ++
        "capacity in a way that frustrates its end, so possession of that capacity alone cannot " ++
        "determine the agent's course."
      formalParameterTag := "agency.will.voluntary_misuse"
      isContested := true },
    { readingId := "R.HISX.JOHNDAMASCUS.FIDE.EPISTEMIC_LIMIT"
      sourceId := "SRC.HISX.JOHNDAMASCUS.FIDE"
      label := "Existence and essence bear different epistemic burdens"
      originalBasis :=
        "John opens I.4 by treating God's existence as evident and the divine nature as " ++
        "incomprehensible. An argument for existence can therefore leave the question of a creature's " ++
        "comprehension of that essence open."
      formalParameterTag := "epistemology.divine_attributes.essence_limit"
      isContested := false },
    { readingId := "R.HISX.CONSTANTINOPLE.381.COMMON_WORSHIP"
      sourceId := "SRC.HISX.CONSTANTINOPLE.381"
      label := "Worship of the Spirit supplies a triune constraint"
      originalBasis :=
        "The creed places the Spirit alongside Father and Son as a recipient of worship and glory. A " ++
        "reading that treats the Spirit as a creature must account for this public confession in the " ++
        "received Greek text."
      formalParameterTag := "theology.trinity.common_worship"
      isContested := false },
    { readingId := "R.HISX.CONSTANTINOPLE.553.BINDING_CONDEMNATION"
      sourceId := "SRC.HISX.CONSTANTINOPLE.553"
      label := "Received condemnation binds against pre-existence Origenism"
      originalBasis :=
        "Read with the naming of Origen in the received anathema 11, the first of the fifteen rejects " ++
        "souls' pre-existence and the restoration that follows from it. A theology receiving that " ++
        "condemnation as binding must exclude this account of origin and return."
      formalParameterTag := "hinge4.finality.condemned_preexistence_system"
      isContested := true },
    { readingId := "R.HISX.CONSTANTINOPLE.553.BROADER_RECEPTION"
      sourceId := "SRC.HISX.CONSTANTINOPLE.553"
      label := "Reception can also constrain necessary universal restoration"
      originalBasis :=
        "The ninth article of 543 condemns making the punishment of demons and impious people " ++
        "temporary. Reading the two sets together gives the broader objection historical force. That " ++
        "inference depends on the authority given to the earlier article."
      formalParameterTag := "hinge4.finality.broader_anti_restoration_reception"
      isContested := true },
    { readingId := "R.HISX.CONSTANTINOPLE.553.NON_ORIGENIST_HOPE"
      sourceId := "SRC.HISX.CONSTANTINOPLE.553"
      label := "Hope for restoration can fall outside the specified system"
      originalBasis :=
        "The first article qualifies the restoration as one that follows from pre-existence. A hope " ++
        "that persons might freely turn to God without pre-existent souls or a necessary cosmic return " ++
        "lacks that stated premise. Its standing on other grounds remains an open question."
      formalParameterTag := "hinge4.restoration.non_origenist_hope"
      isContested := true },
    { readingId := "R.HISX.AQUINAS.ST.FIVE_WAYS"
      sourceId := "SRC.HISX.AQUINAS.ST"
      label := "Causal arguments precede the inquiry into simplicity"
      originalBasis :=
        "I q. 2 a. 3 offers five routes beginning with motion, efficient causation, possibility and " ++
        "necessity, degrees of perfection, and the governance of things. The structure allows an " ++
        "argument for a first cause to be assessed before the further account of God's attributes."
      formalParameterTag := "metaphysics.natural_theology.five_ways"
      isContested := false },
    { readingId := "R.HISX.AQUINAS.ST.STRICT_SIMPLICITY"
      sourceId := "SRC.HISX.AQUINAS.ST"
      label := "Strict simplicity excludes distinct constituent powers"
      originalBasis :=
        "I q. 3 a. 7 rules out composition in God. Read with q. 28 a. 2, relations have the same " ++
        "reality as the divine essence. This constrains a model that assigns each divine person a " ++
        "separately constituted causal power."
      formalParameterTag := "worldview.ClassicalThomisticSimplicity.indivisible_act"
      isContested := true },
    { readingId := "R.HISX.AQUINAS.ST.RELATIONAL_AGENCY"
      sourceId := "SRC.HISX.AQUINAS.ST"
      label := "Real relations distinguish the persons in one creative act"
      originalBasis :=
        "I q. 28 a. 3 locates real distinction in opposed relations. In q. 45 a. 6 the Father creates " ++
        "through the Son and the Spirit in the one act common to the Trinity. These loci warrant " ++
        "personal attribution while preserving a single divine power."
      formalParameterTag := "theology.trinity.relational_agency"
      isContested := true },
    { readingId := "R.HISX.MAIMONIDES.GUIDE.NEGATIVE_ATTRIBUTES"
      sourceId := "SRC.HISX.MAIMONIDES.GUIDE"
      label := "Negation limits predication about God"
      originalBasis :=
        "In I.58 Maimonides treats negative description as accurate because it removes error without " ++
        "adding a constituent to the divine essence. This limits how univocally a model may transfer " ++
        "creaturely attributes to God."
      formalParameterTag := "metaphysics.divine_attributes.negative_predication"
      isContested := true },
    { readingId := "R.HISX.ALGHAZALI.TAHAFUT.WILLED_BEGINNING"
      sourceId := "SRC.HISX.ALGHAZALI.TAHAFUT"
      label := "An eternal will can specify a temporal beginning"
      originalBasis :=
        "In discussion 1 al-Ghazālī challenges the inference from an eternal cause to an eternal " ++
        "effect. An eternal will that specifies when the world begins supplies a kalām alternative to a " ++
        "necessary emanation."
      formalParameterTag := "worldview.IslamicClassicalKalam.temporal_specification"
      isContested := true },
    { readingId := "R.HISX.ALGHAZALI.TAHAFUT.CUSTOMARY_CAUSES"
      sourceId := "SRC.HISX.ALGHAZALI.TAHAFUT"
      label := "Repeated conjunction leaves causal necessity open"
      originalBasis :=
        "Discussion 17 separates the observation that fire accompanies burning from a demonstration " ++
        "that fire must produce burning. A model may therefore allow regular experience together with " ++
        "divine freedom to produce another outcome."
      formalParameterTag := "worldview.IslamicClassicalKalam.customary_conjunction"
      isContested := true },
    { readingId := "R.HISX.IBNSINA.SHIFA.MODAL_DEPENDENCE"
      sourceId := "SRC.HISX.IBNSINA.SHIFA"
      label := "What is possible in itself depends on a cause"
      originalBasis :=
        "I.6 contrasts the uncaused Necessary Existent with something possible in itself whose " ++
        "existence requires a cause. Dependence here concerns what accounts for existence even if the " ++
        "dependent being has always existed."
      formalParameterTag := "metaphysics.contingency.avicennian_necessity"
      isContested := true },

    -- Classical, comparative and modern philosophy
    { readingId := "R.HISX.PLATO.TIMAEUS.BENEVOLENT_CRAFT"
      sourceId := "SRC.HISX.PLATO.TIMAEUS"
      label := "The maker's goodness explains the choice of order"
      originalBasis :=
        "At 29e the absence of envy leads the maker to desire things as good as possible. The " ++
        "surrounding account of ordering what was in disorder offers a personal and purposive " ++
        "explanation, while leaving the origin of its material open."
      formalParameterTag := "metaphysics.teleology.benevolent_demiurge"
      isContested := true },
    { readingId := "R.HISX.PLATO.REPUBLIC.GOOD_AS_GROUND"
      sourceId := "SRC.HISX.PLATO.REPUBLIC"
      label := "The Good grounds intelligibility and being"
      originalBasis :=
        "In the analogy of the sun the Good gives knowable things both their knowability and their " ++
        "being. This supplies a starting point for an impersonal explanation by value. Turning that " ++
        "priority into a rule that selects one actual world requires a further premise."
      formalParameterTag := "worldview.AxiarchicImpersonalism.priority_of_good"
      isContested := true },
    { readingId := "R.HISX.ARISTOTLE.METAPHYS.FINAL_CAUSE"
      sourceId := "SRC.HISX.ARISTOTLE.METAPHYS"
      label := "The first mover moves as an object of desire"
      originalBasis :=
        "The beloved can move a lover while remaining unmoved. Applying this relation to cosmic motion " ++
        "gives final causality explanatory force. The argument at this locus leaves open what other " ++
        "kinds of causation belong to the mover."
      formalParameterTag := "metaphysics.causation.unmoved_final_cause"
      isContested := true },
    { readingId := "R.HISX.ARISTOTLE.EN.VIRTUOUS_ACTIVITY"
      sourceId := "SRC.HISX.ARISTOTLE.EN"
      label := "Flourishing consists in the exercise of virtue"
      originalBasis :=
        "The function argument moves from a characteristic human activity to doing it well across a " ++
        "complete life. It evaluates a life by the exercise of its capacities, giving a criterion of " ++
        "flourishing independent of a sum of pleasurable episodes."
      formalParameterTag := "ethics.flourishing.virtuous_activity"
      isContested := true },
    { readingId := "R.HISX.EPICTETUS.ENCHIR.RESPONSIBLE_JUDGMENT"
      sourceId := "SRC.HISX.EPICTETUS.ENCHIR"
      label := "Responsibility follows what is up to the agent"
      originalBasis :=
        "The examples in 1.1 put judgment and impulse within our power and place reputation and office " ++
        "outside it. The distinction assigns responsibility for responses even where an agent cannot " ++
        "secure the external outcome."
      formalParameterTag := "worldview.Stoicism.locus_of_responsibility"
      isContested := true },
    { readingId := "R.HISX.MARCUSAURELIUS.MED.COMMON_LOGOS"
      sourceId := "SRC.HISX.MARCUSAURELIUS.MED"
      label := "A common reason grounds membership in a moral community"
      originalBasis :=
        "VII.9 links one reason shared by rational creatures to one law in an ordered cosmos. The Stoic " ++
        "inference extends obligations across civic boundaries on the basis of rational kinship."
      formalParameterTag := "worldview.Stoicism.common_reason"
      isContested := true },
    { readingId := "R.HISX.NAGARJUNA.MMK.DEPENDENT_DESIGNATION"
      sourceId := "SRC.HISX.NAGARJUNA.MMK"
      label := "Dependent origination excludes intrinsic existence"
      originalBasis :=
        "The first half of 24.18 identifies dependent origination with emptiness, and the second " ++
        "connects it to dependent designation. A Madhyamaka model can retain conventional causal " ++
        "relations while denying them independent self-nature."
      formalParameterTag := "worldview.NonDualismAndAnatta.dependent_designation"
      isContested := true },
    { readingId := "R.HISX.PALI.ANATTALAKKHANA.AGGREGATES"
      sourceId := "SRC.HISX.PALI.ANATTALAKKHANA"
      label := "Each aggregate fails the test for self"
      originalBasis :=
        "The sutta asks whether form can be commanded to be a certain way and extends the inquiry to " ++
        "the other four aggregates. Failure of mastery and exposure to change undermine appropriation " ++
        "of any aggregate as an abiding self."
      formalParameterTag := "worldview.NonDualismAndAnatta.aggregate_nonself"
      isContested := true },
    { readingId := "R.HISX.KANT.KPV.PRACTICAL_POSTULATES"
      sourceId := "SRC.HISX.KANT.KPV"
      label := "The highest good supplies practical warrant"
      originalBasis :=
        "Kant's dialectic relates freedom to moral agency, immortality to progress toward conformity " ++
        "with the moral law, and God to the harmony of virtue and happiness. The postulates enter " ++
        "through the demands of practical reason."
      formalParameterTag := "worldview.KantianDeontology.practical_postulates"
      isContested := true },
    { readingId := "R.HISX.HUME.ENQUIRY.10.PRIOR_SKEPTICISM"
      sourceId := "SRC.HISX.HUME.ENQUIRY.10"
      label := "Experience sets a strong presumption against a miracle report"
      originalBasis :=
        "Part I weighs familiar regularity against testimony and part II questions how reports are " ++
        "formed and passed on. Prior skepticism can therefore set a high evidential threshold while " ++
        "allowing the stated exception in X.13."
      formalParameterTag := "history.testimony.humean_prior_skepticism"
      isContested := true },
    { readingId := "R.HISX.HUME.ENQUIRY.10.CONDITIONAL_LIKELIHOOD"
      sourceId := "SRC.HISX.HUME.ENQUIRY.10"
      label := "Testimony can overcome low prior odds"
      originalBasis :=
        "X.13 asks how extraordinary a false report would be. A Bayesian reconstruction multiplies " ++
        "prior miracle odds by P(T | M) / P(T | ¬M), where T is this testimony and M the proposed " ++
        "miracle. Both likelihoods depend on how these witnesses would report under each hypothesis."
      formalParameterTag := "history.testimony.bayesian_likelihood_ratio"
      isContested := true },
    { readingId := "R.HISX.BENTHAM.MILL.UTIL.AGGREGATE_INTEREST"
      sourceId := "SRC.HISX.BENTHAM.MILL.UTIL"
      label := "Each person's interest contributes to the common measure"
      originalBasis :=
        "Bentham builds community interest from individual interests and later asks about the extent of " ++
        "an act's effects. This supplies a basis for adding welfare across persons. A choice of " ++
        "population or time horizon needs its own defense."
      formalParameterTag := "worldview.TotalUtilitarianismAndLongtermism.aggregate_interest"
      isContested := true },
    { readingId := "R.HISX.BENTHAM.MILL.UTIL.QUALITATIVE_UTILITY"
      sourceId := "SRC.HISX.BENTHAM.MILL.UTIL"
      label := "Impartial concern allows qualitative rankings"
      originalBasis :=
        "Mill extends the standard to everyone affected while also invoking the judgments of those " ++
        "acquainted with both pleasures. A utility model following him needs a way to represent these " ++
        "rankings before aggregating welfare."
      formalParameterTag := "ethics.utility.qualitative_comparison"
      isContested := true },
    { readingId := "R.HISX.RAWLS.TOJ.LEAST_ADVANTAGED"
      sourceId := "SRC.HISX.RAWLS.TOJ"
      label := "Just inequalities must benefit the least advantaged"
      originalBasis :=
        "Parties in the original position lack knowledge of their eventual social positions. Rawls's " ++
        "final statement tests inequalities by the prospects of the least advantaged, subject to prior " ++
        "liberties, fair opportunity and just savings."
      formalParameterTag := "worldview.RawlsianContractualism.difference_principle"
      isContested := true },

    -- Sayings collections and biblical manuscripts
    { readingId := "R.HISX.GOSPEL.THOMAS.INTERPRETATION_AND_LIFE"
      sourceId := "SRC.HISX.GOSPEL.THOMAS"
      label := "Discovering the meaning of sayings promises life"
      originalBasis :=
        "Saying 1 predicates escape from tasting death of the person who finds the sayings' " ++
        "interpretation. It gives an explicit account of the route to life within a sayings collection, " ++
        "a point of comparison with passion and resurrection narratives."
      formalParameterTag := "history.soteriology.thomas_sayings"
      isContested := true },
    { readingId := "R.HISX.ALEXANDRINUS.LONG_ENDING"
      sourceId := "SRC.HISX.ALEXANDRINUS"
      label := "The longer ending of Mark was copied with the Gospel"
      originalBasis :=
        "The manuscript's text runs from 16:8 into the appearance beginning at 16:9. This dates the " ++
        "presence of the longer ending in this copy by the fifth century. Deciding its relation to the " ++
        "earliest text requires other witnesses."
      formalParameterTag := "transmission.stemmatics.mark_long_ending"
      isContested := false },
    { readingId := "R.HISX.BEZAE.BILINGUAL_VARIANT"
      sourceId := "SRC.HISX.BEZAE"
      label := "The two languages attest one local form of Luke"
      originalBasis :=
        "The Sabbath saying appears in the Greek and the facing Old Latin tradition of the same codex. " ++
        "Both sides attest the reading, but their physical and textual relationship limits the weight " ++
        "of treating them as independent witnesses."
      formalParameterTag := "transmission.stemmatics.bilingual_dependence"
      isContested := false },
    { readingId := "R.HISX.LENINGRADENSIS.POINTED_BASE"
      sourceId := "SRC.HISX.LENINGRADENSIS"
      label := "The colophon dates a complete pointed Masoretic witness"
      originalBasis :=
        "The points give the received reading of the consonants at Genesis 1:1. The dated codex anchors " ++
        "comparisons of both layers, while earlier consonantal witnesses must be evaluated with their " ++
        "own vocalization evidence."
      formalParameterTag := "transmission.masorah.dated_pointing"
      isContested := false },
    { readingId := "R.HISX.PHILO.CHER.COSMIC_INSTRUMENT_PRECEDENT"
      sourceId := "SRC.HISX.PHILO.CHER.127"
      label := "Pre-Christian Jewish exegesis already uses 'through whom' for a divine Logos instrument"
      originalBasis :=
        "Philo designates God as cause and Logos as instrument (organon di' hou) in constructing the " ++
        "cosmos, providing a Jewish lexical comparator for cosmic mediation without personal incarnation."
      formalParameterTag := "hinge3.commissionedAgent.philo_instrument_precedent"
      isContested := true },
    { readingId := "R.HISX.KEFAR.OTHNAY.DEDICATORY_DIVINE_ADDRESS"
      sourceId := "SRC.HISX.KEFAR.OTHNAY.AKEPTOUS"
      label := "Pre-Nicene epigraphy dedicates a liturgical table directly to 'God Jesus Christ'"
      originalBasis :=
        "The Kefar Othnay mosaic dative with nomina sacra attests concrete third-century material " ++
        "dedication to Jesus as God, though dated nearly two centuries after Paul."
      formalParameterTag := "hinge3.epigraphy.third_century_divine_dedication"
      isContested := true },
    { readingId := "R.HISX.KEFAR.OTHNAY.AGENT_CULTIC_EXCEPTION"
      sourceId := "SRC.HISX.KEFAR.OTHNAY.AKEPTOUS"
      label := "Commissioned-agent cultic-exception clause absorbs the Kefar Othnay liturgical dedication (15-bit agent spec)"
      originalBasis :=
        "Reads the Kefar Othnay dedicatory dative under an explicit ad hoc cultic-latreia " ++
        "exception clause added to the strict-agent specification."
      formalParameterTag := "hinge3.commissionedAgent.cultic_exception_clause"
      isContested := true },
    { readingId := "R.HISX.POXY.1786.TRIADIC_SUNG_RECEPTION"
      sourceId := "SRC.HISX.POXY.1786"
      label := "Late third-century musical score attests triadic hymnic reception"
      originalBasis :=
        "Line 4 coordinates Father, Son, and Holy Spirit with musical notation as a later reception " ++
        "witness without settling first-century metaphysics or equality of essence."
      formalParameterTag := "hinge3.liturgy.late_third_century_triadic_hymn"
      isContested := false },
    { readingId := "R.HISX.ALEXAMENOS.HOSTILE_DIVINE_WORSHIP_WITNESS"
      sourceId := "SRC.HISX.ALEXAMENOS.GRAFFITO"
      label := "Hostile Roman graffito independently attests worship of the crucified Christ as God"
      originalBasis :=
        "Around 200 CE on the Palatine Hill, a mocking non-Christian inscription ('Alexamenos " ++
        "worships god') independently confirms that pagan observers recognized Christian cultic " ++
        "devotion to a crucified figure as theos well before Nicaea."
      formalParameterTag := "hinge3.epigraphy.hostile_crucified_theos_witness"
      isContested := true },
    { readingId := "R.HISX.ALEXAMENOS.AGENT_CULTIC_EXCEPTION"
      sourceId := "SRC.HISX.ALEXAMENOS.GRAFFITO"
      label := "Commissioned-agent cultic-exception clause absorbs the Alexamenos worship witness (15-bit agent spec)"
      originalBasis :=
        "Reads the Palatine graffito's cultic devotion under an explicit ad hoc cultic-latreia " ++
        "exception clause added to the strict-agent specification."
      formalParameterTag := "hinge3.commissionedAgent.cultic_exception_clause"
      isContested := true }
  ]

theorem historicalExtendedSources_valid : sourceIdsValid historicalExtendedSources = true := by
  decide

theorem historicalExtendedReadings_valid :
    readingsValid historicalExtendedSources historicalExtendedReadings = true := by
  decide

theorem historicalExtendedSources_count : 35 ≤ historicalExtendedSources.length := by
  decide

end DDF.Sources
