import DDF.Sources.Schema

/-!
# Old Testament sources and readings

Passage labels use common English verse numbering. Each Masoretic witness gives the
Hebrew locator for its excerpt. The pointed clauses follow the Westminster Leningrad
Codex transcription of the manuscript underlying BHS. They retain vowels and maqqef,
with chant accents, meteg and punctuation omitted. Transliteration distinguishes
aleph from ayin, marks long vowels, and represents the written divine name as YHWH.

The Open Scriptures Hebrew Bible Project supplied the text and morphological analyses
used to check the excerpts (WLC text in the public domain, OSHB annotations under
CC BY 4.0). Lexical notes describe the forms in their local contexts.
https://github.com/openscriptures/morphhb

Greek comparisons follow the editions identified in A New English Translation of the
Septuagint. For the Pentateuchal fragments see the Qumran-Digital transcriptions of
4Q2, 4Q7, 4Q34 and 1Q5. The Jeremiah and Isaiah comparisons follow Discoveries in
the Judaean Desert XV and XXXII respectively.
https://ccat.sas.upenn.edu/nets/edition/
-/

namespace DDF.Sources

namespace InternalScriptureOT1
def lexical (headword transliteration morphology : String)
    (glossRange : List String) : LexicalTerm :=
  { headword, transliteration, morphology, glossRange }

def witness (editionOrManuscript variantNote stability : String) : TextualWitness :=
  { editionOrManuscript, variantNote, stability }

def mtWitness (locus observation stability : String) : TextualWitness :=
  witness "BHS / MT" (s!"{locus}. {observation}") stability

def anchor (id bookName verses title : String) (language : OriginalLanguage)
    (originalText transliteration : String) (keyTerms : List LexicalTerm)
    (witnesses : List TextualWitness) (genre addresseeScope : String) : SourceRecord :=
  let passage := s!"{bookName} {verses}"
  { id
    title := s!"{passage} ({title})"
    payload := .scripture {
      testament := "Old Testament"
      bookName, passage, language, originalText, transliteration, keyTerms, witnesses,
      genre, addresseeScope } }

end InternalScriptureOT1
open InternalScriptureOT1

/-- Short primary clauses with lexical, textual and audience information. -/
def otScriptureSources : List SourceRecord :=
  [
    -- Creation and divine identity
    anchor "SRC.OT.GEN.1.1-3" "Genesis" "1:1-3"
      "Heaven and earth at the beginning" .hebrew
      "בְּרֵאשִׁית בָּרָא אֱלֹהִים"
      "bərēʾšît bārāʾ ʾĕlōhîm"
      [lexical "רֵאשִׁית" "rēʾšît"
          "Feminine singular noun after the preposition bə. Its syntactic relation to the following \
           clause affects where the sentence begins."
          ["beginning", "first part", "firstfruits"],
       lexical "בָּרָא" "bārāʾ"
          "Qal perfect, third masculine singular. God is the subject and heaven and earth are its \
           marked objects."
          ["create", "bring into being"]]
      [mtWitness "Genesis 1:1"
          "A finite verb follows the initial time expression. Genesis 1:2 describes the earth, darkness \
           and deep before the first command."
          "The consonants allow debate over the opening clause's dependence on what follows.",
       witness "LXX, Genesis 1:1"
          "The Greek opens with en archē and a finite aorist, epoiēsen, presenting an independent \
           statement about God's making."
          "Early evidence for the sentence division. The Greek supplies no phrase meaning from nothing."]
      "Primeval creation narrative"
      "Israel's hearers encounter the origin of heaven and earth before any people or territory is \
       distinguished.",

    anchor "SRC.OT.GEN.1.26-28" "Genesis" "1:26-28"
      "Humankind as image and likeness" .hebrew
      "נַעֲשֶׂה אָדָם בְּצַלְמֵנוּ כִּדְמוּתֵנוּ"
      "naʿăśeh ʾādām bəṣalmēnû kidmûtēnû"
      [lexical "צֶלֶם" "ṣelem"
          "Masculine singular noun with bə and a first common plural suffix. The speaker proposes \
           making humankind in our image."
          ["image", "representation", "statue"],
       lexical "דְּמוּת" "dəmût"
          "Feminine singular noun with comparative kə and a first common plural suffix. It stands \
           parallel to image."
          ["likeness", "resemblance", "form"],
       lexical "עָשָׂה" "ʿāśâ"
          "נַעֲשֶׂה is a first-person plural Qal yiqtol. This final-he verb has no distinct cohortative \
           form here. The context gives it volitive force."
          ["make", "let us make"]]
      [mtWitness "Genesis 1:26"
          "The plural speech in Genesis 1:26 gives way to singular divine action in Genesis 1:27. The \
           latter includes male and female in the act of creation."
          "The Masoretic text juxtaposes image and likeness without a conjunction.",
       witness "Samaritan Pentateuch / Septuagint"
          "The Samaritan text reads וכדמותנו, with waw before likeness. The Greek likewise joins the \
           two expressions with καί."
          "Both witnesses explicitly coordinate image and likeness.",
       witness "4Q2, fragment 2, lines 1-2"
          "The fragmentary text has the image and likeness expressions restored in brackets. Neither \
           4QGen-g nor 4QGen-h1 preserves Genesis 1:26-28."
          "The restoration in 4Q2 supplies wording lost from the fragment."]
      "Creation narrative with blessing and commission"
      "God addresses male and female together about fruitfulness and rule over living creatures. The \
       Egyptian instruction for Merikare also calls humankind the creator's images.",

    anchor "SRC.OT.GEN.2.7" "Genesis" "2:7"
      "The earthling becomes a living being" .hebrew
      "וַיְהִי הָאָדָם לְנֶפֶשׁ חַיָּה"
      "wayhî hāʾādām lənepeš ḥayyâ"
      [lexical "נֶפֶשׁ" "nepeš"
          "Singular noun after resultative lə. It names what the human becomes. In expressions for \
           a dead person, Leviticus 21:11 has plural נַפְשֹׁת מֵת and Numbers 6:6 has singular נֶפֶשׁ מֵת."
          ["living being", "life", "person"],
       lexical "חַי" "ḥay"
          "Feminine singular adjective agreeing with nepeš. Genesis 1:24 uses the same pair for land \
           animals. Genesis 1:21 has נֶפֶשׁ הַחַיָּה, with the article on the adjective."
          ["living", "alive"]]
      [mtWitness "Genesis 2:7"
          "The final wayhî clause follows the acts of forming from dust and breathing life. Its \
           predicate is the two-word expression nepeš ḥayyâ."
          "The Masoretic and Samaritan texts give the resulting state as a living being.",
       witness "4Q2 / 4Q7, fragment 3"
          "4Q2 does not preserve Genesis 2:7. Of this verse, 4Q7 fragment 3 preserves part of the \
           opening verb. It lacks the concluding לְנֶפֶשׁ חַיָּה."
          "Neither fragment attests the predicate naming the living being."]
      "Garden narrative of human beginnings"
      "The narrator describes the first human to the hearer. The scene concerns bodily life before the \
       formation of a household.",

    anchor "SRC.OT.GEN.2.9-17" "Genesis" "2:9-17"
      "The two trees, work, permission and prohibition" .hebrew
      "וְעֵץ הַחַיִּים בְּתוֹךְ הַגָּן וְעֵץ הַדַּעַת טוֹב וָרָע … לְעָבְדָהּ וּלְשָׁמְרָהּ … מִכֹּל עֵץ הַגָּן אָכֹל תֹּאכֵל … וּמֵעֵץ הַדַּעַת טוֹב וָרָע לֹא תֹאכַל מִמֶּנּוּ … מוֹת תָּמוּת"
      "wəʿēṣ haḥayyîm bətôk haggān wəʿēṣ haddaʿat ṭôb wārāʿ … ləʿobdāh ûləšomrāh … mikkōl ʿēṣ haggān ʾākōl tōʾkēl … ûmēʿēṣ haddaʿat ṭôb wārāʿ lōʾ tōʾkal mimmennû … môt tāmût"
      [lexical "עבד / שמר" "ʿbd / šmr" "Paired Qal infinitives construct with ל and feminine singular suffixes in v. 15. Their referent requires interpretation." ["work or serve", "keep or guard"],
       lexical "אָכֹל תֹּאכֵל" "ʾākōl tōʾkēl" "Qal infinitive absolute and second masculine singular imperfect in the permission" ["you may freely eat"],
       lexical "מוֹת תָּמוּת" "môt tāmût" "Parallel infinitive absolute with a finite verb in the warning" ["you shall surely die"]]
      [witness "MT (BHS) / SP" "The narrator introduces the tree of knowledge in v. 9 before the prohibition of v. 17. Compare SP אכל תאכל and מות תמות." "The permission precedes the exception in both.",
       witness "Qumran-Digital, Gen 2:14-17, 4Q2 frg. 1 ii, lines 1-4"
         "In v. 15 לע֯בד֯[ה] [ו]לשמ֯ר֯ה and v. 16 אכ֯ל [תא]כ֯ל, brackets supply lost letters. Line 4 preserves מו֯ת ת֯מו֯ת."
         "Circles mark uncertain ink. No complete independent command may be inferred from the restorations.",
       witness "4Q8 frg. 2 line 1 (Qumran-Digital, Gen 2:17, also catalogued separately as 4Q8a)"
         "The trace מות תמ֯[ות supports the doubling only in part. The end of the finite verb is supplied." "No independent evidence here for the entire temporal clause.",
       witness "Old Greek (Wevers, Göttingen Genesis)" "Compare βρώσει φάγῃ and plural θανάτῳ ἀποθανεῖσθε." "Original Vaticanus (B) is lost from Gen 1:1 through 46:27. Its later supplement cannot attest the early Greek here."]
      "Garden narrative and direct command"
      "God addresses the human placed in the garden, before the narration of the woman's formation.",

    anchor "SRC.OT.GEN.3.1-24" "Genesis" "3:1-24"
      "Question, concealment, clothing and guarded access" .hebrew
      "וְהַנָּחָשׁ הָיָה עָרוּם … אַף כִּי־אָמַר אֱלֹהִים … לֹא־מוֹת תְּמֻתוּן … וַתִּפָּקַחְנָה עֵינֵי שְׁנֵיהֶם וַיֵּדְעוּ כִּי עֵירֻמִּם הֵם … וַיִּתְחַבֵּא … אַיֶּכָּה … וָאֹכֵל … כָּתְנוֹת עוֹר … לַעֲבֹד אֶת־הָאֲדָמָה … לִשְׁמֹר אֶת־דֶּרֶךְ עֵץ הַחַיִּים"
      "wəhannāḥāš hāyâ ʿārûm … ʾap kî ʾāmar ʾĕlōhîm … lōʾ môt təmutûn … wattippāqaḥnâ ʿênê šənêhem wayyēdəʿû kî ʿêrummim hēm … wayyitḥabbēʾ … ʾayyekkâ … wāʾōkēl … kotnôt ʿôr … laʿăbōd ʾet-hāʾădāmâ … lišmōr ʾet-derek ʿēṣ haḥayyîm"
      [lexical "עָרוּם" "ʿārûm" "Singular adjective in 3:1 plays on nakedness in 2:25 (עֲרוּמִּים) and 3:7 (עֵירֻמִּם)." ["shrewd", "crafty"],
       lexical "לֹא־מוֹת תְּמֻתוּן" "lōʾ môt təmutûn" "Negated infinitive absolute construction with second masculine plural verb" ["you will surely not die"],
       lexical "וָאֹכֵל" "wāʾōkēl" "First singular narrative form concluding both replies in vv. 12-13" ["and I ate"],
       lexical "כָּתְנוֹת עוֹר" "kotnôt ʿôr" "Plural construct followed by a material noun in v. 21" ["garments of skin"]]
      [witness "MT / SP" "MT and SP both read אף כי without the initial ה of 4Q10. Both humans hide in vv. 7-10. God clothes them in v. 21."
         "The work of 2:15 divides in vv. 23-24. The human works (עָבַד) the ground and the cherubim and the turning sword guard (שָׁמַר) the way.",
       witness "Qumran-Digital, 4Q10 frg. 5 lines 1-3" "Line 2 reads האף֯[ כי אמר אלהים לא]. Initial ה survives, final ף is uncertain and the words in brackets are supplied." "Independent evidence for the letter, with the interpretation of the question still open.",
       witness "1Q1 frg. 2 lines 1-5, Gen 3:11-14" "Line 2 retains אשר נתתה ע֯מדי. Both occurrences of ואכל in vv. 12-13 fall in restorations." "The fragment witnesses part of the replies.",
       witness "4Q2 frg. 4 and frg. 1 ii" "Eibert Tigchelaar proposes a material join identifying text of 3:22-24 (doi:10.5281/zenodo.5590071)." "Distinguish the proposed placement from a complete extant ending.",
       witness "Old Greek (Göttingen Genesis)" "At 3:7 διηνοίχθησαν οἱ ὀφθαλμοὶ τῶν δύο καὶ ἔγνωσαν ὅτι γυμνοὶ ἦσαν. Compare Luke 24:31." "The original leaves of B are missing here."]
      "Garden dialogue, judgments and expulsion"
      "The serpent addresses the woman. God questions the humans and later restricts access to the tree of life.",

    anchor "SRC.OT.GEN.3.1-19" "Genesis" "3:1-19"
      "Judgment and return to dust" .hebrew
      "כִּי־עָפָר אַתָּה וְאֶל־עָפָר תָּשׁוּב"
      "kî-ʿāpār ʾattâ wəʾel-ʿāpār tāšûb"
      [lexical "עָפָר" "ʿāpār"
          "Masculine singular noun used twice. First it predicates dust of the addressee, then it \
           follows the directional preposition ʾel."
          ["dust", "loose earth"],
       lexical "שׁוּב" "šûb"
          "Qal imperfect, second masculine singular. The man addressed will return to the material from \
           which he was taken."
          ["return", "turn back"]]
      [mtWitness "Genesis 3:19"
          "The repeated noun links the man's identity to his destination. The preceding clause recalls \
           his being taken from the ground."
          "The repetition supports the link with Genesis 2:7 within the Hebrew narrative."]
      "Transgression narrative and judicial speech"
      "The serpent, woman and man speak before God addresses each in turn. The final dust saying \
       addresses the man who will till the ground.",

    anchor "SRC.OT.EXOD.3.14" "Exodus" "3:14"
      "The name given to Moses" .hebrew
      "אֶהְיֶה אֲשֶׁר אֶהְיֶה"
      "ʾehyeh ʾăšer ʾehyeh"
      [lexical "הָיָה" "hāyâ"
          "Qal imperfect, first common singular, repeated on both sides of the relative particle. \
           Context bears on its present or future force."
          ["be", "become", "be present"],
       lexical "אֲשֶׁר" "ʾăšer"
          "Indeclinable relative particle connecting two identical verbal forms. Its English rendering \
           depends on the construal of the entire saying."
          ["who", "what", "that which"]]
      [mtWitness "Exodus 3:14"
          "The first-person form also occurs in the promise of accompaniment in Exodus 3:12 and stands \
           alone as the sender's designation in Exodus 3:14."
          "The verbal repetition is explicit. Selecting an English tense requires interpretation.",
       witness "LXX, Exodus 3:14"
          "The translator uses egō eimi ho ōn, then ho ōn as the sender's designation. The articular \
           participle gives the name a different grammatical shape."
          "The Greek witnesses an early construal of the Hebrew verb."]
      "Call narrative and divine self-identification"
      "God answers Moses at the bush and gives him words to carry to the Israelites who will ask the \
       sender's name.",

    anchor "SRC.OT.DEUT.6.4-5" "Deuteronomy" "6:4-5"
      "Israel hears and loves YHWH" .hebrew
      "יְהוָה אֱלֹהֵינוּ יְהוָה אֶחָד"
      "YHWH ʾĕlōhênû YHWH ʾeḥād"
      [lexical "אֱלֹהִים" "ʾĕlōhîm"
          "Morphologically plural noun with a first common plural suffix in ʾĕlōhênû. Here it \
           identifies Israel's God."
          ["God", "gods"],
       lexical "אֶחָד" "ʾeḥād"
          "Masculine singular numeral in a verbless declaration. Its predicative or exclusivizing force \
           affects English punctuation."
          ["one", "single", "one alone"]]
      [mtWitness "Deuteronomy 6:4"
          "Two occurrences of the divine name frame our God. The command to love follows the \
           proclamation in Deuteronomy 6:5."
          "The written order is clear. The verbless syntax allows more than one clause division."]
      "Covenant exhortation and confession"
      "Moses calls all Israel to hear. Singular forms address Israel collectively and require \
       allegiance with heart, life and strength.",

    anchor "SRC.OT.PS.19.1-4" "Psalm" "19:1-4"
      "The heavens recount divine glory" .hebrew
      "הַשָּׁמַיִם מְסַפְּרִים כְּבוֹד־אֵל"
      "haššāmayim məsappərîm kəbôd-ʾēl"
      [lexical "סָפַר" "sāpar"
          "Piel active participle, masculine plural, with the heavens as subject. It depicts their \
           continuing activity as narration."
          ["recount", "relate", "declare"],
       lexical "כָּבוֹד" "kābôd"
          "Singular noun in construct with ʾēl. The glory belongs to God and supplies the content of \
           the heavens' telling."
          ["glory", "honor", "splendor"]]
      [mtWitness "Psalm 19:2"
          "The heading occupies Psalm 19:1 in MT, so English Psalm 19:1-4 corresponds to MT Psalm \
           19:2-5. The last of these has qawwām, their line."
          "The opening declaration is clear. The image for its reach in MT Psalm 19:5 needs separate \
           attention.",
       witness "LXX, Psalm 18:5"
          "The Greek uses phthongos, sound, where MT Psalm 19:5 has qawwām. Both clauses describe \
           something extending across the earth."
          "The different nouns affect how the heavens' communication is pictured."]
      "Creation hymn"
      "The singer invites worshippers to attend to the sky. The poem describes its reach across the \
       inhabited world.",

    anchor "SRC.OT.PS.33.6-9" "Psalm" "33:6-9"
      "The heavens made by a word" .hebrew
      "בִּדְבַר יְהוָה שָׁמַיִם נַעֲשׂוּ"
      "bidbar YHWH šāmayim naʿăśû"
      [lexical "דָּבָר" "dābār"
          "Masculine singular construct after instrumental bə. The divine name specifies whose word \
           effects the making."
          ["word", "utterance", "decree"],
       lexical "עָשָׂה" "ʿāśâ"
          "Niphal perfect, third common plural, with the heavens as subject. The passive form presents \
           them as the result of divine speech."
          ["make", "fashion", "be made in the Niphal"]]
      [mtWitness "Psalm 33:6"
          "Word in the first poetic line corresponds to breath of his mouth in the next. Psalm 33:9 \
           repeats the pattern of command and result."
          "The parallel lines identify the effective speaker and the created host."]
      "Hymn of praise with a summons to reverence"
      "The opening addresses the righteous. Psalm 33:8 widens the summons to the entire earth and its \
       inhabitants.",

    anchor "SRC.OT.PS.104.24-30" "Psalm" "104:24-30"
      "Breath and the renewal of creatures" .hebrew
      "תְּשַׁלַּח רוּחֲךָ יִבָּרֵאוּן"
      "təšallaḥ rûḥăkā yibbārēʾûn"
      [lexical "רוּחַ" "rûaḥ"
          "Singular noun with a second masculine singular suffix. Your breath or spirit answers the \
           withdrawal of the creatures' breath in Psalm 104:29."
          ["breath", "wind", "spirit"],
       lexical "בָּרָא" "bārāʾ"
          "Niphal imperfect, third masculine plural, with final nûn. The creatures receive life when \
           the addressee sends his breath."
          ["create", "be created in the Niphal"]]
      [mtWitness "Psalm 104:30"
          "Psalm 104:29-30 places withdrawing breath and sending breath in adjacent lines. Return to \
           dust is followed by renewal of the ground."
          "The plural verbs keep the fate of the creatures in view across the two verses."]
      "Creation hymn of providence"
      "The singer addresses YHWH about animals on land and at sea, including creatures beyond the reach \
       of human provision.",

    anchor "SRC.OT.PROV.8.22-31" "Proverbs" "8:22-31"
      "Wisdom speaks of her beginning" .hebrew
      "יְהוָה קָנָנִי רֵאשִׁית דַּרְכּוֹ"
      "YHWH qānānî rēʾšît darkô"
      [lexical "קָנָה" "qānâ"
          "Qal perfect, third masculine singular, with a first common singular object. Wisdom speaks as \
           the object of YHWH's act."
          ["acquire", "possess", "bring forth"],
       lexical "רֵאשִׁית" "rēʾšît"
          "Feminine singular construct governing his way. The phrase locates Wisdom in relation to the \
           beginning of the divine works."
          ["beginning", "first part", "first in order"]]
      [mtWitness "Proverbs 8:22"
          "The acquisition verb opens the speech about origins. Birth imagery follows in Proverbs \
           8:24-25, and Wisdom places herself beside God in Proverbs 8:30."
          "The verb and sequence are given. The mode of Wisdom's existence is an interpretive question.",
       witness "LXX, Proverbs 8:22"
          "Greek ektisen me explicitly expresses creation. It became important in Greek disputes over \
           the relation of Wisdom to the Son."
          "The Greek verb narrows the semantic choices available in the Hebrew."]
      "Instructional wisdom poetry with personification"
      "Woman Wisdom addresses human learners in her own voice. She invites them to hear her account of \
       the ordering of the world.",

    anchor "SRC.OT.ISA.40.25-28" "Isaiah" "40:25-28"
      "The Creator's unsearchable understanding" .hebrew
      "אֵין חֵקֶר לִתְבוּנָתוֹ"
      "ʾên ḥēqer litbûnātô"
      [lexical "חֵקֶר" "ḥēqer"
          "Masculine singular noun governed by the negative existential ʾên. The figure concerns the \
           reach of inquiry."
          ["investigation", "searching out", "extent discoverable"],
       lexical "תְּבוּנָה" "təbûnâ"
          "Feminine singular noun with lə and a third masculine singular suffix. The understanding in \
           question is the Creator's."
          ["understanding", "discernment", "insight"]]
      [mtWitness "Isaiah 40:28"
          "The closing clause follows the description of the Creator of the ends of the earth, who \
           neither tires nor grows faint."
          "The negative existential qualifies the possibility of searching out his understanding."]
      "Prophetic consolation through disputation"
      "The prophet addresses Jacob and Israel, who fear their cause has escaped divine notice, and asks \
       them to look at the starry host.",

    anchor "SRC.OT.ISA.44.6" "Isaiah" "44:6"
      "The first and the last" .hebrew
      "אֲנִי רִאשׁוֹן וַאֲנִי אַחֲרוֹן"
      "ʾănî riʾšôn waʾănî ʾaḥărôn"
      [lexical "רִאשׁוֹן" "riʾšôn"
          "Masculine singular ordinal adjective used predicatively after the first-person pronoun."
          ["first", "former", "earliest"],
       lexical "אַחֲרוֹן" "ʾaḥărôn"
          "Masculine singular adjective in the matching second clause. Together the two predicates span \
           the sequence from first to last."
          ["last", "latter", "following"]]
      [mtWitness "Isaiah 44:6"
          "The pronoun I occurs before each ordinal. A further clause denies the existence of a god \
           besides the speaker."
          "The pair of predicates and the following denial belong to a single divine speech."]
      "Prophetic self-declaration in a dispute over other gods"
      "YHWH speaks as Israel's king and redeemer. Israel hears the challenge to any rival capable of \
       announcing what is to come.",

    anchor "SRC.OT.ISA.45.5-7" "Isaiah" "45:5-7"
      "Peace and adversity in the Cyrus oracle" .hebrew
      "עֹשֶׂה שָׁלוֹם וּבוֹרֵא רָע"
      "ʿōśeh šālôm ûbôrēʾ rāʿ"
      [lexical "שָׁלוֹם" "šālôm"
          "Masculine singular noun functioning as the object of the active participle meaning make. Its \
           paired opposite is rāʿ."
          ["peace", "well-being", "wholeness"],
       lexical "רַע" "raʿ"
          "Adjective used substantivally as the object of create. The verse has the pausal form rāʿ and \
           places it opposite well-being."
          ["harm", "calamity", "moral evil"]]
      [mtWitness "Isaiah 45:7"
          "Light and darkness form the first pair. Peace and rāʿ form the second. The speaker gathers \
           both pairs under his own action."
          "The opposition to peace is explicit. The semantic reach of rāʿ in this setting is disputed."]
      "Royal commission within a prophetic salvation oracle"
      "YHWH addresses Cyrus. Peoples from sunrise to sunset are to know the speaker through the rise of \
       this foreign ruler.",

    anchor "SRC.OT.JER.10.10-12" "Jeremiah" "10:10-12"
      "The living king and the Maker of earth" .hebrew
      "עֹשֵׂה אֶרֶץ בְּכֹחוֹ"
      "ʿōśēh ʾereṣ bəkōḥô"
      [lexical "עָשָׂה" "ʿāśâ"
          "Qal active participle, masculine singular construct, governing earth. It is the first of a \
           series describing the Creator's activity."
          ["make", "fashion", "produce"],
       lexical "כֹּחַ" "kōaḥ"
          "Masculine singular noun with instrumental bə and a third masculine singular suffix. Power is \
           followed by wisdom and understanding."
          ["power", "strength", "capacity"]]
      [mtWitness "Jeremiah 10:12"
          "The excerpt comes from Hebrew Jeremiah 10:12. An Aramaic saying in Jeremiah 10:11 intervenes \
           between the living king confession and this hymn."
          "MT preserves both the confession and the making of the earth.",
       witness "4QJer^b (4Q71) and LXX, Jeremiah 10"
          "The Greek has a shorter sequence lacking the counterpart of MT Jeremiah 10:10. The \
           reconstruction of fragmentary 4Q71 in DJD XV supports that shorter sequence."
          "The wording about the living king is specific to the longer form here. The creator hymn also \
           appears in Greek."]
      "Prophetic polemic against idols with a creator hymn"
      "The house of Israel is warned about the practices of the nations. The argument turns on who made \
       the earth that the nations inhabit.",

    -- Justice, testimony and the protection of persons
    anchor "SRC.OT.EXOD.22.21-24" "Exodus" "22:21-24"
      "The cry of those without a protector" .hebrew
      "כָּל־אַלְמָנָה וְיָתוֹם לֹא תְעַנּוּן"
      "kol-ʾalmānâ wəyātôm lōʾ təʿannûn"
      [lexical "אַלְמָנָה" "ʾalmānâ"
          "Feminine singular noun. The distributive kol extends the prohibition to every widow in the \
           community."
          ["widow", "woman bereft of her spouse"],
       lexical "יָתוֹם" "yātôm"
          "Masculine singular noun coordinated with widow. The pair names people exposed to affliction \
           through loss of a household protector."
          ["orphan", "fatherless child"],
       lexical "עָנָה" "ʿānâ"
          "Piel imperfect, second masculine plural, with final nûn under a prohibition. This is the \
           verb of affliction."
          ["afflict", "mistreat", "humiliate"]]
      [mtWitness "Exodus 22:21"
          "English Exodus 22:21-24 corresponds to MT Exodus 22:20-23. The command about widows and \
           orphans follows the command concerning the resident alien."
          "The passage moves from the prohibition to the victim's cry and YHWH's promise to hear."]
      "Covenant law with a divine warning"
      "Israel is accountable for its treatment of resident aliens, widows and orphans. The law recalls \
       Israel's own life as aliens in Egypt.",

    anchor "SRC.OT.LEV.19.15-18" "Leviticus" "19:15-18"
      "Just judgment and love of neighbor" .hebrew
      "בְּצֶדֶק תִּשְׁפֹּט עֲמִיתֶךָ"
      "bəṣedeq tišpōṭ ʿămîtekā"
      [lexical "צֶדֶק" "ṣedeq"
          "Masculine singular noun with bə, specifying the manner in which the addressee is to judge a \
           fellow member."
          ["justice", "rightness", "equity"],
       lexical "שָׁפַט" "šāpaṭ"
          "Qal imperfect, second masculine singular with directive force. The fellow member is its \
           object."
          ["judge", "decide a dispute", "secure justice for"],
       lexical "עָמִית" "ʿāmît"
          "Masculine singular noun with a second masculine singular suffix. It places judge and \
           neighbor within the same community."
          ["fellow member", "associate", "neighbor"]]
      [mtWitness "Leviticus 19:15"
          "The preceding lines prohibit favoring either the poor or the powerful in judgment. The \
           neighboring commands concern blood, reproof, vengeance and love."
          "The judicial instruction stands within a connected series of obligations to another person."]
      "Holiness instruction on communal and judicial conduct"
      "The congregation of Israel hears rules for dealing with fellow members, including a neighbor \
       whose life is at stake.",

    anchor "SRC.OT.DEUT.19.15-21" "Deuteronomy" "19:15-21"
      "Establishing a charge and testing a witness" .hebrew
      "עַל־פִּי שְׁנֵי עֵדִים אוֹ עַל־פִּי שְׁלֹשָׁה־עֵדִים יָקוּם דָּבָר"
      "ʿal-pî šənê ʿēdîm ʾô ʿal-pî šəlōšâ-ʿēdîm yāqûm dābār"
      [lexical "עֵד" "ʿēd"
          "Masculine noun occurring in the plural after both numerals. The idiom at the mouth of refers \
           to the testimony the witnesses give."
          ["witness", "one who gives evidence"],
       lexical "קוּם" "qûm"
          "Qal imperfect, third masculine singular. Its subject is the matter or charge that can stand \
           on adequate testimony."
          ["stand", "be established", "hold good"],
       lexical "דָּבָר" "dābār"
          "Masculine singular noun, the postverbal subject of yāqûm. The dispute and its judicial \
           investigation narrow its sense here."
          ["matter", "case", "word"]]
      [mtWitness "Deuteronomy 19:15"
          "Two or three witnesses establish a matter. Deuteronomy 19:16-19 then places a disputed \
           accusation before priests and judges and calls for diligent inquiry."
          "The evidentiary threshold and the examination of a malicious witness belong to judicial \
           proceedings."]
      "Judicial instruction on testimony and false accusation"
      "Israel's witnesses, disputants, priests and judges appear in a hearing that can end in a \
       punitive verdict.",

    anchor "SRC.OT.DEUT.24.16" "Deuteronomy" "24:16"
      "Liability for one's own offense" .hebrew
      "אִיש בְּחֶטְאוֹ יוּמָתוּ"
      "ʾîš bəḥeṭʾô yûmātû"
      [lexical "חֵטְא" "ḥēṭʾ"
          "Masculine singular noun with bə and a third masculine singular suffix. Each person's own \
           offense supplies the ground of liability."
          ["sin", "offense", "fault"],
       lexical "מוּת" "mût"
          "Hophal imperfect, third masculine plural, in the final clause. The causative passive \
           concerns being put to death by others."
          ["die", "be put to death in the Hophal"]]
      [mtWitness "Deuteronomy 24:16"
          "Two prohibitions reverse the order of fathers and sons. A distributive ʾîš closes the verse \
           alongside the plural verb of execution."
          "Both directions of family substitution are expressly barred in this sanction.",
       witness "4Q34 / 1Q5"
          "These Hebrew fragments preserve parts of the statute."
          "Their evidence for 24:16 is fragmentary.",
       witness "2 Kings 14:6 / 2 Chronicles 25:4"
          "Both accounts apply the statute when Amaziah spares the offenders' children. In 2 Kings \
           14:6, כִּי אִם introduces the final clause and its last verb is singular (qere יוּמָת, \
           ketiv ימות). In 2 Chronicles 25:4, כִּי introduces the clause and יָמוּתוּ is Qal plural."
          "The statute ends with Hophal plural יוּמָתוּ. The two accounts vary its wording."]
      "Covenant law limiting capital punishment"
      "The law addresses those exercising penal authority in Israel. For comparison, Hammurabi §§116, \
       210 and 230 prescribe execution of a child for another person's act. Middle Assyrian Laws A §55 \
       exposes the assailant's wife to sexual retaliation.",

    anchor "SRC.OT.PS.82.1-8" "Psalm" "82:1-8"
      "Rescue in the assembly of judgment" .hebrew
      "פַּלְּטוּ־דַל וְאֶבְיוֹן"
      "palləṭû-dal wəʾebyôn"
      [lexical "פָּלַט" "pālaṭ"
          "Piel imperative, second masculine plural. The command assigns rescue to the plural \
           defendants in the assembly."
          ["bring to safety", "deliver", "rescue"],
       lexical "אֶבְיוֹן" "ʾebyôn"
          "Masculine singular noun coordinated with the weak person. It identifies someone exposed to \
           another's power by need."
          ["needy person", "poor person"]]
      [mtWitness "Psalm 82:4"
          "The plural commands in Psalm 82:3-4 follow the charge of partiality in Psalm 82:2. The \
           judgment in Psalm 82:6-7 returns to the defendants' status."
          "The obligation to protect is explicit across competing identifications of the defendants."]
      "Divine council scene and judicial psalm"
      "God addresses the assembly's judges about weak, fatherless and needy people. The singer finally \
       asks God to judge the whole earth.",

    anchor "SRC.OT.ISA.1.16-17" "Isaiah" "1:16-17"
      "Public advocacy for widow and orphan" .hebrew
      "שִׁפְטוּ יָתוֹם רִיבוּ אַלְמָנָה"
      "šipṭû yātôm rîbû ʾalmānâ"
      [lexical "שָׁפַט" "šāpaṭ"
          "Qal imperative, second masculine plural. With the orphan as object it calls on the hearers \
           to secure a judgment on the child's behalf."
          ["judge", "give a just decision", "vindicate"],
       lexical "רִיב" "rîb"
          "Qal imperative, second masculine plural. A widow is the object of this charge to take up a \
           legal cause."
          ["plead a case", "contend", "conduct a dispute"]]
      [mtWitness "Isaiah 1:17"
          "The closing pair of plural imperatives names an orphan and a widow separately. It follows \
           the demand to seek justice."
          "The two figures and the required judicial actions are explicit even where the preceding \
           imperative about oppression is debated."]
      "Prophetic indictment followed by imperatives of reform"
      "Judah and Jerusalem, including the rulers and worshippers addressed in Isaiah 1:10-15, must \
       change what they do for people without advocates.",

    anchor "SRC.OT.ISA.58.6-10" "Isaiah" "58:6-10"
      "The fast that frees and feeds" .hebrew
      "וְשַׁלַּח רְצוּצִים חָפְשִׁים"
      "wəšallaḥ rəṣûṣîm ḥopšîm"
      [lexical "שָׁלַח" "šālaḥ"
          "Piel infinitive absolute with a conjunction and directive force. In this construction the \
           human objects are to be sent away free."
          ["send away", "release", "let go"],
       lexical "רָצַץ" "rāṣaṣ"
          "Qal passive participle, masculine plural, used substantivally. It describes the people whose \
           release belongs to the chosen fast."
          ["crush", "oppress", "break"]]
      [mtWitness "Isaiah 58:6"
          "The release of the oppressed stands among commands to undo bonds and break a yoke. Isaiah \
           58:7 names food, shelter and clothing."
          "The immediate examples give the fasting imagery concrete social referents."]
      "Prophetic dispute over fasting"
      "The house of Jacob seeks divine notice through fasting while its workers suffer. The prophet \
       addresses those who control food, shelter and labor.",

    anchor "SRC.OT.AMOS.5.21-24" "Amos" "5:21-24"
      "Justice like flowing water" .hebrew
      "וְיִגַּל כַּמַּיִם מִשְׁפָּט וּצְדָקָה כְּנַחַל אֵיתָן"
      "wəyiggal kammayim mišpāṭ ûṣədāqâ kənaḥal ʾêtān"
      [lexical "מִשְׁפָּט" "mišpāṭ"
          "Masculine singular noun functioning as the subject of the water image. The surrounding \
           dispute concerns public life and worship."
          ["justice", "right judgment", "legal decision"],
       lexical "צְדָקָה" "ṣədāqâ"
          "Feminine singular noun at the head of the parallel line. A perennial watercourse pictures \
           its continuity."
          ["righteousness", "just conduct", "right order"]]
      [mtWitness "Amos 5:24"
          "The water and stream images follow first-person divine refusals of assemblies, offerings and \
           songs."
          "The poetic parallel makes justice and righteousness the two corresponding subjects."]
      "Prophetic rejection of cultic offerings"
      "YHWH addresses the worshipping community of Israel, whose public festivals and music coexist \
       with the injustice denounced in Amos 5:10-12.",

    anchor "SRC.OT.MIC.6.8" "Micah" "6:8"
      "Doing justice and loving loyalty" .hebrew
      "עֲשׂוֹת מִשְׁפָּט וְאַהֲבַת חֶסֶד"
      "ʿăśôt mišpāṭ wəʾahăbat ḥesed"
      [lexical "מִשְׁפָּט" "mišpāṭ"
          "Masculine singular noun governed by the Qal infinitive construct of do. The phrase makes \
           justice a practice required of the hearer."
          ["justice", "right judgment", "what is due"],
       lexical "חֶסֶד" "ḥesed"
          "Masculine singular noun following the construct form ʾahăbat. Loyal kindness is presented as \
           something to love."
          ["loyalty", "steadfast kindness", "mercy"]]
      [mtWitness "Micah 6:8"
          "Doing justice and loving ḥesed precede the phrase about walking with one's God. The answer \
           follows a speaker's escalating proposals for offerings."
          "The first two requirements are explicit regardless of how the manner of walking is rendered."]
      "Prophetic covenant dispute in question and answer"
      "The response addresses a human being in the singular within YHWH's case with Israel. It answers \
       the worshipper asking what to bring.",

    anchor "SRC.OT.EZEK.18.4-20" "Ezekiel" "18:4-20"
      "Accountability across three generations" .hebrew
      "הַנֶּפֶשׁ הַחֹטֵאת הִיא תָמוּת"
      "hannepeš haḥōṭēʾt hîʾ tāmût"
      [lexical "נֶפֶשׁ" "nepeš"
          "Definite singular noun resumed by a feminine singular pronoun. Here it designates the \
           individual whose conduct is under review."
          ["person", "life", "living being"],
       lexical "חָטָא" "ḥāṭāʾ"
          "Qal active participle, feminine singular with the article. It identifies the person who \
           commits the offense."
          ["sin", "incur guilt", "do wrong"]]
      [mtWitness "Ezekiel 18:4"
          "Ezekiel 18:20 repeats this sentence after the examples of a father, his violent son and a \
           grandson who declines to imitate that son."
          "The repetition brackets the cases and assigns the consequence by the actor's own conduct."]
      "Prophetic disputation illustrated by family cases"
      "The house of Israel disputes an intergenerational proverb. The prophet addresses people \
       evaluating their own responsibility under judgment.",

    anchor "SRC.OT.MAL.3.5" "Malachi" "3:5"
      "A swift witness against exploitation" .hebrew
      "וְהָיִיתִי עֵד מְמַהֵר"
      "wəhāyîtî ʿēd məmahēr"
      [lexical "עֵד" "ʿēd"
          "Masculine singular predicate of the divine first-person speaker. The witness names conduct \
           that brings the accused before judgment."
          ["witness", "testifier"],
       lexical "מָהַר" "māhar"
          "Piel active participle, masculine singular, modifying witness. It describes the swiftness of \
           the speaker's testimony."
          ["hasten", "act promptly"]]
      [mtWitness "Malachi 3:5"
          "The list after the witness formula includes false swearing, withheld wages, harm to widows \
           and orphans, and turning aside the resident alien."
          "The verse identifies particular acts and vulnerable parties in the hearing."]
      "Prophetic announcement of judicial visitation"
      "YHWH responds to those who question divine justice and names the community members whose fraud \
       or oppression will be brought to light.",

    -- Suffering, animal life, hiddenness and lament
    anchor "SRC.OT.JOB.38.1-42.6" "Job" "38:1-42:6"
      "Rain where no human lives" .hebrew
      "לְהַמְטִיר עַל־אֶרֶץ לֹא־אִישׁ מִדְבָּר לֹא־אָדָם בּוֹ"
      "ləhamṭîr ʿal-ʾereṣ lōʾ-ʾîš midbār lōʾ-ʾādām bô"
      [lexical "מָטַר" "māṭar"
          "Hiphil infinitive construct with lə, expressing the purpose of directing the storm. The \
           place receiving rain lacks human inhabitants."
          ["rain", "cause rain to fall in the Hiphil"],
       lexical "מִדְבָּר" "midbār"
          "Masculine singular noun in apposition to the land without anyone in it. Job 38:27 describes \
           the grass that rain brings up there."
          ["wilderness", "steppe", "uncultivated land"]]
      [mtWitness "Job 38:26"
          "The questions about rain lead to questions about prey, birth and wild creatures. At the \
           close, the first verb of Job 42:6 has no expressed object."
          "The speeches depict a world beyond Job's observation. How to supply the object of his final \
           response remains disputed.",
       witness "LXX, Job 42:6"
          "The Greek supplies a reflexive object in Job's response and has him reckon himself dust and \
           ashes."
          "This is early evidence for a self-abasing reading of the difficult ending."]
      "Poetic divine speeches from the whirlwind and Job's response"
      "YHWH questions Job after Job's demand for a hearing. The creatures and uninhabited places in the \
       speech widen its horizon beyond Job's case.",

    anchor "SRC.OT.PS.22.1-2" "Psalm" "22:1-2"
      "The unanswered cry to my God" .hebrew
      "אֵלִי אֵלִי לָמָה עֲזַבְתָּנִי"
      "ʾēlî ʾēlî lāmâ ʿăzabtānî"
      [lexical "אֵל" "ʾēl"
          "Masculine singular noun bearing a first common singular suffix, repeated in direct address. \
           The cry retains a personal relation."
          ["God", "deity"],
       lexical "עָזַב" "ʿāzab"
          "Qal perfect, second masculine singular, with a first common singular object. The lamenter \
           asks the addressee why he has left the speaker."
          ["leave", "forsake", "abandon"]]
      [mtWitness "Psalm 22:2"
          "The heading is MT Psalm 22:1. English Psalm 22:1-2 corresponds to MT Psalm 22:2-3, where the \
           repeated address leads into calling by day and by night."
          "The cry and the report of unanswered prayer precede the psalm's later movement toward \
           praise."]
      "Individual lament"
      "A sufferer addresses God directly in the hearing of those who pray the psalm. These opening \
       lines give voice to the sufferer's present experience.",

    anchor "SRC.OT.PS.44.23-26" "Psalm" "44:23-26"
      "A people asks why the divine face is hidden" .hebrew
      "לָמָּה־פָנֶיךָ תַסְתִּיר"
      "lāmmâ-pāneykā tastîr"
      [lexical "פָּנִים" "pānîm"
          "Plural-form noun with a second masculine singular suffix. God's face is the direct object of \
           hide and stands for his attention or favor."
          ["face", "presence", "countenance"],
       lexical "סָתַר" "sātar"
          "Hiphil imperfect, second masculine singular. The congregation asks why the addressee \
           conceals his face."
          ["hide", "conceal", "withdraw from sight"]]
      [mtWitness "Psalm 44:25"
          "English Psalm 44:23-26 corresponds to MT Psalm 44:24-27. Appeals to wake and rise surround \
           the question about the hidden face."
          "Plural forms for our affliction and our oppression identify a communal complaint."]
      "Communal lament after defeat"
      "Israel speaks in the first person plural after reporting defeat and dispersal. The community \
       asks God to help on account of his loyal love.",

    anchor "SRC.OT.PS.88.1-18" "Psalm" "88:1-18"
      "A prayer ending in darkness" .hebrew
      "מְיֻדָּעַי מַחְשָׁךְ"
      "məyuddāʿay maḥšāk"
      [lexical "יָדַע" "yādaʿ"
          "Pual participle used as a noun, masculine plural with a first common singular suffix. It \
           denotes the people known to the speaker."
          ["know", "be known in the Pual", "acquaintance as a participle"],
       lexical "מַחְשָׁךְ" "maḥšāk"
          "Masculine singular noun and the final word of the psalm. The terse relation between \
           acquaintances and darkness is open to more than one translation."
          ["darkness", "dark place"]]
      [mtWitness "Psalm 88:19"
          "English Psalm 88:1-18 corresponds to MT Psalm 88:2-19. The final words follow the statement \
           that friend and companion have been put far away."
          "Darkness closes the MT poem. The precise syntax of the two nouns remains compressed."]
      "Individual lament approaching death"
      "An isolated sufferer keeps addressing the God of salvation. The prayer gives a community words \
       for a person who receives no relieving answer within the poem.",

    anchor "SRC.OT.ECCL.3.18-21" "Ecclesiastes" "3:18-21"
      "One breath for human and beast" .hebrew
      "כְּמוֹת זֶה כֵּן מוֹת זֶה וְרוּחַ אֶחָד לַכֹּל"
      "kəmôt zeh kēn môt zeh wərûaḥ ʾeḥād lakkōl"
      [lexical "מָוֶת" "māwet"
          "Masculine singular noun in the construct form môt before each demonstrative. The matched \
           expressions set the two deaths side by side."
          ["death", "dying"],
       lexical "רוּחַ" "rûaḥ"
          "Singular noun qualified here by the masculine numeral one. The question in Ecclesiastes 3:21 \
           takes up its trajectory after death."
          ["breath", "wind", "spirit"]]
      [mtWitness "Ecclesiastes 3:19"
          "Human and animal death are paired in Ecclesiastes 3:19. Their return to dust precedes the \
           question introduced by who knows in Ecclesiastes 3:21."
          "Shared mortality is asserted directly. The rhetoric of the later question bears on any \
           further inference."]
      "Qoheleth's observational wisdom and rhetorical question"
      "The sage addresses observers of human life under the sun and includes animals in the same \
       inquiry about death and knowledge.",

    anchor "SRC.OT.ISA.45.15" "Isaiah" "45:15"
      "Israel's Savior as a God who hides" .hebrew
      "אָכֵן אַתָּה אֵל מִסְתַּתֵּר אֱלֹהֵי יִשְׂרָאֵל מוֹשִׁיעַ"
      "ʾākēn ʾattâ ʾēl mistattēr ʾĕlōhê yiśrāʾēl môšîaʿ"
      [lexical "סָתַר" "sātar"
          "Hithpael participle, masculine singular. Its reflexive or middle force describes the God \
           addressed as concealing himself."
          ["hide oneself", "remain concealed"],
       lexical "יָשַׁע" "yāšaʿ"
          "Hiphil active participle, masculine singular, used as a title for the same addressee."
          ["save", "deliver", "savior as a participle"]]
      [mtWitness "Isaiah 45:15"
          "The Hebrew places a participle of self-concealment alongside the title Savior. The address \
           follows the nations' acknowledgment in Isaiah 45:14."
          "Both predicates belong to the same God in MT.",
       witness "LXX, Isaiah 45:15"
          "The Greek speaker acknowledges previous ignorance of God, then addresses Israel's Savior. \
           This puts the lack of recognition on the speakers' side."
          "The Greek and Hebrew give different grammatical accounts of hiddenness."]
      "Confession within a prophetic oracle about the nations"
      "The voice addresses the God of Israel. Its placement beside the nations' speech in Isaiah 45:14 \
       leaves the identity of the speaker open.",

    anchor "SRC.OT.ISA.53.3-12" "Isaiah" "53:3-12"
      "The suffering servant and what he sees" .hebrew
      "מֵעֲמַל נַפְשׁוֹ יִרְאֶה יִשְׂבָּע"
      "mēʿămal napšô yirʾeh yiśbāʿ"
      [lexical "רָאָה" "rāʾâ"
          "Qal imperfect, third masculine singular. MT leaves the object of seeing unexpressed here. A \
           Qumran reading names light."
          ["see", "perceive", "experience"],
       lexical "שָׂבַע" "śābaʿ"
          "Qal imperfect, third masculine singular, immediately after the verb see in MT. It describes \
           the servant reaching satisfaction."
          ["be sated", "be satisfied", "have one's fill"]]
      [mtWitness "Isaiah 53:11"
          "The verb see is followed directly by be satisfied. Earlier clauses describe rejection, \
           wounding and burial, and the closing lines describe bearing the wrongs of many."
          "The shorter MT wording leaves open what the servant sees.",
       witness "1QIsa^a, Isaiah 53:11 (DJD XXXII)"
          "The Great Isaiah Scroll reads אור, light, after the verb see and joins the following verb \
           with waw."
          "The scroll supplies an explicit object for the servant's seeing. The identity of the servant \
           remains an interpretive question."]
      "Poetic servant oracle with a collective confession"
      "A group speaks of its own failings and of the servant in the third person. Divine speech calls \
       him my servant and describes his relation to the many.",

    -- Covenant, resurrection and judgment
    anchor "SRC.OT.GEN.12.1-3" "Genesis" "12:1-3"
      "Abram and the families of the ground" .hebrew
      "וְנִבְרְכוּ בְךָ כֹּל מִשְׁפְּחֹת הָאֲדָמָה"
      "wənibrəkû bəkā kōl mišpəḥōt hāʾădāmâ"
      [lexical "בָּרַךְ" "bārak"
          "Niphal perfect, third common plural, with conjunctive waw in a promise. The stem permits \
           discussion of passive and middle senses."
          ["be blessed", "invoke blessing for oneself"],
       lexical "מִשְׁפָּחָה" "mišpāḥâ"
          "Feminine plural construct after all, governing the ground. The phrase extends the horizon of \
           Abram's call to other kin groups."
          ["family", "clan", "kin group"]]
      [mtWitness "Genesis 12:3"
          "Abram is the singular addressee. The families become the plural subject of the final Niphal, \
           with Abram marked by the preposition bə."
          "The extent of the beneficiaries is clear. The voice of the blessing verb affects Abram's \
           precise role.",
       witness "LXX, Genesis 12:3"
          "A future passive of eneulogeō presents the families as recipients of blessing in Abram."
          "The Greek supports the passive construal of the result promised in Hebrew."]
      "Ancestral call narrative and divine promise"
      "YHWH calls Abram to leave land and kin. The promise concerns Abram's descendants and extends to \
       all the families of the earth.",

    anchor "SRC.OT.ISA.25.6-9" "Isaiah" "25:6-9"
      "Death swallowed at the feast" .hebrew
      "בִּלַּע הַמָּוֶת לָנֶצַח"
      "billaʿ hammāwet lāneṣaḥ"
      [lexical "בָּלַע" "bālaʿ"
          "Piel perfect, third masculine singular. The divine host of the feast supplies the natural \
           subject in the usual Hebrew reading."
          ["swallow", "engulf", "consume"],
       lexical "נֶצַח" "neṣaḥ"
          "Masculine singular noun with lə, functioning as an adverb of duration. It qualifies the \
           swallowing of death."
          ["perpetuity", "enduring time", "forever in this phrase"]]
      [mtWitness "Isaiah 25:8"
          "The divine host acts against the covering over the peoples, then death is swallowed and \
           tears are wiped away. The feast in Isaiah 25:6 is for all peoples."
          "MT supports reading death as the object of swallowing.",
       witness "LXX, Isaiah 25:8"
          "The Greek makes death the one who swallows after prevailing. God then removes tears."
          "The grammatical role of death differs materially between the Greek and the usual reading of \
           MT."]
      "Prophetic banquet vision and song of deliverance"
      "All peoples are envisaged at YHWH's mountain. A waiting community acclaims the God who saves and \
       removes disgrace.",

    anchor "SRC.OT.ISA.26.19" "Isaiah" "26:19"
      "A summons to dwellers in dust" .hebrew
      "הָקִיצוּ וְרַנְּנוּ שֹׁכְנֵי עָפָר"
      "hāqîṣû wərannənû šōkənê ʿāpār"
      [lexical "רָנַן" "rānan"
          "Piel imperative, second masculine plural, coordinated with the summons to wake. The \
           dust-dwellers receive both commands."
          ["shout for joy", "sing out"],
       lexical "שָׁכַן" "šākan"
          "Qal active participle, masculine plural construct. The following noun dust identifies the \
           dwellers' location."
          ["dwell", "inhabit", "settle"]]
      [mtWitness "Isaiah 26:19"
          "The plural commands follow words for the dead living and bodies rising. The summons \
           explicitly addresses those who dwell in the dust."
          "MT addresses the dust-dwellers directly even though the form of the preceding noun for \
           corpse is disputed.",
       witness "1QIsa^a, Isaiah 26:19 (Burrows, plate XXI)"
          "The scroll reads יקיצו, they will wake, where MT has the imperative הָקִיצוּ, wake up. \
           Daniel 12:2 uses the same third-person verb as the scroll."
          "Both witnesses picture awakening. The scroll states what the dwellers in dust will do."]
      "Prophetic song of deliverance with resurrection imagery"
      "The voice turns to the dead as dwellers in dust within a song associated with Judah. Its \
       imperatives summon them to joyful life.",

    anchor "SRC.OT.ISA.65.17-25" "Isaiah" "65:17-25"
      "New heavens and a habitable Jerusalem" .hebrew
      "בוֹרֵא שָׁמַיִם חֲדָשִׁים וָאָרֶץ חֲדָשָׁה"
      "bôrēʾ šāmayim ḥădāšîm wāʾāreṣ ḥădāšâ"
      [lexical "בָּרָא" "bārāʾ"
          "Qal active participle, masculine singular, after the first-person presentative hinnənî. YHWH \
           announces his own creative action."
          ["create", "bring into being"],
       lexical "חָדָשׁ" "ḥādāš"
          "Adjective appearing first in the masculine plural with heavens, then in the feminine \
           singular with earth."
          ["new", "fresh"]]
      [mtWitness "Isaiah 65:17"
          "The repeated adjective modifies both heavens and earth. Isaiah 65:20-25 describes longevity, \
           houses, vineyards, offspring and animals on the holy mountain."
          "The promised order includes long life and peace among creatures. Death is still mentioned in \
           Isaiah 65:20."]
      "Prophetic vision of new creation and restored city"
      "YHWH addresses those who will rejoice with Jerusalem. Builders, planters, children and animals \
       populate the world described.",

    anchor "SRC.OT.EZEK.37.1-14" "Ezekiel" "37:1-14"
      "Breath for the valley of dry bones" .hebrew
      "וְנָתַתִּי רוּחִי בָכֶם וִחְיִיתֶם"
      "wənātattî rûḥî bākem wiḥyîtem"
      [lexical "רוּחַ" "rûaḥ"
          "Singular noun with a first common singular suffix. After wind and breath in the vision, the \
           divine speaker calls it my spirit."
          ["wind", "breath", "spirit"],
       lexical "חָיָה" "ḥāyâ"
          "Qal perfect with waw, second masculine plural, carrying forward the promise after the giving \
           of the spirit."
          ["live", "come to life", "revive"]]
      [mtWitness "Ezekiel 37:14"
          "Ezekiel 37:11 identifies the bones as the whole house of Israel. Opening graves, giving the \
           spirit and placing the people on their land interpret the vision."
          "The text gives an explicit collective referent for the bones and a destination for the \
           revived people."]
      "Prophetic sign vision with an interpretation"
      "YHWH addresses Ezekiel and directs him to speak to the bones and the breath. The explanation \
       addresses an Israel that calls its hope lost.",

    anchor "SRC.OT.DAN.7.13-14" "Daniel" "7:13-14"
      "One like a human before the Ancient of Days" .aramaic
      "עִם־עֲנָנֵי שְׁמַיָּא כְּבַר אֱנָשׁ"
      "ʿim-ʿănānê šəmayyāʾ kəbar ʾĕnāš"
      [lexical "בַּר" "bar"
          "Biblical Aramaic masculine singular construct after comparative kə. With ʾĕnāš it describes \
           the figure's human likeness."
          ["son", "member of a class in a construct expression"],
       lexical "אֱנָשׁ" "ʾĕnāš"
          "Biblical Aramaic masculine singular noun in the absolute state, completing bar ʾĕnāš. The \
           expression identifies the figure by comparison."
          ["human being", "mortal", "humankind"],
       lexical "פְּלַח" "pəlaḥ"
          "Peal imperfect, third masculine plural in Daniel 7:14. All peoples are the subject, and an \
           indirect object marks the figure they serve."
          ["serve", "pay reverence", "render worship"]]
      [mtWitness "Daniel 7:13"
          "The Aramaic uses ʿim for coming with the clouds. Daniel 7:14 then says dominion is given to \
           the figure and describes the service of all peoples."
          "The comparison, the gift and the service are explicit. How these relate the figure to God \
           and the holy ones is disputed.",
       witness "Old Greek and Theodotion, Daniel 7:13"
          "The Old Greek pictures movement upon the clouds, while Theodotion uses with the clouds, \
           closer to Aramaic ʿim."
          "The preposition changes the picture of the arrival. Both Greek forms retain the comparison \
           to a human being."]
      "Aramaic apocalyptic throne vision"
      "Daniel reports what he saw by night. The court grants dominion after the beasts lose power, and \
       Daniel 7:18 interprets the kingdom for the holy ones.",

    anchor "SRC.OT.DAN.12.2-3" "Daniel" "12:2-3"
      "Awakening to life and contempt" .hebrew
      "יָקִיצוּ אֵלֶּה לְחַיֵּי עוֹלָם וְאֵלֶּה לַחֲרָפוֹת לְדִרְאוֹן עוֹלָם"
      "yāqîṣû ʾēlleh ləḥayyê ʿôlām wəʾēlleh laḥărāpôt lədirʾôn ʿôlām"
      [lexical "עוֹלָם" "ʿôlām"
          "Masculine singular noun twice used as the second member of a construct chain, first with \
           life and then with abhorrence."
          ["long duration", "perpetuity", "an age"],
       lexical "דֵּרָאוֹן" "dērāʾôn"
          "Masculine singular construct after lə in the form dirʾôn. Isaiah 66:24 uses the same rare \
           noun of the abhorrence evoked by corpses."
          ["abhorrence", "contempt", "aversion"],
       lexical "חֶרְפָּה" "ḥerpâ"
          "Feminine plural in laḥărāpôt, describing the reproaches in one outcome of awakening."
          ["reproach", "disgrace", "taunt"]]
      [mtWitness "Daniel 12:2"
          "The Hebrew repeats אֵלֶּה after the single verb for waking to distinguish two groups. The \
           life and contempt expressions both end in ʿôlām. Daniel 12:3 speaks of the wise shining."
          "The two outcomes and the repeated duration term are explicit. The experience of the \
           disgraced is left undescribed."]
      "Hebrew apocalyptic disclosure concerning the dead"
      "A heavenly messenger addresses Daniel about his people in a time of distress. The many who sleep \
       in the dust and the wise are in view.",

    anchor "SRC.OT.MAL.3.2-3" "Malachi" "3:2-3"
      "A refiner at work on the Levites" .hebrew
      "מְצָרֵף וּמְטַהֵר כֶּסֶף"
      "məṣārēp ûməṭahēr kesep"
      [lexical "צָרַף" "ṣārap"
          "Piel active participle, masculine singular, describing the figure at work on metal. The \
           following verbs apply the image to Levi."
          ["smelt", "refine", "test metal"],
       lexical "טָהֵר" "ṭāhēr"
          "Piel active participle, masculine singular, coordinated with the refiner. The same stem then \
           takes the sons of Levi as its object."
          ["cleanse", "purify", "make ritually clean"]]
      [mtWitness "Malachi 3:3"
          "Silver provides the material for the comparison. In Malachi 3:3 the sons of Levi are \
           purified so that they can present an offering in righteousness."
          "The people who undergo refining and the purpose of their restoration are both named."]
      "Prophetic announcement of a temple visitation"
      "The community asks who can endure the coming. The oracle singles out the Levites whose service \
       at the altar will be restored.",

    anchor "SRC.OT.MAL.4.1-3" "Malachi" "4:1-3"
      "The day that leaves neither root nor branch" .hebrew
      "לֹא־יַעֲזֹב לָהֶם שֹׁרֶשׁ וְעָנָף"
      "lōʾ-yaʿăzōb lāhem šōreš wəʿānāp"
      [lexical "שֹׁרֶשׁ" "šōreš"
          "Masculine singular noun paired with branch as an object of the negated verb leave. The root \
           represents what might let a plant grow back."
          ["root", "source of growth", "stock"],
       lexical "עָנָף" "ʿānāp"
          "Masculine singular noun joined to root by waw. The pair covers the plant below and above the \
           ground."
          ["branch", "bough"]]
      [mtWitness "Malachi 3:19"
          "English Malachi 4:1-3 corresponds to MT Malachi 3:19-21. The arrogant are pictured as \
           stubble, with root and branch gone, and the wicked become ashes underfoot."
          "The images of consumption here and of refining Levi in Malachi 3:2-3 have different stated \
           objects."]
      "Day-of-YHWH oracle of judgment and healing"
      "The oracle distinguishes arrogant evildoers from those who revere the divine name. The latter \
       are promised healing and vindication."
  ]

namespace InternalScriptureOT2
def reading (readingId sourceId label originalBasis formalParameterTag : String)
    (isContested : Bool) : ReadingOption :=
  { readingId, sourceId, label, originalBasis, formalParameterTag, isContested }

end InternalScriptureOT2
open InternalScriptureOT2

/-- Interpretive options keyed to the passages from which their arguments proceed. -/
def otScriptureReadings : List ReadingOption :=
  [
    -- Creation and divine identity
    reading "R.OT.GEN.1.1-3.EX_NIHILO" "SRC.OT.GEN.1.1-3"
      "Creation from nothing"
      "Reading בְּרֵאשִׁית as the start of an independent assertion makes heaven and earth the totality \
       God creates. This reading includes the deep of Genesis 1:2 within that totality and infers \
       creation without pre-existing matter."
      "creation.material_origin.ex_nihilo" (isContested := true),

    reading "R.OT.GEN.1.1-3.ORDERING" "SRC.OT.GEN.1.1-3"
      "Creation as ordering an already present deep"
      "On a temporal reading of בְּרֵאשִׁית, Genesis 1:2 describes conditions already obtaining when \
       God first commands light in Genesis 1:3. Darkness and water furnish the scene. Their ultimate \
       origin remains an open question on this syntax."
      "creation.material_origin.ordering_chaos" (isContested := true),

    reading "R.OT.GEN.1.26-28.SHARED_IMAGE" "SRC.OT.GEN.1.26-28"
      "The image belongs to humankind across sex and status"
      "The collective אָדָם of Genesis 1:26 becomes male and female in Genesis 1:27. God blesses them \
       together in Genesis 1:28. The image and commission therefore precede any differentiation of \
       social rank."
      "personhood.image.shared_human_vocation" (isContested := false),

    reading "R.OT.GEN.2.7.LIVING_BEING" "SRC.OT.GEN.2.7"
      "A human life depends on both formed dust and given breath"
      "The sequence ends with וַיְהִי and a predicate naming a living being. The act of breathing \
       brings the earth-formed human to life, and the same expression for living creature occurs in \
       Genesis 1:24."
      "personhood.embodiment.dust_and_breath" (isContested := false),

    reading "R.OT.GEN.3.1-19.RETURN_TO_DUST" "SRC.OT.GEN.3.1-19"
      "Disobedience changes work and culminates in a return to dust"
      "Eating what was forbidden leads into the speeches about toil and the ground. The paired \
       occurrences of עָפָר in Genesis 3:19 make material origin also the destination of the one who \
       tills it."
      "mortality.judgment.return_to_dust" (isContested := false),

    reading "R.OT.EXOD.3.14.ASEITY" "SRC.OT.EXOD.3.14"
      "The divine name as a disclosure of self-existence"
      "The two occurrences of אֶהְיֶה identify the speaker solely by reference to himself. Read with \
       the LXX participle ho ōn (the one who is), this phrasing supports a reading of independent \
       existence that depends on no other cause."
      "divine_identity.name.self_existence" (isContested := true),

    reading "R.OT.EXOD.3.14.PRESENCE" "SRC.OT.EXOD.3.14"
      "The divine name as a pledge of faithful presence"
      "The first-person אֶהְיֶה recalls the promise to be with Moses in Exodus 3:12. Repeating that \
       form in the naming scene makes God's identity recognizable in the coming rescue of the people."
      "divine_identity.name.covenant_presence" (isContested := true),

    reading "R.OT.DEUT.6.4-5.ALLEGIANCE" "SRC.OT.DEUT.6.4-5"
      "Hearing issues in wholehearted love"
      "The summons to hear addresses Israel as one hearer. Deuteronomy 6:5 then calls for love with \
       heart, life and might, giving practical content to the preceding confession."
      "covenant.allegiance.whole_person" (isContested := false),

    reading "R.OT.DEUT.6.4-5.UNITY" "SRC.OT.DEUT.6.4-5"
      "The confession affirms the oneness of YHWH"
      "Reading the final אֶחָד as the predicate of YHWH yields a declaration of divine oneness. The \
       repeated name and the singular predicate ground the demand for undivided love."
      "divine_identity.shema.unity" (isContested := true),

    reading "R.OT.DEUT.6.4-5.EXCLUSIVE_LOYALTY" "SRC.OT.DEUT.6.4-5"
      "The confession names YHWH alone as Israel's God"
      "A verbless reading takes our God as Israel's declaration of allegiance and אֶחָד as limiting \
       that allegiance to YHWH alone. The warning about following other gods in Deuteronomy 6:14 gives \
       the reading its covenant setting."
      "divine_identity.shema.exclusive_allegiance" (isContested := true),

    reading "R.OT.PS.19.1-4.COSMIC_WITNESS" "SRC.OT.PS.19.1-4"
      "The visible heavens testify across human boundaries"
      "The participle מְסַפְּרִים makes the heavens narrators of divine glory. The lines about speech \
       and the whole earth place that testimony within reach across the boundaries of ordinary human \
       utterance."
      "revelation.creation.public_witness" (isContested := false),

    reading "R.OT.PS.33.6-9.EFFECTIVE_WORD" "SRC.OT.PS.33.6-9"
      "Creation responds to effective divine speech"
      "The heavens are made by the word and their host by the breath of God's mouth. In Psalm 33:9 the \
       parallel verbs of speaking and commanding lead directly to being and standing firm."
      "creation.agency.effective_word" (isContested := false),

    reading "R.OT.PS.104.24-30.CREATURELY_DEPENDENCE" "SRC.OT.PS.104.24-30"
      "Living creatures depend on provision and renewed breath"
      "Creatures wait for food, lose breath and return to dust. The paired verbs of sending and \
       creating in Psalm 104:30 locate the renewal of life in God's continuing activity."
      "providence.life.continuing_dependence" (isContested := false),

    reading "R.OT.PROV.8.22-31.PERSONIFICATION" "SRC.OT.PROV.8.22-31"
      "Wisdom personifies an attribute of the Creator"
      "The woman already addressing learners in Proverbs 8:1-4 now speaks of acquisition, birth and \
       play. Her first-person history makes wisdom teachable through a character whose voice belongs to \
       the poem."
      "wisdom.identity.poetic_personification" (isContested := true),

    reading "R.OT.PROV.8.22-31.CREATED_WISDOM" "SRC.OT.PROV.8.22-31"
      "Wisdom comes into being before the other works"
      "Taking קָנָנִי in the sense of bringing forth and רֵאשִׁית in temporal sequence makes Wisdom the \
       first of the works. Greek ektisen and the birth language of Proverbs 8:24-25 strengthen this \
       reading."
      "wisdom.identity.first_created_work" (isContested := true),

    reading "R.OT.PROV.8.22-31.ETERNAL_LOGOS" "SRC.OT.PROV.8.22-31"
      "Wisdom as a type of the eternal divine Logos"
      "Wisdom is beside God before the ordered world appears and delights in his presence in Proverbs \
       8:30. A Christian reading takes divine possession of Wisdom and the Word's role in John 1:1-3 as \
       grounds for a type of the eternal Logos."
      "wisdom.identity.eternal_logos_typology" (isContested := true),

    reading "R.OT.ISA.40.25-28.INCOMPARABLE_CREATOR" "SRC.OT.ISA.40.25-28"
      "The Creator's understanding exceeds Israel's search"
      "Israel fears that its way is hidden in Isaiah 40:27. The response names the Creator who calls \
       out the stars, does not weary and has understanding beyond חֵקֶר, human searching."
      "divine_identity.creator.unsearchable_understanding" (isContested := false),

    reading "R.OT.ISA.44.6.SOLE_GOD" "SRC.OT.ISA.44.6"
      "The first and last denies any rival divine king"
      "The speaker calls himself Israel's king and redeemer, repeats I before first and last, and \
       closes by excluding any other god. Exclusive divine kingship is explicit in the combination."
      "divine_identity.sovereignty.no_rival" (isContested := false),

    reading "R.OT.ISA.45.5-7.CALAMITY" "SRC.OT.ISA.45.5-7"
      "The Creator governs calamity as well as well-being"
      "שָׁלוֹם supplies the local counterpart to רָע. In the address to Cyrus, the same speaker brings \
       flourishing and political disaster, placing both outcomes under one sovereign rule."
      "providence.evil.historical_calamity" (isContested := true),

    reading "R.OT.ISA.45.5-7.MORAL_CAUSATION" "SRC.OT.ISA.45.5-7"
      "The speaker directly causes moral evil on an unrestricted reading"
      "This reading treats light and darkness as an exhaustive pair, extends the sense of רָע to \
       wrongdoing and understands בּוֹרֵא as direct causation. Applying the oracle to a wrongdoer's \
       culpable act requires that wider scope."
      "providence.evil.direct_moral_authorship" (isContested := true),

    reading "R.OT.JER.10.10-12.LIVING_MAKER" "SRC.OT.JER.10.10-12"
      "The living king's power to make grounds the critique of idols"
      "MT calls YHWH living and then depicts the earth made by his power. The intervening Aramaic \
       saying in Jeremiah 10:11 tests the gods by the making of heaven and earth, the very work \
       affirmed in the hymn."
      "divine_identity.idols.creator_criterion" (isContested := false),

    -- Justice, testimony and the protection of persons
    reading "R.OT.EXOD.22.21-24.CRY_HEARD" "SRC.OT.EXOD.22.21-24"
      "A vulnerable person's cry calls the community to account"
      "The prohibition names the resident alien, widow and orphan. In MT Exodus 22:22 the sufferer's \
       emphatic cry is matched by God's emphatic hearing, giving force to the prohibition even where \
       the victim lacks a household defender."
      "justice.protection.hearing_the_vulnerable" (isContested := false),

    reading "R.OT.LEV.19.15-18.NEIGHBOR_DUTY" "SRC.OT.LEV.19.15-18"
      "Impartial judgment and defense of life belong to neighbor love"
      "The command to judge בְּצֶדֶק bars favoritism toward either party. The prohibition concerning a \
       neighbor's blood and the ban on vengeance precede the instruction to love the neighbor as \
       oneself."
      "justice.neighbor.impartiality_and_care" (isContested := false),

    reading "R.OT.DEUT.19.15-21.CORROBORATION" "SRC.OT.DEUT.19.15-21"
      "Independent corroboration as a floor for judicial conviction"
      "The single witness cannot establish the charge, and עַל־פִּי introduces two or three witnesses. \
       Diligent inquiry in Deuteronomy 19:18 tests what they say. Treating repeated reports from one \
       source as one line of evidence gives the independence requirement its rationale."
      "justice.evidence.independent_corroboration_for_conviction" (isContested := true),

    reading "R.OT.DEUT.19.15-21.EMERGENCY_VETO" "SRC.OT.DEUT.19.15-21"
      "Misapplication of the judicial threshold to emergency protection"
      "An expansive reading of דָּבָר as any matter makes two witnesses a prerequisite for taking even \
       temporary protective action. This transfers a rule for establishing a punishable charge to \
       immediate safety. Deuteronomy 19:17-19 locates the rule in a hearing before judges."
      "justice.evidence.disputed_veto_on_protection" (isContested := true),

    reading "R.OT.DEUT.19.15-21.INQUIRY" "SRC.OT.DEUT.19.15-21"
      "Investigating a disputed report precedes a verdict"
      "A hostile witness can appear in Deuteronomy 19:16. The judges must investigate thoroughly in \
       Deuteronomy 19:18, and a finding of false testimony precedes the penalty. The text thus \
       distinguishes hearing an allegation from establishing guilt."
      "justice.procedure.investigation_before_penalty" (isContested := false),

    reading "R.OT.DEUT.24.16.PERSONAL_LIABILITY" "SRC.OT.DEUT.24.16"
      "Kinship cannot transfer capital liability"
      "Each prohibition makes one generation the potential substitute for the other. The final \
       בְּחֶטְאוֹ ties execution to the offender's own act, supplying a limit on the court's power over \
       relatives."
      "justice.liability.no_kin_substitution" (isContested := false),

    reading "R.OT.PS.82.1-8.RESCUE" "SRC.OT.PS.82.1-8"
      "A judgment on rulers turns on their treatment of the powerless"
      "The commands in Psalm 82:3-4 progress from securing judgment for the weak to delivering them \
       from the hand of the wicked. A ruler's treatment of particular vulnerable people is the issue \
       before the assembly."
      "justice.authority.rescue_of_the_weak" (isContested := false),

    reading "R.OT.PS.82.1-8.HEAVENLY_COUNCIL" "SRC.OT.PS.82.1-8"
      "The defendants are members of a heavenly council"
      "The assembly of El, the designation gods, and the warning that they will die like humans in \
       Psalm 82:7 support a reading in which divine beings answer for the injustice under their rule."
      "justice.assembly.heavenly_council" (isContested := true),

    reading "R.OT.PS.82.1-8.HUMAN_JUDGES" "SRC.OT.PS.82.1-8"
      "The defendants represent human authorities exercising judgment"
      "The charges of partiality and the commands to uphold the poor and fatherless in Psalm 82:2-4 \
       belong to familiar judicial practice. This reading takes the exalted titles as language for \
       human rulers subject to a mortal sentence."
      "justice.assembly.human_rulers" (isContested := true),

    reading "R.OT.ISA.1.16-17.ADVOCACY" "SRC.OT.ISA.1.16-17"
      "Repentance requires active advocacy for those without standing"
      "Learning good and seeking justice issue in two imperatives with named objects. The hearer must \
       obtain justice for the fatherless and take up the widow's cause, giving public content to the \
       command to wash."
      "justice.repentance.advocacy" (isContested := false),

    reading "R.OT.ISA.58.6-10.MATERIAL_RELEASE" "SRC.OT.ISA.58.6-10"
      "The chosen fast requires release from oppression and material care"
      "The רְצוּצִים go free in Isaiah 58:6. Sharing bread, sheltering the poor and clothing the naked \
       in Isaiah 58:7 specify observable changes for those affected by the worshippers' conduct."
      "justice.worship.release_and_provision" (isContested := false),

    reading "R.OT.AMOS.5.21-24.PUBLIC_JUSTICE" "SRC.OT.AMOS.5.21-24"
      "Songs and offerings cannot compensate for public injustice"
      "The speaker rejects the community's cultic gifts and demands מִשְׁפָּט and צְדָקָה as flowing \
       water. The gate disputes in Amos 5:10-12 give that demand a public setting."
      "justice.worship.accountable_public_life" (isContested := false),

    reading "R.OT.MIC.6.8.REQUIRED_PRACTICE" "SRC.OT.MIC.6.8"
      "Justice, loyal kindness and walking with God answer the worshipper"
      "The question about extravagant offerings in Micah 6:6-7 receives a response in terms of doing, \
       loving and walking. The three expressions place enduring conduct at the center of what YHWH \
       seeks."
      "covenant.ethics.justice_kindness_humility" (isContested := false),

    reading "R.OT.EZEK.18.4-20.ACTOR_ACCOUNTABILITY" "SRC.OT.EZEK.18.4-20"
      "Each generation answers for its own conduct"
      "The refrain about the person who sins frames the three cases. The grandson sees and declines his \
       father's wrongdoing in Ezekiel 18:14-17, so family descent cannot settle the judgment assigned \
       to either person."
      "justice.liability.individual_conduct" (isContested := false),

    reading "R.OT.MAL.3.5.OPPRESSION_WITNESSED" "SRC.OT.MAL.3.5"
      "Economic and judicial exploitation come under divine testimony"
      "The speaker becomes an עֵד against those who defraud workers and turn aside the resident alien, \
       alongside other offenders. The witness formula places otherwise vulnerable parties' injuries \
       before the judge."
      "justice.witness.exploitation_of_dependents" (isContested := false),

    -- Suffering, animal life, hiddenness and lament
    reading "R.OT.JOB.38.1-42.6.EPISTEMIC_LIMIT" "SRC.OT.JOB.38.1-42.6"
      "The whirlwind questions limit what Job can know about God's reasons"
      "The questions about laying the earth's foundation and knowing when wild animals give birth \
       expose gaps in Job's knowledge. Job 42:3 acknowledges speaking about things beyond him. This \
       reading infers a limit on what a sufferer can judge about God's reasons for particular \
       suffering."
      "suffering.divine_speeches.epistemic_limit" (isContested := true),

    reading "R.OT.JOB.38.1-42.6.NONSELECTIVE_DESIGN" "SRC.OT.JOB.38.1-42.6"
      "The created order sustains life beyond human settlement and interest"
      "Rain greens country with no human inhabitant in Job 38:26-27, and the following questions attend \
       to hunting lions and hungry ravens. This reading treats those scenes as showing a wider created \
       order not centered solely on human welfare."
      "suffering.divine_speeches.nonselective_cosmic_order" (isContested := true),

    reading "R.OT.PS.22.1-2.UNANSWERED_ADDRESS" "SRC.OT.PS.22.1-2"
      "Unanswered prayer can still address God as my God"
      "The doubled אֵלִי persists in a question about abandonment. The following day and night cries \
       register lived silence while the speaker continues to appeal to the same addressee."
      "hiddenness.lament.unanswered_personal_prayer" (isContested := false),

    reading "R.OT.PS.44.23-26.COMMUNAL_PROTEST" "SRC.OT.PS.44.23-26"
      "Communal defeat can prompt protest even where fidelity is professed"
      "The pledge of fidelity in Psalm 44:17-18 precedes the closing questions about divine sleep and \
       the hidden face. The appeal to steadfast love in Psalm 44:26 gives the community grounds to \
       petition amid its defeat."
      "hiddenness.lament.communal_protest" (isContested := false),

    reading "R.OT.PS.88.1-18.UNRESOLVED_LAMENT" "SRC.OT.PS.88.1-18"
      "Lament can end without a reported change in the sufferer's condition"
      "The opening address invokes the God of salvation. At the end the sufferer still speaks of \
       separation from companions, and the final word is מַחְשָׁךְ. The form preserves the prayer of a \
       person whose isolation continues."
      "hiddenness.lament.unresolved_distress" (isContested := false),

    reading "R.OT.ECCL.3.18-21.COMMON_MORTALITY" "SRC.OT.ECCL.3.18-21"
      "Humans and animals share breath and the observable event of death"
      "Ecclesiastes 3:19 pairs one death with another and attributes one רוּחַ to all. After their \
       common return to dust, the question in Ecclesiastes 3:21 asks who knows the paths of their \
       spirits."
      "creaturely_life.human_animal.shared_mortality" (isContested := false),

    reading "R.OT.ISA.45.15.HIDDEN_SAVIOR" "SRC.OT.ISA.45.15"
      "Divine concealment and saving agency are confessed together"
      "The Hebrew voice places מִסְתַּתֵּר and מוֹשִׁיעַ in a single address to Israel's God. In the \
       setting of Cyrus and the nations, saving activity can therefore precede recognition of its \
       author."
      "hiddenness.providence.unrecognized_action" (isContested := false),

    reading "R.OT.ISA.53.3-12.BURDEN_BEARING" "SRC.OT.ISA.53.3-12"
      "The speakers connect their own welfare with the servant's suffering"
      "The shift between our offenses and his wounds in Isaiah 53:5 returns in Isaiah 53:11-12 as the \
       servant bears the wrongs of many. The speakers reappraise someone whom they had despised."
      "suffering.servant.representative_burden" (isContested := false),

    reading "R.OT.ISA.53.3-12.CORPORATE_SERVANT" "SRC.OT.ISA.53.3-12"
      "A personified Israel or faithful remnant suffers before other peoples"
      "Isaiah 49:3 explicitly calls Israel servant. Reading the singular sufferer against that \
       collective designation and the nations of Isaiah 52:15 lets a people or its faithful members \
       stand behind the poetic individual."
      "servant.identity.corporate_israel" (isContested := true),

    reading "R.OT.ISA.53.3-12.MESSIANIC_SERVANT" "SRC.OT.ISA.53.3-12"
      "An individual messianic servant bears the wrongs of others"
      "The speaker distinguishes the one called my servant from the many in Isaiah 53:11-12. An \
       individual reading follows his rejection, burial and vindication as one career. Christian \
       reception identifies that figure with Jesus in Acts 8:32-35."
      "servant.identity.individual_messianic" (isContested := true),

    -- Covenant, resurrection and judgment
    reading "R.OT.GEN.12.1-3.BLESSING_FAMILIES" "SRC.OT.GEN.12.1-3"
      "Abram's particular call has a horizon of blessing for other families"
      "The promise moves from you and your name to כֹּל מִשְׁפְּחֹת הָאֲדָמָה. Whether the families \
       receive blessing or invoke it by Abram's example, the call reaches beyond his own kin."
      "covenant.blessing.all_families" (isContested := false),

    reading "R.OT.ISA.25.6-9.DEATH_DEFEATED" "SRC.OT.ISA.25.6-9"
      "The Masoretic banquet vision promises an end to death"
      "In MT, the host who makes the feast and removes the covering also swallows death לָנֶצַח. The \
       wiping of tears gives human expression to the victory, and the peoples are guests at the same \
       feast."
      "hope.death.defeat_at_the_feast" (isContested := false),

    reading "R.OT.ISA.26.19.BODILY_RISING" "SRC.OT.ISA.26.19"
      "The address to dead bodies envisages bodily resurrection"
      "The dead live, corpses rise, and those who dwell in dust receive a direct summons to awaken. \
       Taking these expressions at their bodily sense makes renewed life for the dead the substance of \
       the promise."
      "resurrection.isaiah.bodily_rising" (isContested := true),

    reading "R.OT.ISA.26.19.PEOPLE_RESTORED" "SRC.OT.ISA.26.19"
      "The raising of dust-dwellers depicts the restoration of a people"
      "The speakers in Isaiah 26:17-18 compare their collective distress to unsuccessful labor. A \
       communal reading takes the imperatives to the dwellers in dust as a reversal of that national \
       helplessness."
      "resurrection.isaiah.communal_revival" (isContested := true),

    reading "R.OT.ISA.65.17-25.RENEWED_HABITATION" "SRC.OT.ISA.65.17-25"
      "New creation includes secure homes, fruitful work and peace among creatures"
      "The double adjective new opens onto the concrete goods of inhabiting what one builds and eating \
       what one plants. Isaiah 65:20 still speaks of death, and Isaiah 65:25 locates freedom from harm \
       on the holy mountain."
      "hope.new_creation.secure_creaturely_life" (isContested := false),

    reading "R.OT.EZEK.37.1-14.ISRAEL_RESTORED" "SRC.OT.EZEK.37.1-14"
      "The dry bones are explicitly interpreted as the house of Israel"
      "Ezekiel 37:11 supplies the divine interpretation of the bones. The later promise of my spirit \
       and settlement on your land answers the people's own description of their lost hope."
      "restoration.exile.corporate_return" (isContested := false),

    reading "R.OT.EZEK.37.1-14.RESURRECTION_TYPE" "SRC.OT.EZEK.37.1-14"
      "The embodied vision can also function as a type of personal resurrection"
      "Bones acquire sinews and flesh before breath animates them, and graves open in Ezekiel 37:12-13. \
       A typological reading carries this picture into an expectation for individual dead persons while \
       retaining Israel's return as its first referent."
      "restoration.exile.personal_resurrection_type" (isContested := true),

    reading "R.OT.DAN.7.13-14.HEAVENLY_PREROGATIVE" "SRC.OT.DAN.7.13-14"
      "The humanlike heavenly figure exercises divine prerogatives"
      "Coming with the clouds recalls imagery for the divine rider in Psalm 104:3. Daniel 7:14 directs \
       the service expressed by פְּלַח to the figure from every people. This reading takes the \
       universal service and imperishable rule as marks of divine prerogative."
      "dominion.humanlike_figure.divine_prerogative" (isContested := true),

    reading "R.OT.DAN.7.13-14.CORPORATE_HOLY_ONES" "SRC.OT.DAN.7.13-14"
      "The humanlike figure represents the holy ones as a people"
      "The beasts stand for kings or kingdoms in Daniel 7:17 and Daniel 7:23. The holy ones receive \
       the kingdom in Daniel 7:18. Daniel 7:27 gives it to the people of the holy ones of the Most \
       High, supporting a corporate reading of the humanlike figure."
      "dominion.humanlike_figure.corporate_representative" (isContested := true),

    reading "R.OT.DAN.7.13-14.COMMISSIONED_AGENT" "SRC.OT.DAN.7.13-14"
      "A commissioned human ruler receives authority from the heavenly court"
      "The figure comes before the Ancient of Days and is presented to him. The passive יְהִיב in \
       Daniel 7:14 makes dominion a gift. This reading understands the humanlike figure as a royal \
       agent authorized to rule on behalf of the giver."
      "dominion.humanlike_figure.commissioned_ruler" (isContested := true),

    reading "R.OT.DAN.12.2-3.AGE_LONG_REVERSAL" "SRC.OT.DAN.12.2-3"
      "Resurrection reverses earthly fortunes for the coming age"
      "The dust-sleepers awaken and the wise shine after the distress of Daniel 12:1. Reading עוֹלָם as \
       the horizon of the coming age gives both outcomes age-long weight and leaves any subsequent \
       reversal of disgrace an open question."
      "finality.resurrection.age_long_reversal" (isContested := true),

    reading "R.OT.DAN.12.2-3.PERMANENT_EXCLUSION" "SRC.OT.DAN.12.2-3"
      "The adverse verdict entails irrevocable exclusion from enduring life"
      "The same עוֹלָם qualifies life and contempt. On this reading the parallel makes both outcomes \
       enduring. Isaiah 66:24 illustrates how abhorrence can endure as a public judgment on the dead, \
       leaving personal sensation a separate question."
      "finality.resurrection.permanent_exclusion" (isContested := true),

    reading "R.OT.DAN.12.2-3.CONSCIOUS_TORMENT" "SRC.OT.DAN.12.2-3"
      "Awakening leads to endless conscious torment on an experiential reading"
      "Both groups awaken. If reproach names shame continuously experienced by the awakened, and עוֹלָם \
       makes that experience endless, contempt entails ongoing conscious punishment. This requires the \
       additional premise that the condemned continually feel the disgrace."
      "finality.resurrection.endless_conscious_torment" (isContested := true),

    reading "R.OT.MAL.3.2-3.LEVITES_REFINED" "SRC.OT.MAL.3.2-3"
      "Refining restores the Levites' capacity to offer rightly"
      "The refiner purifies the sons of Levi as one works gold and silver. The purpose becomes visible \
       when those same Levites present offerings in righteousness in Malachi 3:3."
      "judgment.fire.levitical_purification" (isContested := false),

    reading "R.OT.MAL.4.1-3.COMPLETE_CONSUMPTION" "SRC.OT.MAL.4.1-3"
      "The fire consumes the wicked completely"
      "Stubble burns, root and branch disappear in Malachi 4:1, and ashes remain in Malachi 4:3. Read \
       as an account of final personal destiny, the successive images support the cessation of the \
       wicked and their capacity to do harm."
      "finality.fire.complete_cessation" (isContested := true),

    reading "R.OT.MAL.4.1-3.PURIFYING_FIRE" "SRC.OT.MAL.4.1-3"
      "The fire ultimately removes wickedness while purifying its subjects"
      "Reading the burning day alongside the refiner in Malachi 3:2-3 treats the two fires as a pattern \
       of purification. Extending Levi's restoration to the evildoers requires a further inference \
       because Malachi 4:1-3 depicts their fate through stubble and ashes."
      "finality.fire.restorative_purification" (isContested := true)
  ]

section

set_option maxRecDepth 8192

theorem otScriptureSources_valid : sourceIdsValid otScriptureSources = true := by
  decide

theorem otScriptureReadings_valid : readingsValid otScriptureSources otScriptureReadings = true := by
  decide

theorem otScriptureSources_nonempty : 35 ≤ otScriptureSources.length := by
  decide

end

end DDF.Sources
