import DDF.Sources.Schema

/-!
# Expanded Old Testament Historical Sources and Readings

Primary Hebrew passages across all twelve Old Testament historical books
(Joshua, Judges, Ruth, 1 Samuel, 2 Samuel, 1 Kings, 2 Kings, 1 Chronicles,
2 Chronicles, Ezra, Nehemiah, and Esther), with lexical notes, textual
witnesses, and `ReadingOption` entries grounded in Hebrew wording and
immediate context.

Hebrew excerpts follow the Westminster Leningrad Codex (BHS / WLC 4.20),
retaining vowels and maqqef while omitting cantillation accents. An ellipsis
(`…`) marks a cut between clauses from the cited range. Latin transliterations
distinguish aleph (`ʾ`) and ayin (`ʿ`), mark sibilants (`š`, `ś`), note vowel
length, and render the Tetragrammaton as `YHWH`. Textual comparisons cite the
Masoretic Text (Codex Leningradensis B19a), the Septuagint (Old Greek / NETS),
and Qumran manuscripts (`4QJosh^a`, `4QJudg^a`, `2QRuth^a`, `4QSam^a`) where
relevant. Ezra 1, 3, and 10 are written in Hebrew (the Aramaic sections of
Ezra lie in Ezra 4:8-6:18 and 7:12-26).
-/

namespace DDF.Sources

namespace InternalScriptureExpOTHistory

def hebrewSource (id title bookName passage originalText transliteration : String)
    (keyTerms : List LexicalTerm) (witnesses : List TextualWitness)
    (genre addresseeScope : String) : SourceRecord :=
  { id, title
    payload := .scripture {
      testament := "Old Testament"
      bookName, passage
      language := .hebrew
      originalText, transliteration, keyTerms, witnesses, genre, addresseeScope } }

def mtWitness (excerptVerses note : String) : TextualWitness :=
  { editionOrManuscript := "Masoretic Text, Codex Leningradensis B19a (BHS base), WLC 4.20"
    variantNote := "Hebrew excerpts follow " ++ excerptVerses ++ ". " ++ note
    stability := "The quoted wording is attested in the Leningrad tradition." }

def reading (readingId sourceId label originalBasis formalParameterTag : String)
    (isContested : Bool) : ReadingOption :=
  { readingId, sourceId, label, originalBasis, formalParameterTag, isContested }

end InternalScriptureExpOTHistory
open InternalScriptureExpOTHistory

/-- Fifty primary Hebrew passages spanning all twelve Old Testament historical books,
with attested wording, lexical forms, textual witnesses, and immediate addressees. -/
def se2OTHistorySources : List SourceRecord :=
  [ -- =========================================================================
    -- I. Joshua (5 anchors)
    -- =========================================================================
    hebrewSource "SRC.SE2.JOSH.1.7-9" "Charge to Joshua to keep the scroll of Torah"
      "Joshua" "Joshua 1:7-9"
      "רַק חֲזַק וֶאֱמַץ מְאֹד לִשְׁמֹר לַעֲשׂוֹת כְּכָל־הַתּוֹרָה … לֹא־יָמוּשׁ סֵפֶר הַתּוֹרָה הַזֶּה מִפִּיךָ וְהָגִיתָ בּוֹ יוֹמָם וָלַיְלָה … כִּי עִמְּךָ יְהוָה אֱלֹהֶיךָ בְּכֹל אֲשֶׁר תֵּלֵךְ"
      "raq ḥăzaq weʾĕmaṣ məʾōd lišmōr laʿăśōt kəkol-hattōrāh … lōʾ-yāmūš sēper hattōrāh hazzeh mippīkā wəhāgītā bō yōmām wālaylāh … kī ʿimməkā YHWH ʾĕlōhēkā bəkōl ʾăšer tēlēk"
      [ ⟨"תּוֹרָה", "tōrāh", "Feminine singular noun with article, paired with sēper (scroll) in 1:8.",
          ["instruction", "law", "teaching"]⟩,
        ⟨"הָגָה", "hāgāh", "Qal weqatal second masculine singular in 1:8, denoting low vocalized recitation.",
          ["mutter", "recite aloud", "meditate"]⟩,
        ⟨"אָמַץ", "ʾāmaṣ", "Qal imperative masculine singular paired with ḥăzaq in 1:7 and 1:9.",
          ["be firm", "be resolute", "be strong"]⟩ ]
      [ mtWitness "Joshua 1:7, Joshua 1:8, Joshua 1:9"
          "The imperatives ḥăzaq and ʾĕmaṣ frame the command to observe the instruction, recite the scroll day and night, and rely on YHWH's presence.",
        ⟨"Septuagint (Old Greek, Codex Vaticanus), Joshua 1:7-8",
          "Codex Vaticanus lacks 'all the law' in 1:7, reading 'as Moses my servant commanded you', while preserving 'book of the law' in 1:8.",
          "Shorter Old Greek text in 1:7; 1:8-9 closely matches MT."⟩ ]
      "Commissioning speech at a leadership transition"
      "YHWH speaks to Joshua after Moses' death, commanding him to observe the scroll of Torah as he leads Israel into the land.",

    hebrewSource "SRC.SE2.JOSH.2.1-21" "Rahab hides the Israelite spies and negotiates an oath"
      "Joshua" "Joshua 2:1-21"
      "יָדַעְתִּי כִּי־נָתַן יְהוָה לָכֶם אֶת־הָאָרֶץ … כִּי יְהוָה אֱלֹהֵיכֶם הוּא אֱלֹהִים בַּשָּׁמַיִם מִמַּעַל וְעַל־הָאָרֶץ מִתָּחַת … כִּי־עָשִׂיתִי עִמָּכֶם חָסֶד וַעֲשִׂיתֶם גַּם־אַתֶּם עִם־בֵּית אָבִי חֶסֶד"
      "yādaʿtī kī-nātan YHWH lākem ʾet-hāʾāreṣ … kī YHWH ʾĕlōhēkem hūʾ ʾĕlōhīm baššāmayim mimmaʿal wəʿal-hāʾāreṣ mittāḥat … kī-ʿāśītī ʿimmākem ḥāsed waʿăśītem gam-ʾattem ʿim-bēt ʾābī ḥesed"
      [ ⟨"חֶסֶד", "ḥesed", "Masculine singular noun occurring twice in 2:12 (pausal ḥāsed, then ḥesed) for reciprocal loyalty.",
          ["kindness", "loyalty", "good faith"]⟩,
        ⟨"זֹנָה", "zōnāh", "Qal active participle feminine singular identifying Rahab in 2:1.",
          ["prostitute", "harlot"]⟩,
        ⟨"שָׁבַע", "šābaʿ", "Niphal imperative masculine plural in 2:12, calling for a binding oath by YHWH.",
          ["swear an oath", "bind oneself by oath"]⟩ ]
      [ mtWitness "Joshua 2:9, Joshua 2:11, Joshua 2:12"
          "Rahab's clause in 2:11 uses the same wording as Deuteronomy 4:39 regarding YHWH in heaven above and on earth beneath.",
        ⟨"Septuagint (Old Greek) and Targum Jonathan, Joshua 2:1-12",
          "Old Greek renders zōnāh as pornē, whereas Targum Jonathan renders it as pundəqītāʾ (innkeeper).",
          "The speech in 2:9-12 and the reciprocal oath stand across witnesses."⟩ ]
      "Reconnaissance narrative with speech and sworn pact"
      "Rahab of Jericho hides two Israelite spies from the king's messengers and speaks with the spies to secure an oath sparing her father's household.",

    hebrewSource "SRC.SE2.JOSH.5.13-15" "Joshua meets the commander of YHWH's army near Jericho"
      "Joshua" "Joshua 5:13-15"
      "הֲלָנוּ אַתָּה אִם־לְצָרֵינוּ׃ וַיֹּאמֶר לֹא כִּי אֲנִי שַׂר־צְבָא־יְהוָה עַתָּה בָאתִי … שַׁל־נַעַלְךָ מֵעַל רַגְלֶךָ כִּי הַמָּקוֹם אֲשֶׁר אַתָּה עֹמֵד עָלָיו קֹדֶשׁ הוּא"
      "hălānū ʾattāh ʾim-ləṣārēnū / wayyōʾmer lōʾ kī ʾănī śar-ṣəbāʾ-YHWH ʿattāh bāʾtī … šal-naʿalkā mēʿal raglekā kī hammāqōm ʾăšer ʾattāh ʿōmēd ʿālāw qōdeš hūʾ"
      [ ⟨"שַׂר", "śar", "Masculine singular construct before ṣəbāʾ-YHWH in 5:14.",
          ["commander", "captain", "chief officer"]⟩,
        ⟨"צָבָא", "ṣābāʾ", "Masculine singular construct denoting an armed host or heavenly company.",
          ["army", "host", "armed force"]⟩,
        ⟨"קֹדֶשׁ", "qōdeš", "Masculine singular predicate noun in 5:15, matching the wording of Exodus 3:5.",
          ["holiness", "holy ground", "set apart"]⟩ ]
      [ mtWitness "Joshua 5:13, Joshua 5:14, Joshua 5:15"
          "MT opens the figure's reply with lōʾ ('No') before kī, answering Joshua's either-or question; 5:15 uses singular sandal and foot.",
        ⟨"Septuagint (Old Greek), Joshua 5:14",
          "Old Greek omits the explicit negative particle lōʾ, moving straight into the title 'commander-in-chief of the Lord's power'.",
          "MT preserves the abrupt negative reply."⟩ ]
      "Encounter narrative before the siege of Jericho"
      "Joshua speaks to an armed figure standing near Jericho, who identifies himself as commander of YHWH's host and orders Joshua to remove his sandal.",

    hebrewSource "SRC.SE2.JOSH.6.17-25" "Jericho placed under the ban and Rahab's household spared"
      "Joshua" "Joshua 6:17-25"
      "וְהָיְתָה הָעִיר חֵרֶם הִיא וְכָל־אֲשֶׁר־בָּהּ לַיהוָה … וַיַּחֲרִימוּ אֶת־כָּל־אֲשֶׁר בָּעִיר מֵאִישׁ וְעַד־אִשָּׁה מִנַּעַר וְעַד־זָקֵן … וְאֶת־רָחָב הַזּוֹנָה וְאֶת־בֵּית אָבִיהָ וְאֶת־כָּל־אֲשֶׁר־לָהּ הֶחֱיָה יְהוֹשֻׁעַ"
      "wəhāyətāh hāʿīr ḥērem hīʾ wəkol-ʾăšer-bāh laYHWH … wayyaḥărīmū ʾet-kol-ʾăšer bāʿīr mēʾīš wəʿad-ʾiššāh minnaʿar wəʿad-zāqēn … wəʾet-rāḥāb hazzōnāh wəʾet-bēt ʾābīhā wəʾet-kol-ʾăšer-lāh heḥĕyāh yəhōšuaʿ"
      [ ⟨"חֵרֶם", "ḥērem", "Masculine singular noun designating persons or goods irrevocably devoted to YHWH, here by destruction or placement in the treasury.",
          ["devoted thing", "ban", "irrevocable devotion"]⟩,
        ⟨"חָרַם", "ḥāram", "Hiphil wayyiqtol third masculine plural (wayyaḥărīmū) in 6:21.",
          ["place under the ban", "devote to destruction", "destroy completely"]⟩,
        ⟨"חָיָה", "ḥāyāh", "Hiphil perfect third masculine singular (heḥĕyāh) in 6:25 regarding Rahab's household.",
          ["keep alive", "spare", "preserve"]⟩ ]
      [ mtWitness "Joshua 6:17, Joshua 6:21, Joshua 6:25"
          "The paired extremes 'from man to woman, from young to old' in 6:21 report total execution of the ban alongside the explicit sparing of Rahab's household in 6:25.",
        ⟨"Septuagint (Old Greek) and Qumran (4QJosh^a, 4QJosh^b), Joshua 6",
          "Old Greek translates ḥērem as anathema and is shorter in several repetitive battle phrases across Joshua 6, while retaining both the ban report and Rahab's sparing.",
          "The ḥērem terms and Rahab's preservation appear in all major witnesses."⟩ ]
      "City-capture narrative using ban terminology"
      "Joshua gives instructions to Israel regarding Jericho, devoting the city and its contents to YHWH while directing the spies to bring out Rahab and her kin.",

    hebrewSource "SRC.SE2.JOSH.22.10-34" "The altar by the Jordan and the sworn inquiry between tribes"
      "Joshua" "Joshua 22:10-34"
      "וַיִּקָּהֲלוּ כָּל־עֲדַת בְּנֵי־יִשְׂרָאֵל שִׁלֹה לַעֲלוֹת עֲלֵיהֶם לַצָּבָא … אֵל אֱלֹהִים יְהוָה אֵל אֱלֹהִים יְהוָה הוּא יֹדֵעַ … כִּי עֵד הוּא בֵּינֵינוּ וּבֵינֵיכֶם"
      "wayyiqqāhălū kol-ʿădat bənē-yiśrāʾēl šilōh laʿălōt ʿălēhem laṣṣābāʾ … ʾēl ʾĕlōhīm YHWH ʾēl ʾĕlōhīm YHWH hūʾ yōdēaʿ … kī ʿēd hūʾ bēnēnū ūbēnēkem"
      [ ⟨"מַעַל", "maʿal", "Masculine singular noun in 22:16 and 22:22 for suspected breach of faith.",
          ["trespass", "breach of faith", "unfaithfulness"]⟩,
        ⟨"מִזְבֵּחַ", "mizbēaḥ", "Masculine singular noun for the structure built near the Jordan.",
          ["altar", "memorial structure"]⟩,
        ⟨"עֵד", "ʿēd", "Masculine singular noun in 22:27, 22:28, and 22:34 stating the altar's non-sacrificial purpose.",
          ["witness", "testimony", "evidence"]⟩ ]
      [ mtWitness "Joshua 22:12, Joshua 22:22, Joshua 22:27"
          "The western tribes assemble at Shiloh for war yet first send Phinehas and ten tribal chiefs to question the builders; 22:22 opens the reply with a six-word divine invocation.",
        ⟨"Septuagint (Old Greek) and Syriac Peshitta, Joshua 22:34",
          "MT leaves no explicit proper name before 'for it is a witness', whereas several Hebrew manuscripts and the Peshitta supply the explicit name ʿēd (Witness).",
          "The delegation's inquiry and the eastern tribes' answer stand across witnesses."⟩ ]
      "Inter-tribal dispute and sworn hearing narrative"
      "Phinehas and ten chiefs from the western tribes confront Reuben, Gad, and half-Manasseh over a border altar, hear their sworn denial of sacrifice, and report back to Israel.",

    -- =========================================================================
    -- II. Judges (5 anchors)
    -- =========================================================================
    hebrewSource "SRC.SE2.JUDG.2.10-19" "A new generation, apostasy, and the raising of judges"
      "Judges" "Judges 2:10-19"
      "וַיָּקָם דּוֹר אַחֵר אַחֲרֵיהֶם אֲשֶׁר לֹא־יָדְעוּ אֶת־יְהוָה … וַיָּקֶם יְהוָה שֹׁפְטִים וַיּוֹשִׁיעוּם מִיַּד שֹׁסֵיהֶם … כִּי־יִנָּחֵם יְהוָה מִנַּאֲקָתָם מִפְּנֵי לֹחֲצֵיהֶם וְדֹחֲקֵיהֶם"
      "wayyāqom dōr ʾaḥēr ʾaḥărēhem ʾăšer lōʾ-yādəʿū ʾet-YHWH … wayyāqem YHWH šōpəṭīm wayyōšīʿūm miyyad šōsēhem … kī-yinnāḥēm YHWH minnaʾăqātām mippənē lōḥăṣēhem wədōḥăqēhem"
      [ ⟨"שֹׁפֵט", "šōpēṭ", "Qal active participle masculine plural (šōpəṭīm) in 2:16, designating deliverer-leaders raised by YHWH.",
          ["judge", "deliverer", "ruler"]⟩,
        ⟨"נָחַם", "nāḥam", "Niphal imperfect third masculine singular (yinnāḥēm) in 2:18 expressing divine pity.",
          ["be moved to pity", "relent", "feel compassion"]⟩,
        ⟨"נְאָקָה", "nəʾāqāh", "Feminine singular noun with third plural suffix in 2:18, matching Israel's groaning in Exodus 2:24.",
          ["groaning", "distressed cry"]⟩ ]
      [ mtWitness "Judges 2:10, Judges 2:16, Judges 2:18"
          "The summary traces a recurring sequence of turning to other gods, plunder, groaning, and deliverance, adding in 2:19 that after each judge's death the people acted more corruptly than their ancestors.",
        ⟨"Septuagint (Codices Alexandrinus and Vaticanus), Judges 2:10-19",
          "Judges circulates in two Greek text types (Codices Alexandrinus and Vaticanus), both preserving the recurring sequence of apostasy, oppression, groaning, and raising of judges.",
          "The sequence of stages is attested across both Greek traditions and MT."⟩ ]
      "Opening summary of the period of the judges"
      "The narrator addresses hearers of the book, summarizing how Israel's generations after Joshua turn from YHWH, suffer oppression, and are delivered by judges.",

    hebrewSource "SRC.SE2.JUDG.4.4-10" "Deborah judges Israel and summons Barak to battle"
      "Judges" "Judges 4:4-10"
      "וּדְבוֹרָה אִשָּׁה נְבִיאָה אֵשֶׁת לַפִּידוֹת הִיא שֹׁפְטָה אֶת־יִשְׂרָאֵל בָּעֵת הַהִיא … וַיַּעֲלוּ אֵלֶיהָ בְּנֵי יִשְׂרָאֵל לַמִּשְׁפָּט … כִּי בְיַד־אִשָּׁה יִמְכֹּר יְהוָה אֶת־סִיסְרָא"
      "ūdəbōrāh ʾiššāh nəbīʾāh ʾēšet lappīdōt hīʾ šōpəṭāh ʾet-yiśrāʾēl bāʿēt hahīʾ … wayyaʿălū ʾēlēhā bənē yiśrāʾēl lammišpāṭ … kī bəyad-ʾiššāh yimkōr YHWH ʾet-sīsərāʾ"
      [ ⟨"נְבִיאָה", "nəbīʾāh", "Feminine singular noun in apposition to ʾiššāh in 4:4.",
          ["prophetess", "female prophet"]⟩,
        ⟨"שָׁפַט", "šāpaṭ", "Qal active participle feminine singular (šōpəṭāh) with emphatic pronoun hīʾ in 4:4.",
          ["judge", "govern", "adjudicate"]⟩,
        ⟨"מִשְׁפָּט", "mišpāṭ", "Masculine singular noun with preposition lə- in 4:5 naming why Israelites come up to Deborah's palm.",
          ["judgment", "legal decision", "verdict"]⟩ ]
      [ mtWitness "Judges 4:4, Judges 4:5, Judges 4:9"
          "Deborah is depicted holding judicial sessions under her palm in Ephraim before the military summons; ʾēšet lappīdōt can mean 'wife of Lappidoth' or 'woman of torches'.",
        ⟨"Septuagint (Old Greek), Judges 4:4-9",
          "Old Greek confirms Deborah's titles and Barak's condition that she go with him to the muster.",
          "Narrative sequence and titles are attested across witnesses."⟩ ]
      "Deliverance narrative with prophetic summons"
      "Israelites bring disputes to Deborah in Ephraim; she summons Barak with YHWH's command to muster troops against Sisera and declares that YHWH will sell Sisera into a woman's hand.",

    hebrewSource "SRC.SE2.JUDG.6.11-24" "The messenger of YHWH summons Gideon at the winepress"
      "Judges" "Judges 6:11-24"
      "יְהוָה עִמְּךָ גִּבּוֹר הֶחָיִל׃ וַיֹּאמֶר אֵלָיו גִּדְעוֹן בִּי אֲדֹנִי וְיֵשׁ יְהוָה עִמָּנוּ וְלָמָּה מְצָאַתְנוּ כָּל־זֹאת … וַיִּקְרָא־לוֹ יְהוָה שָׁלוֹם"
      "YHWH ʿimməkā gibbōr heḥāyil / wayyōʾmer ʾēlāw gidʿōn bī ʾădōnī wəyēš YHWH ʿimmānū wəlāmmāh məṣāʾatnū kol-zōʾt … wayyiqrāʾ-lō YHWH šālōm"
      [ ⟨"חַיִל", "ḥayil", "Masculine singular noun with article (pausal heḥāyil) in the greeting to Gideon while he threshes wheat in a winepress.",
          ["valor", "strength", "ability"]⟩,
        ⟨"מַלְאָךְ", "malʾāk", "Masculine singular construct (malʾak YHWH) in 6:11-12, alternating with YHWH as direct speaker in 6:14 and 6:16.",
          ["messenger", "angel", "envoy"]⟩,
        ⟨"שָׁלוֹם", "šālōm", "Masculine singular noun in the altar name YHWH šālōm (6:24).",
          ["peace", "well-being", "safety"]⟩ ]
      [ mtWitness "Judges 6:12, Judges 6:13, Judges 6:24"
          "Gideon contrasts remembered exodus deeds with current Midianite raids (6:13), asks for a sign, brings a food offering, and builds an altar named YHWH šālōm.",
        ⟨"Qumran (4QJudg^a) and Septuagint, Judges 6:7-24",
          "4QJudg^a omits the unnamed prophet's speech in 6:7-10, moving directly from Israel's cry to the messenger appearing to Gideon, while LXX aligns with MT.",
          "The dialogue and altar naming match across MT and LXX."⟩ ]
      "Call narrative and altar-naming account"
      "The messenger of YHWH speaks to Gideon as he hides wheat from Midian; Gideon questions YHWH's presence, receives a commission and a consuming-fire sign, and hears an assurance of peace.",

    hebrewSource "SRC.SE2.JUDG.11.29-40" "Jephthah's vow and his daughter"
      "Judges" "Judges 11:29-40"
      "וַיִּדַּר יִפְתָּח נֶדֶר לַיהוָה … וְהָיָה הַיּוֹצֵא אֲשֶׁר יֵצֵא מִדַּלְתֵי בֵיתִי לִקְרָאתִי … וְהָיָה לַיהוָה וְהַעֲלִיתִהוּ עוֹלָה … וַיַּעַשׂ לָהּ אֶת־נִדְרוֹ אֲשֶׁר נָדָר"
      "wayyiddar yiptāḥ neder laYHWH … wəhāyāh hayyōṣēʾ ʾăšer yēṣēʾ middaltē bētī liqrāʾtī … wəhāyāh laYHWH wəhaʿălītihū ʿōlāh … wayyaʿaś lāh ʾet-nidrō ʾăšer nādār"
      [ ⟨"נֶדֶר", "neder", "Masculine singular noun for a conditional vow made before fighting Ammon.",
          ["vow", "conditional pledge"]⟩,
        ⟨"עוֹלָה", "ʿōlāh", "Feminine singular noun paired with Hiphil ʿālāh (wəhaʿălītihū) in 11:31.",
          ["burnt offering", "whole sacrifice"]⟩,
        ⟨"בְּתוּלִים", "bətūlīm", "Masculine plural abstract noun in 11:37-38 naming what the daughter weeps over on the mountains.",
          ["virginity", "unmarried youth"]⟩ ]
      [ mtWitness "Judges 11:30, Judges 11:31, Judges 11:39"
          "YHWH neither asks for the vow nor speaks after it; 11:39 states that Jephthah carried out upon her the vow he had made, followed by an annual four-day lament by Israelite women.",
        ⟨"Septuagint (Old Greek), Josephus (Ant. 5.7.10), and Pseudo-Philo (LAB 40), Judges 11:31-40",
          "Old Greek translates ʿōlāh as holokautōma (whole burnt offering); Josephus and Pseudo-Philo read a literal burnt offering and criticize the vow.",
          "The wording of the vow and its report of fulfillment match across ancient witnesses."⟩ ]
      "Battle-vow narrative and custom explanation"
      "Jephthah makes a conditional vow to YHWH before fighting Ammon, tells his returning daughter of the binding oath, grants her two months on the mountains, and carries out his vow.",

    hebrewSource "SRC.SE2.JUDG.19.22-30" "The assault on the Levite's concubine at Gibeah"
      "Judges" "Judges 19:22-30"
      "וַיַּחֲזֵק הָאִישׁ בְּפִילַגְשׁוֹ וַיֹּצֵא אֲלֵיהֶם הַחוּץ וַיֵּדְעוּ אוֹתָהּ וַיִּתְעַלְּלוּ־בָהּ כָּל־הַלַּיְלָה … וַיֹּאמֶר אֵלֶיהָ קוּמִי וְנֵלֵכָה וְאֵין עֹנֶה … לֹא־נִהְיְתָה וְלֹא־נִרְאֲתָה כָּזֹאת … שִׂימוּ־לָכֶם עָלֶיהָ עֻצוּ וְדַבֵּרוּ"
      "wayyaḥăzēq hāʾīš bəpīlagšō wayyōṣēʾ ʾălēhem haḥūṣ wayyēdəʿū ʾōtāh wayyitʿalləlū-bāh kol-hallaylāh … wayyōʾmer ʾēlēhā qūmī wənēlēkāh wəʾēn ʿōneh … lōʾ-nihyətāh wəlōʾ-nirʾătāh kāzōʾt … śīmū-lākem ʿālēhā ʿuṣū wədabbērū"
      [ ⟨"עָלַל", "ʿālal", "Hithpael wayyiqtol third masculine plural (wayyitʿalləlū) in 19:25.",
          ["abuse", "violate", "maltreat"]⟩,
        ⟨"נְבָלָה", "nəbālāh", "Feminine singular noun in 19:23-24 naming the threatened act.",
          ["outrage", "disgraceful act", "folly"]⟩,
        ⟨"פִּילֶגֶשׁ", "pīlegeš", "Feminine singular noun designating a secondary wife.",
          ["concubine", "secondary wife"]⟩ ]
      [ mtWitness "Judges 19:25, Judges 19:28, Judges 19:30"
          "MT shares vocabulary with Genesis 19 and leaves the exact moment of the woman's death unstated in 19:28 ('there was no answer') before her body is cut into twelve pieces in 19:29.",
        ⟨"Septuagint (Old Greek), Judges 19:2, 19:28",
          "Old Greek adds 'for she was dead' in 19:28, removing MT's silence on that point; in 19:2 Codex Alexandrinus reads 'she grew angry with him' where MT reads 'played the harlot'.",
          "The assault, the morning summons, and the call to deliberate in 19:30 appear in all witnesses."⟩ ]
      "Narrative of assault and tribal summons"
      "The Levite thrusts his concubine out to the men of Gibeah, finds her at the door in the morning, cuts up her body, and sends the pieces throughout Israel; all who see call Israel to consider, take counsel, and speak.",

    -- =========================================================================
    -- III. Ruth (3 anchors)
    -- =========================================================================
    hebrewSource "SRC.SE2.RUTH.2.1-16" "Boaz grants gleaning and protection to Ruth"
      "Ruth" "Ruth 2:1-16"
      "הֲלוֹא שָׁמַעַתְּ בִּתִּי אַל־תֵּלְכִי לִלְקֹט בְּשָׂדֶה אַחֵר … יְשַׁלֵּם יְהוָה פָּעֳלֵךְ וּתְהִי מַשְׂכֻּרְתֵּךְ שְׁלֵמָה מֵעִם יְהוָה אֱלֹהֵי יִשְׂרָאֵל אֲשֶׁר־בָּאת לַחֲסוֹת תַּחַת־כְּנָפָיו"
      "hălōʾ šāmaʿat bittī ʾal-tēləkī lilqōṭ bəśādeh ʾaḥēr … yəšallēm YHWH poʿŏlēk ūtəhī maśkurtēk šəlēmāh mēʿim YHWH ʾĕlōhē yiśrāʾēl ʾăšer-bāʾt laḥăsōt taḥat-kənāpāw"
      [ ⟨"לָקַט", "lāqaṭ", "Qal infinitive construct (lilqōṭ) in 2:8 for gathering leftover grain behind harvesters.",
          ["glean", "gather leftover grain"]⟩,
        ⟨"חָסָה", "ḥāsāh", "Qal infinitive construct (laḥăsōt) in 2:12.",
          ["take refuge", "seek shelter"]⟩,
        ⟨"כָּנָף", "kānāp", "Feminine dual/plural noun with suffix (kənāpāw) in 2:12, echoed in the singular in 3:9.",
          ["wing", "shelter", "garment edge"]⟩ ]
      [ mtWitness "Ruth 2:8, Ruth 2:12"
          "Boaz instructs his workers not to touch Ruth, lets her drink from their vessels, shares food with her, and orders harvesters to pull stalks from the bundles for her.",
        ⟨"Qumran (2QRuth^a) and Septuagint, Ruth 2:12-16",
          "2QRuth^a preserves portions of Ruth 2:13-23 agreeing closely with MT, and Old Greek renders the wings-of-refuge clause closely.",
          "Hebrew and Greek witnesses agree closely."⟩ ]
      "Harvest narrative and blessing dialogue"
      "Boaz speaks to Ruth in his barley field at Bethlehem, directing her to stay with his young women, invoking YHWH's blessing on her, and instructing his harvesters to protect and supply her.",

    hebrewSource "SRC.SE2.RUTH.3.8-13" "Ruth appeals to Boaz as kinsman-redeemer at the threshing floor"
      "Ruth" "Ruth 3:8-13"
      "וּפָרַשְׂתָּ כְנָפֶךָ עַל־אֲמָתְךָ כִּי גֹאֵל אָתָּה … בְּרוּכָה אַתְּ לַיהוָה בִּתִּי הֵיטַבְתְּ חַסְדֵּךְ הָאַחֲרוֹן מִן־הָרִאשׁוֹן … כִּי יוֹדֵעַ כָּל־שַׁעַר עַמִּי כִּי אֵשֶׁת חַיִל אָתְּ"
      "ūpāraśtā kənāpekā ʿal-ʾămātəkā kī gōʾēl ʾāttāh … bərūkāh ʾat laYHWH bittī hēṭabt ḥasdēk hāʾaḥărōn min-hāriʾšōn … kī yōdēaʿ kol-šaʿar ʿammī kī ʾēšet ḥayil ʾāt"
      [ ⟨"גֹּאֵל", "gōʾēl", "Qal active participle masculine singular functioning as a kinship-law noun in 3:9.",
          ["kinsman-redeemer", "next-of-kin restorer"]⟩,
        ⟨"כָּנָף", "kānāp", "Feminine singular noun with second masculine singular suffix (kənāpekā) in 3:9.",
          ["corner of garment", "wing", "covering"]⟩,
        ⟨"חַיִל", "ḥayil", "Masculine singular noun in the construct phrase ʾēšet ḥayil (3:11), matching the noun used of Boaz in 2:1.",
          ["worth", "strength", "standing"]⟩ ]
      [ mtWitness "Ruth 3:9, Ruth 3:10, Ruth 3:11"
          "MT preserves archaic second-feminine forms in Ketiv/Qere notes in Ruth 3; Boaz praises Ruth's ḥesed and states that a nearer kinsman has prior right to redeem.",
        ⟨"Septuagint (Old Greek), Ruth 3:9-13",
          "Old Greek renders gōʾēl with anchisteus (next-of-kin) and preserves Boaz's oath to settle the matter in the morning.",
          "The dialogue and oath are consistent across witnesses."⟩ ]
      "Nocturnal dialogue concerning kinship redemption"
      "At the threshing floor Ruth asks Boaz to spread his garment corner over her as kinsman-redeemer; Boaz blesses her, praises her reputation in the town gate, and swears to resolve the nearer kinsman's right at dawn.",

    hebrewSource "SRC.SE2.RUTH.4.1-17" "Boaz redeems Elimelech's land and marries Ruth at the gate"
      "Ruth" "Ruth 4:1-17"
      "עֵדִים אַתֶּם הַיּוֹם כִּי קָנִיתִי אֶת־כָּל־אֲשֶׁר לֶאֱלִימֶלֶךְ … וְגַם אֶת־רוּת הַמֹּאֲבִיָּה אֵשֶׁת מַחְלוֹן קָנִיתִי לִי לְאִשָּׁה לְהָקִים שֵׁם־הַמֵּת עַל־נַחֲלָתוֹ … בָּרוּךְ יְהוָה אֲשֶׁר לֹא הִשְׁבִּית לָךְ גֹּאֵל הַיּוֹם"
      "ʿēdīm ʾattem hayyōm kī qānītī ʾet-kol-ʾăšer leʾĕlīmelek … wəgam ʾet-rūt hammōʾăbiyyāh ʾēšet maḥlōn qānītī lī ləʾiššāh ləhāqīm šēm-hammēt ʿal-naḥălātō … bārūk YHWH ʾăšer lōʾ hišbīt lāk gōʾēl hayyōm"
      [ ⟨"גְּאֻלָּה", "gəʾullāh", "Feminine singular noun in 4:6-7 for the right and transfer of redemption.",
          ["redemption", "right of redemption"]⟩,
        ⟨"קָנָה", "qānāh", "Qal perfect first common singular (qānītī) in 4:9-10 for formal acquisition before witnesses.",
          ["acquire", "buy", "redeem"]⟩,
        ⟨"נַחֲלָה", "naḥălāh", "Feminine singular noun with suffix in 4:10 for the deceased family's ancestral land.",
          ["inheritance", "ancestral estate"]⟩ ]
      [ mtWitness "Ruth 4:9, Ruth 4:10, Ruth 4:14"
          "In 4:5 MT Ketiv reads first person qnyt ('I acquire') while Qere reads second person qānītā ('you must acquire'), affecting whether Ruth accompanies the field for the unnamed nearer kinsman.",
        ⟨"Septuagint (Old Greek) and Vulgate, Ruth 4:5, 4:9-17",
          "Old Greek and Vulgate support the Qere reading in 4:5; all witnesses retain the women's praise that Ruth is 'better than seven sons' (4:15) and the naming of Obed as grandfather of David.",
          "The gate proceeding and closing lineage stand across witnesses."⟩ ]
      "Town-gate legal transaction and birth announcement"
      "Boaz calls ten elders and townspeople as witnesses to his redemption of Elimelech's estate and marriage to Ruth; afterward the women of Bethlehem bless Naomi at Obed's birth.",

    -- =========================================================================
    -- IV. 1 Samuel (5 anchors)
    -- =========================================================================
    hebrewSource "SRC.SE2.1SAM.1.9-20" "Hannah's silent prayer at Shiloh and Eli's rebuke"
      "1 Samuel" "1 Samuel 1:9-20"
      "וְהִיא מָרַת נָפֶשׁ וַתִּתְפַּלֵּל עַל־יְהוָה וּבָכֹה תִבְכֶּה … וְחַנָּה הִיא מְדַבֶּרֶת עַל־לִבָּהּ רַק שְׂפָתֶיהָ נָּעוֹת וְקוֹלָהּ לֹא יִשָּׁמֵעַ … וָאֶשְׁפֹּךְ אֶת־נַפְשִׁי לִפְנֵי יְהוָה"
      "wəhīʾ mārat nāpeš wattitpallēl ʿal-YHWH ūbākōh tibkeh … wəḥannāh hīʾ mədabberet ʿal-libbāh raq śəpātēhā nnāʿōt wəqōlāh lōʾ yiššāmēaʿ … wāʾešpōk ʾet-napšī lipnē YHWH"
      [ ⟨"פָּלַל", "pālal", "Hithpael wayyiqtol third feminine singular (wattitpallēl) in 1:10.",
          ["pray", "intercede", "appeal"]⟩,
        ⟨"נֶפֶשׁ", "nepeš", "Feminine singular noun in 1:10 ('bitter of soul') and 1:15 ('poured out my soul').",
          ["soul", "inner self", "life"]⟩,
        ⟨"זָכַר", "zākar", "Qal verb in Hannah's vow (1:11) and in the narrator's report (1:19, 'YHWH remembered her').",
          ["remember", "attend to", "act for"]⟩ ]
      [ mtWitness "1 Samuel 1:10, 1 Samuel 1:13, 1 Samuel 1:15"
          "Hannah speaks in her heart with moving lips and no audible voice; Eli accuses her of drunkenness, then blesses her after she explains her grief.",
        ⟨"Qumran (4QSam^a) and Septuagint (Old Greek, 1 Reigns 1:11, 1:22)",
          "4QSam^a and Old Greek preserve an explicit Nazirite dedication clause in 1:11 and 1:22 absent from MT, while confirming Hannah's silent prayer and Eli's rebuke.",
          "The silent prayer and dialogue with Eli stand in all witnesses."⟩ ]
      "Sanctuary prayer and birth narrative"
      "Hannah prays silently to YHWH at Shiloh, answers Eli's accusation of drunkenness, receives his blessing, and bears Samuel.",

    hebrewSource "SRC.SE2.1SAM.2.1-10" "Hannah's thanksgiving song at Shiloh"
      "1 Samuel" "1 Samuel 2:1-10"
      "אֵין־קָדוֹשׁ כַּיהוָה כִּי אֵין בִּלְתֶּךָ וְאֵין צוּר כֵּאלֹהֵינוּ … קֶשֶׁת גִּבֹּרִים חַתִּים וְנִכְשָׁלִים אָזְרוּ חָיִל … מֵקִים מֵעָפָר דָּל מֵאַשְׁפֹּת יָרִים אֶבְיוֹן"
      "ʾēn-qādōš kaYHWH kī ʾēn biltekā wəʾēn ṣūr kēʾlōhēnū … qešet gibbōrīm ḥattīm wənikšālīm ʾāzərū ḥāyil … mēqīm mēʿāpār dāl mēʾašpōt yārīm ʾebyōn"
      [ ⟨"קָדוֹשׁ", "qādōš", "Masculine singular adjective in 2:2.",
          ["holy", "set apart"]⟩,
        ⟨"דַּל", "dal", "Masculine singular adjective (pausal dāl) paired with ʾebyōn ('needy') in 2:8.",
          ["poor", "weak", "lowly"]⟩,
        ⟨"מָשִׁיחַ", "māšīaḥ", "Masculine singular noun with suffix (məšīḥō) in 2:10.",
          ["anointed one", "consecrated ruler"]⟩ ]
      [ mtWitness "1 Samuel 2:2, 1 Samuel 2:4, 1 Samuel 2:8"
          "The poem moves from personal thanksgiving to images of warriors, the full, the barren, and the poor changing place, ending with YHWH's king and anointed.",
        ⟨"Qumran (4QSam^a) and Septuagint (Old Greek, 1 Reigns 2:1-10)",
          "Both 4QSam^a and Old Greek preserve an expanded text in 2:8-10 (including lines matching Jeremiah 9:22-23 in LXX 2:10) while retaining the reversal strophes and the closing mention of the anointed king.",
          "Early textual variation occurs in 2:8-10; the reversal strophes and royal closing line appear in all witnesses."⟩ ]
      "Thanksgiving hymn in a narrative frame"
      "After bringing Samuel to Shiloh, Hannah prays this song before YHWH, addressing arrogant speakers and announcing YHWH's judgment to the ends of the earth.",

    hebrewSource "SRC.SE2.1SAM.2.12-17.22-25" "The misconduct of Eli's sons at Shiloh"
      "1 Samuel" "1 Samuel 2:12-17, 22-25"
      "וּבְנֵי עֵלִי בְּנֵי בְלִיָּעַל לֹא יָדְעוּ אֶת־יְהוָה … כִּי נִאֲצוּ הָאֲנָשִׁים אֵת מִנְחַת יְהוָה … וְאֵת אֲשֶׁר־יִשְׁכְּבוּן אֶת־הַנָּשִׁים הַצֹּבְאוֹת פֶּתַח אֹהֶל מוֹעֵד … וְלֹא יִשְׁמְעוּ לְקוֹל אֲבִיהֶם כִּי־חָפֵץ יְהוָה לַהֲמִיתָם"
      "ūbənē ʿēlī bənē bəliyyāʿal lōʾ yādəʿū ʾet-YHWH … kī niʾăṣū hāʾănāšīm ʾēt minḥat YHWH … wəʾēt ʾăšer-yiškəbūn ʾet-hannāšīm haṣṣōbəʾōt petaḥ ʾōhel mōʿēd … wəlōʾ yišməʿū ləqōl ʾăbīhem kī-ḥāpēṣ YHWH lahămītām"
      [ ⟨"בְּלִיַּעַל", "bəliyyaʿal", "Masculine singular noun in construct bənē bəliyyāʿal (2:12).",
          ["worthlessness", "wickedness", "ruin"]⟩,
        ⟨"נָאַץ", "nāʾaṣ", "Piel perfect third common plural (niʾăṣū) in 2:17.",
          ["treat with contempt", "spurn", "despise"]⟩,
        ⟨"חָפֵץ", "ḥāpēṣ", "Qal perfect third masculine singular in 2:25 introducing the causal kī clause.",
          ["will", "desire", "determine"]⟩ ]
      [ mtWitness "1 Samuel 2:12, 1 Samuel 2:17, 1 Samuel 2:22, 1 Samuel 2:25"
          "MT describes Hophni and Phinehas taking sacrificial meat by force, lying with women serving at the tent entrance, and refusing to listen to Eli's rebuke.",
        ⟨"Qumran (4QSam^a) and Septuagint (Old Greek, 1 Reigns 2:22, 2:25)",
          "4QSam^a and Codex Vaticanus omit the clause about lying with women at the tent entrance in 2:22 (present in MT and Lucianic Greek), while MT and LXX both keep the causal clause in 2:25 ('for YHWH willed to put them to death').",
          "Textual omission at 2:22 in 4QSam^a and Vaticanus; the sacrificial seizure and 2:25 stand in all witnesses."⟩ ]
      "Report of priestly misconduct and paternal rebuke"
      "The narrator reports the deeds of Hophni and Phinehas against worshipers at Shiloh; Eli rebukes his sons, and the narrator explains their refusal to listen.",

    hebrewSource "SRC.SE2.1SAM.15.1-23" "The Amalek ban command and Samuel's rebuke of Saul"
      "1 Samuel" "1 Samuel 15:1-23"
      "עַתָּה לֵךְ וְהִכִּיתָה אֶת־עֲמָלֵק וְהַחֲרַמְתֶּם אֶת־כָּל־אֲשֶׁר־לוֹ וְלֹא תַחְמֹל עָלָיו … הַחֵפֶץ לַיהוָה בְּעֹלוֹת וּזְבָחִים כִּשְׁמֹעַ בְּקוֹל יְהוָה הִנֵּה שְׁמֹעַ מִזֶּבַח טוֹב לְהַקְשִׁיב מֵחֵלֶב אֵילִים"
      "ʿattāh lēk wəhikkītāh ʾet-ʿămālēq wəhaḥăramtem ʾet-kol-ʾăšer-lō wəlōʾ taḥmōl ʿālāw … haḥēpeṣ laYHWH bəʿōlōt ūzəbāḥīm kišmōaʿ bəqōl YHWH hinnēh šəmōaʿ mizzebaḥ ṭōb ləhaqšīb mēḥēleb ʾēlīm"
      [ ⟨"חָרַם", "ḥāram", "Hiphil weqatal second masculine plural (wəhaḥăramtem) in 15:3.",
          ["devote to destruction", "place under the ban", "destroy completely"]⟩,
        ⟨"שָׁמַע", "šāmaʿ", "Qal infinitive construct and absolute in 15:22 paired against sacrifice.",
          ["listen", "heed", "obey"]⟩,
        ⟨"זֶבַח", "zebaḥ", "Masculine singular noun in 15:22 contrasted with listening.",
          ["sacrifice", "slaughtered offering"]⟩ ]
      [ mtWitness "1 Samuel 15:3, 1 Samuel 15:22"
          "15:3 lists men, women, infants, nursing children, and livestock under the ban; 15:22-23 delivers a poetic rebuke after Saul spares Agag and choice livestock for sacrifice.",
        ⟨"Septuagint (Old Greek, 1 Reigns 15:3, 15:22-23)",
          "Old Greek preserves both the total-ban list in 15:3 and the poetic lines preferring listening over sacrifice in 15:22-23.",
          "Both the command in 15:3 and the poetic rebuke in 15:22-23 match closely across witnesses."⟩ ]
      "War commission and royal rejection oracle"
      "Samuel delivers YHWH's command against Amalek to King Saul, then confronts Saul at Gilgal and announces YHWH's rejection of his kingship.",

    hebrewSource "SRC.SE2.1SAM.25.14-35" "Abigail intercepts David and turns him from bloodshed"
      "1 Samuel" "1 Samuel 25:14-35"
      "אֲשֶׁר מְנָעֲךָ יְהוָה מִבּוֹא בְדָמִים וְהוֹשֵׁעַ יָדְךָ לָךְ … וְלֹא תִהְיֶה זֹאת לְךָ לְפוּקָה וּלְמִכְשׁוֹל לֵב לַאדֹנִי וְלִשְׁפָּךְ־דָּם חִנָּם … וּבָרוּךְ טַעְמֵךְ וּבְרוּכָה אָתְּ אֲשֶׁר כְּלִתִנִי הַיּוֹם הַזֶּה מִבּוֹא בְדָמִים"
      "ʾăšer mənāʿăkā YHWH mibbōʾ bədāmīm wəhōšēaʿ yādəkā lāk … wəlōʾ tihyeh zōʾt ləkā ləpūqāh ūləmikšōl lēb laʾdōnī wəlišpok-dām ḥinnām … ūbārūk ṭaʿmēk ūbərūkāh ʾāt ʾăšer kəlitinī hayyōm hazzeh mibbōʾ bədāmīm"
      [ ⟨"דָּם", "dām", "Masculine plural noun (dāmīm) in 25:26 and 25:33, paired with singular dām ḥinnām ('innocent blood') in 25:31.",
          ["bloodguilt", "shed blood", "killing"]⟩,
        ⟨"טַעַם", "ṭaʿam", "Masculine singular noun with second feminine suffix (ṭaʿmēk) praised by David in 25:33.",
          ["discernment", "good sense", "judgment"]⟩,
        ⟨"מִכְשׁוֹל", "mikšōl", "Masculine singular construct before lēb (25:31) describing an inner stumbling block.",
          ["stumbling block", "grief of heart", "remorse"]⟩ ]
      [ mtWitness "1 Samuel 25:26, 1 Samuel 25:31, 1 Samuel 25:33"
          "Without telling Nabal, Abigail meets David and his four hundred armed men, urges him not to shed blood without cause, and hears David bless her sense; 25:33 has the defective spelling kəlitinī (from kālāʾ, restrain).",
        ⟨"Septuagint (Old Greek, 1 Reigns 25:26-35)",
          "Old Greek confirms Abigail's argument against shedding blood to avenge oneself and David's blessing of her restraint.",
          "The speech and David's reply match across witnesses."⟩ ]
      "Intercession speech in a narrative of conflict"
      "Abigail addresses David as he marches to kill every male of Nabal's household, and David accepts her gift and sends her home in peace.",

    -- =========================================================================
    -- V. 2 Samuel (5 anchors)
    -- =========================================================================
    hebrewSource "SRC.SE2.2SAM.6.6-11" "The sudden death of Uzzah upon touching the ark"
      "2 Samuel" "2 Samuel 6:6-11"
      "וַיִּשְׁלַח עֻזָּה אֶל־אֲרוֹן הָאֱלֹהִים וַיֹּאחֶז בּוֹ כִּי שָׁמְטוּ הַבָּקָר׃ וַיִּחַר־אַף יְהוָה בְּעֻזָּה וַיַּכֵּהוּ שָׁם הָאֱלֹהִים עַל־הַשַּׁל וַיָּמָת שָׁם עִם אֲרוֹן הָאֱלֹהִים׃ וַיִּחַר לְדָוִד"
      "wayyišlaḥ ʿuzzāh ʾel-ʾărōn hāʾĕlōhīm wayyōʾḥez bō kī šāməṭū habbāqār / wayyiḥar-ʾap YHWH bəʿuzzāh wayyakkēhū šām hāʾĕlōhīm ʿal-haššal wayyāmot šām ʿim ʾărōn hāʾĕlōhīm / wayyiḥar lədāwid"
      [ ⟨"שַׁל", "šal", "Rare masculine singular hapax noun with article (haššal) in 6:7 naming the cause of the strike.",
          ["error", "rashness", "irreverent act"]⟩,
        ⟨"פֶּרֶץ", "pereṣ", "Masculine singular noun in 6:8 (pereṣ ʿuzzāh) naming the lethal strike.",
          ["outburst", "breach", "strike"]⟩,
        ⟨"יָרֵא", "yārēʾ", "Qal wayyiqtol third masculine singular in 6:9 describing David's fear after his anger in 6:8.",
          ["fear", "be afraid", "dread"]⟩ ]
      [ mtWitness "2 Samuel 6:6, 2 Samuel 6:7, 2 Samuel 6:8"
          "MT omits 'his hand' in 6:6 and preserves the obscure hapax ʿal-haššal in 6:7; David's anger (wayyiḥar lədāwid) uses the same verb as YHWH's anger (wayyiḥar-ʾap YHWH).",
        ⟨"Qumran (4QSam^a), Septuagint, and 1 Chronicles 13:9-10",
          "4QSam^a and 1 Chronicles 13:9-10 supply 'his hand' in 6:6 and read 6:7 as 'because he stretched out his hand to the ark', whereas Codex Vaticanus omits ʿal-haššal.",
          "1 Chronicles 13:9-10 and 4QSam^a smooth the wording where MT has the hapax ʿal-haššal."⟩ ]
      "Ark-procession narrative"
      "The narrator reports Uzzah steadying the ark when the oxen stumble, his immediate death, David's anger and fear, and the diversion of the ark to Obed-edom's house.",

    hebrewSource "SRC.SE2.2SAM.11.1-27" "David takes Bathsheba and arranges Uriah's death"
      "2 Samuel" "2 Samuel 11:1-27"
      "וַיִּשְׁלַח דָּוִד מַלְאָכִים וַיִּקָּחֶהָ וַתָּבוֹא אֵלָיו וַיִּשְׁכַּב עִמָּהּ … הָבוּ אֶת־אוּרִיָּה אֶל־מוּל פְּנֵי הַמִּלְחָמָה הַחֲזָקָה וְשַׁבְתֶּם מֵאַחֲרָיו וְנִכָּה וָמֵת … וַיֵּרַע הַדָּבָר אֲשֶׁר־עָשָׂה דָוִד בְּעֵינֵי יְהוָה"
      "wayyišlaḥ dāwid malʾākīm wayyiqqāḥehā wattābōʾ ʾēlāw wayyiškab ʿimmāh … hābū ʾet-ʾūriyyāh ʾel-mūl pənē hammilḥāmāh haḥăzāqāh wəšabtem mēʾaḥărāw wənikkāh wāmēt … wayyēraʿ haddābār ʾăšer-ʿāśāh dāwid bəʿēnē YHWH"
      [ ⟨"שָׁלַח", "šālaḥ", "Qal verb repeated twelve times across 2 Samuel 11 for David's commands and dispatches.",
          ["send", "dispatch"]⟩,
        ⟨"לָקַח", "lāqaḥ", "Qal wayyiqtol third masculine singular with feminine suffix (wayyiqqāḥehā) in 11:4, matching the verb of 1 Samuel 8:11-17.",
          ["take", "seize", "fetch"]⟩,
        ⟨"רָעַע", "rāʿaʿ", "Qal wayyiqtol third masculine singular (wayyēraʿ) in the closing evaluation of 11:27.",
          ["be evil", "be displeasing", "be wrong"]⟩ ]
      [ mtWitness "2 Samuel 11:4, 2 Samuel 11:15, 2 Samuel 11:27"
          "YHWH is not mentioned until the final sentence (11:27), after David sends messengers to take Bathsheba, tries to send Uriah home, and writes to Joab to place Uriah at the front of the fighting.",
        ⟨"Qumran (4QSam^a) and Septuagint (Old Greek, 2 Reigns 11:1-27)",
          "Old Greek and 4QSam^a agree closely with MT, including the closing sentence in 11:27; 1 Chronicles 20 omits the episode.",
          "The Samuel witnesses agree closely; Chronicles omits the narrative."⟩ ]
      "Royal court narrative"
      "The narrator recounts David's messages to Bathsheba, Uriah, and Joab in Jerusalem and at Rabbah, closing with the verdict that what David did was evil in YHWH's eyes.",

    hebrewSource "SRC.SE2.2SAM.13.1-22" "Amnon's assault on Tamar and David's inaction"
      "2 Samuel" "2 Samuel 13:1-22"
      "אַל־אָחִי אַל־תְּעַנֵּנִי כִּי לֹא־יֵעָשֶׂה כֵן בְּיִשְׂרָאֵל אַל־תַּעֲשֶׂה אֶת־הַנְּבָלָה הַזֹּאת … וַיֶּחֱזַק מִמֶּנָּה וַיְעַנֶּהָ וַיִּשְׁכַּב אֹתָהּ … וְהַמֶּלֶךְ דָּוִד שָׁמַע אֵת כָּל־הַדְּבָרִים הָאֵלֶּה וַיִּחַר לוֹ מְאֹד"
      "ʾal-ʾāḥī ʾal-təʿannēnī kī lōʾ-yēʿāśeh kēn bəyiśrāʾēl ʾal-taʿăśeh ʾet-hannəbālāh hazzōʾt … wayyeḥĕzaq mimmennāh wayʿannehā wayyiškab ʾōtāh … wəhammelek dāwid šāmaʿ ʾēt kol-haddəbārīm hāʾēlleh wayyiḥar lō məʾōd"
      [ ⟨"עָנָה", "ʿānāh", "Piel verb (təʿannēnī in 13:12, wayʿannehā in 13:14) denoting forcible sexual violation.",
          ["violate", "force", "humiliate"]⟩,
        ⟨"נְבָלָה", "nəbālāh", "Feminine singular noun in 13:12 naming a forbidden outrage in Israel.",
          ["outrage", "disgraceful act", "folly"]⟩,
        ⟨"שֹׁמֵמָה", "šōmēmāh", "Qal active participle feminine singular in 13:20 describing Tamar living in Absalom's house.",
          ["desolate", "devastated", "isolated"]⟩ ]
      [ mtWitness "2 Samuel 13:12, 2 Samuel 13:14, 2 Samuel 13:21"
          "Tamar protests aloud, tears her sleeved robe, puts ashes on her head, and cries out publicly, whereas David hears everything and becomes very angry without taking action.",
        ⟨"Qumran (4QSam^a) and Septuagint (Old Greek, 2 Reigns 13:21)",
          "Both 4QSam^a and Old Greek preserve an additional clause in 13:21 absent from MT: 'but he did not grieve the spirit of Amnon his son, because he loved him, since he was his firstborn'.",
          "4QSam^a and LXX add an explicit explanation for David's inaction."⟩ ]
      "Royal household narrative"
      "Tamar pleads with her half-brother Amnon not to violate her; after the assault Absalom tells her to keep quiet, and King David hears all that happened and grows angry.",

    hebrewSource "SRC.SE2.2SAM.21.1-14" "The famine, the seven Saulides handed to Gibeon, and Rizpah's vigil"
      "2 Samuel" "2 Samuel 21:1-14"
      "אֶל־שָׁאוּל וְאֶל־בֵּית הַדָּמִים עַל־אֲשֶׁר־הֵמִית אֶת־הַגִּבְעֹנִים … יֻתַּן־לָנוּ שִׁבְעָה אֲנָשִׁים מִבָּנָיו וְהוֹקַעֲנוּם לַיהוָה … וַתִּקַּח רִצְפָּה בַת־אַיָּה אֶת־הַשַּׂק וַתַּטֵּהוּ לָהּ אֶל־הַצּוּר … וְלֹא־נָתְנָה עוֹף הַשָּׁמַיִם לָנוּחַ עֲלֵיהֶם יוֹמָם"
      "ʾel-šāʾūl wəʾel-bēt haddāmīm ʿal-ʾăšer-hēmīt ʾet-haggibʿōnīm … yuttan-lānū šibʿāh ʾănāšīm mibbānāw wəhōqaʿănūm laYHWH … wattiqqaḥ riṣpāh bat-ʾayyāh ʾet-haśśaq wattaṭṭēhū lāh ʾel-haṣṣūr … wəlōʾ-nātənāh ʿōp haššāmayim lānūaḥ ʿălēhem yōmām"
      [ ⟨"כָּפַר", "kāpar", "Piel imperfect first common singular in 21:3 as David asks the Gibeonites how to make redress.",
          ["make expiation", "atone", "make redress"]⟩,
        ⟨"יָקַע", "yāqaʿ", "Hiphil weqatal first common plural with suffix (wəhōqaʿănūm) in 21:6.",
          ["impale", "execute and expose", "hang"]⟩,
        ⟨"שַׂק", "śaq", "Masculine singular noun with article in 21:10 naming the mourning cloth Rizpah spreads on the rock.",
          ["sackcloth", "mourning cloth"]⟩ ]
      [ mtWitness "2 Samuel 21:1, 2 Samuel 21:6, 2 Samuel 21:10"
          "21:6 reads Qere yuttan (Ketiv yntn); 21:14 reports that God heeded entreaty for the land only after Rizpah's vigil prompts David to gather and bury the bones of Saul, Jonathan, and the seven executed men.",
        ⟨"Septuagint (Old Greek, 2 Reigns 21:1, 21:8) and Syriac Peshitta",
          "Old Greek 21:1 reads 'upon Saul and upon his house is bloodguilt'; in 21:8 MT names 'Michal' where Lucianic Greek, Peshitta, and two Hebrew manuscripts read 'Merab' (matching 1 Samuel 18:19).",
          "Minor variants appear at 21:1 and 21:8; the Gibeonite demand and Rizpah's vigil appear in all witnesses."⟩ ]
      "Famine-oracle narrative, execution report, and burial account"
      "David consults YHWH and negotiates with the Gibeonites during a three-year famine; after seven Saulide men are handed over and exposed, Rizpah guards their bodies until rain falls and David buries the family's bones.",

    hebrewSource "SRC.SE2.2SAM.24.1-17" "David's census, the plague, and his confession for the people"
      "2 Samuel" "2 Samuel 24:1-17"
      "וַיֹּסֶף אַף־יְהוָה לַחֲרוֹת בְּיִשְׂרָאֵל וַיָּסֶת אֶת־דָּוִד בָּהֶם לֵאמֹר לֵךְ מְנֵה אֶת־יִשְׂרָאֵל וְאֶת־יְהוּדָה … חָטָאתִי מְאֹד אֲשֶׁר עָשִׂיתִי … הִנֵּה אָנֹכִי חָטָאתִי וְאָנֹכִי הֶעֱוֵיתִי וְאֵלֶּה הַצֹּאן מֶה עָשׂוּ"
      "wayyōsep ʾap-YHWH laḥărōt bəyiśrāʾēl wayyāset ʾet-dāwid bāhem lēʾmōr lēk mənēh ʾet-yiśrāʾēl wəʾet-yəhūdāh … ḥāṭāʾtī məʾōd ʾăšer ʿāśītī … hinnēh ʾānōkī ḥāṭāʾtī wəʾānōkī heʿĕwētī wəʾēlleh haṣṣōʾn meh ʿāśū"
      [ ⟨"סוּת", "sūt", "Hiphil wayyiqtol third masculine singular (wayyāset) in 24:1 with YHWH as grammatical subject.",
          ["incite", "instigate", "prompt"]⟩,
        ⟨"מָנָה", "mānāh", "Qal imperative masculine singular (mənēh) in 24:1 commanding a count of Israel and Judah.",
          ["count", "number", "muster"]⟩,
        ⟨"עָוָה", "ʿāwāh", "Hiphil perfect first common singular (heʿĕwētī) in 24:17 in David's confession.",
          ["act perversely", "do wrong", "commit iniquity"]⟩ ]
      [ mtWitness "2 Samuel 24:1, 2 Samuel 24:10, 2 Samuel 24:17"
          "24:1 gives YHWH as subject of wayyāset (contrast 1 Chronicles 21:1, which names śāṭān); 24:17 records David asking what the sheep have done.",
        ⟨"Qumran (4QSam^a) and Septuagint (Old Greek, 2 Reigns 24:16-17)",
          "4QSam^a has a longer description of the angel standing between earth and heaven parallel to 1 Chronicles 21:16, while agreeing with MT on YHWH as subject in 24:1.",
          "The difference in grammatical subject between 2 Samuel 24:1 and 1 Chronicles 21:1 is preserved in both Hebrew traditions."⟩ ]
      "Census and pestilence narrative"
      "After YHWH's anger incites David to number Israel and Judah despite Joab's objection, David confesses his sin, chooses three days of plague, and pleads with YHWH to turn the hand against himself rather than the people.",

    -- =========================================================================
    -- VI. 1 Kings (5 anchors)
    -- =========================================================================
    hebrewSource "SRC.SE2.1KGS.3.5-14" "Solomon asks for a listening heart at Gibeon"
      "1 Kings" "1 Kings 3:5-14"
      "וְנָתַתָּ לְעַבְדְּךָ לֵב שֹׁמֵעַ לִשְׁפֹּט אֶת־עַמְּךָ לְהָבִין בֵּין־טוֹב לְרָע … הָבִין לִשְׁמֹעַ מִשְׁפָּט … הִנֵּה נָתַתִּי לְךָ לֵב חָכָם וְנָבוֹן"
      "wənātattā ləʿabdəkā lēb šōmēaʿ lišpōṭ ʾet-ʿamməkā ləhābīn bēn-ṭōb lərāʿ … hābīn lišmōaʿ mišpāṭ … hinnēh nātattī ləkā lēb ḥākām wənābōn"
      [ ⟨"לֵב שֹׁמֵעַ", "lēb šōmēaʿ", "Noun plus Qal active participle in 3:9 requested by Solomon to judge the people.",
          ["listening heart", "attentive mind", "understanding heart"]⟩,
        ⟨"בִּין", "bīn", "Hiphil infinitive construct (hābīn) in 3:9 and 3:11 denoting the ability to distinguish.",
          ["discern", "distinguish", "understand"]⟩,
        ⟨"מִשְׁפָּט", "mišpāṭ", "Masculine singular noun in 3:11 naming what Solomon asks to hear and discern.",
          ["justice", "legal case", "judgment"]⟩ ]
      [ mtWitness "1 Kings 3:9, 1 Kings 3:11, 1 Kings 3:12"
          "In his dream at Gibeon Solomon asks for discernment to judge the people, and 3:14 conditions long life on walking in YHWH's ways and keeping his statutes.",
        ⟨"Septuagint (Old Greek, 3 Reigns 3:9-14)",
          "Old Greek renders lēb šōmēaʿ literally as kardian akouein ('a heart to hear') and retains the conditional clause in 3:14.",
          "MT, Old Greek, and 2 Chronicles 1:7-12 agree closely on the core request."⟩ ]
      "Dream dialogue at a royal accession"
      "YHWH appears to Solomon in a dream at Gibeon and invites a request; Solomon asks for a listening heart to judge Israel, and YHWH grants wisdom along with a conditional promise of long life.",

    hebrewSource "SRC.SE2.1KGS.12.1-19" "Rehoboam's harsh reply at Shechem and the division of the kingdom"
      "1 Kings" "1 Kings 12:1-19"
      "אָבִיךָ הִקְשָׁה אֶת־עֻלֵּנוּ … אִם־הַיּוֹם תִּהְיֶה־עֶבֶד לָעָם הַזֶּה וַעֲבַדְתָּם … אָבִי יִסַּר אֶתְכֶם בַּשּׁוֹטִים וַאֲנִי אֲיַסֵּר אֶתְכֶם בָּעַקְרַבִּים … כִּי־הָיְתָה סִבָּה מֵעִם יְהוָה"
      "ʾābīkā hiqšāh ʾet-ʿullēnū … ʾim-hayyōm tihyeh-ʿebed lāʿām hazzeh waʿăbadtām … ʾābī yissar ʾetkem baššōṭīm waʾănī ʾăyassēr ʾetkem bāʿaqrabbīm … kī-hāyətāh sibbāh mēʿim YHWH"
      [ ⟨"עֹל", "ʿōl", "Masculine singular noun with suffix (ʿullēnū) in 12:4 for Solomon's heavy service.",
          ["yoke", "forced labor", "heavy service"]⟩,
        ⟨"עֶבֶד", "ʿebed", "Masculine singular noun in 12:7 used by the elders for how the king should answer the people.",
          ["servant", "one who serves"]⟩,
        ⟨"סִבָּה", "sibbāh", "Feminine singular noun in 12:15 (spelled nəsibbāh in 2 Chronicles 10:15) attributed to YHWH.",
          ["turn of events", "reversal"]⟩ ]
      [ mtWitness "1 Kings 12:4, 1 Kings 12:7, 1 Kings 12:14, 1 Kings 12:15"
          "The elders advise Rehoboam to serve the people while the younger men urge harsher words; 12:15 attributes his refusal to a sibbāh from YHWH fulfilling Ahijah's word.",
        ⟨"Septuagint (Old Greek, 3 Reigns 12:1-19 and 12:24a-z)",
          "Old Greek includes an alternate narrative of Jeroboam's rise at 12:24a-z while keeping the Shechem assembly, the labor complaint, and the division of the tribes.",
          "Both Hebrew and Greek preserve the Shechem dispute alongside variant Greek material at 12:24a-z."⟩ ]
      "Assembly narrative and account of kingdom division"
      "Jeroboam and the northern assembly petition Rehoboam at Shechem to lighten Solomon's heavy yoke; Rehoboam rejects the elders' counsel, threatens harsher scourging, and triggers northern secession.",

    hebrewSource "SRC.SE2.1KGS.17.8-24" "The widow of Zarephath, unfailing food, and her revived son"
      "1 Kings" "1 Kings 17:8-24"
      "כַּד הַקֶּמַח לֹא תִכְלָה וְצַפַּחַת הַשֶּׁמֶן לֹא תֶחְסָר … מַה־לִּי וָלָךְ אִישׁ הָאֱלֹהִים בָּאתָ אֵלַי לְהַזְכִּיר אֶת־עֲוֹנִי וּלְהָמִית אֶת־בְּנִי … עַתָּה זֶה יָדַעְתִּי כִּי אִישׁ אֱלֹהִים אָתָּה וּדְבַר־יְהוָה בְּפִיךָ אֱמֶת"
      "kad haqqemaḥ lōʾ tiklāh wəṣappaḥat haššemen lōʾ teḥsār … mah-llī wālāk ʾīš hāʾĕlōhīm bāʾtā ʾēlay ləhazkīr ʾet-ʿăwōnī ūləhāmīt ʾet-bənī … ʿattāh zeh yādaʿtī kī ʾīš ʾĕlōhīm ʾāttāh ūdəbar-YHWH bəpīkā ʾĕmet"
      [ ⟨"נֶפֶשׁ", "nepeš", "Feminine singular noun in 17:21-22 denoting the child's life returning to him.",
          ["life", "breath", "soul"]⟩,
        ⟨"צַפַּחַת", "ṣappaḥat", "Feminine singular construct noun in 17:14 for a small oil jar.",
          ["jug", "jar", "flask"]⟩,
        ⟨"אֱמֶת", "ʾĕmet", "Feminine singular noun closing the widow's declaration in 17:24.",
          ["truth", "reliability", "trustworthiness"]⟩ ]
      [ mtWitness "1 Kings 17:14, 1 Kings 17:18, 1 Kings 17:24"
          "17:14 has the unusual pointing tiklāh (for standard tikleh); the events occur in Sidonian Zarephath outside Israel.",
        ⟨"Septuagint (Old Greek, 3 Reigns 17:8-24)",
          "Old Greek matches MT's sequence of jar and jug provision, the child's death, Elijah's prayer, and the widow's closing declaration.",
          "Narrative sequence and final declaration match closely across witnesses."⟩ ]
      "Prophetic narrative in foreign territory"
      "During a drought YHWH sends Elijah to a widow in Sidonian Zarephath; her flour and oil do not run out, and after her son dies and revives at Elijah's prayer she declares YHWH's word in his mouth to be truth.",

    hebrewSource "SRC.SE2.1KGS.21.1-24" "Naboth's vineyard, his stoning, and Elijah's indictment of Ahab"
      "1 Kings" "1 Kings 21:1-24"
      "חָלִילָה לִּי מֵיהוָה מִתִּתִּי אֶת־נַחֲלַת אֲבֹתַי לָךְ … בֵּרַךְ נָבוֹת אֱלֹהִים וָמֶלֶךְ וַיֹּצִאֻהוּ מִחוּץ לָעִיר וַיִּסְקְלֻהוּ בָאֲבָנִים וַיָּמֹת … הֲרָצַחְתָּ וְגַם־יָרָשְׁתָּ"
      "ḥālīlāh llī mēYHWH mittittī ʾet-naḥălat ʾăbōtay lāk … bērak nābōt ʾĕlōhīm wāmelek wayyōṣiʾuhū miḥūṣ lāʿīr wayyisqəluhū bāʾăbānīm wayyāmōt … hărāṣaḥtā wəgam-yārāštā"
      [ ⟨"נַחֲלָה", "naḥălāh", "Feminine singular construct (naḥălat ʾăbōtay) in 21:3 naming ancestral land.",
          ["ancestral inheritance", "family estate", "patrimony"]⟩,
        ⟨"בָּרַךְ", "bārak", "Piel perfect third masculine singular (bērak) used euphemistically in 21:10 and 21:13 for cursing.",
          ["curse (euphemistic)", "revile"]⟩,
        ⟨"רָצַח", "rāṣaḥ", "Qal perfect second masculine singular with interrogative prefix (hărāṣaḥtā) in 21:19.",
          ["murder", "kill unlawfully"]⟩ ]
      [ mtWitness "1 Kings 21:3, 1 Kings 21:13, 1 Kings 21:19"
          "Jezebel writes in Ahab's name instructing elders to proclaim a fast and seat two witnesses accusing Naboth of cursing God and the king; Elijah confronts Ahab directly in the vineyard.",
        ⟨"Septuagint (Old Greek, 3 Reigns 20:1-24)",
          "Old Greek places Naboth's vineyard before the Aramean war chapters (transposing MT 1 Kings 20 and 21), while keeping the same letters, trial, and prophetic charge.",
          "Chapter order differs between MT and LXX; the wording of the charge matches."⟩ ]
      "Royal seizure narrative and prophetic sentence"
      "Naboth refuses to sell his ancestral vineyard to Ahab; Jezebel arranges false testimony and stoning through Jezreel's elders, and YHWH sends Elijah to confront Ahab in the vineyard.",

    hebrewSource "SRC.SE2.1KGS.22.5-28" "Micaiah against four hundred court prophets and the lying-spirit vision"
      "1 Kings" "1 Kings 22:5-28"
      "חַי־יְהוָה כִּי אֶת־אֲשֶׁר יֹאמַר יְהוָה אֵלַי אֹתוֹ אֲדַבֵּר … אֵצֵא וְהָיִיתִי רוּחַ שֶׁקֶר בְּפִי כָּל־נְבִיאָיו וַיֹּאמֶר תְּפַתֶּה וְגַם־תּוּכָל צֵא וַעֲשֵׂה־כֵן … וְעַתָּה הִנֵּה נָתַן יְהוָה רוּחַ שֶׁקֶר בְּפִי כָּל־נְבִיאֶיךָ אֵלֶּה"
      "ḥay-YHWH kī ʾet-ʾăšer yōʾmar YHWH ʾēlay ʾōtō ʾădabbēr … ʾēṣēʾ wəhāyītī rūaḥ šeqer bəpī kol-nəbīʾāw wayyōʾmer təpatteh wəgam-tūkāl ṣēʾ waʿăśēh-kēn … wəʿattāh hinnēh nātan YHWH rūaḥ šeqer bəpī kol-nəbīʾēkā ʾēlleh"
      [ ⟨"רוּחַ שֶׁקֶר", "rūaḥ šeqer", "Construct phrase in 22:22-23 naming the spirit sent into the prophets' mouths.",
          ["lying spirit", "spirit of falsehood"]⟩,
        ⟨"פָּתָה", "pātāh", "Piel imperfect second masculine singular (təpatteh) in 22:22.",
          ["entice", "persuade", "deceive"]⟩,
        ⟨"דָּבַר", "dābar", "Piel imperfect first common singular (ʾădabbēr) in Micaiah's oath (22:14).",
          ["speak", "declare"]⟩ ]
      [ mtWitness "1 Kings 22:14, 1 Kings 22:22, 1 Kings 22:23"
          "Micaiah recounts the heavenly throne-room scene openly before Ahab and Jehoshaphat, opposing the four hundred prophets who promise victory.",
        ⟨"Septuagint (Old Greek, 3 Reigns 22:5-28) and 2 Chronicles 18:4-27",
          "Old Greek and 2 Chronicles 18:4-27 preserve the heavenly-council dialogue and YHWH's directive to the spirit of falsehood with minor differences.",
          "The throne-room vision matches closely across Kings, LXX, and Chronicles."⟩ ]
      "Court prophecy dispute and throne-room vision"
      "Before marching on Ramoth-gilead, Jehoshaphat asks to consult Micaiah; Micaiah tells Ahab that YHWH put a lying spirit in the mouths of the court prophets, and Ahab orders Micaiah imprisoned.",

    -- =========================================================================
    -- VII. 2 Kings (5 anchors)
    -- =========================================================================
    hebrewSource "SRC.SE2.2KGS.2.23-25" "Elisha's curse and the bears mauling youths near Bethel"
      "2 Kings" "2 Kings 2:23-25"
      "וּנְעָרִים קְטַנִּים יָצְאוּ מִן־הָעִיר וַיִּתְקַלְּסוּ־בוֹ וַיֹּאמְרוּ לוֹ עֲלֵה קֵרֵחַ עֲלֵה קֵרֵחַ׃ וַיִּפֶן אַחֲרָיו וַיִּרְאֵם וַיְקַלְלֵם בְּשֵׁם יְהוָה וַתֵּצֶאנָה שְׁתַּיִם דֻּבִּים מִן־הַיַּעַר וַתְּבַקַּעְנָה מֵהֶם אַרְבָּעִים וּשְׁנֵי יְלָדִים"
      "ūnəʿārīm qəṭannīm yāṣəʾū min-hāʿīr wayyitqalləsū-bō wayyōʾmərū lō ʿălēh qērēaḥ ʿălēh qērēaḥ / wayyipen ʾaḥărāw wayyirʾēm wayqalləlēm bəšēm YHWH wattēṣeʾnāh šətayim dubbīm min-hayyaʿar wattəbaqqaʿnāh mēhem ʾarbāʿīm ūšənē yəlādīm"
      [ ⟨"נַעַר", "naʿar", "Masculine plural (nəʿārīm) modified by qəṭannīm in 2:23 and paired with yəlādīm ('boys/children') in 2:24.",
          ["boy", "youth", "young man", "attendant"]⟩,
        ⟨"קָלַס", "qālas", "Hithpael wayyiqtol third masculine plural (wayyitqalləsū) in 2:23.",
          ["jeer", "mock", "taunt"]⟩,
        ⟨"בָּקַע", "bāqaʿ", "Piel wayyiqtol third feminine plural (wattəbaqqaʿnāh) in 2:24 describing the bears' attack.",
          ["tear open", "maul", "rip apart"]⟩ ]
      [ mtWitness "2 Kings 2:23, 2 Kings 2:24"
          "The three-verse unit places the episode on the road up to Bethel and reports forty-two mauled without explicit evaluation by the narrator.",
        ⟨"Septuagint (Old Greek, 4 Reigns 2:23-24) and Babylonian Talmud (b. Sotah 46b-47a)",
          "Old Greek renders nəʿārīm qəṭannīm as paidaria mikra ('small boys') and yəlādīm as paidas ('children'); b. Sotah 46b-47a discusses the severity of Elisha's curse.",
          "The wording is consistent across Hebrew and Greek witnesses."⟩ ]
      "Short prophetic encounter report"
      "As Elisha walks up to Bethel, boys come out of the city jeering at him; he turns, curses them in YHWH's name, and two she-bears maul forty-two of them.",

    hebrewSource "SRC.SE2.2KGS.4.1-7" "The widow's oil pays her debt and saves her two sons"
      "2 Kings" "2 Kings 4:1-7"
      "וְאִשָּׁה אַחַת מִנְּשֵׁי בְנֵי־הַנְּבִיאִים צָעֲקָה אֶל־אֱלִישָׁע … וְהַנֹּשֶׁה בָּא לָקַחַת אֶת־שְׁנֵי יְלָדַי לוֹ לַעֲבָדִים … לְכִי מִכְרִי אֶת־הַשֶּׁמֶן וְשַׁלְּמִי אֶת־נִשְׁיֵךְ וְאַתְּ וּבָנַיִךְ תִּחְיִי בַּנּוֹתָר"
      "wəʾiššāh ʾaḥat minnəšē bənē-hannəbīʾīm ṣāʿăqāh ʾel-ʾĕlīšāʿ … wəhannōšeh bāʾ lāqaḥat ʾet-šənē yəlāday lō laʿăbādīm … ləkī mikrī ʾet-haššemen wəšalləmī ʾet-nišyēk wəʾat ūbānayik tiḥyī bannōtār"
      [ ⟨"נָשָׁה", "nāšāh", "Qal active participle with article (hannōšeh) in 4:1 naming the creditor.",
          ["creditor", "lender"]⟩,
        ⟨"נְשִׁי", "nəšī", "Masculine singular hapax noun with second feminine suffix (nišyēk) in 4:7.",
          ["debt", "obligation"]⟩,
        ⟨"צָעַק", "ṣāʿaq", "Qal perfect third feminine singular (ṣāʿăqāh) in 4:1 for an urgent cry for help.",
          ["cry out", "appeal"]⟩ ]
      [ mtWitness "2 Kings 4:1, 2 Kings 4:7"
          "MT Ketiv preserves archaic second-feminine singular suffixes (-kī) in 4:2, 4:3, and 4:7 while Qere standardizes nišyēk and ūbānayik.",
        ⟨"Septuagint (Old Greek, 4 Reigns 4:1-7)",
          "Old Greek confirms the widow's cry regarding her two sons, the borrowed jars from neighbors, and the oil sold to pay the debt and support the household.",
          "The narrative details match across Hebrew and Greek witnesses."⟩ ]
      "Prophetic relief narrative"
      "The widow of a member of the prophetic company cries out to Elisha that a creditor is coming to take her two children as slaves; Elisha directs her to borrow empty jars, pour from her flask, sell the oil, pay the debt, and live on the rest.",

    hebrewSource "SRC.SE2.2KGS.6.15-23" "Elisha forbids striking Aramean captives and orders a meal"
      "2 Kings" "2 Kings 6:15-23"
      "אַל־תִּירָא כִּי רַבִּים אֲשֶׁר אִתָּנוּ מֵאֲשֶׁר אוֹתָם … לֹא תַכֶּה הַאֲשֶׁר שָׁבִיתָ בְּחַרְבְּךָ וּבְקַשְׁתְּךָ אַתָּה מַכֶּה שִׂים לֶחֶם וָמַיִם לִפְנֵיהֶם … וַיִּכְרֶה לָהֶם כֵּרָה גְדוֹלָה … וְלֹא־יָסְפוּ עוֹד גְּדוּדֵי אֲרָם לָבוֹא בְּאֶרֶץ יִשְׂרָאֵל"
      "ʾal-tīrāʾ kī rabbīm ʾăšer ʾittānū mēʾăšer ʾōtām … lōʾ takkeh haʾăšer šābītā bəḥarbəkā ūbəqaštəkā ʾattāh makkeh śīm leḥem wāmayim lipnēhem … wayyikreh lāhem kērāh gədōlāh … wəlōʾ-yāsəpū ʿōd gədūdē ʾărām lābōʾ bəʾereṣ yiśrāʾēl"
      [ ⟨"סַנְוֵרִים", "sanwērīm", "Rare masculine plural noun in 6:18 (elsewhere only Genesis 19:11) for disorienting blindness.",
          ["blinding flash", "dazzling blindness"]⟩,
        ⟨"שָׁבָה", "šābāh", "Qal perfect second masculine singular (šābītā) in Elisha's question to the king (6:22).",
          ["take captive", "capture"]⟩,
        ⟨"כֵּרָה", "kērāh", "Feminine singular hapax noun paired with cognate verb kārah in 6:23.",
          ["feast", "meal"]⟩ ]
      [ mtWitness "2 Kings 6:16, 2 Kings 6:22, 2 Kings 6:23"
          "Elisha stops Israel's king from striking Aramean raiders led into Samaria, telling him to set bread and water before them and send them back; afterward Aramean raiding bands cease entering Israel.",
        ⟨"Septuagint (Old Greek, 4 Reigns 6:15-23)",
          "Old Greek preserves Elisha's prohibition against striking the captives and the feast before their release, immediately before the siege of Samaria in 6:24.",
          "The dialogue and feast match closely across witnesses."⟩ ]
      "Prophetic wartime narrative"
      "At Dothan Elisha reassures his servant, leads a blinded Aramean raiding party into Samaria, forbids Israel's king to strike them, and directs that they be fed and sent back to their master.",

    hebrewSource "SRC.SE2.2KGS.17.7-23" "The narrator's explanation of northern Israel's exile"
      "2 Kings" "2 Kings 17:7-23"
      "וַיְהִי כִּי־חָטְאוּ בְנֵי־יִשְׂרָאֵל לַיהוָה אֱלֹהֵיהֶם הַמַּעֲלֶה אֹתָם מֵאֶרֶץ מִצְרַיִם … שֻׁבוּ מִדַּרְכֵיכֶם הָרָעִים וְשִׁמְרוּ מִצְוֹתַי חֻקּוֹתַי … וַיֵּלְכוּ אַחֲרֵי הַהֶבֶל וַיֶּהְבָּלוּ"
      "wayhī kī-ḥāṭəʾū bənē-yiśrāʾēl laYHWH ʾĕlōhēhem hammaʿăleh ʾōtām mēʾereṣ miṣrayim … šubū middarkēkem hārāʿīm wəšimrū miṣwōtay ḥuqqōtay … wayyēləkū ʾaḥărē hahebel wayyehbālū"
      [ ⟨"עוּד", "ʿūd", "Hiphil wayyiqtol third masculine singular (wayyāʿad) in 17:13 for repeated prophetic warnings.",
          ["warn", "testify against", "admonish"]⟩,
        ⟨"הֶבֶל", "hebel", "Masculine singular noun paired with cognate Qal wayyiqtol (wayyehbālū) in 17:15 (compare Jeremiah 2:5).",
          ["vapor", "emptiness", "empty idol"]⟩,
        ⟨"גָּלָה", "gālāh", "Qal wayyiqtol (wayyigel) in 17:23 marking Israel's deportation from its land.",
          ["go into exile", "be deported"]⟩ ]
      [ mtWitness "2 Kings 17:7, 2 Kings 17:13, 2 Kings 17:15"
          "The prose summary explains Samaria's deportation to Assyria through Israel's worship of other gods, passing children through fire (17:17), and rejecting prophetic warnings, noting in 17:19 that Judah also failed to keep the commands.",
        ⟨"Septuagint (Old Greek, 4 Reigns 17:7-23)",
          "Old Greek closely follows MT's prose indictment, with minor differences in the prophetic titles of 17:13.",
          "The list of charges and the exile report match across Hebrew and Greek."⟩ ]
      "Narrative indictment explaining the northern exile"
      "Following the report of Samaria's capture by Assyria, the narrator explains to readers of Kings why Israel was deported from its land.",

    hebrewSource "SRC.SE2.2KGS.22.8-20" "The scroll found in the temple and Huldah's oracle to Josiah"
      "2 Kings" "2 Kings 22:8-20"
      "סֵפֶר הַתּוֹרָה מָצָאתִי בְּבֵית יְהוָה … וַיֵּלֶךְ חִלְקִיָּהוּ הַכֹּהֵן … אֶל־חֻלְדָּה הַנְּבִיאָה … יַעַן רַךְ־לְבָבְךָ וַתִּכָּנַע מִפְּנֵי יְהוָה … וְגַם אָנֹכִי שָׁמַעְתִּי נְאֻם־יְהוָה"
      "sēper hattōrāh māṣāʾtī bəbēt YHWH … wayyēlek ḥilqiyyāhū hakkōhēn … ʾel-ḥuldāh hannəbīʾāh … yaʿan rak-ləbābəkā wattikkānaʿ mippənē YHWH … wəgam ʾānōkī šāmaʿtī nəʾum-YHWH"
      [ ⟨"סֵפֶר הַתּוֹרָה", "sēper hattōrāh", "Construct chain in 22:8 naming the scroll found during temple repairs.",
          ["scroll of the law", "book of instruction"]⟩,
        ⟨"נְבִיאָה", "nəbīʾāh", "Feminine singular noun with article (hannəbīʾāh) identifying Huldah in 22:14.",
          ["prophetess", "female prophet"]⟩,
        ⟨"כָּנַע", "kānaʿ", "Niphal wayyiqtol second masculine singular (wattikkānaʿ) in 22:19 describing Josiah's humbling.",
          ["humble oneself", "submit"]⟩ ]
      [ mtWitness "2 Kings 22:8, 2 Kings 22:14, 2 Kings 22:19"
          "Hilkiah the high priest and royal officers go to Huldah in Jerusalem's Second Quarter; in 22:20 her oracle tells Josiah he will be gathered to his grave in peace before disaster falls on the city.",
        ⟨"Septuagint (Old Greek, 4 Reigns 22:8-20) and 2 Chronicles 34:14-28",
          "Both Old Greek and 2 Chronicles 34:14-28 preserve Huldah's oracle confirming the scroll's warnings and noting Josiah's penitent heart.",
          "Huldah's consultation and the 'in peace' clause appear in all witnesses."⟩ ]
      "Royal inquiry narrative and prophetic oracle"
      "After the scroll of Torah is found and read to King Josiah, he sends Hilkiah and royal officials to consult Huldah, who delivers YHWH's oracle concerning Jerusalem and the king.",

    -- =========================================================================
    -- VIII. 1 Chronicles (4 anchors)
    -- =========================================================================
    hebrewSource "SRC.SE2.1CHR.16.8-36" "David's thanksgiving psalm before the ark"
      "1 Chronicles" "1 Chronicles 16:8-36"
      "הוֹדוּ לַיהוָה קִרְאוּ בִשְׁמוֹ הוֹדִיעוּ בָעַמִּים עֲלִילֹתָיו … זִכְרוּ לְעוֹלָם בְּרִיתוֹ דָּבָר צִוָּה לְאֶלֶף דּוֹר … הוֹדוּ לַיהוָה כִּי טוֹב כִּי לְעוֹלָם חַסְדּוֹ"
      "hōdū laYHWH qirʾū bišmō hōdīʿū bāʿammīm ʿălīlōtāw … zikrū ləʿōlām bərītō dābār ṣiwwāh ləʾelep dōr … hōdū laYHWH kī ṭōb kī ləʿōlām ḥasdō"
      [ ⟨"יָדָה", "yādāh", "Hiphil imperative masculine plural (hōdū) opening (16:8) and recurring (16:34) in the psalm.",
          ["give thanks", "praise", "confess"]⟩,
        ⟨"בְּרִית", "bərīt", "Feminine singular noun with suffix (bərītō) in 16:15 referring to the oath sworn to Abraham, Isaac, and Jacob.",
          ["covenant", "sworn promise"]⟩,
        ⟨"חֶסֶד", "ḥesed", "Masculine singular noun with suffix (ḥasdō) in the refrain of 16:34.",
          ["steadfast love", "faithfulness", "mercy"]⟩ ]
      [ mtWitness "1 Chronicles 16:8, 1 Chronicles 16:15, 1 Chronicles 16:34"
          "The song combines wording from Psalm 105:1-15, Psalm 96:1-13, and Psalm 106:1, 47-48; in 16:15 it has the imperative zikrū ('remember!') where Psalm 105:8 has third-person perfect zākar ('he remembered').",
        ⟨"Septuagint (Old Greek, 1 Paralipomenon 16:8-36)",
          "Old Greek preserves the composite psalm and the shift to the plural imperative 'remember' in 16:15.",
          "The composite wording matches closely across Hebrew and Greek."⟩ ]
      "Liturgical thanksgiving psalm in narrative"
      "David assigns Asaph and his kinsmen to give thanks before the ark, calling Israel to remember YHWH's sworn covenant and declare his deeds among the peoples.",

    hebrewSource "SRC.SE2.1CHR.17.1-15" "Nathan's oracle to David concerning YHWH's house and kingdom"
      "1 Chronicles" "1 Chronicles 17:1-15"
      "לֹא אַתָּה תִּבְנֶה־לִּי הַבַּיִת לָשָׁבֶת … אֲנִי אֶהְיֶה־לּוֹ לְאָב וְהוּא יִהְיֶה־לִּי לְבֵן וְחַסְדִּי לֹא־אָסִיר מֵעִמּוֹ … וְהַעֲמַדְתִּיהוּ בְּבֵיתִי וּבְמַלְכוּתִי עַד־הָעוֹלָם"
      "lōʾ ʾattāh tibneh-llī habbayit lāšābet … ʾănī ʾehyeh-llō ləʾāb wəhūʾ yihyeh-llī ləbēn wəḥasdī lōʾ-ʾāsīr mēʿimmō … wəhaʿămadtīhū bəbētī ūbəmalkūtī ʿad-hāʿōlām"
      [ ⟨"בַּיִת", "bayit", "Masculine singular noun used for both the temple dwelling (17:4) and YHWH's own house (bəbētī, 17:14).",
          ["house", "temple", "household", "dynasty"]⟩,
        ⟨"מַלְכוּת", "malkūt", "Late Biblical Hebrew feminine singular noun with first-person suffix (bəmalkūtī) in 17:14, where 2 Samuel 7:16 reads mamlākāh.",
          ["kingdom", "reign", "kingship"]⟩,
        ⟨"חֶסֶד", "ḥesed", "Masculine singular noun with suffix (ḥasdī) in 17:13 promised to David's heir.",
          ["steadfast love", "loyalty"]⟩ ]
      [ mtWitness "1 Chronicles 17:4, 1 Chronicles 17:13, 1 Chronicles 17:14"
          "Compared with 2 Samuel 7:5-16, 1 Chronicles 17 replaces the opening question with direct negation ('not you', 17:4), omits the chastisement-with-a-rod clause in 17:13, and reads 'my house and my kingdom' instead of 'your house and your kingdom' in 17:14.",
        ⟨"Septuagint (Old Greek, 1 Paralipomenon 17:4-14)",
          "Old Greek confirms the first-person pronouns 'my house and my kingdom' in 17:14 and the omission of the discipline clause in 17:13.",
          "The differences from 2 Samuel 7 stand across both Hebrew and Greek witnesses."⟩ ]
      "Dynastic promise oracle"
      "Nathan delivers YHWH's word to David, stating that David will not build the house, promising that David's offspring will build it, and establishing that heir in YHWH's house and kingdom.",

    hebrewSource "SRC.SE2.1CHR.21.1-17" "An adversary incites David's census and David confesses"
      "1 Chronicles" "1 Chronicles 21:1-17"
      "וַיַּעֲמֹד שָׂטָן עַל־יִשְׂרָאֵל וַיָּסֶת אֶת־דָּוִיד לִמְנוֹת אֶת־יִשְׂרָאֵל … חָטָאתִי מְאֹד אֲשֶׁר עָשִׂיתִי אֶת־הַדָּבָר הַזֶּה … וַאֲנִי הוּא אֲשֶׁר־חָטָאתִי וְהָרֵעַ הֲרֵעוֹתִי וְאֵלֶּה הַצֹּאן מֶה עָשׂוּ"
      "wayyaʿămōd śāṭān ʿal-yiśrāʾēl wayyāset ʾet-dāwīd limnōt ʾet-yiśrāʾēl … ḥāṭāʾtī məʾōd ʾăšer ʿāśītī ʾet-haddābār hazzeh … waʾănī hūʾ ʾăšer-ḥāṭāʾtī wəhārēaʿ hărēʿōtī wəʾēlleh haṣṣōʾn meh ʿāśū"
      [ ⟨"שָׂטָן", "śāṭān", "Anarthrous masculine singular noun (without the definite article ha-) serving as subject of wayyaʿămōd and wayyāset in 21:1.",
          ["adversary", "opponent", "accuser"]⟩,
        ⟨"סוּת", "sūt", "Hiphil wayyiqtol third masculine singular (wayyāset) matching 2 Samuel 24:1 but with a different grammatical subject.",
          ["incite", "provoke", "instigate"]⟩,
        ⟨"רָעַע", "rāʿaʿ", "Hiphil infinitive absolute plus perfect first common singular (wəhārēaʿ hărēʿōtī) in 21:17 intensifying David's confession.",
          ["do grave wrong", "act wickedly"]⟩ ]
      [ mtWitness "1 Chronicles 21:1, 1 Chronicles 21:8, 1 Chronicles 21:17"
          "Where 2 Samuel 24:1 names YHWH's anger as inciting David, 1 Chronicles 21:1 names anarthrous śāṭān standing against Israel; Chronicles also uses plene dāwīd and records different census numbers (21:5) and threshing-floor price (21:25).",
        ⟨"Septuagint (Old Greek, 1 Paralipomenon 21:1-17)",
          "Old Greek translates anarthrous śāṭān with diabolos ('adversary/accuser').",
          "The subject śāṭān / diabolos stands across all witnesses to 1 Chronicles 21:1."⟩ ]
      "Parallel census and pestilence narrative"
      "The narrator recounts an adversary inciting David to number Israel despite Joab's protest; when plague strikes, David confesses his sin to God and pleads for the people.",

    hebrewSource "SRC.SE2.1CHR.22.7-10" "David explains why Solomon will build the temple"
      "1 Chronicles" "1 Chronicles 22:7-10"
      "דָּם לָרֹב שָׁפַכְתָּ וּמִלְחָמוֹת גְּדֹלוֹת עָשִׂיתָ לֹא־תִבְנֶה בַיִת לִשְׁמִי כִּי דָּמִים רַבִּים שָׁפַכְתָּ אַרְצָה לְפָנָי׃ הִנֵּה־בֵן נוֹלָד לָךְ הוּא יִהְיֶה אִישׁ מְנוּחָה … כִּי שְׁלֹמֹה יִהְיֶה שְׁמוֹ וְשָׁלוֹם וָשֶׁקֶט אֶתֵּן עַל־יִשְׂרָאֵל בְּיָמָיו"
      "dām lārōb šāpaktā ūmilḥāmōt gədōlōt ʿāśītā lōʾ-tibneh bayit lišmī kī dāmīm rabbīm šāpaktā ʾarṣāh ləpānāy / hinnēh-bēn nōlād lāk hūʾ yihyeh ʾīš mənūḥāh … kī šəlōmōh yihyeh šəmō wəšālōm wāšeqeṭ ʾettēn ʿal-yiśrāʾēl bəyāmāw"
      [ ⟨"דָּם", "dām", "Singular dām lārōb and plural dāmīm rabbīm in 22:8 naming blood shed in war.",
          ["blood", "bloodshed"]⟩,
        ⟨"מְנוּחָה", "mənūḥāh", "Feminine singular noun in the title ʾīš mənūḥāh ('man of rest') applied to Solomon in 22:9.",
          ["rest", "repose", "quiet"]⟩,
        ⟨"שָׁלוֹם", "šālōm", "Masculine singular noun in 22:9 paired with šeqeṭ ('quiet') and linked by sound to šəlōmōh (Solomon).",
          ["peace", "well-being", "quiet"]⟩ ]
      [ mtWitness "1 Chronicles 22:8, 1 Chronicles 22:9"
          "Found in Chronicles (repeated in 1 Chronicles 28:3), this reason contrasts with 1 Kings 5:3, where David says wars prevented him from building.",
        ⟨"Septuagint (Old Greek, 1 Paralipomenon 22:8-9)",
          "Old Greek preserves both the bloodshed explanation and the wordplay connecting Solomon's name with peace.",
          "The speech wording matches closely across Hebrew and Greek witnesses."⟩ ]
      "Royal charge before temple construction"
      "David speaks to his son Solomon, recounting YHWH's word forbidding David to build the house because he shed much blood in wars and assigning the work to Solomon as a man of rest.",

    -- =========================================================================
    -- IX. 2 Chronicles (4 anchors)
    -- =========================================================================
    hebrewSource "SRC.SE2.2CHR.15.1-7" "Azariah's oracle to Asa on seeking YHWH and Torah"
      "2 Chronicles" "2 Chronicles 15:1-7"
      "יְהוָה עִמָּכֶם בִּהְיוֹתְכֶם עִמּוֹ וְאִם־תִּדְרְשֻׁהוּ יִמָּצֵא לָכֶם וְאִם־תַּעַזְבֻהוּ יַעֲזֹב אֶתְכֶם … וְיָמִים רַבִּים לְיִשְׂרָאֵל לְלֹא אֱלֹהֵי אֱמֶת וּלְלֹא כֹּהֵן מוֹרֶה וּלְלֹא תוֹרָה … וְאַתֶּם חִזְקוּ וְאַל־יִרְפּוּ יְדֵיכֶם כִּי יֵשׁ שָׂכָר לִפְעֻלַּתְכֶם"
      "YHWH ʿimmākem bihyōtəkem ʿimmō wəʾim-tidrəšuhū yimmāṣēʾ lākem wəʾim-taʿazbuhū yaʿăzōb ʾetkem … wəyāmīm rabbīm ləyiśrāʾēl ləlōʾ ʾĕlōhē ʾĕmet ūləlōʾ kōhēn mōreh ūləlōʾ tōrāh … wəʾattem ḥizqū wəʾal-yirpū yədēkem kī yēš śākār lipʿullatkem"
      [ ⟨"דָּרַשׁ", "dāraš", "Qal imperfect second masculine plural with suffix (tidrəšuhū) in 15:2.",
          ["seek", "inquire of", "turn to"]⟩,
        ⟨"מוֹרֶה", "mōreh", "Hiphil active participle masculine singular modifying kōhēn in 15:3.",
          ["teaching", "instructing"]⟩,
        ⟨"שָׂכָר", "śākār", "Masculine singular noun in 15:7 naming the return promised for their work.",
          ["reward", "wages", "recompense"]⟩ ]
      [ mtWitness "2 Chronicles 15:2, 2 Chronicles 15:3, 2 Chronicles 15:7"
          "15:1 names the speaker Azariah son of Oded, whereas 15:8 refers briefly to 'the prophecy of Oded the prophet'.",
        ⟨"Septuagint (Old Greek, 2 Paralipomenon 15:1-8) and Vulgate",
          "Old Greek and Vulgate harmonize 15:8 to read 'Azariah son of Oded' matching 15:1; the wording of the oracle in 15:2-7 matches MT.",
          "Only the short name reference in 15:8 varies; the oracle wording matches across witnesses."⟩ ]
      "Prophetic address to a king and assembly"
      "Azariah son of Oded goes out to meet King Asa and all Judah and Benjamin, declaring that YHWH is with them while they are with him, recalling days without teaching priest or Torah, and urging them to be strong.",

    hebrewSource "SRC.SE2.2CHR.19.5-11" "Jehoshaphat's charge to the judges of Judah and Jerusalem"
      "2 Chronicles" "2 Chronicles 19:5-11"
      "רְאוּ מָה־אַתֶּם עֹשִׂים כִּי לֹא לְאָדָם תִּשְׁפְּטוּ כִּי לַיהוָה וְעִמָּכֶם בִּדְבַר מִשְׁפָּט׃ וְעַתָּה יְהִי פַחַד־יְהוָה עֲלֵיכֶם שִׁמְרוּ וַעֲשׂוּ כִּי־אֵין עִם־יְהוָה אֱלֹהֵינוּ עַוְלָה וּמַשֹּׂא פָנִים וּמִקַּח־שֹׁחַד"
      "rəʾū māh-ʾattem ʿōśīm kī lōʾ ləʾādām tišpəṭū kī laYHWH wəʿimmākem bidbar mišpāṭ / wəʿattāh yəhī paḥad-YHWH ʿălēkem šimrū waʿăśū kī-ʾēn ʿim-YHWH ʾĕlōhēnū ʿawlāh ūmaśśōʾ pānīm ūmiqqaḥ-šōḥad"
      [ ⟨"עַוְלָה", "ʿawlāh", "Feminine singular noun in 19:7 denying injustice in YHWH.",
          ["injustice", "wrong", "perversion"]⟩,
        ⟨"מַשֹּׂא פָנִים", "maśśōʾ pānīm", "Idiomatic construct phrase ('lifting of faces') in 19:7 matching Deuteronomy 10:17.",
          ["partiality", "favoritism"]⟩,
        ⟨"שֹׁחַד", "šōḥad", "Masculine singular noun after miqqaḥ ('taking of') in 19:7.",
          ["bribe", "payment to sway judgment"]⟩ ]
      [ mtWitness "2 Chronicles 19:6, 2 Chronicles 19:7"
          "Jehoshaphat appoints judges in the fortified cities of Judah and a court in Jerusalem, setting chief priest Amariah over matters of YHWH and Zebadiah over all the king's matters (19:11).",
        ⟨"Septuagint (Old Greek, 2 Paralipomenon 19:5-11)",
          "Old Greek preserves both the three negated vices in 19:7 and the two separate heads named in 19:11.",
          "The judicial charge and officer assignments match across Hebrew and Greek."⟩ ]
      "Royal charge to appointed judges"
      "King Jehoshaphat appoints judges throughout Judah and in Jerusalem, charging them to judge for YHWH without injustice, partiality, or bribes, and dividing oversight between priest and royal officer.",

    hebrewSource "SRC.SE2.2CHR.28.8-15" "Oded and the Ephraimite chiefs return the Judean captives"
      "2 Chronicles" "2 Chronicles 28:8-15"
      "וְאַתֶּם הֲלֹא רַק־עִמָּכֶם אֲשָׁמוֹת לַיהוָה אֱלֹהֵיכֶם׃ וְעַתָּה שְׁמָעוּנִי וְהָשִׁיבוּ הַשִּׁבְיָה אֲשֶׁר שְׁבִיתֶם מֵאֲחֵיכֶם … וַיַּלְבִּישׁוּ כָל־מַעֲרֻמֵּיהֶם מִן־הַשָּׁלָל וַיַּלְבִּשׁוּם וַיַּנְעִלוּם וַיַּאֲכִלוּם וַיַּשְׁקוּם וַיְסֻכוּם"
      "wəʾattem hălōʾ raq-ʿimmākem ʾăšāmōt laYHWH ʾĕlōhēkem / wəʿattāh šəmāʿūnī wəhāšībū haššibyāh ʾăšer šəbītem mēʾăḥēkem … wayyalbīšū kol-maʿărummēhem min-haššālāl wayyalbišūm wayyanʿilūm wayyaʾăkilūm wayyašqūm waysukūm"
      [ ⟨"אַשְׁמָה", "ʾašmāh", "Feminine plural noun (ʾăšāmōt) in 28:10 naming the victors' own offenses against YHWH.",
          ["guilt", "offenses", "wrongs"]⟩,
        ⟨"שִׁבְיָה", "šibyāh", "Feminine singular collective noun in 28:11 for captured women, sons, and daughters.",
          ["captives", "prisoners"]⟩,
        ⟨"אָח", "ʾāḥ", "Masculine plural noun with suffix (ʾăḥēkem) in 28:11 calling the Judean captives their kin.",
          ["brothers", "kin"]⟩ ]
      [ mtWitness "2 Chronicles 28:10, 2 Chronicles 28:11, 2 Chronicles 28:15"
          "Unique to Chronicles, 28:15 chains six verbs of care from the spoil (clothed, shod, fed, gave drink, anointed, and carried the weak on donkeys to Jericho).",
        ⟨"Septuagint (Old Greek, 2 Paralipomenon 28:8-15)",
          "Old Greek confirms Oded's speech, the four named Ephraimite chiefs who bar bringing the captives in, and the return to Jericho, keeping the figure of 200,000 captives in 28:8.",
          "The speech and return report match across Hebrew and Greek."⟩ ]
      "Wartime prophetic rebuke and prisoner release narrative"
      "As northern Israel's army brings Judean captives toward Samaria, the prophet Oded rebukes the troops and four Ephraimite chiefs compel them to release, clothe, feed, and escort the captives back to Jericho.",

    hebrewSource "SRC.SE2.2CHR.36.14-23" "Jerusalem's fall, the land's Sabbaths, and Cyrus's proclamation"
      "2 Chronicles" "2 Chronicles 36:14-23"
      "כִּי־חָמַל עַל־עַמּוֹ וְעַל־מְעוֹנוֹ … עַד־רָצְתָה הָאָרֶץ אֶת־שַׁבְּתוֹתֶיהָ כָּל־יְמֵי הָשַּׁמָּה שָׁבָתָה לְמַלֹּאות שִׁבְעִים שָׁנָה … מִי־בָכֶם מִכָּל־עַמּוֹ יְהוָה אֱלֹהָיו עִמּוֹ וְיָעַל"
      "kī-ḥāmal ʿal-ʿammō wəʿal-məʿōnō … ʿad-rāṣətāh hāʾāreṣ ʾet-šabbətōtēhā kol-yəmē hošammāh šābātāh ləmallōʾt šibʿīm šānāh … mī-bākem mikkol-ʿammō YHWH ʾĕlōhāw ʿimmō wəyāʿal"
      [ ⟨"חָמַל", "ḥāmal", "Qal perfect third masculine singular in 36:15 stating why YHWH repeatedly sent messengers.",
          ["have compassion", "spare", "pity"]⟩,
        ⟨"שַׁבָּת", "šabbāt", "Feminine plural with suffix (šabbətōtēhā) in 36:21 linking the seventy years to Leviticus 26:34-35.",
          ["Sabbath", "fallow rest of the land"]⟩,
        ⟨"עָלָה", "ʿālāh", "Qal jussive third masculine singular (wəyāʿal) standing as the final word of 2 Chronicles.",
          ["let him go up", "ascend"]⟩ ]
      [ mtWitness "2 Chronicles 36:15, 2 Chronicles 36:21, 2 Chronicles 36:23"
          "36:21 links Jeremiah's seventy years with Leviticus 26:34-35's land Sabbaths; 36:23 breaks off on wəyāʿal, matching the opening lines of Ezra 1:1-3.",
        ⟨"Septuagint (Old Greek, 2 Paralipomenon 36:14-23)",
          "Old Greek mirrors the overlap with Ezra 1:1-3 at the close of 2 Chronicles.",
          "The closing verses and overlap with Ezra match across Hebrew and Greek."⟩ ]
      "Closing summary of exile and royal proclamation"
      "The narrator summarizes Judah's refusal of YHWH's messengers, Jerusalem's destruction, the land's seventy years of rest, and Cyrus's proclamation inviting YHWH's people to go up.",

    -- =========================================================================
    -- X. Ezra (3 anchors)
    -- =========================================================================
    hebrewSource "SRC.SE2.EZRA.1.1-4" "Cyrus's proclamation permitting return to rebuild the Jerusalem temple"
      "Ezra" "Ezra 1:1-4"
      "הֵעִיר יְהוָה אֶת־רוּחַ כֹּרֶשׁ מֶלֶךְ־פָּרַס … כֹּל מַמְלְכוֹת הָאָרֶץ נָתַן לִי יְהוָה אֱלֹהֵי הַשָּׁמַיִם וְהוּא־פָקַד עָלַי לִבְנוֹת־לוֹ בַיִת בִּירוּשָׁלִַם … מִי־בָכֶם מִכָּל־עַמּוֹ יְהִי אֱלֹהָיו עִמּוֹ וְיַעַל לִירוּשָׁלִַם"
      "hēʿīr YHWH ʾet-rūaḥ kōreš melek-pāras … kōl mamləkōt hāʾāreṣ nātan lī YHWH ʾĕlōhē haššāmayim wəhūʾ-pāqad ʿālay libnōt-lō bayit bīrūšālayim … mī-bākem mikkol-ʿammō yəhī ʾĕlōhāw ʿimmō wəyaʿal līrūšālayim"
      [ ⟨"עוּר", "ʿūr", "Hiphil perfect third masculine singular (hēʿīr) in 1:1 with YHWH as subject and Cyrus's spirit as object.",
          ["stir up", "arouse", "move"]⟩,
        ⟨"אֱלֹהֵי הַשָּׁמַיִם", "ʾĕlōhē haššāmayim", "Construct title in 1:2 used in Persian-period Judean texts and decrees.",
          ["God of heaven", "God of the heavens"]⟩,
        ⟨"נְדָבָה", "nədābāh", "Feminine singular noun in 1:4 for voluntary gifts toward the temple.",
          ["freewill offering", "voluntary gift"]⟩ ]
      [ mtWitness "Ezra 1:1, Ezra 1:2, Ezra 1:3"
          "Written in Hebrew (unlike the Aramaic memorandum of Cyrus's decree in Ezra 6:3-5), Ezra 1:1-4 quotes a proclamation permitting voluntary return and neighborly contributions.",
        ⟨"Septuagint (2 Esdras 1:1-4), 1 Esdras 2:1-7, and the Akkadian Cyrus Cylinder (539 BCE)",
          "Greek witnesses (2 Esdras 1:1-4; 1 Esdras 2:1-7) follow MT closely; the Akkadian Cyrus Cylinder (539 BCE) records Cyrus returning displaced peoples and restoring sanctuaries in Babylon while crediting Marduk.",
          "The scriptural text matches across Hebrew and Greek; Ezra 6:3-5 preserves a separate Aramaic archival summary."⟩ ]
      "Royal proclamation at the opening of a return narrative"
      "King Cyrus of Persia issues an oral and written proclamation across his kingdom permitting any of YHWH's people to go up to Jerusalem to rebuild the temple, supported by voluntary gifts from their neighbors.",

    hebrewSource "SRC.SE2.EZRA.3.10-13" "Mingled shouting and weeping at the laying of the Second Temple foundation"
      "Ezra" "Ezra 3:10-13"
      "כִּי טוֹב כִּי־לְעוֹלָם חַסְדּוֹ עַל־יִשְׂרָאֵל … וְרַבִּים מֵהַכֹּהֲנִים וְהַלְוִיִּם וְרָאשֵׁי הָאָבוֹת הַזְּקֵנִים אֲשֶׁר רָאוּ אֶת־הַבַּיִת הָרִאשׁוֹן … בֹּכִים בְּקוֹל גָּדוֹל … וְאֵין הָעָם מַכִּירִים קוֹל תְּרוּעַת הַשִּׂמְחָה לְקוֹל בְּכִי הָעָם"
      "kī ṭōb kī-ləʿōlām ḥasdō ʿal-yiśrāʾēl … wərabbīm mēhakkōhănīm wəhalwiyyīm wərāʾšē hāʾābōt hazzəqēnīm ʾăšer rāʾū ʾet-habbayit hāriʾšōn … bōkīm bəqōl gādōl … wəʾēn hāʿām makkīrīm qōl tərūʿat haśśimḥāh ləqōl bəkī hāʿām"
      [ ⟨"תְּרוּעָה", "tərūʿāh", "Feminine singular construct (tərūʿat haśśimḥāh) in 3:13 for loud celebratory shouting.",
          ["joyful shout", "acclamation", "blast"]⟩,
        ⟨"בְּכִי", "bəkī", "Masculine singular noun in 3:13 standing directly beside tərūʿat haśśimḥāh.",
          ["weeping", "loud crying"]⟩,
        ⟨"נָכַר", "nākar", "Hiphil participle masculine plural (makkīrīm) negated by ʾēn in 3:13.",
          ["distinguish", "tell apart", "recognize"]⟩ ]
      [ mtWitness "Ezra 3:11, Ezra 3:12, Ezra 3:13"
          "Written in Hebrew prior to the Aramaic section starting at Ezra 4:8, 3:12-13 reports that the sound of joyful shouting could not be distinguished from the loud weeping of elders who had seen the first house.",
        ⟨"Septuagint (2 Esdras 3:10-13) and 1 Esdras 5:57-65",
          "Both 2 Esdras 3:10-13 and 1 Esdras 5:57-65 preserve the mingled sound of joyful shouts and loud weeping heard from afar.",
          "Hebrew and Greek witnesses agree closely."⟩ ]
      "Temple-foundation liturgy report"
      "Priests, Levites, older leaders who remembered the first temple, and younger returnees gather in Jerusalem as the Second Temple foundation is laid, praising YHWH amid mingled shouting and weeping.",

    hebrewSource "SRC.SE2.EZRA.10.1-17" "The Jerusalem assembly's covenant to send away foreign wives and children"
      "Ezra" "Ezra 10:1-17"
      "אֲנַחְנוּ מָעַלְנוּ בֵאלֹהֵינוּ וַנֹּשֶׁב נָשִׁים נָכְרִיּוֹת מֵעַמֵּי הָאָרֶץ וְעַתָּה יֵשׁ־מִקְוֶה לְיִשְׂרָאֵל עַל־זֹאת׃ וְעַתָּה נִכְרָת־בְּרִית לֵאלֹהֵינוּ לְהוֹצִיא כָל־נָשִׁים וְהַנּוֹלָד מֵהֶם … וְהִבָּדְלוּ מֵעַמֵּי הָאָרֶץ וּמִן־הַנָּשִׁים הַנָּכְרִיּוֹת"
      "ʾănaḥnū māʿalnū bēʾlōhēnū wannōšeb nāšīm nokriyyōt mēʿammē hāʾāreṣ wəʿattāh yēš-miqweh ləyiśrāʾēl ʿal-zōʾt / wəʿattāh nikrot-bərīt lēʾlōhēnū ləhōṣīʾ kol-nāšīm wəhannōlād mēhem … wəhibbādəlū mēʿammē hāʾāreṣ ūmin-hannāšīm hannokriyyōt"
      [ ⟨"נָכְרִי", "nokrī", "Feminine plural adjective (nokriyyōt) in 10:2 and 10:11 identifying the women named in the confession.",
          ["foreign", "outsider"]⟩,
        ⟨"יָצָא", "yāṣāʾ", "Hiphil infinitive construct (ləhōṣīʾ) in 10:3 naming the dismissal of wives and those born of them.",
          ["send out", "put away", "dismiss"]⟩,
        ⟨"בָּדַל", "bādal", "Niphal imperative masculine plural (hibbādəlū) in 10:11 commanding separation.",
          ["separate oneself", "withdraw from"]⟩ ]
      [ mtWitness "Ezra 10:2, Ezra 10:3, Ezra 10:11"
          "Written in Hebrew, 10:2 uses Late Biblical Hebrew Hiphil wannōšeb ('we have taken/housed'); 10:15 names four men who stood against the procedure, and no direct speech from YHWH appears in the chapter.",
        ⟨"Septuagint (2 Esdras 10:1-17) and 1 Esdras 8:91-9:36",
          "MT's closing verse (10:44) has an obscure Hebrew clause regarding whether women and children were dismissed, whereas 1 Esdras 9:36 states plainly that they sent away wives with their children.",
          "The oath to send away the wives and children and the four named objectors in 10:15 stand in all witnesses."⟩ ]
      "Communal assembly and sworn separation account"
      "After Ezra's prayer before the temple, Shecaniah proposes and Ezra leads the Jerusalem assembly to swear a covenant and hold a three-month inquiry to put away foreign wives and children born of them.",

    -- =========================================================================
    -- XI. Nehemiah (3 anchors)
    -- =========================================================================
    hebrewSource "SRC.SE2.NEH.2.11-20" "Nehemiah inspects Jerusalem's walls by night and summons the rebuilding"
      "Nehemiah" "Nehemiah 2:11-20"
      "וָאֱהִי שֹׂבֵר בְּחוֹמֹת יְרוּשָׁלִַם אֲשֶׁר־הֵם פְּרוּצִים … אַתֶּם רֹאִים הָרָעָה אֲשֶׁר אֲנַחְנוּ בָהּ … לְכוּ וְנִבְנֶה אֶת־חוֹמַת יְרוּשָׁלִַם וְלֹא־נִהְיֶה עוֹד חֶרְפָּה … אֱלֹהֵי הַשָּׁמַיִם הוּא יַצְלִיחַ לָנוּ וַאֲנַחְנוּ עֲבָדָיו נָקוּם וּבָנִינוּ"
      "wāʾĕhī śōbēr bəḥōmōt yərūšālayim ʾăšer-hēm pərūṣīm … ʾattem rōʾīm hārāʿāh ʾăšer ʾănaḥnū bāh … ləkū wənibneh ʾet-ḥōmat yərūšālayim wəlōʾ-nihyeh ʿōd ḥerpāh … ʾĕlōhē haššāmayim hūʾ yaṣlīaḥ lānū waʾănaḥnū ʿăbādāw nāqūm ūbānīnū"
      [ ⟨"שָׂבַר", "śābar", "Rare Qal active participle masculine singular (śōbēr) in 2:13 denoting silent inspection.",
          ["inspect", "examine", "look over"]⟩,
        ⟨"חֶרְפָּה", "ḥerpāh", "Feminine singular noun in 2:17 describing Jerusalem's ruined condition.",
          ["reproach", "disgrace", "scorn"]⟩,
        ⟨"צָלַח", "ṣālaḥ", "Hiphil imperfect third masculine singular (yaṣlīaḥ) in 2:20 with the God of heaven as subject.",
          ["grant success", "bring to completion"]⟩ ]
      [ mtWitness "Nehemiah 2:13, Nehemiah 2:17, Nehemiah 2:20"
          "2:13 has a Ketiv/Qere word-division note (Ketiv hmprṣym, Qere hēm pərūṣīm, 'which were broken down'); 2:20 closes with Nehemiah telling Sanballat, Tobiah, and Geshem they have no portion, right, or memorial in Jerusalem.",
        ⟨"Septuagint (Old Greek, 2 Esdras 12:11-20)",
          "Old Greek tracks the first-person memoir closely, keeping both the nighttime inspection and the refusal in 2:20.",
          "Hebrew and Greek witnesses agree closely."⟩ ]
      "First-person memoir and mobilization speech"
      "After inspecting Jerusalem's broken walls by night with a few companions, Nehemiah addresses Judah's priests, nobles, and officials to rebuild, then answers Sanballat, Tobiah, and Geshem.",

    hebrewSource "SRC.SE2.NEH.8.1-12" "Ezra and the Levites read and explain the Torah at the Water Gate"
      "Nehemiah" "Nehemiah 8:1-12"
      "לִפְנֵי הַקָּהָל מֵאִישׁ וְעַד־אִשָּׁה וְכֹל מֵבִין לִשְׁמֹעַ … וַיִּקְרְאוּ בַסֵּפֶר בְּתוֹרַת הָאֱלֹהִים מְפֹרָשׁ וְשׂוֹם שֶׂכֶל וַיָּבִינוּ בַּמִּקְרָא … כִּי־חֶדְוַת יְהוָה הִיא מָעֻזְּכֶם"
      "lipnē haqqāhāl mēʾīš wəʿad-ʾiššāh wəkōl mēbīn lišmōaʿ … wayyiqrəʾū bassēper bətōrat hāʾĕlōhīm məpōrāš wəśōm śekel wayyābīnū bammiqrāʾ … kī-ḥedwat YHWH hīʾ māʿuzzəkem"
      [ ⟨"מְפֹרָשׁ", "məpōrāš", "Pual participle masculine singular in 8:8 (compare Aramaic məpāraš in Ezra 4:18).",
          ["clearly", "distinctly", "with translation"]⟩,
        ⟨"שֶׂכֶל", "śekel", "Masculine singular noun paired with infinitive absolute śōm in 8:8.",
          ["sense", "meaning", "understanding"]⟩,
        ⟨"מִקְרָא", "miqrāʾ", "Masculine singular noun with preposition bə- in 8:8.",
          ["reading", "recited text"]⟩ ]
      [ mtWitness "Nehemiah 8:2, Nehemiah 8:8, Nehemiah 8:10"
          "8:2 specifies the assembly as men, women, and all able to understand; 8:10 pairs the Late Biblical Hebrew noun ḥedwāh ('joy') with the command to send portions to anyone who has nothing prepared.",
        ⟨"Septuagint (2 Esdras 18:1-12), 1 Esdras 9:37-55, and Babylonian Talmud (b. Megillah 3a)",
          "2 Esdras 18:1-12 and 1 Esdras 9:37-55 confirm the open-air reading at the Water Gate; b. Megillah 3a reads məpōrāš in 8:8 as Aramaic translation alongside Hebrew recitation.",
          "The assembly's composition, the explained reading, and the sharing of food portions stand across witnesses."⟩ ]
      "Public reading and festival assembly narrative"
      "Ezra reads from the scroll of the law of Moses before the Water Gate to men, women, and all who can understand, while the Levites give the sense and Nehemiah instructs the weeping crowd to feast and share portions.",

    hebrewSource "SRC.SE2.NEH.9.6-37" "The Levites' confession of Israel's history and present servitude"
      "Nehemiah" "Nehemiah 9:6-37"
      "אַתָּה־הוּא יְהוָה לְבַדֶּךָ אַתָּה עָשִׂיתָ אֶת־הַשָּׁמַיִם … וְאַתָּה אֱלוֹהַּ סְלִיחוֹת חַנּוּן וְרַחוּם אֶרֶךְ־אַפַּיִם וְרַב־חֶסֶד וְלֹא עֲזַבְתָּם … וְאַתָּה צַדִּיק עַל כָּל־הַבָּא עָלֵינוּ כִּי־אֱמֶת עָשִׂיתָ וַאֲנַחְנוּ הִרְשָׁעְנוּ … הִנֵּה אֲנַחְנוּ הַיּוֹם עֲבָדִים"
      "ʾattāh-hūʾ YHWH ləbaddekā ʾattāh ʿāśītā ʾet-haššāmayim … wəʾattāh ʾĕlōah səlīḥōt ḥannūn wəraḥūm ʾerek-ʾappayim wərab-ḥesed wəlōʾ ʿăzabtām … wəʾattāh ṣaddīq ʿal kol-habbāʾ ʿālēnū kī-ʾĕmet ʿāśītā waʾănaḥnū hiršāʿnū … hinnēh ʾănaḥnū hayyōm ʿăbādīm"
      [ ⟨"סְלִיחָה", "səlīḥāh", "Feminine plural noun (səlīḥōt) in the phrase ʾĕlōah səlīḥōt ('God of pardons') in 9:17.",
          ["forgivenesses", "pardons"]⟩,
        ⟨"צַדִּיק", "ṣaddīq", "Masculine singular predicate adjective in 9:33 applied to YHWH in contrast with Israel's wrongdoing.",
          ["righteous", "just"]⟩,
        ⟨"עֶבֶד", "ʿebed", "Masculine plural noun (ʿăbādīm) in 9:36 describing the returned people under foreign kings.",
          ["slaves", "servants"]⟩ ]
      [ mtWitness "Nehemiah 9:6, Nehemiah 9:17, Nehemiah 9:33, Nehemiah 9:36"
          "9:17 echoes Exodus 34:6 with Ketiv wrb wḥsd / Qere wərab-ḥesed; the prayer reviews creation through exile and ends in 9:36-37 by calling the returned community slaves in the land given to their ancestors.",
        ⟨"Septuagint (Old Greek, 2 Esdras 19:6-37)",
          "Old Greek adds 'And Ezra said' at the start of 9:6 where MT leaves the Levites of 9:5 as speakers; the sequence from creation to present servitude matches MT.",
          "Speaker attribution differs at 9:6; the body of the prayer matches closely."⟩ ]
      "Historical recital and penitential prayer"
      "During a national fast in sackcloth, the Levites address YHWH on behalf of the Judean assembly, reciting Israel's history of mercy and rebellion and laying their distress under foreign kings before him.",

    -- =========================================================================
    -- XII. Esther (3 anchors)
    -- =========================================================================
    hebrewSource "SRC.SE2.ESTH.1.10-22" "Queen Vashti refuses the king's summons and an edict goes out"
      "Esther" "Esther 1:10-22"
      "וַתְּמָאֵן הַמַּלְכָּה וַשְׁתִּי לָבוֹא בִּדְבַר הַמֶּלֶךְ … אֲשֶׁר לֹא־תָבוֹא וַשְׁתִּי לִפְנֵי הַמֶּלֶךְ אֲחַשְׁוֵרוֹשׁ … לִהְיוֹת כָּל־אִישׁ שֹׂרֵר בְּבֵיתוֹ וּמְדַבֵּר כִּלְשׁוֹן עַמּוֹ"
      "wattəmāʾēn hammalkāh waštī lābōʾ bidbar hammelek … ʾăšer lōʾ-tābōʾ waštī lipnē hammelek ʾăḥašwērōš … lihyōt kol-ʾīš śōrēr bəbētō ūmədabbēr kilšōn ʿammō"
      [ ⟨"מָאֵן", "māʾēn", "Piel wayyiqtol third feminine singular (wattəmāʾēn) in 1:12 recording Vashti's refusal.",
          ["refuse", "decline"]⟩,
        ⟨"דָּת", "dāt", "Old Persian loanword (feminine singular noun) in 1:13, 1:15, and 1:19 for royal law.",
          ["royal edict", "law", "decree"]⟩,
        ⟨"שָׂרַר", "śārar", "Qal active participle masculine singular (śōrēr) in 1:22 used in the decree about household authority.",
          ["be master", "rule"]⟩ ]
      [ mtWitness "Esther 1:12, Esther 1:19, Esther 1:22"
          "Hebrew Esther never mentions God by name; 1:10-22 moves from Ahasuerus summoning Vashti during a wine banquet to an irrevocable edict sent in every script and language ordering every man to be master in his own house.",
        ⟨"Septuagint (Old Greek) and Alpha-Text, Esther 1:10-22",
          "Greek Esther circulates in two versions (LXX and Alpha-Text) with six added passages, while both retain Vashti's refusal and the household edict of 1:22.",
          "Vashti's refusal and the royal edict stand in both Hebrew and Greek traditions."⟩ ]
      "Persian court banquet narrative"
      "At a banquet in Susa King Ahasuerus orders Queen Vashti brought before his guests; she refuses, and on Memucan's advice the king deposes her and sends letters across the provinces ordering every man to rule his own house.",

    hebrewSource "SRC.SE2.ESTH.3.1-15" "Mordecai refuses to bow and Haman secures an edict against the Jews"
      "Esther" "Esther 3:1-15"
      "וּמָרְדֳּכַי לֹא יִכְרַע וְלֹא יִשְׁתַּחֲוֶה … וְדָתֵיהֶם שֹׁנוֹת מִכָּל־עָם וְאֶת־דָּתֵי הַמֶּלֶךְ אֵינָם עֹשִׂים … לְהַשְׁמִיד לַהֲרֹג וּלְאַבֵּד אֶת־כָּל־הַיְּהוּדִים מִנַּעַר וְעַד־זָקֵן טַף וְנָשִׁים בְּיוֹם אֶחָד"
      "ūmordŏkay lōʾ yikraʿ wəlōʾ yištaḥăweh … wədātēhem šōnōt mikkol-ʿām wəʾet-dātē hammelek ʾēnām ʿōśīm … ləhašmīd lahărōg ūləʾabbēd ʾet-kol-hayyəhūdīm minnaʿar wəʿad-zāqēn ṭap wənāšīm bəyōm ʾeḥād"
      [ ⟨"דָּת", "dāt", "Feminine plural with suffix (dātēhem) in 3:8 contrasting Jewish laws with the king's laws.",
          ["laws", "customs", "decrees"]⟩,
        ⟨"פּוּר", "pūr", "Akkadian loanword in 3:7 (glossed in Hebrew as gōrāl, 'lot').",
          ["lot", "die"]⟩,
        ⟨"שָׁמַד", "šāmad", "Hiphil infinitive construct (ləhašmīd) leading the three verbs with hārag and ʾābad in 3:13.",
          ["destroy", "kill", "annihilate"]⟩ ]
      [ mtWitness "Esther 3:2, Esther 3:8, Esther 3:13"
          "MT states only that Mordecai told the officials he was a Jew (3:4), introduces Haman as an Agagite (3:1), and ends 3:15 with the king and Haman sitting down to drink while Susa is thrown into confusion.",
        ⟨"Septuagint (Old Greek, Esther 3:1-15 with Additions B and C)",
          "Greek Addition B gives a full text for Haman's decree, and Addition C adds Mordecai's prayer stating that he refused to bow so as not to give human honor above God.",
          "MT leaves Mordecai's reason brief; the destruction wording in 3:13 matches across witnesses."⟩ ]
      "Court plot and royal-edict narrative"
      "Mordecai refuses to bow to Haman at the king's gate; Haman casts lots, offers ten thousand silver talents to Ahasuerus, and dispatches sealed letters ordering the destruction of all Jews across the empire on one day.",

    hebrewSource "SRC.SE2.ESTH.8.7-17.9.1-16" "The counter-edict, Jewish armed defense, and refusal of plunder"
      "Esther" "Esther 8:7-17 and 9:1-16"
      "לְהִקָּהֵל וְלַעֲמֹד עַל־נַפְשָׁם לְהַשְׁמִיד וְלַהֲרֹג וּלְאַבֵּד אֶת־כָּל־חֵיל עַם וּמְדִינָה הַצָּרִים אֹתָם … וְנַהֲפוֹךְ הוּא אֲשֶׁר יִשְׁלְטוּ הַיְּהוּדִים הֵמָּה בְּשֹׂנְאֵיהֶם … וּבַבִּזָּה לֹא שָׁלְחוּ אֶת־יָדָם"
      "ləhiqqāhēl wəlaʿămōd ʿal-napšām ləhašmīd wəlahărōg ūləʾabbēd ʾet-kol-ḥēl ʿam ūmədīnāh haṣṣārīm ʾōtām … wənahăpōk hūʾ ʾăšer yišləṭū hayyəhūdīm hēmmāh bəśōnəʾēhem … ūbabbizzāh lōʾ šāləḥū ʾet-yādām"
      [ ⟨"עָמַד עַל־נֶפֶשׁ", "ʿāmad ʿal-nepeš", "Verbal idiom in 8:11 and 9:16 denoting collective defense of life.",
          ["stand for one's life", "defend oneself"]⟩,
        ⟨"הָפַךְ", "hāpak", "Niphal infinitive absolute (wənahăpōk) in 9:1 marking the reversal of the day.",
          ["be overturned", "turn to the opposite"]⟩,
        ⟨"בִּזָּה", "bizzāh", "Feminine singular noun repeated three times (9:10, 9:15, 9:16) in the clause that they did not lay hands on the plunder.",
          ["plunder", "spoil", "loot"]⟩ ]
      [ mtWitness "Esther 8:11, Esther 9:1, Esther 9:15, Esther 9:16"
          "Because an edict sealed with the king's ring cannot be revoked (8:8), Mordecai writes a counter-edict matching 3:13's phrasing for self-defense against attacking forces; 9:1-16 reports 75,000 killed in the provinces and a second day in Susa, repeating three times that they touched no plunder.",
        ⟨"Septuagint (Old Greek) and Alpha-Text, Esther 8:11, 9:1-16",
          "Old Greek reads 15,000 slain in 9:16 rather than MT's 75,000 and varies in wording in 8:11; Esther is not attested among the Dead Sea Scrolls.",
          "The fatality figure differs sharply between MT (75,000) and LXX (15,000)."⟩ ]
      "Counter-edict and armed-defense narrative"
      "Under Mordecai's sealed counter-edict, Jews in the provinces and Susa assemble to defend their lives on the thirteenth of Adar, obtain a second day in Susa at Esther's request, and refrain from taking plunder." ]

/-- Reading options for the fifty Old Testament historical passages, stating what
the Hebrew wording, grammar, and immediate context support and where readings divide. -/
def se2OTHistoryReadings : List ReadingOption :=
  [ -- =========================================================================
    -- I. Joshua Readings
    -- =========================================================================
    reading "R.SE2.JOSH.1.7-9.VOCATIONAL_FIDELITY"
      "SRC.SE2.JOSH.1.7-9"
      "Reciting the Torah scroll is joined to courage and careful action"
      "Joshua 1:7-8 links the repeated imperatives ḥăzaq weʾĕmaṣ ('be strong and resolute') to reciting (hāgāh) the scroll day and night so that Joshua observes all that is written and acts prudently (taśkīl) in his commission."
      "leadership.torahGroundedDiscernment"
      true,
    reading "R.SE2.JOSH.1.7-9.PROSPERITY_FORMULA_LIMIT"
      "SRC.SE2.JOSH.1.7-9"
      "The promise to make his way succeed belongs to Joshua's specific land commission"
      "The second-singular verbs taṣlīaḥ ('make your way succeed') and taśkīl in 1:8 address Joshua directly on the eve of crossing the Jordan (1:2-6). Reading them as an unconditional rule of personal wealth detaches the clause from that commission and clashes with Job and the lament psalms."
      "leadership.scopedCommissionNotProsperityFormula"
      true,

    reading "R.SE2.JOSH.2.1-21.PROTECTIVE_DECEPTION"
      "SRC.SE2.JOSH.2.1-21"
      "Rahab's misdirection and reciprocal ḥesed save the spies and her household"
      "Rahab hides the two spies, misdirects the king's messengers, confesses YHWH's rule in heaven and on earth (2:11), and asks for reciprocal ḥesed (2:12). The narrative rewards her act with a binding oath and spares her house without fault-finding."
      "ethics.lifeSavingDeceptionJustified"
      true,
    reading "R.SE2.JOSH.2.1-21.FAITH_DISTINGUISHED_FROM_FALSEHOOD"
      "SRC.SE2.JOSH.2.1-21"
      "Later citations commend Rahab's welcome and faith without endorsing falsehood"
      "Joshua 2 reports Rahab's untruth to the king's men without evaluating it directly, while Hebrews 11:31 and James 2:25 praise her for receiving and sending out the messengers in peace rather than presenting deception as a general rule."
      "ethics.commendedFaithNotEndorsedLying"
      true,

    reading "R.SE2.JOSH.5.13-15.NONPARTISAN_SOVEREIGNTY"
      "SRC.SE2.JOSH.5.13-15"
      "The figure's blunt negative declines Joshua's either-or question"
      "To Joshua's question ('Are you for us or for our adversaries?'), MT answers with lōʾ ('No') before the title śar-ṣəbāʾ-YHWH ('commander of YHWH's army') and the order to remove his sandal on holy ground, placing Israel itself under that authority."
      "warfare.godRefusesPartisanCapture"
      true,
    reading "R.SE2.JOSH.5.13-15.SUPREME_CAMPAIGN_COMMAND"
      "SRC.SE2.JOSH.5.13-15"
      "The title asserts supreme command over the siege rather than neutrality"
      "Read continuously into Joshua 6:2 ('I have given Jericho into your hand'), the commander takes charge above Joshua rather than declaring equal standing between Israel and Jericho; Old Greek omits lōʾ in 5:14 and moves straight to the title."
      "warfare.divineCommanderLeadsCampaign"
      true,

    reading "R.SE2.JOSH.6.17-25.JUDICIAL_BAN_SCOPED"
      "SRC.SE2.JOSH.6.17-25"
      "The Jericho ban is tied to one commanded city and excludes private plunder"
      "Joshua 6:17-19 designates Jericho and its contents as ḥērem devoted to YHWH, forbids Israelites from keeping spoil, and spares Rahab's entire household (6:25) after her confession and oath, scoping the act to this single command."
      "warfare.heremBoundedHistoricalJudgment"
      true,
    reading "R.SE2.JOSH.6.17-25.ANE_HYPERBOLIC_IDIOM"
      "SRC.SE2.JOSH.6.17-25"
      "Total-destruction pairs match Near Eastern battle-report idiom"
      "Paired extremes ('from man to woman, from young to old', 6:21) resemble Iron Age conquest inscriptions such as the Mesha Stele's use of ḥrm for decisive defeat, while Canaanite populations continue to appear later in Joshua and Judges."
      "warfare.heremHyperbolicRhetoric"
      true,
    reading "R.SE2.JOSH.6.17-25.UNRECONCILED_MORAL_TENSION"
      "SRC.SE2.JOSH.6.17-25"
      "The plain wording of 6:21 reports killing every inhabitant under divine command"
      "Taken literally, wayyaḥărīmū in 6:21 describes slaughtering men, women, young, and old with the sword under a command attributed to YHWH, standing in sharp tension with commands against shedding innocent blood and later prophetic and Gospel teaching on enemies."
      "warfare.heremUnreconciledEthicalTension"
      true,

    reading "R.SE2.JOSH.22.10-34.FACT_FINDING_DIPLOMACY"
      "SRC.SE2.JOSH.22.10-34"
      "Sending an inquiry delegation averts war among the tribes"
      "Although the western tribes muster at Shiloh over suspected maʿal (22:12, 16), they first send Phinehas and ten chiefs to question the eastern tribes; hearing the sworn explanation that the altar is only a witness (ʿēd, 22:27) ends the threat of war."
      "conflict.factFindingPreventsCivilWar"
      false,

    -- =========================================================================
    -- II. Judges Readings
    -- =========================================================================
    reading "R.SE2.JUDG.2.10-19.COMPASSIONATE_CYCLE"
      "SRC.SE2.JUDG.2.10-19"
      "YHWH raises deliverers out of pity for Israel's groaning"
      "Judges 2:18 links the raising of judges directly to YHWH being moved to pity (yinnāḥēm) by Israel's groaning (nəʾāqāh) under oppressors, even while 2:19 states that the people turned back to worse corruption after each judge died."
      "covenant.mercyAnswersGroaningInCycle"
      true,
    reading "R.SE2.JUDG.2.10-19.EDITORIAL_SCHEMA_TENSION"
      "SRC.SE2.JUDG.2.10-19"
      "The repeating summary pattern frays across the later judge narratives"
      "Judges 2:10-19 presents a regular sequence of apostasy, plunder, deliverance, and relapse, whereas the later accounts of Gideon, Jephthah, and Samson depart from that tidy pattern as the deliverers themselves grow divided and compromised."
      "historiography.cyclicalFrameSubvertedByPlot"
      true,

    reading "R.SE2.JUDG.4.4-10.FEMALE_COVENANT_AUTHORITY"
      "SRC.SE2.JUDG.4.4-10"
      "Deborah holds prophetic, judicial, and summoning authority in Israel without qualification"
      "Judges 4:4-5 identifies Deborah as a prophetess judging Israel to whom Israelites come up for mišpāṭ, and 4:6-7 depicts her summoning Barak with YHWH's command with no hint in the text that her office is unusual or improper."
      "leadership.womenAuthorizedInPropheticJudicialOffice"
      true,
    reading "R.SE2.JUDG.4.4-10.EXCEPTIONAL_CHARISMA_READING"
      "SRC.SE2.JUDG.4.4-10"
      "Barak's hesitation shifts the battle's honor into a woman's hand"
      "When Barak refuses to go unless Deborah accompanies him (4:8), Deborah answers that the road will not bring him glory because YHWH will sell Sisera into a woman's hand (4:9), which can be read as a wartime rebuke tied to a particular crisis rather than a general change in standing household or priestly roles."
      "leadership.exceptionalFemaleCharisma"
      true,

    reading "R.SE2.JUDG.6.11-24.CANDID_LAMENT_COMMISSIONED"
      "SRC.SE2.JUDG.6.11-24"
      "Gideon's blunt question about Midianite ruin is met with a commission and peace"
      "Gideon answers the greeting 'YHWH is with you' by asking why all this trouble has struck if YHWH is with them (6:13); YHWH responds not with condemnation but with a sending, a sign, and the assurance of šālōm (6:23-24)."
      "faith.honestQuestioningWelcomedInCall"
      false,

    reading "R.SE2.JUDG.11.29-40.TRAGIC_LITERAL_SACRIFICE"
      "SRC.SE2.JUDG.11.29-40"
      "The burnt-offering wording reports a literal sacrifice forbidden by Torah"
      "Jephthah uses the plain burnt-offering phrase wəhaʿălītihū ʿōlāh (11:31; Greek holokautōma), and 11:39 reports that he did to her according to his vow with no approval from YHWH, breaking explicit Torah bans on child sacrifice (Deuteronomy 12:31)."
      "ethics.jephthahVowIndictsRashHumanSacrifice"
      true,
    reading "R.SE2.JUDG.11.29-40.PERPETUAL_CONSECRATION"
      "SRC.SE2.JUDG.11.29-40"
      "A disjunctive reading of the waw points to lifelong unmarried dedication"
      "Taking the waw in 11:31 disjunctively ('shall belong to YHWH, or I will offer it as a burnt offering') reads 11:37-39, where the daughter weeps over her virginity (bətūlīm) and 'never knew a man', as lifelong unmarried service rather than slaughter."
      "ethics.jephthahVowCelibateDedication"
      true,
    reading "R.SE2.JUDG.11.29-40.DIVINE_SILENCE_CRITIQUE"
      "SRC.SE2.JUDG.11.29-40"
      "YHWH's silence after 11:29 contrasts sharply with the intervention in Genesis 22"
      "Although 11:29 states that the spirit of YHWH came upon Jephthah immediately before his vow, no messenger intervenes to stop him as in Genesis 22:11-12, leaving the daughter unnamed and the text silent on why no intervention comes."
      "theodicy.divineSilenceAtJephthahSacrifice"
      true,

    reading "R.SE2.JUDG.19.22-30.MORAL_BOTTOM_INDICTMENT"
      "SRC.SE2.JUDG.19.22-30"
      "The Gibeah crime indicts both the mob and the Levite and calls Israel to act"
      "Echoing the Sodom demand of Genesis 19 inside an Israelite town, the narrative reports the Levite thrusting his concubine outside (19:25) and closes with the three imperatives 'consider it, take counsel, and speak' (19:30), exposing wide moral breakdown."
      "justice.gibeahExposesTotalSocialCollapse"
      true,
    reading "R.SE2.JUDG.19.22-30.PATRIARCHAL_TRAUMA_CRITIQUE"
      "SRC.SE2.JUDG.19.22-30"
      "The narrative leaves the concubine unnamed and silent while triggering wider bloodshed"
      "Throughout Judges 19 the woman is never given a name or a spoken line, is handed out to protect a male guest, and after her death her dismemberment sets off civil slaughter and the seizure of women at Jabesh-gilead and Shiloh in Judges 20-21."
      "justice.unnamedVictimAndCompoundedViolence"
      true,

    -- =========================================================================
    -- III. Ruth Readings
    -- =========================================================================
    reading "R.SE2.RUTH.2.1-16.PROACTIVE_TORAH_SOLIDARITY"
      "SRC.SE2.RUTH.2.1-16"
      "Boaz goes beyond basic gleaning rules to protect and feed a foreign widow"
      "Extending the gleaning laws of Leviticus 19:9-10 and Deuteronomy 24:19, Boaz warns his young men not to touch Ruth, shares drink and grain with her, orders stalks pulled from the bundles, and prays for her shelter under YHWH's wings (2:12)."
      "economics.proactiveGleaningProtection"
      false,

    reading "R.SE2.RUTH.3.8-13.EMBODIED_REDEEMER_ETHICS"
      "SRC.SE2.RUTH.3.8-13"
      "Ruth turns Boaz's wing blessing into a concrete call to act as kinsman-redeemer"
      "By echoing Boaz's noun kānāp ('wing' in 2:12, 'garment corner' in 3:9), Ruth asks him to fulfill his own prayer through redemption; Boaz blesses her ḥesed and swears to honor the nearer kinsman's legal priority at dawn."
      "kinship.blessingTranslatedIntoLegalAction"
      true,
    reading "R.SE2.RUTH.3.8-13.PRECARIOUS_AGENCY_DOUBLE_ENTENDRE"
      "SRC.SE2.RUTH.3.8-13"
      "The nighttime idioms expose Ruth's vulnerability and limited legal leverage"
      "Ambiguous Hebrew phrases ('uncover the place of his feet', 'spread your garment corner') and Boaz's warning that no one know a woman came to the threshing floor (3:14) show how much risk Naomi and Ruth take to secure household survival."
      "kinship.precariousAgencyInPatriarchalOrder"
      true,

    reading "R.SE2.RUTH.4.1-17.INCLUSIVE_COVENANT_REDEMPTION"
      "SRC.SE2.RUTH.4.1-17"
      "Public redemption at the gate joins a Moabite widow to David's ancestry"
      "Uniting land redemption (Leviticus 25) with raising up the dead man's name (Deuteronomy 25) before ten elders, Ruth 4 incorporates a Moabite woman into the lineage of David, standing alongside the exclusion rule of Deuteronomy 23:3-6."
      "inclusion.moabiteRedeemedIntoDavidicLine"
      true,
    reading "R.SE2.RUTH.4.1-17.LEGAL_ACQUISITION_TENSION"
      "SRC.SE2.RUTH.4.1-17"
      "The gate formula uses acquisition language tied to a dead husband's estate"
      "Even though the Bethlehem women declare Ruth better than seven sons (4:15), Boaz's formal declaration uses qānītī ('I have acquired', 4:10) for both the land and Ruth in order to maintain Mahlon's name on his inheritance."
      "kinship.redemptionInsidePatriarchalLaw"
      true,

    -- =========================================================================
    -- IV. 1 Samuel Readings
    -- =========================================================================
    reading "R.SE2.1SAM.1.9-20.INTERIOR_LAMENT_AUTHENTICATED"
      "SRC.SE2.1SAM.1.9-20"
      "Hannah's silent prayer at Shiloh stands valid despite Eli's misreading"
      "Hannah speaks in her heart with moving lips and no audible voice (1:13); Eli assumes drunkenness until she states that she has poured out her soul before YHWH (1:15), after which Eli blesses her and YHWH remembers her (1:19)."
      "worship.silentLamentCorrectsClericalBias"
      false,

    reading "R.SE2.1SAM.2.1-10.PROGRAMMATIC_REVERSAL"
      "SRC.SE2.1SAM.2.1-10"
      "Hannah's hymn announces that YHWH breaks the strong and raises the poor"
      "Declaring that YHWH breaks warriors' bows and lifts the poor (dal) from the dust (2:4, 8), the poem opens 1 Samuel with reversals of human strength and status that are echoed later in Luke 1:46-55."
      "justice.divineReversalOfPowerHierarchies"
      true,
    reading "R.SE2.1SAM.2.1-10.MONARCHIC_REDACTION_READING"
      "SRC.SE2.1SAM.2.1-10"
      "The closing mention of YHWH's anointed king looks beyond the pre-monarchic setting"
      "Because 2:10 speaks of 'his king' and 'his anointed' (məšīḥō) before Israel has a king in the narrative, the closing line links the song to the coming monarchy of Saul and David introduced later in the book."
      "historiography.monarchicHymnFramingSamuel"
      true,

    reading "R.SE2.1SAM.2.12-17.22-25.CLERICAL_ABUSE_JUDICIAL_SENTENCE"
      "SRC.SE2.1SAM.2.12-17.22-25"
      "Persistent sanctuary wrongdoing brings a settled sentence on Eli's house"
      "Hophni and Phinehas take sacrificial meat by force, treat YHWH's offering with contempt (2:17), and in MT 2:22 lie with women serving at the tent entrance; reading kī-ḥāpēṣ YHWH lahămītām (2:25) as judicial finality links the sentence to their ongoing abuse."
      "accountability.clericalAbuseBringsJudicialSentence"
      true,
    reading "R.SE2.1SAM.2.12-17.22-25.DIVINE_HARDENING_TENSION"
      "SRC.SE2.1SAM.2.12-17.22-25"
      "The causal kī clause in 2:25 links their refusal to listen to YHWH's will to kill them"
      "In plain Hebrew syntax, 'they did not listen to their father's voice, because (kī) YHWH willed to put them to death' makes YHWH's decision the stated ground of their refusal, raising the same question of agency found in Exodus's hardening clauses."
      "agency.causalHardeningTensionIn1Sam2"
      true,

    reading "R.SE2.1SAM.15.1-23.OBEDIENCE_OVER_RITUAL"
      "SRC.SE2.1SAM.15.1-23"
      "Listening to YHWH's voice outweighs animal sacrifice brought from spared spoil"
      "Samuel's poetic reply in 15:22 ('to listen is better than sacrifice') rejects Saul's excuse that spared Amalekite animals were kept for worship, matching later prophetic pairings of obedience over sacrifice (Hosea 6:6; Amos 5:21-24; Micah 6:6-8)."
      "worship.obedienceOutweighsRitualSacrifice"
      true,
    reading "R.SE2.1SAM.15.1-23.AMALEK_HYPERBOLIC_WARFARE"
      "SRC.SE2.1SAM.15.1-23"
      "Later appearances of Amalekites point to stylized total-victory phrasing"
      "Although 15:7-8 reports that Saul struck down and put all the people under the ban, Amalekites still raid Ziklag in 1 Samuel 30:1 and appear in 1 Chronicles 4:43, showing that total-destruction phrasing can coexist with surviving populations."
      "warfare.amalekBanAsConventionalHyperbole"
      true,
    reading "R.SE2.1SAM.15.1-23.INFANT_KILLING_ETHICAL_CONFLICT"
      "SRC.SE2.1SAM.15.1-23"
      "Naming infants and nursing children in 15:3 resists soft harmonization"
      "1 Samuel 15:3 explicitly enumerates 'from infant to nursing child' (mēʿōlēl wəʿad-yōnēq) inside the spoken command attributed to YHWH, creating an acute conflict with laws protecting innocent life and forbidding punishment of children for ancestral guilt."
      "warfare.amalekCommandIrreconcilableWithChildEthics"
      true,

    reading "R.SE2.1SAM.25.14-35.MORAL_INTERVENTION_AVERTING_BLOODGUILT"
      "SRC.SE2.1SAM.25.14-35"
      "Abigail's intervention keeps David from shedding innocent blood in private vengeance"
      "Acting without Nabal's knowledge, Abigail intercepts David's four hundred armed men, warns him against a stumbling block of heart (mikšōl lēb, 25:31) and innocent blood, and receives his blessing for restraining him."
      "ethics.courageousInterventionPreventsVengeance"
      false,

    -- =========================================================================
    -- V. 2 Samuel Readings
    -- =========================================================================
    reading "R.SE2.2SAM.6.6-11.HOLINESS_BOUNDARY_BREACH"
      "SRC.SE2.2SAM.6.6-11"
      "Moving the ark on a cart broke the Torah rule against touching it"
      "Read alongside Numbers 4:15 (forbidding even Kohathites to touch holy things lest they die) and 1 Chronicles 15:13 (naming the neglect of carrying poles), placing the ark on an oxcart created the breach that ended in Uzzah's touch."
      "holiness.sacredProtocolBoundaryViolated"
      true,
    reading "R.SE2.2SAM.6.6-11.INSCRUTABLE_DISPROPORTIONATE_DREAD"
      "SRC.SE2.2SAM.6.6-11"
      "Uzzah's instant death for steadying the ark leaves David angry and afraid"
      "2 Samuel 6:7 gives only the obscure phrase ʿal-haššal without blaming the cart, and 6:8-9 records David's own anger (wayyiḥar lədāwid) and fear, portraying the ark's lethal holiness without explaining Uzzah's motive."
      "theodicy.numinousLethalityResistsRationalization"
      true,

    reading "R.SE2.2SAM.11.1-27.ROYAL_POWER_COERCION"
      "SRC.SE2.2SAM.11.1-27"
      "The verb sequence in 11:4 and Uriah's killing depict royal taking and murder"
      "The verb chain 'sent', 'took', 'lay with' (11:4) directed at a subordinate soldier's wife, followed by orders to Joab to leave Uriah exposed in battle (11:15) and Nathan's stolen-lamb parable in 2 Samuel 12, grounds the verdict in 11:27 that the deed was evil in YHWH's eyes."
      "power.royalSexualCoercionAndStateMurder"
      true,
    reading "R.SE2.2SAM.11.1-27.NARRATIVE_RETICENCE_ON_AGENCY"
      "SRC.SE2.2SAM.11.1-27"
      "The narrative leaves Bathsheba's inner response unstated while holding David guilty"
      "Unlike Tamar's explicit protest in 2 Samuel 13:12-13, 2 Samuel 11 records neither refusal nor consent from Bathsheba, centering the action verbs on David's sending and taking and placing the verdict of 11:27 squarely on what David did."
      "hermeneutics.narrativeReticenceWithRoyalCulpability"
      true,

    reading "R.SE2.2SAM.13.1-22.VICTIM_WITNESS_AND_ROYAL_NEGLECT"
      "SRC.SE2.2SAM.13.1-22"
      "Tamar names the assault an outrage in Israel while David fails to punish his son"
      "Tamar calls the act nəbālāh (13:12) and mourns openly rather than staying silent, while David grows angry without acting (with 4QSam^a and LXX 13:21 adding that he would not grieve Amnon because he loved his firstborn), setting up Absalom's later killing of Amnon."
      "justice.unprosecutedSexualViolenceDestroysHouse"
      true,
    reading "R.SE2.2SAM.13.1-22.MARRIAGE_PLEA_INTERPRETIVE_DEBATE"
      "SRC.SE2.2SAM.13.1-22"
      "Tamar's plea to speak to the king can be read as stalling or as invoking royal custom"
      "Tamar's words in 13:13 ('speak to the king, for he will not withhold me from you') either serve as a desperate attempt to escape immediate assault or presuppose that royal half-sibling marriage was practiced despite Leviticus 18:9."
      "law.tamarPleaStallingVsRoyalCustom"
      true,

    reading "R.SE2.2SAM.21.1-14.TREATY_JUSTICE_VS_INDIVIDUAL_LIABILITY"
      "SRC.SE2.2SAM.21.1-14"
      "Redressing the broken Gibeonite oath clashes with the rule against executing descendants"
      "Although 21:1 links the famine to Saul's breach of Israel's oath to the Gibeonites (Joshua 9), handing over seven of Saul's sons and grandsons stands in direct tension with Deuteronomy 24:16 and Ezekiel 18:20, which forbid putting children to death for a father's sin."
      "justice.treatyVindicationClashesWithIndividualGuilt"
      true,
    reading "R.SE2.2SAM.21.1-14.RIZPAH_PROTEST_AND_POLITICAL_PURGE"
      "SRC.SE2.2SAM.21.1-14"
      "Rizpah's vigil precedes burial of Saul's house and the return of rain"
      "The narrative does not report God answering entreaty for the land immediately after the seven executions; only after Rizpah guards the bodies from barley harvest until the rains and David buries Saul's, Jonathan's, and the seven men's bones does 21:14 state that God heeded prayer for the land."
      "justice.rizpahVigilChallengesStateExecution"
      true,
    reading "R.SE2.2SAM.21.1-14.CORPORATE_BLOODGUILT_HORIZON"
      "SRC.SE2.2SAM.21.1-14"
      "The phrase 'house of bloodguilt' reflects corporate household liability"
      "The oracle in 21:1 places bloodguilt on 'Saul and on the house of bloodguilt' (bēt haddāmīm) until expiation (kāpar, 21:3) is made, reflecting household-wide liability for a broken treaty oath in contrast to later individual-liability statutes."
      "law.archaicCorporateBloodguiltLaterRevised"
      true,

    reading "R.SE2.2SAM.24.1-17.INCITEMENT_THEODICY_PROBLEM"
      "SRC.SE2.2SAM.24.1-17"
      "YHWH's incitement and the death of seventy thousand provoke David's own protest"
      "2 Samuel 24:1 names YHWH as subject of wayyāset ('incited'), yet 24:15 reports seventy thousand people dying by plague; David himself protests in 24:17 ('I alone have sinned' and 'these sheep, what have they done?'), and 1 Chronicles 21:1 changes the subject of wayyāset to śāṭān."
      "theodicy.divineIncitementAndCollectivePlague"
      true,
    reading "R.SE2.2SAM.24.1-17.CORPORATE_GUILT_AND_SHEPHERD_INTERCESSION"
      "SRC.SE2.2SAM.24.1-17"
      "Existing anger against Israel frames 24:1 while David asks the strike to fall on himself"
      "Because 24:1 opens with YHWH's anger burning 'again against Israel' before David is incited, one reading locates prior unspoken guilt in the nation, while David's plea in 24:17 ('let your hand be against me and my father's house') intercedes for the people."
      "leadership.kingAbsorbsGuiltForFlock"
      true,

    -- =========================================================================
    -- VI. 1 Kings Readings
    -- =========================================================================
    reading "R.SE2.1KGS.3.5-14.LISTENING_HEART_WISDOM"
      "SRC.SE2.1KGS.3.5-14"
      "Solomon asks for a listening heart to judge the people and discern good from evil"
      "The request for a lēb šōmēaʿ (3:9) defines royal wisdom around hearing legal cases (mišpāṭ, 3:11) rather than long life, riches, or enemies' deaths, while 3:14 conditions lengthened days on keeping YHWH's statutes and commands."
      "governance.wisdomAsListeningJudicialHeart"
      false,

    reading "R.SE2.1KGS.12.1-19.SERVANT_LEADERSHIP_AND_SECESSION"
      "SRC.SE2.1KGS.12.1-19"
      "Refusing the elders' counsel to serve the people triggers northern secession"
      "The elders urge Rehoboam to be a servant (ʿebed, 12:7) to the assembly by easing Solomon's heavy yoke; his threat to add weight and discipline with scorpions leads the northern tribes to reject David's house."
      "governance.oppressionTriggersLegitimateFracture"
      true,
    reading "R.SE2.1KGS.12.1-19.PROVIDENTIAL_TURNING_DEBATE"
      "SRC.SE2.1KGS.12.1-19"
      "Calling Rehoboam's refusal a sibbāh from YHWH joins human choice with prophetic fulfillment"
      "1 Kings 12:15 states that the king did not listen because it was a turn of events (sibbāh) from YHWH to fulfill Ahijah's word (11:29-39), holding Rehoboam's harsh speech together with divine purpose without explaining how the two causes interact."
      "providence.divineTurningThroughHumanFolly"
      true,

    reading "R.SE2.1KGS.17.8-24.GRACE_ACROSS_BORDERS"
      "SRC.SE2.1KGS.17.8-24"
      "YHWH feeds a foreign widow and restores her son's life in Sidonian territory"
      "Sending Elijah to Zarephath in Sidon shows YHWH sustaining flour, oil, and a child's breath (nepeš, 17:21-22) outside Israel's borders, leading the widow to confess that YHWH's word in Elijah's mouth is truth (ʾĕmet, 17:24; cited in Luke 4:25-26)."
      "inclusion.divineCareInForeignHeartland"
      false,

    reading "R.SE2.1KGS.21.1-24.WEAPONIZED_LAW_AS_STATE_MURDER"
      "SRC.SE2.1KGS.21.1-24"
      "Ancestral land law limits the king, and Naboth's rigged trial is indicted as murder"
      "Naboth refuses sale on the ground of his fathers' inheritance (naḥălāh, 21:3); Jezebel uses a proclaimed fast and two false witnesses to have him stoned, and Elijah charges Ahab directly with murder and seizure (hărāṣaḥtā wəgam-yārāštā, 21:19)."
      "justice.weaponizedLegalismIndictedAsMurder"
      false,

    reading "R.SE2.1KGS.22.5-28.PUBLIC_DISCLOSURE_EXPOSES_SYCOPHANCY"
      "SRC.SE2.1KGS.22.5-28"
      "Micaiah tells Ahab the lying-spirit vision openly before the battle"
      "Ahab already says he hates Micaiah for never prophesying good (22:8), and Micaiah discloses the heavenly-council scene to Ahab's face before battle (22:19-23), yet Ahab jails Micaiah and still follows the four hundred prophets."
      "prophecy.disclosedVisionExposesCourtFlattery"
      true,
    reading "R.SE2.1KGS.22.5-28.DIVINE_VERACITY_TENSION"
      "SRC.SE2.1KGS.22.5-28"
      "YHWH's imperative to the lying spirit stands in tension with texts denying divine deceit"
      "YHWH's direct command in 22:22 ('you shall entice him and succeed; go out and do so') creates clear tension with passages stating that God does not lie or deceive (Numbers 23:19; Titus 1:2; James 1:13), unless read as handing Ahab over to falsehood he already chose."
      "theology.lyingSpiritChallengesDivineVeracity"
      true,
    reading "R.SE2.1KGS.22.5-28.IRONIC_PROPHETIC_PARABLE"
      "SRC.SE2.1KGS.22.5-28"
      "The heavenly throne scene mirrors the two kings sitting before four hundred prophets"
      "Micaiah's picture of YHWH enthroned hearing proposals from spirits directly parallels Ahab and Jehoshaphat seated on thrones at Samaria's gate consulting four hundred prophets (22:10), allowing the vision to be read as a pointed prophetic figure rather than a literal report of angelic counsel."
      "hermeneutics.heavenlyCouncilAsPropheticSatire"
      true,

    -- =========================================================================
    -- VII. 2 Kings Readings
    -- =========================================================================
    reading "R.SE2.2KGS.2.23-25.BETHEL_COVENANT_HOSTILITY"
      "SRC.SE2.2KGS.2.23-25"
      "The jeering crowd outside Bethel meets the wild-beast curse of Leviticus 26"
      "Because nəʿārīm can refer to young men (compare 1 Kings 3:7; 12:8) and Bethel was northern Israel's calf-shrine city, the scene can be read as a hostile crowd mocking Elijah's ascent ('go up!') and incurring the wild-animal sanction of Leviticus 26:22."
      "prophecy.bethelMockeryMeetsCovenantSanction"
      true,
    reading "R.SE2.2KGS.2.23-25.DISPROPORTIONATE_VIOLENCE_CRITIQUE"
      "SRC.SE2.2KGS.2.23-25"
      "Calling bears on forty-two boys over a baldness taunt appears starkly disproportionate"
      "Pairing nəʿārīm qəṭannīm with yəlādīm (rendered 'small boys' and 'children' in LXX) points plainly to young boys, making the lethal mauling over a taunt appear harshly disproportionate and directly opposed to Jesus' rebuke against calling down fire in Luke 9:54-55."
      "ethics.elishaBearsDisproportionateToTaunt"
      true,
    reading "R.SE2.2KGS.2.23-25.UNENDORSED_POWER_REPORT"
      "SRC.SE2.2KGS.2.23-25"
      "The terse report records the force of a prophet's curse without praising Elisha's anger"
      "The three verses add no narrator approval of Elisha's curse, allowing a distinction between reporting the dangerous power attached to a prophet's word and endorsing his severity (compare the criticism of Elisha in b. Sotah 47a)."
      "prophecy.narratedCurseWithoutMoralApproval"
      true,

    reading "R.SE2.2KGS.4.1-7.DEBT_BONDAGE_RELIEF"
      "SRC.SE2.2KGS.4.1-7"
      "Borrowed neighbor vessels and multiplied oil rescue two sons from debt bondage"
      "Answering the widow's outcry (ṣāʿăqāh, 4:1) against a creditor coming to enslave her sons, Elisha directs her to borrow empty jars from neighbors so that her one flask of oil clears the debt (nišyēk, 4:7) and leaves a surplus to live on."
      "economics.solidarityPreventsChildDebtBondage"
      false,

    reading "R.SE2.2KGS.6.15-23.CAPTIVE_MERCY_COUNTER_NORM"
      "SRC.SE2.2KGS.6.15-23"
      "Elisha forbids killing captured raiders and feeds them instead, ending the raids"
      "Answering Israel's king with 'You shall not strike them' (6:22), Elisha orders bread, water, and a great feast before sending the Arameans home, after which raiding bands stop entering Israel (6:23; compare Proverbs 25:21-22 and Romans 12:20)."
      "warfare.enemyHospitalityReplacesPrisonerSlaughter"
      true,
    reading "R.SE2.2KGS.6.15-23.CUSTOMARY_AND_LIMITED_EFFECT"
      "SRC.SE2.2KGS.6.15-23"
      "Elisha's question appeals to captive custom and yields only a brief pause before siege"
      "Elisha's question ('Would you strike those you took with sword and bow?', 6:22) either appeals to customary sparing of captives or notes that the king did not capture them by force; in the very next verse (6:24) Ben-hadad marches to besiege Samaria."
      "warfare.restraintScopedAndGeopoliticallyTemporary"
      true,

    reading "R.SE2.2KGS.17.7-23.COVENANT_SELF_INDICTMENT"
      "SRC.SE2.2KGS.17.7-23"
      "The narrator attributes Samaria's fall to Israel's own breach of covenant rather than divine defeat"
      "Listing worship of other gods, passing children through fire (17:17), and ignoring prophetic warnings (17:13), while adding Judah's own guilt (17:19), the passage explains Assyrian exile as Israel's covenant breach rather than YHWH's weakness."
      "historiography.exileDiagnosedAsSelfInflictedFailure"
      true,
    reading "R.SE2.2KGS.17.7-23.SOUTHERN_DEUTERONOMISTIC_POLEMIC"
      "SRC.SE2.2KGS.17.7-23"
      "The indictment judges northern Israel from Judah's single-sanctuary standard"
      "2 Kings 17 condenses two centuries of northern political history and Assyrian expansion into a single indictment measured against Judah's central-sanctuary standard and Jeroboam's shrines at Bethel and Dan."
      "historiography.southernPolemicSimplifiesNorthernHistory"
      true,

    reading "R.SE2.2KGS.22.8-20.PROPHETESS_AUTHENTICATES_TORAH"
      "SRC.SE2.2KGS.22.8-20"
      "Jerusalem's highest officials seek and accept Huldah's oracle on the found scroll"
      "Hilkiah the high priest and royal scribes go directly to Huldah the prophetess (22:14), whose 'Thus says YHWH' confirms the warnings of the scroll and commends Josiah's humble weeping (22:19)."
      "canon.femaleProphetAuthenticatesWrittenTorah"
      true,
    reading "R.SE2.2KGS.22.8-20.MEGIDDO_PEACE_ORACLE_TENSION"
      "SRC.SE2.2KGS.22.8-20"
      "Huldah's promise of burial 'in peace' clashes with Josiah's violent death at Megiddo"
      "2 Kings 22:20 promises Josiah will be gathered to his grave in peace, yet 23:29 reports Pharaoh Neco killing him at Megiddo; the tension is resolved either by tying 'in peace' strictly to the next clause ('your eyes will not see the disaster on this place') or by reading 22:20 as an unedited oracle spoken before 609 BCE."
      "prophecy.peacePromiseVsMegiddoDeathTension"
      true,

    -- =========================================================================
    -- VIII. 1 Chronicles Readings
    -- =========================================================================
    reading "R.SE2.1CHR.16.8-36.COVENANT_AND_UNIVERSAL_PRAISE"
      "SRC.SE2.1CHR.16.8-36"
      "The composite psalm joins Israel's sworn covenant memory to praise among the nations"
      "Combining Psalms 105, 96, and 106 and changing 16:15 to the plural imperative zikrū ('remember his covenant forever'), the liturgy links Israel's ancestral promise to declaring YHWH's deeds among all peoples (16:8, 24)."
      "worship.particularCovenantMeetsUniversalPraise"
      false,

    reading "R.SE2.1CHR.17.1-15.THEOCRATIC_MESSIANIC_REFRAMING"
      "SRC.SE2.1CHR.17.1-15"
      "Changing 'your kingdom' to 'my house and my kingdom' anchors the promise in YHWH's reign"
      "Where 2 Samuel 7:16 speaks of 'your house and your kingdom', 1 Chronicles 17:14 reads 'my house and my kingdom' (bəbētī ūbəmalkūtī), placing the promised heir inside YHWH's own enduring rule even in an era without a Judean king."
      "covenant.davidicPromiseRecastAsDivineKingdom"
      true,
    reading "R.SE2.1CHR.17.1-15.IDEALIZING_CHRONICLES_EDIT"
      "SRC.SE2.1CHR.17.1-15"
      "Omitting the discipline clause of 2 Samuel 7:14 presents an idealized royal heir"
      "Side-by-side with 2 Samuel 7:14 ('when he commits iniquity I will discipline him with the rod of men'), 1 Chronicles 17:13 drops the conditional warning altogether, editing the earlier wording to present Solomon without fault."
      "historiography.selectiveOmissionIdealizesDynasty"
      true,

    reading "R.SE2.1CHR.21.1-17.PRIMARY_SECONDARY_CAUSATION"
      "SRC.SE2.1CHR.21.1-17"
      "2 Samuel 24:1 and 1 Chronicles 21:1 can be read as two levels of causation"
      "By analogy with Job 1-2, one reading coordinates YHWH's overarching permission in 2 Samuel 24:1 with an adversary's direct provocation in 1 Chronicles 21:1, assigning the immediate incitement to śāṭān under divine rule."
      "providence.primaryPermissionAndSecondaryAdversary"
      true,
    reading "R.SE2.1CHR.21.1-17.INNER_BIBLICAL_THEODICY_REVISION"
      "SRC.SE2.1CHR.21.1-17"
      "1 Chronicles 21:1 swaps the subject of wayyāset so YHWH does not directly incite David"
      "Comparing the identical Hebrew clause wayyāset ʾet-dāwid ('incited David') in 2 Samuel 24:1 and 1 Chronicles 21:1 shows Chronicles replacing YHWH with śāṭān rather than attributing direct incitement of sin to God."
      "theodicy.chroniclerRevisesDivineIncitement"
      true,
    reading "R.SE2.1CHR.21.1-17.ANARTHROUS_HUMAN_ADVERSARY"
      "SRC.SE2.1CHR.21.1-17"
      "Without the definite article, śāṭān may denote a human military opponent"
      "Unlike haśśāṭān ('the accuser') with the article in Job 1-2 and Zechariah 3, anarthrous śāṭān elsewhere names a human political or military adversary (1 Kings 11:14, 23, 25), allowing 21:1 to refer to an earthly foe provoking a military census."
      "philology.anarthrousSatanAsEarthlyOpponent"
      true,

    reading "R.SE2.1CHR.22.7-10.BLOODSHED_MORAL_CRITIQUE"
      "SRC.SE2.1CHR.22.7-10"
      "Withholding the temple from David links war bloodshed to unfitness for a house of peace"
      "Repeating twice that David 'shed much blood' before YHWH (22:8) and assigning the house to an ʾīš mənūḥāh ('man of rest') named šəlōmōh (echoing šālōm, 22:9), Chronicles sets military bloodshed apart from building the sanctuary."
      "warfare.bloodshedIncompatibleWithHouseOfPeace"
      true,
    reading "R.SE2.1CHR.22.7-10.RITUAL_VOCATION_DIVISION"
      "SRC.SE2.1CHR.22.7-10"
      "The restriction marks ritual blood-defilement and distinct royal roles rather than condemning David's wars"
      "Because Chronicles elsewhere credits YHWH with giving David victory in battle (1 Chronicles 18-20), 22:8 can be read as cultic incompatibility and a division of work between a warrior king and an heir who builds in peace."
      "worship.ritualPurityAndVocationalDivision"
      true,

    -- =========================================================================
    -- IX. 2 Chronicles Readings
    -- =========================================================================
    reading "R.SE2.2CHR.15.1-7.RECIPROCAL_REFORM_SUMMONS"
      "SRC.SE2.2CHR.15.1-7"
      "Azariah links Israel's stability to seeking YHWH, teaching priests, and Torah"
      "Azariah connects past disorder to being without true God, teaching priest (kōhēn mōreh), or Torah (15:3), telling Asa and Judah that YHWH is found by those who seek him (tidrəšuhū, 15:2) and that their work has a reward (śākār, 15:7)."
      "covenant.seekingAndTorahInstructionRestoreOrder"
      true,
    reading "R.SE2.2CHR.15.1-7.IMMEDIATE_RETRIBUTION_LIMIT"
      "SRC.SE2.2CHR.15.1-7"
      "The conditional reward promise in 15:2 and 15:7 does not hold as an exceptionless rule"
      "Azariah promises clear reciprocity ('if you seek him he will be found; there is reward for your work', 15:2, 7), yet reading those words as a mechanical guarantee clashes with Job, Ecclesiastes, and Lamentations on unmerited suffering."
      "theodicy.chroniclesRetributionBalancedByWisdom"
      true,

    reading "R.SE2.2CHR.19.5-11.IMPARTIAL_JUDICIARY_AND_SEPARATION"
      "SRC.SE2.2CHR.19.5-11"
      "Jehoshaphat bars injustice, partiality, and bribes and divides religious and royal cases"
      "Echoing Deuteronomy 10:17, 19:6-7 grounds judging for YHWH in the absence of injustice (ʿawlāh), partiality (maśśōʾ pānīm), and bribes (šōḥad) in God, while 19:11 assigns YHWH's matters to the chief priest and the king's matters to a royal governor."
      "justice.impartialCourtsAndJurisdictionSeparation"
      false,

    reading "R.SE2.2CHR.28.8-15.WARTIME_CAPTIVE_EMANCIPATION"
      "SRC.SE2.2CHR.28.8-15"
      "Oded cites the victors' own guilt to halt enslaving Judean kin and require their care"
      "Oded asks northern Israel's troops whether they do not have offenses (ʾăšāmōt) of their own against YHWH (28:10); four Ephraimite chiefs then block enslavement and use the spoil to clothe, shoe, feed, anoint, and return the captives to Jericho (28:15)."
      "warfare.humanitarianEmancipationOfWarCaptives"
      false,

    reading "R.SE2.2CHR.36.14-23.OPEN_ENDED_RESTORATION_AND_LAND_SABBATH"
      "SRC.SE2.2CHR.36.14-23"
      "Chronicles links exile to ignored compassion and land Sabbaths and ends on an open jussive"
      "Connecting YHWH's compassion in sending messengers (ḥāmal, 36:15) and the land making up its missed Sabbath years (šabbətōtēhā, 36:21; Leviticus 26:34-35) with the closing jussive wəyāʿal ('let him go up!', 36:23), the book ends with an open call to return."
      "eschatology.tanakhClosesWithOpenReturnSummons"
      true,
    reading "R.SE2.2CHR.36.14-23.PERSIAN_IMPERIAL_ACCOMMODATION"
      "SRC.SE2.2CHR.36.14-23"
      "Cyrus's statement about all earthly kingdoms aligns restoration with Persian rule"
      "Placing the declaration 'all the kingdoms of the earth YHWH the God of heaven has given me' in Cyrus's mouth (36:23) frames temple rebuilding within Persian royal authority, standing in sharp contrast with Nehemiah 9:36-37's lament over being slaves to foreign kings."
      "politics.imperialLegitimationTensionInChronicles"
      true,

    -- =========================================================================
    -- X. Ezra Readings
    -- =========================================================================
    reading "R.SE2.EZRA.1.1-4.PROVIDENCE_THROUGH_FOREIGN_RULER"
      "SRC.SE2.EZRA.1.1-4"
      "YHWH stirs a Persian king to authorize voluntary return and freewill support"
      "Opening with hēʿīr YHWH ('YHWH stirred up the spirit of Cyrus', 1:1) to fulfill Jeremiah's word, the edict leaves return voluntary ('whoever is among you', 1:3) and invites neighbors to assist with silver, goods, and freewill offerings (nədābāh, 1:4)."
      "providence.foreignRulerInstrumentOfRestoration"
      true,
    reading "R.SE2.EZRA.1.1-4.LITERARY_FRAMING_VS_ARCHIVAL_EDICT"
      "SRC.SE2.EZRA.1.1-4"
      "Ezra 1's Hebrew proclamation differs in wording from Ezra 6's Aramaic record and Persian inscriptions"
      "While the Akkadian Cyrus Cylinder corroborates Persian support for restoring local cults (crediting Marduk), Ezra 1:2-4 expresses the decree in Yahwistic Hebrew idiom that differs from the shorter Aramaic administrative memorandum quoted in Ezra 6:3-5."
      "historiography.judeanTheologicalFramingOfPersianPolicy"
      true,

    reading "R.SE2.EZRA.3.10-13.MINGLED_GRIEF_AND_RENEWAL"
      "SRC.SE2.EZRA.3.10-13"
      "Loud weeping by elders who saw the first temple stands unhidden beside joyful shouting"
      "Because the people cannot distinguish the joyful shout (tərūʿat haśśimḥāh) from the sound of weeping (bəkī, 3:13), the report keeps older returnees' grief over the destroyed first temple side by side with younger builders' celebration."
      "community.renewalCoexistsWithHonestLament"
      false,

    reading "R.SE2.EZRA.10.1-17.ETHICAL_AND_CANONICAL_CRITIQUE"
      "SRC.SE2.EZRA.10.1-17"
      "Sending away wives and their children goes beyond Deuteronomy 7:3 and draws internal dissent"
      "Deuteronomy 7:3 forbids future marriages with seven named Canaanite nations without ordering retroactive dismissal of existing wives and children (wəhannōlād mēhem, 10:3); YHWH gives no direct command here, 10:15 names four men who opposed the measure, and Ruth, Malachi 2:14-16, and 1 Corinthians 7:12-14 stand in tension with it."
      "ethics.forcedExpulsionContestedWithinCanon"
      true,
    reading "R.SE2.EZRA.10.1-17.EXISTENTIAL_SURVIVAL_BOUNDARY"
      "SRC.SE2.EZRA.10.1-17"
      "The assembly acts out of fear that intermarriage will repeat the idolatry blamed for exile"
      "Following Ezra's confession that past unfaithfulness brought Babylonian ruin (9:6-15), Shecaniah and the assembly invoke 'hope for Israel' (10:2) and treat strict separation from 'the peoples of the land' as necessary to guard the returned community."
      "history.postExilicSurvivalBoundaryMotivation"
      true,
    reading "R.SE2.EZRA.10.1-17.ELITE_POWER_AND_EXCLUSION_CRITIQUE"
      "SRC.SE2.EZRA.10.1-17"
      "Defining 'the peoples of the land' as outsiders excludes local Judeans and leaves the women silent"
      "Because 'peoples of the land' (ʿammē hāʾāreṣ, 10:2, 11) could include local Yahwists who had remained in Judah during exile, separating from them under the phrase 'holy seed' (9:2) concentrates standing among the returned exiles while giving the dismissed women and children no voice in the assembly."
      "power.purityIdeologyUsedForSocioPoliticalExclusion"
      true,

    -- =========================================================================
    -- XI. Nehemiah Readings
    -- =========================================================================
    reading "R.SE2.NEH.2.11-20.PRUDENT_CIVIC_MOBILIZATION"
      "SRC.SE2.NEH.2.11-20"
      "Nehemiah inspects the ruins firsthand, states the distress plainly, and unites reliance on God with work"
      "Nehemiah inspects the broken walls himself by night (śōbēr, 2:13), names the city's distress candidly to the leaders ('you see the trouble we are in', 2:17), and joins trust in God with action ('the God of heaven will give us success, and we his servants will rise and build', 2:20)."
      "leadership.empiricalAssessmentAndCollectiveAction"
      true,
    reading "R.SE2.NEH.2.11-20.POLITICAL_BOUNDARY_EXCLUSION"
      "SRC.SE2.NEH.2.11-20"
      "Nehemiah's flat denial of any share in Jerusalem hardens regional exclusion"
      "Telling Sanballat, Tobiah, and Geshem they have 'no portion, legal right, or memorial in Jerusalem' (2:20) guards the wall project from hostile governors yet also bars Samarian and Ammonite neighbors from civic or religious participation."
      "community.wallRebuildingHardensRegionalBoundaries"
      true,

    reading "R.SE2.NEH.8.1-12.INCLUSIVE_INTERPRETED_SCRIPTURE"
      "SRC.SE2.NEH.8.1-12"
      "Torah is read aloud and explained to men, women, and youths and issues in shared food"
      "Gathering men, women, and all able to understand (8:2), Ezra and the Levites read clearly and give the sense (məpōrāš wəśōm śekel, 8:8), and Nehemiah redirects the crowd's weeping into joyful feasting and sending portions to those with nothing prepared (8:10)."
      "scripture.inclusiveAccessibleReadingProducesGenerosity"
      true,
    reading "R.SE2.NEH.8.1-12.MEPORASH_TRANSLATION_DEBATE"
      "SRC.SE2.NEH.8.1-12"
      "The participle məpōrāš in 8:8 can mean oral Aramaic translation or clear Hebrew explanation"
      "The cognate Aramaic məpāraš in Ezra 4:18 and rabbinic reading in b. Megillah 3a point to translating Hebrew aloud into Aramaic for hearers, whereas the immediate pairing with śōm śekel ('giving the sense') also fits distinct Hebrew reading with section-by-section explanation."
      "philology.meporashTranslationVsExposition"
      true,

    reading "R.SE2.NEH.9.6-37.PENITENTIAL_HISTORICAL_THEODICY"
      "SRC.SE2.NEH.9.6-37"
      "The confession owns Israel's repeated guilt while appealing to a 'God of pardons'"
      "Setting Israel's rebellions beside the title ʾĕlōah səlīḥōt ('God of pardons', 9:17) and declaring 'you are righteous' and 'we have acted wickedly' (9:33), the Levites hold together confession of past wrongdoing and appeal for present mercy."
      "theology.penitentialConfessionAndGodOfPardons"
      true,
    reading "R.SE2.NEH.9.6-37.UNRESOLVED_IMPERIAL_SUBJUGATION"
      "SRC.SE2.NEH.9.6-37"
      "The closing lament states plainly that return has not ended servitude to foreign kings"
      "Closing with 'today we are slaves (ʿăbādīm)' and 'kings rule over our bodies and livestock at their pleasure' (9:36-37), Nehemiah 9 presents Persian taxation and rule as heavy distress in sharp contrast with Cyrus's favorable decree in Ezra 1."
      "politics.returnDoesNotEndImperialSubjugation"
      true,

    -- =========================================================================
    -- XII. Esther Readings
    -- =========================================================================
    reading "R.SE2.ESTH.1.10-22.SATIRE_OF_PATRIARCHAL_AUTOCRACY"
      "SRC.SE2.ESTH.1.10-22"
      "The banquet episode contrasts a king unable to summon his queen with a vast edict over every house"
      "A king ruling 127 provinces fails to make his queen appear at a drinking party, and his alarmed advisors publish Vashti's refusal across every language to decree that every man be master (śōrēr, 1:22) in his own house, highlighting the disproportion between royal power and household decree."
      "power.satireOfInsecurePatriarchalEmpire"
      true,
    reading "R.SE2.ESTH.1.10-22.PROVIDENTIAL_NARRATIVE_CATALYST"
      "SRC.SE2.ESTH.1.10-22"
      "Vashti's removal sets in motion the search that brings Esther to the palace"
      "Because MT neither states Vashti's motive nor praises or blames her, 1:10-22 functions directly in the plot to vacate the queen's place and open the way for Esther's accession in Esther 2 before Haman's edict."
      "providence.vashtiDepositionSetsStageForDeliverance"
      true,

    reading "R.SE2.ESTH.3.1-15.ANATOMY_OF_GENOCIDAL_SCAPEGOATING"
      "SRC.SE2.ESTH.3.1-15"
      "Haman turns one man's refusal into a paid royal edict to destroy an entire people"
      "Haman expands Mordecai's single act into an accusation against all Jews ('their laws are different from every people', 3:8), backs it with ten thousand talents of silver, and sits drinking with the king while Susa is thrown into confusion (3:15)."
      "justice.anatomyOfStateSponsoredScapegoating"
      true,
    reading "R.SE2.ESTH.3.1-15.MOTIVE_AMBIGUITY_CONSCIENCE_VS_FEUD"
      "SRC.SE2.ESTH.3.1-15"
      "MT's brief notice of Mordecai's motive leaves open religious refusal or ancestral enmity"
      "While Greek Addition C adds Mordecai's prayer refusing prostration to reserve worship for God alone, MT notes only that he said he was a Jew (3:4) while identifying Haman as an Agagite (3:1) and Mordecai as a descendant of Kish (2:5; compare 1 Samuel 15)."
      "ethics.mordecaiRefusalConscienceVsAncestralFeud"
      true,

    reading "R.SE2.ESTH.8.7-17.9.1-16.CONSTRAINED_SELF_DEFENSE"
      "SRC.SE2.ESTH.8.7-17.9.1-16"
      "Under irrevocable Persian law, the counter-edict authorizes armed defense without plunder"
      "Because an edict sealed with the king's ring cannot be revoked (8:8), 8:11 authorizes Jews to assemble and stand for their lives (ʿāmad ʿal-nepeš) against attacking forces (haṣṣārīm), and 9:10, 9:15, and 9:16 repeat three times that they laid no hand on the plunder (bizzāh)."
      "warfare.constrainedSelfDefenseWithoutPlunder"
      true,
    reading "R.SE2.ESTH.8.7-17.9.1-16.VENGEFUL_EXCESS_CRITIQUE"
      "SRC.SE2.ESTH.8.7-17.9.1-16"
      "A second day of killing in Susa, impaling dead sons, and 75,000 slain go beyond immediate defense"
      "Esther's request for a second day of fighting in Susa and public hanging of Haman's ten already-dead sons (9:13-14), alongside MT's report of 75,000 killed in the provinces (9:16), extends beyond halting an attack on the thirteenth of Adar."
      "warfare.purimViolenceExceedsSelfDefense"
      true,
    reading "R.SE2.ESTH.8.7-17.9.1-16.DIASPORA_CARNIVALESQUE_HYPERBOLE"
      "SRC.SE2.ESTH.8.7-17.9.1-16"
      "The total reversal idiom and divergent MT and LXX totals point to stylized exaggeration"
      "The exact mirroring of 3:13's wording in 8:11, the reversal marker wənahăpōk hūʾ ('the very opposite happened', 9:1), and the gap between MT's 75,000 and LXX's 15,000 in 9:16 point to stylized festival exaggeration rather than a literal casualty ledger."
      "hermeneutics.estherReversalAsCarnivalesqueSatire"
      true ]

/-- Every source ID in `se2OTHistorySources` is non-empty and unique. -/
theorem se2OTHistorySources_valid : sourceIdsValid se2OTHistorySources = true := by decide

/-- Every reading in `se2OTHistoryReadings` has a unique non-empty ID and resolves to a
source in `se2OTHistorySources`. -/
theorem se2OTHistoryReadings_valid :
    readingsValid se2OTHistorySources se2OTHistoryReadings = true := by decide

/-- `se2OTHistorySources` contains at least 50 primary Old Testament historical anchors. -/
theorem se2OTHistorySources_count : 50 ≤ se2OTHistorySources.length := by decide

end DDF.Sources
