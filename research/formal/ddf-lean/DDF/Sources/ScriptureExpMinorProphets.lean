import DDF.Sources.Schema

/-!
# Hebrew sources from the Book of the Twelve (Minor Prophets)

Primary Hebrew excerpts across all twelve Minor Prophets (Hosea, Joel, Amos,
Obadiah, Jonah, Micah, Nahum, Habakkuk, Zephaniah, Haggai, Zechariah, and
Malachi), paired with `ReadingOption` entries grounded in Hebrew wording,
syntax, immediate context, and ancient textual witnesses.

Passage labels follow standard English verse numbering; where Masoretic (MT)
or Septuagint (LXX) versification differs, the textual witness notes identify
the exact MT or LXX locus. Pointed Hebrew excerpts follow the Westminster
Leningrad Codex (WLC 4.20 / BHS) with vowels and maqqef retained and
cantillation accents omitted. Transliteration marks aleph (`ʾ`), ayin (`ʿ`),
emphatic consonants (`ḥ`, `ṭ`, `ṣ`), sibilants (`š`, `ś`), long vowels, and
represents the Tetragrammaton as `YHWH`. Judaean Desert witnesses (`4QXII^a`,
`4QXII^d`, `4QXII^e`, `4QXII^f`, `1QpHab`, `4QpNah`, `MurXII`, `8HevXIIgr`)
are cited where extant in published Discoveries in the Judaean Desert editions.
-/

namespace DDF.Sources

namespace InternalScriptureExpMinorProphets
def lexical (headword transliteration morphology : String)
    (glossRange : List String) : LexicalTerm :=
  { headword, transliteration, morphology, glossRange }

def witness (editionOrManuscript variantNote stability : String) : TextualWitness :=
  { editionOrManuscript, variantNote, stability }

def mtWitness (locus observation stability : String) : TextualWitness :=
  witness "BHS / MT (WLC 4.20)" (s!"{locus}. {observation}") stability

def anchor (id bookName verses subject originalText transliteration : String)
    (keyTerms : List LexicalTerm) (witnesses : List TextualWitness)
    (genre addresseeScope : String) : SourceRecord :=
  let passage := s!"{bookName} {verses}"
  { id
    title := s!"{passage} ({subject})"
    payload := .scripture {
      testament := "Old Testament"
      bookName, passage
      language := .hebrew
      originalText, transliteration, keyTerms, witnesses, genre, addresseeScope } }

end InternalScriptureExpMinorProphets
open InternalScriptureExpMinorProphets

/-- Fifty primary Hebrew anchors across all twelve Minor Prophets. -/
def se5MinorProphetsSources : List SourceRecord :=
  [
    -- =========================================================================
    -- I. Hosea (5 anchors)
    -- =========================================================================
    anchor "SRC.SE5.HOS.1.2-9" "Hosea" "1:2-9"
      "Marriage command and the three children's names"
      "לֵךְ קַח־לְךָ אֵשֶׁת זְנוּנִים וְיַלְדֵי זְנוּנִים כִּי־זָנֹה תִזְנֶה הָאָרֶץ מֵאַחֲרֵי יְהוָה ... כִּי אַתֶּם לֹא עַמִּי וְאָנֹכִי לֹא־אֶהְיֶה לָכֶם"
      "lēk qaḥ-ləkā ʾēšet zənûnîm wəyaldê zənûnîm kî-zānōh tizneh hāʾāreṣ mēʾaḥărê YHWH ... kî ʾattem lōʾ ʿammî wəʾānōkî lōʾ-ʾehyeh lākem"
      [lexical "זְנוּנִים" "zənûnîm"
          "Masculine plural abstract noun in construct chains (ʾēšet zənûnîm, yaldê zənûnîm), \
           describing the woman and children in 1:2."
          ["promiscuity", "whoredom", "marital infidelity"],
       lexical "זָנָה" "zānâ"
          "Qal infinitive absolute paired with Qal imperfect third feminine singular (zānōh \
           tizneh) with hāʾāreṣ (the land) as subject in 1:2."
          ["commit whoredom", "be unfaithful", "turn away"],
       lexical "הָיָה" "hāyâ"
          "Qal imperfect, first common singular (ʾehyeh) under negation in Hosea 1:9, \
           matching the verb form in Exodus 3:14."
          ["be", "become", "be present"]]
      [mtWitness "Hosea 1:2-9"
          "Names Hosea's three children Jezreel, Lo-Ruhamah (No Mercy), and Lo-Ammi (Not My \
           People), ending with lōʾ-ʾehyeh lākem ('I am not I AM to you' or 'I will not be \
           for you')."
          "Attested in WLC; the construct phrase ʾēšet zənûnîm leaves open literal, \
           prospective, and visionary readings.",
       witness "4QXII^d and LXX, Hosea 1:2-9"
          "4QXII^d preserves fragments of Hosea 1:6-9 with lōʾ ʿammî; LXX renders \
           lōʾ-ʾehyeh lākem as ouk eimi hymōn (I am not yours) and translates the children's \
           names into Greek."
          "Hebrew and Greek witnesses both preserve the negated names."]
      "Prophetic sign-act narrative"
      "YHWH instructs Hosea in the northern kingdom of Israel under Jeroboam son of Joash, \
       naming the prophet's three children against the house of Jehu and the house of Israel.",

    anchor "SRC.SE5.HOS.2.14-23" "Hosea" "2:14-23"
      "Wilderness speech and renewed betrothal"
      "לָכֵן הִנֵּה אָנֹכִי מְפַתֶּיהָ וְהֹלַכְתִּיהָ הַמִּדְבָּר וְדִבַּרְתִּי עַל־לִבָּהּ ... וְאֵרַשְׂתִּיךְ לִי לְעוֹלָם וְאֵרַשְׂתִּיךְ לִי בְּצֶדֶק וּבְמִשְׁפָּט וּבְחֶסֶד וּבְרַחֲמִים"
      "lākēn hinnēh ʾānōkî məpatteyhā wəhōlaktîhā hammidbār wədibbartî ʿal-libbāh ... wəʾēraśtîk lî ləʿôlām wəʾēraśtîk lî bəṣedeq ûbəmišpāṭ ûbəḥesed ûbəraḥămîm"
      [lexical "פָּתָה" "pātâ"
          "Piel participle, masculine singular with third feminine singular suffix \
           (məpatteyhā) in MT Hosea 2:16, paired with leading her into the wilderness and \
           speaking to her heart."
          ["allure", "persuade", "entice"],
       lexical "אָרַשׂ" "ʾāraś"
          "Piel perfect with sequential waw, first common singular with second feminine \
           singular suffix (wəʾēraśtîk), repeated three times in MT 2:21-22 with bə- phrases."
          ["betroth", "pledge in marriage"],
       lexical "רַחֲמִים" "raḥămîm"
          "Masculine plural noun paired with ṣedeq, mišpāṭ, and ḥesed in MT 2:21, reversing \
           the child's name Lo-Ruhamah in MT 2:25."
          ["compassion", "mercy", "pity"]]
      [mtWitness "MT Hosea 2:16-25 (English Hosea 2:14-23)"
          "English Hosea 2:14-23 corresponds to MT Hosea 2:16-25. Replaces baʿălî (my \
           Baal/master) with ʾîšî (my husband), announces a covenant with wild animals and \
           the breaking of bow, sword, and war (MT 2:20), and reverses all three children's \
           names."
          "Attested in WLC; follows immediately after the threats of stripping and restraint \
           in MT 2:4-15 (English 2:2-13).",
       witness "LXX, Hosea 2:16-25"
          "Renders məpatteyhā as planō autēn (I lead her / persuade her) and wəʾēraśtîk as \
           mnēsteusomai se (I will betroth you); the reversed names are cited in Romans 9:25 \
           and 1 Peter 2:10."
          "Preserves the three-name reversal sequence."]
      "Prophetic restoration oracle"
      "YHWH speaks about and then directly to Israel as an estranged wife, moving from the \
       threats of 2:2-13 to wilderness address, renewed betrothal, and renamed children.",

    anchor "SRC.SE5.HOS.4.1-6" "Hosea" "4:1-6"
      "YHWH's lawsuit against the land and its priests"
      "כִּי רִיב לַיהוָה עִם־יוֹשְׁבֵי הָאָרֶץ כִּי אֵין־אֱמֶת וְאֵין־חֶסֶד וְאֵין־דַּעַת אֱלֹהִים בָּאָרֶץ ... עַל־כֵּן תֶּאֱבַל הָאָרֶץ ... נִדְמוּ עַמִּי מִבְּלִי הַדָּעַת"
      "kî rîb laYHWH ʿim-yôšəbê hāʾāreṣ kî ʾên-ʾĕmet wəʾên-ḥesed wəʾên-daʿat ʾĕlōhîm bāʾāreṣ ... ʿal-kēn teʾĕbal hāʾāreṣ ... nidmû ʿammî mibbəlî haddāʿat"
      [lexical "רִיב" "rîb"
          "Masculine singular noun in the opening clause of 4:1 (rîb laYHWH) before \
           ʿim-yôšəbê hāʾāreṣ (with the inhabitants of the land)."
          ["lawsuit", "legal dispute", "case"],
       lexical "אָבַל" "ʾābal"
          "Qal imperfect, third feminine singular (teʾĕbal) with hāʾāreṣ (the land) as \
           subject in 4:3, followed by the languishing of beasts, birds, and fish."
          ["mourn", "wither", "dry up"],
       lexical "דַּעַת" "daʿat"
          "Feminine singular noun repeated in 4:1 (daʿat ʾĕlōhîm) and 4:6 (haddāʿat), \
           paired with forgetting the Torah of God in the charge against the priest."
          ["knowledge", "recognition", "understanding"]]
      [mtWitness "Hosea 4:1-6"
          "Lists swearing, lying, murder, stealing, and adultery in 4:2 and connects them \
           via ʿal-kēn (therefore) to the mourning of the land and loss of animals in 4:3, \
           before addressing the priest in 4:4-6."
          "The clause wəʿamməkā kimərîbê kōhēn in 4:4 is syntactically difficult; the main \
           clauses in 4:1-3 and 4:6 are clear in WLC.",
       witness "LXX, Hosea 4:1-6"
          "Translates rîb as krisis (judgment) and renders nidmû in 4:6 as hōmoiōthē \
           (has been likened), reading homonymous dāmâ I (resemble) rather than dāmâ II \
           (be destroyed/perish)."
          "Shows lexical ambiguity in the root d-m-h while preserving the sequence from \
           land to priest."]
      "Prophetic lawsuit oracle"
      "Addressed to the Israelites (4:1), the inhabitants of the land, and specifically the \
       priest who has rejected knowledge and forgotten Torah (4:4-6).",

    anchor "SRC.SE5.HOS.10.12-13" "Hosea" "10:12-13"
      "Sowing righteousness and reaping the fruit of deceit"
      "זִרְעוּ לָכֶם לִצְדָקָה קִצְרוּ לְפִי־חֶסֶד נִירוּ לָכֶם נִיר וְעֵת לִדְרוֹשׁ אֶת־יְהוָה ... חֲרַשְׁתֶּם־רֶשַׁע עַוְלָתָה קְצַרְתֶּם אֲכַלְתֶּם פְּרִי־כָחַשׁ"
      "zirʿû lākem liṣdāqâ qiṣrû ləpî-ḥesed nîrû lākem nîr wəʿēt lidrôš ʾet-YHWH ... ḥăraštem-rešaʿ ʿawlātâ qəṣartem ʾăkaltem pərî-kāḥaš"
      [lexical "צְדָקָה" "ṣədāqâ"
          "Feminine singular noun with preposition lə- (liṣdāqâ) after the imperative \
           zirʿû (sow) in 10:12."
          ["righteousness", "right conduct", "justice"],
       lexical "נִיר" "nîr"
          "Cognate Qal imperative masculine plural (nîrû) with masculine singular noun nîr \
           in 10:12."
          ["break up fallow ground", "untilled soil"],
       lexical "כַּחַשׁ" "kaḥaš"
          "Masculine singular noun in pausal form (kāḥaš) after pərî (fruit) in 10:13, \
           followed by Israel's trust in its way and its multitude of warriors."
          ["deceit", "lying", "treachery"]]
      [mtWitness "Hosea 10:12-13"
          "Contrasts imperatives to sow for righteousness, reap according to steadfast love, \
           and break up fallow ground (10:12) with perfect verbs reporting that Israel plowed \
           wickedness, reaped injustice, ate the fruit of deceit, and trusted its warriors \
           (10:13)."
          "Attested in WLC; LXX differs on two rare phrases in 10:12.",
       witness "LXX, Hosea 10:12-13"
          "Renders ləpî-ḥesed as eis karpon zōēs (for a fruit of life) and reads nîrû \
           lākem nîr as phōtisate heautois phōs gnōseōs (enlighten yourselves with the \
           light of knowledge), connecting nîr to nēr (lamp)."
          "Reflects an ancient reading of n-y-r as light rather than tillage."]
      "Prophetic admonition and indictment"
      "Addressed to Israel (Ephraim) in 10:11-15, contrasting what the community is told to \
       sow with what it has plowed and trusted.",

    anchor "SRC.SE5.HOS.14.1-9" "Hosea" "14:1-9"
      "Call to return, promised healing, and closing proverb"
      "שׁוּבָה יִשְׂרָאֵל עַד יְהוָה אֱלֹהֶיךָ כִּי כָשַׁלְתָּ בַּעֲוֺנֶךָ ... אֶרְפָּא מְשׁוּבָתָם אֹהֲבֵם נְדָבָה ... כִּי־יְשָׁרִים דַּרְכֵי יְהוָה וְצַדִּקִים יֵלְכוּ בָם וּפֹשְׁעִים יִכָּשְׁלוּ בָם"
      "šûbâ yiśrāʾēl ʿad YHWH ʾĕlōheykā kî kāšaltā baʿăwōnekā ... ʾerpāʾ məšûbātām ʾōhăbēm nədābâ ... kî-yəšārîm darkê YHWH wəṣaddiqîm yēləkû bām ûpōšəʿîm yikkāšəlû bām"
      [lexical "שׁוּב" "šûb"
          "Qal imperative with cohortative ending (šûbâ) in MT 14:2, paired with the \
           cognate noun məšûbātām (their turning away) in MT 14:5."
          ["return", "repent", "turn back"],
       lexical "נְדָבָה" "nədābâ"
          "Feminine singular noun used adverbially after ʾōhăbēm (I will love them) in \
           MT 14:5."
          ["freely", "voluntarily", "of freewill"],
       lexical "כָּשַׁל" "kāšal"
          "Appears in Qal perfect (kāšaltā) in MT 14:2 and Niphal imperfect (yikkāšəlû) \
           in MT 14:10, framing the opening and closing lines."
          ["stumble", "fall", "be brought down"]]
      [mtWitness "MT Hosea 14:2-10 (English Hosea 14:1-9)"
          "English Hosea 14:1-9 corresponds to MT Hosea 14:2-10. Supplies words of \
           confession renouncing Assyria, horses, and hand-made gods (MT 14:3-4), notes \
           YHWH's compassion for the orphan (MT 14:4), promises healing and free love \
           (MT 14:5), and closes with a proverb on the ways of YHWH (MT 14:10)."
          "MT 14:3 reads pārîm śəpātênû (bulls [of] our lips), where consonant division \
           differs from LXX.",
       witness "LXX, Hosea 14:2-10"
          "Reads karpon cheileōn hēmōn (fruit of our lips, dividing consonants as pərî \
           miśśəpātênû) in 14:3, echoed in Hebrews 13:15, and renders nədābâ as homologōs \
           (openly/freely)."
          "Early Greek witness to the alternative consonant division in 14:3."]
      "Penitential liturgy, restoration oracle, and closing proverb"
      "The prophet addresses Israel with words of return (14:1-3), YHWH replies with a \
       promise of healing (14:4-8), and the final verse addresses whoever is wise and \
       discerning (14:9).",

    -- =========================================================================
    -- II. Joel (4 anchors)
    -- =========================================================================
    anchor "SRC.SE5.JOEL.1.1-14" "Joel" "1:1-14"
      "Locust devastation and summons to communal lament"
      "יֶתֶר הַגָּזָם אָכַל הָאַרְבֶּה וְיֶתֶר הָאַרְבֶּה אָכַל הַיָּלֶק וְיֶתֶר הַיֶּלֶק אָכַל הֶחָסִיל ... קַדְּשׁוּ־צוֹם קִרְאוּ עֲצָרָה אִסְפוּ זְקֵנִים כֹּל יֹשְׁבֵי הָאָרֶץ"
      "yeter haggāzām ʾākal hāʾarbeh wəyeter hāʾarbeh ʾākal hayyāleq wəyeter hayyeleq ʾākal heḥāsîl ... qaddəšû-ṣôm qirʾû ʿăṣārâ ʾispû zəqēnîm kōl yōšəbê hāʾāreṣ"
      [lexical "אַרְבֶּה" "ʾarbeh"
          "Masculine singular collective noun sequenced with gāzām, yeleq, and ḥāsîl in \
           1:4, each eating what the previous one left."
          ["locust", "locust swarm"],
       lexical "צוֹם" "ṣôm"
          "Masculine singular noun governed by Piel imperative qaddəšû (consecrate a fast) \
           in 1:14."
          ["fast", "abstention from food"],
       lexical "עֲצָרָה" "ʿăṣārâ"
          "Feminine singular noun governed by qirʾû (proclaim a solemn assembly) in 1:14, \
           gathering elders and all inhabitants to the house of YHWH."
          ["solemn assembly", "sacred gathering"]]
      [mtWitness "Joel 1:1-14"
          "Addresses elders, all inhabitants of the land, drunkards, farmers, vinedressers, \
           and priests as grain and drink offerings are cut off from the house of YHWH (1:9, \
           1:13)."
          "Attested in WLC. In 1:6 the ravager is called a gôy (nation) with lion teeth, \
           leaving open literal insect and figurative army readings.",
       witness "LXX, Joel 1:1-14"
          "Renders the four nouns in 1:4 as kampē (caterpillar), akris (locust), brouchos \
           (wingless locust), and erysibē (blight)."
          "Preserves the fourfold stripping sequence and the call to fast."]
      "Prophetic summons to communal lament"
      "Joel addresses elders, drunkards, farmers, vinedressers, priests, and all inhabitants \
       of the land during a crop failure that halts temple offerings.",

    anchor "SRC.SE5.JOEL.2.12-17" "Joel" "2:12-17"
      "Rend your hearts and 'who knows?' of relenting"
      "שֻׁבוּ עָדַי בְּכָל־לְבַבְכֶם ... וְקִרְעוּ לְבַבְכֶם וְאַל־בִּגְדֵיכֶם ... כִּי־חַנּוּן וְרַחוּם הוּא אֶרֶךְ אַפַּיִם וְרַב־חֶסֶד וְנִחָם עַל־הָרָעָה מִי יוֹדֵעַ יָשׁוּב וְנִחָם"
      "šubû ʿāday bəkol-ləbabkem ... wəqirʿû ləbabkem wəʾal-bigdêkem ... kî-ḥannûn wəraḥûm hûʾ ʾerek ʾappayim wərab-ḥesed wəniḥām ʿal-hārāʿâ mî yôdēaʿ yāšûb wəniḥām"
      [lexical "קָרַע" "qāraʿ"
          "Qal imperative, masculine plural (qirʿû) in 2:13 with ləbabkem (your heart) as \
           object and ʾal-bigdêkem (and not your garments) as negated alternative."
          ["tear", "rend"],
       lexical "נָחַם" "nāḥam"
          "Niphal participle/perfect (niḥām) in 2:13 and 2:14, extending the Exodus 34:6 \
           attributes with relenting over calamity (ʿal-hārāʿâ)."
          ["relent", "turn back from calamity", "be moved to compassion"],
       lexical "חַנּוּן" "ḥannûn"
          "Masculine singular adjective paired with raḥûm in 2:13, echoing the attributes \
           in Exodus 34:6."
          ["gracious", "compassionate"]]
      [mtWitness "Joel 2:12-17"
          "Combines a call to return with fasting and torn hearts (2:12-13), the question \
           mî yôdēaʿ (who knows? 2:14), an assembly from elders to nursing infants and bride \
           and groom (2:16), and a priestly prayer between porch and altar (2:17)."
          "Attested in WLC; shares the addition wəniḥām ʿal-hārāʿâ with Jonah 3:9 and 4:2.",
       witness "LXX, Joel 2:12-17"
          "Translates wəniḥām ʿal-hārāʿâ as kai metanoōn epi tais kakiais (and relenting \
           over calamities) and renders 2:14 as tis oiden ei epistrepsei kai metanoēsei."
          "Preserves both the Exodus 34:6 wording and the 'who knows?' question."]
      "Prophetic call to repentance and priestly intercession"
      "YHWH and the prophet address the community in Zion, including elders, children, \
       nursing infants, newlyweds, and the priests serving between porch and altar.",

    anchor "SRC.SE5.JOEL.2.18-27" "Joel" "2:18-27"
      "Reassurance to soil and animals and restoration of lost years"
      "אַל־תִּירְאִי אֲדָמָה גִּילִי וּשְׂמָחִי ... אַל־תִּירְאוּ בַּהֲמוֹת שָׂדַי ... וְשִׁלַּמְתִּי לָכֶם אֶת־הַשָּׁנִים אֲשֶׁר אָכַל הָאַרְבֶּה"
      "ʾal-tîrəʾî ʾădāmâ gîlî ûśəmāḥî ... ʾal-tîrəʾû bahămôt śāday ... wəšillamtî lākem ʾet-haššānîm ʾăšer ʾākal hāʾarbeh"
      [lexical "אֲדָמָה" "ʾădāmâ"
          "Feminine singular vocative noun addressed directly with the prohibition \
           ʾal-tîrəʾî (do not fear) and imperatives gîlî ûśəmāḥî (rejoice and be glad) in \
           2:21."
          ["soil", "arable ground", "land"],
       lexical "בְּהֵמָה" "bəhēmâ"
          "Feminine plural construct (bahămôt śāday) addressed directly with ʾal-tîrəʾû \
           (do not fear) in 2:22."
          ["wild animals", "beasts of the field"],
       lexical "שָׁלֵם" "šālēm"
          "Piel perfect with sequential waw, first common singular (wəšillamtî) in 2:25, \
           with the years eaten by the locust as direct object."
          ["restore", "make whole", "repay in full"]]
      [mtWitness "Joel 2:18-27"
          "Opens the turn in 2:18 with wayyiqtol verbs of YHWH's zeal and pity, followed \
           by three direct addresses to the soil (2:21), beasts of the field (2:22), and \
           children of Zion (2:23)."
          "Attested in WLC; the wayyiqtol verbs in 2:18-19 are read either as past \
           narrative or as prophetic future.",
       witness "MurXII and LXX, Joel 2:18-27"
          "MurXII preserves portions of Joel 2:20 and 2:26-27 in agreement with MT; LXX \
           retains the direct addresses to the earth (gē) and beasts (ktēnē)."
          "Hebrew and Greek witnesses preserve the three-part address to soil, animals, \
           and Zion."]
      "Prophetic oracle of restoration"
      "Following the communal fast, YHWH answers the people and addresses the soil (2:21), \
       the wild animals (2:22), and the children of Zion (2:23-27).",

    anchor "SRC.SE5.JOEL.3.9-17" "Joel" "3:9-17"
      "Plowshares into swords and the Valley of Decision"
      "כֹּתּוּ אִתֵּיכֶם לַחֲרָבוֹת וּמַזְמְרֹתֵיכֶם לִרְמָחִים הַחַלָּשׁ יֹאמַר גִּבּוֹר אָנִי ... הֲמוֹנִים הֲמוֹנִים בְּעֵמֶק הֶחָרוּץ כִּי קָרוֹב יוֹם יְהוָה"
      "kōttû ʾittêkem laḥărābôt ûmazmərōtêkem lirmāḥîm haḥallāš yōʾmar gibbôr ʾānî ... hămônîm hămônîm bəʿēmeq heḥārûṣ kî qārôb yôm YHWH"
      [lexical "כָּתַת" "kātat"
          "Qal imperative, masculine plural (kōttû) in MT Joel 4:10, reversing the nouns \
           of Isaiah 2:4 and Micah 4:3 from farm tools into weapons."
          ["beat", "hammer", "forge"],
       lexical "חַלָּשׁ" "ḥallāš"
          "Hapax legomenon masculine singular adjective (haḥallāš) in MT 4:10 as subject \
           of yōʾmar gibbôr ʾānî ('let the weakling say, I am a warrior')."
          ["weak", "feeble one"],
       lexical "חָרוּץ" "ḥārûṣ"
          "Qal passive participle used substantivally (heḥārûṣ) in MT 4:14 in construct \
           with ʿēmeq (valley)."
          ["decision", "verdict", "sharp judgment"]]
      [mtWitness "MT Joel 4:9-17 (English Joel 3:9-17)"
          "English Joel 3:9-17 corresponds to MT Joel 4:9-17. Calls the nations to \
           consecrate war (qaddəšû milḥāmâ) and beat plowshares into swords before \
           gathering in the Valley of Jehoshaphat (YHWH judges)."
          "Attested in WLC. Its verbal reversal of Isaiah 2:4 and Micah 4:3 is exact in \
           the Hebrew nouns and verb root.",
       witness "MurXII and LXX, Joel 4:9-17"
          "MurXII preserves MT Joel 4:1-16 agreeing with MT consonants; LXX renders ʿēmeq \
           heḥārûṣ as koilas tēs dikēs (valley of judicial verdict)."
          "Greek witness renders heḥārûṣ as a judicial verdict."]
      "Oracle against the nations and Day-of-YHWH summons"
      "A herald summons the surrounding nations to assemble in the Valley of Jehoshaphat \
       for YHWH's judgment, while 3:16-17 assures Judah and Jerusalem of refuge in Zion.",

    -- =========================================================================
    -- III. Amos (6 anchors)
    -- =========================================================================
    anchor "SRC.SE5.AMOS.1.3-2.8" "Amos" "1:3-2:8"
      "War crimes of neighboring states and selling the needy in Israel"
      "עַל־שְׁלֹשָׁה פִּשְׁעֵי דַמֶּשֶׂק וְעַל־אַרְבָּעָה לֹא אֲשִׁיבֶנּוּ ... עַל־מִכְרָם בַּכֶּסֶף צַדִּיק וְאֶבְיוֹן בַּעֲבוּר נַעֲלָיִם הַשֹּׁאֲפִים עַל־עֲפַר־אֶרֶץ בְּרֹאשׁ דַּלִּים"
      "ʿal-šəlōšâ pišʿê dammeśeq wəʿal-ʾarbāʿâ lōʾ ʾăšîbennû ... ʿal-mikrām bakkesep ṣaddîq wəʾebyôn baʿăbûr naʿălāyim haššōʾăpîm ʿal-ʿăpar-ʾereṣ bərōʾš dallîm"
      [lexical "פֶּשַׁע" "pešaʿ"
          "Masculine plural construct (pišʿê) repeated across eight oracles (Damascus, \
           Gaza, Tyre, Edom, Ammon, Moab, Judah, and Israel) in the graded formula 'for \
           three ... and for four'."
          ["transgression", "rebellion", "crime"],
       lexical "אֶבְיוֹן" "ʾebyôn"
          "Masculine singular substantival adjective in 2:6, paired with ṣaddîq (the \
           righteous) as objects sold for silver and a pair of sandals."
          ["needy person", "destitute", "poor"],
       lexical "דַּל" "dal"
          "Masculine plural substantival adjective (dallîm) in 2:7, object of the \
           participle haššōʾăpîm."
          ["poor", "weak", "lowly"]]
      [mtWitness "Amos 1:3-2:8"
          "Charges six foreign kingdoms with wartime brutality (threshing Gilead, \
           deporting whole communities into slavery, breaking a treaty of brothers, \
           ripping open pregnant women, burning Moab's king's bones), then turns the same \
           formula onto Judah (2:4-5) and Israel's treatment of the poor and righteous \
           (2:6-8)."
          "MT 2:7 haššōʾăpîm involves homonymous roots šʾp (pant after / trample upon).",
       witness "MurXII and LXX, Amos 1:3-2:8"
          "MurXII preserves portions of Amos 1-2 matching MT; LXX renders haššōʾăpîm as \
           ta patounta (trampling) in 2:7."
          "Hebrew and Greek witnesses preserve the eight-nation sequence."]
      "Oracles against the nations culminating in an oracle against Israel"
      "Delivered to Israelite listeners in the northern kingdom; six neighboring nations \
       and Judah are indicted in turn before the final charge lands on Israel itself.",

    anchor "SRC.SE5.AMOS.3.1-8" "Amos" "3:1-8"
      "Election brings accountability and the lion's roar"
      "רַק אֶתְכֶם יָדַעְתִּי מִכֹּל מִשְׁפְּחוֹת הָאֲדָמָה עַל־כֵּן אֶפְקֹד עֲלֵיכֶם אֵת כָּל־עֲוֺנֹתֵיכֶם ... אַרְיֵה שָׁאָג מִי לֹא יִירָא אֲדֹנָי יְהוִה דִּבֶּר מִי לֹא יִנָּבֵא"
      "raq ʾetkem yādaʿtî mikkōl mišpəḥôt hāʾădāmâ ʿal-kēn ʾepqōd ʿălêkem ʾēt kol-ʿăwōnōtêkem ... ʾaryēh šāʾāg mî lōʾ yîrāʾ ʾădōnāy YHWH dibber mî lōʾ yinnābēʾ"
      [lexical "יָדַע" "yādaʿ"
          "Qal perfect, first common singular (yādaʿtî) in 3:2 with restrictive particle \
           raq ('only you have I known of all the families of the earth')."
          ["know", "choose", "acknowledge"],
       lexical "פָּקַד" "pāqad"
          "Qal imperfect, first common singular (ʾepqōd) introduced by ʿal-kēn \
           (therefore) in 3:2, with 'all your iniquities' as object."
          ["call to account", "visit punishment upon", "inspect"],
       lexical "נָבָא" "nābāʾ"
          "Niphal imperfect, third masculine singular (yinnābēʾ) in 3:8 in the closing \
           parallel question: 'The Lord YHWH has spoken; who can but prophesy?'"
          ["prophesy", "speak as a prophet"]]
      [mtWitness "Amos 3:1-8"
          "Pairs the inference from election to accounting (3:2) with seven rhetorical \
           questions linking cause and effect (3:3-6), including 3:6b (does calamity occur \
           in a city unless YHWH has done it?), ending with the lion's roar and prophetic \
           speech (3:7-8)."
          "Attested in WLC. In 3:6b the noun rāʿâ denotes civic calamity or disaster.",
       witness "LXX, Amos 3:1-8"
          "Translates ʾepqōd as ekdikēsō (I will call to account / punish) and renders \
           rāʿâ in 3:6b as kakia (calamity/evil)."
          "Preserves both the ʿal-kēn consequence in 3:2 and the rhetorical question in \
           3:6b."]
      "Prophetic disputation with rhetorical questions"
      "Addressed to the whole family YHWH brought up from Egypt (3:1), explaining why YHWH \
       calls Israel to account and why the prophet speaks.",

    anchor "SRC.SE5.AMOS.4.1-3" "Amos" "4:1-3"
      "Cows of Bashan on Mount Samaria and exile through the breaches"
      "שִׁמְעוּ הַדָּבָר הַזֶּה פָּרוֹת הַבָּשָׁן אֲשֶׁר בְּהַר שֹׁמְרוֹן הָעֹשְׁקוֹת דַּלִּים הָרֹצְצוֹת אֶבְיוֹנִים ... נִשְׁבַּע אֲדֹנָי יְהוִה בְּקָדְשׁוֹ כִּי הִנֵּה יָמִים בָּאִים עֲלֵיכֶם"
      "šimʿû haddābār hazzeh pārôt habbāšān ʾăšer bəhar šōmərôn hāʿōšəqôt dallîm hārōṣəṣôt ʾebyônîm ... nišbaʿ ʾădōnāy YHWH bəqodšô kî hinnēh yāmîm bāʾîm ʿălêkem"
      [lexical "עָשַׁק" "ʿāšaq"
          "Qal active participle, feminine plural (hāʿōšəqôt) in 4:1 with dallîm (the \
           poor) as direct object."
          ["oppress", "extort", "wrong"],
       lexical "רָצַץ" "rāṣaṣ"
          "Qal active participle, feminine plural (hārōṣəṣôt) in 4:1 with ʾebyônîm (the \
           needy) as direct object, paired with demanding drink from their lords."
          ["crush", "bruise", "shatter"],
       lexical "קֹדֶשׁ" "qōdeš"
          "Masculine singular noun with third masculine singular suffix (bəqodšô) in 4:2, \
           naming the basis of YHWH's oath."
          ["holiness", "sacredness"]]
      [mtWitness "Amos 4:1-3"
          "Uses feminine plural participles (pārôt habbāšān, hāʿōšəqôt, hārōṣəṣôt) in \
           4:1 alongside masculine plural pronouns (ʿălêkem, ʾetkem) in 4:2, plus rare \
           terms ṣinnôt and sîrôt dûgâ (hooks and fishhooks) and haharmônâ in 4:3."
          "Attested in WLC; the exact sense of ṣinnôt, sîrôt dûgâ, and haharmônâ is \
           uncertain.",
       witness "LXX, Amos 4:1-3"
          "Renders bəṣinnôt as en hoplois (with weapons) and bəsîrôt dûgâ as eis lebētas \
           hypokaiomenous (into fiery caldrons)."
          "Shows early uncertainty over the rare nouns in 4:2-3."]
      "Prophetic judgment oracle"
      "Addressed to wealthy women on Mount Samaria (called 'cows of Bashan') who tell their \
       lords to bring drink while oppressing the poor and needy; masculine suffixes in 4:2 \
       extend the address to their households.",

    anchor "SRC.SE5.AMOS.7.10-17" "Amos" "7:10-17"
      "Amaziah of Bethel confronts Amos"
      "חֹזֶה לֵךְ בְּרַח־לְךָ אֶל־אֶרֶץ יְהוּדָה ... וּבֵית־אֵל לֹא־תוֹסִיף עוֹד לְהִנָּבֵא כִּי מִקְדַּשׁ־מֶלֶךְ הוּא ... לֹא־נָבִיא אָנֹכִי וְלֹא בֶן־נָבִיא אָנֹכִי כִּי־בוֹקֵר אָנֹכִי וּבוֹלֵס שִׁקְמִים"
      "ḥōzeh lēk bəraḥ-ləkā ʾel-ʾereṣ yəhûdâ ... ûbêt-ʾēl lōʾ-tôsîp ʿôd ləhinnābēʾ kî miqdaš-melek hûʾ ... lōʾ-nābîʾ ʾānōkî wəlōʾ ben-nābîʾ ʾānōkî kî-bôqēr ʾānōkî ûbôlēs šiqmîm"
      [lexical "מִקְדַּשׁ־מֶלֶךְ" "miqdaš-melek"
          "Construct chain in 7:13 (sanctuary of a king) paired with bêt mamlākâ (royal \
           house), given by Amaziah as the reason Amos must not prophesy at Bethel."
          ["royal sanctuary", "king's shrine", "state temple"],
       lexical "נָבִיא" "nābîʾ"
          "Verbless clause lōʾ-nābîʾ ʾānōkî wəlōʾ ben-nābîʾ ʾānōkî in 7:14; Hebrew \
           nominal syntax allows either present ('I am not') or past ('I was not')."
          ["prophet", "member of a prophetic band", "seer"],
       lexical "בּוֹלֵס" "bôlēs"
          "Hapax legomenon Qal active participle paired with bôqēr (herdsman) in 7:14, \
           naming Amos's trade before YHWH took him from following the flock (7:15)."
          ["dresser of sycamore figs", "nipper of sycamore fruit"]]
      [mtWitness "Amos 7:10-17"
          "Records the confrontation in which priest Amaziah reports Amos to King \
           Jeroboam and orders Amos to flee to Judah to eat bread there; Amos replies \
           with his occupation and YHWH's direct commission."
          "Attested in WLC; the time reference of the verbless clause in 7:14 is \
           grammatically open.",
       witness "MurXII and LXX, Amos 7:10-17"
          "MurXII preserves portions of Amos 7:8-17 matching MT; LXX renders 7:14 in the \
           past tense (ouk ēmēn prophētēs, 'I was not a prophet') and translates bôlēs as \
           knizōn (piercing/nipping sycamores)."
          "LXX resolves the verbless Hebrew clause in 7:14 as past tense."]
      "Prophetic confrontation narrative"
      "Exchange at Bethel between Amaziah, priest of Bethel, and Amos; Amaziah reports to \
       King Jeroboam and orders Amos to leave, and Amos delivers a judgment oracle to \
       Amaziah.",

    anchor "SRC.SE5.AMOS.8.4-12" "Amos" "8:4-12"
      "Rigged grain measures, Sabbath impatience, and famine of YHWH's words"
      "לֵאמֹר מָתַי יַעֲבֹר הַחֹדֶשׁ וְנַשְׁבִּירָה שֶּׁבֶר וְהַשַּׁבָּת וְנִפְתְּחָה־בָּר לְהַקְטִין אֵיפָה וּלְהַגְדִּיל שֶׁקֶל וּלְעַוֵּת מֹאזְנֵי מִרְמָה ... לֹא־רָעָב לַלֶּחֶם וְלֹא־צָמָא לַמַּיִם כִּי אִם־לִשְׁמֹעַ אֵת דִּבְרֵי יְהוָה"
      "lēʾmōr mātay yaʿăbōr haḥōdeš wənašbîrâ ššeber wəhaššabbāt wəniptəḥâ-bār ləhaqṭîn ʾêpâ ûləhagdîl šeqel ûləʿawwēt mōʾzənê mirmâ ... lōʾ-rāʿāb lalleḥem wəlōʾ-ṣāmāʾ lammayim kî ʾim-lišmōaʿ ʾēt dibrê YHWH"
      [lexical "אֵיפָה" "ʾêpâ"
          "Feminine singular dry-grain measure governed by Hiphil infinitive ləhaqṭîn \
           (making small) in 8:5, paired with enlarging the šeqel (silver weight)."
          ["ephah", "grain measure"],
       lexical "מִרְמָה" "mirmâ"
          "Feminine singular noun in construct mōʾzənê mirmâ (scales of deceit) in 8:5, \
           followed by buying the poor for silver and selling grain sweepings (8:6)."
          ["deceit", "fraud", "trickery"],
       lexical "רָעָב" "rāʿāb"
          "Masculine singular noun in 8:11 negated for bread and redirected to hearing \
           the words of YHWH (lišmōaʿ ʾēt dibrê YHWH)."
          ["famine", "hunger", "dearth"]]
      [mtWitness "Amos 8:4-12"
          "Quotes traders asking when the New Moon and Sabbath will pass so they can \
           sell grain, shrink the ephah, enlarge the shekel, tilt dishonest scales, and \
           buy the poor (8:5-6), followed by a famine of hearing YHWH's words (8:11-12)."
          "Attested in WLC; Ketiv/Qere in 8:4 alternates between ʿănîyê (poor) and \
           ʿanwê (humble).",
       witness "MurXII and LXX, Amos 8:4-12"
          "MurXII preserves parts of Amos 8 matching MT consonants; LXX closely matches \
           8:11 on a famine of hearing the word of the Lord."
          "Hebrew and Greek witnesses agree on both the tampered measures and the famine \
           of the word."]
      "Prophetic judgment oracle"
      "Addressed to those in Israel who trample the needy and wait for New Moon and \
       Sabbath to end so they can trade with false measures and sell chaff with grain.",

    anchor "SRC.SE5.AMOS.9.7-15" "Amos" "9:7-15"
      "Israel compared with Cushites, Philistines, and Arameans, and the booth of David"
      "הֲלוֹא כִבְנֵי כֻשִׁיִּים אַתֶּם לִי בְּנֵי יִשְׂרָאֵל נְאֻם־יְהוָה הֲלוֹא אֶת־יִשְׂרָאֵל הֶעֱלֵיתִי מֵאֶרֶץ מִצְרַיִם וּפְלִשְׁתִּיִּים מִכַּפְתּוֹר וַאֲרָם מִקִּיר ... בַּיּוֹם הַהוּא אָקִים אֶת־סֻכַּת דָּוִיד הַנֹּפֶלֶת"
      "hălôʾ kibnê kušiyyîm ʾattem lî bənê yiśrāʾēl nəʾum-YHWH hălôʾ ʾet-yiśrāʾēl heʿĕlêtî mēʾereṣ miṣrayim ûpəlištiyyîm mikkaptôr waʾărām miqqîr ... bayyôm hahûʾ ʾāqîm ʾet-sukkat dāwîd hannōpelet"
      [lexical "כֻּשִׁיִּים" "kušiyyîm"
          "Gentilic masculine plural noun in construct bənê kušiyyîm (Cushites) in 9:7, \
           placed in a rhetorical comparison with the Israelites."
          ["Cushites", "Ethiopians", "Nubians"],
       lexical "עָלָה" "ʿālâ"
          "Hiphil perfect, first common singular (heʿĕlêtî, I brought up) in 9:7, applied \
           to Israel from Egypt and in the same sentence to Philistines from Caphtor and \
           Arameans from Kir."
          ["bring up", "lead out", "cause to ascend"],
       lexical "סֻכָּה" "sukkâ"
          "Feminine singular construct (sukkat dāwîd hannōpelet, the fallen booth of \
           David) in 9:11, governed by Hiphil imperfect ʾāqîm (I will raise up)."
          ["booth", "shelter", "hut"]]
      [mtWitness "Amos 9:7-15"
          "Places the comparison of Israel's exodus with other peoples' migrations (9:7) \
           and the sifting of the sinful kingdom (9:8-10) before the promise to raise \
           David's fallen booth (9:11-15), where MT 9:12 reads yîrəšû ʾet-šəʾērît ʾĕdôm \
           (they shall possess the remnant of Edom)."
          "MT 9:12 and LXX 9:12 diverge through two single-consonant differences \
           (yyršw vs ydršw; ʾdwm vs ʾdm).",
       witness "LXX, Amos 9:11-12"
          "Reads hopōs ekzētēsōsin hoi kataloipoi tōn anthrōpōn (so that the remnant of \
           humanity may seek [the Lord]), corresponding to yidrəšû (seek) and ʾādām \
           (humanity) rather than MT yîrəšû (possess) and ʾĕdôm (Edom); quoted in Acts \
           15:16-17."
          "Early Greek witness to the consonant variant underlying Acts 15:16-17."]
      "Prophetic disputation and closing restoration oracle"
      "YHWH addresses the Israelites (9:7), distinguishing the sinful kingdom from the \
       house of Jacob that will be sifted rather than utterly destroyed, and closes with \
       a restoration oracle (9:11-15).",

    -- =========================================================================
    -- IV. Obadiah (3 anchors)
    -- =========================================================================
    anchor "SRC.SE5.OBAD.1.1-4" "Obadiah" "1:1-4"
      "The pride of Edom's heart and its rock stronghold"
      "זְדוֹן לִבְּךָ הִשִּׁיאֶךָ שֹׁכְנִי בְחַגְוֵי־סֶלַע מְרוֹם שִׁבְתּוֹ אֹמֵר בְּלִבּוֹ מִי יוֹרִדֵנִי אָרֶץ אִם־תַּגְבִּיהַּ כַּנֶּשֶׁר וְאִם־בֵּין כּוֹכָבִים שִׂים קִנֶּךָ מִשָּׁם אוֹרִידְךָ נְאֻם־יְהוָה"
      "zədôn libbəkā hiššîʾekā šōkənî bəḥagwê-selaʿ mərôm šibtô ʾōmēr bəlibbô mî yôridēnî ʾāreṣ ʾim-tagbîah kannešer wəʾim-bên kôkābîm śîm qinnekā miššām ʾôrîdəkā nəʾum-YHWH"
      [lexical "זָדוֹן" "zādôn"
          "Masculine singular construct (zədôn libbəkā, the insolence of your heart) as \
           subject of hiššîʾekā in 1:3."
          ["insolence", "arrogance", "presumption"],
       lexical "נָשָׁא" "nāšāʾ"
          "Hiphil perfect, third masculine singular with second singular suffix \
           (hiššîʾekā) in 1:3."
          ["deceive", "beguile", "delude"],
       lexical "יָרַד" "yārad"
          "Hiphil imperfect in Edom's question (yôridēnî, who will bring me down?) \
           answered by YHWH's first-person Hiphil (ʾôrîdəkā, I will bring you down) in \
           1:3-4."
          ["bring down", "cast down", "lower"]]
      [mtWitness "Obadiah 1:1-4"
          "Shares extensive wording with Jeremiah 49:14-16, including the poetic hireq \
           compaginis in šōkənî (dweller in the clefts of the rock) and the passive \
           participle śîm (is set) in 1:4."
          "Consonantal Hebrew agrees closely across Obadiah 1:1-4 and Jeremiah 49:14-16.",
       witness "MurXII and LXX, Obadiah 1:1-4"
          "MurXII preserves Obadiah 1:1-4 matching MT; LXX matches Edom's boast and \
           YHWH's reply."
          "Attested consistently across MurXII, MT, and LXX."]
      "Prophetic oracle against a foreign nation"
      "Spoken in the second person to Edom in its mountain clefts, heard by Judah after \
       Edom's role during Jerusalem's fall (described in 1:10-14).",

    anchor "SRC.SE5.OBAD.1.16-18" "Obadiah" "1:16-18"
      "The cup on Zion and fire against the house of Esau"
      "כִּי כַּאֲשֶׁר שְׁתִיתֶם עַל־הַר קָדְשִׁי יִשְׁתּוּ כָל־הַגּוֹיִם תָּמִיד ... וּבְהַר צִיּוֹן תִּהְיֶה פְלֵיטָה וְהָיָה קֹדֶשׁ ... וְהָיָה בֵית־יַעֲקֹב אֵשׁ וּבֵית יוֹסֵף לֶהָבָה וּבֵית עֵשָׂו לְקַשׁ"
      "kî kaʾăšer šətîtem ʿal-har qodšî yištû kol-haggôyim tāmîd ... ûbəhar ṣiyyôn tihyeh pəlêṭâ wəhāyâ qōdeš ... wəhāyâ bêt-yaʿăqōb ʾēš ûbêt yôsēp lehābâ ûbêt ʿēśāw ləqaš"
      [lexical "פְּלֵיטָה" "pəlêṭâ"
          "Feminine singular noun in 1:17 naming the escaped remnant that will be on \
           Mount Zion."
          ["escaped remnant", "survivors", "deliverance"],
       lexical "לֶהָבָה" "lehābâ"
          "Feminine singular noun paired with ʾēš (fire) in 1:18, predicated of the \
           house of Jacob and the house of Joseph."
          ["flame", "blaze"],
       lexical "קַשׁ" "qaš"
          "Masculine singular noun with lə- (ləqaš) predicated of the house of Esau in \
           1:18, followed by lōʾ-yihyeh śārîd (there shall be no survivor)."
          ["stubble", "dry chaff"]]
      [mtWitness "Obadiah 1:16-18"
          "Addresses Judeans ('as you have drunk on my holy mountain') and turns the cup \
           to all the nations (1:16), promises an escaped remnant and holiness on Mount \
           Zion (1:17), and pronounces that Jacob and Joseph will burn the house of Esau \
           like stubble with no survivor (1:18)."
          "Attested in WLC. Verse 18 states total consumption of the house of Esau \
           explicitly.",
       witness "MurXII and LXX, Obadiah 1:16-18"
          "MurXII preserves Obadiah 1:16-18 agreeing with MT; LXX translates tāmîd \
           (continually) in 1:16 as oinon (wine)."
          "Hebrew and Greek witnesses preserve both the Zion remnant and the stubble \
           image in 1:18."]
      "Day-of-YHWH oracle of reversal"
      "Addressed in 1:16 to Judeans after the fall of Jerusalem (1:11-14), contrasting \
       Mount Zion's deliverance with fire upon the house of Esau.",

    anchor "SRC.SE5.OBAD.1.19-21" "Obadiah" "1:19-21"
      "Deliverers on Mount Zion and YHWH's kingship"
      "וְעָלוּ מוֹשִׁעִים בְּהַר צִיּוֹן לִשְׁפֹּט אֶת־הַר עֵשָׂו וְהָיְתָה לַיהוָה הַמְּלוּכָה"
      "wəʿālû môšîʿîm bəhar ṣiyyôn lišpōṭ ʾet-har ʿēśāw wəhāyətâ laYHWH hamməlûkâ"
      [lexical "יָשַׁע" "yāšaʿ"
          "Hiphil active participle, masculine plural (môšîʿîm) in MT 1:21; the unpointed \
           consonants mwšʿym are vocalized passively as 'those saved' in LXX, Peshitta, \
           and Vulgate."
          ["deliverers", "saviors", "rescuers"],
       lexical "שָׁפַט" "šāpaṭ"
          "Qal infinitive construct (lišpōṭ) with Mount Esau as direct object in 1:21."
          ["judge", "govern", "rule over"],
       lexical "מְלוּכָה" "məlûkâ"
          "Feminine singular noun closing the book in 1:21: 'and the kingship shall \
           belong to YHWH'."
          ["kingship", "sovereignty", "kingdom"]]
      [mtWitness "Obadiah 1:19-21"
          "Lists territories from the Negev and Shephelah to Zarephath and Sepharad \
           (1:19-20), then ends with môšîʿîm ascending Mount Zion to judge Mount Esau and \
           'the kingship shall belong to YHWH' (1:21)."
          "MT vocalizes active môšîʿîm (deliverers), whereas LXX, Peshitta, and Vulgate \
           reflect passive mûšāʿîm (the rescued/saved).",
       witness "MurXII and LXX, Obadiah 1:19-21"
          "MurXII confirms the consonantal text mwšʿym; LXX translates anasōzomenoi \
           (those who have been saved)."
          "The unpointed consonants allow both active and passive vocalizations."]
      "Restoration oracle and closing declaration"
      "Speaks of exiles from Israel and Jerusalem returning to recover surrounding \
       districts, closing with Mount Zion and YHWH's kingship.",

    -- =========================================================================
    -- V. Jonah (4 anchors)
    -- =========================================================================
    anchor "SRC.SE5.JON.1.4-16" "Jonah" "1:4-16"
      "The foreign sailors' prayer and fear of YHWH beside sleeping Jonah"
      "מַה־לְּךָ נִרְדָּם קוּם קְרָא אֶל־אֱלֹהֶיךָ ... אָנָּה יְהוָה אַל־נָא נֹאבְדָה בְּנֶפֶשׁ הָאִישׁ הַזֶּה וְאַל־תִּתֵּן עָלֵינוּ דָּם נָקִיא ... וַיִּירְאוּ הָאֲנָשִׁים יִרְאָה גְדוֹלָה אֶת־יְהוָה"
      "mah-lləkā nirdām qûm qərāʾ ʾel-ʾĕlōheykā ... ʾānnâ YHWH ʾal-nāʾ nōʾbədâ bənepeš hāʾîš hazzeh wəʾal-tittēn ʿālênû dām nāqîʾ ... wayyîrəʾû hāʾănāšîm yirʾâ gədôlâ ʾet-YHWH"
      [lexical "רָדַם" "rādam"
          "Niphal participle, masculine singular (nirdām) in the captain's question to \
           Jonah in 1:6 ('What are you doing fast asleep?')."
          ["be fast asleep", "lie in deep sleep"],
       lexical "דָּם נָקִיא" "dām nāqîʾ"
          "Masculine singular noun with adjective nāqîʾ (spelled with final aleph) in \
           the sailors' prayer to YHWH in 1:14."
          ["innocent blood", "bloodguilt for an innocent life"],
       lexical "יָרֵא" "yārēʾ"
          "Qal wayyiqtol (wayyîrəʾû) with cognate accusative yirʾâ gədôlâ in 1:16, \
           followed by sacrifices and vows to YHWH."
          ["fear", "revere", "stand in awe"]]
      [mtWitness "Jonah 1:4-16"
          "Contrasts Jonah, who goes down into the hold and sleeps (1:5-6), with the \
           sailors who row hard to reach dry land (1:13), pray to YHWH not to lay \
           innocent blood on them (1:14), and offer sacrifices and vows when the sea \
           calms (1:16)."
          "Attested in WLC; the spelling nāqîʾ with final aleph recurs in Joel 4:19.",
       witness "MurXII, 4QXII^f, and LXX, Jonah 1:4-16"
          "MurXII and 4QXII^f confirm the MT consonants of Jonah 1:6-16; in 1:9 LXX \
           renders ʿibrî ʾānōkî (I am a Hebrew) as doulos kyriou egō eimi (I am a servant \
           of the Lord), reflecting a dalet/resh shift (ʿbdy vs ʿbry)."
          "Hebrew and Greek witnesses agree on the sailors' prayer and fear of YHWH."]
      "Prophetic prose narrative"
      "The narrator recounts the storm at sea between Jonah and the ship's crew, who call \
       on YHWH before casting Jonah overboard and offer sacrifices and vows afterward.",

    anchor "SRC.SE5.JON.2.1-10" "Jonah" "2:1-10"
      "Jonah's prayer from the belly of Sheol"
      "קָרָאתִי מִצָּרָה לִי אֶל־יְהוָה וַיַּעֲנֵנִי מִבֶּטֶן שְׁאוֹל שִׁוַּעְתִּי שָׁמַעְתָּ קוֹלִי ... וַתַּעַל מִשַּׁחַת חַיַּי יְהוָה אֱלֹהָי ... יְשׁוּעָתָה לַיהוָה"
      "qārāʾtî miṣṣārâ lî ʾel-YHWH wayyaʿănēnî mibbeṭen šəʾôl šiwwaʿtî šāmaʿtā qôlî ... wattaʿal miššaḥat ḥayyay YHWH ʾĕlōhāy ... yəšûʿātâ laYHWH"
      [lexical "שְׁאוֹל" "šəʾôl"
          "Feminine singular noun in construct mibbeṭen šəʾôl (from the belly of Sheol) \
           in MT 2:3."
          ["Sheol", "underworld", "grave"],
       lexical "שַׁחַת" "šaḥat"
          "Feminine singular noun with min- (miššaḥat) in MT 2:7, paired with Hiphil \
           wayyiqtol wattaʿal (you brought up my life)."
          ["pit", "abyss", "destruction"],
       lexical "יְשׁוּעָה" "yəšûʿâ"
          "Feminine singular noun with paragogic ending (yəšûʿātâ laYHWH) closing the \
           prayer in MT 2:10."
          ["salvation", "deliverance", "rescue"]]
      [mtWitness "MT Jonah 2:2-11 (English Jonah 2:1-10)"
          "English Jonah 2:1-10 corresponds to MT Jonah 2:2-11. Places a first-person \
           thanksgiving psalm inside the belly of the fish; the prayer gives thanks for \
           rescue from drowning, mentions those who heed vain idols (MT 2:9), and does \
           not mention Jonah's flight from YHWH's command."
          "Attested in WLC.",
       witness "MurXII and LXX, Jonah 2:2-11"
          "MurXII confirms the MT poetic text of Jonah 2; LXX renders mibbeṭen šəʾôl as \
           ek koilias hadou and closes with sōtērias tōi kyriōi."
          "Hebrew and Greek witnesses agree across the prayer."]
      "Thanksgiving psalm within a prophetic narrative"
      "Jonah prays to YHWH from inside the fish (2:1), giving thanks for rescue from the \
       deep before the fish casts him onto dry land (2:10).",

    anchor "SRC.SE5.JON.3.5-10" "Jonah" "3:5-10"
      "Nineveh turns from violence and God relents"
      "וְיָשֻׁבוּ אִישׁ מִדַּרְכּוֹ הָרָעָה וּמִן־הֶחָמָס אֲשֶׁר בְּכַפֵּיהֶם מִי־יוֹדֵעַ יָשׁוּב וְנִחַם הָאֱלֹהִים ... וַיַּרְא הָאֱלֹהִים אֶת־מַעֲשֵׂיהֶם כִּי־שָׁבוּ מִדַּרְכָּם הָרָעָה וַיִּנָּחֶם הָאֱלֹהִים עַל־הָרָעָה"
      "wəyāšubû ʾîš middarkô hārāʿâ ûmin-heḥāmās ʾăšer bəkappêhem mî-yôdēaʿ yāšûb wəniḥam hāʾĕlōhîm ... wayyarʾ hāʾĕlōhîm ʾet-maʿăśêhem kî-šābû middarkām hārāʿâ wayyinnāḥem hāʾĕlōhîm ʿal-hārāʿâ"
      [lexical "שׁוּב" "šûb"
          "Qal jussive/imperfect (wəyāšubû, yāšûb) and perfect (šābû) applied in 3:8-10 \
           both to Nineveh's turning from its evil way and to God's turning from fierce \
           anger."
          ["turn back", "repent", "relent"],
       lexical "חָמָס" "ḥāmās"
          "Masculine singular noun in the king's decree of 3:8 ('from the violence that \
           is in their hands')."
          ["violence", "wrong", "oppression"],
       lexical "נָחַם" "nāḥam"
          "Niphal perfect (wəniḥam, 3:9) and wayyiqtol (wayyinnāḥem, 3:10), stating that \
           God relented concerning the calamity he had spoken of doing to them."
          ["relent", "reconsider", "turn aside from judgment"]]
      [mtWitness "Jonah 3:5-10"
          "Reports fasting and sackcloth across Nineveh from the king to the animals \
           (3:5-8), the royal question mî-yôdēaʿ (who knows? 3:9), and God seeing their \
           deeds (maʿăśêhem) and relenting from the calamity announced in 3:4 (3:10)."
          "Attested in WLC. Note the parallel verb pair šûb and nāḥam for both the city \
           and God.",
       witness "MurXII and LXX, Jonah 3:5-10"
          "MurXII preserves Jonah 3 matching MT; in 3:4 LXX reads 'three days' against MT \
           'forty days', while 3:5-10 agrees closely, rendering wayyinnāḥem as metenoēsen \
           ho theos (God relented)."
          "Hebrew and Greek witnesses both link God's relenting directly to seeing \
           Nineveh's deeds."]
      "Prophetic narrative"
      "The narrator describes the people and king of Nineveh responding to Jonah's \
       announcement (3:4), followed by God observing their deeds and not bringing the \
       calamity.",

    anchor "SRC.SE5.JON.4.1-9" "Jonah" "4:1-9"
      "Jonah's anger at God's mercy and the shade plant"
      "וַיֵּרַע אֶל־יוֹנָה רָעָה גְדוֹלָה וַיִּחַר לוֹ ... כִּי יָדַעְתִּי כִּי אַתָּה אֵל־חַנּוּן וְרַחוּם אֶרֶךְ אַפַּיִם וְרַב־חֶסֶד וְנִחָם עַל־הָרָעָה ... הַהֵיטֵב חָרָה לָךְ"
      "wayyēraʿ ʾel-yônâ rāʿâ gədôlâ wayyiḥar lô ... kî yādaʿtî kî ʾattâ ʾēl-ḥannûn wəraḥûm ʾerek ʾappayim wərab-ḥesed wəniḥām ʿal-hārāʿâ ... hahêṭēb ḥārâ lāk"
      [lexical "רָעַע" "rāʿaʿ"
          "Qal wayyiqtol (wayyēraʿ) with cognate accusative rāʿâ gədôlâ in 4:1, echoing \
           hārāʿâ (the calamity) from which God relented in 3:10."
          ["be exceedingly displeasing", "seem a great evil"],
       lexical "חָרָה" "ḥārâ"
          "Qal wayyiqtol (wayyiḥar lô, 4:1) and Qal perfect (ḥārâ lāk, 4:4, 4:9) in \
           YHWH's repeated question: 'Do you do well to be angry?'"
          ["burn with anger", "be furious", "be angry"],
       lexical "חַנּוּן" "ḥannûn"
          "Masculine singular adjective in Jonah's quotation of Exodus 34:6 in 4:2, given \
           as his reason for fleeing to Tarshish."
          ["gracious", "merciful"]]
      [mtWitness "Jonah 4:1-9"
          "Connects 3:10 and 4:1 by repeating the root r-ʿ-ʿ (Nineveh's evil way, God's \
           averted calamity, Jonah's great displeasure), followed by Jonah's citation of \
           Exodus 34:6 (4:2) and the rising and withering of the qîqāyôn plant (4:6-9)."
          "Attested in WLC.",
       witness "MurXII and LXX, Jonah 4:1-9"
          "MurXII preserves Jonah 4 matching MT consonants; LXX renders ḥārâ as elypēthē \
           (was grieved) and translates qîqāyôn as kolokynthē (gourd)."
          "Preserves Jonah's complaint quoting Exodus 34:6 and YHWH's repeated question."]
      "Prophetic dialogue with an object lesson"
      "Jonah complains to YHWH outside Nineveh after the city is spared; YHWH questions \
       Jonah's anger first over Nineveh and then over the withered shade plant.",

    -- =========================================================================
    -- VI. Micah (5 anchors)
    -- =========================================================================
    anchor "SRC.SE5.MIC.2.1-5" "Micah" "2:1-5"
      "Coveting and seizing fields, houses, and family inheritance"
      "הוֹי חֹשְׁבֵי־אָוֶן וּפֹעֲלֵי רָע עַל־מִשְׁכְּבוֹתָם בְּאוֹר הַבֹּקֶר יַעֲשׂוּהָ כִּי יֶשׁ־לְאֵל יָדָם וְחָמְדוּ שָׂדוֹת וְגָזָלוּ וּבָתִּים וְנָשָׂאוּ וְעָשְׁקוּ גֶּבֶר וּבֵיתוֹ וְאִישׁ וְנַחֲלָתוֹ"
      "hôy ḥōšəbê-ʾāwen ûpōʿălê rāʿ ʿal-miškəbôtām bəʾôr habbōqer yaʿăśûhā kî yeš-ləʾēl yādām wəḥāmədû śādôt wəgāzālû ûbāttîm wənāśāʾû wəʿāšəqû geber ûbêtô wəʾîš wənaḥălātô"
      [lexical "חָמַד" "ḥāmad"
          "Qal perfect with sequential waw, third common plural (wəḥāmədû) in 2:2, using \
           the same verb as Exodus 20:17 before wəgāzālû (and they seize)."
          ["covet", "desire"],
       lexical "גָּזַל" "gāzal"
          "Qal perfect with waw in pausal form (wəgāzālû) in 2:2, paired with taking \
           houses and oppressing a man and his household."
          ["seize", "rob", "plunder by force"],
       lexical "נַחֲלָה" "naḥălâ"
          "Feminine singular noun with third masculine singular suffix (wənaḥălātô) in \
           2:2, naming the family land portion taken from its owner."
          ["ancestral inheritance", "family patrimony", "land allotment"]]
      [mtWitness "Micah 2:1-5"
          "Pronounces woe on those who devise harm on their beds and carry it out at \
           morning light 'because it is in the power of their hand' (kî yeš-ləʾēl yādām, \
           2:1), seizing fields, houses, and ancestral holdings (2:2), and announces they \
           will have no one to cast the measuring line in YHWH's assembly (2:5)."
          "MT idiom yeš-ləʾēl yādām ('it is in the power of their hand', compare Genesis \
           31:29) is attested in WLC; LXX read ləʾēl as negative lōʾ.",
       witness "MurXII and LXX, Micah 2:1-5"
          "MurXII preserves portions of Micah 2 matching MT; LXX renders 2:1b as 'because \
           they did not lift their hands to God' while matching the seizure of fields and \
           houses in 2:2."
          "Hebrew and Greek witnesses agree on the charge of seizing fields and houses."]
      "Prophetic woe oracle"
      "Micah addresses Judean landholders and planners of wrongdoing who use their power \
       to seize other households' fields, homes, and inherited plots.",

    anchor "SRC.SE5.MIC.3.1-12" "Micah" "3:1-12"
      "Bribed leaders, paid prophets, and Zion plowed as a field"
      "שֹׂנְאֵי טוֹב וְאֹהֲבֵי רָע גֹּזְלֵי עוֹרָם מֵעֲלֵיהֶם ... רָאשֶׁיהָ בְּשֹׁחַד יִשְׁפֹּטוּ וְכֹהֲנֶיהָ בִּמְחִיר יוֹרוּ וּנְבִיאֶיהָ בְּכֶסֶף יִקְסֹמוּ וְעַל־יְהוָה יִשָּׁעֵנוּ לֵאמֹר הֲלוֹא יְהוָה בְּקִרְבֵּנוּ ... צִיּוֹן שָׂדֶה תֵחָרֵשׁ"
      "śōnəʾê ṭôb wəʾōhăbê rāʿ gōzəlê ʿôrām mēʿălêhem ... rāʾšeyhā bəšōḥad yišpōṭû wəkōhăneyhā bimḥîr yôrû ûnəbîʾeyhā bəkesep yiqsōmû wəʿal-YHWH yiššāʿēnû lēʾmōr hălôʾ YHWH bəqirbēnû ... ṣiyyôn śādeh tēḥārēš"
      [lexical "שֹׁחַד" "šōḥad"
          "Masculine singular noun with bə- (bəšōḥad) in 3:11, naming what Zion's heads \
           accept when judging (yišpōṭû)."
          ["bribe", "corrupt payment"],
       lexical "מְחִיר" "məḥîr"
          "Masculine singular noun with bə- (bimḥîr) in 3:11, naming what Zion's priests \
           charge when giving Torah instruction (yôrû)."
          ["price", "fee", "hire"],
       lexical "קָסַם" "qāsam"
          "Qal imperfect, third masculine plural (yiqsōmû) in 3:11, applied to \
           Jerusalem's prophets who give oracles for silver, echoing 3:5 ('peace' when \
           fed, war when unpaid)."
          ["practice divination", "divine"]]
      [mtWitness "Micah 3:1-12"
          "Moves from rulers depicted as flaying and chopping the people like meat in a \
           pot (3:2-3; Ketiv rāʿ / Qere rāʿâ), to prophets who prophesy according to pay \
           (3:5-7), to bribed heads, fee-taking priests, and paid prophets who lean on \
           YHWH saying 'Is not YHWH in our midst?' (3:11), ending with Zion plowed as a \
           field (3:12, quoted in Jeremiah 26:18)."
          "Attested in WLC. Jeremiah 26:18-19 cites 3:12 verbatim as a warning that \
           prompted Hezekiah's entreaty.",
       witness "MurXII and LXX, Micah 3:1-12"
          "MurXII preserves parts of Micah 3 matching MT; LXX preserves both the meat-pot \
           imagery (3:2-3) and the announcement that Zion will be plowed as a field (3:12)."
          "Hebrew and Greek witnesses agree across the indictment and closing verdict."]
      "Prophetic judgment oracle against leaders"
      "Addressed directly to the heads of Jacob, rulers of Israel, prophets, and priests \
       in Jerusalem who rely on YHWH's presence while taking bribes and fees.",

    anchor "SRC.SE5.MIC.4.1-5" "Micah" "4:1-5"
      "Swords into plowshares, vine and fig tree, and walking in YHWH's name"
      "וְכִתְּתוּ חַרְבֹתֵיהֶם לְאִתִּים וַחֲנִיתֹתֵיהֶם לְמַזְמֵרוֹת לֹא־יִשְׂאוּ גּוֹי אֶל־גּוֹי חֶרֶב וְלֹא־יִלְמְדוּן עוֹד מִלְחָמָה וְיָשְׁבוּ אִישׁ תַּחַת גַּפְנוֹ וְתַחַת תְּאֵנָתוֹ וְאֵין מַחֲרִיד ... כִּי כָּל־הָעַמִּים יֵלְכוּ אִישׁ בְּשֵׁם אֱלֹהָיו וַאֲנַחְנוּ נֵלֵךְ בְּשֵׁם־יְהוָה אֱלֹהֵינוּ לְעוֹלָם וָעֶד"
      "wəkittətû ḥarbōtêhem ləʾittîm waḥănîtōtêhem ləmazmērôt lōʾ-yiśʾû gôy ʾel-gôy ḥereb wəlōʾ-yilmədûn ʿôd milḥāmâ wəyāšəbû ʾîš taḥat gapnô wətaḥat təʾēnātô wəʾên maḥărîd ... kî kol-hāʿammîm yēləkû ʾîš bəšēm ʾĕlōhāyw waʾănaḥnû nēlēk bəšēm-YHWH ʾĕlōhênû ləʿôlām wāʿed"
      [lexical "כָּתַת" "kātat"
          "Piel perfect with sequential waw, third common plural (wəkittətû) in 4:3, \
           hammering swords into plowshares and spears into pruning hooks (reversed in \
           Joel 3:10)."
          ["beat", "hammer down", "recast"],
       lexical "מַחֲרִיד" "maḥărîd"
          "Hiphil participle, masculine singular of ḥārad in 4:4 (wəʾên maḥărîd, 'with \
           none to make them afraid')."
          ["one who terrifies", "frightener"],
       lexical "שֵׁם" "šēm"
          "Masculine singular noun in 4:5 contrasting all peoples walking each in the \
           name of its god with 'we will walk in the name of YHWH our God forever and \
           ever'."
          ["name", "reputation", "identity"]]
      [mtWitness "Micah 4:1-5"
          "Parallels Isaiah 2:2-4 in 4:1-3 (with plural yiśʾû and paragogic yilmədûn), \
           then adds each person sitting under vine and fig tree with none to frighten \
           them (4:4) and the contrast between other peoples' gods and Israel's walk in \
           YHWH's name (4:5)."
          "Attested in WLC. Verse 4:5 has no parallel in Isaiah 2.",
       witness "MurXII, 8HevXIIgr, and LXX, Micah 4:1-5"
          "MurXII and 8HevXIIgr preserve portions of Micah 4 matching MT; LXX preserves \
           both the beating of weapons into tools (4:3) and the two-clause contrast of \
           4:5."
          "Attested consistently in Hebrew and Greek witnesses."]
      "Prophetic oracle of future peace in Zion"
      "Placed directly after the ruin of Zion in 3:12, portraying many nations coming to \
       Mount Zion for Torah instruction (4:1-4) and closing in the first-person plural \
       voice of Israel ('we will walk', 4:5).",

    anchor "SRC.SE5.MIC.5.2-5" "Micah" "5:2-5"
      "Ruler from small Bethlehem whose origins are from ancient days"
      "וְאַתָּה בֵּית־לֶחֶם אֶפְרָתָה צָעִיר לִהְיוֹת בְּאַלְפֵי יְהוּדָה מִמְּךָ לִי יֵצֵא לִהְיוֹת מוֹשֵׁל בְּיִשְׂרָאֵל וּמוֹצָאֹתָיו מִקֶּדֶם מִימֵי עוֹלָם ... וְעָמַד וְרָעָה בְּעֹז יְהוָה ... וְהָיָה זֶה שָׁלוֹם"
      "wəʾattâ bêt-leḥem ʾeprātâ ṣāʿîr lihyôt bəʾalpê yəhûdâ mimməkā lî yēṣēʾ lihyôt môšēl bəyiśrāʾēl ûmôṣāʾōtāyw miqqedem mîmê ʿôlām ... wəʿāmad wərāʿâ bəʿōz YHWH ... wəhāyâ zeh šālôm"
      [lexical "צָעִיר" "ṣāʿîr"
          "Masculine singular adjective in MT 5:1 describing Bethlehem Ephrathah as small \
           among the clans (ʾalpê) of Judah."
          ["small", "little", "insignificant"],
       lexical "מוֹצָאוֹת" "môṣāʾôt"
          "Feminine plural noun with third masculine singular suffix (ûmôṣāʾōtāyw) in \
           MT 5:1."
          ["origins", "descent", "goings-forth"],
       lexical "עוֹלָם" "ʿôlām"
          "Masculine singular noun in construct mîmê ʿôlām ('from days of old' / 'from \
           ancient days') in MT 5:1, paired with miqqedem."
          ["antiquity", "remote past", "eternity"]]
      [mtWitness "MT Micah 5:1-4 (English Micah 5:2-5)"
          "English Micah 5:2-5 corresponds to MT Micah 5:1-4. Announces a ruler emerging \
           from Bethlehem to shepherd in YHWH's strength to the ends of the earth, \
           followed by wəhāyâ zeh šālôm ('and this one shall be peace', MT 5:4a) before \
           the clause on Assyria's invasion."
          "Attested in WLC. Both the temporal range of miqqedem mîmê ʿôlām and whether \
           wəhāyâ zeh šālôm closes MT 5:4a or opens the Assyrian clause can be read in \
           more than one way.",
       witness "MurXII and LXX, Micah 5:1-4"
          "MurXII preserves MT Micah 5:1-2 matching MT; LXX renders bəʾalpê as en \
           chiliasin (among the thousands) and môṣāʾōtāyw as hai exodoi autou (his \
           goings-out), while Matthew 2:6 paraphrases Bethlehem as oudamōs elachistē \
           (by no means least)."
          "MT and LXX agree on Bethlehem's smallness; Matthew 2:6 rephrases the clause \
           negatively."]
      "Prophetic royal promise oracle"
      "Addressed to Bethlehem Ephrathah amid siege against Israel's ruler (5:1) and \
       Assyrian threat (5:5-6), promising a future ruler who will shepherd Judah's remnant.",

    anchor "SRC.SE5.MIC.7.18-20" "Micah" "7:18-20"
      "Who is a God like you, pardoning iniquity and delighting in steadfast love?"
      "מִי־אֵל כָּמוֹךָ נֹשֵׂא עָוֺן וְעֹבֵר עַל־פֶּשַׁע לִשְׁאֵרִית נַחֲלָתוֹ לֹא־הֶחֱזִיק לָעַד אַפּוֹ כִּי־חָפֵץ חֶסֶד הוּא ... וְתַשְׁלִיךְ בִּמְצֻלוֹת יָם כָּל־חַטֹּאותָם תִּתֵּן אֱמֶת לְיַעֲקֹב חֶסֶד לְאַבְרָהָם"
      "mî-ʾēl kāmôkā nōśēʾ ʿāwōn wəʿōbēr ʿal-pešaʿ lišʾērît naḥălātô lōʾ-heḥĕzîq lāʿad ʾappô kî-ḥāpēṣ ḥesed hûʾ ... wətašlîk bimṣulôt yām kol-ḥaṭṭōʾtām tittēn ʾĕmet ləyaʿăqōb ḥesed ləʾabrāhām"
      [lexical "נָשָׂא" "nāśāʾ"
          "Qal active participle, masculine singular (nōśēʾ ʿāwōn, 'lifting/forgiving \
           iniquity') in 7:18, echoing Exodus 34:7."
          ["lift", "bear away", "forgive"],
       lexical "חָפֵץ" "ḥāpēṣ"
          "Qal verbal adjective in 7:18 (kî-ḥāpēṣ ḥesed hûʾ, 'for he delights in \
           steadfast love'), contrasted with not retaining anger forever."
          ["delight in", "take pleasure in", "desire"],
       lexical "חֶסֶד" "ḥesed"
          "Masculine singular noun occurring in 7:18 and 7:20 (paired with ʾĕmet, \
           faithfulness), tied to the oath sworn to Jacob and Abraham."
          ["steadfast love", "loyalty", "mercy"]]
      [mtWitness "Micah 7:18-20"
          "Opens with wordplay on the prophet's name Micah (mî-ʾēl kāmôkā, 'who is a God \
           like you?'), contrasts non-permanent anger with delight in ḥesed (7:18), and \
           closes with casting sins into the depths of the sea and keeping oaths to Jacob \
           and Abraham (7:19-20)."
          "Attested in WLC; 7:19 shifts from first-person plural 'our iniquities' to \
           third-person plural 'all their sins'.",
       witness "MurXII and LXX, Micah 7:18-20"
          "MurXII preserves fragments of Micah 7 matching MT; LXX reads 'all our sins' \
           (pasas tas hamartias hēmōn) in 7:19, smoothing the pronoun shift."
          "Hebrew and Greek witnesses agree on the closing hymn apart from the pronoun \
           in 7:19."]
      "Closing hymn of praise and trust"
      "Spoken in the community's voice directly to God at the close of the book, invoking \
       the remnant of YHWH's inheritance and the ancestral oaths to Jacob and Abraham.",

    -- =========================================================================
    -- VII. Nahum (3 anchors)
    -- =========================================================================
    anchor "SRC.SE5.NAH.1.9-15" "Nahum" "1:9-15"
      "Breaking the yoke-bar and the runner announcing peace on the mountains"
      "וְעִנִּתִךְ לֹא אֲעַנֵּךְ עוֹד וְעַתָּה אֶשְׁבֹּר מֹטֵהוּ מֵעָלָיִךְ וּמוֹסְרֹתַיִךְ אֲנַתֵּק ... הִנֵּה עַל־הֶהָרִים רַגְלֵי מְבַשֵּׂר מַשְׁמִיעַ שָׁלוֹם חָגִּי יְהוּדָה חַגַּיִךְ"
      "wəʿinnitik lōʾ ʾăʿannēk ʿôd wəʿattâ ʾešbōr mōṭēhû mēʿālāyik ûmôsərōtayik ʾănattēq ... hinnēh ʿal-hehārîm raglê məbaśśēr mašmîaʿ šālôm ḥoggî yəhûdâ ḥaggayik"
      [lexical "מוֹט" "môṭ"
          "Masculine singular noun with third masculine singular suffix (mōṭēhû, defective \
           holem) in MT 1:13, object of ʾešbōr (I will break)."
          ["yoke-bar", "carrying-pole", "yoke"],
       lexical "מְבַשֵּׂר" "məbaśśēr"
          "Piel participle, masculine singular of bāśar in MT 2:1 (English 1:15), paired \
           with mašmîaʿ šālôm (announcing peace), paralleling Isaiah 52:7."
          ["herald of good news", "messenger of glad tidings"],
       lexical "בְּלִיַּעַל" "bəliyyaʿal"
          "Masculine singular noun in 1:11 ('counselor of wickedness') and MT 2:1 ('the \
           wicked one shall never again pass through you')."
          ["wickedness", "worthlessness", "destroyer"]]
      [mtWitness "MT Nahum 1:9-14 and 2:1 (English Nahum 1:9-15)"
          "English Nahum 1:15 corresponds to MT Nahum 2:1. Alternates between second-person \
           feminine addresses to Judah (1:12-13, MT 2:1) and second-person masculine address \
           to the adversary (1:14), announcing broken shackles and the celebration of Judah's \
           festivals."
          "Attested in WLC, preserving the abrupt shifts in grammatical gender between \
           Nineveh and Judah.",
       witness "MurXII and LXX, Nahum 1:9-15"
          "MurXII preserves Nahum 1:9-14 and 2:1 matching MT consonants; LXX renders \
           məbaśśēr mašmîaʿ šālôm as euangelizomenou kai apangellontos eirēnēn."
          "Hebrew and Greek witnesses agree on the broken-yoke and peace-messenger wording \
           (also echoed in Isaiah 52:7 and Romans 10:15)."]
      "Prophetic oracle of deliverance and judgment"
      "Addresses Judah and the Assyrian adversary in alternating verses: Judah is told its \
       yoke will be broken and its feasts kept, while Nineveh's ruler is told its name will \
       end.",

    anchor "SRC.SE5.NAH.2.11-13" "Nahum" "2:11-13"
      "Taunt over the lions' den and 'behold, I am against you'"
      "אַיֵּה מְעוֹן אֲרָיוֹת וּמִרְעֶה הוּא לַכְּפִרִים ... הִנְנִי אֵלַיִךְ נְאֻם יְהוָה צְבָאוֹת וְהִבְעַרְתִּי בֶעָשָׁן רִכְבָּהּ וּכְפִירַיִךְ תֹּאכַל חָרֶב"
      "ʾayyēh məʿôn ʾărāyôt ûmirʿeh hûʾ lakkəpirîm ... hinənî ʾēlayik nəʾum YHWH ṣəbāʾôt wəhibʿartî beʿāšān rikbāh ûkəpîrayik tōʾkal ḥāreb"
      [lexical "אֲרִי" "ʾărî"
          "Masculine plural noun (ʾărāyôt) paired with kəpîrîm (young lions) and lābîʾ \
           (lioness) in MT 2:12-13, depicting Nineveh as a den of lions."
          ["lion", "fierce lion"],
       lexical "טֶרֶף" "ṭerep"
          "Masculine singular noun repeated in MT 2:13-14 ('filling its caves with prey'; \
           'I will cut off your prey from the earth')."
          ["prey", "plunder", "torn spoil"],
       lexical "הִנְנִי אֵלַיִךְ" "hinənî ʾēlayik"
          "Presentative particle with first-person suffix plus preposition ʾel with second \
           feminine singular suffix in MT 2:14 ('behold, I am against you')."
          ["behold, I am against you", "challenge formula"]]
      [mtWitness "MT Nahum 2:12-14 (English Nahum 2:11-13)"
          "English Nahum 2:11-13 corresponds to MT Nahum 2:12-14. MT 2:14 reads third-person \
           feminine suffix rikbāh (her chariots) amid second-person feminine suffixes \
           addressed to Nineveh."
          "MT rikbāh differs from Qumran and LXX in 2:14.",
       witness "4QpNah (4Q169), MurXII, and LXX, Nahum 2:12-14"
          "4QpNah (col. I) preserves MT Nahum 2:12-14, reading rwbkh (your multitude) \
           where MT has rikbāh (her chariots) and applying the lion image to a 'Lion of \
           Wrath'; LXX agrees with 4QpNah via plēthos sou (your multitude), while MurXII \
           matches MT."
          "Early witnesses diverge between 'her chariots' (MT, MurXII) and 'your multitude' \
           (4QpNah, LXX)."]
      "Prophetic taunt and judgment oracle"
      "Addressed rhetorically to Nineveh in the feminine singular, asking where the lions' \
       den has gone and pronouncing YHWH's direct opposition against the city.",

    anchor "SRC.SE5.NAH.3.1-7.18-19" "Nahum" "3:1-7, 18-19"
      "Woe to the bloody city, public exposure, and the closing question"
      "הוֹי עִיר דָּמִים כֻּלָּהּ כַּחַשׁ פֶּרֶק מְלֵאָה לֹא יָמִישׁ טָרֶף ... הִנְנִי אֵלַיִךְ נְאֻם יְהוָה צְבָאוֹת וְגִלֵּיתִי שׁוּלַיִךְ עַל־פָּנָיִךְ ... כִּי עַל־מִי לֹא־עָבְרָה רָעָתְךָ תָּמִיד"
      "hôy ʿîr dāmîm kullāh kaḥaš pereq məlēʾâ lōʾ yāmîš ṭārep ... hinənî ʾēlayik nəʾum YHWH ṣəbāʾôt wəgillêtî šûlayik ʿal-pānāyik ... kî ʿal-mî lōʾ-ʿābərâ rāʿātəkā tāmîd"
      [lexical "עִיר דָּמִים" "ʿîr dāmîm"
          "Construct phrase opening 3:1 ('city of bloodshed'), followed by kaḥaš (deceit), \
           pereq (plunder), and ṭārep (prey)."
          ["bloody city", "city of bloodshed", "city of slaughter"],
       lexical "שׁוּלַיִם" "šûlayim"
          "Dual noun with second feminine singular suffix (šûlayik) governed by Piel \
           wəgillêtî ('I will lift your skirts over your face') in 3:5."
          ["skirts", "hem of a robe"],
       lexical "רָעָה" "rāʿâ"
          "Feminine singular noun with second masculine singular suffix (rāʿātəkā) in the \
           closing question of 3:19: 'Upon whom has your unceasing cruelty not passed?'"
          ["cruelty", "evil", "harm"]]
      [mtWitness "Nahum 3:1-7, 18-19"
          "Opens with a woe on Nineveh's bloodshed and plunder (3:1-3), pronounces public \
           stripping and filth-throwing on the personified city (3:4-7), and closes with a \
           dirge over Assyria's king and an unanswered question (3:18-19), paralleling the \
           unanswered closing question of Jonah 4:11."
          "Attested in WLC.",
       witness "4QpNah (4Q169), MurXII, and LXX, Nahum 3:1-7, 18-19"
          "4QpNah (cols. II-III) preserves Nahum 3:1-7 closely and applies the 'bloody \
           city' to a rival group in Jerusalem; MurXII preserves Nahum 3:1-7 and 3:18-19; \
           LXX closely follows both 3:1-7 and 3:18-19."
          "Broad agreement across 4QpNah, MurXII, MT, and LXX."]
      "Prophetic woe oracle and closing taunt"
      "Addressed rhetorically to Nineveh (feminine singular in 3:1-7) and to the king of \
       Assyria (masculine singular in 3:18-19), naming all who hear the news of Assyria's \
       fall as clapping their hands.",

    -- =========================================================================
    -- VIII. Habakkuk (4 anchors)
    -- =========================================================================
    anchor "SRC.SE5.HAB.1.2-4" "Habakkuk" "1:2-4"
      "How long? Cry against violence and paralyzed law"
      "עַד־אָנָה יְהוָה שִׁוַּעְתִּי וְלֹא תִשְׁמָע אֶזְעַק אֵלֶיךָ חָמָס וְלֹא תוֹשִׁיעַ ... עַל־כֵּן תָּפוּג תּוֹרָה וְלֹא־יֵצֵא לָנֶצַח מִשְׁפָּט כִּי רָשָׁע מַכְתִּיר אֶת־הַצַּדִּיק עַל־כֵּן יֵצֵא מִשְׁפָּט מְעֻקָּל"
      "ʿad-ʾānâ YHWH šiwwaʿtî wəlōʾ tišmāʿ ʾezʿaq ʾēleykā ḥāmās wəlōʾ tôšîaʿ ... ʿal-kēn tāpûg tôrâ wəlōʾ-yēṣēʾ lāneṣaḥ mišpāṭ kî rāšāʿ maktîr ʾet-haṣṣaddîq ʿal-kēn yēṣēʾ mišpāṭ məʿuqqāl"
      [lexical "חָמָס" "ḥāmās"
          "Masculine singular noun cried out to YHWH in 1:2 and repeated in 1:3 alongside \
           wrongdoing and destruction."
          ["violence", "wrongdoing", "wrong"],
       lexical "פּוּג" "pûg"
          "Qal imperfect, third feminine singular (tāpûg) in 1:4 with tôrâ (law/instruction) \
           as subject."
          ["grow numb", "become slack", "be paralyzed"],
       lexical "מְעֻקָּל" "məʿuqqāl"
          "Hapax legomenon Pual participle of ʿāqal modifying mišpāṭ (justice) in 1:4, \
           after the wicked surround the righteous."
          ["twisted", "perverted", "crooked"]]
      [mtWitness "Habakkuk 1:2-4"
          "Opens the book with the prophet addressing YHWH directly rather than the people, \
           asking why YHWH does not hear or save while law grows slack and justice goes \
           forth twisted."
          "Attested in WLC.",
       witness "1QpHab and LXX, Habakkuk 1:2-4"
          "1QpHab (col. I) preserves fragments of Habakkuk 1:2-4 matching MT; LXX renders \
           tāpûg tôrâ as dieskedastai nomos (the law has been scattered/broken) and \
           mišpāṭ məʿuqqāl as krima diestrammenon (perverted judgment)."
          "Hebrew and Greek witnesses agree on the opening lament over failed justice."]
      "Prophetic complaint"
      "Habakkuk addresses YHWH directly concerning domestic violence, strife, and distorted \
       courts in Judah.",

    anchor "SRC.SE5.HAB.1.12-17" "Habakkuk" "1:12-17"
      "Protesting the use of a more wicked nation to swallow the righteous"
      "טְהוֹר עֵינַיִם מֵרְאוֹת רָע וְהַבִּיט אֶל־עָמָל לֹא תוּכָל לָמָּה תַבִּיט בּוֹגְדִים תַּחֲרִישׁ בְּבַלַּע רָשָׁע צַדִּיק מִמֶּנּוּ ... הַעַל כֵּן יָרִיק חֶרְמוֹ וְתָמִיד לַהֲרֹג גּוֹיִם לֹא יַחְמוֹל"
      "ṭəhôr ʿênayim mērəʾôt rāʿ wəhabbîṭ ʾel-ʿāmāl lōʾ tûkāl lāmmâ tabbîṭ bôgədîm taḥărîš bəballaʿ rāšāʿ ṣaddîq mimmennû ... haʿal kēn yārîq ḥermô wətāmîd lahărōg gôyim lōʾ yaḥmôl"
      [lexical "בָּלַע" "bālaʿ"
          "Piel infinitive construct (bəballaʿ) in 1:13 with rāšāʿ (the wicked) as subject \
           and ṣaddîq mimmennû (one more righteous than himself) as object."
          ["swallow up", "devour", "engulf"],
       lexical "חָרַשׁ" "ḥāraš"
          "Hiphil imperfect, second masculine singular (taḥărîš) in 1:13, asking why YHWH \
           stays silent."
          ["keep silent", "remain inactive", "hold one's peace"],
       lexical "חֶרֶם" "ḥerem"
          "Masculine singular noun (ḥerem II, dragnet, with suffix ḥermô) in 1:15-17, \
           depicting the invader netting nations and offering sacrifices and incense to \
           his net."
          ["dragnet", "seine net"]]
      [mtWitness "Habakkuk 1:12-17"
          "Answers YHWH's announcement of the Chaldeans (1:5-11) by appealing to YHWH's \
           pure eyes and asking why YHWH looks on silently while a treacherous invader \
           swallows one more righteous (1:13). In 1:12 MT reads lōʾ nāmût (we shall not \
           die), noted in rabbinic tradition as a Tiqqun Soferim for lōʾ tāmût (you shall \
           not die)."
          "Attested in WLC; 1:17 diverges between MT and 1QpHab.",
       witness "1QpHab and LXX, Habakkuk 1:12-17"
          "1QpHab (cols. V-VI) preserves Habakkuk 1:12-17 and reads ḥrbw (his sword) in \
           1:17 where MT has ḥermô (his net); LXX agrees with MT via amphiblēstron autou \
           (his dragnet)."
          "Qumran reads 'sword' (ḥrbw) where MT and LXX read 'dragnet' (ḥermô)."]
      "Prophetic disputation and second complaint"
      "Habakkuk speaks directly to YHWH after the oracle announcing the Chaldeans (1:5-11), \
       questioning how a God of pure eyes can allow a ruthless conqueror to empty his net \
       continually on the nations.",

    anchor "SRC.SE5.HAB.2.6-20" "Habakkuk" "2:6-20"
      "Five woes on plunder, blood-built cities, forest ruin, and mute idols"
      "הוֹי הַמַּרְבֶּה לֹּא־לוֹ ... הוֹי בֹּנֶה עִיר בְּדָמִים וְכוֹנֵן קִרְיָה בְּעַוְלָה ... כִּי תִּמָּלֵא הָאָרֶץ לָדַעַת אֶת־כְּבוֹד יְהוָה כַּמַּיִם יְכַסּוּ עַל־יָם ... וַיהוָה בְּהֵיכַל קָדְשׁוֹ הַס מִפָּנָיו כָּל־הָאָרֶץ"
      "hôy hammarbeh llōʾ-lô ... hôy bōneh ʿîr bədāmîm wəkônēn qiryâ bəʿawlâ ... kî timmālēʾ hāʾāreṣ lādaʿat ʾet-kəbôd YHWH kammayim yəkassû ʿal-yām ... waYHWH bəhêkal qodšô has mippānāyw kol-hāʾāreṣ"
      [lexical "הוֹי" "hôy"
          "Interjection opening five parallel taunts (2:6, 2:9, 2:12, 2:15, 2:19), \
           introduced in 2:6 as a taunt-song spoken by the plundered peoples."
          ["woe", "alas", "funeral cry"],
       lexical "עַוְלָה" "ʿawlâ"
          "Feminine singular noun with bə- (bəʿawlâ) paired with bədāmîm (with bloodshed) \
           in 2:12 in the woe on building a city."
          ["injustice", "iniquity", "wrongdoing"],
       lexical "הַס" "has"
          "Interjection closing the unit in 2:20 ('hush before him, all the earth'), \
           contrasting YHWH in his holy temple with silent wood and stone idols (2:18-19)."
          ["hush", "be silent", "keep silence"]]
      [mtWitness "Habakkuk 2:6-20"
          "Pronounces five woes: amassing what is not one's own through pledges (2:6-8), \
           building a high nest by unjust gain (2:9-11), building a city by bloodshed \
           (2:12-14), forcing neighbors to drink and doing violence to Lebanon and its \
           beasts (2:15-17), and calling on mute wood and stone (2:18-20)."
          "MT 2:16 reads hēʿārēl (show your uncircumcision); Qumran and ancient versions \
           read the metathesized consonants hrʿl (stagger).",
       witness "1QpHab, 8HevXIIgr, and LXX, Habakkuk 2:6-20"
          "1QpHab (cols. VIII-XIII) preserves all five woes, reading hrʿl (stagger) in \
           2:16 in agreement with LXX (saleuthēti) and Peshitta against MT hēʿārēl, and \
           applies the woes to a Jerusalem 'Wicked Priest'; 8HevXIIgr preserves the kaige \
           Greek text."
          "Qumran and LXX concur on 'stagger' (hrʿl) against MT hēʿārēl in 2:16."]
      "Fivefold woe taunt song and closing call to silence"
      "Spoken in the voice of the plundered nations (2:6) against the arrogant conqueror \
       introduced in 2:4-5, closing with a call for all the earth to keep silence before \
       YHWH in his temple (2:20).",

    anchor "SRC.SE5.HAB.3.17-19" "Habakkuk" "3:17-19"
      "Rejoicing in YHWH when fig, vine, olive, field, flock, and herd fail"
      "כִּי־תְאֵנָה לֹא־תִפְרָח וְאֵין יְבוּל בַּגְּפָנִים כִּחֵשׁ מַעֲשֵׂה־זַיִת וּשְׁדֵמוֹת לֹא־עָשָׂה אֹכֶל ... וַאֲנִי בַּיהוָה אֶעְלוֹזָה אָגִילָה בֵּאלֹהֵי יִשְׁעִי"
      "kî-təʾēnâ lōʾ-tiprāḥ wəʾên yəbûl baggəpānîm kiḥēš maʿăśēh-zayit ûšədēmôt lōʾ-ʿāśâ ʾōkel ... waʾănî baYHWH ʾeʿlôzâ ʾāgîlâ bēʾlōhê yišʿî"
      [lexical "כָּחַשׁ" "kāḥaš"
          "Piel perfect, third masculine singular (kiḥēš) in 3:17 with maʿăśēh-zayit (the \
           yield of the olive) as subject."
          ["fail", "disappoint", "prove barren"],
       lexical "עָלַז" "ʿālaz"
          "Qal cohortative, first common singular (ʾeʿlôzâ) paired with ʾāgîlâ in 3:18, \
           introduced by adversative waʾănî ('yet I')."
          ["exult", "rejoice", "triumph"],
       lexical "יֵשַׁע" "yēšaʿ"
          "Masculine singular noun with first-person suffix (yišʿî) in construct \
           bēʾlōhê yišʿî ('in the God of my salvation') in 3:18."
          ["salvation", "deliverance", "saving help"]]
      [mtWitness "Habakkuk 3:17-19"
          "Closes the prayer of Habakkuk (3:1-19) by listing the failure of six food \
           sources (fig, vine, olive, grainfield, flock, herd) in 3:17, followed by \
           first-person resolution to rejoice in YHWH and walk on high places (3:18-19)."
          "Attested in WLC. 1QpHab ends at Habakkuk 2:20 and does not include Habakkuk 3.",
       witness "MurXII, 8HevXIIgr, and LXX, Habakkuk 3:17-19"
          "MurXII and 8HevXIIgr preserve portions of Habakkuk 3 including 3:17-19; LXX \
           renders bēʾlōhê yišʿî as epi tōi theōi tōi sōtēri mou (in God my savior)."
          "Attested in Judaean Desert Hebrew and Greek scrolls as well as MT and LXX."]
      "Closing confession of trust in a prayer"
      "Spoken in the first-person singular by the prophet after the prayer of 3:1-16, \
       closing with a musical rubric 'to the choirmaster with stringed instruments' \
       (3:19b).",

    -- =========================================================================
    -- IX. Zephaniah (4 anchors)
    -- =========================================================================
    anchor "SRC.SE5.ZEPH.1.12-18" "Zephaniah" "1:12-18"
      "Complacent Jerusalemites and the Day of YHWH's wrath"
      "וּפָקַדְתִּי עַל־הָאֲנָשִׁים הַקֹּפְאִים עַל־שִׁמְרֵיהֶם הָאֹמְרִים בִּלְבָבָם לֹא־יֵיטִיב יְהוָה וְלֹא יָרֵעַ ... גַּם־כַּסְפָּם גַּם־זְהָבָם לֹא־יוּכַל לְהַצִּילָם בְּיוֹם עֶבְרַת יְהוָה"
      "ûpāqadtî ʿal-hāʾănāšîm haqqōpəʾîm ʿal-šimrêhem hāʾōmərîm bilbābām lōʾ-yêṭîb YHWH wəlōʾ yārēaʿ ... gam-kaspām gam-zəhābām lōʾ-yûkal ləhaṣṣîlām bəyôm ʿebrat YHWH"
      [lexical "קָפָא" "qāpāʾ"
          "Qal active participle, masculine plural (haqqōpəʾîm) in 1:12 followed by \
           ʿal-šimrêhem ('thickening on their dregs/lees')."
          ["thicken", "congeal", "settle on dregs"],
       lexical "יָטַב" "yāṭab"
          "Hiphil imperfect, third masculine singular (yêṭîb) paired with Hiphil yārēaʿ \
           ('do harm') under negation in the quoted inner speech of 1:12."
          ["do good", "act favorably"],
       lexical "עֶבְרָה" "ʿebrâ"
          "Feminine singular construct (yôm ʿebrat YHWH, 'day of the wrath of YHWH') in \
           1:15 and 1:18, where neither silver nor gold can deliver them."
          ["wrath", "fury", "outpouring of anger"]]
      [mtWitness "Zephaniah 1:12-18"
          "Announces that YHWH will search Jerusalem with lamps to call to account those \
           settled on their dregs who say in their hearts 'YHWH will not do good, nor will \
           he do harm' (1:12), followed by the Day-of-YHWH poem declaring that silver and \
           gold cannot deliver (1:14-18)."
          "Attested in WLC. Verse 1:18's announcement of a sudden end of all inhabitants \
           of the earth stands directly before the call to seek YHWH in 2:1-3.",
       witness "MurXII and LXX, Zephaniah 1:12-18"
          "MurXII preserves portions of Zephaniah 1 matching MT; LXX renders haqqōpəʾîm \
           (thickening on lees) as tous kataphronountas (those who despise)."
          "Hebrew and Greek witnesses agree on the quoted denial of divine action and the \
           inability of silver and gold to save."]
      "Prophetic judgment oracle and Day-of-YHWH poem"
      "Addressed to inhabitants of Jerusalem during the reign of Josiah (1:1), naming \
       those settled in complacency who say in their hearts that YHWH neither helps nor \
       harms.",

    anchor "SRC.SE5.ZEPH.2.1-3" "Zephaniah" "2:1-3"
      "Seek righteousness, seek humility; perhaps you may be hidden"
      "בַּקְּשׁוּ אֶת־יְהוָה כָּל־עַנְוֵי הָאָרֶץ אֲשֶׁר מִשְׁפָּטוֹ פָּעָלוּ בַּקְּשׁוּ־צֶדֶק בַּקְּשׁוּ עֲנָוָה אוּלַי תִּסָּתְרוּ בְּיוֹם אַף־יְהוָה"
      "baqqəšû ʾet-YHWH kol-ʿanwê hāʾāreṣ ʾăšer mišpāṭô pāʿālû baqqəšû-ṣedeq baqqəšû ʿănāwâ ʾûlay tissātərû bəyôm ʾap-YHWH"
      [lexical "עָנָו" "ʿānāw"
          "Masculine plural construct (ʿanwê hāʾāreṣ, 'humble of the land') in 2:3, \
           further defined by the relative clause 'who have carried out his justice'."
          ["humble", "meek", "lowly"],
       lexical "עֲנָוָה" "ʿănāwâ"
          "Feminine singular abstract noun paired with ṣedeq (righteousness) as parallel \
           objects of the imperative baqqəšû (seek) in 2:3."
          ["humility", "meekness", "lowliness"],
       lexical "אוּלַי" "ʾûlay"
          "Particle of contingency ('perhaps') introducing the Niphal imperfect \
           tissātərû ('you may be hidden') in 2:3 (compare Amos 5:15 and Joel 2:14)."
          ["perhaps", "it may be"]]
      [mtWitness "Zephaniah 2:1-3"
          "Summons the nation to gather before the decree takes effect (2:1-2) and directs \
           all the humble of the land who enact YHWH's justice to seek YHWH, \
           righteousness, and humility so that perhaps they may be hidden on the day of \
           YHWH's anger (2:3)."
          "Attested in WLC.",
       witness "MurXII, 8HevXIIgr, and LXX, Zephaniah 2:1-3"
          "MurXII and 8HevXIIgr preserve portions of Zephaniah 2 matching MT; LXX renders \
           ʿănāwâ as praütēta (meekness) and ʾûlay as hopōs (so that / in order that)."
          "MT preserves the contingent 'perhaps' (ʾûlay), which LXX softens to a purpose \
           conjunction."]
      "Prophetic call to seek YHWH"
      "Addressed first to the 'shameless nation' (2:1) and then specifically to all the \
       humble of the land who have carried out YHWH's justice (2:3).",

    anchor "SRC.SE5.ZEPH.3.1-8" "Zephaniah" "3:1-8"
      "Officials, judges, prophets, and priests contrasted with righteous YHWH"
      "שָׂרֶיהָ בְקִרְבָּהּ אֲרָיוֹת שֹׁאֲגִים שֹׁפְטֶיהָ זְאֵבֵי עֶרֶב לֹא גָרְמוּ לַבֹּקֶר נְבִיאֶיהָ פֹּחֲזִים אַנְשֵׁי בֹּגְדוֹת כֹּהֲנֶיהָ חִלְּלוּ־קֹדֶשׁ חָמְסוּ תוֹרָה יְהוָה צַדִּיק בְּקִרְבָּהּ לֹא יַעֲשֶׂה עַוְלָה"
      "śāreyhā bəqirbāh ʾărāyôt šōʾăgîm šōpəṭeyhā zəʾēbê ʿereb lōʾ gārəmû labbōqer nəbîʾeyhā pōḥăzîm ʾanšê bōgədôt kōhăneyhā ḥilləlû-qōdeš ḥāməsû tôrâ YHWH ṣaddîq bəqirbāh lōʾ yaʿăśeh ʿawlâ"
      [lexical "פָּחַז" "pāḥaz"
          "Qal active participle, masculine plural (pōḥăzîm) modifying Jerusalem's \
           prophets in 3:4, paired with ʾanšê bōgədôt (treacherous men)."
          ["reckless", "insolent", "unruly"],
       lexical "חָמַס" "ḥāmas"
          "Qal perfect, third common plural (ḥāməsû tôrâ) in 3:4, paired with \
           ḥilləlû-qōdeš (they profaned what is holy) in the charge against the priests."
          ["do violence to", "violate", "wrong"],
       lexical "צַדִּיק" "ṣaddîq"
          "Masculine singular adjective predicated of YHWH in Jerusalem's midst in 3:5 \
           ('he does no injustice; morning by morning he brings his justice to light')."
          ["righteous", "just", "upright"]]
      [mtWitness "Zephaniah 3:1-8"
          "Indicts four leadership groups in Jerusalem: officials (roaring lions), judges \
           (evening wolves leaving nothing for morning), prophets (reckless, treacherous \
           men), and priests (profaning the holy and doing violence to Torah), contrasting \
           them with YHWH's daily justice (3:5) and closing with YHWH's rising and fire \
           (3:8)."
          "MT 3:8 reads ləʿad (for prey / forever); LXX points the consonants as ləʿēd \
           (for a witness).",
       witness "MurXII and LXX, Zephaniah 3:1-8"
          "MurXII preserves Zephaniah 3:1-6 agreeing with MT; LXX renders pōḥăzîm as \
           pneumatophoroi (wind-borne), ḥāməsû tôrâ as asebousin nomon (act impiously \
           toward law), and ləʿad in 3:8 as eis martyrion (for a testimony)."
          "Hebrew and Greek witnesses agree on the four leadership groups while differing \
           on the vocalization of lʿd in 3:8."]
      "Prophetic woe oracle against Jerusalem"
      "Addressed to the rebellious, defiled, oppressing city of Jerusalem (3:1), naming \
       its officials, judges, prophets, and priests, and closing with an address to those \
       told to wait for YHWH (3:8).",

    anchor "SRC.SE5.ZEPH.3.9-13" "Zephaniah" "3:9-13"
      "Pure speech for the peoples and a humble, truthful remnant"
      "כִּי־אָז אֶהְפֹּךְ אֶל־עַמִּים שָׂפָה בְרוּרָה לִקְרֹא כֻלָּם בְּשֵׁם יְהוָה לְעָבְדוֹ שְׁכֶם אֶחָד ... וְהִשְׁאַרְתִּי בְקִרְבֵּךְ עַם עָנִי וָדָל וְחָסוּ בְּשֵׁם יְהוָה ... לֹא־יַעֲשׂוּ עַוְלָה וְלֹא־יְדַבְּרוּ כָזָב"
      "kî-ʾāz ʾehpōk ʾel-ʿammîm śāpâ bərûrâ liqrōʾ kullām bəšēm YHWH ləʿobdô šəkem ʾeḥād ... wəhišʾartî bəqirbēk ʿam ʿānî wādāl wəḥāsû bəšēm YHWH ... lōʾ-yaʿăśû ʿawlâ wəlōʾ-yədabbərû kāzāb"
      [lexical "שָׂפָה בְרוּרָה" "śāpâ bərûrâ"
          "Feminine singular noun with Qal passive participle of bārar in 3:9 ('a pure \
           lip/speech'), contrasting with the confused speech (śāpâ) of Genesis 11:1-9."
          ["pure speech", "purified lip", "cleansed language"],
       lexical "שְׁכֶם אֶחָד" "šəkem ʾeḥād"
          "Masculine singular noun with numeral ('one shoulder') used adverbially after \
           ləʿobdô ('to serve him') in 3:9."
          ["one shoulder", "single accord", "shoulder to shoulder"],
       lexical "עָנִי וָדָל" "ʿānî wādāl"
          "Paired adjectives modifying ʿam (a people) left in Jerusalem's midst in 3:12, \
           who take refuge in YHWH's name and speak no falsehood (3:13)."
          ["humble and lowly", "afflicted and poor"]]
      [mtWitness "Zephaniah 3:9-13"
          "Opens with kî-ʾāz ('for at that time'), joining 3:8 to the promise to turn a \
           pure lip to peoples so all call on YHWH's name and serve him with one shoulder \
           (3:9), bring offerings from beyond the rivers of Cush (3:10), remove proud \
           boasters (3:11), and leave a humble, lowly, truthful remnant (3:12-13)."
          "Attested in WLC. In 3:10 the referent of ʿătāray bat-pûṣay ('my suppliants, \
           the daughter of my dispersed ones') is read either as foreign worshipers or as \
           scattered Judean exiles.",
       witness "MurXII and LXX, Zephaniah 3:9-13"
          "MurXII preserves Zephaniah 3:9-13 matching MT; LXX renders šəkem ʾeḥād as \
           hypo zygon hena (under one yoke) and retains the call of all peoples on the \
           name of the Lord."
          "Hebrew and Greek witnesses agree on the turn to pure speech and a humble \
           remnant."]
      "Prophetic oracle of purification and restoration"
      "Spoken to Jerusalem in the second feminine singular (3:11-12), looking also to the \
       peoples (3:9) and to suppliants from beyond the rivers of Cush (3:10).",

    -- =========================================================================
    -- X. Haggai (3 anchors)
    -- =========================================================================
    anchor "SRC.SE5.HAG.1.2-11" "Haggai" "1:2-11"
      "Paneled houses, ruined temple, and 'consider your ways'"
      "הַעֵת לָכֶם אַתֶּם לָשֶׁבֶת בְּבָתֵּיכֶם סְפוּנִים וְהַבַּיִת הַזֶּה חָרֵב וְעַתָּה כֹּה אָמַר יְהוָה צְבָאוֹת שִׂימוּ לְבַבְכֶם עַל־דַּרְכֵיכֶם זְרַעְתֶּם הַרְבֵּה וְהָבֵא מְעָט ... וְהַמִּשְׂתַּכֵּר מִשְׂתַּכֵּר אֶל־צְרוֹר נָקוּב"
      "haʿēt lākem ʾattem lāšebet bəbāttêkem səpûnîm wəhabbayit hazzeh ḥārēb wəʿattâ kōh ʾāmar YHWH ṣəbāʾôt śîmû ləbabkem ʿal-darkêkem zəraʿtem harbēh wəhābēʾ məʿāṭ ... wəhammiśtakkēr miśtakkēr ʾel-ṣərôr nāqûb"
      [lexical "סָפַן" "sāpan"
          "Qal passive participle, masculine plural (səpûnîm) modifying 'your houses' in \
           1:4, contrasted with 'this house lies in ruins' (ḥārēb)."
          ["paneled", "roofed over", "ceiled"],
       lexical "שִׂימוּ לְבַבְכֶם" "śîmû ləbabkem"
          "Qal imperative masculine plural with lēbāb ('set your heart upon your ways') \
           repeated in 1:5 and 1:7."
          ["consider carefully", "give attention to"],
       lexical "צְרוֹר נָקוּב" "ṣərôr nāqûb"
          "Masculine singular noun with Qal passive participle of nāqab in 1:6 ('into a \
           pierced pouch'), describing the wage-earner's pay."
          ["bag with holes", "pierced pouch"]]
      [mtWitness "Haggai 1:2-11"
          "Dated to the second year of King Darius (520 BCE). Quotes the people's saying \
           that the time to rebuild YHWH's house has not come (1:2), lists poor yields \
           and leaking wages (1:6), and links the ruined house (ḥārēb, 1:4, 1:9) by \
           sound-play to the drought (ḥōreb, 1:11) YHWH called upon the land."
          "Attested in WLC. The wordplay between ḥārēb (ruined) and ḥōreb (drought) \
           binds 1:4-9 to 1:11.",
       witness "MurXII and LXX, Haggai 1:2-11"
          "MurXII preserves Haggai 1:2-11 matching MT; LXX translates səpûnîm as \
           koilostathmois (paneled) and retains the pierced-pouch figure in 1:6."
          "Hebrew and Greek witnesses agree across the disputation."]
      "Post-exilic prophetic disputation"
      "Spoken by Haggai through governor Zerubbabel and high priest Joshua to the people \
       in Yehud who say the time to rebuild YHWH's house has not yet come.",

    anchor "SRC.SE5.HAG.2.1-5" "Haggai" "2:1-5"
      "Take courage amid the smaller temple and 'my Spirit stands in your midst'"
      "מִי בָכֶם הַנִּשְׁאָר אֲשֶׁר רָאָה אֶת־הַבַּיִת הַזֶּה בִּכְבוֹדוֹ הָרִאשׁוֹן וּמָה אַתֶּם רֹאִים אֹתוֹ עַתָּה הֲלוֹא כָמֹהוּ כְּאַיִן בְּעֵינֵיכֶם וְעַתָּה חֲזַק זְרֻבָּבֶל ... וְרוּחִי עֹמֶדֶת בְּתוֹכְכֶם אַל־תִּירָאוּ"
      "mî bākem hannišʾār ʾăšer rāʾâ ʾet-habbayit hazzeh bikbôdô hāriʾšôn ûmâ ʾattem rōʾîm ʾōtô ʿattâ hălôʾ kāmōhû kəʾayin bəʿênêkem wəʿattâ ḥăzaq zərubbābel ... wərûḥî ʿōmedet bətôkəkem ʾal-tîrāʾû"
      [lexical "כָּבוֹד" "kābôd"
          "Masculine singular noun with suffix (bikbôdô hāriʾšôn, 'in its former glory') \
           in 2:3, contrasting the earlier temple with how the rebuilt house appears now \
           ('as nothing in your eyes')."
          ["glory", "splendor", "honor"],
       lexical "חָזַק" "ḥāzaq"
          "Qal imperative, masculine singular (ḥăzaq) repeated three times in 2:4 to \
           Zerubbabel, Joshua, and all the people of the land, paired with waʿăśû ('and \
           work')."
          ["be strong", "take courage", "stand firm"],
       lexical "רוּחַ" "rûaḥ"
          "Feminine singular noun with suffix and Qal active participle (wərûḥî ʿōmedet \
           bətôkəkem, 'and my Spirit stands in your midst') in 2:5, followed by \
           ʾal-tîrāʾû ('do not fear')."
          ["Spirit", "breath", "wind"]]
      [mtWitness "Haggai 2:1-5"
          "Addresses survivors who saw the first temple before 586 BCE. MT 2:5a begins \
           with a hanging accusative clause (ʾet-haddābār ʾăšer-kārattî ʾittəkem, 'the \
           word that I covenanted with you when you came out of Egypt') without a \
           governing finite verb."
          "MT 2:3-4 and 2:5b are clear in WLC; MT 2:5a is absent from LXX.",
       witness "MurXII, 4QXII^e, and LXX, Haggai 2:1-5"
          "MurXII and 4QXII^e preserve portions of Haggai 2; LXX lacks the \
           exodus-covenant clause of MT 2:5a, moving directly from 'I am with you' to \
           'and my Spirit stands in your midst, fear not'."
          "MT includes the exodus-word clause in 2:5a; LXX omits it."]
      "Post-exilic prophetic oracle of encouragement"
      "Delivered in the seventh month of Darius's second year (520 BCE) to governor \
       Zerubbabel, high priest Joshua, and all the remnant of the people rebuilding the \
       temple.",

    anchor "SRC.SE5.HAG.2.10-19" "Haggai" "2:10-19"
      "Priestly ruling on holiness, corpse-defilement, and laying the temple foundation"
      "הֵן יִשָּׂא־אִישׁ בְּשַׂר־קֹדֶשׁ בִּכְנַף בִּגְדוֹ וְנָגַע בִּכְנָפוֹ אֶל־הַלֶּחֶם ... הֲיִקְדָּשׁ וַיַּעֲנוּ הַכֹּהֲנִים וַיֹּאמְרוּ לֹא ... אִם־יִגַּע טְמֵא־נֶפֶשׁ בְּכָל־אֵלֶּה הֲיִטְמָא וַיַּעֲנוּ הַכֹּהֲנִים וַיֹּאמְרוּ יִטְמָא ... כֵּן הָעָם־הַזֶּה וְכֵן־הַגּוֹי הַזֶּה לְפָנַי"
      "hēn yiśśāʾ-ʾîš bəśar-qōdeš biknap bigdô wənāgaʿ biknāpô ʾel-halleḥem ... hăyiqdāš wayyaʿănû hakkōhănîm wayyōʾmərû lōʾ ... ʾim-yiggaʿ ṭəmēʾ-nepeš bəkol-ʾēlleh hăyiṭmāʾ wayyaʿănû hakkōhănîm wayyōʾmərû yiṭmāʾ ... kēn hāʿām-hazzeh wəkēn-haggôy hazzeh ləpānay"
      [lexical "תּוֹרָה" "tôrâ"
          "Feminine singular noun in 2:11 ('ask the priests for a ruling/torah'), \
           introducing two ritual-contact questions."
          ["legal ruling", "instruction", "torah"],
       lexical "קָדַשׁ" "qādaš"
          "Qal imperfect, third masculine singular with interrogative ha- (hăyiqdāš) in \
           2:12, answered lōʾ ('no'): secondary contact with holy meat does not make \
           ordinary food holy."
          ["become holy", "be consecrated"],
       lexical "טָמֵא" "ṭāmēʾ"
          "Construct adjective ṭəmēʾ-nepeš (one defiled by a corpse) and Qal imperfect \
           yiṭmāʾ in 2:13, answered yiṭmāʾ ('it becomes unclean'): defilement passes by \
           contact."
          ["defiled", "ritually unclean", "impure"]]
      [mtWitness "Haggai 2:10-19"
          "Applies the priests' two answers to 'this people and this nation' and all the \
           work of their hands (2:14), recalls prior blight and meager harvests (2:15-17), \
           and sets a turning point from the twenty-fourth day of the ninth month when the \
           temple foundation was laid ('from this day on I will bless you', 2:18-19)."
          "Attested in WLC. The phrase 'this people and this nation' (hāʿām-hazzeh ... \
           haggôy hazzeh) in 2:14 leaves its exact referent open between the Judean \
           builders and neighboring peoples.",
       witness "MurXII and LXX, Haggai 2:10-19"
          "MurXII preserves portions of Haggai 2 matching MT; LXX adds a clause at the \
           end of 2:14 condemning 'their morning gains; they shall be pained on account of \
           their toils' (echoing Amos 5:10)."
          "MT and MurXII preserve the shorter Hebrew text; LXX adds an expansion in 2:14."]
      "Prophetic priestly-ruling inquiry and oracle"
      "Haggai questions the priests publicly on the twenty-fourth day of the ninth month \
       (520 BCE) and then addresses the assembled Judean community as the temple \
       foundation is laid.",

    -- =========================================================================
    -- XI. Zechariah (5 anchors)
    -- =========================================================================
    anchor "SRC.SE5.ZECH.1.1-6" "Zechariah" "1:1-6"
      "Do not be like your ancestors; return to me"
      "שׁוּבוּ אֵלַי נְאֻם יְהוָה צְבָאוֹת וְאָשׁוּב אֲלֵיכֶם ... אַל־תִּהְיוּ כַאֲבֹתֵיכֶם ... אַךְ דְּבָרַי וְחֻקַּי אֲשֶׁר צִוִּיתִי אֶת־עֲבָדַי הַנְּבִיאִים הֲלוֹא הִשִּׂיגוּ אֲבֹתֵיכֶם"
      "šûbû ʾēlay nəʾum YHWH ṣəbāʾôt wəʾāšûb ʾălêkem ... ʾal-tihyû kaʾăbōtêkem ... ʾak dəbāray wəḥuqqay ʾăšer ṣiwwîtî ʾet-ʿăbāday hannəbîʾîm hălôʾ hiśśîgû ʾăbōtêkem"
      [lexical "שׁוּב" "šûb"
          "Qal imperative masculine plural (šûbû) answered by Qal cohortative/imperfect \
           (wəʾāšûb) in 1:3 ('return to me ... and I will return to you')."
          ["return", "repent", "turn back"],
       lexical "אָבוֹת" "ʾābôt"
          "Masculine plural noun with kə- and suffix (kaʾăbōtêkem, 'like your fathers') \
           in 1:4-6, contrasting the present listeners with the pre-exilic generation."
          ["ancestors", "forefathers"],
       lexical "נָשַׂג" "nāśag"
          "Hiphil perfect, third common plural (hiśśîgû) in 1:6, with YHWH's words and \
           statutes spoken through the former prophets as subject and 'your ancestors' as \
           object."
          ["overtake", "catch up with", "reach"]]
      [mtWitness "Zechariah 1:1-6"
          "Dated to the eighth month of Darius's second year (520 BCE). Calls the \
           listeners to return and not imitate their ancestors who ignored the former \
           prophets, then quotes the ancestors' own concession that YHWH dealt with them \
           according to their ways (1:6b)."
          "Attested in WLC.",
       witness "MurXII and LXX, Zechariah 1:1-6"
          "MurXII preserves Zechariah 1:1-4 (the closing extant lines of that scroll) \
           matching MT; LXX closely follows both the reciprocal call to return and the \
           reference to the ancestors."
          "Attested consistently across MurXII, MT, and LXX."]
      "Post-exilic prophetic call to return"
      "Addressed by Zechariah to the post-exilic generation in Yehud in 520 BCE, \
       recalling the former prophets' warnings to their pre-exilic ancestors.",

    anchor "SRC.SE5.ZECH.3.1-10" "Zechariah" "3:1-10"
      "Joshua the high priest, ha-satan as accuser, and clean garments"
      "וַיַּרְאֵנִי אֶת־יְהוֹשֻׁעַ הַכֹּהֵן הַגָּדוֹל עֹמֵד לִפְנֵי מַלְאַךְ יְהוָה וְהַשָּׂטָן עֹמֵד עַל־יְמִינוֹ לְשִׂטְנוֹ וַיֹּאמֶר יְהוָה אֶל־הַשָּׂטָן יִגְעַר יְהוָה בְּךָ הַשָּׂטָן ... הֲלוֹא זֶה אוּד מֻצָּל מֵאֵשׁ ... רְאֵה הֶעֱבַרְתִּי מֵעָלֶיךָ עֲוֺנֶךָ וְהַלְבֵּשׁ אֹתְךָ מַחֲלָצוֹת"
      "wayyarʾēnî ʾet-yəhôšuaʿ hakkōhēn haggādôl ʿōmēd lipnê malʾak YHWH wəhaśśāṭān ʿōmēd ʿal-yəmînô ləśiṭnô wayyōʾmer YHWH ʾel-haśśāṭān yigʿar YHWH bəkā haśśāṭān ... hălôʾ zeh ʾûd muṣṣāl mēʾēš ... rəʾēh heʿĕbartî mēʿāleykā ʿăwōnekā wəhalbēš ʾōtəkā maḥălāṣôt"
      [lexical "שָׂטָן" "śāṭān"
          "Masculine singular noun with definite article (haśśāṭān) paired with cognate \
           Qal infinitive ləśiṭnô ('to accuse him') in 3:1, standing at Joshua's right hand \
           (compare Psalm 109:6)."
          ["adversary", "prosecutor", "accuser"],
       lexical "גָּעַר" "gāʿar"
          "Qal jussive, third masculine singular (yigʿar) repeated in 3:2 ('YHWH rebuke \
           you, ha-satan'), calling Joshua a brand plucked from the fire."
          ["rebuke", "silence", "reprove"],
       lexical "מַחֲלָצוֹת" "maḥălāṣôt"
          "Feminine plural noun in 3:4 naming the clean festive garments placed on Joshua \
           in place of filthy garments (bəgādîm ṣōʾîm), linked to 'I have caused your \
           iniquity to pass from you'."
          ["festive robes", "clean garments"]]
      [mtWitness "Zechariah 3:1-10"
          "Fourth night vision: names high priest Joshua standing before the angel of \
           YHWH with haśśāṭān at his right hand (3:1), removes his filthy clothes (3:2-5), \
           charges him to walk in YHWH's ways to retain charge of the house and courts \
           (3:7), and announces the coming servant Branch (ṣemaḥ, 3:8) and neighbors under \
           vine and fig tree (3:10)."
          "Attested in WLC. Note the Hiphil infinitive absolute wəhalbēš used as a finite \
           verb in 3:4; haśśāṭān carries the definite article in Hebrew rather than \
           standing as an anarthrous proper name.",
       witness "4QXII^e and LXX, Zechariah 3:1-10"
          "4QXII^e preserves fragments of Zechariah 3 matching MT; LXX renders haśśāṭān \
           as ho diabolos and ləśiṭnô as tou antikeisthai autōi (to oppose him); Jude 9 \
           echoes the rebuke 'the Lord rebuke you'."
          "LXX translates the Hebrew definite noun haśśāṭān with the Greek noun ho \
           diabolos."]
      "Prophetic courtroom vision and priestly investiture"
      "Shown to Zechariah concerning high priest Joshua and his priestly colleagues (3:8) \
       during the post-exilic rebuilding in Jerusalem.",

    anchor "SRC.SE5.ZECH.4.6-10" "Zechariah" "4:6-10"
      "Not by might nor by power, but by my Spirit"
      "לֹא בְחַיִל וְלֹא בְכֹחַ כִּי אִם־בְּרוּחִי אָמַר יְהוָה צְבָאוֹת ... כִּי מִי בַז לְיוֹם קְטַנּוֹת"
      "lōʾ bəḥayil wəlōʾ bəkōaḥ kî ʾim-bərûḥî ʾāmar YHWH ṣəbāʾôt ... kî mî baz ləyôm qəṭannôt"
      [lexical "חַיִל" "ḥayil"
          "Masculine singular noun negated with lōʾ bə- alongside kōaḥ (strength) in 4:6."
          ["military might", "army", "wealth"],
       lexical "רוּחַ" "rûaḥ"
          "Feminine singular noun with first-person suffix (bərûḥî) after adversative \
           kî ʾim ('but by my Spirit') in 4:6."
          ["Spirit", "breath", "wind"],
       lexical "קְטַנּוֹת" "qəṭannôt"
          "Feminine plural adjective used substantivally in construct yôm qəṭannôt ('day \
           of small things') in 4:10, object of baz ('despised')."
          ["small things", "modest beginnings"]]
      [mtWitness "Zechariah 4:6-10"
          "Stands inside the vision of the golden lampstand and two olive trees (4:1-14) \
           as a word specifically to Zerubbabel: a great mountain becomes a plain, the \
           topstone is brought out amid shouts of 'Grace, grace to it!' (4:7), \
           Zerubbabel's hands finish the house (4:9), and none should despise the day of \
           small things (4:10)."
          "Attested in WLC; the phrase hāʾeben habbədîl in 4:10 is rendered either \
           'plumb line / tin stone' or 'separated/chosen stone'.",
       witness "LXX, Zechariah 4:6-10"
          "Renders lōʾ bəḥayil wəlōʾ bəkōaḥ as ouk en dynamei megalēi oude en ischyi \
           (not by great force nor by strength) and hāʾeben hārōʾšâ (topstone, 4:7) as \
           ton lithon tēs klēronomias (stone of inheritance)."
          "Preserves the contrast between force and Spirit and the question on the day \
           of small things."]
      "Prophetic oracle within a night vision"
      "Delivered through the interpreting angel to Zechariah specifically as 'the word of \
       YHWH to Zerubbabel' during the rebuilding of the Jerusalem temple.",

    anchor "SRC.SE5.ZECH.7.8-14" "Zechariah" "7:8-14"
      "True justice for widow, orphan, stranger, and poor over fasting"
      "מִשְׁפַּט אֱמֶת שְׁפֹטוּ וְחֶסֶד וְרַחֲמִים עֲשׂוּ אִישׁ אֶת־אָחִיו וְאַלְמָנָה וְיָתוֹם גֵּר וְעָנִי אַל־תַּעֲשֹׁקוּ וְרָעַת אִישׁ אָחִיו אַל־תַּחְשְׁבוּ בִּלְבַבְכֶם וַיְמָאֲנוּ לְהַקְשִׁיב"
      "mišpaṭ ʾĕmet šəpōṭû wəḥesed wəraḥămîm ʿăśû ʾîš ʾet-ʾāḥîw wəʾalmānâ wəyātôm gēr wəʿānî ʾal-taʿăšōqû wərāʿat ʾîš ʾāḥîw ʾal-taḥšəbû bilbabkem waymāʾănû ləhaqšîb"
      [lexical "מִשְׁפַּט אֱמֶת" "mišpaṭ ʾĕmet"
          "Construct phrase governed by cognate Qal imperative šəpōṭû ('judge true \
           judgment') in 7:9, paired with practicing steadfast love and compassion toward \
           one's brother."
          ["true justice", "faithful judgment"],
       lexical "גֵּר" "gēr"
          "Masculine singular noun listed with ʾalmānâ (widow), yātôm (orphan), and ʿānî \
           (poor) as the four objects of the prohibition ʾal-taʿăšōqû ('do not oppress') \
           in 7:10."
          ["resident alien", "stranger", "sojourner"],
       lexical "שָׁמִיר" "šāmîr"
          "Masculine singular noun in 7:12 ('they made their heart like flint/emery'), \
           explaining why they refused to hear the Torah and words YHWH sent by his Spirit \
           through the former prophets."
          ["flint", "emery", "hard stone"]]
      [mtWitness "Zechariah 7:8-14"
          "Responds to the Bethel delegation's question about keeping fifth-month mourning \
           fasts (7:1-7) by summarizing the words of the former prophets (7:9-10) and \
           attributing the exile to stubborn refusal to listen (7:11-14)."
          "Attested in WLC.",
       witness "LXX, Zechariah 7:8-14"
          "Preserves the four protected groups (widow, orphan, proselyte, poor) in 7:10 \
           and renders 'heart of šāmîr' in 7:12 as kardian apeithē (a disobedient heart)."
          "Hebrew and Greek witnesses agree across the summary of duties and the account \
           of exile."]
      "Prophetic response to a ritual inquiry"
      "Addressed to the delegation from Bethel, the priests, and all the people of the \
       land in the fourth year of King Darius (518 BCE).",

    anchor "SRC.SE5.ZECH.9.9-10" "Zechariah" "9:9-10"
      "Humble king on a donkey and cutting off chariots and battle bow"
      "גִּילִי מְאֹד בַּת־צִיּוֹן הָרִיעִי בַּת יְרוּשָׁלַיִם הִנֵּה מַלְכֵּךְ יָבוֹא לָךְ צַדִּיק וְנוֹשָׁע הוּא עָנִי וְרֹכֵב עַל־חֲמוֹר וְעַל־עַיִר בֶּן־אֲתֹנוֹת וְהִכְרַתִּי־רֶכֶב מֵאֶפְרַיִם וְסוּס מִירוּשָׁלַיִם וְנִכְרְתָה קֶשֶׁת מִלְחָמָה וְדִבֶּר שָׁלוֹם לַגּוֹיִם"
      "gîlî məʾōd bat-ṣiyyôn hārîʿî bat yərûšālayim hinnēh malkēk yābôʾ lāk ṣaddîq wənôšāʿ hûʾ ʿānî wərōkēb ʿal-ḥămôr wəʿal-ʿayir ben-ʾătōnôt wəhikrattî-rekeb mēʾeprayim wəsûs mîrûšālayim wənikrətâ qešet milḥāmâ wədibber šālôm laggôyim"
      [lexical "נוֹשָׁע" "nôšāʿ"
          "Niphal participle, masculine singular of yāšaʿ in 9:9 ('saved' or \
           'vindicated'); LXX renders this with active participle sōzōn ('saving')."
          ["saved", "vindicated", "delivered"],
       lexical "עָנִי" "ʿānî"
          "Masculine singular adjective in 9:9 paired with 'riding on a donkey, on a \
           colt, the foal of a donkey'."
          ["humble", "lowly", "afflicted"],
       lexical "כָּרַת" "kārat"
          "Hiphil perfect with waw (wəhikrattî, 'I will cut off') and Niphal (wənikrətâ, \
           'shall be cut off') in 9:10, removing chariot from Ephraim, horse from \
           Jerusalem, and the battle bow."
          ["cut off", "remove", "destroy"]]
      [mtWitness "Zechariah 9:9-10"
          "Preserves Qere perpetuum yrwšlm (vocalized yərûšālayim), passive Niphal \
           nôšāʿ (saved/vindicated), and first-person verb wəhikrattî ('I will cut off') \
           in 9:10, followed immediately by battle-bow and warrior imagery in 9:13-15."
          "Attested in WLC; MT passive nôšāʿ and first-person wəhikrattî differ from LXX \
           active sōzōn and third-person exolethreusei.",
       witness "LXX, Zechariah 9:9-10"
          "Translates nôšāʿ actively as sōzōn (saving), ʿānî as praüs (gentle/meek), and \
           wəhikrattî in third person as exolethreusei (he will destroy chariots); 9:9 is \
           cited in Matthew 21:5 and John 12:15."
          "Early Greek witness showing active voice for nôšāʿ and third-person subject \
           for cutting off chariots."]
      "Prophetic royal announcement oracle"
      "Addressed to Daughter Zion and Daughter Jerusalem, announcing the arrival of their \
       king, the cutting off of war gear from Ephraim and Jerusalem, and peace spoken to \
       the nations.",

    -- =========================================================================
    -- XII. Malachi (4 anchors)
    -- =========================================================================
    anchor "SRC.SE5.MAL.1.6-14" "Malachi" "1:6-14"
      "Blemished sacrifices, priestly contempt, and pure offering among nations"
      "בֵּן יְכַבֵּד אָב וְעֶבֶד אֲדֹנָיו וְאִם־אָב אָנִי אַיֵּה כְבוֹדִי ... וְכִי־תַגִּישׁוּן עִוֵּר לִזְבֹּחַ אֵין רָע ... הַקְרִיבֵהוּ נָא לְפֶחָתֶךָ הֲיִרְצְךָ ... כִּי מִמִּזְרַח־שֶׁמֶשׁ וְעַד־מְבוֹאוֹ גָּדוֹל שְׁמִי בַּגּוֹיִם וּבְכָל־מָקוֹם מֻקְטָר מֻגָּשׁ לִשְׁמִי וּמִנְחָה טְהוֹרָה"
      "bēn yəkabbēd ʾāb wəʿebed ʾădōnāyw wəʾim-ʾāb ʾānî ʾayyēh kəbôdî ... wəkî-taggîšûn ʿiwwēr lizbōaḥ ʾên rāʿ ... haqrîbēhû nāʾ ləpeḥātekā hăyirṣəkā ... kî mimmizraḥ-šemeš wəʿad-məbôʾô gādôl šəmî baggôyim ûbəkol-māqôm muqṭār muggāš lišmî ûminḥâ ṭəhôrâ"
      [lexical "פֶּחָה" "peḥâ"
          "Masculine singular Persian loanword with suffix (ləpeḥātekā, 'to your \
           governor') in 1:8, used in the question asking whether the governor would \
           accept a blind or lame animal."
          ["governor", "provincial ruler"],
       lexical "מִנְחָה טְהוֹרָה" "minḥâ ṭəhôrâ"
          "Feminine singular noun with adjective in 1:11, contrasted with the blemished \
           offerings brought in Jerusalem."
          ["pure offering", "unblemished tribute"],
       lexical "גּוֹיִם" "gôyim"
          "Masculine plural noun with bə- (baggôyim, 'among the nations') repeated three \
           times in 1:11 and again in 1:14."
          ["nations", "Gentiles", "peoples"]]
      [mtWitness "Malachi 1:6-14"
          "Uses verbless and participial clauses in 1:11 (gādôl šəmî ... muqṭār muggāš), \
           which in Hebrew carry no explicit tense marker and allow either present ('is \
           great / is offered') or future ('will be great / will be offered') translation."
          "Attested in WLC; the verbless syntax of 1:11 permits present or future time \
           reference.",
       witness "LXX, Malachi 1:6-14"
          "Renders 1:11 with present/perfect indicative verbs (dedoxastai, 'has been \
           glorified'; prosagetai, 'is offered')."
          "Old Greek renders the tenseless Hebrew clauses in present time."]
      "Prophetic disputation oracle"
      "YHWH addresses the Jerusalem priests (1:6) who despise his name by offering blind, \
       lame, and sick animals on the altar while saying 'What a weariness!' (1:13).",

    anchor "SRC.SE5.MAL.2.10-16" "Malachi" "2:10-16"
      "One Father, breaking faith with one's wife, and the syntax of 2:16"
      "הֲלוֹא אָב אֶחָד לְכֻלָּנוּ הֲלוֹא אֵל אֶחָד בְּרָאָנוּ מַדּוּעַ נִבְגַּד אִישׁ בְּאָחִיו ... וְהִיא חֲבֶרְתְּךָ וְאֵשֶׁת בְּרִיתֶךָ ... כִּי־שָׂנֵא שַׁלַּח אָמַר יְהוָה אֱלֹהֵי יִשְׂרָאֵל וְכִסָּה חָמָס עַל־לְבוּשׁוֹ"
      "hălôʾ ʾāb ʾeḥād ləkullānû hălôʾ ʾēl ʾeḥād bərāʾānû maddûaʿ nibgad ʾîš bəʾāḥîw ... wəhîʾ ḥăbertəkā wəʾēšet bərîtekā ... kî-śānēʾ šallaḥ ʾāmar YHWH ʾĕlōhê yiśrāʾēl wəkissâ ḥāmās ʿal-ləbûšô"
      [lexical "בָּגַד" "bāgad"
          "Qal verb occurring five times across 2:10-16 (nibgad, bāgədâ, bāgadtā, \
           yibgōd, tibgōdû), accusing Judean men of breaking faith with one another and \
           with the wife of their youth."
          ["act treacherously", "break faith", "betray"],
       lexical "חֲבֶרֶת" "ḥăberet"
          "Hapax legomenon feminine singular noun with suffix (ḥăbertəkā) in 2:14 paired \
           with ʾēšet bərîtekā ('the wife of your covenant')."
          ["companion", "partner", "consort"],
       lexical "שָׂנֵא" "śānēʾ"
          "Qal perfect, third masculine singular (kî-śānēʾ šallaḥ) in MT 2:16, not \
           first-person singular; the clause's subject and syntax differ across MT, \
           4QXII^a, and LXX."
          ["hate", "spurn", "repudiate"]]
      [mtWitness "Malachi 2:10-16"
          "Appeals to one Father and one God who created them (2:10), charges men with \
           breaking faith against the wife of their youth (2:14-15), and reads kî-śānēʾ \
           šallaḥ ʾāmar YHWH ʾĕlōhê yiśrāʾēl ('for he hates sending away' or 'the one \
           who hates and sends away, says YHWH') followed by 'and covers his garment with \
           violence' (2:16)."
          "Attested in WLC, where third-person śānēʾ and Piel šallaḥ create a major \
           syntactic difficulty compared with Qumran and LXX.",
       witness "4QXII^a (4Q76) and LXX, Malachi 2:10-16"
          "4QXII^a preserves Malachi 2:16 as ky ʾm śnʾt šlḥ ('for if you hate [her], \
           send [her] away'), matching Deuteronomy 24:1-3; LXX reads all' ean misēsas \
           exaposteilēis ('if having hated [her] you send [her] away, ungodliness will \
           cover your thoughts'), likewise taking the husband rather than YHWH as subject \
           of hating."
          "Both 4QXII^a and LXX make the second-person husband the subject of the verb \
           'hate'."]
      "Prophetic disputation on marital fidelity"
      "Addressed to post-exilic Judean men who weep at the altar because their offerings \
       are not regarded (2:13) while breaking faith with the wives of their youth \
       (2:14-16).",

    anchor "SRC.SE5.MAL.2.17" "Malachi" "2:17"
      "Wearying YHWH by calling evildoers good and asking 'Where is the God of justice?'"
      "הוֹגַעְתֶּם יְהוָה בְּדִבְרֵיכֶם וַאֲמַרְתֶּם בַּמָּה הוֹגָעְנוּ בֶּאֱמָרְכֶם כָּל־עֹשֵׂה רָע טוֹב בְּעֵינֵי יְהוָה וּבָהֶם הוּא חָפֵץ אוֹ אַיֵּה אֱלֹהֵי הַמִּשְׁפָּט"
      "hôgaʿtem YHWH bədibrêkem waʾămartem bammâ hôgāʿnû beʾĕmorkem kol-ʿōśēh rāʿ ṭôb bəʿênê YHWH ûbāhem hûʾ ḥāpēṣ ʾô ʾayyēh ʾĕlōhê hammišpāṭ"
      [lexical "יָגַע" "yāgaʿ"
          "Hiphil perfect, second masculine plural (hôgaʿtem) and first plural pausal \
           (hôgāʿnû) in 2:17 ('you have wearied YHWH with your words')."
          ["weary", "exhaust", "tire out"],
       lexical "טוֹב" "ṭôb"
          "Masculine singular predicate adjective applied in the quoted speech to \
           kol-ʿōśēh rāʿ ('every evildoer is good in the eyes of YHWH')."
          ["good", "pleasing", "approved"],
       lexical "אֱלֹהֵי הַמִּשְׁפָּט" "ʾĕlōhê hammišpāṭ"
          "Construct divine title closing 2:17 in the quoted question 'Where is the God \
           of justice?', answered by the coming-messenger oracle in 3:1-5."
          ["the God of justice", "the God of judgment"]]
      [mtWitness "Malachi 2:17"
          "Opens the fourth disputation (Malachi 2:17-3:5) by quoting two statements from \
           the listeners: that every evildoer is good in YHWH's eyes and he delights in \
           them, or 'Where is the God of justice?'"
          "Attested in WLC.",
       witness "4QXII^a and LXX, Malachi 2:17"
          "4QXII^a preserves fragments of Malachi 2:17-3:1 matching MT; LXX renders \
           hôgaʿtem as parōxynate (you have provoked) and preserves the question kai pou \
           estin ho theos tēs dikaiosynēs ('and where is the God of justice?')."
          "Hebrew and Greek witnesses agree on both quoted statements."]
      "Prophetic disputation opening"
      "Malachi addresses Judean listeners whose quoted words accuse YHWH of favoring \
       evildoers or failing to act as the God of justice.",

    anchor "SRC.SE5.MAL.3.6-12" "Malachi" "3:6-12"
      "Unchanging YHWH, withheld tithes, and testing in the storehouse"
      "כִּי אֲנִי יְהוָה לֹא שָׁנִיתִי וְאַתֶּם בְּנֵי־יַעֲקֹב לֹא כְלִיתֶם ... הֲיִקְבַּע אָדָם אֱלֹהִים כִּי אַתֶּם קֹבְעִים אֹתִי ... הָבִיאוּ אֶת־כָּל־הַמַּעֲשֵׂר אֶל־בֵּית הָאוֹצָר ... וּבְחָנוּנִי נָא בָּזֹאת אָמַר יְהוָה צְבָאוֹת"
      "kî ʾănî YHWH lōʾ šānîtî wəʾattem bənê-yaʿăqōb lōʾ kəlîtem ... hăyiqbaʿ ʾādām ʾĕlōhîm kî ʾattem qōbəʿîm ʾōtî ... hābîʾû ʾet-kol-hammaʿăśēr ʾel-bêt hāʾôṣār ... ûbəḥānûnî nāʾ bāzōʾt ʾāmar YHWH ṣəbāʾôt"
      [lexical "שָׁנָה" "šānâ"
          "Qal perfect, first common singular under negation (lōʾ šānîtî, 'I do not \
           change') in 3:6, paired with 'therefore you, children of Jacob, have not come \
           to an end'."
          ["change", "alter", "vary"],
       lexical "קָבַע" "qābaʿ"
          "Rare Qal verb (hăyiqbaʿ, qōbəʿîm) in 3:8-9 (elsewhere only in Proverbs 22:23), \
           used in the charge of withholding tithes and contributions."
          ["rob", "defraud", "cheat"],
       lexical "בָּחַן" "bāḥan"
          "Qal imperative masculine plural with first-person suffix (ûbəḥānûnî nāʾ, 'test \
           me now in this') in 3:10, tied to opening the windows of heaven and rebuking \
           crop pests (3:10-11)."
          ["test", "examine", "prove"]]
      [mtWitness "Malachi 3:6-12"
          "Pairs YHWH's statement 'I, YHWH, do not change' (3:6) with a call to return \
           echoing Zechariah 1:3 (3:7), the charge of withholding tithes and contributions \
           from the temple storehouse so there may be food in his house (3:8-10a), and a \
           promise of rain and protected crops (3:10b-12)."
          "Attested in WLC. Verse 3:10 specifies food in the temple storehouse, rain, and \
           protection of vines from crop pests.",
       witness "4QXII^a and LXX, Malachi 3:6-12"
          "4QXII^a preserves parts of Malachi 3:6-12 matching MT; LXX renders lōʾ šānîtî \
           as ouk ēlloiōmai (I have not altered) and translates qābaʿ as pternisei ('will \
           a person trip up / supplant God?'), echoing the Jacob wordplay from 3:6."
          "Hebrew and Greek witnesses agree on the constancy statement and tithe dispute; \
           LXX links qābaʿ to the Jacob root."]
      "Prophetic disputation on tithes and covenant constancy"
      "YHWH addresses 'children of Jacob' and 'the whole nation' (3:6, 3:9) in \
       Persian-period Yehud who have withheld the full tithe and contributions meant to \
       supply food in the temple storehouse."
  ]

/-- Candidate readings linking the Minor Prophets sources to formal domain
parameters, stating the textual, grammatical, or witness basis for each reading. -/
def se5MinorProphetsReadings : List ReadingOption :=
  [
    -- =========================================================================
    -- I. Hosea Readings
    -- =========================================================================
    { readingId := "R.SE5.HOS1.LITERAL_SIGN_ACT"
      sourceId := "SRC.SE5.HOS.1.2-9"
      label := "The imperative commands a literal marriage and naming act mirroring Israel's unfaithfulness"
      originalBasis := "The imperatives לֵךְ קַח־לְךָ אֵשֶׁת זְנוּנִים ('go, take for yourself a wife of promiscuity', 1:2) are followed by narrative wayyiqtol verbs reporting that Hosea went, married Gomer, and named three children, ending with לֹא־אֶהְיֶה לָכֶם ('I am not I AM to you', 1:9)"
      formalParameterTag := "covenant.hos1.literal_sign_act_covenant_rupture"
      isContested := true },

    { readingId := "R.SE5.HOS1.PROLEPTIC_OR_VISIONARY"
      sourceId := "SRC.SE5.HOS.1.2-9"
      label := "The construct phrase can describe Gomer prospectively or within a prophetic vision"
      originalBasis := "Because אֵשֶׁת זְנוּנִים ('wife of promiscuity') is a descriptive construct phrase without specifying prior conduct, it can be read prospectively of unfaithfulness that developed during the marriage or as a visionary sign rather than a literal marriage to a prostitute"
      formalParameterTag := "hermeneutics.hos1.proleptic_or_visionary_marriage_command"
      isContested := true },

    { readingId := "R.SE5.HOS2.RESTORATIVE_COVENANT_PERSUASION"
      sourceId := "SRC.SE5.HOS.2.14-23"
      label := "Wilderness speech and renewed betrothal replace mastery with justice, mercy, and peace"
      originalBasis := "אָנֹכִי מְפַתֶּיהָ ... וְדִבַּרְתִּי עַל־לִבָּהּ ('I will allure her ... and speak to her heart', MT 2:16) and the threefold betrothal בְּצֶדֶק וּבְמִשְׁפָּט וּבְחֶסֶד וּבְרַחֲמִים (MT 2:21) replace בַּעֲלִי ('my master') with אִישִׁי ('my husband') and break the bow and sword (MT 2:20)"
      formalParameterTag := "covenant.hos2.persuasive_restorative_betrothal"
      isContested := true },

    { readingId := "R.SE5.HOS2.PATRIARCHAL_METAPHOR_TENSION"
      sourceId := "SRC.SE5.HOS.2.14-23"
      label := "The shift from threats of public stripping in 2:2-13 to wilderness persuasion leaves coercive marital imagery in view"
      originalBasis := "MT Hosea 2:16-25 immediately follows threats of stripping, fencing in, and public exposure in MT 2:4-15 (English 2:2-13), and the verb פָּתָה ('allure/entice') carries an ambiguous range in Hebrew (compare Exodus 22:16; Jeremiah 20:7)"
      formalParameterTag := "ethics.hos2.marital_metaphor_coercion_tension"
      isContested := true },

    { readingId := "R.SE5.HOS4.MORAL_ECOLOGICAL_NEXUS"
      sourceId := "SRC.SE5.HOS.4.1-6"
      label := "Swearing, bloodshed, and loss of knowledge are linked directly to the mourning of land and animals"
      originalBasis := "כִּי אֵין־אֱמֶת וְאֵין־חֶסֶד וְאֵין־דַּעַת אֱלֹהִים בָּאָרֶץ (4:1) and the list of perjury, murder, theft, and adultery (4:2) lead directly through עַל־כֵּן תֶּאֱבַל הָאָרֶץ ('therefore the land mourns', 4:3) to the wasting away of beasts, birds, and fish"
      formalParameterTag := "ecology.hos4.moral_breakdown_degrades_creation"
      isContested := true },

    { readingId := "R.SE5.HOS4.COVENANT_CURSE_SANCTION"
      sourceId := "SRC.SE5.HOS.4.1-6"
      label := "The lawsuit frame presents drought and animal loss as covenant sanctions alongside priestly failure"
      originalBasis := "Opening with רִיב לַיהוָה ('YHWH has a lawsuit', 4:1) and moving to the priest's rejection of knowledge and Torah (4:4-6) connects the drying land (4:3) to covenant curse sanctions rather than a purely natural chain of events"
      formalParameterTag := "covenant.hos4.lawsuit_drought_sanction"
      isContested := true },

    { readingId := "R.SE5.HOS10.MORAL_AGRICULTURE_AND_DECEIT"
      sourceId := "SRC.SE5.HOS.10.12-13"
      label := "Sowing righteousness and reaping steadfast love stand opposite plowing wickedness and eating deceit"
      originalBasis := "The imperatives זִרְעוּ לָכֶם לִצְדָקָה קִצְרוּ לְפִי־חֶסֶד (10:12) contrast directly with the perfect verbs חֲרַשְׁתֶּם־רֶשַׁע ... אֲכַלְתֶּם פְּרִי־כָחַשׁ ('you have plowed wickedness ... you have eaten the fruit of deceit', 10:13) and trusting in a multitude of warriors"
      formalParameterTag := "ethics.hos10.moral_sowing_and_reaping"
      isContested := false },

    { readingId := "R.SE5.HOS14.FREELY_GIVEN_HEALING"
      sourceId := "SRC.SE5.HOS.14.1-9"
      label := "After Israel renounces Assyria, horses, and idols, YHWH promises freely given healing and love"
      originalBasis := "Following the confession in MT 14:3-4, YHWH declares אֶרְפָּא מְשׁוּבָתָם אֹהֲבֵם נְדָבָה ('I will heal their turning away; I will love them freely', MT 14:5), using the adverbial noun נְדָבָה ('freewill/freely') for the divine response"
      formalParameterTag := "grace.hos14.freely_given_healing_love"
      isContested := true },

    { readingId := "R.SE5.HOS14.WISDOM_DISCERNMENT_CRITERION"
      sourceId := "SRC.SE5.HOS.14.1-9"
      label := "The closing verse frames YHWH's ways as straight for the righteous and a stumbling place for transgressors"
      originalBasis := "MT 14:10 closes the scroll with כִּי־יְשָׁרִים דַּרְכֵי יְהוָה וְצַדִּקִים יֵלְכוּ בָם וּפֹשְׁעִים יִכָּשְׁלוּ בָם, reusing the root כָּשַׁל ('stumble') from 14:2 to address whoever is wise and discerning"
      formalParameterTag := "epistemology.hos14.wisdom_moral_discernment"
      isContested := true },

    -- =========================================================================
    -- II. Joel Readings
    -- =========================================================================
    { readingId := "R.SE5.JOEL1.ECOLOGICAL_DISASTER_LAMENT"
      sourceId := "SRC.SE5.JOEL.1.1-14"
      label := "Successive locust waves strip crops and halt temple offerings, summoning the whole community to fast"
      originalBasis := "Four locust terms (גָּזָם, אַרְבֶּה, יֶלֶק, חָסִיל, 1:4) strip vines, fig trees, grain, and drink offerings, leading to the imperatives קַדְּשׁוּ־צוֹם קִרְאוּ עֲצָרָה ('consecrate a fast, call a solemn assembly', 1:14) for elders and all inhabitants"
      formalParameterTag := "ecology.joel1.literal_locust_communal_lament"
      isContested := true },

    { readingId := "R.SE5.JOEL1.ALLEGORICAL_IMPERIAL_INVASION"
      sourceId := "SRC.SE5.JOEL.1.1-14"
      label := "Military terms in 1:6 allow the four swarms to be read figuratively as invading armies"
      originalBasis := "Joel 1:6 calls the ravager גּוֹי עָלָה עַל־אַרְצִי ('a nation has come up against my land', powerful and beyond number with lion teeth), and Joel 2 expands the army imagery, supporting a figurative reading of the four waves as successive invaders"
      formalParameterTag := "hermeneutics.joel1.allegorical_four_empires"
      isContested := true },

    { readingId := "R.SE5.JOEL2.NON_COERCIVE_MERCY_WHO_KNOWS"
      sourceId := "SRC.SE5.JOEL.2.12-17"
      label := "Inward turning is paired with 'who knows?', leaving YHWH's relenting unforced"
      originalBasis := "וְקִרְעוּ לְבַבְכֶם וְאַל־בִּגְדֵיכֶם ('rend your heart and not your garments', 2:13) is followed by מִי יוֹדֵעַ יָשׁוּב וְנִחָם ('who knows? he may turn and relent', 2:14), ruling out a guaranteed demand on mercy"
      formalParameterTag := "theology.joel2.non_presumptive_repentance_freedom"
      isContested := true },

    { readingId := "R.SE5.JOEL2.COVENANT_CHARACTER_RELENTING"
      sourceId := "SRC.SE5.JOEL.2.12-17"
      label := "Joel 2:13 extends the Exodus 34:6 attributes by naming YHWH as one who relents over calamity"
      originalBasis := "כִּי־חַנּוּן וְרַחוּם הוּא אֶרֶךְ אַפַּיִם וְרַב־חֶסֶד וְנִחָם עַל־הָרָעָה quotes Exodus 34:6 and appends וְנִחָם עַל־הָרָעָה ('relenting over calamity') in place of Exodus 34:7's clause on visiting iniquity"
      formalParameterTag := "theology.joel2.divine_relenting_character"
      isContested := true },

    { readingId := "R.SE5.JOEL2.CREATION_WIDE_RESTORATION"
      sourceId := "SRC.SE5.JOEL.2.18-27"
      label := "YHWH directly reassures soil and wild animals alongside Zion and promises to repay the locust-eaten years"
      originalBasis := "The prohibitions אַל־תִּירְאִי אֲדָמָה ('do not fear, soil', 2:21) and אַל־תִּירְאוּ בַּהֲמוֹת שָׂדַי ('do not fear, beasts of the field', 2:22) precede וְשִׁלַּמְתִּי לָכֶם אֶת־הַשָּׁנִים אֲשֶׁר אָכַל הָאַרְבֶּה ('I will repay you the years the locust ate', 2:25)"
      formalParameterTag := "ecology.joel2.creation_wide_restitution"
      isContested := false },

    { readingId := "R.SE5.JOEL3.IRONIC_SUMMONS_TO_JUDGMENT"
      sourceId := "SRC.SE5.JOEL.3.9-17"
      label := "The call to forge weapons summons hostile nations to face YHWH's verdict in the Valley of Decision"
      originalBasis := "כֹּתּוּ אִתֵּיכֶם לַחֲרָבוֹת ('beat your plowshares into swords', MT 4:10) and the line הַחַלָּשׁ יֹאמַר גִּבּוֹר אָנִי ('let the weakling say, I am a warrior') summon the nations into עֵמֶק הֶחָרוּץ (LXX κοιλὰς τῆς δίκης, 'valley of verdict', MT 4:14), where YHWH sits to judge them (MT 4:12)"
      formalParameterTag := "eschatology.joel3.ironic_judicial_muster"
      isContested := true },

    { readingId := "R.SE5.JOEL3.COUNTER_PEACE_MILITARIZED_ESCHATOLOGY"
      sourceId := "SRC.SE5.JOEL.3.9-17"
      label := "MT Joel 4:10 directly reverses the wording of Isaiah 2:4 and Micah 4:3, standing in tension with them"
      originalBasis := "Reversing the nouns of Micah 4:3 and Isaiah 2:4 from farm tools back into swords and spears alongside 'consecrate war' (MT 4:9) reflects an oracle of warlike judgment against hostile nations rather than universal disarmament"
      formalParameterTag := "canon.joel3.militant_inversion_of_disarmament"
      isContested := true },

    -- =========================================================================
    -- III. Amos Readings
    -- =========================================================================
    { readingId := "R.SE5.AMOS1.UNIVERSAL_HUMANITARIAN_LAW"
      sourceId := "SRC.SE5.AMOS.1.3-2.8"
      label := "Neighboring nations are indicted for war atrocities under the same term applied to Israel"
      originalBasis := "Damascus, Gaza, Tyre, Edom, Ammon, and Moab are charged with brutal threshing, mass enslavement, treaty breach, ripping open pregnant women, and burning royal bones under the same noun פֶּשַׁע ('transgression') applied to Israel's sale of the righteous and needy in 2:6-7"
      formalParameterTag := "ethics.amos1.universal_international_humanitarian_law"
      isContested := true },

    { readingId := "R.SE5.AMOS1.PROPHETIC_RHETORICAL_TRAP"
      sourceId := "SRC.SE5.AMOS.1.3-2.8"
      label := "The sequence of foreign oracles builds listener agreement before turning the indictment onto Israel"
      originalBasis := "The repeated formula 'for three transgressions ... and for four' circles six surrounding enemies and Judah before expanding at greatest length on Israel's own sale of צַדִּיק ('righteous') and אֶבְיוֹן ('needy') in 2:6-16"
      formalParameterTag := "rhetoric.amos1.entrapment_leading_to_domestic_indictment"
      isContested := true },

    { readingId := "R.SE5.AMOS3.ELECTION_HEIGHTENS_ACCOUNTABILITY"
      sourceId := "SRC.SE5.AMOS.3.1-8"
      label := "Being uniquely known by YHWH is given as the reason Israel is called to account for its iniquities"
      originalBasis := "רַק אֶתְכֶם יָדַעְתִּי מִכֹּל מִשְׁפְּחוֹת הָאֲדָמָה ('only you have I known of all the families of the earth') connects through עַל־כֵּן ('therefore') directly to אֶפְקֹד עֲלֵיכֶם אֵת כָּל־עֲוֺנֹתֵיכֶם ('I will call you to account for all your iniquities', 3:2)"
      formalParameterTag := "justice.amos3.privilege_increases_accountability"
      isContested := true },

    { readingId := "R.SE5.AMOS3.DIVINE_CAUSALITY_OF_CALAMITY"
      sourceId := "SRC.SE5.AMOS.3.1-8"
      label := "Amos 3:6b attributes civic disaster to YHWH's action within the chain of cause-and-effect questions"
      originalBasis := "אִם־תִּהְיֶה רָעָה בְּעִיר וַיהוָה לֹא עָשָׂה ('does calamity occur in a city unless YHWH has done it?', 3:6b; LXX κακία) places civic disaster inside the sequence of seven causal questions leading to YHWH's speech in 3:8, leaving open whether רָעָה refers solely to judicial disaster or broader divine causality"
      formalParameterTag := "theodicy.amos3.divine_agency_in_calamity"
      isContested := true },

    { readingId := "R.SE5.AMOS4.STRUCTURAL_LUXURY_INDICTMENT"
      sourceId := "SRC.SE5.AMOS.4.1-3"
      label := "Samaria's wealthy are indicted for sustaining their banquets by oppressing the poor and crushing the needy"
      originalBasis := "הָעֹשְׁקוֹת דַּלִּים הָרֹצְצוֹת אֶבְיוֹנִים ('who oppress the poor, who crush the needy', 4:1) paired with demanding drink is answered by YHWH's oath נִשְׁבַּע אֲדֹנָי יְהוִה בְּקָדְשׁוֹ ('the Lord YHWH has sworn by his holiness', 4:2)"
      formalParameterTag := "economics.amos4.predatory_luxury_indictment"
      isContested := true },

    { readingId := "R.SE5.AMOS4.GENDERED_SATIRE_CONTESTATION"
      sourceId := "SRC.SE5.AMOS.4.1-3"
      label := "Feminine animal address in 4:1 shifts to masculine plural suffixes in 4:2, raising questions about gendered mockery and scope"
      originalBasis := "פָּרוֹת הַבָּשָׁן ('cows of Bashan') and feminine participles target Samaria's elite women with livestock ridicule, while the masculine plural pronouns עֲלֵיכֶם and אֶתְכֶם in 4:2 broaden the address to the ruling households as a whole"
      formalParameterTag := "hermeneutics.amos4.gendered_satire_and_class_critique"
      isContested := true },

    { readingId := "R.SE5.AMOS7.ANTI_INSTITUTIONAL_PROPHETIC_INDEPENDENCE"
      sourceId := "SRC.SE5.AMOS.7.10-17"
      label := "Read in the present tense, Amos disclaims membership in a prophetic guild tied to the king's sanctuary"
      originalBasis := "The verbless clause לֹא־נָבִיא אָנֹכִי וְלֹא בֶן־נָבִיא אָנֹכִי ('I am not a prophet nor a prophet's son', 7:14) contrasts Amos's herdsman and sycamore-fig trade with Amaziah's order not to prophesy at מִקְדַּשׁ־מֶלֶךְ ('a king's sanctuary', 7:13)"
      formalParameterTag := "authority.amos7.independent_prophetic_conscience"
      isContested := true },

    { readingId := "R.SE5.AMOS7.PAST_TENSE_DIVINE_CALL_DEFENSE"
      sourceId := "SRC.SE5.AMOS.7.10-17"
      label := "Read in the past tense as in LXX, Amos cites his former lay work to show YHWH alone commissioned him"
      originalBasis := "LXX renders 7:14 in the past tense (οὐκ ἤμην προφήτης, 'I was not a prophet'), linking 7:14 directly to the wayyiqtol of 7:15 ('and YHWH took me from following the flock') to ground his authority in YHWH's call rather than reject the prophetic role itself"
      formalParameterTag := "authority.amos7.divine_call_from_lay_vocation"
      isContested := true },

    { readingId := "R.SE5.AMOS8.MARKET_FRAUD_AND_EPISTEMIC_FAMINE"
      sourceId := "SRC.SE5.AMOS.8.4-12"
      label := "Shrinking grain measures, inflating weights, and chafing at Sabbath rest end in a famine of YHWH's words"
      originalBasis := "לְהַקְטִין אֵיפָה וּלְהַגְדִּיל שֶׁקֶל וּלְעַוֵּת מֹאזְנֵי מִרְמָה ('making the ephah small, enlarging the shekel, tilting scales of deceit', 8:5) and buying the poor for silver (8:6) are followed by לֹא־רָעָב לַלֶּחֶם ... כִּי אִם־לִשְׁמֹעַ אֵת דִּבְרֵי יְהוָה ('not a famine of bread ... but of hearing the words of YHWH', 8:11)"
      formalParameterTag := "economics.amos8.market_fraud_and_epistemic_silence"
      isContested := false },

    { readingId := "R.SE5.AMOS9.UNIVERSAL_PROVIDENCE_AND_GENTILE_INCLUSION"
      sourceId := "SRC.SE5.AMOS.9.7-15"
      label := "Israel's exodus is set beside other peoples' migrations, and LXX 9:12 speaks of the remnant of humanity seeking the Lord"
      originalBasis := "הֲלוֹא כִבְנֵי כֻשִׁיִּים אַתֶּם לִי ('are you not like the Cushites to me?', 9:7) applies הֶעֱלֵיתִי ('I brought up') equally to Israel, Philistines, and Arameans, while LXX Amos 9:12 (quoted in Acts 15:16-17) reads 'so that the remnant of humanity may seek [the Lord]'"
      formalParameterTag := "universalism.amos9.exodus_equality_and_gentile_inclusion"
      isContested := true },

    { readingId := "R.SE5.AMOS9.MT_JUDGMENT_AND_TERRITORIAL_RESTORATION"
      sourceId := "SRC.SE5.AMOS.9.7-15"
      label := "MT 9:12 speaks of possessing the remnant of Edom, closing with Israel's territorial and agricultural renewal"
      originalBasis := "MT 9:12 reads יִירְשׁוּ אֶת־שְׁאֵרִית אֱדוֹם ('they shall possess the remnant of Edom'), keeping 9:7 as a rebuke of Israel's presumption while 9:11-15 promises the rebuilding of David's fallen booth and planted cities for Israel"
      formalParameterTag := "eschatology.amos9.mt_territorial_davidic_restoration"
      isContested := true },

    -- =========================================================================
    -- IV. Obadiah Readings
    -- =========================================================================
    { readingId := "R.SE5.OBAD1.HUBRIS_SELF_DECEPTION"
      sourceId := "SRC.SE5.OBAD.1.1-4"
      label := "The pride of Edom's heart deceives it into thinking its rock heights are beyond YHWH's reach"
      originalBasis := "זְדוֹן לִבְּךָ הִשִּׁיאֶךָ ('the insolence of your heart has deceived you', 1:3) answers Edom's inner boast מִי יוֹרִדֵנִי אָרֶץ ('who will bring me down to the ground?') with YHWH's reply מִשָּׁם אוֹרִידְךָ ('from there I will bring you down', 1:4)"
      formalParameterTag := "ethics.obad1.hubris_breeds_self_deception"
      isContested := false },

    { readingId := "R.SE5.OBAD1.PROPORTIONAL_VENGEANCE_METAPHOR"
      sourceId := "SRC.SE5.OBAD.1.16-18"
      label := "Following Edom's looting of Jerusalem in 1:11-14, the fire-and-stubble oracle announces judgment in kind"
      originalBasis := "Placed directly after Edom's gloating, looting, and handing over Judean fugitives (1:11-14) and the talion clause 'as you have done, it shall be done to you' (1:15), וּבֵית עֵשָׂו לְקַשׁ ('and the house of Esau shall be stubble', 1:18) expresses poetic reversal after Jerusalem's destruction"
      formalParameterTag := "theodicy.obad1.trauma_hyperbole_vindication"
      isContested := true },

    { readingId := "R.SE5.OBAD1.ETHNIC_ANNIHILATION_CRITIQUE"
      sourceId := "SRC.SE5.OBAD.1.16-18"
      label := "The clause 'there shall be no survivor for the house of Esau' states total destruction and stands in tension with other prophetic texts"
      originalBasis := "לֹא־יִהְיֶה שָׂרִיד לְבֵית עֵשָׂו ('there shall be no survivor for the house of Esau', 1:18) leaves no remnant for Edom, contrasting sharply with prophetic texts that envision mercy or worship among neighboring peoples (Isaiah 19:24-25; Jonah 4; LXX Amos 9:12)"
      formalParameterTag := "ethics.obad1.total_consumption_hard_text_tension"
      isContested := true },

    { readingId := "R.SE5.OBAD1.ESCHATOLOGICAL_KINGSHIP_OF_YHWH"
      sourceId := "SRC.SE5.OBAD.1.19-21"
      label := "The closing declaration attributes final kingship to YHWH, and LXX vocalizes 1:21 passively as 'those saved'"
      originalBasis := "וְהָיְתָה לַיהוָה הַמְּלוּכָה ('and the kingship shall belong to YHWH', 1:21) closes the book under divine rule, and LXX ἀνασωζόμενοι ('those who have been saved', vocalizing mûšāʿîm) depicts rescued survivors rather than conquering heroes"
      formalParameterTag := "eschatology.obad1.sole_kingship_of_yhwh"
      isContested := true },

    { readingId := "R.SE5.OBAD1.RESTORATION_TERRITORIAL_DOMINION"
      sourceId := "SRC.SE5.OBAD.1.19-21"
      label := "MT active 'deliverers' ascending Zion to govern Mount Esau caps the territorial recovery listed in 1:19-20"
      originalBasis := "MT vocalizes מוֹשִׁעִים as an active participle ('deliverers/saviors') ascending Mount Zion לִשְׁפֹּט ('to judge/govern') Mount Esau directly after 1:19-20 lists Israelite exiles taking possession of surrounding districts"
      formalParameterTag := "politics.obad1.territorial_restoration_dominion"
      isContested := true },

    -- =========================================================================
    -- V. Jonah Readings
    -- =========================================================================
    { readingId := "R.SE5.JON1.PAGAN_CONSCIENCE_OUTSHINES_PROPHET"
      sourceId := "SRC.SE5.JON.1.4-16"
      label := "The foreign sailors' care for life and reverence for YHWH contrast directly with Jonah's flight and stupor"
      originalBasis := "While Jonah lies fast asleep (נִרְדָּם, 1:5-6), the crew rows hard to spare him (1:13), prays אַל־תִּתֵּן עָלֵינוּ דָּם נָקִיא ('do not lay innocent blood on us', 1:14), and fears YHWH with sacrifices and vows (1:16)"
      formalParameterTag := "ethics.jon1.universal_moral_conscience_outside_israel"
      isContested := false },

    { readingId := "R.SE5.JON2.SINCERE_THANKSGIVING_DELIVERANCE"
      sourceId := "SRC.SE5.JON.2.1-10"
      label := "The prayer voices thanksgiving for rescue from death and confesses that deliverance belongs to YHWH"
      originalBasis := "מִבֶּטֶן שְׁאוֹל שִׁוַּעְתִּי ('from the belly of Sheol I cried', MT 2:3), וַתַּעַל מִשַּׁחַת חַיַּי ('you brought up my life from the pit', MT 2:7), and יְשׁוּעָתָה לַיהוָה ('deliverance belongs to YHWH', MT 2:10) follow the forms of an individual thanksgiving psalm"
      formalParameterTag := "soteriology.jon2.salvation_belongs_to_yhwh"
      isContested := true },

    { readingId := "R.SE5.JON2.IRONIC_SELF_RIGHTEOUS_PSALM"
      sourceId := "SRC.SE5.JON.2.1-10"
      label := "The prayer contains no confession of Jonah's flight and contrasts him with idolaters just before he resents Nineveh's rescue"
      originalBasis := "Nowhere in MT 2:3-10 does Jonah confess fleeing YHWH's command, and MT 2:9 disparages those who heed vain idols immediately after the sailors' vows in 1:16 and shortly before Jonah's anger in 4:1"
      formalParameterTag := "rhetoric.jon2.selective_piety_satire"
      isContested := true },

    { readingId := "R.SE5.JON3.RESPONSIVE_DIVINE_RELENTING"
      sourceId := "SRC.SE5.JON.3.5-10"
      label := "When God sees Nineveh turn from its evil way and violence, God relents from the announced calamity"
      originalBasis := "וַיַּרְא הָאֱלֹהִים אֶת־מַעֲשֵׂיהֶם כִּי־שָׁבוּ מִדַּרְכָּם הָרָעָה וַיִּנָּחֶם הָאֱלֹהִים עַל־הָרָעָה (3:10) uses the verb נָחַם ('relent') directly in response to Nineveh turning from the violence (חָמָס, 3:8) in its hands"
      formalParameterTag := "theology.jon3.responsive_divine_relenting"
      isContested := true },

    { readingId := "R.SE5.JON3.CLASSICAL_IMMUTABILITY_CONDITIONAL_DECREE"
      sourceId := "SRC.SE5.JON.3.5-10"
      label := "Read alongside Jeremiah 18:7-8, God's relenting reflects a conditional warning rather than a change in divine character"
      originalBasis := "Paired with Jeremiah 18:7-8 (where turning from evil regularly averts an announced doom) and Malachi 3:6 ('I, YHWH, do not change'), וַיִּנָּחֶם in 3:10 can be read as an enacted reversal built into a steady moral rule rather than fickleness in God"
      formalParameterTag := "theology.jon3.immutable_conditional_governance"
      isContested := true },

    { readingId := "R.SE5.JON4.PAROCHIAL_RESENTMENT_EXPOSED"
      sourceId := "SRC.SE5.JON.4.1-9"
      label := "Jonah turns Israel's confession of YHWH's mercy into a grievance when mercy spares Nineveh"
      originalBasis := "וַיֵּרַע אֶל־יוֹנָה רָעָה גְדוֹלָה ('it was exceedingly displeasing to Jonah', 4:1) echoes God's averted הָרָעָה (3:10), and Jonah cites אֵל־חַנּוּן וְרַחוּם (Exodus 34:6) in 4:2 as his complaint for fleeing, which YHWH answers with הַהֵיטֵב חָרָה לָךְ ('do you do well to be angry?', 4:4, 4:9)"
      formalParameterTag := "ethics.jon4.critique_of_parochial_resentment"
      isContested := true },

    { readingId := "R.SE5.JON4.JUSTICE_AND_NATIONAL_SURVIVAL_DILEMMA"
      sourceId := "SRC.SE5.JON.4.1-9"
      label := "Read beside Nineveh's historical role as Assyria's capital, Jonah's distress reflects the tension between mercy and punishment of an enemy empire"
      originalBasis := "Because Nineveh is the Assyrian capital that devastated Israel (2 Kings 17; Nahum 3), Jonah's anger and death-wish in 4:1-3, 4:8-9 can be read as distress over sparing a violent imperial adversary rather than mere personal pique"
      formalParameterTag := "theodicy.jon4.mercy_versus_retributive_justice_dilemma"
      isContested := true },

    -- =========================================================================
    -- VI. Micah Readings
    -- =========================================================================
    { readingId := "R.SE5.MIC2.PREDATORY_LAND_DISPOSSESSION"
      sourceId := "SRC.SE5.MIC.2.1-5"
      label := "Seizing fields, homes, and inherited plots simply because one has the power violates covenant land protection"
      originalBasis := "כִּי יֶשׁ־לְאֵל יָדָם וְחָמְדוּ שָׂדוֹת וְגָזָלוּ ... וְעָשְׁקוּ גֶּבֶר וּבֵיתוֹ וְאִישׁ וְנַחֲלָתוֹ (2:1-2) pairs the verb חָמַד ('covet', Exodus 20:17) with גָּזַל ('rob/seize') and עָשַׁק ('oppress') to indict taking family land holdings (נַחֲלָה)"
      formalParameterTag := "economics.mic2.anti_dispossession_land_justice"
      isContested := false },

    { readingId := "R.SE5.MIC3.INSTITUTIONAL_CORRUPTION_DEMOLISHES_IMMUNITY"
      sourceId := "SRC.SE5.MIC.3.1-12"
      label := "Bribed judges, fee-charging priests, and paid prophets cannot rely on YHWH's presence in Zion for protection"
      originalBasis := "רָאשֶׁיהָ בְּשֹׁחַד יִשְׁפֹּטוּ וְכֹהֲנֶיהָ בִּמְחִיר יוֹרוּ וּנְבִיאֶיהָ בְּכֶסֶף יִקְסֹמוּ (3:11) stands directly beside their question הֲלוֹא יְהוָה בְּקִרְבֵּנוּ ('is not YHWH in our midst?') and is answered by 'therefore because of you Zion shall be plowed as a field' (3:12)"
      formalParameterTag := "governance.mic3.bribery_forfeits_sacred_immunity"
      isContested := true },

    { readingId := "R.SE5.MIC3.CONDITIONAL_WARNING_RETRACTABLE"
      sourceId := "SRC.SE5.MIC.3.1-12"
      label := "Jeremiah 26:18-19 cites Micah 3:12 as an unconditioned doom oracle from which YHWH relented after Hezekiah's appeal"
      originalBasis := "In Jeremiah 26:18-19, the elders quote צִיּוֹן שָׂדֶה תֵחָרֵשׁ ('Zion shall be plowed as a field') verbatim as precedent showing that Hezekiah feared YHWH and entreated his favor, and YHWH relented from the disaster he had pronounced"
      formalParameterTag := "prophecy.mic3.retractable_conditional_warning"
      isContested := true },

    { readingId := "R.SE5.MIC4.DISARMAMENT_AND_PLURALISTIC_PEACE"
      sourceId := "SRC.SE5.MIC.4.1-5"
      label := "Micah 4:3-5 pairs hammered-down weapons and household security with Israel walking in YHWH's name while other peoples walk in theirs"
      originalBasis := "וְכִתְּתוּ חַרְבֹתֵיהֶם לְאִתִּים ... וְאֵין מַחֲרִיד (4:3-4) is followed uniquely in Micah by כִּי כָּל־הָעַמִּים יֵלְכוּ אִישׁ בְּשֵׁם אֱלֹהָיו וַאֲנַחְנוּ נֵלֵךְ בְּשֵׁם־יְהוָה ('for all the peoples walk each in the name of its god, but we will walk in the name of YHWH', 4:5)"
      formalParameterTag := "peace.mic4.disarmament_and_noncoercive_pluralism"
      isContested := true },

    { readingId := "R.SE5.MIC4.ESCHATOLOGICAL_CONVERGENCE_IN_ZION"
      sourceId := "SRC.SE5.MIC.4.1-5"
      label := "Micah 4:1-4 places the pilgrimage of nations to Zion in 'the latter days', while 4:5 states Israel's loyalty in the present"
      originalBasis := "The opening time phrase בְּאַחֲרִית הַיָּמִים ('in the latter days', 4:1) sets the nations' coming to Zion for Torah in a future era, while the first-person plural declaration of 4:5 expresses Israel's ongoing fidelity meanwhile"
      formalParameterTag := "eschatology.mic4.future_universal_zion_convergence"
      isContested := true },

    { readingId := "R.SE5.MIC5.DAVIDIC_DYNASTIC_ANTIQUITY"
      sourceId := "SRC.SE5.MIC.5.2-5"
      label := "The phrases 'from of old, from ancient days' can refer to the ancient roots of David's house in Bethlehem"
      originalBasis := "מוֹצָאֹתָיו מִקֶּדֶם מִימֵי עוֹלָם (MT 5:1) uses the same Hebrew phrases for the distant historical past found elsewhere in Micah (7:14, 7:20), grounding the future ruler in David's old clan village of Bethlehem"
      formalParameterTag := "messianism.mic5.ancient_davidic_lineage"
      isContested := true },

    { readingId := "R.SE5.MIC5.PREEXISTENT_MESSIANIC_ORIGIN"
      sourceId := "SRC.SE5.MIC.5.2-5"
      label := "The noun עוֹלָם ('ancient time / eternity') paired with rule to earth's ends can be read as pointing to a transcendent origin"
      originalBasis := "מִימֵי עוֹלָם (literally 'from days of remote antiquity / eternity', MT 5:1) together with greatness to the ends of the earth and וְהָיָה זֶה שָׁלוֹם ('and this one shall be peace', MT 5:4) supports a reading of pre-temporal origin, with MT 5:1 cited in Matthew 2:6"
      formalParameterTag := "christology.mic5.preexistent_bethlehem_peace_ruler"
      isContested := true },

    { readingId := "R.SE5.MIC7.ASYMMETRIC_MERCY_OVER_WRATH"
      sourceId := "SRC.SE5.MIC.7.18-20"
      label := "God does not retain anger forever because he delights in steadfast love and casts away sins"
      originalBasis := "לֹא־הֶחֱזִיק לָעַד אַפּוֹ כִּי־חָפֵץ חֶסֶד הוּא ('he does not retain his anger forever, for he delights in steadfast love', 7:18) and וְתַשְׁלִיךְ בִּמְצֻלוֹת יָם כָּל־חַטֹּאותָם (7:19) anchor pardon in YHWH's character and the oaths to Jacob and Abraham (7:20)"
      formalParameterTag := "theology.mic7.asymmetric_mercy_over_bounded_wrath"
      isContested := false },

    -- =========================================================================
    -- VII. Nahum Readings
    -- =========================================================================
    { readingId := "R.SE5.NAH1.LIBERATION_FROM_IMPERIAL_YOKE"
      sourceId := "SRC.SE5.NAH.1.9-15"
      label := "The herald announcing peace proclaims the breaking of Assyria's yoke so Judah may keep its festivals"
      originalBasis := "אֶשְׁבֹּר מֹטֵהוּ מֵעָלָיִךְ וּמוֹסְרֹתַיִךְ אֲנַתֵּק ('I will break his yoke-bar from off you and burst your bonds', 1:13) leads directly into רַגְלֵי מְבַשֵּׂר מַשְׁמִיעַ שָׁלוֹם ('feet of a messenger announcing peace', MT 2:1) and the call for Judah to keep its feasts"
      formalParameterTag := "liberation.nah1.breaking_imperial_yoke_as_peace"
      isContested := true },

    { readingId := "R.SE5.NAH1.WARFARE_GOSPEL_AMBIGUITY"
      sourceId := "SRC.SE5.NAH.1.9-15"
      label := "Judah's announcement of peace stands immediately beside the cutting off of Nineveh's name and house"
      originalBasis := "מַשְׁמִיעַ שָׁלוֹם ('announcing peace', MT 2:1) directly follows the decree in 1:14 that Nineveh's name will no longer be sown and its grave is prepared, tying Judah's relief to the destruction of an enemy capital"
      formalParameterTag := "ethics.nah1.peace_via_enemy_ruin_ambiguity"
      isContested := true },

    { readingId := "R.SE5.NAH2.SUBVERSION_OF_IMPERIAL_PREDATION"
      sourceId := "SRC.SE5.NAH.2.11-13"
      label := "The taunt turns royal lion imagery back on Nineveh, naming its tribute as torn prey"
      originalBasis := "אַיֵּה מְעוֹן אֲרָיוֹת ('where is the lions' den?', MT 2:12) portrays Nineveh's wealth as strangled prey (טֶרֶף, MT 2:13-14) stuffed into caves, now brought to an end"
      formalParameterTag := "politics.nah2.anti_imperial_propaganda_subversion"
      isContested := true },

    { readingId := "R.SE5.NAH2.DIVINE_WARRIOR_RETRIBUTION_TENSION"
      sourceId := "SRC.SE5.NAH.2.11-13"
      label := "First-person verbs attribute the burning of chariots and the sword directly to YHWH"
      originalBasis := "הִנְנִי אֵלַיִךְ ('behold, I am against you') followed by וְהִבְעַרְתִּי בֶעָשָׁן רִכְבָּהּ וּכְפִירַיִךְ תֹּאכַל חָרֶב ('I will burn her chariots in smoke and the sword shall devour your young lions', MT 2:14; 4QpNah and LXX read 'your multitude') places battlefield destruction directly in YHWH's first-person speech"
      formalParameterTag := "theodicy.nah2.divine_warrior_violence_tension"
      isContested := true },

    { readingId := "R.SE5.NAH3.UNIVERSAL_VICTIMS_APPLAUD_TYRANT_FALL"
      sourceId := "SRC.SE5.NAH.3.1-7.18-19"
      label := "The woe on bloodshed and the closing question invoke every people affected by Assyria's unceasing cruelty"
      originalBasis := "הוֹי עִיר דָּמִים ('woe to the city of bloodshed', 3:1) and the closing question כִּי עַל־מִי לֹא־עָבְרָה רָעָתְךָ תָּמִיד ('for upon whom has your unceasing cruelty not passed?', 3:19) explain why all who hear the report of Assyria's fall clap their hands"
      formalParameterTag := "justice.nah3.solidarity_with_imperial_terror_victims"
      isContested := true },

    { readingId := "R.SE5.NAH3.SEXUALIZED_HUMILIATION_ETHICAL_CRITIQUE"
      sourceId := "SRC.SE5.NAH.3.1-7.18-19"
      label := "Nahum 3:5-6 attributes public stripping and filth-pelting of a personified woman directly to YHWH"
      originalBasis := "וְגִלֵּיתִי שׁוּלַיִךְ עַל־פָּנָיִךְ ('I will lift your skirts over your face', 3:5) and throwing filth upon the city as a spectacle (3:6) use wartime humiliation of a female figure in YHWH's own first-person voice"
      formalParameterTag := "ethics.nah3.gendered_war_humiliation_hard_text"
      isContested := true },

    { readingId := "R.SE5.NAH3.CANONICAL_TENSION_WITH_JONAH"
      sourceId := "SRC.SE5.NAH.3.1-7.18-19"
      label := "Nahum and Jonah both end with unanswered questions about Nineveh, holding judgment and mercy side by side"
      originalBasis := "Jonah 4:11 asks why God should not pity repentant Nineveh while Nahum 3:19 asks upon whom Nineveh's unceasing cruelty has not passed; they are the only two books in the Hebrew Bible ending on unanswered questions, both concerning the same city"
      formalParameterTag := "canon.nah3.dialectic_with_jonah_over_nineveh"
      isContested := true },

    -- =========================================================================
    -- VIII. Habakkuk Readings
    -- =========================================================================
    { readingId := "R.SE5.HAB1.FAITHFUL_PROTEST_AGAINST_SILENCE"
      sourceId := "SRC.SE5.HAB.1.2-4"
      label := "The prophet directly protests YHWH's silence when violence makes law slack and twists justice"
      originalBasis := "עַד־אָנָה יְהוָה שִׁוַּעְתִּי וְלֹא תִשְׁמָע ('how long, YHWH, shall I cry for help and you do not hear?', 1:2) and עַל־כֵּן תָּפוּג תּוֹרָה ... יֵצֵא מִשְׁפָּט מְעֻקָּל (1:4) open the book with direct complaint to YHWH that receives an answer rather than a rebuke"
      formalParameterTag := "theodicy.hab1.legitimate_protest_against_silence"
      isContested := false },

    { readingId := "R.SE5.HAB1.MORAL_CHALLENGE_TO_INSTRUMENTAL_EMPIRE"
      sourceId := "SRC.SE5.HAB.1.12-17"
      label := "Habakkuk questions how a God of pure eyes can stay silent while a more wicked invader swallows the righteous"
      originalBasis := "טְהוֹר עֵינַיִם מֵרְאוֹת רָע ... לָמָּה ... תַּחֲרִישׁ בְּבַלַּע רָשָׁע צַדִּיק מִמֶּנּוּ ('of purer eyes than to look on evil ... why keep silent when the wicked swallows one more righteous than himself?', 1:13) directly challenges YHWH's raising up of the Chaldeans in 1:5-11"
      formalParameterTag := "theodicy.hab1.critique_of_worse_empire_instrument"
      isContested := true },

    { readingId := "R.SE5.HAB1.DEFERRED_JUDGMENT_PROVIDENTIAL_MYSTERY"
      sourceId := "SRC.SE5.HAB.1.12-17"
      label := "In the sequence of the book, the Chaldeans' temporary rise is followed by judgment on the conqueror's own pride"
      originalBasis := "Read with the answer in Habakkuk 2:2-20, the invader who sacrifices to his dragnet (חֶרְמוֹ; 1QpHab חרבו 'his sword', 1:16-17) is not vindicated; the five woes of 2:6-20 pronounce the conqueror's own downfall"
      formalParameterTag := "providence.hab1.deferred_imperial_accountability"
      isContested := true },

    { readingId := "R.SE5.HAB2.SELF_DEFEATING_EXTRACTIVE_EMPIRE"
      sourceId := "SRC.SE5.HAB.2.6-20"
      label := "The five woes announce that wealth gained by pledges, bloodshed, forest ruin, and mute idols turns back on its builder"
      originalBasis := "Five הוֹי taunts charge the conqueror with piling up pledges (2:6-8), building cities with bloodshed (בֹּנֶה עִיר בְּדָמִים, 2:12), violence to Lebanon and its beasts (2:17), and lifeless idols (2:18-19), concluding that the earth will be filled with knowledge of YHWH's glory (2:14) and keep silence before him (2:20)"
      formalParameterTag := "economics.hab2.extractive_empire_self_destruction"
      isContested := true },

    { readingId := "R.SE5.HAB2.SECOND_TEMPLE_PESHER_REAPPLICATION"
      sourceId := "SRC.SE5.HAB.2.6-20"
      label := "1QpHab preserves an early variant ('stagger' in 2:16) and applies the five woes to an internal Jerusalem priest"
      originalBasis := "1QpHab (cols. VIII-XIII) reads הרעל ('stagger') in 2:16 in agreement with LXX and Peshitta against MT הֵעָרֵל, and comments on the five woes by applying them to the 'Wicked Priest' in Jerusalem rather than only to Babylon"
      formalParameterTag := "reception.hab2.qumran_anti_corruption_template"
      isContested := true },

    { readingId := "R.SE5.HAB3.NON_TRANSACTIONAL_TRUST_IN_SCARCITY"
      sourceId := "SRC.SE5.HAB.3.17-19"
      label := "The closing lines commit to rejoicing in YHWH even if every crop and herd fails"
      originalBasis := "כִּי־תְאֵנָה לֹא־תִפְרָח ('though the fig tree does not blossom', 3:17) through empty stalls and folds is answered by וַאֲנִי בַּיהוָה אֶעְלוֹזָה אָגִילָה בֵּאלֹהֵי יִשְׁעִי ('yet I will exult in YHWH, I will rejoice in the God of my salvation', 3:18), grounding joy in YHWH rather than agricultural yield"
      formalParameterTag := "faith.hab3.non_transactional_joy_in_scarcity"
      isContested := false },

    -- =========================================================================
    -- IX. Zephaniah Readings
    -- =========================================================================
    { readingId := "R.SE5.ZEPH1.INDICTMENT_OF_PRACTICAL_INDIFFERENCE"
      sourceId := "SRC.SE5.ZEPH.1.12-18"
      label := "Zephaniah indicts complacent citizens who say YHWH does neither good nor harm and trust in silver and gold"
      originalBasis := "הַקֹּפְאִים עַל־שִׁמְרֵיהֶם הָאֹמְרִים בִּלְבָבָם לֹא־יֵיטִיב יְהוָה וְלֹא יָרֵעַ ('thickening on their lees, saying in their hearts YHWH will neither do good nor do harm', 1:12) is answered by silver and gold failing to deliver on the day of YHWH's wrath (1:18)"
      formalParameterTag := "ethics.zeph1.critique_of_practical_indifference"
      isContested := true },

    { readingId := "R.SE5.ZEPH1.HYPERBOLIC_COSMIC_DIES_IRAE"
      sourceId := "SRC.SE5.ZEPH.1.12-18"
      label := "The total-fire warning in 1:18 is immediately followed by the summons to seek survival in 2:1-3"
      originalBasis := "Although 1:18 speaks of the whole earth consumed by the fire of YHWH's jealousy, Zephaniah 2:1-3 immediately calls listeners to gather and seek righteousness and humility so they may be hidden, indicating warning rhetoric rather than unqualified erasure"
      formalParameterTag := "hermeneutics.zeph1.hyperbolic_day_of_wrath_rhetoric"
      isContested := true },

    { readingId := "R.SE5.ZEPH2.HUMILITY_JUSTICE_NON_ENTITLEMENT"
      sourceId := "SRC.SE5.ZEPH.2.1-3"
      label := "The humble who do YHWH's justice are told to seek righteousness and humility with a contingent 'perhaps'"
      originalBasis := "בַּקְּשׁוּ־צֶדֶק בַּקְּשׁוּ עֲנָוָה אוּלַי תִּסָּתְרוּ ('seek righteousness, seek humility; perhaps you may be hidden', 2:3) joins moral action with the particle אוּלַי ('perhaps'), leaving deliverance in YHWH's hands"
      formalParameterTag := "ethics.zeph2.humility_justice_without_entitlement"
      isContested := false },

    { readingId := "R.SE5.ZEPH3.FOUR_ESTATE_INSTITUTIONAL_FAILURE"
      sourceId := "SRC.SE5.ZEPH.3.1-8"
      label := "Officials, judges, prophets, and priests are indicted together against YHWH's daily justice in Jerusalem"
      originalBasis := "Officials are called roaring lions, judges evening wolves (3:3), prophets reckless and treacherous (פֹּחֲזִים, 3:4), and priests violators of Torah (חָמְסוּ תוֹרָה, 3:4), set directly opposite יְהוָה צַדִּיק בְּקִרְבָּהּ ('YHWH within her is righteous', 3:5)"
      formalParameterTag := "governance.zeph3.four_estate_institutional_corruption"
      isContested := true },

    { readingId := "R.SE5.ZEPH3.PURGATIVE_FIRE_PRECEDING_CONVERSION"
      sourceId := "SRC.SE5.ZEPH.3.1-8"
      label := "The connector 'for at that time' links the fire of 3:8 directly to the purified speech of the peoples in 3:9"
      originalBasis := "Zephaniah 3:9 opens with כִּי־אָז ('for at that time') immediately after the consuming fire of 3:8, connecting that judgment to turning a pure lip to the peoples rather than ending their existence"
      formalParameterTag := "eschatology.zeph3.purgative_judgment_toward_purification"
      isContested := true },

    { readingId := "R.SE5.ZEPH3.UNIVERSAL_PURIFIED_WORSHIP_AND_TRUTHFUL_REMNANT"
      sourceId := "SRC.SE5.ZEPH.3.9-13"
      label := "Purified speech brings all peoples to serve YHWH shoulder to shoulder alongside a humble, truthful Zion remnant"
      originalBasis := "אֶהְפֹּךְ אֶל־עַמִּים שָׂפָה בְרוּרָה ... לְעָבְדוֹ שְׁכֶם אֶחָד ('I will turn to the peoples a pure lip ... to serve him with one shoulder', 3:9) reverses the language division of Genesis 11 and stands beside עַם עָנִי וָדָל ('a humble and lowly people') who speak no falsehood (3:12-13)"
      formalParameterTag := "universalism.zeph3.babel_reversal_and_humble_remnant"
      isContested := true },

    { readingId := "R.SE5.ZEPH3.DIASPORA_RETURN_EMPHASIS"
      sourceId := "SRC.SE5.ZEPH.3.9-13"
      label := "The phrase 'daughter of my dispersed ones' in 3:10 points to scattered Judean exiles returning from beyond Cush"
      originalBasis := "In 3:10, the appositional construct בַּת־פּוּצַי ('daughter of my dispersed ones') alongside עֲתָרַי ('my suppliants') can refer specifically to exiled Israelites bringing offerings back from beyond the rivers of Cush"
      formalParameterTag := "restoration.zeph3.diaspora_return_from_cush"
      isContested := true },

    -- =========================================================================
    -- X. Haggai Readings
    -- =========================================================================
    { readingId := "R.SE5.HAG1.CIVIC_SACRED_PRIORITIES_OVER_PRIVATE_LUXURY"
      sourceId := "SRC.SE5.HAG.1.2-11"
      label := "Haggai contrasts paneled private houses with YHWH's ruined house and calls the people to examine their ways"
      originalBasis := "בְּבָתֵּיכֶם סְפוּנִים וְהַבַּיִת הַזֶּה חָרֵב ('in your paneled houses while this house lies in ruins', 1:4) and שִׂימוּ לְבַבְכֶם עַל־דַּרְכֵיכֶם ('consider your ways', 1:5, 1:7) point to wages earned into a pierced pouch (צְרוֹר נָקוּב, 1:6)"
      formalParameterTag := "stewardship.hag1.shared_sacred_priority_over_private_comfort"
      isContested := true },

    { readingId := "R.SE5.HAG1.DEUTERONOMIC_DROUGHT_THEODICY"
      sourceId := "SRC.SE5.HAG.1.2-11"
      label := "Haggai attributes crop failure and drought directly to leaving the temple in ruins"
      originalBasis := "Sound-play connects the ruined house (חָרֵב, 1:4, 1:9) with the drought (חֹרֶב, 1:11) that YHWH declares he called upon grain, wine, oil, people, and livestock, linking agricultural hardship directly to neglected rebuilding"
      formalParameterTag := "theodicy.hag1.deuteronomic_retribution_tension"
      isContested := true },

    { readingId := "R.SE5.HAG2.FAITHFUL_AGENCY_DESPITE_HUMBLE_MEANS"
      sourceId := "SRC.SE5.HAG.2.1-5"
      label := "Leaders and builders are urged to take courage and work because YHWH's Spirit stands in their midst"
      originalBasis := "After acknowledging הֲלוֹא כָמֹהוּ כְּאַיִן בְּעֵינֵיכֶם ('is it not as nothing in your eyes?', 2:3), the oracle repeats חֲזַק ('be strong', 2:4) three times and adds וְרוּחִי עֹמֶדֶת בְּתוֹכְכֶם אַל־תִּירָאוּ ('my Spirit stands in your midst; do not fear', 2:5)"
      formalParameterTag := "agency.hag2.courage_in_abiding_spirit_over_nostalgia"
      isContested := false },

    { readingId := "R.SE5.HAG2.CONTAMINATION_ASYMMETRY_JUDEAN_SELF_CRITIQUE"
      sourceId := "SRC.SE5.HAG.2.10-19"
      label := "The priestly ruling applies defilement's spread to the Judean builders themselves until the temple foundation is laid"
      originalBasis := "The priests rule that holy meat does not make ordinary food holy by secondary contact (לֹא, 2:12) while corpse-defilement does defile (יִטְמָא, 2:13), and 2:14-19 applies this to הָעָם־הַזֶּה ('this people') before setting a turning point from the day the foundation is laid (2:18-19)"
      formalParameterTag := "ethics.hag2.asymmetry_of_contamination_self_critique"
      isContested := true },

    { readingId := "R.SE5.HAG2.ANTI_SAMARITAN_EXCLUSION_READING"
      sourceId := "SRC.SE5.HAG.2.10-19"
      label := "The paired phrase 'this nation' in 2:14 can be read as referring to northern neighbors excluded from temple work"
      originalBasis := "In 2:14, וְכֵן־הַגּוֹי הַזֶּה ('and so is this nation') uses גּוֹי (often used of other nations) alongside הָעָם־הַזֶּה, which read beside Ezra 4:1-3 can refer to neighboring peoples whose participation was treated as defiling"
      formalParameterTag := "history.hag2.anti_samaritan_boundary_hypothesis"
      isContested := true },

    -- =========================================================================
    -- XI. Zechariah Readings
    -- =========================================================================
    { readingId := "R.SE5.ZECH1.BREAKING_GENERATIONAL_INERTIA"
      sourceId := "SRC.SE5.ZECH.1.1-6"
      label := "The post-exilic listeners are told not to imitate their ancestors and are invited into reciprocal return"
      originalBasis := "אַל־תִּהְיוּ כַאֲבֹתֵיכֶם ('do not be like your ancestors', 1:4) alongside שׁוּבוּ אֵלַי ... וְאָשׁוּב אֲלֵיכֶם ('return to me ... and I will return to you', 1:3) treats the present generation as able to choose differently from the past"
      formalParameterTag := "agency.zech1.breaking_generational_fatalism"
      isContested := false },

    { readingId := "R.SE5.ZECH3.HEAVENLY_COURT_PROSECUTOR"
      sourceId := "SRC.SE5.ZECH.3.1-10"
      label := "With the definite article and cognate verb, ha-satan appears as an accusing prosecutor in a courtroom scene"
      originalBasis := "הַשָּׂטָן ('the adversary', with definite article) paired with the cognate infinitive לְשִׂטְנוֹ ('to accuse him') standing at Joshua's right hand (3:1, compare Psalm 109:6) names a legal prosecuting function overruled by YHWH's rebuke (3:2)"
      formalParameterTag := "angelology.zech3.heavenly_prosecutor_office"
      isContested := true },

    { readingId := "R.SE5.ZECH3.ADVERSARIAL_SATAN_AND_IMPUTED_CLEANSING"
      sourceId := "SRC.SE5.ZECH.3.1-10"
      label := "LXX translates ha-satan as ho diabolos, and YHWH unilaterally rebukes the accuser and removes Joshua's guilt"
      originalBasis := "LXX renders הַשָּׂטָן as ὁ διάβολος (and Jude 9 echoes יִגְעַר יְהוָה בְּךָ, 'the Lord rebuke you'), while the angel removes Joshua's filthy clothes with the declaration הֶעֱבַרְתִּי מֵעָלֶיךָ עֲוֺנֶךָ ('I have caused your iniquity to pass from you', 3:4) prior to the charge in 3:7"
      formalParameterTag := "soteriology.zech3.gracious_cleansing_over_accuser"
      isContested := true },

    { readingId := "R.SE5.ZECH4.NON_COERCIVE_SPIRIT_OVER_MILITARY_MIGHT"
      sourceId := "SRC.SE5.ZECH.4.6-10"
      label := "Zerubbabel is told the work succeeds by YHWH's Spirit rather than armed might, honoring the day of small things"
      originalBasis := "לֹא בְחַיִל וְלֹא בְכֹחַ כִּי אִם־בְּרוּחִי ('not by might nor by power, but by my Spirit', 4:6) and כִּי מִי בַז לְיוֹם קְטַנּוֹת ('for who has despised the day of small things?', 4:10) ground the temple's completion in YHWH's Spirit rather than military force"
      formalParameterTag := "power.zech4.spirit_over_military_coercion"
      isContested := false },

    { readingId := "R.SE5.ZECH7.VULNERABLE_PROTECTION_OVER_FASTING"
      sourceId := "SRC.SE5.ZECH.7.8-14"
      label := "The answer to the fasting question summarizes earlier prophecy as true judgment, mercy, and not oppressing four vulnerable groups"
      originalBasis := "מִשְׁפַּט אֱמֶת שְׁפֹטוּ ('judge true judgment', 7:9) and וְאַלְמָנָה וְיָתוֹם גֵּר וְעָנִי אַל־תַּעֲשֹׁקוּ ('do not oppress widow, orphan, resident alien, or poor', 7:10) respond to Bethel's inquiry about mourning fasts (7:3)"
      formalParameterTag := "ethics.zech7.vulnerable_quartet_over_fasting"
      isContested := false },

    { readingId := "R.SE5.ZECH9.DEMILITARIZED_HUMBLE_KINGSHIP"
      sourceId := "SRC.SE5.ZECH.9.9-10"
      label := "A humble king arrives on a donkey while YHWH cuts off chariots, warhorses, and the battle bow and speaks peace to the nations"
      originalBasis := "עָנִי וְרֹכֵב עַל־חֲמוֹר ('humble and riding on a donkey', 9:9, cited in Matthew 21:5 and John 12:15) is paired with וְהִכְרַתִּי־רֶכֶב מֵאֶפְרַיִם וְסוּס מִירוּשָׁלַיִם ... וְדִבֶּר שָׁלוֹם לַגּוֹיִם (9:10)"
      formalParameterTag := "peace.zech9.humble_demilitarized_kingship"
      isContested := true },

    { readingId := "R.SE5.ZECH9.TENSION_WITH_WARRIOR_ORACLE_CONTEXT"
      sourceId := "SRC.SE5.ZECH.9.9-10"
      label := "MT passive 'saved/vindicated' and the battle imagery in 9:13-15 keep warfare in YHWH's hands in the wider unit"
      originalBasis := "MT reads passive Niphal נוֹשָׁע ('saved/vindicated', against LXX active σῴζων) and first-person וְהִכְרַתִּי ('I will cut off', 9:10), while 9:13-15 immediately depicts YHWH bending Judah as his bow in battle"
      formalParameterTag := "canon.zech9.disarmament_versus_divine_warrior_context"
      isContested := true },

    -- =========================================================================
    -- XII. Malachi Readings
    -- =========================================================================
    { readingId := "R.SE5.MAL1.INCLUSIVE_UNIVERSAL_WORSHIP"
      sourceId := "SRC.SE5.MAL.1.6-14"
      label := "Read in the present tense as in LXX, pure offerings among the nations already contrast with Jerusalem's despised altar"
      originalBasis := "The verbless clauses of MT 1:11, rendered with present/perfect verbs in LXX (δεδόξασται ... προσάγεται), state גָּדוֹל שְׁמִי בַּגּוֹיִם ('my name is great among the nations') and pure offerings brought everywhere as a direct rebuke to the Jerusalem priests"
      formalParameterTag := "universalism.mal1.present_pure_worship_among_nations"
      isContested := true },

    { readingId := "R.SE5.MAL1.ESCHATOLOGICAL_OR_DIASPORA_WORSHIP"
      sourceId := "SRC.SE5.MAL.1.6-14"
      label := "The tenseless clauses of 1:11 also permit a future reading or reference to dispersed Judeans abroad"
      originalBasis := "Because MT 1:11 has no finite tense verb, גָּדוֹל שְׁמִי בַּגּוֹיִם and מֻקְטָר מֻגָּשׁ can be translated as a future expectation ('my name will be great') or read of faithful Israelites scattered among the nations"
      formalParameterTag := "eschatology.mal1.future_or_diaspora_worship"
      isContested := true },

    { readingId := "R.SE5.MAL2.DIVINE_HATRED_OF_TREACHEROUS_DIVORCE"
      sourceId := "SRC.SE5.MAL.2.10-16"
      label := "Taking YHWH as subject of 'hates sending away', 2:16 condemns breaking faith with one's covenant wife"
      originalBasis := "Reads MT כִּי־שָׂנֵא שַׁלַּח אָמַר יְהוָה with YHWH as third-person subject opposing marital treachery (בָּגַד, repeated five times in 2:10-16) against חֲבֶרְתְּךָ וְאֵשֶׁת בְּרִיתֶךָ ('your companion and covenant wife', 2:14)"
      formalParameterTag := "marriage.mal2.divine_hatred_of_treacherous_divorce"
      isContested := true },

    { readingId := "R.SE5.MAL2.HUSBAND_SUBJECT_VIOLENT_DIVORCE"
      sourceId := "SRC.SE5.MAL.2.10-16"
      label := "Taking the husband as subject of third-person 'hates' links hateful divorce directly to covering his garment with violence"
      originalBasis := "Keeping the third-person subject uniform across MT שָׂנֵא ('hates') and כִסָּה חָמָס עַל־לְבוּשׁוֹ ('covers his garment with violence', matching LXX's husband-subject clause ἐὰν μισήσας ἐξαποστείλῃς) indicts the man who sends away his wife out of hatred"
      formalParameterTag := "marriage.mal2.husband_subject_violent_abandonment"
      isContested := true },

    { readingId := "R.SE5.MAL2.QUMRAN_CONDITIONAL_RELEASE"
      sourceId := "SRC.SE5.MAL.2.10-16"
      label := "4QXII^a reads 'for if you hate [her], send [her] away', aligning 2:16 with the release clause of Deuteronomy 24:1-3"
      originalBasis := "4QXII^a preserves the conditional clause כי אם שנאת שלח ('for if you hate [her], divorce [her]'), matching the wording of Deuteronomy 24:1-3 and directing an estranged husband to grant formal release rather than act with violence"
      formalParameterTag := "marriage.mal2.qumran_conditional_release_protection"
      isContested := true },

    { readingId := "R.SE5.MAL2.CYNICAL_MORAL_INVERSION"
      sourceId := "SRC.SE5.MAL.2.17"
      label := "Malachi charges the listeners with wearying YHWH by calling every evildoer good in his eyes"
      originalBasis := "הוֹגַעְתֶּם יְהוָה בְּדִבְרֵיכֶם ('you have wearied YHWH with your words') cites their statement כָּל־עֹשֵׂה רָע טוֹב בְּעֵינֵי יְהוָה ('every evildoer is good in the eyes of YHWH'), answered immediately by the refining messenger of 3:1-5"
      formalParameterTag := "ethics.mal2.cynical_inversion_of_good_and_evil"
      isContested := true },

    { readingId := "R.SE5.MAL2.SINCERE_THEODICY_SOURING_INTO_DOUBT"
      sourceId := "SRC.SE5.MAL.2.17"
      label := "The question 'Where is the God of justice?' echoes Israelite lament even as the speaker accuses YHWH of favoring wrongdoers"
      originalBasis := "The closing question אַיֵּה אֱלֹהֵי הַמִּשְׁפָּט ('Where is the God of justice?') parallels lament complaints over unpunished wrongdoing (Habakkuk 1:2; Psalm 73), set here beside the harsher charge that YHWH actually delights in evildoers"
      formalParameterTag := "theodicy.mal2.disillusionment_versus_cynical_slander"
      isContested := true },

    { readingId := "R.SE5.MAL3.COVENANT_CONSTANCY_AND_COMMUNAL_STOREHOUSE"
      sourceId := "SRC.SE5.MAL.3.6-12"
      label := "YHWH's unchanging fidelity preserves Jacob's descendants while the full tithe supplies food in the temple storehouse"
      originalBasis := "כִּי אֲנִי יְהוָה לֹא שָׁנִיתִי ('for I, YHWH, do not change', 3:6) explains why Jacob's children have not perished, and הָבִיאוּ אֶת־כָּל־הַמַּעֲשֵׂר אֶל־בֵּית הָאוֹצָר (3:10) restores food for the temple storehouse serving Levites and dependents (compare Deuteronomy 14:28-29)"
      formalParameterTag := "stewardship.mal3.covenant_constancy_and_communal_tithe"
      isContested := true },

    { readingId := "R.SE5.MAL3.METAPHYSICAL_DIVINE_IMMUTABILITY"
      sourceId := "SRC.SE5.MAL.3.6-12"
      label := "The unconditional verb 'I do not change' can be read as a general statement of divine unchangeableness alongside relenting texts"
      originalBasis := "כִּי אֲנִי יְהוָה לֹא שָׁנִיתִי (LXX οὐκ ἠλλοίωμαι, 'I have not altered', 3:6) states divine constancy without explicit qualification, standing alongside verses where YHWH relents over calamity (Joel 2:13; Jonah 3:10)"
      formalParameterTag := "theology.mal3.classical_divine_immutability"
      isContested := true },

    { readingId := "R.SE5.MAL3.AGAINST_TRANSACTIONAL_PROSPERITY_ABUSE"
      sourceId := "SRC.SE5.MAL.3.6-12"
      label := "The invitation 'test me in this' specifies temple tithes, rainfall, and pest-free crops in Persian-period Yehud"
      originalBasis := "וּבְחָנוּנִי נָא בָּזֹאת ('test me now in this', 3:10) addresses the whole nation withholding agricultural tithes from the Jerusalem storehouse and names open rain-windows and protected vines and fields (3:10-11), not an open-ended promise of individual wealth"
      formalParameterTag := "economics.mal3.anti_prosperity_gospel_guardrail"
      isContested := true }
  ]

/-- Every source ID in `se5MinorProphetsSources` is non-empty and unique. -/
theorem se5MinorProphetsSources_valid : sourceIdsValid se5MinorProphetsSources = true := by decide

/-- Every reading in `se5MinorProphetsReadings` has a unique non-empty ID and resolves to a
source in `se5MinorProphetsSources`. -/
theorem se5MinorProphetsReadings_valid :
    readingsValid se5MinorProphetsSources se5MinorProphetsReadings = true := by decide

/-- `se5MinorProphetsSources` contains at least 50 primary Minor Prophets anchors. -/
theorem se5MinorProphetsSources_count : 50 ≤ se5MinorProphetsSources.length := by decide

end DDF.Sources
