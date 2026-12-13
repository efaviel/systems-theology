import DDF.Sources.Schema

/-!
# Hebrew sources and readings from Job, Psalms, Proverbs, Ecclesiastes, and Song of Songs

Fifty-six Hebrew passages across Job, Psalms, Proverbs, Ecclesiastes, and Song of
Songs, paired with `ReadingOption` entries grounded in the Hebrew wording,
syntax, immediate context, and ancient textual witnesses.

Passage labels use standard English verse numbering; wherever Masoretic or
Septuagint verse or psalm numbering differs, the textual witness notes state
the exact MT and LXX loci. Pointed Hebrew excerpts follow the Westminster
Leningrad Codex tradition (BHS / MT) with cantillation accents omitted.
Transliteration distinguishes aleph (`ʾ`) from ayin (`ʿ`), marks long vowels,
and represents the Tetragrammaton as `YHWH`. Qumran comparisons follow the
Discoveries in the Judaean Desert editions (`11QtgJob`, `4QPs^b`, `4QpPs^a`,
`11QPs^a`, `4QCant^a`, `4QCant^b`).
-/

namespace DDF.Sources

namespace InternalScriptureExpWisdomPsalms
def lexical (headword transliteration morphology : String)
    (glossRange : List String) : LexicalTerm :=
  { headword, transliteration, morphology, glossRange }

def witness (editionOrManuscript variantNote stability : String) : TextualWitness :=
  { editionOrManuscript, variantNote, stability }

def mtWitness (locus observation stability : String) : TextualWitness :=
  witness "BHS / MT" (s!"{locus}. {observation}") stability

def anchor (id bookName verses subject : String) (language : OriginalLanguage)
    (originalText transliteration : String) (keyTerms : List LexicalTerm)
    (witnesses : List TextualWitness) (genre addresseeScope : String) : SourceRecord :=
  let passage := s!"{bookName} {verses}"
  { id
    title := s!"{passage} ({subject})"
    payload := .scripture {
      testament := "Old Testament"
      bookName, passage, language, originalText, transliteration, keyTerms, witnesses,
      genre, addresseeScope } }

end InternalScriptureExpWisdomPsalms
open InternalScriptureExpWisdomPsalms

/-- Fifty-six Hebrew passages spanning Job, Psalms, Proverbs,
Ecclesiastes, and Song of Songs. -/
def se3WisdomPsalmsSources : List SourceRecord :=
  [
    anchor "SRC.SE3.PROV.1.1-6" "Proverbs" "1:1-6" "Instruction, discernment and continued learning" .hebrew
      "מִשְׁלֵי שְׁלֹמֹה בֶן־דָּוִד מֶלֶךְ יִשְׂרָאֵל׃ \
       לָדַעַת חָכְמָה וּמוּסָר לְהָבִין אִמְרֵי בִינָה׃ \
       לָקַחַת מוּסַר הַשְׂכֵּל צֶדֶק וּמִשְׁפָּט וּמֵישָׁרִים׃ \
       לָתֵת לִפְתָאיִם עָרְמָה לְנַעַר דַּעַת וּמְזִמָּה׃ \
       יִשְׁמַע חָכָם וְיוֹסֶף לֶקַח וְנָבוֹן תַּחְבֻּלוֹת יִקְנֶה׃ \
       לְהָבִין מָשָׁל וּמְלִיצָה דִּבְרֵי חֲכָמִים וְחִידֹתָם׃"
      "yišmaʿ ḥākām wəyôsep leqaḥ"
      [⟨"לֶקַח", "leqaḥ", "Masculine singular object of וְיוֹסֶף in v. 5.", ["learning"]⟩]
      [⟨"Westminster Leningrad Codex 4.20, Open Scriptures Hebrew Bible (B19a)",
          "Pointed consonantal text of Proverbs 1:1-6. Cantillation and meteg omitted. The transliteration selects the focal clause.",
          "Text of the named edition."⟩]
      "Wisdom instruction"
      "The prologue addresses inexperienced hearers and those already wise.",

    anchor "SRC.SE3.PROV.25.2" "Proverbs" "25:2" "Concealing and searching out a matter" .hebrew
      "כְּבֹד אֱלֹהִים הַסְתֵּר דָּבָר וּכְבֹד מְלָכִים חֲקֹר דָּבָר׃"
      "kəbōd ʾĕlōhîm hastēr dābār ûkəbōd məlākîm ḥăqōr dābār"
      [⟨"חָקַר", "ḥāqar", "Infinitive construct חֲקֹר matches the construction with הַסְתֵּר in the first colon.", ["search out"]⟩]
      [⟨"Westminster Leningrad Codex 4.20, Open Scriptures Hebrew Bible (B19a)",
          "Pointed consonantal text of Proverbs 25:2. Cantillation and meteg omitted. The transliteration selects the focal clause.",
          "Text of the named edition."⟩]
      "Wisdom instruction"
      "The proverb places the glory of God and the glory of kings in parallel.",

    -- =========================================================================
    -- I. Job (8 anchors)
    -- =========================================================================
    anchor "SRC.SE3.JOB.2.7-10" "Job" "2:7-10"
      "Job's affliction, his wife's words, and receiving good and harm" .hebrew
      "בָּרֵךְ אֱלֹהִים וָמֻת ... גַּם אֶת־הַטּוֹב נְקַבֵּל מֵאֵת הָאֱלֹהִים וְאֶת־הָרָע לֹא נְקַבֵּל"
      "bārēk ʾĕlōhîm wāmut ... gam ʾet-haṭṭôb nəqabbēl mēʾēt hāʾĕlōhîm wəʾet-hārāʿ lōʾ nəqabbēl"
      [lexical "בָּרַךְ" "bārak"
          "Piel imperative, masculine singular (bārēk) in Job 2:9, used euphemistically \
           for cursing or renouncing God (compare Job 1:5, 11; 2:5)."
          ["curse (euphemistic)", "renounce", "bless"],
       lexical "קָבַל" "qābal"
          "Piel imperfect, first common plural (nəqabbēl), repeated twice in Job 2:10 with \
           both haṭṭôb (good) and hārāʿ (harm) as direct objects."
          ["receive", "accept", "take"],
       lexical "רַע" "raʿ"
          "Masculine singular adjective used substantivally with definite article (hārāʿ), \
           denoting disaster or bodily harm in contrast to haṭṭôb (good)."
          ["calamity", "adversity", "harm"]]
      [mtWitness "Job 2:9-10"
          "Job rejects his wife's counsel to curse God and die, asking whether mortals should \
           accept good from God while not accepting harm. Job 2:10b notes that in all this \
           Job did not sin with his lips (biśpātāyw)."
          "The consonants and vowels are stable; the prepositional phrase with his lips \
           limits the narrator's remark to Job's spoken words here.",
       witness "LXX, Job 2:9"
          "Expands Job's wife's brief Hebrew speech into a longer lament over her wandering \
           and the loss of her children, rendering bārēk as eipon ti rhēma eis kyrion (speak \
           some word against the Lord)."
          "Early Greek witness expanding the wife's speech and making the euphemism explicit."]
      "Prose frame narrative and household dialogue"
      "Struck with painful sores upon an ash heap, Job answers his wife before his three \
       friends arrive.",

    anchor "SRC.SE3.JOB.3.1-26" "Job" "3:1-26"
      "Cursing the day of birth and questioning bitter life" .hebrew
      "יֹאבַד יוֹם אִוָּלֶד בּוֹ ... לָמָּה יִתֵּן לְעָמֵל אוֹר וְחַיִּים לְמָרֵי נָפֶשׁ"
      "yōʾbad yôm ʾiwwāled bô ... lāmmâ yittēn ləʿāmēl ʾôr wəḥayyîm ləmārê nāpeš"
      [lexical "קָלַל" "qālal"
          "Piel wayyiqtol, third masculine singular (wayəqallēl) in Job 3:1, taking yômô \
           (his day) rather than God as its direct object."
          ["curse", "treat as accursed", "execrate"],
       lexical "אָבַד" "ʾābad"
          "Qal jussive, third masculine singular (yōʾbad) in Job 3:3, wishing that the day \
           of his birth perish and turn back to darkness."
          ["perish", "be blotted out", "vanish"],
       lexical "עָמֵל" "ʿāmēl"
          "Masculine singular adjective with lə (ləʿāmēl) in Job 3:20, parallel to mārê nāpeš \
           (bitter of soul) in Job's why-question."
          ["sufferer", "miserable one", "toiling person"]]
      [mtWitness "Job 3:3, 20"
          "Opens the poetic section of Job with a curse on his day of birth naming Leviathan \
           (Job 3:8) and describing the quiet of the grave where the slave is free from his \
           master (Job 3:19)."
          "The Hebrew text preserves Job's wish never to have been born.",
       witness "LXX, Job 3:3, 8, 20"
          "Translates the birth-day curse closely and renders liwyātān in Job 3:8 as to mega \
           kētos (the great sea monster)."
          "Greek witness agrees closely with MT on Job's opening lament."]
      "Poetic lament and self-imprecation"
      "After seven days of silent mourning on the ground with his three friends, Job speaks \
       aloud to curse the day of his birth and ask why life is given to the afflicted.",

    anchor "SRC.SE3.JOB.4.7-9" "Job" "4:7-9"
      "Eliphaz's question on the innocent and the wicked" .hebrew
      "זְכָר־נָא מִי הוּא נָקִי אָבָד וְאֵיפֹה יְשָׁרִים נִכְחָדוּ"
      "zəkor-nāʾ mî hûʾ nāqî ʾābād wəʾêpōh yəšārîm nikḥādû"
      [lexical "נָקִי" "nāqî"
          "Masculine singular adjective fronted in Eliphaz's rhetorical question (Job 4:7), \
           asking who that was innocent ever perished."
          ["innocent", "guiltless", "blameless"],
       lexical "כָּחַד" "kāḥad"
          "Niphal perfect, third common plural pausal (nikḥādû), parallel to ʾābād (perished) \
           in Job 4:7."
          ["be cut off", "be effaced", "be destroyed"],
       lexical "אָוֶן" "ʾāwen"
          "Masculine singular noun in Job 4:8 (ḥōrəšê ʾāwen, those who plow iniquity), paired \
           with the verb yiqṣəruhû (they reap it)."
          ["iniquity", "trouble", "wickedness"]]
      [mtWitness "Job 4:7-9"
          "Eliphaz opens the dialogue by asking who that was innocent ever perished and \
           stating that those who plow iniquity reap it. In the prose closing (Job 42:7), \
           YHWH tells Eliphaz that he and his friends did not speak rightly."
          "The book assigns these lines to Eliphaz within a speech later rebuked in Job 42:7.",
       witness "LXX, Job 4:7-9"
          "Preserves the rhetorical question closely, asking which righteous person has been \
           destroyed root and branch (holorriza)."
          "Greek witness matches Eliphaz's statement in MT."]
      "Wisdom disputation speech"
      "Eliphaz the Temanite addresses Job after Job's opening lament, citing his own \
       observation that disaster falls on wrongdoers rather than the innocent.",

    anchor "SRC.SE3.JOB.9.22-24" "Job" "9:22-24"
      "Job's charge that blameless and wicked perish alike" .hebrew
      "תָּם וְרָשָׁע הוּא מְכַלֶּה ... אֶרֶץ נִתְּנָה בְיַד־רָשָׁע פְּנֵי־שֹׁפְטֶיהָ יְכַסֶּה"
      "tām wərāšāʿ hûʾ məkalleh ... ʾereṣ nittənâ bəyad-rāšāʿ pənê-šōpəṭeyhā yəkasseh"
      [lexical "תָּם" "tām"
          "Masculine singular adjective (tām), the same word YHWH applied to Job in Job 1:8 \
           and 2:3, here paired with rāšāʿ (wicked)."
          ["blameless", "whole", "person of integrity"],
       lexical "כָּלָה" "kālā"
          "Piel participle, masculine singular (məkalleh) with independent pronoun hûʾ (he), \
           naming God as the agent destroying blameless and wicked alike."
          ["destroy", "bring to an end", "consume"],
       lexical "כָּסָה" "kāsâ"
          "Piel imperfect, third masculine singular (yəkasseh) in Job 9:24, stating that he \
           covers the faces of the earth's judges."
          ["cover", "blindfold", "veil"]]
      [mtWitness "Job 9:22, 24"
          "Job replies to Bildad's speech (Job 8) with the clause ʾaḥat hîʾ (it is all one), \
           stating that God destroys blameless and wicked alike and that the earth is given \
           into the hand of the wicked."
          "The Hebrew wording is explicit; readers weigh these lines against YHWH's challenge \
           in Job 40:8 and the closing verdict in Job 42:7.",
       witness "LXX, Job 9:22, 24"
          "Translates tām wərāšāʿ in 9:22 as megan kai dynasten (the great and powerful) \
           while retaining the statement in 9:24 that earth is handed over to the impious."
          "The Greek substitutes social-status adjectives for blameless and wicked in 9:22."]
      "Disputation speech and lament"
      "Answering Bildad, Job argues that he cannot win a lawsuit against God and states that \
       the blameless and the wicked meet the same destruction.",

    anchor "SRC.SE3.JOB.16.18-21" "Job" "16:18-21"
      "Uncovered blood and appeal to a witness in heaven" .hebrew
      "אֶרֶץ אַל־תְּכַסִּי דָמִי ... הִנֵּה־בַשָּׁמַיִם עֵדִי וְשָׂהֲדִי בַּמְּרוֹמִים"
      "ʾereṣ ʾal-təkassî dāmî ... hinnēh-baššāmayim ʿēdî wəśāhădî bammərômîm"
      [lexical "עֵד" "ʿēd"
          "Masculine singular noun with first singular suffix (ʿēdî) in Job 16:19, naming a \
           witness in heaven."
          ["witness", "testifier", "legal guarantor"],
       lexical "שָׂהֵד" "śāhēd"
          "Aramaic noun with first singular suffix (wəśāhădî) in Job 16:19, standing in \
           parallelism with ʿēdî in the heights."
          ["witness", "voucher", "advocate"],
       lexical "יָכַח" "yākaḥ"
          "Hiphil jussive, third masculine singular (wəyôkaḥ) in Job 16:21, asking that the \
           witness argue a mortal's case with God as a person does for a neighbor."
          ["arbitrate", "plead a case", "mediate"]]
      [mtWitness "Job 16:18-21"
          "Addresses the earth with the command not to cover Job's blood (compare Genesis \
           4:10), then turns from describing God's attack (16:9-14) to pointing to a witness \
           in heaven who can argue his case with God."
          "The Hebrew text does not explicitly identify the heavenly witness.",
       witness "LXX, Job 16:18-19"
          "Renders ʿēdî as ho martys mou (my witness) and śāhădî as ho synistōr mou (my \
           confidant or advocate) in the highest places."
          "Early Greek witness matching the courtroom vocabulary of MT."]
      "Lament with legal appeal"
      "After calling his friends miserable comforters (Job 16:2), Job addresses the earth \
       and then appeals to a witness in heaven while pouring out tears to God.",

    anchor "SRC.SE3.JOB.24.1-14" "Job" "24:1-14"
      "Exploitation of the poor and unappointed times of judgment" .hebrew
      "חֲמוֹר יְתוֹמִים יִנְהָגוּ יַחְבְּלוּ שׁוֹר אַלְמָנָה ... וֶאֱלוֹהַּ לֹא־יָשִׂים תִּפְלָה"
      "ḥămôr yətômîm yinhāgû yaḥbəlû šôr ʾalmānâ ... weʾĕlôah lōʾ-yāśîm tiplâ"
      [lexical "חָבַל" "ḥābal"
          "Qal imperfect, third masculine plural (yaḥbəlû) in Job 24:3, naming taking a \
           widow's ox as a debt pledge (compare Deuteronomy 24:17)."
          ["seize as pledge", "distrain", "confiscate for debt"],
       lexical "אַלְמָנָה" "ʾalmānâ"
          "Feminine singular noun paired with yətômîm (orphans) in Job 24:3, naming \
           households without a male head or landowner."
          ["widow", "bereaved woman"],
       lexical "תִּפְלָה" "tiplâ"
          "Feminine singular noun in Job 24:12 (lōʾ-yāśîm tiplâ, God does not charge wrong); \
           the same consonants can also be vocalized təpillâ (prayer)."
          ["wrong", "unseemliness", "folly"]]
      [mtWitness "Job 24:3, 12"
          "Lists moving boundary markers, taking orphans' donkeys and widows' oxen, forcing \
           ragged laborers to harvest hungry, and leaving the wounded groaning in the city \
           while God sets no visible times of judgment (Job 24:1)."
          "The consonants tplh in 24:12 support either MT tiplâ (wrong) or təpillâ (prayer).",
       witness "LXX, Job 24:3, 12"
          "Preserves the seizure of the orphan's donkey and widow's ox and renders 24:12b \
           as a question asking why God did not turn to visit them."
          "Greek witness reflects the same complaint about divine non-intervention."]
      "Wisdom disputation speech"
      "Answering Eliphaz's accusations in Job 22, Job asks why times of judgment are hidden \
       and describes widespread mistreatment of the poor that goes unpunished.",

    anchor "SRC.SE3.JOB.29.11-17" "Job" "29:11-17"
      "Delivering the poor and breaking the oppressor's fangs" .hebrew
      "כִּי־אֲמַלֵּט עָנִי מְשַׁוֵּעַ וְיָתוֹם וְלֹא־עֹזֵר לוֹ ... וָאֲשַׁבְּרָה מְתַלְּעוֹת עַוָּל"
      "kî-ʾămallēṭ ʿānî məšawwēaʿ wəyātôm wəlōʾ-ʿōzēr lô ... wāʾăšabbərâ mətalləʿôt ʿawwāl"
      [lexical "מָלַט" "mālaṭ"
          "Piel imperfect, first common singular (ʾămallēṭ) with habitual force in Job 29:12, \
           describing rescuing the poor who cried out."
          ["rescue", "deliver", "bring to safety"],
       lexical "מִשְׁפָּט" "mišpāṭ"
          "Masculine singular noun with first singular suffix in Job 29:14, paired with \
           ṣedeq (righteousness) in clothing imagery (robe and turban)."
          ["justice", "fair adjudication", "legal right"],
       lexical "עַוָּל" "ʿawwāl"
          "Masculine singular noun in Job 29:17 (mətalləʿôt ʿawwāl), naming the wrongdoer \
           whose fangs Job broke to pull prey from his teeth."
          ["unjust oppressor", "wrongdoer", "predator"]]
      [mtWitness "Job 29:12, 17"
          "Job recounts his former seat at the town gate: rescuing the crying poor and \
           fatherless, aiding the blind and lame, searching out the case of the stranger he \
           did not know (29:16), and tearing prey from the teeth of the wrongdoer."
          "The quoted Hebrew wording is stable in MT.",
       witness "LXX, Job 29:12, 17"
          "Preserves the rescue of the poor from the hand of the mighty, aid to the orphan, \
           and shattering the jaws of the unrighteous."
          "Hebrew and Greek witnesses agree closely."]
      "Retrospective lament and account of past conduct"
      "In his closing monologue before his friends and townspeople, Job contrasts his present \
       disgrace with his former role as an elder hearing cases at the city gate.",

    anchor "SRC.SE3.JOB.42.7-17" "Job" "42:7-17"
      "YHWH's verdict on Job's speech and inheritance for his daughters" .hebrew
      "כִּי לֹא דִבַּרְתֶּם אֵלַי נְכוֹנָה כְּעַבְדִּי אִיּוֹב ... וַיִּתֵּן לָהֶם אֲבִיהֶם נַחֲלָה בְּתוֹךְ אֲחֵיהֶם"
      "kî lōʾ dibbartem ʾēlay nəkônâ kəʿabdî ʾiyyôb ... wayyittēn lāhem ʾăbîhem naḥălâ bətôk ʾăḥêhem"
      [lexical "כּוּן" "kûn"
          "Niphal participle, feminine singular used adverbially (nəkônâ) in Job 42:7-8, \
           repeated twice in YHWH's verdict comparing Job's words with his friends' words."
          ["right", "truthful", "steadfast", "trustworthy"],
       lexical "אֵלַי" "ʾēlay"
          "Preposition ʾel with first singular suffix in Job 42:7-8, usable either for \
           speaking about me or speaking directly to me."
          ["about me", "to me", "concerning me"],
       lexical "נַחֲלָה" "naḥălâ"
          "Feminine singular noun in Job 42:15, naming the landed inheritance Job gives his \
           three named daughters alongside their brothers (compare Numbers 27:8)."
          ["inheritance", "patrimonial share", "estate"]]
      [mtWitness "Job 42:7, 15"
          "YHWH rebukes Eliphaz and his two friends twice, tells them to have Job pray for \
           them, restores Job's fortunes twofold when he prays for his friends (42:10), and \
           records that Job gave his three named daughters an inheritance among their brothers \
           (42:14-15)."
          "The consonants and vowels are stable; the meaning of ʾēlay (about me vs to me) \
           and the relation of the prose restoration to the poetic speeches are open to readers.",
       witness "11QtgJob (11Q10, col. XXXVIII) and LXX, Job 42"
          "The Qumran Aramaic targum (11Q10, col. XXXVIII) covers Job 42:9-12 (Job's intercession, \
           the relatives' visit, and the opening of restoration, omitting vv. 7-8 and ending before \
           the daughters' inheritance in v. 15); MT and LXX attest 42:7-17, with LXX adding a \
           closing postscript mentioning rising again with those the Lord raises (42:17a) and \
           identifying Job with Jobab."
          "Qumran corroborates 42:9-12; MT and LXX attest 42:7-17 (LXX adds a postscript)."]
      "Prose epilogue and verdict"
      "After the speeches from the whirlwind, YHWH addresses Eliphaz directly about the \
       friends' words and Job's intercession, and the narrator reports the restoration of \
       Job's household.",

    -- =========================================================================
    -- II. Psalms (20 anchors; bookName := "Psalm")
    -- =========================================================================
    anchor "SRC.SE3.PS.1.1-6" "Psalm" "1:1-6"
      "Two ways, Torah recitation, and the planted tree" .hebrew
      "כִּי אִם בְּתוֹרַת יְהוָה חֶפְצוֹ וּבְתוֹרָתוֹ יֶהְגֶּה יוֹמָם וָלָיְלָה ... כִּי־יוֹדֵעַ יְהוָה דֶּרֶךְ צַדִּיקִים"
      "kî ʾim bətôrat YHWH ḥepṣô ûbətôrātô yehgeh yômām wālāylâ ... kî-yôdēaʿ YHWH derek ṣaddîqîm"
      [lexical "אַשְׁרֵי" "ʾašrê"
          "Masculine plural construct exclamation opening Psalm 1:1 (and closing Psalm 2:12), \
           pronouncing a person fortunate."
          ["blessed", "flourishing", "how fortunate"],
       lexical "תּוֹרָה" "tôrâ"
          "Feminine singular noun repeated twice in Psalm 1:2, paired with ḥēpeṣ (delight) \
           and yehgeh (recite/meditate)."
          ["instruction", "teaching", "Torah"],
       lexical "הָגָה" "hāgâ"
          "Qal imperfect, third masculine singular (yehgeh) in Psalm 1:2, denoting low \
           audible recitation or quiet study day and night."
          ["murmur", "recite softly", "meditate"]]
      [mtWitness "Psalm 1:1-6"
          "Contrasts the person who delights in YHWH's instruction, likened to a tree planted \
           by streams whose work succeeds (yaṣlîaḥ, 1:3), with the wicked likened to \
           windblown chaff that does not stand in the judgment."
          "The Hebrew wording is stable; readers weigh the statement in 1:3 against the \
           laments of innocent sufferers that follow in the Psalter.",
       witness "LXX, Psalm 1:1-6"
          "Translates tôrâ as nomos (law) and yehgeh as meletēsei (will recite/meditate), \
           and repeats ou houtōs (not so) twice in 1:4."
          "Greek witness follows MT closely aside from the doubled phrase in 1:4."]
      "Wisdom-Torah opening psalm"
      "An unnamed speaker introduces the Psalter by contrasting the path of the righteous \
       with the path of the wicked and scoffers.",

    anchor "SRC.SE3.PS.2.1-12" "Psalm" "2:1-12"
      "Raging nations, the enthroned king, and taking refuge" .hebrew
      "בְּנִי אַתָּה אֲנִי הַיּוֹם יְלִדְתִּיךָ ... נַשְּׁקוּ־בַר פֶּן־יֶאֱנַף ... אַשְׁרֵי כָּל־חוֹסֵי בוֹ"
      "bənî ʾattâ ʾănî hayyôm yəlidtîkā ... naššəqû-bar pen-yeʾĕnap ... ʾašrê kol-ḥôsê bô"
      [lexical "מָשִׁיחַ" "māšîaḥ"
          "Masculine singular adjective used substantivally with third singular suffix \
           (məšîḥô) in Psalm 2:2, naming YHWH's anointed king."
          ["anointed one", "messiah", "consecrated ruler"],
       lexical "בַּר" "bar"
          "Ambiguous word in Psalm 2:12 (naššəqû-bar): either the Aramaic noun son (kiss \
           the son) or the Hebrew adjective pure/sincere (kiss purely)."
          ["son (Aramaic)", "purely", "sincerely"],
       lexical "חָסָה" "ḥāsâ"
          "Qal active participle, masculine plural construct (ḥôsê) in Psalm 2:12, closing \
           the address to foreign kings with those who take refuge in him."
          ["take refuge", "seek shelter", "trust"]]
      [mtWitness "Psalm 2:7, 12"
          "Quotes YHWH's decree to the king on Zion (Psalm 2:7), describes rule with an iron \
           rod (2:9), and closes by warning kings and earthly judges to serve YHWH and take \
           refuge (2:10-12)."
          "The phrase naššəqû-bar in 2:12 is a well-known lexical crux.",
       witness "LXX, Psalm 2:7, 12"
          "Renders Psalm 2:7 closely (cited in Acts 13:33 and Hebrews 1:5), and translates \
           naššəqû-bar in 2:12 as draxasthe paideias (lay hold of instruction)."
          "Shows ancient uncertainty over the consonants and sense of bar in 2:12."]
      "Royal enthronement psalm"
      "The speaker reports the plotting of foreign nations and kings, quotes YHWH's decree \
       to the anointed king on Zion, and directly warns the kings and judges of the earth \
       (Psalm 2:10).",

    anchor "SRC.SE3.PS.10.1-18" "Psalm" "10:1-18"
      "Questioning YHWH's distance and seeking justice for the orphan" .hebrew
      "לָמָה יְהוָה תַּעֲמֹד בְּרָחוֹק ... לִשְׁפֹּט יָתוֹם וָדָךְ בַּל־יוֹסִיף עוֹד לַעֲרֹץ אֱנוֹשׁ מִן־הָאָרֶץ"
      "lāmâ YHWH taʿămōd bərāḥôq ... lišpōṭ yātôm wādāk bal-yôsîp ʿôd laʿărōṣ ʾĕnôš min-hāʾāreṣ"
      [lexical "דָּרַשׁ" "dāraš"
          "Qal imperfect, third masculine singular (bal-yidrōš, he will not call to account) \
           in Psalm 10:4 and 10:13, quoted as the wicked person's inward thought."
          ["call to account", "investigate", "require justice"],
       lexical "דַּךְ" "dak"
          "Masculine singular adjective in pausal form (wādāk) in Psalm 10:18, paired with \
           yātôm (orphan) as the object of lišpōṭ (to do justice for)."
          ["crushed", "oppressed", "downtrodden"],
       lexical "עָרַץ" "ʿāraṣ"
          "Qal infinitive construct (laʿărōṣ) in Psalm 10:18, governed by bal-yôsîp ʿôd \
           (may mortal earthlings no longer strike terror)."
          ["terrorize", "strike dread", "oppress violently"]]
      [mtWitness "Psalm 10:1, 18"
          "Opens by asking why YHWH stands far off while the wicked ambush the poor and say \
           God forgets or will not call to account (10:4, 11, 13), and ends with confidence \
           that YHWH hears the afflicted and does justice for the orphan and crushed."
          "Psalms 9 and 10 share a broken alphabetic acrostic sequence across the two poems.",
       witness "LXX, Psalm 9:22-39"
          "Joins Hebrew Psalms 9 and 10 into a single poem (LXX Psalm 9), preserving the \
           final plea for the orphan and humble so that mortals cease to boast on earth."
          "Attests the close textual linkage between Hebrew Psalms 9 and 10."]
      "Lament against violent oppressors"
      "A speaker addresses YHWH directly on behalf of the poor and helpless, quoting the \
       boasts of predatory wrongdoers and asking YHWH to act as judge and king.",

    anchor "SRC.SE3.PS.14.1-7" "Psalm" "14:1-7"
      "The fool saying there is no God and devouring the people" .hebrew
      "אָמַר נָבָל בְּלִבּוֹ אֵין אֱלֹהִים ... אֵין עֹשֵׂה־טוֹב ... אֹכְלֵי עַמִּי אָכְלוּ לֶחֶם"
      "ʾāmar nābāl bəlibbô ʾên ʾĕlōhîm ... ʾên ʿōśēh-ṭôb ... ʾōkəlê ʿammî ʾākəlû leḥem"
      [lexical "נָבָל" "nābāl"
          "Masculine singular noun/adjective (nābāl) in Psalm 14:1, designating a reckless, \
           senseless, or morally callous person."
          ["moral fool", "callous reprobate", "senseless person"],
       lexical "שָׁחַת" "šāḥat"
          "Hiphil perfect, third common plural (hišḥîtû) in Psalm 14:1, paired with hitʿîbû \
           (acted abominably) to describe the deeds following the denial."
          ["act corruptly", "ruin", "spoil"],
       lexical "אָכַל" "ʾākal"
          "Qal active participle, masculine plural construct (ʾōkəlê) in Psalm 14:4, \
           comparing evildoers' treatment of the people to eating bread."
          ["devour", "consume", "exploit"]]
      [mtWitness "Psalm 14:1, 4"
          "Closely paralleled by Psalm 53. Links the inward statement ʾên ʾĕlōhîm (there is \
           no God) with corrupt deeds and devouring the people, while also referring to a \
           righteous generation (dôr ṣaddîq, 14:5) and the poor whose refuge is YHWH (14:6)."
          "The Hebrew wording is stable; readers weigh the sweeping clause none does good \
           (14:1, 3) alongside the righteous group named in 14:5-6.",
       witness "LXX, Psalm 13:1-7"
          "Major Greek manuscripts (including Vaticanus and Sinaiticus) insert after verse 3 \
           a series of Old Testament lines matching Romans 3:13-18; MT lacks this addition."
          "Illustrates an early Greek expansion matching the quotation chain in Romans 3."]
      "Lament and indictment"
      "The speaker describes the conduct of fools and evildoers, reports YHWH looking down \
       on humanity from heaven, and closes with a wish for Israel's deliverance from Zion \
       (Psalm 14:7).",

    anchor "SRC.SE3.PS.15.1-5" "Psalm" "15:1-5"
      "Sanctuary entrance inquiry: truthfulness, oaths, and refusal of interest and bribes" .hebrew
      "הוֹלֵךְ תָּמִים וּפֹעֵל צֶדֶק וְדֹבֵר אֱמֶת בִּלְבָבוֹ ... כַּסְפּוֹ לֹא־נָתַן בְּנֶשֶׁךְ וְשֹׁחַד עַל־נָקִי לֹא לָקָח"
      "hôlēk tāmîm ûpōʿēl ṣedeq wədōbēr ʾĕmet bilbābô ... kaspô lōʾ-nātan bənešek wəšōḥad ʿal-nāqî lōʾ lāqāḥ"
      [lexical "תָּמִים" "tāmîm"
          "Masculine singular adjective used adverbially with hôlēk (walking blamelessly) in \
           Psalm 15:2."
          ["blameless", "whole", "of integrity"],
       lexical "נֶשֶׁךְ" "nešek"
          "Masculine singular noun with bə (bənešek) in Psalm 15:5, denoting interest \
           charged on loans (compare Exodus 22:25; Leviticus 25:36-37)."
          ["usury", "exploitative interest", "biting charge"],
       lexical "שֹׁחַד" "šōḥad"
          "Masculine singular noun in Psalm 15:5 (šōḥad ʿal-nāqî), naming a bribe taken \
           against an innocent person."
          ["bribe", "corrupt inducement"]]
      [mtWitness "Psalm 15:2, 5"
          "Answers the opening question (who may sojourn in YHWH's tent and dwell on his \
           holy hill?) with ten conduct clauses covering speech, treatment of neighbors, \
           keeping a sworn oath even to one's own hurt (15:4), and refusing interest and \
           bribes (15:5)."
          "The Hebrew text lists moral, speech, and financial conduct without naming ritual \
           acts.",
       witness "LXX, Psalm 14:2, 5"
          "Translates nešek as tokos (interest) and šōḥad as dōra (gifts/bribes), preserving \
           all ten clauses of the answer."
          "Hebrew and Greek witnesses agree closely."]
      "Temple entrance liturgy"
      "A worshiper asks YHWH who may dwell on his holy hill, and the reply states ten traits \
       of speech, promise-keeping, and financial dealings.",

    anchor "SRC.SE3.PS.24.1-6" "Psalm" "24:1-6"
      "The earth belongs to YHWH; clean hands and a pure heart" .hebrew
      "לַיהוָה הָאָרֶץ וּמְלוֹאָהּ תֵּבֵל וְיֹשְׁבֵי בָהּ ... נְקִי כַפַּיִם וּבַר־לֵבָב"
      "laYHWH hāʾāreṣ ûməlôʾāh tēbēl wəyōšəbê bāh ... nəqî kappayim ûbar-lēbāb"
      [lexical "מְלוֹא" "məlôʾ"
          "Masculine singular noun with third feminine singular suffix (ûməlôʾāh) in Psalm \
           24:1, parallel to the world and those who dwell in it."
          ["fullness", "all that fills it", "entire contents"],
       lexical "נָקִי" "nāqî"
          "Masculine singular construct adjective (nəqî kappayim, clean of hands) in Psalm \
           24:4, describing conduct free of wrongdoing."
          ["innocent", "clean", "guiltless"],
       lexical "בַּר" "bar"
          "Masculine singular construct adjective (bar-lēbāb, pure of heart) in Psalm 24:4, \
           paired directly with clean hands."
          ["pure", "clean", "uncorrupted"]]
      [mtWitness "Psalm 24:1, 4"
          "Opens by attributing the earth and its inhabitants to YHWH as founder over the \
           seas (24:1-2), then asks who may ascend YHWH's hill. Verse 4 has a Ketiv/Qere \
           pair: Ketiv napšî (my soul) vs Qere napšô (his soul) not lifted up to falsehood."
          "Both outward hands and inward heart are joined in 24:4; MT marks the suffix \
           variant in Ketiv/Qere.",
       witness "LXX, Psalm 23:1, 4"
          "Adds a superscription assigning the psalm to the first day of the week and \
           follows Qere napšô (tēn psychēn autou); Psalm 24:1 is cited in 1 Corinthians \
           10:26."
          "Attests early liturgical use and agrees with the MT Qere in 24:4."]
      "Processional hymn and entrance liturgy"
      "Worshipers declare YHWH's ownership of the earth, ask who may stand in his holy \
       place, and hear the answer naming clean hands, pure heart, and truthful oaths.",

    anchor "SRC.SE3.PS.34.15-22" "Psalm" "34:15-22"
      "Nearness to the brokenhearted and the many troubles of the righteous" .hebrew
      "קָרוֹב יְהוָה לְנִשְׁבְּרֵי־לֵב וְאֶת־דַּכְּאֵי־רוּחַ יוֹשִׁיעַ ... רַבּוֹת רָעוֹת צַדִּיק"
      "qārôb YHWH lənišbərê-lēb wəʾet-dakkəʾê-rûaḥ yôšîaʿ ... rabbôt rāʿôt ṣaddîq"
      [lexical "שָׁבַר" "šābar"
          "Niphal participle, masculine plural construct (lənišbərê-lēb) in MT Psalm 34:19 \
           (English 34:18), naming those broken in heart."
          ["brokenhearted", "shattered in heart"],
       lexical "דַּכָּא" "dakkāʾ"
          "Masculine plural construct adjective (dakkəʾê-rûaḥ) in MT Psalm 34:19, parallel \
           to brokenhearted as the direct object of yôšîaʿ (he saves)."
          ["crushed", "contrite", "beaten down"],
       lexical "פָּדָה" "pādā"
          "Qal active participle, masculine singular (pôdeh) in MT Psalm 34:23 (English \
           34:22), closing the poem with YHWH redeeming the life of his servants."
          ["redeem", "ransom", "rescue"]]
      [mtWitness "Psalm 34:16-23"
          "English Psalm 34:15-22 corresponds to MT Psalm 34:16-23 because MT 34:1 holds the \
           superscription. MT 34:20 (English 34:19) states rabbôt rāʿôt ṣaddîq (many are \
           the troubles of the righteous), followed by deliverance and guarding all his \
           bones (MT 34:21)."
          "The Hebrew wording is stable; readers examine how guarding every bone relates to \
           the preceding acknowledgment of many troubles.",
       witness "LXX, Psalm 33:16-23"
          "Follows the Hebrew acrostic lines closely; LXX Psalm 33:21 on unbroken bones is \
           echoed alongside Exodus 12:46 in John 19:36."
          "Greek witness agrees closely with MT."]
      "Alphabetic acrostic thanksgiving and instruction"
      "A speaker who has experienced deliverance teaches the humble (ʿănāwîm) and the \
       children (34:11) that the righteous face many troubles while YHWH stays close to \
       the brokenhearted.",

    anchor "SRC.SE3.PS.37.1-11" "Psalm" "37:1-11"
      "Do not fret over wrongdoers; the humble inherit the land" .hebrew
      "אַל־תִּתְחַר בַּמְּרֵעִים אַל־תְּקַנֵּא בְּעֹשֵׂי עַוְלָה ... וַעֲנָוִים יִירְשׁוּ־אָרֶץ וְהִתְעַנְּגוּ עַל־רֹב שָׁלוֹם"
      "ʾal-titḥar bammərēʿîm ʾal-təqannēʾ bəʿōśê ʿawlâ ... waʿănāwîm yîrəšû-ʾāreṣ wəhitʿannəgû ʿal-rōb šālôm"
      [lexical "חָרָה" "ḥārâ"
          "Hithpael jussive, second masculine singular (ʾal-titḥar), repeated in Psalm 37:1, \
           7, and 8 to forbid heating up in anger over evildoers."
          ["fret", "heat up with resentment", "be agitated"],
       lexical "עָנָו" "ʿānāw"
          "Masculine plural adjective (waʿănāwîm) in Psalm 37:11, designating the humble or \
           lowly who inherit the land."
          ["meek", "humble", "afflicted poor"],
       lexical "יָרַשׁ" "yāraš"
          "Qal imperfect, third masculine plural (yîrəšû-ʾāreṣ), repeated five times across \
           Psalm 37 for taking or keeping possession of the land."
          ["inherit", "possess", "take as patrimony"]]
      [mtWitness "Psalm 37:1, 11"
          "An alphabetic acrostic warning against envy and anger when wrongdoers succeed. \
           Later in the same poem (37:25), the speaker states that he has never seen the \
           righteous forsaken or their children begging bread."
          "The contrast between short-lived evildoers and enduring possession of the land \
           is explicit in MT.",
       witness "4QpPs^a (4Q171) and LXX, Psalm 36:1, 11"
          "The Qumran commentary applies the promise of inheriting the land to the \
           congregation of the poor after a forty-year period; LXX hoi praeis \
           klēronomēsousin gēn is echoed in Matthew 5:5."
          "Attests both Qumran group interpretation and the Greek phrasing echoed in Matthew."]
      "Alphabetic acrostic wisdom psalm"
      "An older speaker (Psalm 37:25) instructs a listener not to fret over thriving \
       wrongdoers, promising that the humble will inherit the land and enjoy peace.",

    anchor "SRC.SE3.PS.46.1-11" "Psalm" "46:1-11"
      "Refuge amid upheaval and stopping wars to the end of the earth" .hebrew
      "אֱלֹהִים לָנוּ מַחֲסֶה וָעֹז ... מַשְׁבִּית מִלְחָמוֹת עַד־קְצֵה הָאָרֶץ ... הַרְפּוּ וּדְעוּ כִּי־אָנֹכִי אֱלֹהִים"
      "ʾĕlōhîm lānû maḥăseh wāʿōz ... mašbît milḥāmôt ʿad-qəṣēh hāʾāreṣ ... harpû ûdəʿû kî-ʾānōkî ʾĕlōhîm"
      [lexical "מַחֲסֶה" "maḥăseh"
          "Masculine singular noun in MT Psalm 46:2 (English 46:1), naming God as shelter \
           even if earth shifts and mountains fall into the sea."
          ["refuge", "shelter", "safe stronghold"],
       lexical "שָׁבַת" "šābat"
          "Hiphil participle, masculine singular (mašbît) in MT Psalm 46:10 (English 46:9), \
           describing God as causing wars to cease, breaking bows, snapping spears, and \
           burning shields."
          ["cause to cease", "abolish", "bring to an end"],
       lexical "רָפָה" "rāpâ"
          "Hiphil imperative, masculine plural (harpû) in MT Psalm 46:11 (English 46:10), \
           meaning let go, drop hands, or desist."
          ["desist", "drop weapons", "let go", "be still"]]
      [mtWitness "Psalm 46:2-12"
          "English Psalm 46:1-11 corresponds to MT Psalm 46:2-12 because MT 46:1 holds the \
           superscription. Moves from shaking mountains and roaring waters to God halting \
           wars to the end of the earth (MT 46:10) and speaking directly in MT 46:11."
          "The verb harpû has no explicit vocative addressee in MT 46:11, leaving open \
           whether God speaks to warring nations or to Israel.",
       witness "LXX, Psalm 45:2-12"
          "Renders mašbît milḥāmôt as antanairōn polemous (removing wars) and harpû as \
           scholasate (desist / be still)."
          "Greek witness agrees closely with MT."]
      "Song of Zion and communal trust"
      "The community confesses God as refuge amid upheaval, invites hearers to view YHWH's \
       deeds on earth (46:8), and quotes God's plural command to desist and know that he \
       is God.",

    anchor "SRC.SE3.PS.49.5-20" "Psalm" "49:5-20"
      "Wealth cannot ransom a life; mortality and deliverance from Sheol" .hebrew
      "אָח לֹא־פָדֹה יִפְדֶּה אִישׁ לֹא־יִתֵּן לֵאלֹהִים כָּפְרוֹ ... אַךְ־אֱלֹהִים יִפְדֶּה נַפְשִׁי מִיַּד־שְׁאוֹל כִּי יִקָּחֵנִי"
      "ʾāḥ lōʾ-pādōh yipdeh ʾîš lōʾ-yittēn lēʾlōhîm koprô ... ʾak-ʾĕlōhîm yipdeh napšî miyyad-šəʾôl kî yiqqāḥēnî"
      [lexical "פָּדָה" "pādā"
          "Infinitive absolute plus Qal imperfect (pādōh yipdeh) in MT Psalm 49:8 (English \
           49:7), stating that no one can ransom another from death, contrasted with God \
           ransoming the speaker's life in MT 49:16 (English 49:15)."
          ["ransom", "redeem", "buy back"],
       lexical "כֹּפֶר" "kōper"
          "Masculine singular noun with third singular suffix (koprô) in MT Psalm 49:8, \
           naming the ransom price for a life that remains permanently too costly (MT 49:9)."
          ["ransom price", "atonement payment"],
       lexical "לָקַח" "lāqaḥ"
          "Qal imperfect, third masculine singular with first singular suffix (yiqqāḥēnî) in \
           MT Psalm 49:16 (English 49:15), the same verb used in Genesis 5:24 and Psalm 73:24."
          ["take", "receive", "deliver"]]
      [mtWitness "Psalm 49:6-21"
          "English Psalm 49:5-20 corresponds to MT Psalm 49:6-21 because MT 49:1 holds the \
           superscription. MT 49:8 starts with ʾāḥ (a brother), though some readers emend to \
           ʾak (surely) to match MT 49:16. Refrains in MT 49:13 and 49:21 compare mortals \
           without understanding to perishing beasts."
          "The consonantal word ʾāḥ in MT 49:8 and the scope of ransom from Sheol in MT \
           49:16 are both debated.",
       witness "LXX, Psalm 48:6-21"
          "Translates MT 49:8 literally as adelphos ou lytroutai (a brother does not redeem), \
           attesting the consonantal reading ʾāḥ."
          "Confirms the antiquity of ʾāḥ in MT 49:8 and preserves the contrast with MT 49:16."]
      "Wisdom psalm"
      "The speaker summons all peoples, both low and high, rich and poor (Psalm 49:1-2), \
       explaining why he does not fear wealthy oppressors who share the same grave as \
       everyone else.",

    anchor "SRC.SE3.PS.68.5-6" "Psalm" "68:5-6"
      "Father of orphans, advocate of widows, and freer of prisoners" .hebrew
      "אֲבִי יְתוֹמִים וְדַיַּן אַלְמָנוֹת אֱלֹהִים בִּמְעוֹן קָדְשׁוֹ אֱלֹהִים מוֹשִׁיב יְחִידִים בַּיְתָה מוֹצִיא אֲסִירִים בַּכּוֹשָׁרוֹת"
      "ʾăbî yətômîm wədayyan ʾalmānôt ʾĕlōhîm bimʿôn qodšô ʾĕlōhîm môšîb yəḥîdîm baytâ môṣîʾ ʾăsîrîm bakkôšārôt"
      [lexical "דַּיָּן" "dayyān"
          "Masculine singular construct noun (dayyan) in MT Psalm 68:6 (English 68:5), \
           naming God as judge or legal advocate of widows."
          ["judge", "legal advocate", "defender"],
       lexical "יָחִיד" "yāḥîd"
          "Masculine plural adjective (yəḥîdîm) in MT Psalm 68:7 (English 68:6), denoting \
           solitary or kinless people whom God settles in a home."
          ["solitary", "lonely", "kinless person"],
       lexical "כּוֹשָׁרוֹת" "kôšārôt"
          "Feminine plural hapax noun with bə (bakkôšārôt) in MT Psalm 68:7, describing the \
           well-being or freedom into which God leads prisoners."
          ["well-being", "liberty", "relief"]]
      [mtWitness "Psalm 68:6-7"
          "English Psalm 68:5-6 corresponds to MT Psalm 68:6-7 because MT 68:1 holds the \
           superscription. Names God in his holy habitation as father of orphans, judge of \
           widows, one who settles the solitary in a home, and one who brings prisoners out."
          "The hapax noun bakkôšārôt in MT 68:7 is the main lexical uncertainty in these \
           two verses.",
       witness "LXX, Psalm 67:6-7"
          "Renders yəḥîdîm as monotropous (solitary / single-minded) and bakkôšārôt as en \
           andreiai (in strength/courage)."
          "Preserves all four clauses describing God's care for orphans, widows, the \
           solitary, and captives."]
      "Festal victory hymn"
      "The singers summon the congregation to praise God, describing God in his holy \
       dwelling as protector of orphans, widows, the solitary, and prisoners.",

    anchor "SRC.SE3.PS.72.1-14" "Psalm" "72:1-14"
      "Prayer for the king to judge the poor and value their blood" .hebrew
      "אֱלֹהִים מִשְׁפָּטֶיךָ לְמֶלֶךְ תֵּן ... יִשְׁפֹּט עֲנִיֵּי־עָם יוֹשִׁיעַ לִבְנֵי אֶבְיוֹן וִידַכֵּא עוֹשֵׁק ... וְיֵיקַר דָּמָם בְּעֵינָיו"
      "ʾĕlōhîm mišpāṭeykā ləmelek tēn ... yišpōṭ ʿăniyyê-ʿām yôšîaʿ libnê ʾebyôn wîdakkēʾ ʿôšēq ... wəyêqar dāmām bəʿênāyw"
      [lexical "עוֹשֵׁק" "ʿôšēq"
          "Qal active participle, masculine singular of ʿāšaq in Psalm 72:4, naming the \
           oppressor whom the king is asked to crush."
          ["oppressor", "extortioner", "exploiter"],
       lexical "גָּאַל" "gāʾal"
          "Qal imperfect, third masculine singular (yigʾal) in Psalm 72:14, stating that the \
           king redeems the life of the needy from oppression (tôk) and violence (ḥāmās)."
          ["redeem", "liberate", "vindicate"],
       lexical "יָקַר" "yāqar"
          "Qal imperfect, third masculine singular (wəyêqar) in Psalm 72:14, declaring that \
           their blood is precious in the king's eyes."
          ["be precious", "be costly", "be highly valued"]]
      [mtWitness "Psalm 72:1, 4, 14"
          "Begins with a prayer asking God to give the king his judgments (mišpāṭeykā) and \
           righteousness, then describes the king defending the poor, saving the needy, \
           crushing the oppressor, and rescuing the weak who have no helper (72:12-14)."
          "The prefix-conjugation verbs in 72:2-14 can be read either as jussive wishes \
           (may he judge) or as indicative statements (he will judge).",
       witness "LXX, Psalm 71:1, 4, 14"
          "Renders ʿôšēq as sykophantēn (extortioner/false accuser) and translates dāmām \
           (their blood) in 72:14 as to onoma autōn (their name)."
          "Agrees with MT on the king's defense of the poor while substituting name for \
           blood in 72:14."]
      "Royal intercessory psalm"
      "The speaker prays to God for the king and the king's son (Psalm 72:1), asking that \
       his reign defend the poor, save the needy, and crush oppressors.",

    anchor "SRC.SE3.PS.89.38-51" "Psalm" "89:38-51"
      "Lament accusing YHWH of renouncing the covenant with David" .hebrew
      "וְאַתָּה זָנַחְתָּ וַתִּמְאָס ... נֵאַרְתָּה בְּרִית עַבְדֶּךָ ... אַיֵּה חֲסָדֶיךָ הָרִאשֹׁנִים אֲדֹנָי"
      "wəʾattâ zānaḥtā wattimʾās ... nēʾartâ bərît ʿabdekā ... ʾayyēh ḥăsādeykā hāriʾšōnîm ʾădōnāy"
      [lexical "זָנַח" "zānaḥ"
          "Qal perfect, second masculine singular (zānaḥtā) in MT Psalm 89:39 (English \
           89:38), paired with wattimʾās (you rejected) in a direct address to YHWH."
          ["cast off", "reject", "spurn"],
       lexical "נָאַר" "nāʾar"
          "Piel perfect, second masculine singular (nēʾartâ) in MT Psalm 89:40 (English \
           89:39), a rare verb occurring only here and Lamentations 2:7 for renouncing a \
           covenant."
          ["repudiate", "abhor", "renounce"],
       lexical "אֱמוּנָה" "ʾĕmûnâ"
          "Feminine singular noun with second masculine singular suffix (beʾĕmûnātekā) in \
           MT Psalm 89:50 (English 89:49), recalling YHWH's sworn faithfulness to David."
          ["faithfulness", "steadfast reliability"]]
      [mtWitness "Psalm 89:39-52"
          "English Psalm 89:38-51 corresponds to MT Psalm 89:39-52 because MT 89:1 holds the \
           superscription. After reciting YHWH's sworn oath to David in verses 1-37, the \
           psalm turns on wəʾattâ (but you) to describe the broken crown and ruined walls, \
           closing Book III with the question where are your former steadfast loves, \
           followed only by the Book III closing doxology in MT 89:53."
          "The Hebrew text preserves the complaint without an answering oracle inside the \
           psalm.",
       witness "LXX, Psalm 88:39-52"
          "Translates nēʾartâ bərît as katestrepsas tēn diathēkēn (you overturned the \
           covenant), keeping the blunt second-person accusation."
          "Greek witness preserves the direct charge of MT without softening it."]
      "Royal communal lament"
      "Following the defeat and disgrace of the Davidic king, the speaker confronts YHWH \
       directly with his earlier oath to David and asks how long his wrath will burn.",

    anchor "SRC.SE3.PS.94.1-23" "Psalm" "94:1-23"
      "Wrongdoing framed by statute and appeal to the Judge of the earth" .hebrew
      "אֵל־נְקָמוֹת יְהוָה ... הַיְחָבְרְךָ כִּסֵּא הַוּוֹת יֹצֵר עָמָל עֲלֵי־חֹק"
      "ʾēl-nəqāmôt YHWH ... hayəḥobrəkā kissēʾ hawwôt yōṣēr ʿāmāl ʿălê-ḥōq"
      [lexical "נְקָמָה" "nəqāmâ"
          "Feminine plural noun in construct (ʾēl-nəqāmôt) in Psalm 94:1, invoking YHWH as \
           God of acts of redress or vengeance."
          ["judicial redress", "vindication", "vengeance"],
       lexical "הַוָּה" "hawwâ"
          "Feminine plural noun in construct (kissēʾ hawwôt) in Psalm 94:20, naming a \
           throne of destruction or ruin."
          ["destruction", "ruin", "corrupt malice"],
       lexical "חֹק" "ḥōq"
          "Masculine singular noun after poetic ʿălê (yōṣēr ʿāmāl ʿălê-ḥōq) in Psalm 94:20, \
           describing trouble or mischief shaped by means of a statute."
          ["statute", "enacted decree", "law"]]
      [mtWitness "Psalm 94:1, 20"
          "Accuses arrogant rulers of crushing YHWH's people and killing widow, resident \
           alien, and orphan (94:5-6) while asserting YHWH does not see (94:7), and asks \
           whether a throne of ruin that fashions mischief by statute can be allied with \
           God (94:20)."
          "The wording is stable; readers examine both the charge against abusive statutes \
           in 94:20 and the opening appeal to ʾēl-nəqāmôt in 94:1.",
       witness "4QPs^b (4Q84) and LXX, Psalm 93:1, 20"
          "Qumran scroll 4QPs^b attests portions of Psalm 94 matching MT; LXX translates \
           yōṣēr ʿāmāl ʿălê-ḥōq as ho plassōn kopon epi prostagmati (framing trouble upon \
           an ordinance)."
          "Qumran, MT, and LXX agree on the phrasing about trouble framed by decree."]
      "Communal lament and judicial appeal"
      "A speaker addresses YHWH as Judge of the earth (Psalm 94:2) and rebukes arrogant \
       wrongdoers (94:8) who kill widows, resident aliens, and orphans and pass harmful \
       decrees.",

    anchor "SRC.SE3.PS.103.8-18" "Psalm" "103:8-18"
      "Compassion for mortal dust and steadfast love for covenant keepers" .hebrew
      "רַחוּם וְחַנּוּן יְהוָה אֶרֶךְ אַפַּיִם וְרַב־חָסֶד ... כִּי־הוּא יָדַע יִצְרֵנוּ זָכוּר כִּי־עָפָר אֲנָחְנוּ"
      "raḥûm wəḥannûn YHWH ʾerek ʾappayim wərab-ḥāsed ... kî-hûʾ yādaʿ yiṣrēnû zākûr kî-ʿāpār ʾănāḥnû"
      [lexical "רָחַם" "rāḥam"
          "Piel infinitive and perfect in Psalm 103:13 (kəraḥēm ʾāb ʿal-bānîm riḥam YHWH), \
           paired with raḥûm in 103:8 to compare YHWH's mercy to a father's compassion for \
           children."
          ["show compassion", "have tender mercy"],
       lexical "יֵצֶר" "yēṣer"
          "Masculine singular noun with first plural suffix (yiṣrēnû) in Psalm 103:14, \
           naming the molded form or frame of human beings."
          ["frame", "molded constitution", "creaturely makeup"],
       lexical "עָפָר" "ʿāpār"
          "Masculine singular noun in Psalm 103:14 (compare Genesis 2:7 and 3:19), paired \
           with grass and wildflowers in 103:15-16 to describe human brevity."
          ["dust", "mortal clay", "earth"]]
      [mtWitness "Psalm 103:8, 14"
          "Quotes the formula of Exodus 34:6 (merciful and gracious, slow to anger, abundant \
           in steadfast love), states that YHWH does not deal with us according to our sins \
           (103:10) because he knows our frame and remembers we are dust (103:14), and \
           repeatedly specifies those who fear him and keep his covenant (103:11, 13, 17-18)."
          "The Hebrew wording is stable; the relation between mortal dust (103:14) and the \
           qualifying phrases in 103:17-18 is a central question.",
       witness "4QPs^b (4Q84) and LXX, Psalm 102:8, 14"
          "4QPs^b preserves lines of Psalm 103 agreeing with MT; LXX translates yiṣrēnû as \
           to plasma hēmōn (our molded frame)."
          "Early Hebrew and Greek witnesses agree closely."]
      "Hymn of thanksgiving and praise"
      "The speaker first addresses his own soul (Psalm 103:1-2), recounts YHWH's \
       forgiveness and mercy toward Israel and those who revere him, and calls on angels \
       and all creation to bless YHWH (103:20-22).",

    anchor "SRC.SE3.PS.109.6-15" "Psalm" "109:6-15"
      "Curses against an accuser and his household" .hebrew
      "הַפְקֵד עָלָיו רָשָׁע וְשָׂטָן יַעֲמֹד עַל־יְמִינוֹ ... פְּקֻדָּתוֹ יִקַּח אַחֵר יִהְיוּ־בָנָיו יְתוֹמִים וְאִשְׁתּוֹ אַלְמָנָה"
      "hapqēd ʿālāyw rāšāʿ wəśāṭān yaʿămōd ʿal-yəmînô ... pəquddātô yiqqaḥ ʾaḥēr yihyû-bānāyw yətômîm wəʾištô ʾalmānâ"
      [lexical "שָׂטָן" "śāṭān"
          "Anarthrous masculine singular noun (wəśāṭān) in Psalm 109:6, naming a hostile \
           accuser standing at the defendant's right hand in court."
          ["accuser", "prosecutor", "adversary"],
       lexical "פְּקֻדָּה" "pəquddâ"
          "Feminine singular noun with third singular suffix (pəquddātô) in Psalm 109:8, \
           denoting an office, oversight, or charge taken by another."
          ["office", "oversight", "charge"],
       lexical "קְלָלָה" "qəlālâ"
          "Feminine singular noun in Psalm 109:17-18, describing the cursing that the target \
           loved and wore like a garment."
          ["curse", "malediction", "imprecation"]]
      [mtWitness "Psalm 109:6, 8-9"
          "Switches from plural adversaries in 109:2-5 to singular curses in 109:6-19, \
           asking that the target's children become orphans and beggars (109:9-12), before \
           returning to plural accusers in 109:20."
          "Because Hebrew lacks quotation marks, the pronoun shift leaves open whether \
           109:6-19 quotes the accusers' curses or expresses the psalmist's own curse.",
       witness "LXX, Psalm 108:6, 8-9"
          "Translates wəśāṭān as kai diabolos and pəquddātô as tēn episkopēn autou (his \
           office of oversight), wording cited in Acts 1:20."
          "Preserves the curses of MT in full without mitigation."]
      "Individual lament with imprecations"
      "A poor and needy speaker (Psalm 109:22) prays to God against lying accusers, \
       including an extended block of singular curses in verses 6-19.",

    anchor "SRC.SE3.PS.115.1-8" "Psalm" "115:1-8"
      "Lifeless idols and their makers becoming like them" .hebrew
      "עֲצַבֵּיהֶם כֶּסֶף וְזָהָב מַעֲשֵׂה יְדֵי אָדָם ... כְּמוֹהֶם יִהְיוּ עֹשֵׂיהֶם כֹּל אֲשֶׁר־בֹּטֵחַ בָּהֶם"
      "ʿăṣabbêhem kesep wəzāhāb maʿăśēh yədê ʾādām ... kəmôhem yihyû ʿōśêhem kōl ʾăšer-bōṭēaḥ bāhem"
      [lexical "עָצָב" "ʿāṣāb"
          "Masculine plural noun with third plural suffix (ʿăṣabbêhem) in Psalm 115:4, \
           naming silver and gold images made by human hands."
          ["idol", "manufactured image"],
       lexical "בָּטַח" "bāṭaḥ"
          "Qal active participle, masculine singular (bōṭēaḥ) in Psalm 115:8, identifying \
           everyone who trusts in the images alongside those who make them."
          ["trust", "rely upon", "place confidence in"],
       lexical "כָּבוֹד" "kābôd"
          "Masculine singular noun in Psalm 115:1, withheld from the speakers (not to us) \
           and ascribed to YHWH's name for his steadfast love and faithfulness."
          ["glory", "honor", "weight"]]
      [mtWitness "Psalm 115:4, 8"
          "Contrasts YHWH in heaven with silver and gold images whose mouths, eyes, ears, \
           noses, hands, and feet cannot function (115:5-7), and concludes kəmôhem yihyû \
           ʿōśêhem (their makers will be / may they be like them, 115:8)."
          "The prefix verb yihyû in 115:8 can be construed either as an indicative \
           statement or as a jussive wish.",
       witness "LXX, Psalm 113:12, 16"
          "Joins Hebrew Psalms 114 and 115 into a single psalm (LXX Psalm 113) and renders \
           yihyû with the optative homoioi autois genointo (may those who make them become \
           like them)."
          "Greek witness chooses the optative (wish) reading of yihyû in 115:8."]
      "Liturgical hymn and idol polemic"
      "The congregation addresses YHWH in response to the nations' taunt (where is their \
       God?, Psalm 115:2), contrasting the living God with manufactured images.",

    anchor "SRC.SE3.PS.119.97-105" "Psalm" "119:97-105"
      "Love for Torah, practiced insight, and a lamp to the feet" .hebrew
      "מָה־אָהַבְתִּי תוֹרָתֶךָ כָּל־הַיּוֹם הִיא שִׂיחָתִי ... נֵר־לְרַגְלִי דְבָרֶךָ וְאוֹר לִנְתִיבָתִי"
      "mâ-ʾāhabtî tôrātekā kol-hayyôm hîʾ śîḥātî ... nēr-ləraglî dəbārekā wəʾôr lintîbātî"
      [lexical "תּוֹרָה" "tôrâ"
          "Feminine singular noun with second singular suffix (tôrātekā) in Psalm 119:97, \
           the object of the speaker's exclamation how I love your instruction."
          ["instruction", "teaching", "Torah"],
       lexical "שִׂיחָה" "śîḥâ"
          "Feminine singular noun with first singular suffix (śîḥātî) in Psalm 119:97, \
           naming ongoing study or reflection throughout the day."
          ["meditation", "study", "attentive reflection"],
       lexical "נֵר" "nēr"
          "Masculine singular noun opening the nun stanza (Psalm 119:105), comparing YHWH's \
           word to a lamp for the foot and a light for the path."
          ["lamp", "lantern", "guiding light"]]
      [mtWitness "Psalm 119:97, 105"
          "Covers the complete mem stanza (97-104), linking understanding beyond teachers \
           and elders to keeping precepts and hating every false path (119:104), followed \
           by the opening verse of the nun stanza (119:105)."
          "The Hebrew text is stable across the acrostic stanzas.",
       witness "11Q5, columns IX-XI (Psalm 119), and Old Greek Psalm 118:97, 105"
          "Column IX covers 119:59-73 and column X ends at 119:96. Verses 97-104 are entirely lacunose. Verse 105 opens column XI (119:105-120). The Greek has νόμος at 118:97 and λύχνος at 118:105."
          "11Q5 provides a Hebrew witness here only at v. 105."]
      "Alphabetic acrostic Torah poem"
      "An individual speaker addresses YHWH in the second person, declaring love for YHWH's \
       instruction, adherence to its precepts, and reliance on YHWH's word to light his path.",

    anchor "SRC.SE3.PS.137.1-9" "Psalm" "137:1-9"
      "Weeping by Babylon's rivers and the curse against Babylon's infants" .hebrew
      "עַל נַהֲרוֹת בָּבֶל שָׁם יָשַׁבְנוּ גַּם־בָּכִינוּ ... אַשְׁרֵי שֶׁיֹּאחֵז וְנִפֵּץ אֶת־עֹלָלַיִךְ אֶל־הַסָּלַע"
      "ʿal nahărôt bābel šām yāšabnû gam-bākînû ... ʾašrê šeyyōʾḥēz wənippēṣ ʾet-ʿōlālayik ʾel-hassālaʿ"
      [lexical "אַשְׁרֵי" "ʾašrê"
          "Masculine plural construct exclamation repeated in Psalm 137:8-9, pronouncing \
           fortunate the one who repays Babylon and dashes her infants against the rock."
          ["blessed", "happy", "how fortunate"],
       lexical "נָפַץ" "nāpaṣ"
          "Piel perfect, third masculine singular with waw (wənippēṣ) in Psalm 137:9, \
           explicitly denoting the act of smashing or dashing infants against rock."
          ["dash to pieces", "shatter", "smash"],
       lexical "עוֹלָל" "ʿôlāl"
          "Masculine plural noun with second feminine singular suffix addressing Daughter \
           Babylon (ʿōlālayik) in Psalm 137:9, unambiguously meaning infants or young children."
          ["infants", "little ones", "young children"]]
      [mtWitness "Psalm 137:1, 9"
          "Moves from Judean exiles weeping by Babylon's waters under captors' demands for \
           songs (137:1-4) to asking YHWH to remember Edom on the day of Jerusalem (137:7) \
           and pronouncing a beatitude on whoever repays Babylon by dashing her infants \
           against rock (137:8-9)."
          "The literal sense of ʿōlālayik (your infants) and wənippēṣ (dashes to pieces) \
           in verse 9 is explicit in MT.",
       witness "11QPs^a (11Q5) and LXX, Psalm 136:1, 9"
          "11QPs^a (col. XX) attests Psalm 137:1 and 137:9 in agreement with MT; LXX renders \
           ʾašrê as makarios and ʿōlālayik as ta nēpia sou (your infants)."
          "Qumran and LXX confirm that verse 9 stood intact in pre-Christian witnesses \
           without softening."]
      "Communal exilic lament and imprecation"
      "Judean exiles recount their grief in Babylon, swear not to forget Jerusalem, call on \
       YHWH to remember Edom (137:7), and directly address Daughter Babylon (137:8-9).",

    anchor "SRC.SE3.PS.146.3-9" "Psalm" "146:3-9"
      "Do not trust mortal princes; the Creator who upholds the oppressed" .hebrew
      "אַל־תִּבְטְחוּ בִנְדִיבִים בְּבֶן־אָדָם שֶׁאֵין לוֹ תְשׁוּעָה ... עֹשֶׂה מִשְׁפָּט לָעֲשׁוּקִים ... יְהוָה שֹׁמֵר אֶת־גֵּרִים יָתוֹם וְאַלְמָנָה יְעוֹדֵד"
      "ʾal-tibṭəḥû bindîbîm bəben-ʾādām šeʾên lô təšûʿâ ... ʿōśeh mišpāṭ lāʿăšûqîm ... YHWH šōmēr ʾet-gērîm yātôm wəʾalmānâ yəʿôdēd"
      [lexical "נָדִיב" "nādîb"
          "Masculine plural noun/adjective with bə (bindîbîm) in Psalm 146:3, parallel to \
           ben-ʾādām (a mortal human) whose breath departs and whose plans perish (146:4)."
          ["princes", "nobles", "political patrons"],
       lexical "עָשַׁק" "ʿāšaq"
          "Qal passive participle, masculine plural with lə (lāʿăšûqîm) in Psalm 146:7, \
           naming the oppressed for whom YHWH executes justice."
          ["the oppressed", "the exploited", "those wronged"],
       lexical "גֵּר" "gēr"
          "Masculine plural noun (gērîm) in Psalm 146:9, grouped with orphan and widow as \
           those whom YHWH guards and upholds."
          ["resident alien", "stranger", "sojourner"]]
      [mtWitness "Psalm 146:3, 7, 9"
          "Contrasts mortal rulers whose breath returns to the earth (146:3-4) with the \
           Maker of heaven and earth who keeps faith forever, executes justice for the \
           oppressed, feeds the hungry, frees prisoners, opens blind eyes, lifts the bowed \
           down, and guards strangers, orphans, and widows (146:6-9)."
          "The Hebrew wording is stable across verses 3-9.",
       witness "11QPs^a (11Q5) and LXX, Psalm 145:3, 7, 9"
          "11QPs^a (col. II) preserves Psalm 146:9-10 with an additional poetic line on \
           YHWH's majesty through his works; LXX retains the same catalog of acts echoed \
           in Luke 4:18 and 7:22."
          "Qumran, MT, and LXX agree closely on the list of YHWH's acts in 146:7-9."]
      "Hallel praise psalm"
      "Opening the Psalter's final five Hallelujah psalms, the speaker warns hearers not to \
       place trust in mortal princes and praises YHWH as Creator and helper of the weak.",

    -- =========================================================================
    -- III. Proverbs (11 anchors)
    -- =========================================================================
    anchor "SRC.SE3.PROV.3.5-12" "Proverbs" "3:5-12"
      "Trusting YHWH beyond one's own insight and accepting reproof" .hebrew
      "בְּטַח אֶל־יְהוָה בְּכָל־לִבֶּךָ וְאֶל־בִּינָתְךָ אַל־תִּשָּׁעֵן ... כִּי אֶת אֲשֶׁר יֶאֱהַב יְהוָה יוֹכִיחַ וּכְאָב אֶת־בֵּן יִרְצֶה"
      "bəṭaḥ ʾel-YHWH bəkol-libbekā wəʾel-bînātəkā ʾal-tiššāʿēn ... kî ʾet ʾăšer yeʾĕhab YHWH yôkîaḥ ûkəʾāb ʾet-bēn yirṣeh"
      [lexical "שָׁעַן" "šāʿan"
          "Niphal imperfect, second masculine singular with negative ʾal (ʾal-tiššāʿēn) in \
           Proverbs 3:5, forbidding leaning on one's own understanding."
          ["lean upon", "rely exclusively on", "prop oneself on"],
       lexical "מוּסָר" "mûsār"
          "Masculine singular construct noun in Proverbs 3:11 (mûsar YHWH), paired with \
           tôkaḥtô (his reproof) as something not to despise."
          ["discipline", "reproof", "corrective instruction"],
       lexical "יָכַח" "yākaḥ"
          "Hiphil imperfect, third masculine singular (yôkîaḥ) in Proverbs 3:12, stating \
           that YHWH reproves the one he loves."
          ["reprove", "correct", "reason with"]]
      [mtWitness "Proverbs 3:5, 12"
          "Commands trusting YHWH with all one's heart rather than being wise in one's own \
           eyes (3:5-7), just before praising the person who finds wisdom and understanding \
           (bînâ, 3:13). Proverbs 3:12b vocalizes the consonants wkʾb as ûkəʾāb (and as a \
           father delights in a son)."
          "The consonants wkʾb in 3:12b are vocalized differently in MT and the Vorlage \
           reflected in LXX.",
       witness "LXX, Proverbs 3:5, 12"
          "Reads the consonants wkʾb in Proverbs 3:12b as the Hiphil verb yakʾîb (causes \
           pain / scourges, Greek mastigoi), the wording cited in Hebrews 12:6."
          "Attests an early vocalization alternative behind the New Testament quotation."]
      "Parental wisdom instruction"
      "A teacher addresses a son (Proverbs 3:1, 11), urging trust in YHWH over \
       self-reliance, honoring YHWH with produce, and not despising YHWH's reproof.",

    anchor "SRC.SE3.PROV.6.16-19" "Proverbs" "6:16-19"
      "Seven things YHWH hates: pride, lying, innocent blood, and sowing discord" .hebrew
      "שֶׁשׁ־הֵנָּה שָׂנֵא יְהוָה וְשֶׁבַע תּוֹעֲבַת נַפְשׁוֹ עֵינַיִם רָמוֹת לְשׁוֹן שָׁקֶר וְיָדַיִם שֹׁפְכוֹת דָּם־נָקִי ... וּמְשַׁלֵּחַ מְדָנִים בֵּין אַחִים"
      "šeš-hēnnâ śānēʾ YHWH wəšebaʿ tôʿăbat napšô ʿênayim rāmôt ləšôn šāqer wəyādayim šōpəkôt dām-nāqî ... ûməšallēaḥ mədānîm bên ʾaḥîm"
      [lexical "תּוֹעֵבָה" "tôʿēbâ"
          "Qere feminine singular construct (tôʿăbat) / Ketiv plural (tôʿăbôt) in Proverbs \
           6:16, naming acts detestable to YHWH."
          ["abomination", "repugnant offense", "detestable act"],
       lexical "שֶׁקֶר" "šeqer"
          "Masculine singular noun in pausal form (šāqer), appearing twice in the list \
           (lying tongue in 6:17; false witness in 6:19)."
          ["falsehood", "lie", "perjury"],
       lexical "מָדוֹן" "mādôn"
          "Masculine plural noun (mədānîm) in Proverbs 6:19, naming the seventh item: \
           sending forth quarrels or strife among brothers."
          ["discord", "strife", "communal division"]]
      [mtWitness "Proverbs 6:16-19"
          "Uses a six-and-seven numerical proverb moving across body parts (eyes, tongue, \
           hands, heart, feet) and ending with a false witness and one who sows discord \
           among brothers. Preserves Ketiv plural tôʿăbôt and Qere singular tôʿăbat in 6:16."
          "The seven items are stable in MT; verse 16 records a singular/plural Ketiv/Qere.",
       witness "LXX, Proverbs 6:16-19"
          "Preserves all seven items closely, translating mədānîm as kriseis (quarrels or \
           disputes) among brothers."
          "Hebrew and Greek witnesses agree closely."]
      "Numerical wisdom saying"
      "A wisdom teacher lists seven patterns of arrogance, deceit, violence, and strife \
       as things YHWH hates.",

    anchor "SRC.SE3.PROV.11.1" "Proverbs" "11:1"
      "Deceptive scales as abomination and a full stone weight as delight" .hebrew
      "מֹאזְנֵי מִרְמָה תּוֹעֲבַת יְהוָה וְאֶבֶן שְׁלֵמָה רְצוֹנוֹ"
      "mōʾzənê mirmâ tôʿăbat YHWH wəʾeben šəlēmâ rəṣônô"
      [lexical "מִרְמָה" "mirmâ"
          "Feminine singular noun modifying dual construct mōʾzənê (scales of deceit), \
           naming rigged commercial scales."
          ["deceit", "fraud", "rigged measurement"],
       lexical "אֶבֶן" "ʾeben"
          "Feminine singular noun modified by šəlēmâ (full/whole), naming an accurate \
           stone weight used on balance pans (compare Deuteronomy 25:13-15)."
          ["stone weight", "standard measure"],
       lexical "רָצוֹן" "rāṣôn"
          "Masculine singular noun with third singular suffix (rəṣônô), vocabulary also used \
           for acceptable temple offerings, here applied to an accurate weight."
          ["delight", "divine favor", "acceptance"]]
      [mtWitness "Proverbs 11:1"
          "Opens the central Solomonic collection (Proverbs 10-15) by applying tôʿēbâ \
           (abomination) and rāṣôn (delight) to commercial balances and stone weights \
           (compare Proverbs 16:11; 20:10, 23)."
          "The Hebrew wording is concise and stable.",
       witness "LXX, Proverbs 11:1"
          "Translates mōʾzənê mirmâ as zygos dolios (a deceitful balance) and ʾeben šəlēmâ \
           as stathmion dikaion (a just weight), acceptable to God."
          "Hebrew and Greek witnesses agree closely."]
      "Antithetic proverb"
      "A standalone proverb addressed to buyers, sellers, and market participants, setting \
       honest weights alongside YHWH's favor and rigged scales alongside abomination.",

    anchor "SRC.SE3.PROV.12.10" "Proverbs" "12:10"
      "The righteous person knows the life-needs of his animal" .hebrew
      "יוֹדֵעַ צַדִּיק נֶפֶשׁ בְּהֶמְתּוֹ וְרַחֲמֵי רְשָׁעִים אַכְזָרִי"
      "yôdēaʿ ṣaddîq nepeš bəhemtô wəraḥămê rəšāʿîm ʾakzārî"
      [lexical "נֶפֶשׁ" "nepeš"
          "Feminine singular noun in construct (nepeš bəhemtô), naming the bodily life, \
           appetite, and needs of a domestic animal."
          ["life", "appetite", "creaturely need", "soul"],
       lexical "בְּהֵמָה" "bəhēmâ"
          "Feminine singular noun with third singular suffix (bəhemtô), denoting working \
           livestock owned by the household."
          ["animal", "beast", "livestock"],
       lexical "אַכְזָרִי" "ʾakzārî"
          "Masculine singular adjective in the second clause, predicating cruelty even of \
           the compassion (raḥămê) of the wicked."
          ["cruel", "merciless", "harsh"]]
      [mtWitness "Proverbs 12:10"
          "Contrasts the righteous person who knows (yôdēaʿ) the nepeš of his livestock \
           (compare Exodus 23:5, 12; Deuteronomy 25:4) with the wicked whose mercies are cruel."
          "The Hebrew contrast is concise and stable.",
       witness "LXX, Proverbs 12:10"
          "Renders yôdēaʿ with oiktirei (has compassion on the lives of his beasts) and \
           raḥămê with ta splanchna (the inward mercies of the ungodly are merciless)."
          "Greek witness makes the caring sense of yôdēaʿ explicit."]
      "Antithetic proverb"
      "A general proverb contrasting how righteous and wicked household owners treat the \
       animals under their care.",

    anchor "SRC.SE3.PROV.13.24" "Proverbs" "13:24"
      "Withholding the rod and seeking discipline early" .hebrew
      "חוֹשֵׂךְ שִׁבְטוֹ שׂוֹנֵא בְנוֹ וְאֹהֲבוֹ שִׁחֲרוֹ מוּסָר"
      "ḥôśēk šibṭô śônēʾ bənô wəʾōhăbô šiḥărô mûsār"
      [lexical "שֵׁבֶט" "šēbeṭ"
          "Masculine singular noun with third singular suffix (šibṭô), denoting a rod, \
           staff, or instrument of physical correction."
          ["rod", "staff", "symbol of corrective authority"],
       lexical "שָׁחַר" "šāḥar"
          "Piel perfect, third masculine singular with third singular suffix (šiḥărô), \
           meaning to seek diligently or act promptly toward."
          ["seek diligently", "act promptly", "care earnestly for"],
       lexical "מוּסָר" "mûsār"
          "Masculine singular noun standing parallel to šibṭô in the second clause, naming \
           discipline, training, or verbal correction."
          ["discipline", "instruction", "moral training"]]
      [mtWitness "Proverbs 13:24"
          "Contrasts one who withholds his rod (hates his son) with one who loves him and \
           seeks discipline for him early. Comparable rod sayings occur in Proverbs 22:15, \
           23:13-14, and 29:15 alongside the book's predominant use of verbal instruction."
          "The Hebrew wording is stable; readers differ over whether šibṭô prescribes \
           corporal punishment literally or stands by metonymy for parental discipline.",
       witness "LXX, Proverbs 13:24"
          "Translates šibṭô as tēs baktērias autou (his staff/rod) and šiḥărô mûsār as \
           epimelōs paideuei (diligently instructs/disciplines)."
          "Greek witness preserves the pairing of rod and diligent training."]
      "Antithetic proverb"
      "A proverb addressed to Israelite parents concerning child rearing, pairing the rod \
       in the first line with diligent discipline in the second.",

    anchor "SRC.SE3.PROV.17.15" "Proverbs" "17:15"
      "Acquitting the guilty and condemning the innocent" .hebrew
      "מַצְדִּיק רָשָׁע וּמַרְשִׁיעַ צַדִּיק תּוֹעֲבַת יְהוָה גַּם־שְׁנֵיהֶם"
      "maṣdîq rāšāʿ ûmaršîaʿ ṣaddîq tôʿăbat YHWH gam-šənêhem"
      [lexical "צָדַק" "ṣādaq"
          "Hiphil participle, masculine singular (maṣdîq), a courtroom verb meaning to \
           declare someone in the right or acquit."
          ["acquit", "declare righteous", "vindicate in court"],
       lexical "רָשַׁע" "rāšaʿ"
          "Hiphil participle, masculine singular (maršîaʿ), the counterpart courtroom verb \
           meaning to declare guilty or condemn."
          ["condemn", "declare guilty", "convict"],
       lexical "תּוֹעֵבָה" "tôʿēbâ"
          "Feminine singular construct (tôʿăbat YHWH) followed by gam-šənêhem (both of \
           them alike), applying the same judgment to both false verdicts."
          ["abomination", "judicial outrage"]]
      [mtWitness "Proverbs 17:15"
          "Places false acquittal and false conviction under the same verdict: both alike \
           are an abomination to YHWH (compare Exodus 23:7; Deuteronomy 25:1)."
          "The courtroom Hiphil participles and the closing gam-šənêhem are unambiguous \
           in MT.",
       witness "LXX, Proverbs 17:15"
          "Translates symmetrically hos dikaion krinei ton adikon, adikon de ton dikaion \
           (whoever judges the unjust just, and the just unjust, is unclean and abominable)."
          "Greek witness matches the courtroom sense of both Hebrew participles."]
      "Forensic proverb"
      "A proverb directed at judges, elders, and witnesses deciding legal cases, treating \
       wrongful acquittal and wrongful condemnation as equally abhorrent to YHWH.",

    anchor "SRC.SE3.PROV.18.13,17" "Proverbs" "18:13, 17"
      "Listening before answering and cross-examining the first speaker" .hebrew
      "מֵשִׁיב דָּבָר בְּטֶרֶם יִשְׁמָע אִוֶּלֶת הִיא־לוֹ וּכְלִמָּה ... צַדִּיק הָרִאשׁוֹן בְּרִיבוֹ וּבָא־רֵעֵהוּ וַחֲקָרוֹ"
      "mēšîb dābār bəṭerem yišmāʿ ʾiwwelet hîʾ-lô ûkəlimmâ ... ṣaddîq hāriʾšôn bərîbô ûbāʾ-rēʿēhû waḥăqārô"
      [lexical "שָׁמַע" "šāmaʿ"
          "Qal imperfect, third masculine singular pausal (yišmāʿ) in Proverbs 18:13, \
           stating that answering a word before hearing is folly and shame."
          ["listen", "hear out", "attend to evidence"],
       lexical "רִיב" "rîb"
          "Masculine singular noun with third singular suffix (bərîbô) in Proverbs 18:17, \
           placing the saying in a legal dispute or contested case."
          ["lawsuit", "dispute", "pleaded case"],
       lexical "חָקַר" "ḥāqar"
          "Qal perfect, third masculine singular with waw and suffix (waḥăqārô) in Proverbs \
           18:17, describing the second party arriving to question or examine the first speaker."
          ["cross-examine", "probe thoroughly", "investigate"]]
      [mtWitness "Proverbs 18:13, 17"
          "Verse 13 calls answering before listening folly and shame; verse 17 states that \
           the first to plead his case appears right until his opponent comes and examines \
           him (Ketiv yābōʾ / Qere ûbāʾ)."
          "Both sayings use plain courtroom and conversation terms; 18:17 preserves a minor \
           Ketiv/Qere on the verb come.",
       witness "LXX, Proverbs 18:13, 17"
          "Agrees closely with MT in 18:13 but diverges in 18:17 (a righteous person \
           accuses himself at the start of speech; when the opponent strikes, he is proved)."
          "Shows an early Greek divergence from MT in 18:17."]
      "Paired proverbs on listening and legal dispute"
      "Two proverbs in the Solomonic collection addressing listeners, counselors, and \
       judges who hear disputes.",

    anchor "SRC.SE3.PROV.22.22-23" "Proverbs" "22:22-23"
      "Do not rob the poor or crush the afflicted in the gate" .hebrew
      "אַל־תִּגְזָל־דָּל כִּי דַל־הוּא וְאַל־תְּדַכֵּא עָנִי בַשָּׁעַר כִּי־יְהוָה יָרִיב רִיבָם"
      "ʾal-tigzol-dāl kî dal-hûʾ wəʾal-tədakkēʾ ʿānî baššāʿar kî-YHWH yārîb rîbām"
      [lexical "דַּל" "dal"
          "Masculine singular adjective repeated twice in Proverbs 22:22 (do not rob the \
           poor because he is poor), naming vulnerability itself as the reason for the \
           prohibition."
          ["poor", "weak", "socially vulnerable"],
       lexical "שַׁעַר" "šaʿar"
          "Masculine singular noun in pausal form (baššāʿar), naming the city gate where \
           elders heard legal disputes over property and debt."
          ["city gate", "local court", "public tribunal"],
       lexical "רִיב" "rîb"
          "Qal imperfect plus cognate accusative (yārîb rîbām) in Proverbs 22:23, stating \
           that YHWH himself will plead the legal case of the poor."
          ["plead a legal case", "litigate", "champion"]]
      [mtWitness "Proverbs 22:22-23"
          "Opens the thirty sayings of the wise (Proverbs 22:17-24:22, often compared with \
           the Egyptian Instruction of Amenemope), forbidding robbing the poor or crushing \
           the afflicted in the gate because YHWH will plead their case and despoil the \
           life of those who despoil them."
          "The legal setting at the gate and YHWH's role as advocate are explicit in MT.",
       witness "LXX, Proverbs 22:22-23"
          "Translates baššāʿar as en pylais (in the gates) and keeps the statement that the \
           Lord will judge their case."
          "Hebrew and Greek witnesses agree closely."]
      "Wisdom admonition (Words of the Wise)"
      "Addressed to second-person listeners in a position to take advantage of poor \
       defendants in the local gate court.",

    anchor "SRC.SE3.PROV.24.11-12" "Proverbs" "24:11-12"
      "Rescuing those taken to death and the plea of not knowing" .hebrew
      "הַצֵּל לְקֻחִים לַמָּוֶת וּמָטִים לַהֶרֶג אִם־תַּחְשׂוֹךְ כִּי־תֹאמַר הֵן לֹא־יָדַעְנוּ זֶה הֲלֹא־תֹכֵן לִבּוֹת הוּא־יָבִין"
      "haṣṣēl ləquḥîm lammāwet ûmāṭîm lahereg ʾim-taḥśôk kî-tōʾmar hēn lōʾ-yādaʿnû zeh hălōʾ-tōkēn libbôt hûʾ-yābîn"
      [lexical "נָצַל" "nāṣal"
          "Hiphil imperative, masculine singular (haṣṣēl) opening Proverbs 24:11 with a \
           direct command to rescue those being taken to death."
          ["rescue", "snatch away", "deliver"],
       lexical "מוּט" "mûṭ"
          "Qal active participle, masculine plural (māṭîm) in Proverbs 24:11, describing \
           people stumbling or staggering toward slaughter."
          ["stagger", "totter", "stumble toward ruin"],
       lexical "תָּכַן" "tākan"
          "Qal active participle, masculine singular (tōkēn libbôt) in Proverbs 24:12, \
           naming the one who weighs hearts and knows whether the excuse of ignorance is true."
          ["weigh", "measure", "assess motives"]]
      [mtWitness "Proverbs 24:11-12"
          "Commands rescuing those taken to death and holding back those stumbling to \
           slaughter, then answers the excuse we did not know this by pointing to the one \
           who weighs hearts and repays each person according to his deeds."
          "The conditional clause ʾim-taḥśôk in 24:11b is compressed, with clear imperative \
           force in context.",
       witness "LXX, Proverbs 24:11-12"
          "Renders ʾim-taḥśôk directly as an imperative mē pheisēi (do not spare effort to \
           redeem those being led away to death)."
          "Clarifies the imperative sense of the Hebrew elliptic clause."]
      "Wisdom admonition"
      "Addressed in the second person singular to a hearer who might hold back from \
       intervening for people led to death and later plead ignorance.",

    anchor "SRC.SE3.PROV.25.21-22" "Proverbs" "25:21-22"
      "Feeding a hungry enemy and heaping coals on his head" .hebrew
      "אִם־רָעֵב שֹׂנַאֲךָ הַאֲכִלֵהוּ לָחֶם וְאִם־צָמֵא הַשְׁקֵהוּ מָיִם כִּי גֶחָלִים אַתָּה חֹתֶה עַל־רֹאשׁוֹ וַיהוָה יְשַׁלֶּם־לָךְ"
      "ʾim-rāʿēb śōnaʾăkā haʾăkilēhû lāḥem wəʾim-ṣāmēʾ hašqēhû māyim kî geḥālîm ʾattâ ḥōteh ʿal-rōʾšô waYHWH yəšallem-lāk"
      [lexical "שָׂנֵא" "śānēʾ"
          "Qal active participle, masculine singular with second singular suffix \
           (śōnaʾăkā) in Proverbs 25:21, naming one who hates you."
          ["enemy", "one who hates you", "foe"],
       lexical "גֶּחָל" "geḥal"
          "Masculine plural noun (geḥālîm) governed by ḥōteh (scooping/heaping) in Proverbs \
           25:22, an idiom whose exact sense (remorse vs judgment) is debated."
          ["burning coals", "live embers"],
       lexical "שָׁלַם" "šālam"
          "Piel imperfect, third masculine singular (yəšallem-lāk) in Proverbs 25:22, \
           stating that YHWH will reward or repay the one who feeds the enemy."
          ["recompense", "reward", "make whole"]]
      [mtWitness "Proverbs 25:21-22"
          "Part of the Solomonic collection copied by Hezekiah's scribes (Proverbs 25:1). \
           Commands giving bread and water to a hungry or thirsty enemy, adding that you \
           will heap burning coals on his head and YHWH will repay you."
          "The command to feed and give drink is direct; the meaning of the burning coals \
           clause is disputed among readers.",
       witness "LXX, Proverbs 25:21-22"
          "Translates bread, water, and coals of fire closely (anthrakas pyros); Paul \
           quotes the Greek wording nearly verbatim in Romans 12:20."
          "Hebrew and Greek witnesses closely agree."]
      "Conditional wisdom admonition"
      "Addressed in the second person singular to a hearer facing a personal enemy in need \
       of food and water.",

    anchor "SRC.SE3.PROV.30.7-9" "Proverbs" "30:7-9"
      "Agur's prayer for neither poverty nor riches" .hebrew
      "רֵאשׁ וָעֹשֶׁר אַל־תִּתֶּן־לִי הַטְרִיפֵנִי לֶחֶם חֻקִּי פֶּן אֶשְׂבַּע וְכִחַשְׁתִּי וְאָמַרְתִּי מִי יְהוָה וּפֶן־אִוָּרֵשׁ וְגָנַבְתִּי"
      "rēʾš wāʿōšer ʾal-titten-lî haṭrîpēnî leḥem ḥuqqî pen ʾeśbaʿ wəkiḥaštî wəʾāmartî mî YHWH ûpen-ʾiwwārēš wəgānabtî"
      [lexical "רֵאשׁ" "rēʾš"
          "Masculine singular noun paired with ʿōšer (wealth) in Proverbs 30:8, naming \
           poverty alongside riches as a condition the speaker asks to avoid."
          ["poverty", "destitution", "want"],
       lexical "חֹק" "ḥōq"
          "Masculine singular noun with first singular suffix in leḥem ḥuqqî (bread of my \
           allotted portion), asking for an appropriate daily share."
          ["allotted portion", "daily measure", "sufficiency"],
       lexical "כָּחַשׁ" "kāḥaš"
          "Piel perfect, first common singular with waw (wəkiḥaštî) in Proverbs 30:9, \
           naming the danger of denying YHWH when full."
          ["deny", "disown", "renounce"]]
      [mtWitness "Proverbs 30:8-9"
          "The only direct prayer in Proverbs, attributed to Agur son of Jakeh (30:1). Asks \
           God for two things before death: keep falsehood and lying far from me, and give \
           me neither poverty nor riches, lest fullness lead to denying YHWH or poverty \
           lead to stealing and profaning God's name."
          "The Hebrew wording is stable across verses 7-9.",
       witness "LXX, Proverbs 30:8-9 (LXX 24:30-31)"
          "Placed in LXX Proverbs 24 in the Greek arrangement of the later collections; \
           renders leḥem ḥuqqî as ta deonta kai ta autarkē (what is needed and sufficient)."
          "Greek witness agrees on daily sufficiency while reordering the later collections."]
      "Wisdom prayer"
      "Agur son of Jakeh addresses God directly before he dies, asking for truthfulness \
       and allotted daily bread rather than either riches or destitution.",

    -- =========================================================================
    -- IV. Ecclesiastes (6 anchors)
    -- =========================================================================
    anchor "SRC.SE3.ECCL.4.1-3" "Ecclesiastes" "4:1-3"
      "Tears of the oppressed with no comforter and calling the unborn better off" .hebrew
      "וְהִנֵּה דִּמְעַת הָעֲשֻׁקִים וְאֵין לָהֶם מְנַחֵם וּמִיַּד עֹשְׁקֵיהֶם כֹּחַ ... וְטוֹב מִשְּׁנֵיהֶם אֵת אֲשֶׁר־עֲדֶן לֹא הָיָה"
      "wəhinnēh dimʿat hāʿăšuqîm wəʾên lāhem mənaḥēm ûmiyyad ʿōšəqêhem kōaḥ ... wəṭôb miššənêhem ʾēt ʾăšer-ʿăden lōʾ hāyâ"
      [lexical "עָשַׁק" "ʿāšaq"
          "Appears twice in Ecclesiastes 4:1, pairing passive victims (hāʿăšuqîm, the \
           oppressed) with active agents (ʿōšəqêhem, their oppressors)."
          ["oppress", "exploit", "extort"],
       lexical "נָחַם" "nāḥam"
          "Piel participle, masculine singular (mənaḥēm), repeated twice after wəʾên lāhem \
           (and they have no comforter) in Ecclesiastes 4:1."
          ["comforter", "consoler", "reliever"],
       lexical "כֹּחַ" "kōaḥ"
          "Masculine singular noun in Ecclesiastes 4:1 (ûmiyyad ʿōšəqêhem kōaḥ), stating \
           that power is on the side of the oppressors."
          ["power", "force", "coercive strength"]]
      [mtWitness "Ecclesiastes 4:1, 3"
          "Qoheleth reports seeing all the oppressions done under the sun, states twice \
           that the oppressed have no comforter while power lies in their oppressors' hand, \
           and declares the dead and the not-yet-born better off than the living (4:2-3)."
          "The Hebrew text preserves this harsh verdict alongside Qoheleth's later praise \
           of life in Ecclesiastes 9:4, 7-10.",
       witness "LXX, Ecclesiastes 4:1, 3"
          "Mirrors the Hebrew word order and doubled clause (kai ouk estin autois \
           parakalōn) in the literal translation style typical of Greek Ecclesiastes."
          "Hebrew and Greek witnesses agree closely."]
      "First-person wisdom observation"
      "Qoheleth reports what he saw under the sun: weeping victims with no comforter, \
       oppressors holding power, and his resulting judgment that those who have never \
       lived are better off.",

    anchor "SRC.SE3.ECCL.5.1-7" "Ecclesiastes" "5:1-7"
      "Guarded speech at the house of God and paying vows" .hebrew
      "כִּי הָאֱלֹהִים בַּשָּׁמַיִם וְאַתָּה עַל־הָאָרֶץ עַל־כֵּן יִהְיוּ דְבָרֶיךָ מְעַטִּים ... כַּאֲשֶׁר תִּדֹּר נֶדֶר לֵאלֹהִים אַל־תְּאַחֵר לְשַׁלְּמוֹ"
      "kî hāʾĕlōhîm baššāmayim wəʾattâ ʿal-hāʾāreṣ ʿal-kēn yihyû dəbāreykā məʿaṭṭîm ... kaʾăšer tiddōr neder lēʾlōhîm ʾal-təʾaḥēr ləšalləmô"
      [lexical "שָׁמַע" "šāmaʿ"
          "Qal infinitive construct (lišmōaʿ) in MT Ecclesiastes 4:17 (English 5:1), \
           stating that drawing near to listen is better than offering the sacrifice of fools."
          ["listen", "attend", "obey"],
       lexical "נֶדֶר" "neder"
          "Masculine singular noun governed by the cognate verb tiddōr in MT Ecclesiastes \
           5:3 (English 5:4), naming a voluntary vow to God."
          ["vow", "solemn pledge", "binding promise"],
       lexical "שָׁלַם" "šālam"
          "Piel infinitive construct with third singular suffix (ləšalləmô) in MT \
           Ecclesiastes 5:3, forbidding delay in paying a vow (compare Deuteronomy 23:21-23)."
          ["fulfill", "pay in full", "complete"]]
      [mtWitness "Ecclesiastes 4:17-5:6"
          "English Ecclesiastes 5:1-7 corresponds to MT Ecclesiastes 4:17-5:6. MT 4:17 \
           preserves Ketiv plural ragleykā / Qere singular ragləkā (guard your foot). \
           Grounds having few words in God being in heaven and the hearer on earth, and \
           warns against telling the messenger a vow was a slip (šəgāgâ, MT 5:5)."
          "Aside from the singular/plural Ketiv/Qere in MT 4:17, the Hebrew wording is \
           stable.",
       witness "LXX, Ecclesiastes 4:17-5:6"
          "Follows the Hebrew syntax closely, keeping the spatial contrast (God is in \
           heaven and you are upon earth) as the reason for few words."
          "Hebrew and Greek witnesses agree closely."]
      "Wisdom admonition on sanctuary conduct"
      "Qoheleth addresses a listener going to the house of God, urging careful listening, \
       few words, and prompt payment of any vow made.",

    anchor "SRC.SE3.ECCL.5.8-12" "Ecclesiastes" "5:8-12"
      "Oppression in the province under layered officials and the laborer's sleep" .hebrew
      "אִם־עֹשֶׁק רָשׁ וְגֵזֶל מִשְׁפָּט וָצֶדֶק תִּרְאֶה בַמְּדִינָה ... כִּי גָבֹהַּ מֵעַל גָּבֹהַּ שֹׁמֵר וּגְבֹהִים עֲלֵיהֶם"
      "ʾim-ʿōšeq rāš wəgēzel mišpāṭ wāṣedeq tirʾeh bammədînâ ... kî gābōah mēʿal gābōah šōmēr ûgəbōhîm ʿălêhem"
      [lexical "גֵּזֶל" "gēzel"
          "Masculine singular construct noun (gēzel mišpāṭ wāṣedeq) in MT Ecclesiastes 5:7 \
           (English 5:8), naming the stripping away of justice and right."
          ["robbery", "violent deprivation", "violation"],
       lexical "מְדִינָה" "mədînâ"
          "Feminine singular noun with bə (bammədînâ) in MT Ecclesiastes 5:7, denoting a \
           Persian or Hellenistic administrative province."
          ["province", "administrative district", "jurisdiction"],
       lexical "שָׁמַר" "šāmar"
          "Qal active participle, masculine singular (šōmēr) in MT Ecclesiastes 5:7, usable \
           either for one official watching out for another or for one superior watching \
           over another."
          ["watch over", "guard", "keep an eye on"]]
      [mtWitness "Ecclesiastes 5:7-11"
          "English Ecclesiastes 5:8-12 corresponds to MT Ecclesiastes 5:7-11. Pairs a brief \
           remark on stacked high officials in the province (MT 5:7-8) with observations on \
           the lover of silver never being satisfied and the sweet sleep of the laborer \
           (MT 5:9-11)."
          "The compressed syntax of MT 5:7b-8 allows both a reading about layers of \
           self-protecting officials and a reading about higher oversight.",
       witness "LXX, Ecclesiastes 5:7-11"
          "Translates gābōah mēʿal gābōah šōmēr literally as hypsēlos epanō hypsēlou \
           phylaxai (a high one watches over a high one), preserving the ambiguity."
          "Shows that the terse Hebrew syntax in MT 5:7-8 remained ambiguous in Greek \
           translation."]
      "Wisdom observation on governance and wealth"
      "Qoheleth advises a listener not to be astonished upon seeing oppression of the poor \
       and deprivation of justice in the province, then contrasts the anxious rich with \
       the sleeping laborer.",

    anchor "SRC.SE3.ECCL.7.15-18" "Ecclesiastes" "7:15-18"
      "The righteous perishing and the warning against being overly righteous" .hebrew
      "יֵשׁ צַדִּיק אֹבֵד בְּצִדְקוֹ וְיֵשׁ רָשָׁע מַאֲרִיךְ בְּרָעָתוֹ אַל־תְּהִי צַדִּיק הַרְבֵּה ... כִּי־יְרֵא אֱלֹהִים יֵצֵא אֶת־כֻּלָּם"
      "yēš ṣaddîq ʾōbēd bəṣidqô wəyēš rāšāʿ maʾărîk bərāʿātô ʾal-təhî ṣaddîq harbēh ... kî-yərēʾ ʾĕlōhîm yēṣēʾ ʾet-kullām"
      [lexical "צַדִּיק" "ṣaddîq"
          "Masculine singular adjective modified by harbēh (overly righteous) in \
           Ecclesiastes 7:16, immediately after 7:15 notes a righteous person perishing in \
           his righteousness."
          ["righteous", "just", "scrupulously observant"],
       lexical "חָכַם" "ḥākam"
          "Hithpael imperfect, second masculine singular (titḥakkam) in Ecclesiastes 7:16, \
           a reflexive form meaning to act or make oneself overly wise."
          ["act overly wise", "be pretentious in wisdom"],
       lexical "יָצָא" "yāṣāʾ"
          "Qal imperfect, third masculine singular (yēṣēʾ ʾet-kullām) in Ecclesiastes 7:18, \
           an idiom meaning to come through all of them or avoid both extremes."
          ["come through", "emerge safely from", "avoid both extremes"]]
      [mtWitness "Ecclesiastes 7:15-16, 18"
          "States from observation that a righteous person can perish in his righteousness \
           while a wicked person lives long in his evil (7:15), warns against being overly \
           righteous or overly wise and against being overly wicked or foolish (7:16-17), \
           and concludes that the one who fears God comes through both (7:18)."
          "The Hebrew wording is stable; readers differ over whether 7:16 warns against \
           pretentious self-righteousness or against risky excess.",
       witness "LXX, Ecclesiastes 7:15-18"
          "Translates ʾal-təhî ṣaddîq harbēh literally as mē ginou dikaios poly (do not \
           become excessively righteous)."
          "Greek witness preserves the paradox without softening it."]
      "Wisdom observation and counsel"
      "Qoheleth reports anomalous outcomes he has seen in his fleeting days (7:15) and \
       advises a hearer to avoid both extremes while fearing God.",

    anchor "SRC.SE3.ECCL.8.11-14" "Ecclesiastes" "8:11-14"
      "Delayed sentence on evil deeds and inverted fates of righteous and wicked" .hebrew
      "אֲשֶׁר אֵין־נַעֲשָׂה פִתְגָם מַעֲשֵׂה הָרָעָה מְהֵרָה עַל־כֵּן מָלֵא לֵב בְּנֵי־הָאָדָם בָּהֶם לַעֲשׂוֹת רָע ... יֵשׁ צַדִּיקִים אֲשֶׁר מַגִּיעַ אֲלֵהֶם כְּמַעֲשֵׂה הָרְשָׁעִים"
      "ʾăšer ʾên-naʿăśâ pitgām maʿăśēh hārāʿâ məhērâ ʿal-kēn mālēʾ lēb bənê-hāʾādām bāhem laʿăśôt rāʿ ... yēš ṣaddîqîm ʾăšer maggîaʿ ʾălēhem kəmaʿăśēh hārəšāʿîm"
      [lexical "פִּתְגָם" "pitgām"
          "Persian loanword noun (pitgām) in Ecclesiastes 8:11, naming a judicial sentence \
           or decree against an evil deed."
          ["judicial sentence", "decree", "verdict"],
       lexical "מְהֵרָה" "məhērâ"
          "Adverb modifying the execution of sentence in 8:11; because the sentence is not \
           carried out quickly, human hearts are full to do evil."
          ["swiftly", "promptly", "speedily"],
       lexical "הֶבֶל" "hebel"
          "Masculine singular noun framing Ecclesiastes 8:14 twice, labeling the reversal \
           of fates between righteous and wicked as vapor or absurdity."
          ["enigma", "absurdity", "vapor"]]
      [mtWitness "Ecclesiastes 8:11, 14"
          "Places three statements together: delayed punishment emboldens wrongdoing \
           (8:11), the speaker knows it will go well for those who fear God (8:12b-13), \
           yet on earth there are righteous people who receive what the deeds of the wicked \
           deserve and wicked people who receive what the deeds of the righteous deserve \
           (8:14)."
          "Readers differ over whether 8:12b-13 states Qoheleth's own conviction or cites \
           a conventional saying before contradicting it in 8:14.",
       witness "LXX, Ecclesiastes 8:11, 14"
          "Translates pitgām as antirrhēsis (rebuttal/sentence) and preserves the direct \
           sequence of 8:12-13 and 8:14 without harmonizing them."
          "Greek witness confirms the unharmonized juxtaposition in MT."]
      "Wisdom reflection"
      "Qoheleth observes that slow enforcement encourages further wrongdoing and sets the \
       familiar maxim about fearing God right beside the visible inversion of outcomes \
       on earth.",

    anchor "SRC.SE3.ECCL.9.7-10" "Ecclesiastes" "9:7-10"
      "Eating with joy, love, diligent work, and the silence of Sheol" .hebrew
      "לֵךְ אֱכֹל בְּשִׂמְחָה לַחְמֶךָ וּשְׁתֵה בְלֶב־טוֹב יֵינֶךָ כִּי כְבָר רָצָה הָאֱלֹהִים אֶת־מַעֲשֶׂיךָ ... כֹּל אֲשֶׁר תִּמְצָא יָדְךָ לַעֲשׂוֹת בְּכֹחֲךָ עֲשֵׂה"
      "lēk ʾĕkōl bəśimḥâ laḥmekā ûšətēh bəleb-ṭôb yênekā kî kəbār rāṣâ hāʾĕlōhîm ʾet-maʿăśeykā ... kōl ʾăšer timṣāʾ yādəkā laʿăśôt bəkōḥăkā ʿăśēh"
      [lexical "שִׂמְחָה" "śimḥâ"
          "Feminine singular noun with bə (bəśimḥâ) in Ecclesiastes 9:7, paired with \
           bəleb-ṭôb (with a glad heart) in commands to eat bread and drink wine."
          ["joy", "gladness", "celebration"],
       lexical "רָצָה" "rāṣâ"
          "Qal perfect, third masculine singular (rāṣâ hāʾĕlōhîm) in Ecclesiastes 9:7, \
           stating that God has already approved the hearer's deeds."
          ["approve", "delight in", "accept with favor"],
       lexical "שְׁאוֹל" "šəʾôl"
          "Noun in Ecclesiastes 9:10, naming the grave where there is no work, reckoning, \
           knowledge, or wisdom."
          ["Sheol", "grave", "underworld"]]
      [mtWitness "Ecclesiastes 9:7, 10"
          "Gives a chain of imperatives (eat bread with joy, drink wine with a glad heart, \
           wear white clothes, enjoy life with the wife you love, do whatever your hand \
           finds with your strength), grounded in God's prior approval (9:7b) and bounded \
           by the absence of activity in Sheol (9:10b)."
          "Resembles Siduri's advice in the Old Babylonian Gilgamesh epic while adding the \
           clause that God has already approved your works.",
       witness "LXX, Ecclesiastes 9:7, 10"
          "Translates rāṣâ as eudokēsen (God has already been well pleased with your works) \
           and šəʾôl as hadēs."
          "Hebrew and Greek witnesses agree closely."]
      "Wisdom exhortation"
      "Qoheleth addresses a mortal listener in second-person singular imperatives, urging \
       enjoyment of daily food, marriage, and work before going to Sheol.",

    -- =========================================================================
    -- V. Song of Songs (5 anchors)
    -- =========================================================================
    anchor "SRC.SE3.SONG.1.5-6" "Song of Songs" "1:5-6"
      "Dark and lovely, sun-burned skin, and the brothers' vineyard" .hebrew
      "שְׁחוֹרָה אֲנִי וְנָאוָה בְּנוֹת יְרוּשָׁלָם ... אַל־תִּרְאוּנִי שֶׁאֲנִי שְׁחַרְחֹרֶת שֶׁשְּׁזָפַתְנִי הַשָּׁמֶשׁ"
      "šəḥôrâ ʾănî wənāʾwâ bənôt yərûšālāim ... ʾal-tirʾûnî šeʾănî šəḥarḥōret šeššəzāpatnî haššāmeš"
      [lexical "שָׁחוֹר" "šāḥôr"
          "Feminine singular adjective (šəḥôrâ) in Song of Songs 1:5, echoed by the \
           reduplicated adjective šəḥarḥōret in 1:6 describing sun-darkened skin."
          ["black", "dark", "deeply tanned"],
       lexical "נָאוֶה" "nāʾweh"
          "Feminine singular adjective (nāʾwâ) joined by waw (wənāʾwâ) in Song of Songs \
           1:5; the conjunction can be translated either coordinating (and) or adversative \
           (yet)."
          ["lovely", "beautiful", "comely"],
       lexical "שָׁזַף" "šāzap"
          "Qal perfect, third feminine singular with first singular suffix (šəzāpatnî) in \
           Song of Songs 1:6, stating that the sun looked upon or scorched her while her \
           angry brothers set her to guard vineyards."
          ["gaze upon", "scorch", "tan"]]
      [mtWitness "Song of Songs 1:5-6"
          "The woman speaks to the daughters of Jerusalem, comparing herself to the dark \
           tents of Kedar and the curtains of Solomon, and tells them not to stare because \
           the sun scorched her when her mother's sons made her keep the vineyards (1:5-6)."
          "Hebrew waw in wənāʾwâ allows either dark and lovely or dark yet lovely.",
       witness "LXX, Song of Songs 1:5-6"
          "Translates wənāʾwâ with coordinating kai (melaina eimi kai kalē, I am black and \
           beautiful); Jerome's later Latin Vulgate (nigra sum sed formosa) used \
           adversative but."
          "Greek supports the coordinating conjunction, while the Vulgate chose an \
           adversative rendering."]
      "Lyric love poem"
      "The woman addresses the daughters of Jerusalem, describing her sun-darkened skin \
       as lovely and explaining that her mother's sons made her tend the vineyards.",

    anchor "SRC.SE3.SONG.2.7" "Song of Songs" "2:7"
      "Oath not to awaken love until it pleases" .hebrew
      "הִשְׁבַּעְתִּי אֶתְכֶם בְּנוֹת יְרוּשָׁלַם בִּצְבָאוֹת אוֹ בְּאַיְלוֹת הַשָּׂדֶה אִם־תָּעִירוּ וְאִם־תְּעוֹרְרוּ אֶת־הָאַהֲבָה עַד שֶׁתֶּחְפָּץ"
      "hišbaʿtî ʾetkem bənôt yərûšālāim biṣbāʾôt ʾô bəʾaylôt haśśādeh ʾim-tāʿîrû wəʾim-təʿôrərû ʾet-hāʾahăbâ ʿad šetteḥpāṣ"
      [lexical "שָׁבַע" "šābaʿ"
          "Hiphil perfect, first common singular (hišbaʿtî), introducing an oath formula \
           in which the conditional particle ʾim functions as a strong prohibition (do not)."
          ["adjure", "place under oath", "charge solemnly"],
       lexical "עוּר" "ʿûr"
          "Repeated in Hiphil (tāʿîrû) and Polel (təʿôrərû) stems in Song of Songs 2:7, \
           prohibiting arousing or waking love."
          ["awaken", "arouse", "stir up"],
       lexical "חָפֵץ" "ḥāpēṣ"
          "Qal imperfect, third feminine singular pausal (teḥpāṣ), agreeing with feminine \
           hāʾahăbâ (love) to state until it pleases or desires."
          ["desire", "please", "be ready"]]
      [mtWitness "Song of Songs 2:7"
          "First of three recurring refrains (Song of Songs 2:7; 3:5; 8:4). Swears by the \
           gazelles (biṣbāʾôt) or does of the field (bəʾaylôt haśśādeh), phrases that echo \
           the sounds of YHWH ṣəbāʾôt and ʾēl šadday."
          "The wording is stable across the refrains; readers differ over whether the oath \
           counsels waiting for willing readiness or asks bystanders not to disturb the \
           lovers.",
       witness "LXX, Song of Songs 2:7"
          "Translates biṣbāʾôt as en tais dynamesin (by the powers/hosts), reflecting the \
           vocal similarity to heavenly hosts."
          "Shows an early Greek rendering that links the oath phrase to divine host language."]
      "Lyric love-poem refrain"
      "Following an embrace (Song of Songs 2:6), the woman places the daughters of \
       Jerusalem under oath not to stir up or awaken love before it pleases.",

    anchor "SRC.SE3.SONG.2.10-16" "Song of Songs" "2:10-16"
      "Springtime call and mutual belonging" .hebrew
      "קוּמִי לָךְ רַעְיָתִי יָפָתִי וּלְכִי־לָךְ ... דּוֹדִי לִי וַאֲנִי לוֹ הָרֹעֶה בַּשּׁוֹשַׁנִּים"
      "qûmî lāk raʿyātî yāpātî ûləkî-lāk ... dôdî lî waʾănî lô hārōʿeh baššôšannîm"
      [lexical "רַעְיָה" "raʿyâ"
          "Feminine singular noun with first singular suffix (raʿyātî) in Song of Songs \
           2:10, 13, a term of endearment meaning my companion or my love."
          ["companion", "darling", "my love"],
       lexical "דּוֹד" "dôd"
          "Masculine singular noun with first singular suffix (dôdî) in Song of Songs 2:16, \
           opening the matched possessive clause my beloved is mine and I am his."
          ["beloved", "lover", "dear one"],
       lexical "רָעָה" "rāʿâ"
          "Qal active participle, masculine singular with definite article (hārōʿeh) in \
           Song of Songs 2:16, describing grazing or pasturing among the lilies."
          ["pasture", "graze", "browse"]]
      [mtWitness "Song of Songs 2:10, 16"
          "Reports the beloved's call to come away as winter passes, blossoms appear, and \
           the turtledove is heard (2:10-13), followed by the line on little foxes ruining \
           vineyards (2:15) and the matching declaration dôdî lî waʾănî lô (my beloved is \
           mine and I am his, 2:16)."
          "The clause in 2:16 uses identical possessive phrasing for both speakers.",
       witness "4QCant^b (4Q107) and LXX, Song of Songs 2:10, 16"
          "Qumran scroll 4QCant^b preserves parts of Song of Songs 2:9-17 matching MT; LXX \
           translates dôdî as adelphidos mou (my kinsman/beloved) and keeps the symmetrical \
           clause."
          "Qumran, MT, and LXX agree on the springtime call and the mutual belonging line."]
      "Lyric love duet"
      "The woman quotes her beloved's invitation to come outside in spring and then states \
       that her beloved is hers and she is his.",

    anchor "SRC.SE3.SONG.4.1-7" "Song of Songs" "4:1-7"
      "Praise of the beloved's beauty and wholeness" .hebrew
      "הִנָּךְ יָפָה רַעְיָתִי הִנָּךְ יָפָה ... כֻּלָּךְ יָפָה רַעְיָתִי וּמוּם אֵין בָּךְ"
      "hinnāk yāpâ raʿyātî hinnāk yāpâ ... kullāk yāpâ raʿyātî ûmûm ʾên bāk"
      [lexical "יָפֶה" "yāpeh"
          "Feminine singular adjective (yāpâ) framing the poem at its opening (4:1) and \
           closing (4:7)."
          ["beautiful", "fair", "radiant"],
       lexical "מוּם" "mûm"
          "Masculine singular noun negated by ʾên (ûmûm ʾên bāk, there is no blemish in \
           you) in Song of Songs 4:7, a term also used for physical wholeness in Leviticus \
           21-22."
          ["blemish", "flaw", "defect"],
       lexical "צַמָּה" "ṣammâ"
          "Feminine singular noun with second feminine singular suffix (ləṣammātēk) in \
           Song of Songs 4:1, 3, denoting either a veil or braided hair."
          ["veil", "braided locks", "tresses"]]
      [mtWitness "Song of Songs 4:1, 7"
          "Describes the beloved's eyes, hair, teeth, lips, cheeks, neck, and breasts \
           through pastoral and architectural comparisons (paralleled later by her \
           description of him in 5:10-16)."
          "The Hebrew wording is stable; readers divide between reading the poem as human \
           love poetry and reading it figuratively.",
       witness "4QCant^a (4Q106) and LXX, Song of Songs 4:1, 7"
          "Qumran scroll 4QCant^a attests verses of Song of Songs 4:1-7 matching MT (with \
           shorter text in later lines); LXX translates ûmûm ʾên bāk as kai mōmos ouk estin \
           en soi, phrasing echoed in Ephesians 5:27."
          "Qumran confirms the MT wording of 4:1-7; LXX supplies the Greek phrasing echoed \
           in Ephesians."]
      "Descriptive love poem (wasf)"
      "The man addresses the woman directly in the second person, praising her physical \
       beauty from head to breast and concluding that she has no flaw.",

    anchor "SRC.SE3.SONG.5.2-8" "Song of Songs" "5:2-8"
      "Missed meeting at night and assault by the city watchmen" .hebrew
      "אֲנִי יְשֵׁנָה וְלִבִּי עֵר ... מְצָאֻנִי הַשֹּׁמְרִים הַסֹּבְבִים בָּעִיר הִכּוּנִי פְצָעוּנִי נָשְׂאוּ אֶת־רְדִידִי מֵעָלַי"
      "ʾănî yəšēnâ wəlibbî ʿēr ... məṣāʾunî haššōmərîm hassōbəbîm bāʿîr hikkûnî pəṣāʿûnî nāśəʾû ʾet-rədîdî mēʿālay"
      [lexical "נָכָה" "nākâ"
          "Hiphil perfect, third common plural with first singular suffix (hikkûnî) in \
           Song of Songs 5:7, stating that the city watchmen struck her."
          ["beat", "strike", "assault"],
       lexical "פָּצַע" "pāṣaʿ"
          "Qal perfect, third common plural with first singular suffix (pəṣāʿûnî) in Song \
           of Songs 5:7, paired without a conjunction right after hikkûnî (they struck me, \
           they wounded me)."
          ["wound", "bruise", "injure"],
       lexical "רָדִיד" "rādîd"
          "Rare masculine singular noun with first singular suffix (rədîdî) in Song of \
           Songs 5:7 (elsewhere only Isaiah 3:23), naming an outer wrap or shawl taken off \
           her by the wall-guards."
          ["outer wrap", "mantle", "shawl"]]
      [mtWitness "Song of Songs 5:2, 7"
          "Contrasts with the peaceful night search in Song of Songs 3:1-4: here she opens \
           the door after her beloved has gone (5:6), and the city watchmen strike her, \
           wound her, and strip her wrap (5:7). She immediately adjures the daughters of \
           Jerusalem and praises her beloved (5:8-16)."
          "The Hebrew verbs of violence in 5:7 are explicit; opening verse 5:2 (I slept, \
           but my heart was awake) leaves open whether the scene is a literal street \
           episode or a dream.",
       witness "LXX, Song of Songs 5:2, 7"
          "Translates rədîdî as to theristron mou (my light summer cloak/shawl) and keeps \
           the abrupt pair epataxan me, etraumatisan me (they struck me, wounded me)."
          "Hebrew and Greek witnesses agree on the watchmen's assault."]
      "First-person lyric narrative"
      "The woman speaks to the daughters of Jerusalem, recounting her beloved's knock, \
       her search in the streets, her beating by the watchmen, and her charge to tell her \
       beloved she is sick with love.",

    anchor "SRC.SE3.JOB.38.4-5" "Job" "38:4-5"
      "Foundation, measurements, and measuring line of the earth" .hebrew
      "אֵיפֹה הָיִיתָ בְּיָסְדִי־אָרֶץ הַגֵּד אִם־יָדַעְתָּ בִינָה׃ מִי־שָׂם מְמַדֶּיהָ כִּי תֵדָע אוֹ מִי־נָטָה עָלֶיהָ קָּו"
      "ʾêpōh hāyîtā bəyāsədî-ʾāreṣ haggēd ʾim-yādaʿtā bînâ / mî-śām məmaddehā kî tēdāʿ ʾô mî-nāṭâ ʿālehā qāw"
      [lexical "יָסַד" "yāsad"
          "Preposition בְּ plus Qal infinitive construct with first singular suffix (בְּיָסְדִי, undageshed rafe dalet in WLC), 'when I founded'."
          ["found", "lay foundation", "establish"],
       lexical "מֵמַד" "mēmad"
          "Masculine plural noun with third feminine singular suffix (מְמַדֶּיהָ, dagesh in dalet), 'her measurements'."
          ["measurements", "dimensions", "extent"],
       lexical "קָו" "qāw"
          "Masculine singular noun paired with נָטָה ('stretch out'), naming a builder's measuring line."
          ["measuring line", "plumb line", "cord"]]
      [mtWitness "Job 38:4-5"
          "WLC marks בְּיָסְדִי without dagesh in dalet and מְמַדֶּיהָ with dagesh in dalet; Ketiv קוה / Qere קָו in v. 5."
          "Stable across MT and LXX."]
      "Divine whirlwind interrogation poem"
      "YHWH addresses Job from the whirlwind, contrasting human absence at earth's founding with the one who measured and laid its foundations.",

    anchor "SRC.SE3.JOB.38.33" "Job" "38:33"
      "Ordinances of heaven and their rule upon the earth" .hebrew
      "הֲיָדַעְתָּ חֻקּוֹת שָׁמָיִם אִם־תָּשִׂים מִשְׁטָרוֹ בָאָרֶץ"
      "hăyādaʿtā ḥuqqôt šāmāyim ʾim-tāśîm mišṭārô bāʾāreṣ"
      [lexical "חֻקּוֹת שָׁמָיִם" "ḥuqqôt šāmāyim"
          "Plene feminine plural construct חֻקּוֹת with šāmāyim ('ordinances of heaven'), expressing appointed celestial order."
          ["ordinances of heaven", "statutes of the skies"],
       lexical "מִשְׁטָר" "mišṭār"
          "Hapax masculine singular noun with third masculine singular suffix (מִשְׁטָרוֹ), 'its rule/order/jurisdiction'."
          ["rule", "authority", "ordered governance"]]
      [mtWitness "Job 38:33"
          "Follows the constellation questions in 38:31-32 and pairs חֻקּוֹת שָׁמָיִם with establishing its rule (mišṭārô) on earth."
          "Attested in MT and Old Greek (τροπὰς οὐρανοῦ)."]
      "Divine whirlwind interrogation poem"
      "YHWH asks Job whether a mortal observer knows the fixed decrees of the heavens or can administer their order across the earth.",

    anchor "SRC.SE3.PS.147.4-5" "Psalms" "147:4-5"
      "Counting the stars by number while divine understanding has no number" .hebrew
      "מוֹנֶה מִסְפָּר לַכּוֹכָבִים לְכֻלָּם שֵׁמוֹת יִקְרָא׃ גָּדוֹל אֲדוֹנֵינוּ וְרַב־כֹּחַ לִתְבוּנָתוֹ אֵין מִסְפָּר"
      "môneh mispār lakkôkābîm ləkullām šēmôt yiqrāʾ / gādôl ʾădônênû wərab-kōaḥ litbûnātô ʾên mispār"
      [lexical "מִסְפָּר" "mispār"
          "Masculine singular noun repeated in consecutive verses: v. 4 assigns a mispār ('number') to the stars, while v. 5 declares litbûnātô ʾên mispār ('to his understanding there is no number')."
          ["number", "count", "measure"],
       lexical "תְּבוּנָה" "təbûnâ"
          "Feminine singular noun with third masculine singular suffix (לִתְבוּנָתוֹ) paired with ʾên mispār."
          ["understanding", "discernment", "insight"]]
      [mtWitness "Psalm 147:4-5"
          "WLC repeats the identical noun מִסְפָּר across vv. 4 and 5, setting counted stars beside unnumbered divine understanding; LXX divides the psalm at 146:4-5."
          "Stable across MT, 4QPs^d, and LXX (Ps 146:4-5)."]
      "Praise hymn"
      "A post-exilic praise hymn juxtaposing the care that binds broken hearts (v. 3) with counting every star by name and boundless understanding (vv. 4-5).",

    anchor "SRC.SE3.PS.148.6" "Psalms" "148:6"
      "Heavenly bodies established forever under a decree that does not pass away" .hebrew
      "וַיַּעֲמִידֵם לָעַד לְעוֹלָם חָק־נָתַן וְלֹא יַעֲבוֹר"
      "wayyaʿămîdēm lāʿad ləʿôlām ḥoq-nātan wəlōʾ yaʿăbôr"
      [lexical "חָק" "ḥōq"
          "Masculine singular noun linked by maqqef to the verb נָתַן (חָק־נָתַן, 'he gave a decree'), standing in the second colon after לְעוֹלָם closes the first colon."
          ["decree", "boundary", "appointed limit"],
       lexical "עָבַר" "ʿābar"
          "Qal imperfect third masculine singular (יַעֲבוֹר) with negation (וְלֹא יַעֲבוֹר, 'and it shall not pass away' or 'none shall transgress it')."
          ["pass away", "cross over", "transgress"]]
      [mtWitness "Psalm 148:6"
          "WLC places the major verse divider (athnach) after לְעוֹלָם, separating לָעַד לְעוֹלָם ('forever and ever') from חָק־נָתַן ('he gave a decree'); it does not write חָק־עוֹלָם."
          "Stable across MT, 11QPs^a, and LXX (Ps 148:6)."]
      "Creation praise hymn"
      "Summons angels, sun, moon, stars, and highest heavens to praise YHWH because he commanded their creation (v. 5) and fixed an enduring decree (v. 6)."
  ]

/-- Readings for the fifty-six Wisdom and Psalms passages, stating the attested
Hebrew wording, syntax, immediate context, and manuscript witnesses. -/
def se3WisdomPsalmsReadings : List ReadingOption :=
  [
    { readingId := "R.SE3.PROV.1.1-6.WISE_HEAR"
      sourceId := "SRC.SE3.PROV.1.1-6"
      label := "Instruction, discernment and continued learning"
      originalBasis := "In v. 5 the wise person hears and increases learning, and the discerning person acquires guidance."
      formalParameterTag := "formation.wise_hear"
      isContested := false },

    { readingId := "R.SE3.PROV.25.2.SEARCH_A_MATTER"
      sourceId := "SRC.SE3.PROV.25.2"
      label := "Concealing and searching out a matter"
      originalBasis := "The two occurrences of דָּבָר occupy corresponding positions under different infinitives."
      formalParameterTag := "formation.search_a_matter"
      isContested := false },

    -- =========================================================================
    -- I. Job Readings
    -- =========================================================================
    { readingId := "R.SE3.JOB.2.NON_TRANSACTIONAL_RECEPTIVITY"
      sourceId := "SRC.SE3.JOB.2.7-10"
      label := "Job rejects cursing God and accepts both good and harm from God's hand"
      originalBasis := "In Job 2:10 Job repeats nəqabbēl (we receive) with both haṭṭôb (good) and hārāʿ (harm) in answer to his wife's imperative bārēk ʾĕlōhîm wāmut (curse God and die). The rhetorical question treats fidelity as holding under affliction as well as blessing."
      formalParameterTag := "theodicy.job2.non_transactional_receptivity"
      isContested := true },

    { readingId := "R.SE3.JOB.2.PROSE_RESTRAINT_VS_POETIC_PROTEST"
      sourceId := "SRC.SE3.JOB.2.7-10"
      label := "The narrator's qualifier 'with his lips' limits this restraint to Job's initial spoken reply"
      originalBasis := "Job 2:10b specifies that Job did not sin biśpātāyw (with his lips), a narrower phrasing than Job 1:22. Immediately afterward Job 3:1-26 records his bitter curse on his birth day, and Job 42:7 later commends Job's speech over his friends' words."
      formalParameterTag := "lament.job2.lips_restraint_inward_tension"
      isContested := true },

    { readingId := "R.SE3.JOB.3.SANCTIFIED_EXISTENTIAL_LAMENT"
      sourceId := "SRC.SE3.JOB.3.1-26"
      label := "Job curses the day of his birth without cursing God, voicing raw anguish openly"
      originalBasis := "In Job 3:1-3 the Piel verb wayəqallēl takes yômô (his day) rather than God as its object, and 3:20 asks why light is given to the sufferer (ləʿāmēl) and life to the bitter of soul (ləmārê nāpeš). Both MT and LXX preserve this lament in full."
      formalParameterTag := "lament.job3.sanctified_existential_despair"
      isContested := true },

    { readingId := "R.SE3.JOB.3.UNCREATION_DESPAIR_BOUNDARY"
      sourceId := "SRC.SE3.JOB.3.1-26"
      label := "Job's wish to undo his birth day is later answered by YHWH's speeches on the created world"
      originalBasis := "Job 3:3-9 calls for darkness to take back his day of birth and invokes Leviathan, reversing the light and order of Genesis 1. In the wider sequence of the book, YHWH's speeches from the whirlwind (Job 38-41) answer that darkness with the scale of creation."
      formalParameterTag := "theodicy.job3.uncreation_crisis_reframed"
      isContested := true },

    { readingId := "R.SE3.JOB.4.REFUTED_RETRIBUTION_ERROR"
      sourceId := "SRC.SE3.JOB.4.7-9"
      label := "Eliphaz's assertion that no innocent person perishes is contradicted by the book's frame and verdict"
      originalBasis := "Eliphaz asks mî hûʾ nāqî ʾābād (who that was innocent ever perished?) in Job 4:7. Both the opening verdict that Job is blameless (Job 1:8; 2:3) and YHWH's rebuke of Eliphaz in Job 42:7 refute applying that rule to Job."
      formalParameterTag := "hermeneutics.job4.dramatic_speaker_refuted_retribution"
      isContested := true },

    { readingId := "R.SE3.JOB.4.MISAPPLIED_PROVERBIAL_NORM"
      sourceId := "SRC.SE3.JOB.4.7-9"
      label := "Turning the plowing-and-reaping proverb into an exceptionless rule falsely convicts an innocent sufferer"
      originalBasis := "In Job 4:8 Eliphaz moves from observing those who plow iniquity (ḥōrəšê ʾāwen) and reap trouble (yiqṣəruhû) to implying that Job's disaster proves hidden guilt. A general observation about deeds and outcomes fails when used to infer sin from suffering."
      formalParameterTag := "wisdom.job4.proverbial_norm_misapplied"
      isContested := true },

    { readingId := "R.SE3.JOB.9.EMPIRICAL_INDICTMENT_INDISCRIMINATE_SUFFERING"
      sourceId := "SRC.SE3.JOB.9.22-24"
      label := "Job observes directly that disaster consumes blameless and wicked alike"
      originalBasis := "In Job 9:22 Job uses tām (blameless), the exact word YHWH used of him in 1:8, beside rāšāʿ (wicked) under the participle məkalleh (destroys), and adds in 9:24 that the earth is given into the hand of the wicked. MT preserves this direct contradiction of Bildad's defense in Job 8."
      formalParameterTag := "theodicy.job9.indiscriminate_suffering_protest"
      isContested := true },

    { readingId := "R.SE3.JOB.9.AGONIZED_OVERSTATEMENT_UNDER_TRIAL"
      sourceId := "SRC.SE3.JOB.9.22-24"
      label := "Charging God with blindfolding earthly judges is later challenged by YHWH's questioning"
      originalBasis := "Job 9:24b states that God covers the faces of the earth's judges (pənê-šōpəṭeyhā yəkasseh) and asks who else could be responsible. In Job 40:8 YHWH challenges Job on whether he will condemn God to put himself in the right, and LXX alters 9:22 from blameless and wicked to great and powerful."
      formalParameterTag := "theodicy.job9.hyperbolic_protest_humbled"
      isContested := true },

    { readingId := "R.SE3.JOB.16.GOD_APPEALED_AGAINST_GOD"
      sourceId := "SRC.SE3.JOB.16.18-21"
      label := "Job looks to God in heaven as his witness even while experiencing God as an attacker"
      originalBasis := "After describing God tearing him in anger (Job 16:9-14), Job declares hinnēh-baššāmayim ʿēdî wəśāhădî bammərômîm (my witness is in heaven, my voucher is in the heights, 16:19) and says in 16:20 that his eye pours out tears to God."
      formalParameterTag := "theodicy.job16.god_as_heavenly_witness"
      isContested := true },

    { readingId := "R.SE3.JOB.16.CELESTIAL_MEDIATOR_INTERCESSOR"
      sourceId := "SRC.SE3.JOB.16.18-21"
      label := "The witness and arbiter clauses can be read as desiring a distinct heavenly advocate before God"
      originalBasis := "Job 16:21 uses the jussive wəyôkaḥ ləgeber ʿim-ʾĕlôah (may he argue a mortal's case with God), recalling the desired arbiter (môkîaḥ) of Job 9:33. LXX renders śāhădî as ho synistōr mou (my confidant or advocate), leaving a distinct figure open."
      formalParameterTag := "mediation.job16.celestial_forensic_advocate"
      isContested := true },

    { readingId := "R.SE3.JOB.24.STRUCTURAL_OPPRESSION_COUNTEREVIDENCE"
      sourceId := "SRC.SE3.JOB.24.1-14"
      label := "Unpunished seizing of orphans' and widows' livestock disproves instant punishment of wrongdoers"
      originalBasis := "Job 24:2-12 lists moved boundary markers, stolen flocks, taking a widow's ox as a debt pledge (yaḥbəlû šôr ʾalmānâ, violating Deuteronomy 24:17), hungry harvesters, and wounded people groaning in the city without relief."
      formalParameterTag := "justice.job24.structural_oppression_counterevidence"
      isContested := true },

    { readingId := "R.SE3.JOB.24.LAMENT_OVER_DELAYED_ASSIZE"
      sourceId := "SRC.SE3.JOB.24.1-14"
      label := "Job questions why times of judgment are hidden without denying that the listed deeds are wrong"
      originalBasis := "Job 24:1 opens by asking why times are not kept by the Almighty and why those who know him do not see his days of judgment. In 24:12 the consonants tplh can be read as MT tiplâ (God does not charge wrong) or təpillâ (God does not heed prayer), and LXX renders the line as a question about God not visiting them."
      formalParameterTag := "theodicy.job24.delayed_divine_assize_lament"
      isContested := true },

    { readingId := "R.SE3.JOB.29.ACTIVE_CIVIC_ADVOCACY"
      sourceId := "SRC.SE3.JOB.29.11-17"
      label := "Job defines his former gate authority by investigating unknown cases and stopping oppressors"
      originalBasis := "Job 29:12-17 joins habitual rescue (ʾămallēṭ ʿānî, I rescued the crying poor) with searching out the legal dispute of the stranger he did not know (29:16) and breaking the fangs of the wrongdoer (mətalləʿôt ʿawwāl, 29:17) to free the prey."
      formalParameterTag := "justice.job29.investigative_civic_advocacy"
      isContested := false },

    { readingId := "R.SE3.JOB.42.TRUTHFUL_PROTEST_AND_DAUGHTERS_EQUALITY"
      sourceId := "SRC.SE3.JOB.42.7-17"
      label := "YHWH approves Job's speech over the friends' words and the closing grants inheritance to his daughters"
      originalBasis := "In Job 42:7-8 YHWH twice tells Eliphaz that the friends did not speak rightly (nəkônâ) as his servant Job did, and appoints Job to pray for them. In 42:14-15 the narrator names Job's three daughters and states that their father gave them an inheritance (naḥălâ) among their brothers, going beyond Numbers 27:8."
      formalParameterTag := "justice.job42.vindicated_honesty_and_daughters_inheritance"
      isContested := true },

    { readingId := "R.SE3.JOB.42.RESTORATION_RETRIBUTION_TENSION"
      sourceId := "SRC.SE3.JOB.42.7-17"
      label := "Doubled livestock and new children in the prose ending sit in tension with the book's earlier critique"
      originalBasis := "Job 42:10-13 records that YHWH restored Job's fortunes twofold after he prayed for his friends and gave him seven sons and three daughters. Reading this prose ending beside the opening wager (Job 1-2) and the loss of the first children leaves an unresolved tension with Job's earlier speeches."
      formalParameterTag := "theodicy.job42.prose_restoration_tension"
      isContested := true },

    -- =========================================================================
    -- II. Psalm Readings
    -- =========================================================================
    { readingId := "R.SE3.PS.1.COVENANTAL_WISDOM_HORIZON"
      sourceId := "SRC.SE3.PS.1.1-6"
      label := "Delighting in YHWH's instruction produces fruit in its season rather than instant freedom from trouble"
      originalBasis := "Psalm 1:2-3 describes one who recites YHWH's tôrâ day and night as a tree yielding fruit bəʿittô (in its season). Placing this poem at the entrance to a book filled with laments (such as Psalms 3-88) links the image to long-term endurance."
      formalParameterTag := "wisdom.ps1.torah_meditation_enduring_fruit"
      isContested := true },

    { readingId := "R.SE3.PS.1.RETRIBUTIVE_PROSPERITY_TENSION"
      sourceId := "SRC.SE3.PS.1.1-6"
      label := "Read as an automatic rule, 'all that he does succeeds' conflicts with laments of innocent sufferers"
      originalBasis := "Psalm 1:3c states unconditionally wəkōl ʾăšer-yaʿăśeh yaṣlîaḥ (all that he does succeeds). Taken as a guarantee of constant outward success, that clause stands in direct tension with Psalms 44, 73, and 88, as well as Job and Ecclesiastes."
      formalParameterTag := "theodicy.ps1.retributive_prosperity_tension"
      isContested := true },

    { readingId := "R.SE3.PS.2.DAVIDIC_CORONATION_LITURGY"
      sourceId := "SRC.SE3.PS.2.1-12"
      label := "The psalm uses royal installation language to set the king on Zion under YHWH's decree"
      originalBasis := "Psalm 2:6-7 quotes YHWH's installation of the king on Zion with the adoption formula bənî ʾattâ ʾănî hayyôm yəlidtîkā (you are my son; today I have begotten you), using ancient Near Eastern coronation phrasing."
      formalParameterTag := "kingship.ps2.davidic_coronation_protocol"
      isContested := true },

    { readingId := "R.SE3.PS.2.MESSIANIC_SOVEREIGNTY_AND_REFUGE"
      sourceId := "SRC.SE3.PS.2.1-12"
      label := "The warning to foreign kings pairs sovereign judgment with an offer of refuge"
      originalBasis := "Psalm 2:10-12 urges earthly kings and judges to serve YHWH, includes the disputed phrase naššəqû-bar (kiss the son / LXX lay hold of instruction), and ends with ʾašrê kol-ḥôsê bô (blessed are all who take refuge in him); Acts 4:25-26, 13:33, and Hebrews 1:5 later cite verse 7 messianically."
      formalParameterTag := "messianism.ps2.sovereign_judgment_and_refuge"
      isContested := true },

    { readingId := "R.SE3.PS.10.PRACTICAL_ATHEISM_OF_IMPUNITY"
      sourceId := "SRC.SE3.PS.10.1-18"
      label := "Acting as if God will not call anyone to account accompanies violent predation on the weak"
      originalBasis := "Psalm 10:4, 11, and 13 quote the oppressor's inward thought bal-yidrōš (he will not call to account) and God has forgotten, placed directly beside descriptions of ambushing the helpless and crushing the poor (10:8-10)."
      formalParameterTag := "ethics.ps10.predatory_impunity_critique"
      isContested := false },

    { readingId := "R.SE3.PS.10.KINGSHIP_VINDICATED_BY_CURBING_TERROR"
      sourceId := "SRC.SE3.PS.10.1-18"
      label := "YHWH's kingship is expressed by hearing the afflicted and stopping mortals from terrorizing the weak"
      originalBasis := "Psalm 10:16-18 joins YHWH is king forever with hearing the desire of the humble and doing justice for the orphan and crushed (lišpōṭ yātôm wādāk) so that mere mortals of the earth may no longer strike terror (laʿărōṣ)."
      formalParameterTag := "justice.ps10.orphan_defense_curbing_terror"
      isContested := false },

    { readingId := "R.SE3.PS.14.ETHICAL_FOLLY_AND_FAITHFUL_REMNANT"
      sourceId := "SRC.SE3.PS.14.1-7"
      label := "The poem indicts corrupt predators who devour the poor while naming a righteous group whom YHWH protects"
      originalBasis := "Psalm 14:1 and 14:4 link the fool's inward statement ʾên ʾĕlōhîm (there is no God) with eating the people like bread (ʾōkəlê ʿammî), while verses 5-6 explicitly distinguish dôr ṣaddîq (a righteous generation) and the poor whose refuge is YHWH."
      formalParameterTag := "ethics.ps14.practical_atheism_social_predation"
      isContested := true },

    { readingId := "R.SE3.PS.14.UNIVERSAL_HUMAN_CORRUPTION"
      sourceId := "SRC.SE3.PS.14.1-7"
      label := "YHWH's survey of humanity from heaven concludes that none does good"
      originalBasis := "Psalm 14:2-3 describes YHWH looking down on all human beings (bənê-ʾādām) and states ʾên ʿōśēh-ṭôb ʾên gam-ʾeḥād (there is no one who does good, not even one), wording later cited in Romans 3:10-12 and expanded in several LXX manuscripts of Psalm 13."
      formalParameterTag := "anthropology.ps14.universal_moral_corruption"
      isContested := true },

    { readingId := "R.SE3.PS.15.ETHICAL_INTEGRATION_OF_WORSHIP"
      sourceId := "SRC.SE3.PS.15.1-5"
      label := "Dwelling on YHWH's holy hill is answered solely through honest speech, kept oaths, and fair lending"
      originalBasis := "Psalm 15:2-5 answers the sanctuary entrance question with ten clauses of daily conduct, including speaking truth in one's heart (dōbēr ʾĕmet bilbābô), keeping an oath even to one's hurt, lending without interest (bənešek), and refusing bribes against the innocent (šōḥad ʿal-nāqî)."
      formalParameterTag := "worship.ps15.ethical_economic_liturgy"
      isContested := false },

    { readingId := "R.SE3.PS.15.LITURGICAL_SELF_EXAMINATION"
      sourceId := "SRC.SE3.PS.15.1-5"
      label := "The question-and-answer frame functions as a public examination for worshipers entering the sanctuary"
      originalBasis := "Psalm 15:1 opens with a direct question to YHWH and closes in 15:5 with the promise that whoever acts this way will not be shaken (lōʾ yimmôṭ ləʿôlām), setting clear behavioral terms before the worshiper."
      formalParameterTag := "worship.ps15.communal_self_examination"
      isContested := false },

    { readingId := "R.SE3.PS.24.CREATION_OWNERSHIP_RELATIVIZES_PROPERTY"
      sourceId := "SRC.SE3.PS.24.1-6"
      label := "Declaring that the earth and its inhabitants belong to YHWH places human holdings under divine ownership"
      originalBasis := "Psalm 24:1 states laYHWH hāʾāreṣ ûməlôʾāh tēbēl wəyōšəbê bāh (to YHWH belong the earth and its fullness, the world and those who dwell in it) because he founded it on the seas (24:2); the clause is later quoted in 1 Corinthians 10:26."
      formalParameterTag := "creation.ps24.universal_divine_ownership"
      isContested := false },

    { readingId := "R.SE3.PS.24.OUTWARD_AND_INWARD_INTEGRITY"
      sourceId := "SRC.SE3.PS.24.1-6"
      label := "Ascending YHWH's hill joins outer conduct (clean hands) with inner truthfulness (pure heart)"
      originalBasis := "Psalm 24:4 answers the entrance question with nəqî kappayim ûbar-lēbāb (clean of hands and pure of heart), followed by not lifting up one's soul to falsehood (Ketiv napšî / Qere napšô) and not swearing deceitfully."
      formalParameterTag := "ethics.ps24.clean_hands_pure_heart"
      isContested := false },

    { readingId := "R.SE3.PS.34.NEARNESS_AMID_MANY_AFFLICTIONS"
      sourceId := "SRC.SE3.PS.34.15-22"
      label := "Righteousness does not prevent many troubles, yet YHWH stays near the brokenhearted and redeems his servants"
      originalBasis := "MT Psalm 34:19-20 and 34:23 (English 34:18-19, 22) place qārôb YHWH lənišbərê-lēb (YHWH is near to the brokenhearted) right beside rabbôt rāʿôt ṣaddîq (many are the troubles of the righteous) and the closing promise of redemption."
      formalParameterTag := "pastoral.ps34.nearness_to_brokenhearted"
      isContested := true },

    { readingId := "R.SE3.PS.34.PRESERVATION_PROMISE_VS_BODILY_IMMUNITY"
      sourceId := "SRC.SE3.PS.34.15-22"
      label := "The line that none of the righteous person's bones is broken expresses deliverance rather than guaranteeing immunity from bodily harm"
      originalBasis := "MT Psalm 34:21 (English 34:20) states šōmēr kol-ʿaṣmôtāyw (he guards all his bones, not one of them is broken) right after acknowledging many afflictions in MT 34:20; LXX Psalm 33:21 is later echoed alongside Exodus 12:46 in John 19:36."
      formalParameterTag := "theodicy.ps34.preservation_imagery_vs_immunity"
      isContested := true },

    { readingId := "R.SE3.PS.37.PATIENT_NON_RETALIATORY_WISDOM"
      sourceId := "SRC.SE3.PS.37.1-11"
      label := "Refusing envious anger keeps the hearer from turning to evil while awaiting the humble's inheritance of the land"
      originalBasis := "Psalm 37:1, 8, and 11 warn ʾal-titḥar bammərēʿîm (do not fret over evildoers, for it tends only to doing evil) and state waʿănāwîm yîrəšû-ʾāreṣ (the humble will inherit the land), a line interpreted of the poor in 4QpPs^a and echoed in Matthew 5:5."
      formalParameterTag := "ethics.ps37.non_retaliatory_meek_inheritance"
      isContested := true },

    { readingId := "R.SE3.PS.37.FALSIFIABLE_PROSPERITY_TENSION"
      sourceId := "SRC.SE3.PS.37.1-11"
      label := "Taken as an exceptionless short-term promise of land and food, the psalm conflicts with exile, famine, and Job"
      originalBasis := "Psalm 37:3, 11, and 25 promise enduring land and state that the speaker has never seen the righteous forsaken or begging bread, statements that stand in sharp tension with Lamentations 4, Job 24, and Ecclesiastes 8:14."
      formalParameterTag := "theodicy.ps37.retribution_horizon_tension"
      isContested := true },

    { readingId := "R.SE3.PS.46.DISARMAMENT_AND_CEASING_WAR"
      sourceId := "SRC.SE3.PS.46.1-11"
      label := "The imperative harpû can be read as commanding warring nations to drop their weapons"
      originalBasis := "MT Psalm 46:10-11 (English 46:9-10) describes God as mašbît milḥāmôt (causing wars to cease) by breaking bows, snapping spears, and burning shields, followed immediately by the plural imperative harpû ûdəʿû (let go / desist and know that I am God)."
      formalParameterTag := "peace.ps46.universal_disarmament_command"
      isContested := true },

    { readingId := "R.SE3.PS.46.QUIET_CONFIDENCE_AMID_CHAOS"
      sourceId := "SRC.SE3.PS.46.1-11"
      label := "The same imperative can also be read as calming anxious worshipers amid upheaval"
      originalBasis := "Because MT Psalm 46:2-4 (English 46:1-3) opens with the community confessing God as shelter while mountains shake into the sea, the unaddressed plural command harpû in MT 46:11 (LXX scholasate) can be heard as urging the congregation to cease panicking."
      formalParameterTag := "trust.ps46.stillness_amid_upheaval"
      isContested := true },

    { readingId := "R.SE3.PS.49.MORTAL_EQUALITY_CRITIQUE_OF_WEALTH"
      sourceId := "SRC.SE3.PS.49.5-20"
      label := "No amount of wealth can pay a ransom against death, leveling rich and poor at the grave"
      originalBasis := "MT Psalm 49:8 (English 49:7) states that no one can ransom a brother or pay God his ransom price (lōʾ-yittēn lēʾlōhîm koprô), and the refrains in MT 49:13 and 49:21 equate mortals in pomp without understanding to beasts that perish."
      formalParameterTag := "economics.ps49.mortal_limit_of_wealth"
      isContested := true },

    { readingId := "R.SE3.PS.49.TRANSCENDENT_HOPE_BEYOND_SHEOL"
      sourceId := "SRC.SE3.PS.49.5-20"
      label := "Contrasting the rich left in Sheol with God ransoming and taking the speaker leaves open hope beyond death"
      originalBasis := "MT Psalm 49:16 (English 49:15) turns on ʾak (but surely): God will ransom my life from the hand of Sheol, for he will take me (kî yiqqāḥēnî). The verb lāqaḥ echoes Genesis 5:24 and Psalm 73:24, though readers differ on whether it means rescue from early death or communion beyond the grave."
      formalParameterTag := "eschatology.ps49.ransom_from_sheol_hope"
      isContested := true },

    { readingId := "R.SE3.PS.68.HOLINESS_DEFINED_BY_ADVOCACY"
      sourceId := "SRC.SE3.PS.68.5-6"
      label := "God in his holy dwelling is named directly as father of orphans and legal advocate of widows"
      originalBasis := "MT Psalm 68:6 (English 68:5) places ʾăbî yətômîm wədayyan ʾalmānôt (father of orphans and judge of widows) directly in apposition to ʾĕlōhîm bimʿôn qodšô (God in his holy habitation)."
      formalParameterTag := "justice.ps68.transcendent_advocacy_for_vulnerable"
      isContested := false },

    { readingId := "R.SE3.PS.68.HOSPITALITY_FOR_SOLITARY_AND_BOUND"
      sourceId := "SRC.SE3.PS.68.5-6"
      label := "The next line characterizes God as giving the solitary a household and bringing prisoners out"
      originalBasis := "MT Psalm 68:7 (English 68:6) uses two Hiphil participles, môšîb yəḥîdîm baytâ (settling the solitary in a home) and môṣîʾ ʾăsîrîm bakkôšārôt (leading prisoners out into well-being/liberty), before contrasting them with the rebellious who dwell in a parched land."
      formalParameterTag := "community.ps68.household_belonging_for_solitary"
      isContested := false },

    { readingId := "R.SE3.PS.72.CONDITIONAL_ROYAL_LEGITIMACY"
      sourceId := "SRC.SE3.PS.72.1-14"
      label := "The prayer measures the king's reign by defending the poor, crushing extortioners, and valuing needy lives"
      originalBasis := "Psalm 72:1-4 and 72:12-14 ask God to give the king divine justice (mišpāṭeykā) so that he judges the poor of the people (yišpōṭ ʿăniyyê-ʿām), crushes the oppressor (wîdakkēʾ ʿôšēq), and treats their blood as precious in his eyes (wəyêqar dāmām bəʿênāyw)."
      formalParameterTag := "politics.ps72.justice_test_of_sovereignty"
      isContested := true },

    { readingId := "R.SE3.PS.72.ESCHATOLOGICAL_MESSIANIC_KINGSHIP"
      sourceId := "SRC.SE3.PS.72.1-14"
      label := "Read with indicative verbs and worldwide scope, the psalm points beyond historical Judean kings to a coming righteous king"
      originalBasis := "Psalm 72:5-11 extends the king's reign as long as the sun and from sea to sea. Because the prefix verbs can be read predictively and no historical monarch in Kings or Psalm 89 matched that scope, later readers took the prayer as a promise of a coming anointed king."
      formalParameterTag := "messianism.ps72.universal_righteous_reign"
      isContested := true },

    { readingId := "R.SE3.PS.89.UNRESOLVED_COVENANT_DISORIENTATION"
      sourceId := "SRC.SE3.PS.89.38-51"
      label := "The speaker confronts YHWH with the ruin of the Davidic monarchy without resolving the complaint inside the poem"
      originalBasis := "MT Psalm 89:39-50 (English 89:38-49) accuses YHWH directly with nēʾartâ bərît ʿabdekā (you have renounced the covenant of your servant) and asks ʾayyēh ḥăsādeykā hāriʾšōnîm (where are your former steadfast loves?), closing Book III without an answering oracle."
      formalParameterTag := "lament.ps89.unresolved_covenant_crisis"
      isContested := true },

    { readingId := "R.SE3.PS.89.CANONICAL_PIVOT_TO_DIVINE_KINGSHIP"
      sourceId := "SRC.SE3.PS.89.38-51"
      label := "Within the five-book arrangement of the Psalter, Psalm 89's lament precedes Book IV's focus on YHWH's own reign"
      originalBasis := "Psalm 89 stands at the end of Book III directly before the prayer attributed to Moses in Psalm 90 and the YHWH-is-king hymns of Psalms 93-99, shifting attention from the fallen earthly throne to YHWH's enduring rule."
      formalParameterTag := "canon.ps89.pivot_from_monarchy_to_yhwh_reign"
      isContested := true },

    { readingId := "R.SE3.PS.94.CRITIQUE_OF_LEGALIZED_OPPRESSION"
      sourceId := "SRC.SE3.PS.94.1-23"
      label := "A throne that creates wrongdoing by enacted statute cannot stand in alliance with God"
      originalBasis := "Psalm 94:20 asks rhetorically hayəḥobrəkā kissēʾ hawwôt yōṣēr ʿāmāl ʿălê-ḥōq (can a throne of ruin be allied with you, one that fashions mischief by statute?), following the charge in 94:6 that these rulers murder the widow, resident alien, and orphan."
      formalParameterTag := "law.ps94.critique_of_legal_positivism"
      isContested := true },

    { readingId := "R.SE3.PS.94.DIVINE_REDRESS_NOT_VIGILANTISM"
      sourceId := "SRC.SE3.PS.94.1-23"
      label := "Calling on the God of acts of redress places vengeance in the hands of the Judge of the earth rather than human retaliators"
      originalBasis := "Psalm 94:1-2 opens with ʾēl-nəqāmôt YHWH (God of acts of redress) paired directly with šōpēṭ hāʾāreṣ (Judge of the earth), appealing for YHWH to repay the arrogant rather than calling the oppressed to take private vengeance."
      formalParameterTag := "justice.ps94.forensic_redress_surrendered_to_god"
      isContested := true },

    { readingId := "R.SE3.PS.103.MERCY_GROUNDED_IN_MORTAL_FRAILTY"
      sourceId := "SRC.SE3.PS.103.8-18"
      label := "YHWH withholds full repayment for sin because he knows human makeup and remembers that mortals are dust"
      originalBasis := "Psalm 103:10 and 103:13-14 state that YHWH has not dealt with us according to our sins and has compassion like a father, giving the reason kî-hûʾ yādaʿ yiṣrēnû zākûr kî-ʿāpār ʾănāḥnû (for he knows our frame; he remembers that we are dust)."
      formalParameterTag := "mercy.ps103.compassion_for_creaturely_dust"
      isContested := false },

    { readingId := "R.SE3.PS.103.COVENANTAL_SCOPE_OF_STEADFAST_LOVE"
      sourceId := "SRC.SE3.PS.103.8-18"
      label := "Repeated phrases naming those who fear YHWH and keep his covenant raise the question of who receives this steadfast love"
      originalBasis := "Psalm 103:11, 13, and 17-18 repeat ʿal-yərēʾāyw (upon those who fear him) and ləšōmərê bərîtô (for those who keep his covenant), standing beside the wider picture of mortal dust in 103:14 and universal rule in 103:19-22."
      formalParameterTag := "covenant.ps103.scope_of_hesed_qualifiers"
      isContested := true },

    { readingId := "R.SE3.PS.109.ENEMY_QUOTATION_HYPOTHESIS"
      sourceId := "SRC.SE3.PS.109.6-15"
      label := "Verses 6-19 can be read as quoting the adversaries' courtroom curses, which verse 20 turns back on the accusers"
      originalBasis := "Psalm 109 shifts from plural enemies in verses 2-5 to a single cursed target in verses 6-19 and returns to plural accusers in verse 20 (zōʾt pəʿullat śōṭənay, this is the wage of my accusers from YHWH), supporting a reading in which the speaker quotes the enemies' own words."
      formalParameterTag := "exegesis.ps109.enemy_curse_quotation"
      isContested := true },

    { readingId := "R.SE3.PS.109.DIRECT_IMPRECATION_ETHICAL_TENSION"
      sourceId := "SRC.SE3.PS.109.6-15"
      label := "Read as the psalmist's own curse, praying that an opponent's children become begging orphans clashes with other biblical norms"
      originalBasis := "Because Hebrew has no quotation marker before verse 6, Psalm 109:9-12 (yihyû-bānāyw yətômîm wəʾištô ʾalmānâ, may his children be orphans and his wife a widow) can be read as the speaker's direct wish, standing in tension with Deuteronomy 24:16, Psalm 68:5, and Matthew 5:44."
      formalParameterTag := "ethics.ps109.intergenerational_curse_tension"
      isContested := true },

    { readingId := "R.SE3.PS.115.MORAL_CONFORMITY_TO_WORSHIPED_OBJECT"
      sourceId := "SRC.SE3.PS.115.1-8"
      label := "Read indicatively, verse 8 states that makers and devotees of lifeless images become as unresponsive as what they trust"
      originalBasis := "After listing mouths, eyes, ears, noses, hands, and feet that cannot act (115:5-7), MT Psalm 115:8 states kəmôhem yihyû ʿōśêhem kōl ʾăšer-bōṭēaḥ bāhem; taking the prefix verb yihyû indicatively yields a statement of outcome (they will become like them)."
      formalParameterTag := "idolatry.ps115.moral_assimilation_diagnosis"
      isContested := true },

    { readingId := "R.SE3.PS.115.POLEMICAL_IMPRECATION_READING"
      sourceId := "SRC.SE3.PS.115.1-8"
      label := "Read jussively, verse 8 voices a wish that idol-makers share the helplessness of the images they trust"
      originalBasis := "LXX Psalm 113:16 renders Hebrew yihyû with the optative homoioi autois genointo (may those who make them become like them), construing the Hebrew prefix form as a jussive wish against idol-makers."
      formalParameterTag := "idolatry.ps115.optative_polemical_wish"
      isContested := true },

    { readingId := "R.SE3.PS.119.RELATIONAL_DELIGHT_IN_TORAH"
      sourceId := "SRC.SE3.PS.119.97-105"
      label := "The speaker treats YHWH's instruction as an object of love, daily study, and practical discernment"
      originalBasis := "Psalm 119:97-104 opens with mâ-ʾāhabtî tôrātekā (how I love your instruction; all day it is my study) and links keeping YHWH's precepts to understanding and hating every false path (119:104)."
      formalParameterTag := "torah.ps119.affective_delight_and_discernment"
      isContested := false },

    { readingId := "R.SE3.PS.119.EPISTEMIC_MODESTY_OF_FOOT_LAMP"
      sourceId := "SRC.SE3.PS.119.97-105"
      label := "Comparing YHWH's word to a foot-lamp images guidance for immediate steps along a dark path"
      originalBasis := "Psalm 119:105 states nēr-ləraglî dəbārekā wəʾôr lintîbātî (your word is a lamp for my foot and a light for my path), using the image of a small oil lamp (LXX lychnos) that lights the ground immediately ahead."
      formalParameterTag := "epistemology.ps119.stepwise_moral_illumination"
      isContested := false },

    { readingId := "R.SE3.PS.137.TRAUMA_SURRENDERED_TO_GOD"
      sourceId := "SRC.SE3.PS.137.1-9"
      label := "Exiles voice raw grief and desire for repayment openly in song and prayer rather than hiding their bitterness"
      originalBasis := "Psalm 137:1-9 moves from weeping by Babylon's waters under captors' mockery (137:1-4) to asking YHWH to remember Edom (137:7) and uttering a harsh repayment beatitude against Babylon (137:8-9) in human speech without presenting verse 9 as a divine command."
      formalParameterTag := "lament.ps137.uncensored_trauma_before_god"
      isContested := true },

    { readingId := "R.SE3.PS.137.MORAL_REJECTION_OF_INFANT_VENGEANCE"
      sourceId := "SRC.SE3.PS.137.1-9"
      label := "Pronouncing a blessing on dashing Babylon's infants against rock states literal wartime retaliation that conflicts with other biblical texts"
      originalBasis := "Psalm 137:9 explicitly uses ʾašrê (blessed/fortunate), wənippēṣ (dashes to pieces), and ʿōlālayik (your infants, LXX ta nēpia sou). Taken literally, this wish for child-killing stands in direct tension with Deuteronomy 24:16, Jonah 4:11, and Luke 6:27-28."
      formalParameterTag := "ethics.ps137.canonical_critique_of_infant_vengeance"
      isContested := true },

    { readingId := "R.SE3.PS.137.PATRISTIC_ALLEGORIZATION_CRITIQUED"
      sourceId := "SRC.SE3.PS.137.1-9"
      label := "Reading Babylon's infants figuratively as newborn sinful thoughts departs from the plain sense of the Hebrew nouns"
      originalBasis := "Early Christian interpreters such as Origen and Augustine read ʿōlālayik figuratively as fledgling sinful thoughts, whereas MT (ʿōlālayik), 11QPs^a, and LXX (ta nēpia sou) all refer literally to the young children of Babylon after Jerusalem's fall."
      formalParameterTag := "hermeneutics.ps137.allegorical_evasion_critique"
      isContested := true },

    { readingId := "R.SE3.PS.146.ANTI_IDOLATROUS_POLITICAL_REALISM"
      sourceId := "SRC.SE3.PS.146.3-9"
      label := "Mortal nobles and rulers cannot provide lasting rescue because their breath departs and their plans perish"
      originalBasis := "Psalm 146:3-4 commands ʾal-tibṭəḥû bindîbîm bəben-ʾādām šeʾên lô təšûʿâ (do not trust in nobles, in a mortal in whom there is no deliverance), giving mortality and perishing plans as the direct reason."
      formalParameterTag := "politics.ps146.mortal_ruler_trust_prohibition"
      isContested := false },

    { readingId := "R.SE3.PS.146.CREATOR_SOLIDARITY_WITH_MARGINALIZED"
      sourceId := "SRC.SE3.PS.146.3-9"
      label := "The Maker of heaven and earth is praised specifically for upholding the oppressed, hungry, prisoners, and vulnerable"
      originalBasis := "Psalm 146:6-9 moves directly from Maker of heaven and earth to concrete participles: executing justice for the oppressed (ʿōśeh mišpāṭ lāʿăšûqîm), giving bread to the hungry, freeing prisoners, opening blind eyes, and guarding resident aliens, orphans, and widows (gērîm, yātôm, ʾalmānâ)."
      formalParameterTag := "justice.ps146.creator_liberation_catalog"
      isContested := false },

    -- =========================================================================
    -- III. Proverbs Readings
    -- =========================================================================
    { readingId := "R.SE3.PROV.3.EPISTEMIC_HUMILITY_NOT_ANTI_INTELLECTUALISM"
      sourceId := "SRC.SE3.PROV.3.5-12"
      label := "Not leaning on one's own understanding rejects self-sufficiency without dismissing understanding itself"
      originalBasis := "Proverbs 3:5 warns wəʾel-bînātəkā ʾal-tiššāʿēn (do not lean on your own understanding) and 3:7 warns against being wise in one's own eyes, while Proverbs 3:13 immediately uses the same noun bînâ to praise the person who gains understanding."
      formalParameterTag := "epistemology.prov3.humility_without_fideism"
      isContested := true },

    { readingId := "R.SE3.PROV.3.DISCIPLINE_VS_SUFFERING_MISATTRIBUTION"
      sourceId := "SRC.SE3.PROV.3.5-12"
      label := "Parental reproof expresses loving correction, though MT and LXX vocalize 3:12b differently and Job limits applying it to every affliction"
      originalBasis := "Proverbs 3:11-12 links mûsar YHWH (YHWH's discipline) with love; MT vocalizes wkʾb as ûkəʾāb (as a father delights in a son), whereas LXX reads yakʾîb (scourges, mastigoi, cited in Hebrews 12:6). Compare Job 5:17 and 42:7, where Eliphaz misuses the same saying against Job."
      formalParameterTag := "theodicy.prov3.formative_reproof_limits"
      isContested := true },

    { readingId := "R.SE3.PROV.6.EPISTEMIC_AND_SOCIAL_ABOMINATIONS"
      sourceId := "SRC.SE3.PROV.6.16-19"
      label := "Arrogance, lying, perjury, and inciting strife stand alongside shedding innocent blood as things YHWH hates"
      originalBasis := "Proverbs 6:16-19 groups haughty eyes, a lying tongue (ləšôn šāqer), a false witness (ʿēd šāqer), and one who sends out quarrels (məšallēaḥ mədānîm) together with hands that shed innocent blood (yādayim šōpəkôt dām-nāqî) under the single label tôʿēbâ (abomination)."
      formalParameterTag := "ethics.prov6.deceit_and_discord_abominations"
      isContested := false },

    { readingId := "R.SE3.PROV.6.CLIMAX_ON_FACTIONAL_STRIFE"
      sourceId := "SRC.SE3.PROV.6.16-19"
      label := "The six-and-seven proverb structure places sowing discord among brothers in the climactic final slot"
      originalBasis := "Proverbs 6:16 opens with šeš ... wəšebaʿ (six ... and seven), a graded Hebrew numerical pattern that moves through six body-part and speech offenses to conclude on ûməšallēaḥ mədānîm bên ʾaḥîm (sowing discord among brothers) in 6:19."
      formalParameterTag := "community.prov6.seventh_abomination_discord"
      isContested := false },

    { readingId := "R.SE3.PROV.11.METROLOGY_AS_MORAL_THEOLOGY"
      sourceId := "SRC.SE3.PROV.11.1"
      label := "Applying 'abomination' and 'delight' to market weights treats commercial honesty as directly accountable to YHWH"
      originalBasis := "Proverbs 11:1 states mōʾzənê mirmâ tôʿăbat YHWH wəʾeben šəlēmâ rəṣônô (deceitful scales are an abomination to YHWH, but a full stone weight is his delight), using rāṣôn, a noun regularly applied to acceptable sacrifices, for accurate trade weights."
      formalParameterTag := "economics.prov11.honest_scales_sacred_integrity"
      isContested := false },

    { readingId := "R.SE3.PROV.12.ANIMAL_WELFARE_RIGHTEOUSNESS"
      sourceId := "SRC.SE3.PROV.12.10"
      label := "Attentiveness to the physical needs of domestic animals marks the conduct of a righteous person"
      originalBasis := "Proverbs 12:10a states yôdēaʿ ṣaddîq nepeš bəhemtô (a righteous person knows the life and appetite of his animal), using nepeš for the animal's bodily needs; LXX renders yôdēaʿ explicitly as oiktirei (has compassion on)."
      formalParameterTag := "creation.prov12.animal_welfare_stewardship"
      isContested := false },

    { readingId := "R.SE3.PROV.12.ASYMMETRIC_POWER_CHARACTER_TEST"
      sourceId := "SRC.SE3.PROV.12.10"
      label := "The second line contrasts attentive care with the wicked, whose very mercies are harsh"
      originalBasis := "Proverbs 12:10b states wəraḥămê rəšāʿîm ʾakzārî (but the compassions of the wicked are cruel), juxtaposing yôdēaʿ (attending to a dependent animal) with professed pity that still inflicts cruelty."
      formalParameterTag := "ethics.prov12.power_over_dependent_creatures"
      isContested := false },

    { readingId := "R.SE3.PROV.13.ANCIENT_CORPORAL_PEDAGOGY_CONTEXT"
      sourceId := "SRC.SE3.PROV.13.24"
      label := "In its ancient household setting, the proverb pairs physical correction with early, attentive parental care"
      originalBasis := "Proverbs 13:24 links ḥôśēk šibṭô (withholding his rod) with neglect and pairs loving a son with šiḥărô mûsār (seeking discipline for him early), alongside other rod sayings in Proverbs 22:15 and 23:13-14."
      formalParameterTag := "pedagogy.prov13.ancient_corporal_context"
      isContested := true },

    { readingId := "R.SE3.PROV.13.METONYMIC_AUTHORITY_AND_FORMATION"
      sourceId := "SRC.SE3.PROV.13.24"
      label := "Parallelism between šēbeṭ (staff/rod) and mûsār (discipline) allows reading the rod as a figure for active training"
      originalBasis := "Proverbs 13:24 sets šibṭô in poetic parallel to mûsār (instruction/discipline, LXX paideuei). Because šēbeṭ can signify guidance or authority (compare Psalm 23:4) and Proverbs mostly urges verbal teaching, some readers take the rod as metonymy for consistent discipline."
      formalParameterTag := "pedagogy.prov13.metonymic_guidance_discipline"
      isContested := true },

    { readingId := "R.SE3.PROV.13.CHILD_PROTECTION_HARM_CRITIQUE"
      sourceId := "SRC.SE3.PROV.13.24"
      label := "Reading the proverb as an unrestricted warrant for harsh beating conflicts with other biblical limits on parental anger"
      originalBasis := "Proverbs 13:24 binds discipline to love (ʾōhăbô) and diligent training (mûsār) rather than wrathful injury; readers also weigh it alongside instructions forbidding fathers to provoke or embitter children (Ephesians 6:4; Colossians 3:21)."
      formalParameterTag := "ethics.prov13.anti_abuse_safeguard_critique"
      isContested := true },

    { readingId := "R.SE3.PROV.17.SYMMETRIC_FORENSIC_IMPARTIALITY"
      sourceId := "SRC.SE3.PROV.17.15"
      label := "Acquitting the guilty and condemning the innocent are both equally called an abomination to YHWH"
      originalBasis := "Proverbs 17:15 pairs the mirror-image Hiphil courtroom participles maṣdîq rāšāʿ (acquitting the guilty) and ûmaršîaʿ ṣaddîq (condemning the righteous) and concludes with tôʿăbat YHWH gam-šənêhem (both of them alike are an abomination to YHWH)."
      formalParameterTag := "law.prov17.symmetric_error_abomination"
      isContested := false },

    { readingId := "R.SE3.PROV.17.JUSTIFICATION_THEOLOGICAL_TENSION"
      sourceId := "SRC.SE3.PROV.17.15"
      label := "Condemning whoever declares the wicked righteous sits in direct verbal contrast with Romans 4:5"
      originalBasis := "Proverbs 17:15a explicitly condemns maṣdîq rāšāʿ (the one who declares the wicked righteous; LXX hos dikaion krinei ton adikon), wording that stands in sharp verbal tension with Paul's description of God as justifying the ungodly (dikaiounta ton asebē) in Romans 4:5."
      formalParameterTag := "soteriology.prov17.forensic_grace_tension"
      isContested := true },

    { readingId := "R.SE3.PROV.18.ADVERSARIAL_CROSS_EXAMINATION"
      sourceId := "SRC.SE3.PROV.18.13,17"
      label := "The first speaker in a dispute seems right until the opposing party comes and questions him"
      originalBasis := "Proverbs 18:17 states ṣaddîq hāriʾšôn bərîbô ûbāʾ-rēʿēhû waḥăqārô (the first in his lawsuit appears right, then his opponent comes and examines him), noting how an untested first account can mislead until cross-examination."
      formalParameterTag := "epistemology.prov18.adversarial_cross_examination"
      isContested := false },

    { readingId := "R.SE3.PROV.18.DELIBERATIVE_LISTENING_DISCIPLINE"
      sourceId := "SRC.SE3.PROV.18.13,17"
      label := "Giving an answer before listening is labeled folly and disgrace"
      originalBasis := "Proverbs 18:13 states mēšîb dābār bəṭerem yišmāʿ ʾiwwelet hîʾ-lô ûkəlimmâ (one who returns an answer before he hears, it is folly and shame to him), making hearing the matter out the precondition for a sound reply."
      formalParameterTag := "epistemology.prov18.listen_before_verdict"
      isContested := false },

    { readingId := "R.SE3.PROV.22.ANTI_EXPLOITATION_IN_GATE_COURTS"
      sourceId := "SRC.SE3.PROV.22.22-23"
      label := "A person's poverty is stated as the direct reason not to rob him or crush him in the city-gate court"
      originalBasis := "Proverbs 22:22 repeats the adjective dal (ʾal-tigzol-dāl kî dal-hûʾ, do not rob the poor because he is poor) and forbids crushing the afflicted baššāʿar (in the city gate, LXX en pylais), where elders adjudicated local disputes."
      formalParameterTag := "justice.prov22.gate_court_anti_exploitation"
      isContested := false },

    { readingId := "R.SE3.PROV.22.DIVINE_APPELLATE_ADVOCACY"
      sourceId := "SRC.SE3.PROV.22.22-23"
      label := "YHWH takes up the legal case of the exploited poor and despoils their despoilers"
      originalBasis := "Proverbs 22:23 supplies the ground for verse 22 with kî-YHWH yārîb rîbām wəqābaʿ ʾet-qōbəʿêhem nāpeš (for YHWH will plead their lawsuit and despoil the life of those who despoil them)."
      formalParameterTag := "justice.prov22.yhwh_appellate_advocate"
      isContested := false },

    { readingId := "R.SE3.PROV.24.POSITIVE_DUTY_OF_RESCUE"
      sourceId := "SRC.SE3.PROV.24.11-12"
      label := "Holding back from rescuing people led to death and pleading ignorance fails before the one who weighs hearts"
      originalBasis := "Proverbs 24:11-12 opens with the imperative haṣṣēl (rescue those taken to death) and rejects the excuse hēn lōʾ-yādaʿnû zeh (look, we did not know this), asking whether tōkēn libbôt (the one who weighs hearts) does not discern it and repay each person by his deeds."
      formalParameterTag := "ethics.prov24.bystander_rescue_obligation"
      isContested := false },

    { readingId := "R.SE3.PROV.24.JUDICIAL_RAILROADING_INTERVENTION"
      sourceId := "SRC.SE3.PROV.24.11-12"
      label := "Placed near warnings against partiality in judgment, the command calls for intervening against wrongful executions"
      originalBasis := "Proverbs 24:11 names ləquḥîm lammāwet ûmāṭîm lahereg (those taken to death and stumbling to slaughter) in a collection that soon condemns partiality toward the wicked in court (Proverbs 24:23-25); LXX clarifies ʾim-taḥśôk as a direct command not to hold back."
      formalParameterTag := "law.prov24.halt_wrongful_execution"
      isContested := false },

    { readingId := "R.SE3.PROV.25.RESTORATIVE_SHAME_ENEMY_CARE"
      sourceId := "SRC.SE3.PROV.25.21-22"
      label := "Giving bread and water to a needy enemy can be read as prompting burning remorse and reconciliation"
      originalBasis := "Proverbs 25:21-22 commands feeding a hungry enemy and giving drink to a thirsty one, adding geḥālîm ʾattâ ḥōteh ʿal-rōʾšô (you will heap live coals on his head). Compared with an Egyptian rite of carrying coals in penitence and with Romans 12:20-21, the image can signify stinging shame that turns an enemy around."
      formalParameterTag := "ethics.prov25.restorative_enemy_care"
      isContested := true },

    { readingId := "R.SE3.PROV.25.DEFERRED_DIVINE_JUDGMENT_READING"
      sourceId := "SRC.SE3.PROV.25.21-22"
      label := "The coals image can also be read as leaving heightened divine judgment to YHWH while refraining from personal revenge"
      originalBasis := "In Hebrew poetry burning coals (geḥālîm) elsewhere depict YHWH's fiery judgment on wrongdoers (Psalm 18:13; 140:10). Coupled with waYHWH yəšallem-lāk (and YHWH will repay you, 25:22b), the clause can mean that kindness leaves judgment on an unrepentant enemy to YHWH."
      formalParameterTag := "ethics.prov25.non_retaliation_deferred_judgment"
      isContested := true },

    { readingId := "R.SE3.PROV.30.ETHIC_OF_MATERIAL_SUFFICIENCY"
      sourceId := "SRC.SE3.PROV.30.7-9"
      label := "Agur asks for allotted daily bread to avoid the distinct dangers of excess wealth and severe want"
      originalBasis := "Proverbs 30:8-9 pairs rēʾš wāʿōšer ʾal-titten-lî (give me neither poverty nor riches) with haṭrîpēnî leḥem ḥuqqî (feed me the bread of my allotted portion; LXX what is needed and sufficient), expressing a petition echoed in Matthew 6:11."
      formalParameterTag := "economics.prov30.daily_sufficiency_ethic"
      isContested := false },

    { readingId := "R.SE3.PROV.30.STRUCTURAL_REALISM_ABOUT_POVERTY"
      sourceId := "SRC.SE3.PROV.30.7-9"
      label := "The prayer treats both affluence and destitution as concrete occasions for moral failure"
      originalBasis := "Proverbs 30:9 states two parallel risks introduced by pen (lest): being full and denying YHWH (who is YHWH?), and being impoverished (ʾiwwārēš), stealing, and profaning the name of God."
      formalParameterTag := "anthropology.prov30.poverty_and_wealth_hazards"
      isContested := false },

    -- =========================================================================
    -- IV. Ecclesiastes Readings
    -- =========================================================================
    { readingId := "R.SE3.ECCL.4.UNVARNISHED_STRUCTURAL_LAMENT"
      sourceId := "SRC.SE3.ECCL.4.1-3"
      label := "Qoheleth reports directly that coercive power lies with oppressors while victims have no comforter"
      originalBasis := "Ecclesiastes 4:1 repeats wəʾên lāhem mənaḥēm (and they have no comforter) twice around the clause ûmiyyad ʿōšəqêhem kōaḥ (and from the hand of their oppressors is power), describing unredressed oppression under the sun without offering a comforting rescue."
      formalParameterTag := "justice.eccl4.uncomforted_oppression_realism"
      isContested := true },

    { readingId := "R.SE3.ECCL.4.ANTI_NATAL_DESPAIR_DIALECTIC"
      sourceId := "SRC.SE3.ECCL.4.1-3"
      label := "Calling the dead and unborn better off than the living sits in sharp contrast with Qoheleth's later praise of life"
      originalBasis := "Ecclesiastes 4:2-3 states wəṭôb miššənêhem ʾēt ʾăšer-ʿăden lōʾ hāyâ (better than both is the one who has not yet been and has not seen the evil deeds done under the sun), a verdict juxtaposed later in the same book with 9:4 (a living dog is better than a dead lion) and 9:7-10."
      formalParameterTag := "theodicy.eccl4.despair_in_canonical_dialectic"
      isContested := true },

    { readingId := "R.SE3.ECCL.5.EPISTEMIC_RESTRAINT_IN_WORSHIP"
      sourceId := "SRC.SE3.ECCL.5.1-7"
      label := "Drawing near to listen and keeping words few matches the distance between God in heaven and mortals on earth"
      originalBasis := "MT Ecclesiastes 4:17-5:1 (English 5:1-2) ranks drawing near to listen (qārôb lišmōaʿ) above the sacrifice of fools and grounds verbal restraint directly in kî hāʾĕlōhîm baššāmayim wəʾattâ ʿal-hāʾāreṣ (for God is in heaven and you are on earth)."
      formalParameterTag := "worship.eccl5.reverent_verbal_restraint"
      isContested := false },

    { readingId := "R.SE3.ECCL.5.BINDING_VOW_INTEGRITY"
      sourceId := "SRC.SE3.ECCL.5.1-7"
      label := "Making a vow is optional, yet once spoken it must be fulfilled without delay or excuses"
      originalBasis := "MT Ecclesiastes 5:3-5 (English 5:4-6) states that it is better not to vow than to vow and not pay, commands ʾal-təʾaḥēr ləšalləmô (do not delay to pay it), and warns against telling the messenger that the pledge was a slip (šəgāgâ)."
      formalParameterTag := "ethics.eccl5.voluntary_vow_fidelity"
      isContested := false },

    { readingId := "R.SE3.ECCL.5.CYNICAL_BUREAUCRATIC_REALISM"
      sourceId := "SRC.SE3.ECCL.5.8-12"
      label := "The stacked tiers of high officials can be read as an administrative chain protecting mutual extortion"
      originalBasis := "MT Ecclesiastes 5:7 (English 5:8) explains oppression of the poor in the province (bammədînâ) with kî gābōah mēʿal gābōah šōmēr ûgəbōhîm ʿălêhem (for a high official watches over a high official, and higher ones are over them), which can describe officials shielding and extracting from each tier below."
      formalParameterTag := "politics.eccl5.entrenched_bureaucratic_extortion"
      isContested := true },

    { readingId := "R.SE3.ECCL.5.HIGHER_DIVINE_OVERSIGHT"
      sourceId := "SRC.SE3.ECCL.5.8-12"
      label := "The same verse can be read as asserting that higher authorities, and ultimately God, watch over corrupt officials"
      originalBasis := "Because the participle šōmēr can mean keep watch over for accountability and the plural ûgəbōhîm ʿălêhem (higher ones above them) can be construed as an intensive plural pointing to God, some readers hear a reminder of superior oversight over provincial rulers."
      formalParameterTag := "providence.eccl5.divine_oversight_above_officials"
      isContested := true },

    { readingId := "R.SE3.ECCL.7.CRITIQUE_OF_SELF_RIGHTEOUS_RIGORISM"
      sourceId := "SRC.SE3.ECCL.7.15-18"
      label := "The reflexive verb in 7:16 can target pretentious displays of righteousness and wisdom rather than genuine fidelity"
      originalBasis := "Ecclesiastes 7:16 pairs ʾal-təhî ṣaddîq harbēh (do not be overly righteous) with the reflexive Hithpael ʾal-titḥakkam (do not act overly wise), and 7:18 resolves the counsel with yərēʾ ʾĕlōhîm (the one who fears God comes through both)."
      formalParameterTag := "wisdom.eccl7.anti_self_righteous_rigorism"
      isContested := true },

    { readingId := "R.SE3.ECCL.7.PRAGMATIC_MODERATION_TENSION"
      sourceId := "SRC.SE3.ECCL.7.15-18"
      label := "Read plainly as a warning against excess righteousness after verse 15, the saying clashes with wholehearted Torah devotion"
      originalBasis := "Ecclesiastes 7:15 reports seeing a righteous person perish in his righteousness, and 7:16-17 follow directly with ʾal-təhî ṣaddîq harbēh ... lāmmâ tiššômēm (why ruin yourself?) beside do not be overly wicked, a counsel of caution that sits in tension with commands to wholehearted obedience."
      formalParameterTag := "ethics.eccl7.pragmatic_moderation_tension"
      isContested := true },

    { readingId := "R.SE3.ECCL.8.DIALECTICAL_FAITH_AMID_DELAYED_JUSTICE"
      sourceId := "SRC.SE3.ECCL.8.11-14"
      label := "Qoheleth holds both reverence for God and observed inversion of outcomes together without purporting to resolve the gap"
      originalBasis := "Ecclesiastes 8:11-14 states that delayed execution of a sentence (pitgām) emboldens wrongdoing, affirms yihyeh-ṭṭôb ləyirʾê hāʾĕlōhîm (it will be well for those who fear God, 8:12b), and immediately calls the inverted outcomes of righteous and wicked people hebel (vapor/enigma, 8:14)."
      formalParameterTag := "theodicy.eccl8.dialectical_reverence_under_delay"
      isContested := true },

    { readingId := "R.SE3.ECCL.8.IRONIZED_ORTHODOXY_READING"
      sourceId := "SRC.SE3.ECCL.8.11-14"
      label := "Verses 8:12b-13 can be read as citing a traditional maxim only to contrast it sharply with lived facts in verse 14"
      originalBasis := "In Ecclesiastes 8:12b-14 the formula kî gam-yôdēaʿ ʾānî (though I also know that it will be well for those who fear God) is followed without transition by yēš-hebel (there is an absurdity done on earth) in 8:14, where righteous people receive what wicked deeds deserve."
      formalParameterTag := "wisdom.eccl8.ironized_traditional_retribution"
      isContested := true },

    { readingId := "R.SE3.ECCL.9.CREATION_GIFT_THEOLOGY"
      sourceId := "SRC.SE3.ECCL.9.7-10"
      label := "Daily bread, wine, marriage, and diligent work are commanded as good portions already approved by God"
      originalBasis := "Ecclesiastes 9:7-10 grounds its imperatives to eat with joy, drink with a glad heart, enjoy life with a loved wife, and work with all one's strength in the clause kî kəbār rāṣâ hāʾĕlōhîm ʾet-maʿăśeykā (for God has already approved your works; LXX eudokēsen)."
      formalParameterTag := "creation.eccl9.sanctified_ordinary_joy"
      isContested := true },

    { readingId := "R.SE3.ECCL.9.MORTAL_HORIZON_CARPE_DIEM"
      sourceId := "SRC.SE3.ECCL.9.7-10"
      label := "The closing statement that no work or knowledge exists in Sheol bounds this urgency within mortal life"
      originalBasis := "Ecclesiastes 9:10b states kî ʾên maʿăśeh wəḥešbôn wədaʿat wəḥokmâ bišʾôl (for there is no work, reckoning, knowledge, or wisdom in Sheol where you are going), a mortal horizon that stands in tension with Daniel 12:2 and later resurrection texts."
      formalParameterTag := "eschatology.eccl9.sheol_silence_mortal_horizon"
      isContested := true },

    -- =========================================================================
    -- V. Song of Songs Readings
    -- =========================================================================
    { readingId := "R.SE3.SONG.1.DARK_AND_LOVELY_AFFIRMATION"
      sourceId := "SRC.SE3.SONG.1.5-6"
      label := "Reading Hebrew waw coordinatively ('dark and lovely') pairs her sun-darkened skin directly with beauty"
      originalBasis := "MT Song of Songs 1:5 reads šəḥôrâ ʾănî wənāʾwâ (I am dark and lovely), rendered with coordinating kai in LXX (melaina eimi kai kalē), and places dark tents of Kedar in direct poetic parallel to Solomon's curtains."
      formalParameterTag := "dignity.song1.dark_and_lovely_affirmation"
      isContested := true },

    { readingId := "R.SE3.SONG.1.DEFENSIVE_ADVERSATIVE_READING"
      sourceId := "SRC.SE3.SONG.1.5-6"
      label := "Reading Hebrew waw adversatively ('dark yet lovely') highlights her pushback against staring over outdoor vineyard work"
      originalBasis := "Jerome's Latin Vulgate renders wənāʾwâ with adversative sed (nigra sum sed formosa), and Song of Songs 1:6 immediately adds ʾal-tirʾûnî (do not stare at me) because the sun scorched her while her angry brothers set her to tend the vineyards."
      formalParameterTag := "social.song1.labor_prejudice_pushback"
      isContested := true },

    { readingId := "R.SE3.SONG.2.CONSENT_AND_UNCOERCED_TIMING"
      sourceId := "SRC.SE3.SONG.2.7"
      label := "The oath treats love as something that must not be forced before its own willing readiness"
      originalBasis := "Song of Songs 2:7 uses the prohibitive oath ʾim-tāʿîrû wəʾim-təʿôrərû ʾet-hāʾahăbâ ʿad šetteḥpāṣ (do not stir up or awaken love until it pleases), making feminine love itself the subject of the verb ḥāpēṣ (to desire or please)."
      formalParameterTag := "ethics.song2.uncoerced_relational_pacing"
      isContested := true },

    { readingId := "R.SE3.SONG.2.CHASTITY_AND_PRIVACY_RESTRAINT"
      sourceId := "SRC.SE3.SONG.2.7"
      label := "Placed right after an embrace, the refrain can warn bystanders either against premature arousal or against disturbing the lovers"
      originalBasis := "Song of Songs 2:7 (repeated at 3:5 and 8:4) addresses the daughters of Jerusalem immediately after the embrace described in 2:6, allowing readers to hear either caution about timing or a charge to leave the lovers undisturbed."
      formalParameterTag := "wisdom.song2.restraint_and_privacy_adjuration"
      isContested := true },

    { readingId := "R.SE3.SONG.2.SYMMETRICAL_EMBODIED_MUTUALITY"
      sourceId := "SRC.SE3.SONG.2.10-16"
      label := "The spring song concludes with an exact two-way declaration of mutual belonging between the two lovers"
      originalBasis := "After the springtime call to come away (2:10-13), Song of Songs 2:16 states dôdî lî waʾănî lô (my beloved is mine and I am his), using balanced possessive prepositional phrases that give neither speaker sole ownership over the other."
      formalParameterTag := "creation.song2.symmetrical_erotic_mutuality"
      isContested := true },

    { readingId := "R.SE3.SONG.2.COVENANTAL_ALLEGORICAL_RECEPTION"
      sourceId := "SRC.SE3.SONG.2.10-16"
      label := "Jewish and Christian interpreters have also heard the mutual formula alongside covenant belonging language"
      originalBasis := "The reciprocal syntax of Song of Songs 2:16 (dôdî lî waʾănî lô) resembles the Hebrew covenant formula pairing God and Israel (you shall be my people and I will be your God in Jeremiah 31:33 and Hosea 2:23), which encouraged figurative readings alongside the plain love lyric."
      formalParameterTag := "hermeneutics.song2.covenantal_allegorical_resonance"
      isContested := true },

    { readingId := "R.SE3.SONG.4.AFFIRMATIVE_EMBODIMENT_WONDER"
      sourceId := "SRC.SE3.SONG.4.1-7"
      label := "The descriptive poem praises the beloved's physical beauty from head to breast as whole and without flaw"
      originalBasis := "Song of Songs 4:1-7 opens and closes with yāpâ (beautiful) and ends with kullāk yāpâ raʿyātî ûmûm ʾên bāk (all of you is beautiful, my companion, and there is no blemish in you), matched later by the woman's physical praise of him in 5:10-16."
      formalParameterTag := "creation.song4.affirmative_body_theology"
      isContested := true },

    { readingId := "R.SE3.SONG.4.ECCLESIAL_PURITY_ALLEGORY"
      sourceId := "SRC.SE3.SONG.4.1-7"
      label := "Later Christian readers applied 'without blemish' to communal purity, distinct from the poem's literal human address"
      originalBasis := "LXX Song of Songs 4:7 translates ûmûm ʾên bāk as kai mōmos ouk estin en soi (and there is no blemish in you), vocabulary echoed for the church in Ephesians 5:27 (amōmos), whereas the Hebrew passage itself addresses a human beloved in a descriptive love poem."
      formalParameterTag := "hermeneutics.song4.ecclesial_purity_reception"
      isContested := true },

    { readingId := "R.SE3.SONG.5.GENDERED_VULNERABILITY_AND_STREET_VIOLENCE"
      sourceId := "SRC.SE3.SONG.5.2-8"
      label := "The poem recounts physical assault by the city watchmen against a woman searching the streets at night"
      originalBasis := "Song of Songs 5:7 states abruptly hikkûnî pəṣāʿûnî nāśəʾû ʾet-rədîdî mēʿālay (they struck me, they wounded me, they took off my wrap from me; LXX epataxan me, etraumatisan me), yet she continues speaking publicly to the daughters of Jerusalem in 5:8-16."
      formalParameterTag := "social.song5.watchmen_assault_and_female_agency"
      isContested := true },

    { readingId := "R.SE3.SONG.5.DREAM_ANXIETY_SYMBOLISM"
      sourceId := "SRC.SE3.SONG.5.2-8"
      label := "Opened by 'I slept, but my heart was awake', the night search can be read as an anxious dream sequence"
      originalBasis := "Song of Songs 5:2 introduces the scene with ʾănî yəšēnâ wəlibbî ʿēr (I was sleeping, but my heart was awake), a framing clause that leads some readers to view the vanished beloved and the watchmen's attack as a dream of loss rather than a literal street report."
      formalParameterTag := "literary.song5.dream_anxiety_sequence"
      isContested := true },

    { readingId := "R.SE3.JOB.38.4-5.MEASURED_FOUNDATION"
      sourceId := "SRC.SE3.JOB.38.4-5"
      label := "Job 38:4-5 frames creation in architectural measurement vocabulary beyond Job's vantage point"
      originalBasis := "The questions pair bəyāsədî-ʾāreṣ ('when I founded the earth'), məmaddehā ('her measurements'), and qāw ('measuring line') to contrast creaturely observation with founding authority."
      formalParameterTag := "creation.job38.architectural_measurement"
      isContested := false },
    { readingId := "R.SE3.JOB.38.33.HEAVENLY_ORDINANCES_AND_RULE"
      sourceId := "SRC.SE3.JOB.38.33"
      label := "Job 38:33 uses חֻקּוֹת שָׁמָיִם for the appointed order of the heavens governing earth"
      originalBasis := "Job 38:33 asks whether Job knows חֻקּוֹת שָׁמָיִם ('ordinances of heaven') or sets its rule (mišṭārô) upon the earth."
      formalParameterTag := "creation.job38.ordinances_of_heaven"
      isContested := false },
    { readingId := "R.SE3.PS.147.4-5.MISPAR_REVERSAL"
      sourceId := "SRC.SE3.PS.147.4-5"
      label := "Psalm 147:4-5 repeats mispar to contrast numbered stars with unnumbered divine understanding"
      originalBasis := "Verse 4 states môneh mispār lakkôkābîm ('counting a number for the stars') and v. 5 immediately reverses the same noun in litbûnātô ʾên mispār ('to his understanding there is no number')."
      formalParameterTag := "creation.ps147.counted_stars_unnumbered_understanding"
      isContested := false },
    { readingId := "R.SE3.PS.148.6.FIXED_DECREE_CLAUSE_BOUNDARY"
      sourceId := "SRC.SE3.PS.148.6"
      label := "Psalm 148:6 places ləʿôlām in the first colon and begins the second with ḥoq-nātan"
      originalBasis := "WLC's athnach divides wayyaʿămîdēm lāʿad ləʿôlām ('he established them forever') from ḥoq-nātan wəlōʾ yaʿăbôr ('he gave a decree and it shall not pass away')."
      formalParameterTag := "creation.ps148.fixed_decree_not_passing"
      isContested := false }
  ]

/-- Every source ID in `se3WisdomPsalmsSources` is non-empty and unique. -/
theorem se3WisdomPsalmsSources_valid : sourceIdsValid se3WisdomPsalmsSources = true := by
  decide

/-- Every reading in `se3WisdomPsalmsReadings` has a unique non-empty ID and resolves to a
source in `se3WisdomPsalmsSources`. -/
theorem se3WisdomPsalmsReadings_valid :
    readingsValid se3WisdomPsalmsSources se3WisdomPsalmsReadings = true := by
  decide

/-- Exact counts of primary passages and reading options. -/
theorem se3WisdomPsalmsSources_count : se3WisdomPsalmsSources.length = 56 ∧ se3WisdomPsalmsReadings.length = 106 := by
  decide

end DDF.Sources
