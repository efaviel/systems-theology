import DDF.Sources.Schema

/-!
# Old Testament Wisdom and Prophetic Sources and Readings

Primary Hebrew and Biblical Aramaic anchors from Job, Psalms, Proverbs,
Ecclesiastes, Song of Songs, and the Major and Minor Prophets, paired with
explicit multi-sided `ReadingOption` bridges.

Passage labels use standard English verse numbering; where Masoretic or
Septuagint verse numbering differs, the textual witness notes give the exact
MT or LXX locus. Pointed excerpts follow the Westminster Leningrad Codex
tradition (BHS / MT) with cantillation accents omitted. Transliteration
distinguishes aleph (`ʾ`) from ayin (`ʿ`), marks long vowels, and represents
the Tetragrammaton as `YHWH`. Qumran comparisons follow the Discoveries in the
Judaean Desert editions (`1QIsa^a`, `11QPs^a`, `4QLam`, `1QpHab`, `MurXII`).
-/

namespace DDF.Sources

namespace InternalScriptureOTWisdomProphets1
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

end InternalScriptureOTWisdomProphets1
open InternalScriptureOTWisdomProphets1

/-- Forty-five Hebrew and Aramaic primary anchors across Old Testament Wisdom
and Prophetic literature. -/
def otWisdomProphetsSources : List SourceRecord :=
  [
    -- =========================================================================
    -- I. Job (5 anchors)
    -- =========================================================================
    anchor "SRC.OT.WP.JOB.1.6-12" "Job" "1:6-12"
      "Heavenly assembly and disinterested devotion" .hebrew
      "הַחִנָּם יָרֵא אִיּוֹב אֱלֹהִים"
      "haḥinnām yārēʾ ʾiyyôb ʾĕlōhîm"
      [lexical "חִנָּם" "ḥinnām"
          "Adverb with interrogative prefix ha-. It frames the question of whether Job fears \
           God for nothing or only for material reward."
          ["for nothing", "without reward", "gratuitously"],
       lexical "שָׂטָן" "śāṭān"
          "Masculine singular noun with definite article (haśśāṭān) in Job 1:6-12, naming an \
           adversarial court function rather than a proper name."
          ["adversary", "accuser", "prosecutor"],
       lexical "יָרֵא" "yārēʾ"
          "Qal perfect, third masculine singular stative verb with Job as subject and God as \
           direct object."
          ["fear", "revere", "stand in awe of"]]
      [mtWitness "Job 1:6-12"
          "The adversary challenges Job's devotion by pointing to God's protective hedge; Job \
           1:11 employs the euphemistic Piel of bārak (bless) for cursing God to his face."
          "Consonantal and vocalized Hebrew are stable; the scope of heavenly permission raises \
           enduring interpretive questions.",
       witness "LXX, Job 1:6-12"
          "Renders haśśāṭān as ho diabolos (the slanderer) and haḥinnām as mē dōrean (not for \
           nothing)."
          "Early witness highlighting the adversarial role and the question of unpaid devotion."]
      "Prose frame narrative and heavenly council scene"
      "The narrator discloses a celestial dispute unknown to Job on earth, setting up the \
       book's inquiry into suffering without prior guilt.",

    anchor "SRC.OT.WP.JOB.13.15" "Job" "13:15"
      "Fidelity and courtroom defense before the Almighty" .hebrew
      "הֵן יִקְטְלֵנִי לֹא אֲיַחֵל אַךְ־דְּרָכַי אֶל־פָּנָיו אוֹכִיחַ"
      "hēn yiqṭəlēnî lōʾ ʾăyaḥēl ʾak-dərākay ʾel-pānāyw ʾôkîaḥ"
      [lexical "יָחַל" "yāḥal"
          "Piel imperfect, first common singular (ʾăyaḥēl). Its sense pivots directly on the \
           preceding Ketiv negative particle lōʾ versus Qere prepositional pronoun lô."
          ["wait", "hope", "expect"],
       lexical "יָכַח" "yākaḥ"
          "Hiphil imperfect, first common singular (ʾôkîaḥ) in the second colon. Job insists \
           on arguing the integrity of his ways before God's face."
          ["argue a case", "defend", "vindicate"],
       lexical "קָטַל" "qāṭal"
          "Qal imperfect, third masculine singular with first singular object suffix \
           (yiqṭəlēnî), naming the extreme risk of confronting God."
          ["slay", "kill"]]
      [mtWitness "Job 13:15"
          "Classic Ketiv/Qere crux: the written consonants (Ketiv) read lōʾ (not: I have no \
           hope), while the marginal reading (Qere) reads lô (for him: yet will I hope in him)."
          "Both readings preserve the defiant resolve in the second half to defend Job's ways \
           to God's face.",
       witness "LXX, Job 13:15"
          "Translates with a strong conditional and affirmative trust in the first clause while \
           retaining the commitment to speak and plead before God."
          "Early witness showing the antiquity of the hopeful construal alongside the bleaker \
           Ketiv."]
      "Poetic disputation and legal lament"
      "Job rebukes his friends for partisan defense of God and declares his readiness to risk \
       death to speak truthfully before God.",

    anchor "SRC.OT.WP.JOB.19.25-27" "Job" "19:25-27"
      "The living Redeemer and seeing God" .hebrew
      "וַאֲנִי יָדַעְתִּי גֹּאֲלִי חָי ... וּמִבְּשָׂרִי אֶחֱזֶה אֱלוֹהַּ"
      "waʾănî yādaʿtî gōʾălî ḥāy ... ûmibbəśārî ʾeḥĕzeh ʾĕlôah"
      [lexical "גָּאַל" "gāʾal"
          "Qal active participle, masculine singular with first singular suffix (gōʾălî). In \
           Israelite law the term names a kin-redeemer or legal defender."
          ["redeemer", "vindicator", "kinsman-avenger"],
       lexical "בָּשָׂר" "bāśār"
          "Masculine singular noun with suffix and preposition min (mibbəśārî), syntactically \
           capable of vantage-point (from/in my flesh) or privative (apart from my flesh) force."
          ["flesh", "body", "mortal frame"],
       lexical "חָזָה" "ḥāzâ"
          "Qal imperfect, first common singular (ʾeḥĕzeh), describing direct personal beholding \
           of God with Job's own eyes (Job 19:27)."
          ["behold", "see", "gaze upon"]]
      [mtWitness "Job 19:25-27"
          "Job 19:25 names a living gōʾēl who will stand at the last upon the dust (ʿal-ʿāpār \
           yāqûm). Job 19:26a contains compressed and contested syntax regarding destroyed skin."
          "The affirmation of a living vindicator and personal vision of God is explicit; the \
           preposition min on bəśārî remains exegetically contested.",
       witness "LXX, Job 19:25-26"
          "Renders gōʾălî as the one who is about to release me upon the earth (ho eklyein me \
           mellōn) and paraphrases Job 19:26 toward restoration of the body through the Lord."
          "Demonstrates early Jewish wrestling with the difficult Hebrew of Job 19:26."]
      "Poetic lament rising into a vow of vindication"
      "Isolated from family and accused by friends, Job appeals beyond human courts to an \
       enduring advocate who will vindicate him before God.",

    anchor "SRC.OT.WP.JOB.28.12-28" "Job" "28:12-28"
      "The hiddenness of cosmic wisdom and reverence" .hebrew
      "וְהַחָכְמָה מֵאַיִן תִּמָּצֵא ... הֵן יִרְאַת אֲדֹנָי הִיא חָכְמָה"
      "wəhaḥokmâ mēʾayin timmāṣēʾ ... hēn yirʾat ʾădōnāy hîʾ ḥokmâ"
      [lexical "חָכְמָה" "ḥokmâ"
          "Feminine singular noun repeated as the refrain's subject (Job 28:12, 20) and final \
           predicate (Job 28:28), contrasted with mined treasure."
          ["wisdom", "cosmic order", "skillful discernment"],
       lexical "בִּינָה" "bînâ"
          "Feminine singular noun paired with wisdom in Job 28:12, 20, and 28, where turning \
           from evil defines human understanding."
          ["understanding", "insight", "discernment"],
       lexical "יִרְאָה" "yirʾâ"
          "Feminine singular construct governing ʾădōnāy in Job 28:28, identifying the human \
           portion of wisdom."
          ["reverence", "fear", "awe"]]
      [mtWitness "Job 28:12, 28"
          "Job 28:28 contains the sole MT occurrence of ʾădōnāy in Job (some medieval Hebrew \
           manuscripts read YHWH). Only God sees wisdom's place when weighing wind and waters."
          "The contrast between inaccessible cosmic wisdom and accessible reverence for God is \
           clear across witnesses.",
       witness "LXX, Job 28:28"
          "Translates yirʾat ʾădōnāy with the single Greek noun theosebeia (reverence for God), \
           preserving the parallel with turning from evil."
          "Confirms the climactic ethical definition of human wisdom."]
      "Wisdom poem on the limits of human knowledge"
      "Situated between the dialogue cycles and Job's final defense, the poem addresses \
       humankind (ʾādām) on what creatures can and cannot master.",

    anchor "SRC.OT.WP.JOB.31.1-40" "Job" "31:1-40"
      "Oath of integrity and shared creaturely origin" .hebrew
      "הֲלֹא־בַבֶּטֶן עֹשֵׂנִי עָשָׂהוּ"
      "hălōʾ-babbeṭen ʿōśēnî ʿāśāhû"
      [lexical "עָשָׂה" "ʿāśâ"
          "Appears twice in Job 31:15: first as Qal active participle with first singular \
           suffix (my Maker), then as Qal perfect with third singular suffix (made him)."
          ["make", "fashion", "create"],
       lexical "מִשְׁפָּט" "mišpāṭ"
          "Masculine singular construct in Job 31:13 (mišpaṭ ʿabdî waʾămātî), recognizing that \
           male and female servants hold a just legal claim against their master."
          ["justice", "legal cause", "rightful claim"],
       lexical "בֶּטֶן" "beṭen"
          "Feminine singular noun with bə (in the womb), parallel to reḥem (womb) in the next \
           colon to ground equal dignity before God."
          ["womb", "belly", "maternal origin"]]
      [mtWitness "Job 31:13-15"
          "Job 31:13-15 grounds a fair hearing for enslaved household members in their shared \
           formation by the same Maker in the womb, within a broader oath covering the poor, \
           widow, orphan, and stranger."
          "The link from shared creation in the womb to answerability before God is explicit \
           in the Hebrew text."]
      "Self-imprecatory oath of moral innocence"
      "Job places his public and household conduct under divine scrutiny, inviting judgment if \
       he abused power over dependents or neighbors.",

    -- =========================================================================
    -- II. Psalms (10 anchors)
    -- =========================================================================
    anchor "SRC.OT.WP.PS.8.3-8" "Psalm" "8:3-8"
      "Human frailty crowned with glory and stewardship" .hebrew
      "מָה־אֱנוֹשׁ כִּי־תִזְכְּרֶנּוּ ... וְכָבוֹד וְהָדָר תְּעַטְּרֵהוּ"
      "mâ-ʾĕnôš kî-tizkərennû ... wəkābôd wəhādār təʿaṭṭərēhû"
      [lexical "אֱנוֹשׁ" "ʾĕnôš"
          "Masculine singular poetic noun emphasizing mortal fragility, set parallel to \
           ben-ʾādām (human being) in MT Psalm 8:5."
          ["mortal", "frail human", "humankind"],
       lexical "עָטַר" "ʿāṭar"
          "Piel imperfect, second masculine singular with third masculine singular suffix \
           (təʿaṭṭərēhû), bestowing royal glory and splendor on humankind."
          ["crown", "encircle with honor"],
       lexical "מָשַׁל" "māšal"
          "Hiphil imperfect, second masculine singular (tamšîlēhû) in MT Psalm 8:7, delegating \
           stewardship over the works of God's hands."
          ["cause to rule", "entrust dominion"]]
      [mtWitness "Psalm 8:4-9"
          "English Psalm 8:3-8 corresponds to MT Psalm 8:4-9 (MT 8:1 is the superscription). \
           MT Psalm 8:6a reads wattəḥassərēhû məʿaṭ mēʾĕlōhîm (a little lower than God / \
           heavenly beings)."
          "The term ʾĕlōhîm permits both divine and heavenly-council translations.",
       witness "LXX, Psalm 8:6"
          "Renders mēʾĕlōhîm as par' angelous (than angels), a reading cited in Hebrews 2:7."
          "Documents early interpretive resolution of the ambiguous plural noun ʾĕlōhîm."]
      "Creation hymn addressing YHWH"
      "A night-sky meditation addressed to YHWH marveling that frail mortals receive royal \
       stewardship over domesticated and wild creatures.",

    anchor "SRC.OT.WP.PS.13.1-6" "Psalm" "13:1-6"
      "How long and trust amid divine hiddenness" .hebrew
      "עַד־אָנָה יְהוָה תִּשְׁכָּחֵנִי נֶצַח ... וַאֲנִי בְּחַסְדְּךָ בָטַחְתִּי"
      "ʿad-ʾānâ YHWH tiškāḥēnî neṣaḥ ... waʾănî bəḥasdəkā bāṭaḥtî"
      [lexical "עַד־אָנָה" "ʿad-ʾānâ"
          "Interrogative temporal phrase repeated four times in MT Psalm 13:2-3, voicing \
           sustained protest over prolonged divine silence."
          ["how long", "until when"],
       lexical "חֶסֶד" "ḥesed"
          "Masculine singular noun with bə and second masculine singular suffix (bəḥasdəkā), \
           providing the ground of the singer's turn to trust in MT Psalm 13:6."
          ["steadfast love", "covenant loyalty", "mercy"],
       lexical "בָּטַח" "bāṭaḥ"
          "Qal perfect, first common singular (bāṭaḥtî), marking a resolute stance of reliance \
           before external relief arrives."
          ["trust", "rely upon", "feel secure in"]]
      [mtWitness "Psalm 13:2-6"
          "English Psalm 13:1-6 corresponds to MT Psalm 13:2-6 (MT 13:1 is the heading). Four \
           questions of abandonment transition through petition into voiced trust."
          "The juxtaposition of raw protest and covenantal trust is explicit in the MT \
           structure.",
       witness "LXX, Psalm 12:2-6"
          "Follows the Hebrew progression closely and appends a final line praising the name \
           of the Lord Most High."
          "Confirms the liturgical movement from lament to trust."]
      "Individual lament psalm"
      "An anguished sufferer addresses YHWH directly in a form preserved for Israel's \
       corporate worship.",

    anchor "SRC.OT.WP.PS.16.8-11" "Psalm" "16:8-11"
      "Faithful presence and deliverance from Sheol" .hebrew
      "כִּי לֹא־תַעֲזֹב נַפְשִׁי לִשְׁאוֹל לֹא־תִתֵּן חֲסִידְךָ לִרְאוֹת שָׁחַת"
      "kî lōʾ-taʿăzōb napšî lišʾôl lōʾ-tittēn ḥăsîdəkā lirʾôt šāḥat"
      [lexical "שְׁאוֹל" "šəʾôl"
          "Proper/common noun for the realm of the dead after directional lə, parallel to \
           šāḥat in the second colon."
          ["Sheol", "underworld", "grave"],
       lexical "שַׁחַת" "šāḥat"
          "Feminine singular noun in pausal form (šāḥat), ordinarily meaning pit or grave, \
           though ancient Greek translators linked it to the root meaning decay."
          ["pit", "grave", "corruption"],
       lexical "חָסִיד" "ḥāsîd"
          "Adjective used substantivally with second masculine singular suffix (Qere singular \
           ḥăsîdəkā; Ketiv plural ḥăsîdeykā)."
          ["loyal one", "faithful servant", "devout one"]]
      [mtWitness "Psalm 16:10"
          "MT preserves Ketiv plural (your faithful ones) alongside Qere singular (your \
           faithful one), matching the singular napšî (my life) in the parallel line."
          "Both personal deliverance from untimely death and hope beyond death have been \
           argued from this verse.",
       witness "LXX, Psalm 15:10"
          "Reads singular ton hosion sou (your holy one) and translates šāḥat as diaphthoran \
           (decay/corruption), a wording cited in Acts 2:27 and 13:35."
          "Highlights the Greek semantic shift from pit to bodily corruption."]
      "Psalm of trust and refuge"
      "The speaker addresses YHWH in confidence of abiding presence, joy, and preservation of \
       life.",

    anchor "SRC.OT.WP.PS.23.1-6" "Psalm" "23:1-6"
      "The Lord as shepherd through deep darkness" .hebrew
      "יְהוָה רֹעִי לֹא אֶחְסָר ... גַּם כִּי־אֵלֵךְ בְּגֵיא צַלְמָוֶת לֹא־אִירָא רָע"
      "YHWH rōʿî lōʾ ʾeḥsār ... gam kî-ʾēlēk bəgêʾ ṣalmāwet lōʾ-ʾîrāʾ rāʿ"
      [lexical "רָעָה" "rāʿâ"
          "Qal active participle, masculine singular with first singular suffix (rōʿî), an \
           ancient Near Eastern royal and pastoral title applied to YHWH."
          ["shepherd", "pasture", "tend a flock"],
       lexical "צַלְמָוֶת" "ṣalmāwet"
          "Noun vocalized by Masoretes as a compound (shadow of death), while comparative \
           Semitic philology also links it to a root ṣlm denoting pitch darkness."
          ["deep darkness", "gloom", "shadow of death"],
       lexical "חָסֵר" "ḥāsēr"
          "Qal imperfect, first common singular in pausal form (ʾeḥsār) under negation, \
           expressing sufficiency under the shepherd's care."
          ["lack", "be in want", "be diminished"]]
      [mtWitness "Psalm 23:1, 4"
          "The speaker moves from third-person testimony (Psalm 23:1-3) to intimate \
           second-person address (for you are with me) precisely inside the dark valley."
          "Both pastoral imagery and the shift to direct presence in danger are stable in MT.",
       witness "4QPs^c and LXX, Psalm 22:1, 4"
          "Qumran fragments preserve portions of Psalm 23 aligned with MT; LXX renders \
           ṣalmāwet as skias thanatou (shadow of death)."
          "Confirms early reception of the shadow-of-death vocalization."]
      "Psalm of personal trust"
      "An individual Israelite confesses lifelong guidance, protection in peril, and \
       hospitality in YHWH's house.",

    anchor "SRC.OT.WP.PS.51.1-17" "Psalm" "51:1-17"
      "Created clean heart and broken spirit" .hebrew
      "לֵב טָהוֹר בְּרָא־לִי אֱלֹהִים ... זִבְחֵי אֱלֹהִים רוּחַ נִשְׁבָּרָה"
      "lēb ṭāhôr bərāʾ-lî ʾĕlōhîm ... zibḥê ʾĕlōhîm rûaḥ nišbārâ"
      [lexical "בָּרָא" "bārāʾ"
          "Qal imperative, masculine singular (bərāʾ-lî). This verb takes only God as subject \
           in the Hebrew Bible, treating moral renewal as a fresh creative act."
          ["create", "bring forth anew"],
       lexical "לֵב" "lēb"
          "Masculine singular noun qualified by ṭāhôr (pure/clean), naming the seat of moral \
           will, thought, and allegiance."
          ["heart", "mind", "inner will"],
       lexical "שָׁבַר" "šābar"
          "Niphal participle, feminine singular (nišbārâ), agreeing with rûaḥ to define the \
           inner contrition God does not despise."
          ["broken", "shattered", "contrite"]]
      [mtWitness "Psalm 51:3-19"
          "English Psalm 51:1-17 corresponds to MT Psalm 51:3-19 (the historical superscription \
           occupies MT 51:1-2). MT 51:18-19 subordinates animal sacrifice to a broken spirit."
          "The prayer moves from confession to creative inward renewal before MT 51:20-21 adds \
           a communal petition for Zion's walls.",
       witness "4QPs^c and LXX, Psalm 50:12, 19"
          "4QPs^c attests lines of Psalm 51 consistent with MT; LXX renders bərāʾ with ktison \
           (create) and nišbārâ with syntetrimmenon (crushed/contrite)."
          "Early Greek and Qumran witnesses concur on creative inward renewal."]
      "Individual penitential lament"
      "A penitent sinner petitions God for cleansing, truthfulness in the inward being, and \
       restored joy of salvation.",

    anchor "SRC.OT.WP.PS.73.1-28" "Psalm" "73:1-28"
      "The prospering wicked and a turn in the sanctuary" .hebrew
      "עַד־אָבוֹא אֶל־מִקְדְּשֵׁי־אֵל אָבִינָה לְאַחֲרִיתָם ... צוּר־לְבָבִי וְחֶלְקִי אֱלֹהִים לְעוֹלָם"
      "ʿad-ʾābôʾ ʾel-miqdəšê-ʾēl ʾābînâ ləʾaḥărîtām ... ṣûr-ləbābî wəḥelqî ʾĕlōhîm ləʿôlām"
      [lexical "מִקְדָּשׁ" "miqdāš"
          "Masculine plural construct (miqdəšê-ʾēl), designating the sacred precincts where the \
           psalmist's disorientation is reoriented."
          ["sanctuary", "holy precincts", "sacred place"],
       lexical "אַחֲרִית" "ʾaḥărît"
          "Feminine singular noun with lə and third plural suffix (ləʾaḥărîtām), referring to \
           the eventual outcome or end of the arrogant."
          ["end", "outcome", "final destiny"],
       lexical "חֵלֶק" "ḥēleq"
          "Masculine singular noun with first singular suffix (ḥelqî), recalling the Levitical \
           formula that God himself is the believer's inheritance."
          ["portion", "allotted share", "inheritance"]]
      [mtWitness "Psalm 73:17, 26"
          "Psalm 73:1-16 candidly admits envy of violent people who flourish effortlessly. \
           Psalm 73:24 (wəʾaḥar kābôd tiqqāḥēnî) uses concise syntax debated between lifelong \
           guidance to honor and reception beyond death."
          "The pivot from disillusionment to communion with God as supreme good is clear; \
           whether Psalm 73:24-26 looks beyond death is debated.",
       witness "LXX, Psalm 72:17, 24-26"
          "Renders Psalm 73:24 as meta doxēs proselabou me (with glory you received me), \
           leaving the temporal boundary open while affirming divine fellowship."
          "Matches the core progression from crisis to sanctuary insight."]
      "Wisdom psalm of personal crisis and testimony"
      "The psalmist speaks to Israel (especially the pure in heart, Psalm 73:1) after nearly \
       stumbling over the injustice of unchecked prosperity.",

    anchor "SRC.OT.WP.PS.90.1-12" "Psalm" "90:1-12"
      "Divine eternity and numbering mortal days" .hebrew
      "כִּי אֶלֶף שָׁנִים בְּעֵינֶיךָ כְּיוֹם אֶתְמוֹל ... לִמְנוֹת יָמֵינוּ כֵּן הוֹדַע וְנָבִא לְבַב חָכְמָה"
      "kî ʾelep šānîm bəʿêneykā kəyôm ʾetmôl ... limnôt yāmênû kēn hôdaʿ wənābiʾ ləbab ḥokmâ"
      [lexical "מָנָה" "mānâ"
          "Qal infinitive construct with lə (limnôt), calling for sober reckoning of finite \
           human lifespan."
          ["count", "number", "reckon"],
       lexical "מָעוֹן" "māʿôn"
          "Masculine singular noun in Psalm 90:1 (dwelling place), naming God himself as \
           refuge across generations."
          ["dwelling place", "habitation", "refuge"],
       lexical "לֵבָב" "lēbāb"
          "Masculine singular construct governing ḥokmâ (ləbab ḥokmâ), defining wisdom as the \
           fruit of acknowledging finitude."
          ["heart", "inner disposition", "mind"]]
      [mtWitness "Psalm 90:4, 12"
          "Psalm 90:2-4 contrasts God's eternity from everlasting to everlasting with human \
           transience (returning to dust, dakkāʾ, Psalm 90:3). Psalm 90:12 writes wənābiʾ \
           defectively."
          "The juxtaposition of divine permanence and mortal brevity is stable across MT.",
       witness "4QPs^b and LXX, Psalm 89:4, 12"
          "4QPs^b preserves portions of Psalm 90; LXX renders Psalm 90:12 as teaching us to \
           make known your right hand and those instructed in heart in wisdom."
          "Highlights minor verbal divergence in Psalm 90:12 while preserving the mortality \
           theme."]
      "Communal prayer and wisdom meditation"
      "Attributed to Moses, the community addresses Adonai across generations, asking for \
       humble wisdom and enduring work amid brevity.",

    anchor "SRC.OT.WP.PS.110.1-4" "Psalm" "110:1-4"
      "Oracle of enthronement and eternal priesthood" .hebrew
      "נְאֻם יְהוָה לַאדֹנִי שֵׁב לִימִינִי ... אַתָּה־כֹהֵן לְעוֹלָם עַל־דִּבְרָתִי מַלְכִּי־צֶדֶק"
      "nəʾum YHWH laʾdōnî šēb lîmînî ... ʾattâ-kōhēn ləʿôlām ʿal-dibrātî malkî-ṣedeq"
      [lexical "נְאֻם" "nəʾum"
          "Masculine singular construct noun functioning as a prophetic oracle formula, \
           introducing direct divine speech to the king."
          ["oracle", "utterance", "solemn declaration"],
       lexical "אָדוֹן" "ʾādôn"
          "Masculine singular noun with lə and first singular suffix (laʾdōnî, to my lord), \
           pointed distinctly from the divine title ʾădōnāy in Psalm 110:5."
          ["lord", "master", "sovereign"],
       lexical "יָמִין" "yāmîn"
          "Feminine singular noun with lə and first singular suffix (lîmînî), indicating the \
           seat of highest shared honor beside the throne."
          ["right hand", "place of supreme honor"],
       lexical "כֹּהֵן" "kōhēn"
          "Masculine singular noun qualified by ləʿôlām (forever) and linked to the royal \
           priest Melchizedek of Genesis 14:18."
          ["priest", "officiant"]]
      [mtWitness "Psalm 110:1, 4"
          "MT distinguishes YHWH from laʾdōnî (my lord) in Psalm 110:1, while Psalm 110:5 uses \
           ʾădōnāy at the addressee's right hand. Psalm 110:3 contains famously difficult \
           poetic syntax regarding birth and dew."
          "The enthronement invitation and sworn Melchizedekian priesthood are explicit; \
           whether the addressee is divine or a delegated Davidic king is deeply contested.",
       witness "LXX, Psalm 109:1, 4"
          "Renders both YHWH and ʾădōnî with kyrios (Eipen ho kyrios tōi kyriōi mou, The Lord \
           said to my lord), a wording later cited in New Testament arguments about the Messiah \
           (Mark 12:36; Acts 2:34)."
          "Early Greek witness elevating the lexical symmetry between speaker and addressee."]
      "Royal enthronement oracle psalm"
      "A prophetic speaker reports YHWH's oracle to a Davidic lord in Zion, combining royal \
       enthronement with an oath-bound priestly office.",

    anchor "SRC.OT.WP.PS.139.1-18" "Psalm" "139:1-18"
      "Intimate divine knowledge and embryonic formation" .hebrew
      "יְהוָה חֲקַרְתַּנִי וַתֵּדָע ... כִּי־אַתָּה קָנִיתָ כִלְיֹתָי תְּסֻכֵּנִי בְּבֶטֶן אִמִּי"
      "YHWH ḥăqartanî wattēdāʿ ... kî-ʾattâ qānîtā kilyōtāy təsukkēnî bəbeṭen ʾimmî"
      [lexical "חָקַר" "ḥāqar"
          "Qal perfect, second masculine singular with first singular suffix (ḥăqartanî), \
           framing the psalm at Psalm 139:1 and 139:23."
          ["search out", "examine thoroughly", "probe"],
       lexical "סָכַךְ" "sākak"
          "Qal imperfect, second masculine singular with first singular suffix (təsukkēnî), \
           picturing God weaving or sheltering the speaker in the womb."
          ["weave together", "knit", "screen or shelter"],
       lexical "גֹּלֶם" "gōlem"
          "Hapax legomenon in Psalm 139:16 (golmî, my unformed substance), denoting the \
           embryo beheld by God before birth."
          ["unformed substance", "embryo", "folded mass"]]
      [mtWitness "Psalm 139:1, 13-16"
          "Pairs thorough divine knowledge of thought and speech (Psalm 139:1-6) and \
           inescapable presence (Psalm 139:7-12) with formation in the womb (Psalm 139:13-16)."
          "The personal, embodied focus of divine care is explicit throughout the MT poem.",
       witness "11QPs^a (11Q5) and LXX, Psalm 138:1, 13-16"
          "The Great Psalms Scroll at Qumran preserves Psalm 139 closely aligned with MT; LXX \
           translates golmî as to akatergaston mou (my unworked/unformed frame)."
          "Strong ancient agreement across Hebrew and Greek witnesses."]
      "Individual psalm on divine knowledge and plea for vindication"
      "An individual addresses YHWH directly, grounding personal dignity and integrity under \
       suspicion in God's thorough knowledge from the womb.",

    anchor "SRC.OT.WP.PS.145.8-16" "Psalm" "145:8-16"
      "Universal compassion and open-handed provision" .hebrew
      "טוֹב־יְהוָה לַכֹּל וְרַחֲמָיו עַל־כָּל־מַעֲשָׂיו ... פּוֹתֵחַ אֶת־יָדֶךָ וּמַשְׂבִּיעַ לְכָל־חַי רָצוֹן"
      "ṭôb-YHWH lakkōl wəraḥămāyw ʿal-kol-maʿăśāyw ... pôtēaḥ ʾet-yādekā ûmaśbîaʿ ləkol-ḥay rāṣôn"
      [lexical "רַחֲמִים" "raḥămîm"
          "Masculine plural noun with third singular suffix (raḥămāyw), extending womb-like \
           divine compassion over all creatures."
          ["compassion", "tender mercy", "pity"],
       lexical "מַעֲשֶׂה" "maʿăśeh"
          "Masculine plural noun with kol and suffix (kol-maʿăśāyw), widening covenant mercy \
           beyond Israel to every created work."
          ["work", "deed", "created thing"],
       lexical "חַי" "ḥay"
          "Adjective used substantivally after ləkol (ləkol-ḥay), encompassing human and \
           nonhuman living creatures fed by God's open hand."
          ["living creature", "every living thing"]]
      [mtWitness "Psalm 145:8-16"
          "Psalm 145:8 echoes Exodus 34:6 and Psalm 145:9 universalizes it to all creation. \
           As an alphabetic acrostic, MT lacks the nun line between verses 13 and 14."
          "Goodness toward all works and daily food for every living creature are explicit in MT.",
       witness "11QPs^a (11Q5) and LXX, Psalm 144:13b"
          "Both the Qumran Psalms Scroll (neʾĕmān ʾĕlôhîm bədəbārāyw wəḥāsîd bəkôl maʿăśāyw) \
           and LXX preserve the missing nun verse affirming God's faithfulness in all his \
           works."
          "Major textual witness completing the acrostic and reinforcing universal care."]
      "Alphabetic acrostic hymn of royal praise"
      "The singer leads all flesh (kol-bāśār, Psalm 145:21) in praising YHWH's compassionate \
       kingship over every living creature.",

    -- =========================================================================
    -- III. Proverbs (5 anchors)
    -- =========================================================================
    anchor "SRC.OT.WP.PROV.1.7" "Proverbs" "1:7"
      "Fear of YHWH as the beginning of knowledge" .hebrew
      "יִרְאַת יְהוָה רֵאשִׁית דָּעַת חָכְמָה וּמוּסָר אֱוִילִים בָּזוּ"
      "yirʾat YHWH rēʾšît dāʿat ḥokmâ ûmûsār ʾĕwîlîm bāzû"
      [lexical "יִרְאָה" "yirʾâ"
          "Feminine singular construct governing YHWH, serving as the motto of the entire \
           book of Proverbs (re-echoed in Proverbs 9:10 and 31:30)."
          ["reverence", "fear", "awe-filled allegiance"],
       lexical "רֵאשִׁית" "rēʾšît"
          "Feminine singular construct governing dāʿat (pausal form of daʿat), meaning both \
           starting point and chief governing principle."
          ["beginning", "first principle", "choicest part"],
       lexical "מוּסָר" "mûsār"
          "Masculine singular noun paired with wisdom as what fools despise, denoting \
           formative moral correction."
          ["discipline", "instruction", "correction"]]
      [mtWitness "Proverbs 1:7"
          "Closes the prologue (Proverbs 1:1-7) with an antithetic couplet opposing reverent \
           knowledge to the fool's contempt for correction."
          "The Hebrew wording is terse and stable across Masoretic manuscripts.",
       witness "LXX, Proverbs 1:7"
          "Expands the couplet with an additional parallel line noting that good understanding \
           belongs to all who practice it and that piety toward God is the beginning of \
           perception."
          "Shows early instructional expansion of the book's opening proverb."]
      "Programmatic wisdom motto"
      "Addressed to young learners and seasoned hearers alike (Proverbs 1:4-5) as the opening \
       principle of knowledge and discipline.",

    anchor "SRC.OT.WP.PROV.14.31" "Proverbs" "14:31"
      "Oppressing the poor insults their Maker" .hebrew
      "עֹשֵׁק־דָּל חֵרֵף עֹשֵׂהוּ וּמְכַבְּדוֹ חֹנֵן אֶבְיוֹן"
      "ʿōšēq-dāl ḥērēp ʿōśēhû ûməkabbədô ḥōnēn ʾebyôn"
      [lexical "עָשַׁק" "ʿāšaq"
          "Qal active participle, masculine singular construct governing dāl, naming wrongful \
           oppression or extortion of the poor."
          ["oppress", "exploit", "extort"],
       lexical "חָרַף" "ḥārap"
          "Piel perfect, third masculine singular (ḥērēp), expressing direct verbal or active \
           insult directed against the poor person's Creator."
          ["taunt", "insult", "reproach"],
       lexical "עָשָׂה" "ʿāśâ"
          "Qal active participle with third masculine singular suffix (ʿōśēhû, his Maker), \
           linking treatment of the poor directly to their Creator."
          ["Maker", "Creator"]]
      [mtWitness "Proverbs 14:31"
          "Matches Proverbs 17:5 in treating cruelty toward the poor as a direct affront to \
           God as Maker, while mercy to the needy honors him."
          "The tight antithetic parallelism leaves the theological link unambiguous."]
      "Antithetic wisdom proverb"
      "Addressed to economically secure hearers capable of either exploiting or showing \
       generosity to vulnerable neighbors.",

    anchor "SRC.OT.WP.PROV.16.9" "Proverbs" "16:9"
      "Human deliberation and divine direction" .hebrew
      "לֵב אָדָם יְחַשֵּׁב דַּרְכּוֹ וַיהוָה יָכִין צַעֲדוֹ"
      "lēb ʾādām yəḥaššēb darkô waYHWH yākîn ṣaʿădô"
      [lexical "חָשַׁב" "ḥāšab"
          "Piel imperfect, third masculine singular (yəḥaššēb), depicting active human \
           deliberation and planning."
          ["plan", "devise", "calculate"],
       lexical "כּוּן" "kûn"
          "Hiphil imperfect, third masculine singular (yākîn) with YHWH as subject, describing \
           divine ordering or establishing of a person's steps."
          ["establish", "direct", "make firm"],
       lexical "צַעַד" "ṣaʿad"
          "Masculine singular noun with third singular suffix (ṣaʿădô), narrowing broad human \
           plans down to each concrete step."
          ["step", "pace", "course"]]
      [mtWitness "Proverbs 16:9"
          "Stands inside a cluster of providence proverbs (Proverbs 16:1-9) contrasting human \
           intentions with YHWH's sovereign direction."
          "Both genuine human planning and divine direction are stated side by side without \
           specifying how divine direction relates to human planning.",
       witness "LXX, Proverbs 16:9"
          "Renders the first verb as thinking righteous things so that one's steps may be \
           directed by God, adding an explicitly moral qualification."
          "Illustrates an early ethical reading of the Hebrew maxim."]
      "Wisdom aphorism on agency and providence"
      "Addresses human planners (ʾādām) in general, curbing overconfidence while affirming \
       responsible forethought.",

    anchor "SRC.OT.WP.PROV.22.6" "Proverbs" "22:6"
      "Formative training of a youth" .hebrew
      "חֲנֹךְ לַנַּעַר עַל־פִּי דַרְכּוֹ גַּם כִּי־יַזְקִין לֹא־יָסוּר מִמֶּנָּה"
      "ḥănōk lannaʿar ʿal-pî darkô gam kî-yazqîn lōʾ-yāsûr mimmennâ"
      [lexical "חָנַךְ" "ḥānak"
          "Qal imperative, masculine singular (ḥănōk), used elsewhere of dedicating a house \
           or temple and here of initiating a youth into a way of life."
          ["train", "initiate", "dedicate"],
       lexical "נַעַר" "naʿar"
          "Masculine singular noun with lə and article (lannaʿar), spanning childhood through \
           young adulthood."
          ["youth", "child", "young person"],
       lexical "דֶּרֶךְ" "derek"
          "Singular noun with suffix after ʿal-pî (according to his way), debated between \
           the right moral path suited to the child and the child's own unchecked inclination."
          ["way", "path", "habitual course"]]
      [mtWitness "Proverbs 22:6"
          "The preposition lə on lannaʿar and the idiom ʿal-pî darkô allow both a positive \
           instructional construal and a warning against indulging a youth's impulses."
          "Genre classification as a proverb rather than an unconditional covenant promise is \
           central to interpretation.",
       witness "LXX, Proverbs 22:6"
          "Absent from the Old Greek text of Proverbs (supplied only in later hexaplaric \
           witnesses such as Symmachus and Theodotion)."
          "Notable textual divergence between MT and the original Septuagint translation."]
      "Instructional proverb on moral formation"
      "Addressed to parents and educators shaping young persons' early habits and character.",

    anchor "SRC.OT.WP.PROV.31.8-9" "Proverbs" "31:8-9"
      "Advocacy for the voiceless and afflicted" .hebrew
      "פְּתַח־פִּיךָ לְאִלֵּם אֶל־דִּין כָּל־בְּנֵי חֲלוֹף ... וְדִין עָנִי וְאֶבְיוֹן"
      "pətaḥ-pîkā ləʾillēm ʾel-dîn kol-bənê ḥălôp ... wədîn ʿānî wəʾebyôn"
      [lexical "אִלֵּם" "ʾillēm"
          "Masculine singular adjective used substantivally (ləʾillēm), referring both to \
           speech-impaired persons and to anyone silenced before power."
          ["mute", "voiceless", "unable to speak for oneself"],
       lexical "דִּין" "dîn"
          "Appears first as a noun (cause/rights) in Proverbs 31:8 and then as a Qal \
           imperative (defend the rights of) in Proverbs 31:9."
          ["legal cause", "defend the rights of", "adjudicate"],
       lexical "חֲלוֹף" "ḥălôp"
          "Rare masculine singular noun in the construct phrase bənê ḥălôp, designating \
           destitute or vulnerable people facing ruin."
          ["destitution", "passing away", "being left behind"]]
      [mtWitness "Proverbs 31:8-9"
          "Part of the maternal oracle to King Lemuel (Proverbs 31:1-9), defining legitimate \
           royal authority by sober speech on behalf of those lacking public voice."
          "The command to speak and judge fairly for the voiceless, poor, and needy is direct \
           and unambiguous."]
      "Royal wisdom instruction by a queen mother"
      "King Lemuel's mother instructs a ruler on using judicial speech to protect the \
       silenced, poor, and needy.",

    -- =========================================================================
    -- IV. Ecclesiastes and Song of Songs (4 anchors)
    -- =========================================================================
    anchor "SRC.OT.WP.ECCL.1.2-11" "Ecclesiastes" "1:2-11"
      "Vapor of vapors and recurring cycles under the sun" .hebrew
      "הֲבֵל הֲבָלִים אָמַר קֹהֶלֶת ... מַה־יִּתְרוֹן לָאָדָם בְּכָל־עֲמָלוֹ"
      "hăbēl hăbālîm ʾāmar qōhelet ... mah-yitrôn lāʾādām bəkol-ʿămālô"
      [lexical "הֶבֶל" "hebel"
          "Construct superlative (hăbēl hăbālîm) framing the entire book (Ecclesiastes 1:2; \
           12:8). Concretely it denotes breath or mist that cannot be grasped."
          ["vapor", "breath", "ephemerality", "enigma"],
       lexical "יִתְרוֹן" "yitrôn"
          "Masculine singular noun unique to Ecclesiastes, asking what lasting net surplus \
           survives human toil under the sun."
          ["gain", "lasting surplus", "profit"],
       lexical "עָמָל" "ʿāmāl"
          "Masculine singular noun with suffix (ʿămālô), encompassing strenuous labor and the \
           weariness bound up with it."
          ["toil", "labor", "trouble"]]
      [mtWitness "Ecclesiastes 1:2-11"
          "Pairs the opening hebel motto with a poem on natural cycles (sun, wind, streams) \
           and human forgetfulness (no remembrance of former things, Ecclesiastes 1:11)."
          "The Hebrew term hebel literally denotes breath or vapor, conveying fleeting \
           transience rather than sheer meaninglessness.",
       witness "LXX, Ecclesiastes 1:2"
          "Translates hăbēl hăbālîm as mataiotēs mataiotētōn (vanity of vanities), an \
           abstract rendering that shaped later Latin and English translations."
          "Early witness showing the shift from concrete vapor to abstract vanity."]
      "Wisdom prologue and poem on natural cycles"
      "The frame narrator introduces Qoheleth's inquiry addressed to all mortals living under \
       the sun.",

    anchor "SRC.OT.WP.ECCL.3.1-15" "Ecclesiastes" "3:1-15"
      "Appointed seasons, eternity in the heart, and hiddenness" .hebrew
      "אֶת־הַכֹּל עָשָׂה יָפֶה בְעִתּוֹ גַּם אֶת־הָעֹלָם נָתַן בְּלִבָּם"
      "ʾet-hakkōl ʿāśâ yāpeh bəʿittô gam ʾet-hāʿōlām nātan bəlibbām"
      [lexical "עֵת" "ʿēt"
          "Feminine singular noun repeated throughout Ecclesiastes 3:1-8 and resumed with \
           suffix in bəʿittô (in its time)."
          ["appointed time", "season", "occasion"],
       lexical "עוֹלָם" "ʿōlām"
          "Written defectively in MT Ecclesiastes 3:11 (hāʿōlām), supporting either eternity \
           / remote duration or (under an alternate vocalization of ʿlm) hiddenness / \
           ignorance."
          ["eternity", "long duration", "hiddenness (consonantal alternative)"],
       lexical "יָפֶה" "yāpeh"
          "Masculine singular adjective predicated of God's making everything fitting in its \
           appointed season."
          ["appropriate", "fitting", "beautiful"]]
      [mtWitness "Ecclesiastes 3:11"
          "Immediately qualifies God's gift in the human heart with mibbəlî ʾăšer lōʾ-yimṣāʾ \
           hāʾādām (yet so that humans cannot fathom God's work from beginning to end)."
          "The defective orthography of העלם and the limiting clause generate a classic \
           interpretive crux.",
       witness "LXX, Ecclesiastes 3:11"
          "Renders hāʿōlām as ton aiōna (the age/eternity), supporting the Masoretic \
           vocalization over an unpointed hiddenness reading."
          "Early Greek attestation of the temporal/eternal sense of ʿōlām."]
      "Wisdom poem on time with theological commentary"
      "Qoheleth reflects on the appointed times of mortal life under God's rule and the limits \
       of human understanding.",

    anchor "SRC.OT.WP.ECCL.12.7-14" "Ecclesiastes" "12:7-14"
      "Return of dust and breath and final accounting" .hebrew
      "וְיָשֹׁב הֶעָפָר עַל־הָאָרֶץ כְּשֶׁהָיָה וְהָרוּחַ תָּשׁוּב אֶל־הָאֱלֹהִים ... כִּי אֶת־כָּל־מַעֲשֶׂה הָאֱלֹהִים יָבִא בְמִשְׁפָּט"
      "wəyāšōb heʿāpār ʿal-hāʾāreṣ kəšehāyâ wəhārûaḥ tāšûb ʾel-hāʾĕlōhîm ... kî ʾet-kol-maʿăśeh hāʾĕlōhîm yābiʾ bəmišpāṭ"
      [lexical "עָפָר" "ʿāpār"
          "Masculine singular noun with article (heʿāpār), explicitly recalling the dust \
           formation and return of Genesis 2:7 and 3:19."
          ["dust", "earth", "mortal matter"],
       lexical "רוּחַ" "rûaḥ"
          "Feminine singular noun with article (hārûaḥ), denoting the life-breath or spirit \
           returning to God who gave it."
          ["breath", "life-force", "spirit"],
       lexical "מִשְׁפָּט" "mišpāṭ"
          "Masculine singular noun after bə in Ecclesiastes 12:14, closing the book with \
           divine scrutiny of every concealed deed, good or evil."
          ["judgment", "judicial accounting", "verdict"]]
      [mtWitness "Ecclesiastes 12:7, 13-14"
          "Ecclesiastes 12:7 closes Qoheleth's poem on aging and death; the epilogue \
           (Ecclesiastes 12:9-14) summarizes duty as fearing God, keeping commandments, and \
           facing judgment over every hidden act."
          "The return of breath to God is explicit; whether rûaḥ implies personal conscious \
           survival or impersonal life-breath returning to its Creator is contested."]
      "Aging elegy and canonical wisdom epilogue"
      "Addressed to the young (Ecclesiastes 12:1) and finally to my son (Ecclesiastes 12:12) \
       as the canonical frame for reading Qoheleth.",

    anchor "SRC.OT.WP.SONG.8.6-7" "Song of Songs" "8:6-7"
      "Love strong as death and the flame of Yah" .hebrew
      "כִּי־עַזָּה כַמָּוֶת אַהֲבָה ... רְשָׁפֶיהָ רִשְׁפֵּי אֵשׁ שַׁלְהֶבֶתְיָה"
      "kî-ʿazzâ kammāwet ʾahăbâ ... rəšāpeyhā rišpê ʾēš šalhebetyâ"
      [lexical "אַהֲבָה" "ʾahăbâ"
          "Feminine singular noun praised as fierce as death and unquenchable by rushing \
           waters (Song of Songs 8:6-7)."
          ["love", "devoted affection", "desire"],
       lexical "שַׁלְהֶבֶתְיָה" "šalhebetyâ"
          "Compound form (written as one word in Ben Asher MT, two words šalhebet yāh in Ben \
           Naphtali), combining flame with a shortened divine name or superlative suffix."
          ["flame of Yah", "mighty flame", "blazing fire"],
       lexical "חוֹתָם" "ḥôtām"
          "Masculine singular noun in the opening plea of Song of Songs 8:6 (set me as a \
           seal upon your heart), invoking an indelible mark of personal belonging."
          ["seal", "signet", "pledge of identity"]]
      [mtWitness "Song of Songs 8:6-7"
          "Ben Asher manuscripts write šalhebetyâ as a single word while Ben Naphtali divides \
           it into šalhebet yāh (flame of Yah). Song of Songs 8:7 declares that offering all \
           household wealth to buy love merits utter contempt."
          "The unpurchasable permanence of love is explicit; the presence of the divine name \
           element is grammatically debated.",
       witness "LXX, Song of Songs 8:6"
          "Renders šalhebetyâ simply as phloges autēs (its flames), reading the final syllable \
           as a pronominal suffix rather than the divine name."
          "Documents the non-theophoric grammatical construal in antiquity."]
      "Lyric love poetry and climactic wisdom reflection"
      "The woman speaks directly to her beloved about love's fierce endurance, jealousy, and \
       refusal to be bought with household wealth.",

    -- =========================================================================
    -- V. Isaiah (8 anchors)
    -- =========================================================================
    anchor "SRC.OT.WP.ISA.2.2-4" "Isaiah" "2:2-4"
      "Nations streaming to Zion and disarmament" .hebrew
      "וְכִתְּתוּ חַרְבוֹתָם לְאִתִּים וַחֲנִיתוֹתֵיהֶם לְמַזְמֵרוֹת לֹא־יִשָּׂא גוֹי אֶל־גוֹי חֶרֶב"
      "wəkittətû ḥarbôtām ləʾittîm waḥănîtôtêhem ləmazmērôt lōʾ-yiśśāʾ gôy ʾel-gôy ḥereb"
      [lexical "תּוֹרָה" "tôrâ"
          "Feminine singular noun in Isaiah 2:3 naming the divine instruction going forth from \
           Zion to guide the nations' arbitration."
          ["instruction", "law", "teaching"],
       lexical "כָּתַת" "kātat"
          "Piel perfect with waw, third common plural (wəkittətû), portraying the deliberate \
           reforging of weapons into agricultural tools."
          ["beat", "hammer", "reforge"],
       lexical "מִלְחָמָה" "milḥāmâ"
          "Feminine singular noun closing Isaiah 2:4 (nor shall they learn war anymore), \
           treating warfare as a learned practice to be unlearned."
          ["war", "armed conflict", "battle"]]
      [mtWitness "Isaiah 2:2-4"
          "Closely parallels Micah 4:1-3 (where Micah adds each person sitting unafraid under \
           vine and fig tree). Judicial arbitration by YHWH precedes disarmament."
          "The sequence from divine instruction and dispute resolution to disarmament is \
           explicit.",
       witness "1QIsa^a, Isaiah 2:2-4 (DJD XXXII)"
          "Agrees closely with MT on the pilgrimage of the nations and the conversion of \
           swords and spears into farming implements."
          "Strong textual stability across Second Temple and Masoretic witnesses."]
      "Prophetic vision of the latter days and peace among nations"
      "Addressed to Judah and Jerusalem while envisaging many peoples voluntarily seeking \
       YHWH's instruction and impartial arbitration.",

    anchor "SRC.OT.WP.ISA.6.1-8" "Isaiah" "6:1-8"
      "Throne vision of holiness and prophetic sending" .hebrew
      "קָדוֹשׁ קָדוֹשׁ קָדוֹשׁ יְהוָה צְבָאוֹת מְלֹא כָל־הָאָרֶץ כְּבוֹדוֹ ... הִנְנִי שְׁלָחֵנִי"
      "qādôš qādôš qādôš YHWH ṣəbāʾôt məlōʾ kol-hāʾāreṣ kəbôdô ... hinənî šəlāḥēnî"
      [lexical "קָדוֹשׁ" "qādôš"
          "Masculine singular adjective repeated threefold in MT Isaiah 6:3, expressing \
           superlative divine separateness and purity."
          ["holy", "set apart", "sacred"],
       lexical "כָּבוֹד" "kābôd"
          "Masculine singular noun with third singular suffix (kəbôdô), declaring that the \
           fullness of the whole earth manifests YHWH's glory."
          ["glory", "radiant weight", "honor"],
       lexical "כָּפַר" "kāpar"
          "Pual imperfect, third feminine singular (təkuppār) in Isaiah 6:7, declaring the \
           prophet's sin purged by the altar coal before commissioning."
          ["atone", "purge", "be cleansed in the Pual"]]
      [mtWitness "Isaiah 6:1-8"
          "Dated to the year King Uzziah died, contrasting a mortal king's death with YHWH \
           enthroned as eternal King. Isaiah's clean-lips crisis precedes his voluntary \
           response (hinənî šəlāḥēnî)."
          "The link between divine holiness, cleansing, and mission is central in MT.",
       witness "1QIsa^a, Isaiah 6:3 (DJD XXXII)"
          "Reads qādôš twice rather than three times (likely scribal haplography), whereas \
           both MT and LXX preserve the threefold acclamation."
          "Noteworthy Qumran variant alongside broad agreement on the throne scene."]
      "Prophetic throne vision and call narrative"
      "Isaiah reports his personal encounter in the temple council, preparing his difficult \
       message to Judah.",

    anchor "SRC.OT.WP.ISA.9.6-7" "Isaiah" "9:6-7"
      "Royal child named Mighty God and endless reign of justice" .hebrew
      "וַיִּקְרָא שְׁמוֹ פֶּלֶא יוֹעֵץ אֵל גִּבּוֹר אֲבִיעַד שַׂר־שָׁלוֹם"
      "wayyiqrāʾ šəmô peleʾ yôʿēṣ ʾēl gibbôr ʾăbîʿad śar-šālôm"
      [lexical "אֵל" "ʾēl"
          "Masculine singular noun paired with gibbôr (ʾēl gibbôr). The exact two-word title \
           designates YHWH directly in Isaiah 10:21."
          ["God", "mighty deity", "divine warrior"],
       lexical "גִּבּוֹר" "gibbôr"
          "Masculine singular adjective/noun modifying ʾēl, expressing heroic strength in \
           deliverance and rule."
          ["mighty", "heroic", "champion"],
       lexical "שָׁלוֹם" "šālôm"
          "Masculine singular noun in śar-šālôm (Prince of Peace), linked in MT Isaiah 9:6 to \
           an endless reign upheld by justice and righteousness (mišpāṭ ûṣədāqâ)."
          ["peace", "wholeness", "flourishing order"],
       lexical "קָרָא" "qārāʾ"
          "Qal imperfect with waw-consecutive, third masculine singular (wayyiqrāʾ), usable \
           either with an indefinite subject (one names him) or with YHWH as active subject."
          ["call", "name", "proclaim"]]
      [mtWitness "Isaiah 9:5-6"
          "English Isaiah 9:6-7 corresponds to MT Isaiah 9:5-6. MT writes ʾăbîʿad as one word \
           and uses active wayyiqrāʾ, leaving open whether the titles predicate deity of the \
           child or form a theophoric royal sentence-name."
          "The four titles and the endless Davidic reign of justice are explicit; whether the \
           titles ascribe divine nature to the child or function as royal throne names is \
           strongly contested.",
       witness "1QIsa^a, Isaiah 9:5 (DJD XXXII)"
          "Preserves all four Hebrew titles (writing ʾăbî ʿad as two words) and active \
           wyqrʾ."
          "Confirms the antiquity of the Hebrew throne-names including ʾēl gibbôr.",
       witness "LXX, Isaiah 9:5"
          "Condenses the Hebrew titles into Megalēs boulēs angelos (Messenger of Great \
           Counsel) followed by a promise of peace and health upon the rulers."
          "Major ancient Greek witness avoiding a direct Greek rendering of ʾēl gibbôr."]
      "Prophetic royal birth oracle"
      "Delivered amid the Syro-Ephraimite and Assyrian crisis, announcing a Davidic heir \
       whose reign breaks oppressive yokes and establishes unending justice.",

    anchor "SRC.OT.WP.ISA.11.1-9" "Isaiah" "11:1-9"
      "Spirit-endowed ruler and peaceable creation" .hebrew
      "וְיָצָא חֹטֶר מִגֵּזַע יִשָׁי ... לֹא־יָרֵעוּ וְלֹא־יַשְׁחִיתוּ בְּכָל־הַר קָדְשִׁי"
      "wəyāṣāʾ ḥōṭer miggēzaʿ yišāy ... lōʾ-yārēʿû wəlōʾ-yašḥîtû bəkol-har qodšî"
      [lexical "חֹטֶר" "ḥōṭer"
          "Masculine singular noun paired with nēṣer (branch), picturing new Davidic life \
           emerging from a felled stump."
          ["shoot", "sprout", "rod"],
       lexical "צֶדֶק" "ṣedeq"
          "Masculine singular noun in Isaiah 11:4-5 naming the standard by which the ruler \
           decides for the poor (dallîm) and the meek of the earth."
          ["righteousness", "equity", "just judgment"],
       lexical "שָׁחַת" "šāḥat"
          "Hiphil imperfect, third masculine plural under negation (lōʾ-yašḥîtû), ending \
           predatory harm across God's holy mountain as knowledge of YHWH fills the earth."
          ["destroy", "spoil", "inflict ruin"]]
      [mtWitness "Isaiah 11:1-9"
          "Links Spirit-endowed judicial impartiality (Isaiah 11:2-5) directly to peace among \
           wild animals, livestock, and children (Isaiah 11:6-9)."
          "The pairing of justice for the poor with peace among wild and tame creatures is \
           explicit; literal renewal of animal life versus figurative political readings are \
           debated.",
       witness "1QIsa^a and 4QpIsa^a (4Q161), Isaiah 11:1-5"
          "1QIsa^a matches MT closely; the Qumran pesher 4Q161 explicitly interprets the \
           shoot of Jesse as the eschatological Branch of David."
          "Demonstrates established Second Temple messianic interpretation."]
      "Messianic royal oracle and peaceable-kingdom vision"
      "Addressed to a Judah threatened by imperial felling, projecting an ideal Davidic reign \
       extending to universal knowledge of YHWH.",

    anchor "SRC.OT.WP.ISA.42.1-9" "Isaiah" "42:1-9"
      "The gentle Servant bringing justice to the nations" .hebrew
      "הֵן עַבְדִּי אֶתְמָךְ־בּוֹ ... קָנֶה רָצוּץ לֹא יִשְׁבּוֹר ... לֶאֱמֶת יוֹצִיא מִשְׁפָּט"
      "hēn ʿabdî ʾetmok-bô ... qāneh rāṣûṣ lōʾ yišbôr ... leʾĕmet yôṣîʾ mišpāṭ"
      [lexical "עֶבֶד" "ʿebed"
          "Masculine singular noun with first singular suffix (ʿabdî), naming the \
           Spirit-endowed agent commissioned by YHWH."
          ["servant", "commissioned agent"],
       lexical "מִשְׁפָּט" "mišpāṭ"
          "Masculine singular noun repeated three times in Isaiah 42:1-4 as the Servant's \
           mission to the nations and distant coastlands."
          ["justice", "right order", "true judgment"],
       lexical "רָצַץ" "rāṣaṣ"
          "Qal passive participle, masculine singular (rāṣûṣ), describing a bruised reed that \
           the Servant refuses to break while bringing forth justice."
          ["bruised", "crushed", "fragile"]]
      [mtWitness "Isaiah 42:1-9"
          "The Hebrew text leaves the Servant unnamed in Isaiah 42:1, describing a gentle \
           ministry of light to the nations (ʾôr gôyim, Isaiah 42:6) and freeing prisoners."
          "The quiet, gentle manner of establishing justice (not crying out, not breaking a \
           bruised reed) is explicit; the Servant's identity (individual or collective Israel) \
           is contested.",
       witness "1QIsa^a and LXX, Isaiah 42:1"
          "1QIsa^a matches MT in leaving the Servant unnamed; LXX inserts Jacob and Israel \
           explicitly into Isaiah 42:1 (Iakōb ho pais mou ... Israēl ho eklektos mou)."
          "Crucial textual divergence illuminating the ancient debate over the Servant's \
           referent."]
      "First prophetic Servant song and divine commission"
      "YHWH presents the Servant to an implied cosmic audience and then speaks directly to \
       the Servant about a mission spanning Israel and the nations.",

    anchor "SRC.OT.WP.ISA.55.6-11" "Isaiah" "55:6-11"
      "God's higher thoughts and the effective word" .hebrew
      "כִּי לֹא מַחְשְׁבוֹתַי מַחְשְׁבוֹתֵיכֶם ... כֵּן יִהְיֶה דְבָרִי אֲשֶׁר יֵצֵא מִפִּי לֹא־יָשׁוּב אֵלַי רֵיקָם"
      "kî lōʾ maḥšəbôtay maḥšəbôtêkem ... kēn yihyeh dəbārî ʾăšer yēṣēʾ mippî lōʾ-yāšûb ʾēlay rêqām"
      [lexical "מַחֲשָׁבָה" "maḥăšābâ"
          "Feminine plural noun contrasted between God (my thoughts) and humans (your \
           thoughts) directly after the promise of abundant pardon in Isaiah 55:7."
          ["thought", "plan", "purpose"],
       lexical "דָּבָר" "dābār"
          "Masculine singular noun with first singular suffix (dəbārî), compared to rain and \
           snow nourishing seed and bread before returning."
          ["word", "promise", "creative utterance"],
       lexical "רֵיקָם" "rêqām"
          "Adverb under negation (lōʾ-yāšûb ʾēlay rêqām), guaranteeing that God's spoken \
           purpose accomplishes what he wills."
          ["empty", "without effect", "in vain"]]
      [mtWitness "Isaiah 55:6-11"
          "Contextually grounds the highness of God's thoughts (Isaiah 55:8-9) in his \
           readiness to forgive the wicked who turn back (Isaiah 55:7), not merely abstract \
           inscrutability."
          "The pairing of radical pardon with the efficacious divine word is explicit.",
       witness "1QIsa^a, Isaiah 55:6-11 (DJD XXXII)"
          "Preserves the passage in substantial agreement with MT, confirming the rain-word \
           analogy."
          "High textual stability across Qumran and Masoretic traditions."]
      "Prophetic invitation to repentance and consolation"
      "Addressed to exilic hearers summoned to forsake wicked ways and trust YHWH's abundant \
       pardon and restorative promise.",

    anchor "SRC.OT.WP.ISA.61.1-3" "Isaiah" "61:1-3"
      "Spirit-anointed good news and Jubilee release" .hebrew
      "רוּחַ אֲדֹנָי יְהוִה עָלָי יַעַן מָשַׁח יְהוָה אֹתִי לְבַשֵּׂר עֲנָוִים ... לִקְרֹא לִשְׁבוּיִם דְּרוֹר"
      "rûaḥ ʾădōnāy YHWH ʿālāy yaʿan māšaḥ YHWH ʾōtî ləbaśśēr ʿănāwîm ... liqrōʾ lišbûyim dərôr"
      [lexical "מָשַׁח" "māšaḥ"
          "Qal perfect, third masculine singular (māšaḥ), marking prophetic and royal \
           commissioning by the Spirit of YHWH."
          ["anoint", "consecrate", "commission"],
       lexical "בָּשַׂר" "bāśar"
          "Piel infinitive construct with lə (ləbaśśēr), directing joyful proclamation \
           specifically to the afflicted and poor (ʿănāwîm)."
          ["bring good news", "announce deliverance"],
       lexical "דְּרוֹר" "dərôr"
          "Masculine singular noun echoing the Jubilee emancipation law of Leviticus 25:10."
          ["release", "liberty", "debt and captive emancipation"]]
      [mtWitness "Isaiah 61:1-3"
          "Combines prophetic Spirit-anointing, healing of the brokenhearted, Jubilee release \
           (dərôr), and the year of YHWH's favor alongside the day of vengeance."
          "MT reads pəqaḥ-qôaḥ (opening of prison) at the close of Isaiah 61:1.",
       witness "1QIsa^a and LXX, Isaiah 61:1"
          "1QIsa^a writes pqḥ qôḥ as two words; LXX renders it as typhlois anablepsin \
           (recovery of sight to the blind), the Greek form quoted in Luke 4:18."
          "Notable Hebrew-to-Greek shift shaping New Testament messianic proclamation."]
      "Prophetic self-presentation and Jubilee proclamation"
      "A Spirit-anointed herald addresses post-exilic mourners in Zion, announcing release \
       for captives, comfort for mourners, and rebuilding for Zion.",

    anchor "SRC.OT.WP.ISA.66.22-24" "Isaiah" "66:22-24"
      "Enduring new creation and corpses in abhorrence" .hebrew
      "וְיָצְאוּ וְרָאוּ בְּפִגְרֵי הָאֲנָשִׁים הַפֹּשְׁעִים בִּי כִּי תוֹלַעְתָּם לֹא תָמוּת וְאִשָּׁם לֹא תִכְבֶּה וְהָיוּ דֵרָאוֹן לְכָל־בָּשָׂר"
      "wəyāṣəʾû wərāʾû bəpigrê hāʾănāšîm happōšəʿîm bî kî tôlaʿtām lōʾ tāmût wəʾiššām lōʾ tikbeh wəhāyû dērāʾôn ləkol-bāśār"
      [lexical "פֶּגֶר" "peger"
          "Masculine plural construct (bəpigrê), explicitly designating lifeless corpses rather \
           than living persons."
          ["corpse", "dead body", "carcass"],
       lexical "תּוֹלַעַת" "tôlaʿat"
          "Feminine singular noun with third plural suffix (tôlaʿtām), picturing carrion \
           maggots consuming unburied bodies alongside unquenched fire."
          ["worm", "maggot", "larva"],
       lexical "דֵּרָאוֹן" "dērāʾôn"
          "Rare masculine singular noun occurring only here and in Daniel 12:2, naming the \
           lasting repulsion evoked by the fallen rebels."
          ["abhorrence", "revulsion", "aversion"]]
      [mtWitness "Isaiah 66:22-24"
          "Closes the book of Isaiah by contrasting the enduring new heavens and earth \
           (Isaiah 66:22-23) with worshippers viewing the corpses (pigrê) of rebels outside \
           Jerusalem."
          "Both the word corpses and the negated verbs of dying worm and quenching fire are \
           explicit; their implication for post-mortem consciousness is sharply contested.",
       witness "1QIsa^a and LXX, Isaiah 66:24"
          "1QIsa^a agrees with MT on pigrê (corpses) and dērāʾôn (abhorrence); LXX translates \
           pigrê as ta kōla (limbs/carcasses) and dērāʾôn as eis horasin (a spectacle)."
          "Ancient witnesses uniformly identify dead bodies as the visual object."]
      "Concluding prophetic vision of worship and judgment"
      "YHWH addresses worshippers from all flesh who come to Jerusalem in the enduring new \
       creation.",

    -- =========================================================================
    -- VI. Jeremiah, Lamentations, Ezekiel, and Daniel (7 anchors)
    -- =========================================================================
    anchor "SRC.OT.WP.JER.7.1-11" "Jeremiah" "7:1-11"
      "Temple sermon against cultic presumption" .hebrew
      "אַל־תִּבְטְחוּ לָכֶם אֶל־דִּבְרֵי הַשֶּׁקֶר לֵאמֹר הֵיכַל יְהוָה הֵיכַל יְהוָה הֵיכַל יְהוָה הֵמָּה ... הַמְעָרַת פָּרִצִים הָיָה הַבַּיִת הַזֶּה"
      "ʾal-tibṭəḥû lākem ʾel-dibrê haššeqer lēʾmōr hêkal YHWH hêkal YHWH hêkal YHWH hēmmâ ... haməʿārat pārîṣîm hāyâ habbayit hazzeh"
      [lexical "הֵיכָל" "hêkāl"
          "Masculine singular construct repeated threefold in MT Jeremiah 7:4 as a liturgical \
           talisman criticized as deceptive words (dibrê haššeqer)."
          ["temple", "palace", "sanctuary"],
       lexical "פָּרִיץ" "pārîṣ"
          "Masculine plural noun (written defectively pārîṣîm) after məʿārat (cave/den), \
           comparing the sanctuary to a hideout where violent wrongdoers shelter after crime."
          ["violent person", "robber", "lawbreaker"],
       lexical "יָטַב" "yāṭab"
          "Hiphil imperative with infinitive absolute (hêṭîbû) in Jeremiah 7:3 and 7:5, \
           conditioning temple security on concrete justice for alien, orphan, and widow."
          ["amend", "make good", "reform conduct"]]
      [mtWitness "Jeremiah 7:1-11"
          "Indicts worshippers who steal, murder, swear falsely, and then stand in the temple \
           declaring we are delivered, using sacred space to shield unrepented harm."
          "The rejection of trusting the temple building as cover for injustice is explicit.",
       witness "LXX, Jeremiah 7:4, 11"
          "Prints the slogan Naos kyriou (temple of the Lord) twice rather than three times, \
           consistent with the shorter Greek edition of Jeremiah, while preserving the den of \
           robbers charge."
          "Minor quantitative variation with full agreement on the ethical indictment."]
      "Prophetic temple-gate indictment"
      "Jeremiah stands at the gate of YHWH's house addressing all Judah entering to worship.",

    anchor "SRC.OT.WP.JER.17.9-10" "Jeremiah" "17:9-10"
      "The inscrutable heart searched by YHWH" .hebrew
      "עָקֹב הַלֵּב מִכֹּל וְאָנֻשׁ הוּא מִי יֵדָעֶנּוּ אֲנִי יְהוָה חֹקֵר לֵב בֹּחֵן כְּלָיוֹת"
      "ʿāqōb hallēb mikkōl wəʾānuš hûʾ mî yēdāʿennû ʾănî YHWH ḥōqēr lēb bōḥēn kəlāyôt"
      [lexical "עָקֹב" "ʿāqōb"
          "Masculine singular adjective predicated of the heart, evoking uneven ground, \
           heel-grasping, or deceptive crookedness."
          ["deceitful", "crooked", "insidious"],
       lexical "אָנַשׁ" "ʾānaš"
          "Qal passive participle, masculine singular (written defectively ʾānuš), describing \
           an ailment beyond human self-cure."
          ["incurably sick", "desperately frail", "gravely wounded"],
       lexical "בָּחַן" "bāḥan"
          "Qal active participle, masculine singular (bōḥēn) paired with ḥōqēr (searching), \
           applying metallurgical assay imagery to YHWH's testing of motives."
          ["test", "assay", "examine"]]
      [mtWitness "Jeremiah 17:9-10"
          "Answers the rhetorical question who can know it? with YHWH's sole searching of \
           heart and inward parts (kəlāyôt) to repay according to conduct."
          "The contrast between human inability to fathom the heart and divine scrutiny is \
           explicit.",
       witness "LXX, Jeremiah 17:9"
          "Renders ʿāqōb hallēb as batheia hē kardia (the heart is deep beyond all things) \
           and asks who will know a human being, emphasizing inscrutable depth."
          "Early Greek witness emphasizing the heart's hidden depth alongside human weakness."]
      "Wisdom-inflected prophetic saying"
      "Follows the two-ways blessing and curse (Jeremiah 17:5-8), warning Judah against \
       self-deceptive trust in human power or unjust gain.",

    anchor "SRC.OT.WP.JER.29.4-7" "Jeremiah" "29:4-7"
      "Seeking the welfare of the city of exile" .hebrew
      "וְדִרְשׁוּ אֶת־שְׁלוֹם הָעִיר אֲשֶׁר הִגְלֵיתִי אֶתְכֶם שָׁמָּה וְהִתְפַּלְלוּ בַעֲדָהּ אֶל־יְהוָה"
      "wədiršû ʾet-šəlôm hāʿîr ʾăšer higlêtî ʾetkem šāmmâ wəhitpalləlû baʿădāh ʾel-YHWH"
      [lexical "דָּרַשׁ" "dāraš"
          "Qal imperative, masculine plural with waw (wədiršû), commanding active civic \
           pursuit of the host city's flourishing."
          ["seek", "pursue", "care for"],
       lexical "שָׁלוֹם" "šālôm"
          "Masculine singular construct governing the city (šəlôm hāʿîr), tying the exiles' \
           own well-being to Babylon's public peace."
          ["welfare", "peace", "civic flourishing"],
       lexical "פָּלַל" "pālal"
          "Hithpael imperative, masculine plural (wəhitpalləlû), directing intercessory prayer \
           to YHWH on behalf of a pagan imperial capital."
          ["pray", "intercede"]]
      [mtWitness "Jeremiah 29:4-7"
          "Instructs exiles to build houses, plant gardens, form families, and pray for \
           Babylon's peace, rejecting prophetic illusions of instant political overthrow."
          "The linkage of exilic welfare to the host city's shalom is explicit in MT.",
       witness "LXX, Jeremiah 36:7"
          "Appears under LXX Jeremiah 36 and reads tēs gēs (the land) rather than the city \
           while preserving the command to seek peace and pray for it."
          "Confirms the command to seek peace and pray for the host community across \
           Jeremiah's two major text forms."]
      "Prophetic letter to diaspora exiles"
      "Jeremiah writes from Jerusalem to the elders, priests, prophets, and all the people \
       deported by Nebuchadnezzar to Babylon.",

    anchor "SRC.OT.WP.JER.31.31-34" "Jeremiah" "31:31-34"
      "The new covenant written upon the heart" .hebrew
      "וְכָרַתִּי אֶת־בֵּית יִשְׂרָאֵל וְאֶת־בֵּית יְהוּדָה בְּרִית חֲדָשָׁה ... נָתַתִּי אֶת־תּוֹרָתִי בְּקִרְבָּם וְעַל־לִבָּם אֶכְתְּבֶנָּה"
      "wəkārattî ʾet-bêt yiśrāʾēl wəʾet-bêt yəhûdâ bərît ḥădāšâ ... nātattî ʾet-tôrātî bəqirbām wəʿal-libbām ʾektəbennâ"
      [lexical "בְּרִית" "bərît"
          "Feminine singular noun modified by ḥădāšâ (new), the sole explicit occurrence of \
           the phrase new covenant in the Old Testament."
          ["covenant", "solemn compact", "treaty"],
       lexical "תּוֹרָה" "tôrâ"
          "Feminine singular noun with first singular suffix (tôrātî), relocated from external \
           stone tablets into the inward person."
          ["instruction", "law", "covenant teaching"],
       lexical "סָלַח" "sālaḥ"
          "Qal imperfect, first common singular (ʾeslaḥ) in English Jeremiah 31:34, grounding \
           direct universal knowledge of YHWH in decisive forgiveness of iniquity."
          ["forgive", "pardon"]]
      [mtWitness "Jeremiah 31:30-33"
          "English Jeremiah 31:31-34 corresponds to MT Jeremiah 31:30-33 (since MT 30:25 is \
           English 31:1). MT Jeremiah 31:31 (English 31:32) reads ʾānōkî bāʿaltî bām (though I \
           was a husband/master to them)."
          "Internalized instruction, shared knowledge of YHWH from least to greatest, and \
           forgiveness form a unified promise.",
       witness "LXX, Jeremiah 38:31-34"
          "Translates bāʿaltî bām as ēmelēsa autōn (I disregarded them, cited in Hebrews 8:9) \
           and renders bərît ḥădāšâ as diathēkēn kainēn."
          "Documents the Greek wording quoted in Hebrews 8:8-12."]
      "Prophetic oracle of covenant renewal"
      "Within the Book of Consolation, YHWH addresses reunited Israel and Judah promising \
       inwardly written Torah and pardon.",

    anchor "SRC.OT.WP.LAM.3.21-33" "Lamentations" "3:21-33"
      "Steadfast mercies and reluctant affliction" .hebrew
      "חַסְדֵי יְהוָה כִּי לֹא־תָמְנוּ כִּי לֹא־כָלוּ רַחֲמָיו ... כִּי לֹא יִזְנַח לְעוֹלָם אֲדֹנָי ... כִּי לֹא עִנָּה מִלִּבּוֹ"
      "ḥasdê YHWH kî lōʾ-tāmnû kî lōʾ-kālû raḥămāyw ... kî lōʾ yiznaḥ ləʿôlām ʾădōnāy ... kî lōʾ ʿinnâ millibbô"
      [lexical "זָנַח" "zānaḥ"
          "Qal imperfect, third masculine singular under negation with ləʿôlām (lōʾ yiznaḥ \
           ləʿôlām), denying that the Lord's rejection is permanent."
          ["cast off", "reject", "spurn"],
       lexical "עָנָה" "ʿānâ"
          "Piel perfect, third masculine singular with negation and millibbô (lōʾ ʿinnâ \
           millibbô), stating that God does not afflict or grieve mortals from his heart."
          ["afflict", "humble", "cause suffering"],
       lexical "חֶסֶד" "ḥesed"
          "Masculine plural construct (ḥasdê YHWH) paired with unfailing compassions \
           (raḥămāyw) renewed every morning."
          ["steadfast love", "loyal mercies", "covenant faithfulness"]]
      [mtWitness "Lamentations 3:22, 31-33"
          "MT Lamentations 3:22 reads first-person plural tāmnû (we are not consumed), while \
           Syriac Peshitta and Targum point to third-person plural tammû (they have not \
           ceased). Verses 31-33 explicitly deny perpetual casting off and willing affliction."
          "Both the denial of endless rejection and the covenant-exile context are clear; \
           whether these words extend beyond Israel's exile to final judgment is contested.",
       witness "LXX, Lamentations 3:31-33"
          "Major Greek manuscripts omit the first colon of Lamentations 3:22, while clearly \
           preserving verses 31-33 (ouk eis ton aiōna apōsetai kyrios; ouk apekrithē apo \
           kardias autou)."
          "Strong ancient witness to the boundedness of divine rejection and grief."]
      "Triple alphabetic acrostic lament and hope reflection"
      "A representative sufferer speaks after Jerusalem's destruction, calling the stricken \
       community to wait in hope for covenant mercy.",

    anchor "SRC.OT.WP.EZEK.34.1-16" "Ezekiel" "34:1-16"
      "Indictment of predatory shepherds and divine rescue" .hebrew
      "וּבְחָזְקָה רְדִיתֶם אֹתָם וּבְפָרֶךְ ... הִנְנִי־אָנִי וְדָרַשְׁתִּי אֶת־צֹאנִי וּבִקַּרְתִּים"
      "ûbəḥozqâ rədîtem ʾōtām ûbəpārek ... hinənî-ʾānî wədāraštî ʾet-ṣōʾnî ûbiqqartîm"
      [lexical "פֶּרֶךְ" "perek"
          "Masculine singular noun in pausal form (ûbəpārek), the same term describing \
           Egyptian slave-driving in Exodus 1:13-14, here applied to Israel's own rulers."
          ["ruthlessness", "harshness", "brutal severity"],
       lexical "רָעָה" "rāʿâ"
          "Qal participle and finite forms throughout Ezekiel 34:2-15 contrasting shepherds \
           who feed themselves with YHWH who feeds the flock in justice."
          ["shepherd", "pasture", "tend"],
       lexical "בָּקַר" "bāqar"
          "Piel perfect with waw, first common singular with third plural suffix (ûbiqqartîm), \
           expressing attentive personal search for scattered sheep."
          ["seek out", "inspect with care", "search for"]]
      [mtWitness "Ezekiel 34:4, 11"
          "Catalogs leadership failure (neglecting the weak, sick, injured, strayed, and lost) \
           before YHWH removes exploitative shepherds and assumes direct pastoral care."
          "The link between self-serving rule, harshness (perek), and divine intervention is \
           explicit."]
      "Prophetic judgment oracle against leaders and salvation promise"
      "Ezekiel prophesies against the shepherds (rulers) of Israel while promising healing \
       and justice to the scattered flock.",

    anchor "SRC.OT.WP.EZEK.36.25-27" "Ezekiel" "36:25-27"
      "Cleansing water, heart of flesh, and indwelling Spirit" .hebrew
      "וְנָתַתִּי לָכֶם לֵב חָדָשׁ וְרוּחַ חֲדָשָׁה אֶתֵּן בְּקִרְבְּכֶם ... וְאֶת־רוּחִי אֶתֵּן בְּקִרְבְּכֶם"
      "wənātattî lākem lēb ḥādāš wərûaḥ ḥădāšâ ʾettēn bəqirbəkem ... wəʾet-rûḥî ʾettēn bəqirbəkem"
      [lexical "טָהֵר" "ṭāhēr"
          "Piel perfect with waw (wəṭihartî) in Ezekiel 36:25 after sprinkling clean water, \
           uniting ritual cleansing language with moral deliverance from idols."
          ["cleanse", "purify"],
       lexical "בָּשָׂר" "bāśār"
          "Masculine singular noun in lēb bāśār (heart of flesh) replacing lēb hāʾeben (heart \
           of stone) in Ezekiel 36:26, denoting moral responsiveness."
          ["flesh", "living responsive tissue"],
       lexical "רוּחַ" "rûaḥ"
          "Moves from a new spirit (rûaḥ ḥădāšâ, Ezekiel 36:26) to my Spirit (rûḥî, Ezekiel \
           36:27), enabling faithful observance of statutes."
          ["spirit", "breath", "divine Spirit"]]
      [mtWitness "Ezekiel 36:25-27"
          "Attributes internal transformation to YHWH's unilateral initiative for the sake of \
           his holy name, issuing in covenant obedience."
          "The sequence from cleansing to new heart and indwelling Spirit is explicit in MT.",
       witness "Papyrus 967 and Codex Vaticanus (B), Ezekiel 36"
          "Early Greek Papyrus 967 lacks Ezekiel 36:23b-38 and places Ezekiel 37 directly \
           before Ezekiel 38-39, whereas MT and Vaticanus include Ezekiel 36:25-27."
          "Major textual witness showing an earlier, shorter Greek sequence while MT and \
           Vaticanus preserve the full promise."]
      "Prophetic oracle of exilic restoration and inner renewal"
      "YHWH addresses the dispersed house of Israel, promising return to the land paired with \
       radical inward moral renewal.",

    anchor "SRC.OT.WP.DAN.7.9-10" "Daniel" "7:9-10"
      "Heavenly court of the Ancient of Days and opened books" .aramaic
      "עַתִּיק יוֹמִין יְתִב ... דִּינָא יְתִב וְסִפְרִין פְּתִיחוּ"
      "ʿattîq yômîn yətib ... dînāʾ yətib wəsiprîn pətîḥû"
      [lexical "עַתִּיק" "ʿattîq"
          "Biblical Aramaic masculine singular adjective in construct with yômîn (days), \
           designating the venerable eternal Judge."
          ["ancient", "advanced in days", "venerable"],
       lexical "דִּין" "dîn"
          "Biblical Aramaic emphatic singular noun (dînāʾ), naming the heavenly tribunal \
           convening in judgment over imperial beasts."
          ["court", "tribunal", "judgment"],
       lexical "סְפַר" "səpar"
          "Biblical Aramaic masculine plural absolute (siprîn) with Peil passive verb \
           pətîḥû (were opened), representing written court records."
          ["book", "scroll", "court record"]]
      [mtWitness "Daniel 7:9-10"
          "Written in Biblical Aramaic. Plural thrones (korsāwān) are placed before the \
           Ancient of Days takes his seat, fire streams forth, myriad attendants stand ready, \
           and books are opened prior to the verdict."
          "Public courtroom procedure (a convened tribunal and opened scrolls) is explicit \
           in the Aramaic text.",
       witness "Old Greek and Theodotion, Daniel 7:9-10"
          "Both Greek versions preserve plural thrones (thronoi etethēsan), the Ancient of \
           Days (palaios hēmerōn), the seated court (kritērion ekathisen), and opened books \
           (bibloi ēnoichthēsan)."
          "Strong agreement across Aramaic and both ancient Greek traditions."]
      "Aramaic apocalyptic courtroom vision"
      "Daniel records a night vision reassuring persecuted faithful communities that brutal \
       empires stand accountable before an impartial heavenly court.",

    -- =========================================================================
    -- VII. Minor Prophets: Hosea, Jonah, Habakkuk, and Zechariah (5 anchors)
    -- =========================================================================
    anchor "SRC.OT.WP.HOS.6.6" "Hosea" "6:6"
      "Steadfast love and knowledge of God over sacrifice" .hebrew
      "כִּי חֶסֶד חָפַצְתִּי וְלֹא־זָבַח וְדַעַת אֱלֹהִים מֵעֹלוֹת"
      "kî ḥesed ḥāpaṣtî wəlōʾ-zābaḥ wədaʿat ʾĕlōhîm mēʿōlôt"
      [lexical "חֶסֶד" "ḥesed"
          "Masculine singular noun fronted as the primary object of divine delight (ḥāpaṣtî), \
           contrasted with animal sacrifice."
          ["steadfast love", "covenant loyalty", "mercy"],
       lexical "דַּעַת" "daʿat"
          "Feminine singular construct governing ʾĕlōhîm, denoting relational, ethically \
           faithful knowledge of God (cf. Hosea 4:1-2)."
          ["knowledge", "covenant acknowledgment", "relational fidelity"],
       lexical "זֶבַח" "zebaḥ"
          "Masculine singular noun in pausal form (zābaḥ) under negation, parallel to the \
           comparative preposition min on burnt offerings (mēʿōlôt)."
          ["sacrifice", "ritual slaughter", "cultic offering"]]
      [mtWitness "Hosea 6:6"
          "The parallel comparative min in the second colon (rather than burnt offerings) \
           clarifies that wəlōʾ-zābaḥ expresses relative priority rather than necessarily \
           abolishing sacrifice altogether."
          "The primacy of relational loyalty and moral knowledge over ritual is explicit.",
       witness "LXX, Hosea 6:6"
          "Translates wəlōʾ-zābaḥ with comparative ē (eleos thelō ē thysian, I desire mercy \
           rather than sacrifice), echoed in Matthew 9:13 and 12:7."
          "Confirms the comparative prioritization of mercy over ritual in antiquity."]
      "Prophetic covenant lawsuit oracle"
      "YHWH addresses Ephraim and Judah whose fleeting loyalty vanishes like morning mist \
       despite continued temple sacrifices.",

    anchor "SRC.OT.WP.HOS.11.8-9" "Hosea" "11:8-9"
      "Divine compassion overturning wrath" .hebrew
      "נֶהְפַּךְ עָלַי לִבִּי יַחַד נִכְמְרוּ נִחוּמָי ... כִּי אֵל אָנֹכִי וְלֹא־אִישׁ בְּקִרְבְּךָ קָדוֹשׁ"
      "nehpak ʿālay libbî yaḥad nikmərû niḥûmāy ... kî ʾēl ʾānōkî wəlōʾ-ʾîš bəqirbəkā qādôš"
      [lexical "הָפַךְ" "hāpak"
          "Niphal perfect, third masculine singular (nehpak) with libbî (my heart), depicting \
           intense divine recoil from destroying Ephraim."
          ["be overturned", "recoil", "turn within"],
       lexical "כָּמַר" "kāmar"
          "Niphal perfect, third common plural (nikmərû) with niḥûmāy (my compassions), \
           expressing ardent, stirred compassion."
          ["grow warm", "be stirred deeply", "kindle with compassion"],
       lexical "קָדוֹשׁ" "qādôš"
          "Masculine singular adjective identifying divine holiness not as destructive \
           vindictiveness, but as God's distinct refusal to act like a wrathful mortal."
          ["Holy One", "set apart", "distinct from mortals"]]
      [mtWitness "Hosea 11:8-9"
          "YHWH defines his deity (for I am God and not a mortal, the Holy One in your midst) \
           precisely as the reason he will not execute burning anger to total ruin."
          "The striking emotional imagery and explicit contrast with human anger are clear in \
           MT; how this emotional language relates to God's unchanging nature is contested."]
      "Prophetic divine soliloquy"
      "YHWH speaks in parental agony over wayward Ephraim, turning away from total \
       annihilation like Admah and Zeboiim.",

    anchor "SRC.OT.WP.JON.4.10-11" "Jonah" "4:10-11"
      "Divine compassion extending to Nineveh and many animals" .hebrew
      "וַאֲנִי לֹא אָחוּס עַל־נִינְוֵה הָעִיר הַגְּדוֹלָה ... וּבְהֵמָה רַבָּה"
      "waʾănî lōʾ ʾāḥûs ʿal-nînəwēh hāʿîr haggədôlâ ... ûbəhēmâ rabbâ"
      [lexical "חוּס" "ḥûs"
          "Qal imperfect, first common singular (ʾāḥûs), parallel to Jonah's pity for the \
           plant in Jonah 4:10 and expressing tender sparing concern."
          ["spare", "have compassion on", "pity"],
       lexical "בְּהֵמָה" "bəhēmâ"
          "Feminine singular collective noun closing the entire book of Jonah alongside \
           rabbâ (many/much), explicitly counting nonhuman animals among those spared."
          ["animals", "livestock", "beasts"],
       lexical "נִינְוֵה" "nînəwēh"
          "Proper noun designating the imperial Assyrian capital, enemy of Israel yet object \
           of divine mercy."
          ["Nineveh"]]
      [mtWitness "Jonah 4:10-11"
          "The book ends on an unanswered divine question citing more than 120,000 persons \
           unable to distinguish right from left and also many animals (ûbəhēmâ rabbâ)."
          "Explicit inclusion of nonhuman animals in the rationale for divine sparing is \
           unmistakable in MT.",
       witness "MurXII and LXX, Jonah 4:11"
          "The Wadi Murabba'at Minor Prophets Scroll confirms the MT consonantal text; LXX \
           renders ûbəhēmâ rabbâ as kai ktēnē polla (and many cattle/animals)."
          "Stable across Hebrew and Greek witnesses through the final words of the book."]
      "Prophetic narrative and didactic dialogue"
      "YHWH confronts an angry Israelite prophet outside Nineveh, inviting readers to share \
       God's mercy toward foreign enemies and nonhuman creatures.",

    anchor "SRC.OT.WP.HAB.2.4" "Habakkuk" "2:4"
      "The righteous shall live by faithfulness" .hebrew
      "הִנֵּה עֻפְּלָה לֹא־יָשְׁרָה נַפְשׁוֹ בּוֹ וְצַדִּיק בֶּאֱמוּנָתוֹ יִחְיֶה"
      "hinnēh ʿuppəlâ lōʾ-yāšərâ napšô bô wəṣaddîq beʾĕmûnātô yiḥyeh"
      [lexical "אֱמוּנָה" "ʾĕmûnâ"
          "Feminine singular noun with bə and third masculine singular suffix (beʾĕmûnātô), \
           denoting steadfast reliability, loyalty, or trusting fidelity."
          ["faithfulness", "steadfastness", "trusting faith"],
       lexical "צַדִּיק" "ṣaddîq"
          "Masculine singular adjective used substantivally, contrasted with the puffed-up \
           oppressor whose spirit is not upright."
          ["righteous person", "just one"],
       lexical "חָיָה" "ḥāyâ"
          "Qal imperfect, third masculine singular (yiḥyeh), promising survival and enduring \
           life through imperial upheaval."
          ["live", "survive", "endure in life"]]
      [mtWitness "Habakkuk 2:4"
          "MT attaches the third-person suffix (his faithfulness) to ʾĕmûnâ, referring either \
           to the righteous person's steadfastness or (on some readings) to the vision's \
           reliability."
          "The first verb ʿuppəlâ is rare and textually difficult; the second colon is clear \
           while its suffix differs from LXX.",
       witness "1QpHab (Pesher Habakkuk, col. VIII 1-3)"
          "Preserves consonantal wṣdyq bʾmwntw yḥyh and applies it to Torah-observant \
           believers in Judah delivered for their faithfulness."
          "Important Qumran witness matching MT's third-person suffix.",
       witness "LXX, Habakkuk 2:4"
          "Reads ek pisteōs mou (by my faithfulness, first-person divine pronoun), whereas \
           Paul in Romans 1:17 and Galatians 3:11 quotes ek pisteōs without the pronoun."
          "Classic textual and exegetical fork between human steadfastness and divine \
           faithfulness."]
      "Prophetic oracle inscribed on tablets"
      "YHWH answers Habakkuk's protest against violence and Babylonian tyranny, giving a \
       watchtower word for patient endurance.",

    anchor "SRC.OT.WP.ZECH.12.10" "Zechariah" "12:10"
      "Spirit of grace and looking on the pierced one" .hebrew
      "וְשָׁפַכְתִּי עַל־בֵּית דָּוִיד ... רוּחַ חֵן וְתַחֲנוּנִים וְהִבִּיטוּ אֵלַי אֵת אֲשֶׁר־דָּקָרוּ"
      "wəšāpaktî ʿal-bêt dāwîd ... rûaḥ ḥēn wətaḥănûnîm wəhibbîṭû ʾēlay ʾēt ʾăšer-dāqārû"
      [lexical "חֵן" "ḥēn"
          "Masculine singular noun paired with taḥănûnîm (pleas for mercy), characterizing \
           the outpoured spirit that awakens penitent mourning."
          ["grace", "favor", "compassion"],
       lexical "דָּקַר" "dāqar"
          "Qal perfect, third common plural in pausal form (dāqārû), consistently used in \
           Biblical Hebrew for fatal piercing by a weapon."
          ["pierce", "stab through", "thrust through"],
       lexical "נָבַט" "nābaṭ"
          "Hiphil perfect with waw, third common plural (wəhibbîṭû), followed by first-person \
           ʾēlay (on me) in MT before shifting to third-person ʿālāyw (for him)."
          ["look upon", "gaze at", "regard"]]
      [mtWitness "Zechariah 12:10"
          "Leningrad Codex reads first-person ʾēlay (on me whom they pierced) while the \
           immediately following mourning clause shifts to third-person ʿālāyw (for him). \
           Some medieval Hebrew manuscripts and Theodotion read third-person ʾēlāyw (on him)."
          "The pronoun shift between ʾēlay and ʿālāyw is a classic textual and theological \
           crux.",
       witness "LXX, Zechariah 12:10"
          "Preserves first-person pros me (to me) but renders dāqārû as katōrchēsanto \
           (mocked/danced triumphantly against), apparently reading metathesized rāqədû."
          "Demonstrates ancient scribal sensitivity to the jarring phrase piercing YHWH."]
      "Post-exilic prophetic oracle of Jerusalem's deliverance and penitence"
      "YHWH addresses the house of David and the inhabitants of Jerusalem, promising a \
       cleansing spirit of remorse and restoration."
  ]

/-- Interpretive options keyed to Old Testament Wisdom and Prophetic sources,
keeping contested readings explicit alongside their textual grounds. -/
def otWisdomProphetsReadings : List ReadingOption :=
  [
    -- I. Job
    { readingId := "R.OTWP.JOB1.DISINTERESTED_DEVOTION"
      sourceId := "SRC.OT.WP.JOB.1.6-12"
      label := "Devotion for nothing tested under permitted loss rather than automatic reward"
      originalBasis := "הַחִנָּם יָרֵא אִיּוֹב אֱלֹהִים tests whether reverence for God endures without guaranteed wealth or protection"
      formalParameterTag := "theodicy.job1.disinterested_devotion_over_transactionalism"
      isContested := false },

    { readingId := "R.OTWP.JOB13.QERE_DEFIANT_TRUST"
      sourceId := "SRC.OT.WP.JOB.13.15"
      label := "Qere reading (לוֹ): defiant fidelity hoping in God even under lethal threat while demanding an honest hearing"
      originalBasis := "Masoretic Qere לוֹ אֲיַחֵל ('in him I will wait/hope') paired with אַךְ־דְּרָכַי אֶל־פָּנָיו אוֹכִיחַ unites radical trust with refusal to flatter God falsely"
      formalParameterTag := "theodicy.job13.defiant_trust_and_truthful_protest"
      isContested := true },

    { readingId := "R.OTWP.JOB13.KETIV_DESPERATE_LITIGATION"
      sourceId := "SRC.OT.WP.JOB.13.15"
      label := "Ketiv reading (לֹא): bleak expectation of death paired with fearless insistence on defending one's integrity before God"
      originalBasis := "Consonantal Ketiv לֹא אֲיַחֵל ('I have no hope / I will not wait') depicts Job abandoning survival optimism while still asserting moral truth to God's face"
      formalParameterTag := "theodicy.job13.hopeless_yet_truthful_litigation"
      isContested := true },

    { readingId := "R.OTWP.JOB19.BODILY_VINDICATION"
      sourceId := "SRC.OT.WP.JOB.19.25-27"
      label := "Bodily resurrection or embodied post-mortem vindication in which Job sees God in restored flesh"
      originalBasis := "גֹּאֲלִי חָי ... וּמִבְּשָׂרִי אֶחֱזֶה אֱלוֹהַּ construing מִן as vantage point ('from/in my flesh') alongside seeing God with his own eyes (Job 19:27)"
      formalParameterTag := "eschatology.job19.embodied_postmortem_vindication"
      isContested := true },

    { readingId := "R.OTWP.JOB19.LEGAL_VINDICATOR"
      sourceId := "SRC.OT.WP.JOB.19.25-27"
      label := "Legal kinsman-vindicator clearing Job's name on earth or seen in a non-resurrection encounter apart from wasted flesh"
      originalBasis := "גֹּאֵל as legal defender standing upon the dust (ʿal-ʿāpār) with privative מִבְּשָׂרִי ('without/apart from my wasted flesh'), without presupposing developed resurrection doctrine"
      formalParameterTag := "theodicy.job19.forensic_vindicator_without_resurrection"
      isContested := true },

    { readingId := "R.OTWP.JOB28.EPISTEMIC_HUMILITY_WISDOM"
      sourceId := "SRC.OT.WP.JOB.28.12-28"
      label := "The hidden place of wisdom lies beyond human mining and search; human wisdom is reverence for the Lord and turning from evil"
      originalBasis := "וְהַחָכְמָה מֵאַיִן תִּמָּצֵא answered by הֵן יִרְאַת אֲדֹנָי הִיא חָכְמָה וְסוּר מֵרָע בִּינָה"
      formalParameterTag := "epistemology.job28.creaturely_limits_and_moral_wisdom"
      isContested := false },

    { readingId := "R.OTWP.JOB31.SHARED_CREATION_EQUALITY"
      sourceId := "SRC.OT.WP.JOB.31.1-40"
      label := "Shared formation by the same Maker in the womb grounds the right of household servants to a fair hearing"
      originalBasis := "הֲלֹא־בַבֶּטֶן עֹשֵׂנִי עָשָׂהוּ directly justifies honoring the מִשְׁפָּט (legal cause) of male and female servants in Job 31:13-15"
      formalParameterTag := "ethics.job31.shared_origin_grounds_equal_legal_standing"
      isContested := false },

    -- II. Psalms
    { readingId := "R.OTWP.PS8.HUMBLE_STEWARDSHIP_DOMINION"
      sourceId := "SRC.OT.WP.PS.8.3-8"
      label := "Delegated creaturely stewardship crowning frail humanity with dignity just below God (ʾĕlōhîm)"
      originalBasis := "מָה־אֱנוֹשׁ ... וְכָבוֹד וְהָדָר תְּעַטְּרֵהוּ with MT מֵאֱלֹהִים ('than God') framing rule over animals as humble vice-regency"
      formalParameterTag := "anthropology.ps8.frail_dignity_and_stewardship"
      isContested := true },

    { readingId := "R.OTWP.PS8.LOWER_THAN_HEAVENLY_BEINGS"
      sourceId := "SRC.OT.WP.PS.8.3-8"
      label := "Hierarchical placement beneath heavenly council beings (LXX angels), read messianically of the humbled and exalted Son"
      originalBasis := "MT מֵאֱלֹהִים rendered by LXX Psalm 8:6 as παρ᾽ ἀγγέλους ('than angels') and applied to Jesus in Hebrews 2:6-9"
      formalParameterTag := "christology.ps8.lower_than_angels_exaltation"
      isContested := true },

    { readingId := "R.OTWP.PS13.HONEST_LAMENT_SUSTAINING_TRUST"
      sourceId := "SRC.OT.WP.PS.13.1-6"
      label := "Candid protest against perceived divine hiddenness integrated into resilient covenant trust"
      originalBasis := "Fourfold עַד־אָנָה ('how long?') transitions without denying present pain into וַאֲנִי בְּחַסְדְּךָ בָטַחְתִּי"
      formalParameterTag := "hiddenness.ps13.canonical_lament_with_covenant_trust"
      isContested := false },

    { readingId := "R.OTWP.PS16.DELIVERANCE_FROM_PREMATURE_DEATH"
      sourceId := "SRC.OT.WP.PS.16.8-11"
      label := "Confidence in protection from untimely death and the grave during mortal life"
      originalBasis := "לֹא־תַעֲזֹב נַפְשִׁי לִשְׁאוֹל ... שָׁחַת ('pit/grave') reflecting standard Psalm petitions for preservation from fatal peril"
      formalParameterTag := "soteriology.ps16.preservation_from_untimely_death"
      isContested := true },

    { readingId := "R.OTWP.PS16.RESURRECTION_HOPE_BEYOND_CORRUPTION"
      sourceId := "SRC.OT.WP.PS.16.8-11"
      label := "Hope of enduring communion beyond death, read messianically of bodily preservation from decay"
      originalBasis := "Qere singular חֲסִידְךָ paired with LXX διαφθοράν ('corruption') and eternal pleasures at God's right hand (Psalm 16:11)"
      formalParameterTag := "eschatology.ps16.resurrection_hope_beyond_corruption"
      isContested := true },

    { readingId := "R.OTWP.PS23.ACCOMPANIMENT_IN_DARKNESS"
      sourceId := "SRC.OT.WP.PS.23.1-6"
      label := "Shepherding presence walks with the speaker through mortal danger rather than promising escape from hardship"
      originalBasis := "בְּגֵיא צַלְמָוֶת לֹא־אִירָא רָע כִּי־אַתָּה עִמָּדִי pivots to intimate presence inside, not around, the dark valley"
      formalParameterTag := "providence.ps23.presence_within_mortal_darkness"
      isContested := false },

    { readingId := "R.OTWP.PS51.INWARD_RECREATION_OVER_RITUAL"
      sourceId := "SRC.OT.WP.PS.51.1-17"
      label := "Repentance asks God to create a clean heart and offers a broken spirit rather than outward sacrifice alone"
      originalBasis := "לֵב טָהוֹר בְּרָא־לִי אֱלֹהִים ... זִבְחֵי אֱלֹהִים רוּחַ נִשְׁבָּרָה invokes the uniquely divine verb בָּרָא for moral renewal"
      formalParameterTag := "formation.ps51.inward_recreation_and_contrite_truthfulness"
      isContested := false },

    { readingId := "R.OTWP.PS73.SANCTUARY_PERSPECTIVE_TEMPORAL"
      sourceId := "SRC.OT.WP.PS.73.1-28"
      label := "Entering the sanctuary corrects envy of the prosperous wicked by finding highest good in nearness to God"
      originalBasis := "אֶל־מִקְדְּשֵׁי־אֵל אָבִינָה לְאַחֲרִיתָם ... קִרְבַת אֱלֹהִים לִי־טוֹב resolves the psalmist's envy in present communion without specifying an afterlife"
      formalParameterTag := "theodicy.ps73.sanctuary_reorientation_present_communion"
      isContested := true },

    { readingId := "R.OTWP.PS73.ETERNAL_COMMUNION_BEYOND_DEATH"
      sourceId := "SRC.OT.WP.PS.73.1-28"
      label := "Communion with God endures even when flesh and heart fail, anticipating post-mortem reception into glory"
      originalBasis := "וְאַחַר כָּבוֹד תִּקָּחֵנִי (Psalm 73:24, echoing Enoch's taking) paired with כָּלָה שְׁאֵרִי וּלְבָבִי ... וְחֶלְקִי אֱלֹהִים לְעוֹלָם (Psalm 73:26)"
      formalParameterTag := "eschatology.ps73.abiding_communion_beyond_bodily_failure"
      isContested := true },

    { readingId := "R.OTWP.PS90.FINITUDE_GROUNDS_WISDOM"
      sourceId := "SRC.OT.WP.PS.90.1-12"
      label := "Acknowledging human transience before divine eternity disciplines pride and cultivates practical wisdom"
      originalBasis := "אֶלֶף שָׁנִים בְּעֵינֶיךָ כְּיוֹם אֶתְמוֹל ... לִמְנוֹת יָמֵינוּ כֵּן הוֹדַע וְנָבִא לְבַב חָכְמָה"
      formalParameterTag := "epistemology.ps90.mortal_finitude_cultivates_wisdom"
      isContested := false },

    { readingId := "R.OTWP.PS110.DIVINE_CO_ENTHRONEMENT"
      sourceId := "SRC.OT.WP.PS.110.1-4"
      label := "Divine co-enthronement: the messianic Lord shares YHWH's heavenly throne and holds an eternal Melchizedekian priesthood"
      originalBasis := "שֵׁב לִימִינִי paired with LXX κύριος τῷ κυρίῳ μου and sworn eternal priesthood (כֹהֵן לְעוֹלָם), cited in the New Testament to describe the Messiah sharing God's rule"
      formalParameterTag := "christology.ps110.divine_co_enthronement_and_eternal_priesthood"
      isContested := true },

    { readingId := "R.OTWP.PS110.DELEGATED_DAVIDIC_AGENT"
      sourceId := "SRC.OT.WP.PS.110.1-4"
      label := "Delegated Davidic agent: a court oracle honoring a human Israelite king as my lord (אֲדֹנִי) under YHWH's delegated authority"
      originalBasis := "MT vocalization לַאדֹנִי (distinct from divine אֲדֹנָי in Psalm 110:5) addressing a human monarch enthroned in Zion as YHWH's vicegerent"
      formalParameterTag := "christology.ps110.delegated_human_davidic_vicegerent"
      isContested := true },

    { readingId := "R.OTWP.PS139.EXHAUSTIVE_KNOWLEDGE_EMBODIED_WORTH"
      sourceId := "SRC.OT.WP.PS.139.1-18"
      label := "Thorough divine knowledge and formation in the womb ground personal worth and open self-examination before God"
      originalBasis := "יְהוָה חֲקַרְתַּנִי וַתֵּדָע ... תְּסֻכֵּנִי בְּבֶטֶן אִמִּי ... גָּלְמִי רָאוּ עֵינֶיךָ"
      formalParameterTag := "anthropology.ps139.embodied_worth_and_exhaustive_divine_knowledge"
      isContested := false },

    { readingId := "R.OTWP.PS145.UNIVERSAL_CREATURELY_COMPASSION"
      sourceId := "SRC.OT.WP.PS.145.8-16"
      label := "Divine compassion spans all created works and feeds and satisfies every living creature"
      originalBasis := "וְרַחֲמָיו עַל־כָּל־מַעֲשָׂיו ... וּמַשְׂבִּיעַ לְכָל־חַי רָצוֹן reinforced by the 11QPs^a / LXX nun verse"
      formalParameterTag := "ecology.ps145.universal_divine_compassion_for_all_living"
      isContested := false },

    -- III. Proverbs
    { readingId := "R.OTWP.PROV1.REVERENT_EPISTEMIC_POSTURE"
      sourceId := "SRC.OT.WP.PROV.1.7"
      label := "Reverence before YHWH and willingness to receive correction form the starting point of knowledge"
      originalBasis := "יִרְאַת יְהוָה רֵאשִׁית דָּעַת paired with rejection of fools who despise חָכְמָה וּמוּסָר"
      formalParameterTag := "epistemology.prov1.reverence_and_teachability_as_foundation"
      isContested := false },

    { readingId := "R.OTWP.PROV14.POVERTY_EXPLOITATION_INSULTS_MAKER"
      sourceId := "SRC.OT.WP.PROV.14.31"
      label := "Oppressing the poor directly insults their Maker, while showing kindness to the needy honors him"
      originalBasis := "עֹשֵׁק־דָּל חֵרֵף עֹשֵׂהוּ וּמְכַבְּדוֹ חֹנֵן אֶבְיוֹן"
      formalParameterTag := "economics.prov14.oppression_of_poor_insults_creator"
      isContested := false },

    { readingId := "R.OTWP.PROV16.PROVIDENTIAL_CONCURRENCE"
      sourceId := "SRC.OT.WP.PROV.16.9"
      label := "Human planning and divine guidance: a person genuinely plans a course while YHWH directs each step"
      originalBasis := "לֵב אָדָם יְחַשֵּׁב דַּרְכּוֹ וַיהוָה יָכִין צַעֲדוֹ affirms both human forethought and divine guidance without negating human agency"
      formalParameterTag := "providence.prov16.concurrent_human_planning_and_guidance"
      isContested := true },

    { readingId := "R.OTWP.PROV16.SOVEREIGN_OVERRIDE_PLANS"
      sourceId := "SRC.OT.WP.PROV.16.9"
      label := "Strong sovereignty reading: human plans never settle the final course because YHWH alone establishes each step"
      originalBasis := "Read with Proverbs 16:1 and 16:33, contrasting mortal devising (יְחַשֵּׁב) with YHWH's decisive establishment of steps (יָכִין)"
      formalParameterTag := "providence.prov16.sovereign_determination_of_steps"
      isContested := true },

    { readingId := "R.OTWP.PROV22.WISDOM_MAXIM_FORMATION"
      sourceId := "SRC.OT.WP.PROV.22.6"
      label := "General wisdom proverb: early training suited to a youth shapes lasting habits without acting as an absolute guarantee"
      originalBasis := "חֲנֹךְ לַנַּעַר עַל־פִּי דַרְכּוֹ states a general proverb about early upbringing and lasting habits rather than an unconditional promise"
      formalParameterTag := "formation.prov22.probabilistic_habit_formation_maxim"
      isContested := true },

    { readingId := "R.OTWP.PROV22.IRONIC_INDULGENCE_WARNING"
      sourceId := "SRC.OT.WP.PROV.22.6"
      label := "Cautionary reading: letting a youth follow his own unchecked bent entrenches undisciplined habits that persist into old age"
      originalBasis := "Construing עַל־פִּי דַרְכּוֹ ('according to his own chosen way') in light of Proverbs 22:15 (folly bound in a child's heart) as a warning against indulgent parenting"
      formalParameterTag := "formation.prov22.warning_against_unchecked_indulgence"
      isContested := true },

    { readingId := "R.OTWP.PROV31.PUBLIC_ADVOCACY_FOR_VOICELESS"
      sourceId := "SRC.OT.WP.PROV.31.8-9"
      label := "A ruler is charged to speak up and judge justly for the voiceless, destitute, poor, and needy"
      originalBasis := "פְּתַח־פִּיךָ לְאִלֵּם אֶל־דִּין כָּל־בְּנֵי חֲלוֹף ... וְדִין עָנִי וְאֶבְיוֹן"
      formalParameterTag := "safeguarding.prov31.affirmative_advocacy_for_voiceless"
      isContested := false },

    -- IV. Ecclesiastes and Song of Songs
    { readingId := "R.OTWP.ECCL1.EPHEMERALITY_ANTI_IDOLATRY"
      sourceId := "SRC.OT.WP.ECCL.1.2-11"
      label := "Vapor-like transience under the sun dismantles illusions of self-made permanence without endorsing despair"
      originalBasis := "הֲבֵל הֲבָלִים ('vapor/breath of vapors') and מַה־יִּתְרוֹן ('what lasting gain?') point to fleeting transience rather than declaring life devoid of all meaning"
      formalParameterTag := "metaphysics.eccl1.ephemerality_curbs_human_hubris"
      isContested := false },

    { readingId := "R.OTWP.ECCL3.ETERNITY_IN_HEART"
      sourceId := "SRC.OT.WP.ECCL.3.1-15"
      label := "God set an intuition of eternity in the human heart, creating a restless longing that finite life cannot fully map"
      originalBasis := "גַּם אֶת־הָעֹלָם נָתַן בְּלִבָּם (supported by LXX τὸν αἰῶνα) combined with inability to grasp God's total work from start to finish"
      formalParameterTag := "epistemology.eccl3.eternity_longing_with_bounded_comprehension"
      isContested := true },

    { readingId := "R.OTWP.ECCL3.EPISTEMIC_HIDDENNESS_LIMIT"
      sourceId := "SRC.OT.WP.ECCL.3.1-15"
      label := "Defective העלם read as hiddenness or the passing world, stressing sharp limits on human ability to fathom God's work"
      originalBasis := "Unpointed consonantal העלם linked to עלם ('conceal/hide') or 'the world', explaining the immediate result clause מִבְּלִי אֲשֶׁר לֹא־יִמְצָא הָאָדָם ('so that humans cannot find out')"
      formalParameterTag := "epistemology.eccl3.divinely_imposed_epistemic_hiddenness"
      isContested := true },

    { readingId := "R.OTWP.ECCL12.BREATH_RETURN_CREATION_REVERSAL"
      sourceId := "SRC.OT.WP.ECCL.12.7-14"
      label := "Reversal of Genesis 2:7: bodily dust returns to earth and impersonal life-breath returns to God without teaching innate disembodied immortality"
      originalBasis := "וְיָשֹׁב הֶעָפָר עַל־הָאָרֶץ ... וְהָרוּחַ תָּשׁוּב אֶל־הָאֱלֹהִים אֲשֶׁר נְתָנָהּ mirroring Genesis 2:7 and Psalm 104:29-30"
      formalParameterTag := "anthropology.eccl12.life_breath_return_creation_reversal"
      isContested := true },

    { readingId := "R.OTWP.ECCL12.PERSONAL_SOUL_ACCOUNTING"
      sourceId := "SRC.OT.WP.ECCL.12.7-14"
      label := "Personal spirit returns to its Maker alongside an ultimate divine judgment exposing every concealed act"
      originalBasis := "Reading Ecclesiastes 12:7's return of הָרוּחַ together with Ecclesiastes 12:14's universal accounting (כָּל־מַעֲשֶׂה ... עַל כָּל־נֶעְלָם)"
      formalParameterTag := "eschatology.eccl12.personal_spirit_and_final_accounting"
      isContested := true },

    { readingId := "R.OTWP.SONG8.EMBODIED_COVENANT_LOVE"
      sourceId := "SRC.OT.WP.SONG.8.6-7"
      label := "Devoted, exclusive human love celebrated as strong as death and impossible to purchase with wealth"
      originalBasis := "כִּי־עַזָּה כַמָּוֶת אַהֲבָה ... אִם־יִתֵּן אִישׁ אֶת־כָּל־הוֹן בֵּיתוֹ בָּאַהֲבָה בּוֹז יָבוּזוּ לוֹ"
      formalParameterTag := "ethics.song8.unpurchasable_embodied_covenant_love"
      isContested := true },

    { readingId := "R.OTWP.SONG8.DIVINE_FLAME_ANALOGY"
      sourceId := "SRC.OT.WP.SONG.8.6-7"
      label := "Theophoric reading of שַׁלְהֶבֶתְיָה ('flame of Yah') grounding faithful covenant love in God's own blazing devotion"
      originalBasis := "Ben Naphtali division שַׁלְהֶבֶת יָהּ ('flame of YHWH') linking human love's seal and fire to divine covenantal passion"
      formalParameterTag := "theology.song8.covenant_love_as_flame_of_yah"
      isContested := true },

    -- V. Isaiah
    { readingId := "R.OTWP.ISA2.ESCHATOLOGICAL_DISARMAMENT"
      sourceId := "SRC.OT.WP.ISA.2.2-4"
      label := "Peace among nations arises through receiving YHWH's instruction, accepting his arbitration, and unlearning war"
      originalBasis := "מִצִּיּוֹן תֵּצֵא תוֹרָה ... וְכִתְּתוּ חַרְבוֹתָם לְאִתִּים ... וְלֹא־יִלְמְדוּ עוֹד מִלְחָמָה"
      formalParameterTag := "ethics.isa2.impartial_arbitration_and_disarmament"
      isContested := false },

    { readingId := "R.OTWP.ISA6.HOLINESS_PURIFICATION_MISSION"
      sourceId := "SRC.OT.WP.ISA.6.1-8"
      label := "Encountering YHWH's threefold holiness exposes unclean lips, brings purging by altar coal, and prepares the prophet to be sent"
      originalBasis := "קָדוֹשׁ קָדוֹשׁ קָדוֹשׁ ... וְחַטָּאתְךָ תְּכֻפָּר ... הִנְנִי שְׁלָחֵנִי"
      formalParameterTag := "theology.isa6.holiness_gracious_purging_and_vocation"
      isContested := false },

    { readingId := "R.OTWP.ISA9.DIVINE_TITLE_CHRISTOLOGY"
      sourceId := "SRC.OT.WP.ISA.9.6-7"
      label := "Explicit divine attribution: אֵל גִּבּוֹר designates the promised Davidic child as sharing true divine identity"
      originalBasis := "אֵל גִּבּוֹר ('Mighty God'), identical to the title unambiguously applied to YHWH in Isaiah 10:21, joined to an endless Davidic throne"
      formalParameterTag := "christology.isa9.divine_title_el_gibbor"
      isContested := true },

    { readingId := "R.OTWP.ISA9.ROYAL_THRONE_EPITHET"
      sourceId := "SRC.OT.WP.ISA.9.6-7"
      label := "Ancient Near Eastern royal throne-name or theophoric sentence-name honoring a human Davidic king rather than ascribing divine nature to the child"
      originalBasis := "Active וַיִּקְרָא שְׁמוֹ construed as a royal accession sentence-name ('The Mighty God is a Wonder-Counselor...') or hyperbolic court title (cf. LXX Megalēs boulēs angelos)"
      formalParameterTag := "christology.isa9.royal_accession_epithet"
      isContested := true },

    { readingId := "R.OTWP.ISA11.COSMIC_NONVIOLENT_CREATION"
      sourceId := "SRC.OT.WP.ISA.11.1-9"
      label := "Future renewal ends predation and harm among wild animals, livestock, and children under Spirit-endowed justice"
      originalBasis := "לֹא־יָרֵעוּ וְלֹא־יַשְׁחִיתוּ בְּכָל־הַר קָדְשִׁי extending peace explicitly to wolf, lamb, lion, ox, and child as knowledge of YHWH fills the earth"
      formalParameterTag := "ecology.isa11.literal_cosmic_nonviolent_reconciliation"
      isContested := true },

    { readingId := "R.OTWP.ISA11.FIGURATIVE_POLITICAL_PEACE"
      sourceId := "SRC.OT.WP.ISA.11.1-9"
      label := "Poetic political metaphor portraying security between former imperial predators and vulnerable peoples under just Davidic rule"
      originalBasis := "Animal pairings read figuratively in parallel with Isaiah 11:4-5 (justice for the poor and slaying of the wicked oppressor)"
      formalParameterTag := "politics.isa11.figurative_civic_security_metaphor"
      isContested := true },

    { readingId := "R.OTWP.ISA42.INDIVIDUAL_GENTLE_SERVANT"
      sourceId := "SRC.OT.WP.ISA.42.1-9"
      label := "Individual Servant establishing justice for the nations through quiet gentleness toward the bruised and faint"
      originalBasis := "MT leaves עַבְדִּי unnamed; קָנֶה רָצוּץ לֹא יִשְׁבּוֹר ... לֶאֱמֶת יוֹצִיא מִשְׁפָּט distinguishes the Servant as a covenant to the people and light to the nations"
      formalParameterTag := "christology.isa42.individual_noncoercive_servant"
      isContested := true },

    { readingId := "R.OTWP.ISA42.COLLECTIVE_ISRAEL_VOCATION"
      sourceId := "SRC.OT.WP.ISA.42.1-9"
      label := "Collective vocation of Israel (or its faithful remnant) commissioned to witness YHWH's justice to the nations"
      originalBasis := "Supported by LXX Isaiah 42:1's explicit insertion of Jacob and Israel (Ἰακὼβ ὁ παῖς μου ... Ἰσραὴλ ὁ ἐκλεκτός μου) and Isaiah 41:8"
      formalParameterTag := "covenant.isa42.collective_israel_witness_vocation"
      isContested := true },

    { readingId := "R.OTWP.ISA55.MERCY_ASYMMETRY_EFFECTIVE_WORD"
      sourceId := "SRC.OT.WP.ISA.55.6-11"
      label := "God's higher thoughts show themselves in abundant pardon beyond human measure and in a spoken word that achieves its purpose"
      originalBasis := "כִּי לֹא מַחְשְׁבוֹתַי מַחְשְׁבוֹתֵיכֶם directly explains abundant pardon (Isaiah 55:7) and culminates in דְבָרִי ... לֹא־יָשׁוּב אֵלַי רֵיקָם"
      formalParameterTag := "theology.isa55.transcendent_pardon_and_effective_word"
      isContested := false },

    { readingId := "R.OTWP.ISA61.SPIRIT_JUBILEE_RESTORATION"
      sourceId := "SRC.OT.WP.ISA.61.1-3"
      label := "Spirit-anointed herald proclaims good news to the afflicted, binds up the brokenhearted, and announces Jubilee release to captives"
      originalBasis := "מָשַׁח יְהוָה אֹתִי לְבַשֵּׂר עֲנָוִים ... לִקְרֹא לִשְׁבוּיִם דְּרוֹר echoing Leviticus 25:10"
      formalParameterTag := "justice.isa61.spirit_anointed_jubilee_liberation"
      isContested := false },

    { readingId := "R.OTWP.ISA66.CORPSE_CESSATION_FINALITY"
      sourceId := "SRC.OT.WP.ISA.66.22-24"
      label := "Final destruction reading: the undying worm and unquenched fire consume lifeless corpses (פִּגְרֵי), depicting total, irreversible ruin"
      originalBasis := "Explicit object בְּפִגְרֵי הָאֲנָשִׁים ('dead bodies/corpses') paired with unopposed fire and carrion maggots evoking shameful battlefield consumption rather than conscious agony"
      formalParameterTag := "finality.isa66.corpse_consumption_and_cessation"
      isContested := true },

    { readingId := "R.OTWP.ISA66.ENDLESS_CONSCIOUS_TORMENT"
      sourceId := "SRC.OT.WP.ISA.66.22-24"
      label := "Perpetual-torment reading: undying worm and unquenched fire symbolize unending conscious punishment visible in eternity"
      originalBasis := "כִּי תוֹלַעְתָּם לֹא תָמוּת וְאִשָּׁם לֹא תִכְבֶּה as later received in Second Temple texts (Judith 16:17) and echoed in Mark 9:48"
      formalParameterTag := "finality.isa66.perpetual_conscious_punishment"
      isContested := true },

    -- VI. Jeremiah, Lamentations, Ezekiel, and Daniel
    { readingId := "R.OTWP.JER7.ANTI_INSTITUTIONAL_IMMUNITY"
      sourceId := "SRC.OT.WP.JER.7.1-11"
      label := "Appealing to the temple's presence offers no shelter when worshippers persist in theft, violence, and oppression"
      originalBasis := "אַל־תִּבְטְחוּ ... הֵיכַל יְהוָה and הַמְעָרַת פָּרִצִים denounce treating the temple as a robbers' cave shielding unrepented wrongdoing"
      formalParameterTag := "safeguarding.jer7.no_sacred_immunity_for_injustice"
      isContested := false },

    { readingId := "R.OTWP.JER17.EPISTEMIC_SELF_DECEPTION"
      sourceId := "SRC.OT.WP.JER.17.9-10"
      label := "Because the human heart is crooked and beyond human knowing, only YHWH searches motives and repays each person's deeds"
      originalBasis := "עָקֹב הַלֵּב (LXX βαθεῖα, 'deep') paired with מִי יֵדָעֶנּוּ and YHWH's impartial assay (חֹקֵר לֵב בֹּחֵן כְּלָיוֹת)"
      formalParameterTag := "epistemology.jer17.human_self_opacity_needs_scrutiny"
      isContested := true },

    { readingId := "R.OTWP.JER17.RADICAL_MORAL_CORRUPTION"
      sourceId := "SRC.OT.WP.JER.17.9-10"
      label := "Deep-seated crookedness and ailment of the human heart, beyond human self-cure"
      originalBasis := "MT עָקֹב הַלֵּב מִכֹּל וְאָנֻשׁ הוּא ('crooked above all and incurably sick') diagnosing pervasive inner moral disease"
      formalParameterTag := "anthropology.jer17.incurable_heart_corruption"
      isContested := true },

    { readingId := "R.OTWP.JER29.DIASPORA_COMMON_GOOD_SOLIDARITY"
      sourceId := "SRC.OT.WP.JER.29.4-7"
      label := "Judean exiles are commanded to settle in Babylon, seek the city's peace, and pray to YHWH for its welfare during their exile"
      originalBasis := "וְדִרְשׁוּ אֶת־שְׁלוֹם הָעִיר ... וְהִתְפַּלְלוּ בַעֲדָהּ ... כִּי בִשְׁלוֹמָהּ יִהְיֶה לָכֶם שָׁלוֹם"
      formalParameterTag := "civic_ethics.jer29.diaspora_common_good_solidarity"
      isContested := false },

    { readingId := "R.OTWP.JER31.INTERNALIZED_COVENANT_RENEWAL"
      sourceId := "SRC.OT.WP.JER.31.31-34"
      label := "The promised new covenant writes YHWH's instruction upon the heart, extends knowledge of YHWH from least to greatest, and rests on forgiveness of iniquity"
      originalBasis := "בְּרִית חֲדָשָׁה ... נָתַתִּי אֶת־תּוֹרָתִי בְּקִרְבָּם וְעַל־לִבָּם אֶכְתְּבֶנָּה ... לַעֲוֹנָם אֶסְלַח"
      formalParameterTag := "covenant.jer31.internalized_law_and_pardon"
      isContested := false },

    { readingId := "R.OTWP.LAM3.TEMPORAL_DISCIPLINE_NOT_ENDLESS"
      sourceId := "SRC.OT.WP.LAM.3.21-33"
      label := "The Lord does not cast off forever because he does not willingly afflict or grieve human beings from his heart"
      originalBasis := "כִּי לֹא יִזְנַח לְעוֹלָם אֲדֹנָי ... כִּי לֹא עִנָּה מִלִּבּוֹ grounds hope in the claim that divine grief-infliction is reluctant and bounded by abundant compassion"
      formalParameterTag := "finality.lam3.bounded_discipline_reluctant_affliction"
      isContested := true },

    { readingId := "R.OTWP.LAM3.COVENANT_EXILE_SCOPE"
      sourceId := "SRC.OT.WP.LAM.3.21-33"
      label := "Covenant-exile scope: promises that the Lord will not permanently abandon exiled Judah without deciding the final state of all people after death"
      originalBasis := "Immediate historical setting of Jerusalem's 586 BCE fall and covenantal repentance appeal (Lamentations 3:40-42), leaving final judgment of the impenitent outside its direct scope"
      formalParameterTag := "covenant.lam3.historical_exile_restoration_scope"
      isContested := true },

    { readingId := "R.OTWP.EZEK34.ANTI_PREDATORY_LEADERSHIP_ACCOUNTABILITY"
      sourceId := "SRC.OT.WP.EZEK.34.1-16"
      label := "Self-serving shepherds who feed themselves and rule the flock with force and harshness (פֶּרֶךְ) are deposed as YHWH rescues his sheep"
      originalBasis := "וּבְחָזְקָה רְדִיתֶם אֹתָם וּבְפָרֶךְ answered by הִנְנִי־אָנִי וְדָרַשְׁתִּי אֶת־צֹאנִי וּבִקַּרְתִּים"
      formalParameterTag := "safeguarding.ezek34.predatory_shepherd_deposition"
      isContested := false },

    { readingId := "R.OTWP.EZEK36.SPIRIT_ENABLED_MORAL_TRANSFORMATION"
      sourceId := "SRC.OT.WP.EZEK.36.25-27"
      label := "Lasting moral transformation requires divine cleansing, a responsive heart of flesh, and the indwelling Spirit rather than mere external pressure"
      originalBasis := "לֵב חָדָשׁ ... לֵב בָּשָׂר ... וְאֶת־רוּחִי אֶתֵּן בְּקִרְבְּכֶם"
      formalParameterTag := "formation.ezek36.spirit_enabled_heart_transformation"
      isContested := false },

    { readingId := "R.OTWP.DAN7.FORENSIC_TRANSPARENT_JUDGMENT"
      sourceId := "SRC.OT.WP.DAN.7.9-10"
      label := "Violent empires answer before a seated heavenly court where scrolls of record are opened prior to judgment"
      originalBasis := "Aramaic דִּינָא יְתִב וְסִפְרִין פְּתִיחוּ ('the court sat in judgment and the books were opened') before the Ancient of Days"
      formalParameterTag := "justice.dan7.transparent_forensic_accountability"
      isContested := false },

    -- VII. Minor Prophets
    { readingId := "R.OTWP.HOS6.COVENANT_LOYALTY_OVER_RITUAL"
      sourceId := "SRC.OT.WP.HOS.6.6"
      label := "Steadfast love and faithful knowledge of God take priority over animal sacrifice and burnt offerings"
      originalBasis := "כִּי חֶסֶד חָפַצְתִּי וְלֹא־זָבַח וְדַעַת אֱלֹהִים מֵעֹלוֹת (LXX ἔλεος θέλω ἢ θυσίαν)"
      formalParameterTag := "ethics.hos6.mercy_and_knowledge_over_sacrifice"
      isContested := false },

    { readingId := "R.OTWP.HOS11.RESPONSIVE_DIVINE_PATHOS"
      sourceId := "SRC.OT.WP.HOS.11.8-9"
      label := "Responsive divine pathos: God genuinely feels parental anguish and lets compassion overturn destructive wrath"
      originalBasis := "נֶהְפַּךְ עָלַי לִבִּי יַחַד נִכְמְרוּ נִחוּמָי placing stirred compassion at the center of YHWH's declaration as the Holy One in Ephraim's midst"
      formalParameterTag := "theology.hos11.responsive_divine_compassion_pathos"
      isContested := true },

    { readingId := "R.OTWP.HOS11.ANTHROPOPATHIC_MERCY_TRANSCENDENCE"
      sourceId := "SRC.OT.WP.HOS.11.8-9"
      label := "Human emotional figures express God's steadfast mercy in contrast to changeable human anger"
      originalBasis := "כִּי אֵל אָנֹכִי וְלֹא־אִישׁ ('for I am God and not a mortal') sets God's steadfast holiness apart from reactive human wrath"
      formalParameterTag := "theology.hos11.immutable_mercy_transcending_human_anger"
      isContested := true },

    { readingId := "R.OTWP.JON4.NONHUMAN_MORAL_CONSIDERABILITY"
      sourceId := "SRC.OT.WP.JON.4.10-11"
      label := "Divine compassion explicitly includes the many animals of Nineveh alongside its human inhabitants as objects of sparing care"
      originalBasis := "וַאֲנִי לֹא אָחוּס עַל־נִינְוֵה ... וּבְהֵמָה רַבָּה closes the entire prophetic book by naming abundant animals as a direct ground of divine sparing"
      formalParameterTag := "ecology.jon4.nonhuman_animal_moral_considerability"
      isContested := true },

    { readingId := "R.OTWP.JON4.RHETORICAL_MERCY_A_FORTIORI"
      sourceId := "SRC.OT.WP.JON.4.10-11"
      label := "Lesser-to-greater rebuke contrasting Jonah's pity for one plant with YHWH's sparing of Nineveh's vast population and livestock"
      originalBasis := "Parallelism between Jonah's pity (חַסְתָּ) for a single plant (Jonah 4:10) and YHWH's sparing (אָחוּס) of a vast city filled with children and livestock"
      formalParameterTag := "theology.jon4.a_fortiori_universal_mercy_rebuke"
      isContested := true },

    { readingId := "R.OTWP.HAB2.STEADFAST_FAITHFULNESS_ETHIC"
      sourceId := "SRC.OT.WP.HAB.2.4"
      label := "Steadfast ethical fidelity and patient endurance sustain the righteous through imperial crisis"
      originalBasis := "MT וְצַדִּיק בֶּאֱמוּנָתוֹ יִחְיֶה ('by his faithfulness') and 1QpHab applying it to steadfast obedience under trial"
      formalParameterTag := "ethics.hab2.steadfast_covenant_faithfulness"
      isContested := true },

    { readingId := "R.OTWP.HAB2.TRUSTING_FAITH_RELIANCE"
      sourceId := "SRC.OT.WP.HAB.2.4"
      label := "Trusting reliance upon God's faithful promise grounds justification and enduring life"
      originalBasis := "LXX ἐκ πίστεώς μου ('by my faithfulness') and Pauline reception (Romans 1:17; Galatians 3:11) foregrounding trust in God's saving fidelity"
      formalParameterTag := "soteriology.hab2.trusting_faith_reliance"
      isContested := true },

    { readingId := "R.OTWP.ZECH12.DIVINE_IDENTIFICATION_PIERCED"
      sourceId := "SRC.OT.WP.ZECH.12.10"
      label := "Extraordinary divine self-identification with the pierced royal/messianic sufferer whose death awakens penitent grace"
      originalBasis := "MT first-person וְהִבִּיטוּ אֵלַי אֵת אֲשֶׁר־דָּקָרוּ ('they shall look on me whom they pierced'), cited of the pierced Jesus in John 19:37 and Revelation 1:7"
      formalParameterTag := "christology.zech12.divine_identification_with_pierced_sufferer"
      isContested := true },

    { readingId := "R.OTWP.ZECH12.REPENTANT_MOURNING_REPRESENTATIVE"
      sourceId := "SRC.OT.WP.ZECH.12.10"
      label := "Communal repentance directed toward YHWH over a slain prophetic or royal representative without identifying YHWH as literally pierced"
      originalBasis := "Immediate pronoun shift to third-person עָלָיו ('for him') and medieval Hebrew / Theodotion variant אֵלָיו ('on him'), picturing Jerusalem mourning a martyred leader"
      formalParameterTag := "covenant.zech12.communal_repentance_over_slain_representative"
      isContested := true }
  ]

/-- Every source ID in `otWisdomProphetsSources` is non-empty and unique. -/
theorem otWisdomProphetsSources_valid : sourceIdsValid otWisdomProphetsSources = true := by
  decide

/-- Every reading in `otWisdomProphetsReadings` has a unique non-empty ID and resolves to a
source in `otWisdomProphetsSources`. -/
theorem otWisdomProphetsReadings_valid :
    readingsValid otWisdomProphetsSources otWisdomProphetsReadings = true := by
  decide

/-- `otWisdomProphetsSources` contains at least 42 primary Wisdom and Prophetic anchors. -/
theorem otWisdomProphetsSources_count : 42 ≤ otWisdomProphetsSources.length := by
  decide

end DDF.Sources
