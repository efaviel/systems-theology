import DDF.Sources.Schema

/-!
# Expanded Major Prophets Original-Language Scripture Registry (SE4)

Primary Hebrew and Biblical Aramaic passages and candidate readings covering 52
additional texts across Isaiah (17), Jeremiah (13), Lamentations (4), Ezekiel
(10), and Daniel (8).

All source IDs use the `SRC.SE4.*` prefix and all reading IDs use the `R.SE4.*`
prefix. Pointed Hebrew and Aramaic excerpts follow the Westminster Leningrad
Codex tradition (BHS / MT) with cantillation accents omitted. Transliterations
distinguish aleph (`ʾ`) from ayin (`ʿ`), mark long vowels, and render the
Tetragrammaton as `YHWH`. Where English verse numbering differs from Masoretic
Hebrew/Aramaic or Septuagint numbering (as in Jeremiah 9, Jeremiah 26, Jeremiah
31, Jeremiah 34, Daniel 4, and Daniel 6), the textual witness notes give exact
MT and Greek loci. Qumran comparisons follow the Discoveries in the Judaean
Desert editions (`1QIsa^a`, `4QJer^a`, `4QLam`, `5QLam^a`, `1QDan^a`, `4QDan^a`,
`4QDan^e`, `4QPrNab`).
-/

namespace DDF.Sources

namespace InternalScriptureExpMajorProphets

def lexical (headword transliteration morphology : String)
    (glossRange : List String) : LexicalTerm :=
  { headword, transliteration, morphology, glossRange }

def witness (editionOrManuscript variantNote stability : String) : TextualWitness :=
  { editionOrManuscript, variantNote, stability }

def mtWitness (locus observation stability : String) : TextualWitness :=
  witness "BHS / MT (Codex Leningradensis B19A)" (s!"{locus}. {observation}") stability

def hebrewAnchor (id bookName verses subject : String)
    (originalText transliteration : String) (keyTerms : List LexicalTerm)
    (witnesses : List TextualWitness) (genre addresseeScope : String) : SourceRecord :=
  let passage := s!"{bookName} {verses}"
  { id
    title := s!"{passage} ({subject})"
    payload := .scripture {
      testament := "Old Testament"
      bookName
      passage
      language := .hebrew
      originalText
      transliteration
      keyTerms
      witnesses
      genre
      addresseeScope } }

def aramaicAnchor (id bookName verses subject : String)
    (originalText transliteration : String) (keyTerms : List LexicalTerm)
    (witnesses : List TextualWitness) (genre addresseeScope : String) : SourceRecord :=
  let passage := s!"{bookName} {verses}"
  { id
    title := s!"{passage} ({subject})"
    payload := .scripture {
      testament := "Old Testament"
      bookName
      passage
      language := .aramaic
      originalText
      transliteration
      keyTerms
      witnesses
      genre
      addresseeScope } }

end InternalScriptureExpMajorProphets

open InternalScriptureExpMajorProphets

/-- Fifty-two original-language Scripture passages across the Major Prophets:
Isaiah (17), Jeremiah (13), Lamentations (4), Ezekiel (10), and Daniel (8,
distinguishing Hebrew and Biblical Aramaic sections). -/
def se4MajorProphetsSources : List SourceRecord :=
  [
    -- =========================================================================
    -- I. Isaiah (17 anchors)
    -- =========================================================================

    hebrewAnchor "SRC.SE4.ISA.5.8-23" "Isaiah" "5:8-23"
      "Woes against joining house to house, reversing good and evil, and taking bribes"
      "הוֹי מַגִּיעֵי בַיִת בְּבַיִת שָׂדֶה בְשָׂדֶה יַקְרִיבוּ עַד אֶפֶס מָקוֹם ... הוֹי הָאֹמְרִים לָרַע טוֹב וְלַטּוֹב רָע ... מַצְדִּיקֵי רָשָׁע עֵקֶב שֹׁחַד וְצִדְקַת צַדִּיקִים יָסִירוּ מִמֶּנּוּ"
      "hôy maggîʿê bayit bəbayit śādeh bəśādeh yaqrîbû ʿad ʾepes māqôm ... hôy hāʾōmərîm lāraʿ ṭôb wəlaṭṭôb rāʿ ... maṣdîqê rāšāʿ ʿēqeb šōḥad wəṣidqat ṣaddîqîm yāsîrû mimmennû"
      [ lexical "הוֹי" "hôy"
          "Interjection opening six consecutive woe sayings across Isaiah 5:8-23, each followed by a plural participle naming the addressed group."
          ["woe", "alas", "ah"],
        lexical "שֹׁחַד" "šōḥad"
          "Masculine singular noun in the prepositional phrase ʿēqeb šōḥad (v. 23), naming the payment given in exchange for an acquittal."
          ["bribe", "gift in judgment", "payoff"],
        lexical "צָדַק" "ṣādaq"
          "Hiphil participle masculine plural construct (maṣdîqê, v. 23) taking rāšāʿ (the guilty one) as object, paired with removing the right (ṣidqat) of the righteous."
          ["acquit", "declare in the right", "pronounce innocent"] ]
      [ mtWitness "Isaiah 5:8, 20, 23"
          "The woe series moves from joining house to house and field to field (v. 8) to calling evil good and good evil (v. 20) and acquitting the guilty for a bribe (v. 23); MT ends v. 23 with the singular suffix mimmennû after plural ṣaddîqîm."
          "Consonantal and vocalized wording are attested across the Leningrad tradition.",
        witness "1QIsa^a and LXX, Isaiah 5:8-23"
          "1QIsa^a matches MT throughout the woe series, including singular mmnw in v. 23; LXX renders v. 23's final noun in the singular (tou dikaiou) to match the singular pronoun."
          "Hebrew and Greek witnesses agree on all three indictments." ]
      "Prophetic woe oracle series"
      "Isaiah pronounces six woes against landowners, drinkers, and judges in Jerusalem and Judah.",

    hebrewAnchor "SRC.SE4.ISA.7.14" "Isaiah" "7:14"
      "The sign of the young woman and the child Immanuel"
      "לָכֵן יִתֵּן אֲדֹנָי הוּא לָכֶם אוֹת הִנֵּה הָעַלְמָה הָרָה וְיֹלֶדֶת בֵּן וְקָרָאת שְׁמוֹ עִמָּנוּ אֵל"
      "lākēn yittēn ʾădōnāy hûʾ lākem ʾôt hinnēh hāʿalmâ hārâ wəyōledet bēn wəqārāʾt šəmô ʿimmānû ʾēl"
      [ lexical "עַלְמָה" "ʿalmâ"
          "Feminine singular noun with definite article (hāʿalmâ), denoting a young woman of marriageable age, distinct lexically from bətûlâ."
          ["young woman", "maiden", "marriageable young woman"],
        lexical "אוֹת" "ʾôt"
          "Feminine singular noun governed by yittēn, given to the plural addressee lākem (house of David, v. 13) after King Ahaz refuses to ask for a sign."
          ["sign", "token", "confirming mark"],
        lexical "עִמָּנוּ אֵל" "ʿimmānû ʾēl"
          "Nominal clause used as a child's name, written as two words in MT and as one word ʿmnwʾl in 1QIsa^a."
          ["God with us", "Immanuel"] ]
      [ mtWitness "Isaiah 7:14"
          "MT reads ʾădōnāy (Lord), definite hāʿalmâ, adjective hārâ (pregnant or about to conceive), participle yōledet (bearing), and third feminine singular perfect wəqārāʾt (she shall call)."
          "The Hebrew wording is attested in Leningrad; the lexical scope of ʿalmâ and the time horizon of vv. 15-16 leave the child's identity open to more than one reading.",
        witness "1QIsa^a, Isaiah 7:14 (DJD XXXII)"
          "1QIsa^a reads YHWH for MT ʾădōnāy, writes ʿmnwʾl as one word, and reads masculine or impersonal wqrʾ (he or one shall call) for MT wəqārāʾt."
          "The scroll preserves hʿlmh while differing on the verb of naming.",
        witness "LXX (Old Greek) and later Greek revisions, Isaiah 7:14"
          "LXX translates hāʿalmâ as hē parthenos (the virgin) with the future verb en gastri hexei (shall conceive in the womb), wording quoted in Matthew 1:23; Aquila, Symmachus, and Theodotion translate hē neanis (the young woman)."
          "Greek witnesses diverge between parthenos and neanis." ]
      "Royal sign oracle"
      "Isaiah speaks to King Ahaz and the plural house of David during the invasion threat from Aram and Ephraim (c. 734 BCE).",

    hebrewAnchor "SRC.SE4.ISA.10.1-4" "Isaiah" "10:1-4"
      "Woe against writers of unjust decrees who rob the poor"
      "הוֹי הַחֹקְקִים חִקְקֵי־אָוֶן וּמְכַתְּבִים עָמָל כִּתֵּבוּ לְהַטּוֹת מִדִּין דַּלִּים וְלִגְזֹל מִשְׁפַּט עֲנִיֵּי עַמִּי ... וּמַה־תַּעֲשׂוּ לְיוֹם פְּקֻדָּה"
      "hôy haḥōqəqîm ḥiqəqê-ʾāwen ûməkatəbîm ʿāmāl kittēbû ləhaṭṭôt middîn dallîm wəligzōl mišpaṭ ʿăniyyê ʿammî ... ûmah-taʿăśû ləyôm pəquddâ"
      [ lexical "חָקַק" "ḥāqaq"
          "Qal active participle masculine plural with article (haḥōqəqîm) governing the cognate construct phrase ḥiqəqê-ʾāwen (decrees of iniquity)."
          ["decree", "enact statutes", "inscribe law"],
        lexical "דַּל" "dal"
          "Masculine plural adjective used substantively (dallîm), paired in v. 2 with ʿăniyyê ʿammî (the poor of my people), widows, and orphans."
          ["needy", "poor", "weak"],
        lexical "פְּקֻדָּה" "pəquddâ"
          "Feminine singular noun in construct ləyôm pəquddâ (v. 3), naming the day when the decree-makers are called to account."
          ["visitation", "reckoning", "day of punishment"] ]
      [ mtWitness "Isaiah 10:1-3"
          "Pairs the Qal participle haḥōqəqîm with Piel participle and perfect məkatəbîm ʿāmāl kittēbû (writers who keep writing trouble), followed by purpose infinitives describing turning the needy from justice and making widows and orphans spoil."
          "The quoted wording is attested in the Leningrad tradition.",
        witness "1QIsa^a and LXX, Isaiah 10:1-4"
          "1QIsa^a agrees closely with MT; LXX renders haḥōqəqîm as hoi graphontes ponērian (those who write wickedness), keeping the focus on written decrees."
          "Hebrew and Greek witnesses agree closely." ]
      "Prophetic woe oracle"
      "Addressed to lawmakers, scribes, and judges in Judah who issue decrees that strip rights from the poor, widows, and orphans.",

    hebrewAnchor "SRC.SE4.ISA.13.9-16" "Isaiah" "13:9-16"
      "The cruel Day of YHWH against Babylon and siege devastation"
      "הִנֵּה יוֹם־יְהוָה בָּא אַכְזָרִי וְעֶבְרָה וַחֲרוֹן אָף ... וּפָקַדְתִּי עַל־תֵּבֵל רָעָה וְעַל־רְשָׁעִים עֲוֺנָם ... וְעֹלְלֵיהֶם יְרֻטְּשׁוּ לְעֵינֵיהֶם יִשַּׁסּוּ בָּתֵּיהֶם וּנְשֵׁיהֶם תִּשָּׁגַלְנָה"
      "hinnēh yôm-YHWH bāʾ ʾakzārî wəʿebrâ waḥărôn ʾāp ... ûpāqadtî ʿal-tēbēl rāʿâ wəʿal-rəšāʿîm ʿăwōnām ... wəʿōlălêhem yəruṭṭəšû ləʿênêhem yiššassû bottêhem ûnəšêhem tiššāgalnâ"
      [ lexical "אַכְזָרִי" "ʾakzārî"
          "Masculine singular predicate adjective modifying yôm-YHWH (v. 9), joined with ʿebrâ (wrath) and ḥărôn ʾāp (fierce anger)."
          ["cruel", "merciless", "fierce"],
        lexical "רָטַשׁ" "rāṭaš"
          "Pual imperfect third masculine plural (yəruṭṭəšû, v. 16) with ʿōlălêhem (their infants) as subject, standard Hebrew siege-destruction wording."
          ["be dashed to pieces", "be shattered"],
        lexical "שָׁגַל" "šāgal"
          "Niphal imperfect third feminine plural Ketiv (tiššāgalnâ, v. 16), read in the Masoretic marginal Qere as tiššākabnâ (be lain with)."
          ["be violated", "be ravished"] ]
      [ mtWitness "Isaiah 13:9, 11, 16"
          "Joins darkening of stars and sun (v. 10) and punishment of the arrogant (v. 11) with siege scenes attributed in v. 17 to the Medes; v. 16 carries the Ketiv tšglnh alongside the marginal Qere tškbnh."
          "The quoted wording is attested in MT with one Ketiv/Qere euphemism in v. 16.",
        witness "1QIsa^a and LXX, Isaiah 13:9-16"
          "1QIsa^a reads consonantal tšglnh as in MT Ketiv; LXX translates v. 16 directly (kai tas gynaikas autōn hexousin) and retains the dashing of infants."
          "Hebrew and Greek witnesses preserve the siege descriptions intact." ]
      "Oracle (maśśāʾ) concerning Babylon"
      "Headed as a pronouncement concerning Babylon (Isaiah 13:1) and naming the Medes as the attacking force (v. 17).",

    hebrewAnchor "SRC.SE4.ISA.14.12-15" "Isaiah" "14:12-15"
      "Taunt over the fallen Shining One, son of dawn"
      "אֵיךְ נָפַלְתָּ מִשָּׁמַיִם הֵילֵל בֶּן־שָׁחַר נִגְדַּעְתָּ לָאָרֶץ חוֹלֵשׁ עַל־גּוֹיִם ... אֶעֱלֶה עַל־בָּמֳתֵי עָב אֶדַּמֶּה לְעֶלְיוֹן אַךְ אֶל־שְׁאוֹל תּוּרָד אֶל־יַרְכְּתֵי־בוֹר"
      "ʾêk nāpaltā miššāmayim hêlēl ben-šāḥar nigdaʿtā lāʾāreṣ ḥôlēš ʿal-gôyim ... ʾeʿĕleh ʿal-bomŏtê ʿāb ʾeddammeh ləʿelyôn ʾak ʾel-šəʾôl tûrād ʾel-yarkətê-bôr"
      [ lexical "הֵילֵל" "hêlēl"
          "Masculine singular noun occurring only here in the Hebrew Bible, standing in apposition to ben-šāḥar (son of dawn) as a vocative title."
          ["shining one", "day star", "morning star"],
        lexical "עֶלְיוֹן" "ʿelyôn"
          "Divine title governed by lə- after Hithpael imperfect ʾeddammeh (I will make myself like, v. 14) inside the quoted speech of the fallen ruler."
          ["Most High", "Supreme God"],
        lexical "שְׁאוֹל" "šəʾôl"
          "Noun naming the realm of the dead, paired with yarkətê-bôr (recesses of the Pit, v. 15) as the destination of Hophal imperfect tûrād (you are brought down)."
          ["Sheol", "realm of the dead", "grave"] ]
      [ mtWitness "Isaiah 14:12-15"
          "Stands inside a taunt (māšāl) explicitly assigned in Isaiah 14:4 to the king of Babylon, who is later called 'the man who made the earth tremble' (v. 16) and denied burial (vv. 19-20), while vv. 12-14 draw on dawn-star and Mount Zaphon imagery."
          "The Hebrew text is stable; readers divide over whether the imagery applies solely to the Babylonian monarch or also to a heavenly rebel.",
        witness "1QIsa^a, LXX, and Latin Vulgate, Isaiah 14:12"
          "1QIsa^a matches MT hêlēl ben-šāḥar; LXX translates ho heōsphoros ho prōi anatellōn (the morning star rising at dawn); the Latin Vulgate translates Lucifer (light-bearer)."
          "The Hebrew epithet entered Latin as Lucifer via this verse." ]
      "Taunt song (māšāl) and mock dirge"
      "Israel is instructed to speak this taunt against the king of Babylon once YHWH gives rest from Babylonian rule (Isaiah 14:3-4).",

    hebrewAnchor "SRC.SE4.ISA.19.23-25" "Isaiah" "19:23-25"
      "Highway joining Egypt, Assyria, and Israel in common blessing"
      "בַּיּוֹם הַהוּא תִּהְיֶה מְסִלָּה מִמִּצְרַיִם אַשּׁוּרָה ... בָּרוּךְ עַמִּי מִצְרַיִם וּמַעֲשֵׂה יָדַי אַשּׁוּר וְנַחֲלָתִי יִשְׂרָאֵל"
      "bayyôm hahûʾ tihyeh məsillâ mimmiṣrayim ʾaššûrâ ... bārûk ʿammî miṣrayim ûmaʿăśēh yāday ʾaššûr wənaḥălātî yiśrāʾēl"
      [ lexical "מְסִלָּה" "məsillâ"
          "Feminine singular noun naming a built roadway connecting Egypt and Assyria (v. 23), paired with the declaration that Egypt will worship with Assyria."
          ["highway", "built road", "thoroughfare"],
        lexical "עַם" "ʿam"
          "Masculine singular noun with first-person singular suffix (ʿammî, my people, v. 25), standing in apposition to Egypt (miṣrayim)."
          ["people", "nation"],
        lexical "נַחֲלָה" "naḥălâ"
          "Feminine singular noun with first-person singular suffix (naḥălātî, v. 25), placed in apposition to Israel alongside Egypt ('my people') and Assyria ('work of my hands')."
          ["inheritance", "heritage", "allotted portion"] ]
      [ mtWitness "Isaiah 19:23-25"
          "Closes the five 'in that day' (bayyôm hahûʾ) sayings of Isaiah 19:16-25 with a threefold blessing naming Egypt, Assyria, and Israel in parallel apposition."
          "MT wording is direct and unambiguous.",
        witness "1QIsa^a and LXX, Isaiah 19:25"
          "1QIsa^a agrees with MT's wording; LXX renders v. 25 as 'Blessed is my people who are in Egypt and who are in Assyria, and my inheritance Israel,' turning the foreign nations into places where Israel dwells."
          "MT/1QIsa^a and LXX diverge sharply on whether Egypt and Assyria themselves receive the titles." ]
      "Prose saying at the close of the oracle concerning Egypt"
      "Follows an oracle of judgment on Egypt (Isaiah 19:1-15) and announces a future day when Egypt, Assyria, and Israel worship YHWH together.",

    hebrewAnchor "SRC.SE4.ISA.29.13-16" "Isaiah" "29:13-16"
      "Honor with lips while the heart is far, and potter-clay reversal"
      "יַעַן כִּי נִגַּשׁ הָעָם הַזֶּה בְּפִיו וּבִשְׂפָתָיו כִּבְּדוּנִי וְלִבּוֹ רִחַק מִמֶּנִּי וַתְּהִי יִרְאָתָם אֹתִי מִצְוַת אֲנָשִׁים מְלֻמָּדָה ... הַפְכְּכֶם אִם־כְּחֹמֶר הַיֹּצֵר יֵחָשֵׁב כִּי־יֹאמַר מַעֲשֶׂה לְעֹשֵׂהוּ לֹא עָשָׂנִי"
      "yaʿan kî niggaš hāʿām hazzeh bəpîw ûbiśpātāyw kibbədûnî wəlibbô riḥaq mimmennî wattəhî yirʾātām ʾōtî miṣwat ʾănāšîm məlummādâ ... hapkəkem ʾim-kəḥōmer hayyōṣēr yēḥāšēb kî-yōʾmar maʿăśeh ləʿōśēhû lōʾ ʿāśānî"
      [ lexical "מִצְוָה" "miṣwâ"
          "Feminine singular construct modified by ʾănāšîm and Pual participle məlummādâ (a commandment of men learned by rote, v. 13), predicate of yirʾātām ʾōtî (their fear of me)."
          ["commandment", "precept", "human rule"],
        lexical "הֶפֶךְ" "hepek"
          "Masculine singular noun with second masculine plural suffix (hapkəkem, v. 16), exclaiming over turning things upside down in response to v. 15's hidden plans."
          ["reversal", "turning upside down", "perversity"],
        lexical "יָצַר" "yāṣar"
          "Qal active participle with definite article (hayyōṣēr, the potter, v. 16), contrasted with clay (ḥōmer) in a rhetorical question."
          ["potter", "former", "maker"] ]
      [ mtWitness "Isaiah 29:13, 16"
          "Verse 13 contrasts nearness in mouth and lips with a distant heart; vv. 15-16 pronounce woe on those who hide their counsel deep from YHWH and ask whether the potter is regarded as clay."
          "The quoted wording is attested in the Leningrad tradition.",
        witness "1QIsa^a and LXX, Isaiah 29:13-16"
          "1QIsa^a omits bəpîw in v. 13 while keeping lips, heart, and human commandment; LXX renders v. 13b as 'in vain they worship me, teaching human precepts and teachings' (echoed in Mark 7:6-7), and v. 16 is echoed in Romans 9:20."
          "LXX introduces 'in vain' in v. 13b; otherwise Hebrew and Greek align closely." ]
      "Prophetic indictment and woe saying"
      "Spoken by YHWH concerning 'this people' in Jerusalem (v. 13) and planners who hide their schemes in the dark (v. 15).",

    hebrewAnchor "SRC.SE4.ISA.35.1-10" "Isaiah" "35:1-10"
      "Wilderness blossoming, healing of eyes and ears, and the Way of Holiness"
      "יְשֻׂשׂוּם מִדְבָּר וְצִיָּה וְתָגֵל עֲרָבָה וְתִפְרַח כַּחֲבַצָּלֶת ... אָז תִּפָּקַחְנָה עֵינֵי עִוְרִים וְאָזְנֵי חֵרְשִׁים תִּפָּתַחְנָה ... וְהָיָה־שָׁם מַסְלוּל וָדֶרֶךְ וְדֶרֶךְ הַקֹּדֶשׁ יִקָּרֵא לָהּ ... וּפְדוּיֵי יְהוָה יְשֻׁבוּן וּבָאוּ צִיּוֹן בְּרִנָּה"
      "yəśuśûm midbār wəṣiyyâ wətāgēl ʿărābâ wətipraḥ kaḥăbaṣṣālet ... ʾāz tippāqaḥnâ ʿênê ʿiwrîm wəʾoznê ḥērəšîm tippātaḥnâ ... wəhāyâ-šām maslûl wāderek wəderek haqqōdeš yiqqārēʾ lāh ... ûpədûyê YHWH yəšubûn ûbāʾû ṣiyyôn bərinnâ"
      [ lexical "פָּקַח" "pāqaḥ"
          "Niphal imperfect third feminine plural (tippāqaḥnâ, v. 5), paired with tippātaḥnâ (be opened) for ears and followed in v. 6 by leaping of the lame and singing of the mute."
          ["be opened", "regain sight"],
        lexical "דֶּרֶךְ הַקֹּדֶשׁ" "derek haqqōdeš"
          "Construct noun phrase (v. 8) naming the highway across the watered desert on which no unclean person passes and even fools do not stray."
          ["Way of Holiness", "holy highway"],
        lexical "פָּדָה" "pādā"
          "Qal passive participle masculine plural construct (pədûyê YHWH, v. 10), subject of yəšubûn (they shall return) and ûbāʾû ṣiyyôn (and come to Zion)."
          ["ransom", "redeem", "free"] ]
      [ mtWitness "Isaiah 35:1, 5, 8, 10"
          "MT v. 1 has the unusual final mem on yəśuśûm before initial mem of midbār; v. 10 matches Isaiah 51:11 nearly word for word."
          "The quoted wording is attested in the Leningrad tradition.",
        witness "1QIsa^a and LXX, Isaiah 35:1-10"
          "1QIsa^a reads standard plural yśwśw in v. 1 and single mslwl in v. 8; LXX Isaiah 35:5-6 supplies the wording echoed in Matthew 11:5 and Luke 7:22."
          "Minor orthographic variants with close agreement across Hebrew and Greek witnesses." ]
      "Prophetic poem of return to Zion"
      "Addressed to weak hands, trembling knees, and anxious hearts (vv. 3-4), promising desert water, bodily healing, and safe return to Zion.",

    hebrewAnchor "SRC.SE4.ISA.40.1-11" "Isaiah" "40:1-11"
      "Comfort for Jerusalem, a wilderness highway, enduring word, and shepherd"
      "נַחֲמוּ נַחֲמוּ עַמִּי יֹאמַר אֱלֹהֵיכֶם ... קוֹל קוֹרֵא בַּמִּדְבָּר פַּנּוּ דֶּרֶךְ יְהוָה ... יָבֵשׁ חָצִיר נָבֵל צִיץ וּדְבַר־אֱלֹהֵינוּ יָקוּם לְעוֹלָם ... כְּרֹעֶה עֶדְרוֹ יִרְעֶה בִּזְרֹעוֹ יְקַבֵּץ טְלָאִים"
      "naḥămû naḥămû ʿammî yōʾmar ʾĕlōhêkem ... qôl qôrēʾ bammidbār pannû derek YHWH ... yābēš ḥāṣîr nābēl ṣîṣ ûdəbar-ʾĕlōhênû yāqûm ləʿôlām ... kərōʿeh ʿedrô yirʿeh bizrōʿô yəqabbēṣ ṭəlāʾîm"
      [ lexical "נָחַם" "nāḥam"
          "Doubled Piel imperative masculine plural (naḥămû naḥămû, v. 1), followed by the command to speak to the heart of Jerusalem (v. 2)."
          ["comfort", "console", "speak tenderly"],
        lexical "פָּנָה" "pānâ"
          "Piel imperative masculine plural (pannû, v. 3), parallel to yaššərû (make straight) in the second colon."
          ["clear", "prepare a road", "make level"],
        lexical "דְּבַר־אֱלֹהֵינוּ" "dəbar-ʾĕlōhênû"
          "Construct noun phrase (v. 8), subject of yāqûm ləʿôlām (will stand forever), contrasted with withering grass and fading flower (vv. 6-8)."
          ["word of our God", "spoken promise of God"] ]
      [ mtWitness "Isaiah 40:1, 3, 8, 11"
          "Masoretic accents in v. 3 place the break after qôrēʾ so bammidbār (in the wilderness) modifies pannû ('in the wilderness clear the way of YHWH'), matching bāʿărābâ ('in the desert') in the parallel line; v. 11 pairs YHWH's ruling arm (v. 10) with gathering lambs and leading nursing ewes."
          "The division of v. 3 differs between MT accentuation and the Greek reading.",
        witness "1QIsa^a, 1QS 8:14, and LXX, Isaiah 40:3-8"
          "In 1QIsa^a a scribe omitted vv. 7b-8a by eye-skip and a corrector added the lines above; 1QS 8:14 quotes v. 3 for going into the wilderness to study Torah; LXX attaches 'in the wilderness' to the crying voice (phōnē boōntos en tē erēmō), the wording cited in Mark 1:3."
          "Early Hebrew and Greek witnesses attest two distinct clause divisions of v. 3." ]
      "Heavenly commissioning and consolation oracle"
      "God commands plural speakers to comfort Jerusalem (vv. 1-2), heralding YHWH's return across the desert to Zion and the towns of Judah (v. 9).",

    hebrewAnchor "SRC.SE4.ISA.43.1-7" "Isaiah" "43:1-7"
      "Redemption by name, presence in water and fire, and nations given in exchange"
      "אַל־תִּירָא כִּי גְאַלְתִּיךָ קָרָאתִי בְשִׁמְךָ לִי־אָתָּה כִּי־תַעֲבֹר בַּמַּיִם אִתְּךָ־אָנִי ... מֵאֲשֶׁר יָקַרְתָּ בְעֵינַי נִכְבַּדְתָּ וַאֲנִי אֲהַבְתִּיךָ"
      "ʾal-tîrāʾ kî gəʾaltîkā qārāʾtî bəšimkā lî-ʾāttâ kî-taʿăbōr bammayim ʾittəkā-ʾānî ... mēʾăšer yāqartā bəʿênay nikbadtā waʾănî ʾăhabtîkā"
      [ lexical "גָּאַל" "gāʾal"
          "Qal perfect first common singular with second masculine singular suffix (gəʾaltîkā, v. 1), giving the ground for the prohibition ʾal-tîrāʾ (do not fear)."
          ["redeem", "reclaim as kinsman", "deliver"],
        lexical "יָקַר" "yāqar"
          "Qal perfect second masculine singular stative (yāqartā, v. 4), paired with Niphal nikbadtā (you are honored) and Qal ʾăhabtîkā (I love you)."
          ["be precious", "be costly", "be valued"],
        lexical "כֹּפֶר" "kōper"
          "Masculine singular noun with suffix (koprəkā, v. 3), naming Egypt, Cush, and Seba as the price given in exchange for Israel."
          ["ransom", "exchange price", "payment"] ]
      [ mtWitness "Isaiah 43:1-4"
          "The temporal clauses in v. 2 ('when you pass through the waters ... when you walk through fire') promise presence and survival during crossing; vv. 3-4 state that YHWH gives Egypt, Cush, and Seba as ransom in place of Israel."
          "The quoted wording is attested in the Leningrad tradition.",
        witness "1QIsa^a and LXX, Isaiah 43:1-7"
          "1QIsa^a matches MT throughout vv. 1-7, including the ransom nations of vv. 3-4; LXX aligns closely and renders ʾādām (v. 4) as anthrōpous (people)."
          "High agreement across Qumran, Masoretic, and Greek witnesses." ]
      "Prophetic salvation oracle"
      "YHWH addresses scattered Jacob-Israel (vv. 1, 5-6), promising presence through peril and regathering from east, west, north, and south.",

    hebrewAnchor "SRC.SE4.ISA.43.10-13" "Isaiah" "43:10-13"
      "Israel bears witness to YHWH as the only God and savior"
      "אַתֶּם עֵדַי נְאֻם־יְהוָה ... לְפָנַי לֹא־נוֹצַר אֵל וְאַחֲרַי לֹא יִהְיֶה ... וְאֵין מִבַּלְעָדַי מוֹשִׁיעַ"
      "ʾattem ʿēday nəʾum-YHWH ... ləpānay lōʾ-nôṣar ʾēl wəʾaḥăray lōʾ yihyeh ... wəʾên mibbalʿāday môšîaʿ"
      [ lexical "עֵד" "ʿēd"
          "Masculine plural with first singular suffix in v. 10. The speaker addresses the witnesses in the second person."
          ["witness", "one who testifies"],
        lexical "יָצַר" "yāṣar"
          "Niphal perfect third masculine singular, nôṣar, negated with ʾēl as its subject."
          ["be formed", "be fashioned"],
        lexical "יָשַׁע" "yāšaʿ"
          "Hiphil participle masculine singular, môšîaʿ, after the negative existential in v. 11."
          ["savior", "one who delivers"] ]
      [ mtWitness "Isaiah 43:10-11"
          "Before me and after me frame the denial. Verse 11 names YHWH and excludes any other savior."
          "The excerpt gives the pointed Masoretic reading.",
        witness "1QIsa^a, col. XXXVI, and LXX Isaiah 43:10"
          "The scroll reads לפני לוא נוצר אל ואחרי לוא היה. Its final היה differs from MT יהיה. Greek has οὐκ ἐγένετο ἄλλος θεός followed by καὶ μετ᾽ ἐμὲ οὐκ ἔσται."
          "All three witnesses preserve the two negations." ]
      "Prophetic trial speech before the assembled nations"
      "YHWH addresses Israel as his witness and chosen servant. The nations have been invited to produce witnesses of their own in v. 9.",

    hebrewAnchor "SRC.SE4.ISA.44.9-20" "Isaiah" "44:9-20"
      "Mockery of a carved image made from half a cooking log"
      "חֶצְיוֹ שָׂרַף בְּמוֹ־אֵשׁ ... וּשְׁאֵרִיתוֹ לְאֵל עָשָׂה לְפִסְלוֹ יִסְגָּד־לוֹ וְיִשְׁתַּחוּ ... רֹעֶה אֵפֶר לֵב הוּתַל הִטָּהוּ וְלֹא־יַצִּיל אֶת־נַפְשׁוֹ וְלֹא יֹאמַר הֲלוֹא שֶׁקֶר בִּימִינִי"
      "ḥeṣyô śārap bəmô-ʾēš ... ûšəʾērîtô ləʾēl ʿāśâ ləpislô yisgod-lô wəyištaḥû ... rōʿeh ʾēper lēb hûtal hiṭṭāhû wəlōʾ-yaṣṣîl ʾet-napšô wəlōʾ yōʾmar hălôʾ šeqer bîmînî"
      [ lexical "פֶּסֶל" "pesel"
          "Masculine singular noun with third singular suffix (ləpislô, v. 17), naming the carved figure shaped from the remainder of the same timber burned for cooking."
          ["carved image", "idol", "sculpted statue"],
        lexical "הָתַל" "hātal"
          "Hophal perfect third masculine singular (hûtal, v. 20) used attributively with lēb (a deceived heart/mind), subject of hiṭṭāhû (has led him astray)."
          ["be deluded", "be mocked", "be deceived"],
        lexical "שֶׁקֶר" "šeqer"
          "Masculine singular noun in the unasked question hălôʾ šeqer bîmînî ('Is there not a lie in my right hand?', v. 20)."
          ["lie", "falsehood", "fraud"] ]
      [ mtWitness "Isaiah 44:16-17, 20"
          "Follows the ironsmith and woodworker step by step (vv. 12-17), contrasting the half-log burned for bread and meat with the remainder bowed down to as a god, and concludes in vv. 18-20 that the maker does not recognize the falsehood in his hand."
          "The quoted wording is attested in the Leningrad tradition.",
        witness "1QIsa^a and LXX, Isaiah 44:9-20"
          "1QIsa^a matches MT closely throughout the passage; LXX retains the half-log contrast and closing question while condensing several carpentry terms."
          "Strong agreement across Hebrew and Greek witnesses." ]
      "Prophetic satire against carved images"
      "Addressed to Judean exiles in Babylon alongside proclamations that YHWH alone is God (Isaiah 44:6-8, 21-22).",

    hebrewAnchor "SRC.SE4.ISA.45.1-4" "Isaiah" "45:1-4"
      "Cyrus addressed by name as YHWH's anointed"
      "כֹּה־אָמַר יְהוָה לִמְשִׁיחוֹ לְכוֹרֶשׁ אֲשֶׁר־הֶחֱזַקְתִּי בִימִינוֹ לְרַד־לְפָנָיו גּוֹיִם ... לְמַעַן עַבְדִּי יַעֲקֹב וְיִשְׂרָאֵל בְּחִירִי וָאֶקְרָא לְךָ בִּשְׁמֶךָ אֲכַנְּךָ וְלֹא יְדַעְתָּנִי"
      "kōh-ʾāmar YHWH limšîḥô ləkôreš ʾăšer-heḥĕzaqtî bîmînô lərad-ləpānāyw gôyim ... ləmaʿan ʿabdî yaʿăqōb wəyiśrāʾēl bəḥîrî wāʾeqrāʾ ləkā bišmekā ʾăkannəkā wəlōʾ yədaʿtānî"
      [ lexical "מָשִׁיחַ" "māšîaḥ"
          "Masculine singular verbal adjective with third singular suffix (limšîḥô, v. 1), standing in apposition to ləkôreš; the only Old Testament text applying this title to a foreign king."
          ["anointed one", "anointed king", "commissioned ruler"],
        lexical "כּוֹרֶשׁ" "kôreš"
          "Proper name of Cyrus II of Persia (reigned 559 to 530 BCE), who took Babylon in 539 BCE."
          ["Cyrus"],
        lexical "כָּנָה" "kānâ"
          "Piel imperfect first common singular with second singular suffix (ʾăkannəkā, v. 4), paired with wəlōʾ yədaʿtānî ('though you have not known me')."
          ["give a title of honor", "surname"] ]
      [ mtWitness "Isaiah 45:1, 4"
          "Pairs the royal title limšîḥô with the explicit clause wəlōʾ yədaʿtānî ('though you do not know me') and states that YHWH calls Cyrus for the sake of Jacob and Israel (v. 4) so all may know there is none besides YHWH (v. 6)."
          "The quoted wording is attested in MT; the time of composition relative to Cyrus's reign is not stated in the oracle.",
        witness "1QIsa^a, LXX, and Cyrus Cylinder comparative parallel"
          "1QIsa^a matches MT lmšyḥw lkwryš; LXX reads tō christō mou Kyrō (a few late Greek copies corrupt Kyrō to Kyriō). The sixth-century Cyrus Cylinder uses similar royal language for Marduk taking Cyrus by the hand."
          "Early Hebrew and Greek manuscripts agree on the name and title." ]
      "Royal commissioning oracle"
      "Spoken directly to Cyrus of Persia while addressing Judean exiles who hear the oracle (vv. 4, 9-13).",

    hebrewAnchor "SRC.SE4.ISA.45.18-23" "Isaiah" "45:18-23"
      "The Creator calls the ends of the earth and swears by himself"
      "בּוֹרֵא הַשָּׁמַיִם ... לָשֶׁבֶת יְצָרָהּ אֲנִי יְהוָה וְאֵין עוֹד ... בִּי נִשְׁבַּעְתִּי ... כִּי־לִי תִּכְרַע כָּל־בֶּרֶךְ תִּשָּׁבַע כָּל־לָשׁוֹן"
      "bôrēʾ haššāmayim ... lāšebet yəṣārāh ʾănî YHWH wəʾên ʿôd ... bî nišbaʿtî ... kî-lî tikraʿ kol-berek tiššābaʿ kol-lāšôn"
      [ lexical "בָּרָא" "bārāʾ"
          "Qal active participle masculine singular in v. 18 identifying the speaker as maker of the heavens."
          ["create", "bring into being"],
        lexical "כָּרַע" "kāraʿ"
          "Qal imperfect third feminine singular in v. 23 with 'every knee' as subject."
          ["bend", "kneel"],
        lexical "שָׁבַע" "šābaʿ"
          "Niphal perfect first singular of the speaker's oath and Niphal imperfect third feminine singular of every tongue in v. 23."
          ["swear", "take an oath"] ]
      [ mtWitness "Isaiah 45:18, 23"
          "The maker of the heavens forms the earth for habitation. The same speaker swears by himself and names every knee and tongue."
          "The Hebrew distinguishes the speaker's oath from the oath of those addressed.",
        witness "1QIsa^a, cols. XXXVIII-XXXIX, and LXX Isaiah 45:18-23"
          "The scroll preserves the creation oracle and oath. LXX 45:23 has ἐμοὶ κάμψει πᾶν γόνυ and ὀμεῖται πᾶσα γλῶσσα τὸν θεόν."
          "The Hebrew and Greek retain the universal scope of both clauses." ]
      "Creation oracle, summons to the nations, and divine oath"
      "YHWH calls the survivors of the nations to assemble and all the ends of the earth to turn to him for salvation.",

    hebrewAnchor "SRC.SE4.ISA.49.1-6" "Isaiah" "49:1-6"
      "The Servant called Israel and sent to restore Jacob and enlighten the nations"
      "וַיֹּאמֶר לִי עַבְדִּי־אָתָּה יִשְׂרָאֵל אֲשֶׁר־בְּךָ אֶתְפָּאָר ... נָקֵל מִהְיוֹתְךָ לִי עֶבֶד לְהָקִים אֶת־שִׁבְטֵי יַעֲקֹב ... וּנְתַתִּיךָ לְאוֹר גּוֹיִם לִהְיוֹת יְשׁוּעָתִי עַד־קְצֵה הָאָרֶץ"
      "wayyōʾmer lî ʿabdî-ʾāttâ yiśrāʾēl ʾăšer-bəkā ʾetpāʾār ... nāqēl mihyôtəkā lî ʿebed ləhāqîm ʾet-šibṭê yaʿăqōb ... ûnətattîkā ləʾôr gôyim lihyôt yəšûʿātî ʿad-qəṣēh hāʾāreṣ"
      [ lexical "עֶבֶד" "ʿebed"
          "Masculine singular noun (vv. 3, 5, 6), addressed as yiśrāʾēl in v. 3 and charged in vv. 5-6 to bring Jacob and Israel back to YHWH."
          ["servant", "commissioned envoy"],
        lexical "אוֹר גּוֹיִם" "ʾôr gôyim"
          "Construct noun phrase after lə- (v. 6), naming the expanded assignment beyond raising up the tribes of Jacob."
          ["light of the nations", "light for the Gentiles"],
        lexical "יְשׁוּעָה" "yəšûʿâ"
          "Feminine singular noun with first singular suffix (yəšûʿātî, v. 6), governed by lihyôt ('to be my salvation to the end of the earth')."
          ["salvation", "deliverance", "rescue"] ]
      [ mtWitness "Isaiah 49:3, 6"
          "MT retains yiśrāʾēl in v. 3 even though vv. 5-6 give the Servant a task toward Jacob and Israel; v. 5 has Ketiv lōʾ (not) alongside Qere lô (to him: 'that Israel be gathered to him')."
          "The juxtaposition of v. 3 and vv. 5-6 is attested across the primary Hebrew tradition.",
        witness "1QIsa^a and LXX, Isaiah 49:3-6"
          "1QIsa^a keeps yiśrāʾēl in v. 3 and reads lw (to him) in v. 5; only one late medieval Hebrew copy (Kennicott 96) omits yiśrāʾēl in v. 3. LXX retains Israēl in v. 3; v. 6 is quoted in Acts 13:47."
          "Early manuscripts uniformly attest yiśrāʾēl in v. 3." ]
      "First-person prophetic commissioning speech (Second Servant Song)"
      "The speaker addresses coastlands and distant peoples (v. 1), recounting call from the womb, perceived vain labor (v. 4), and YHWH's reply (vv. 5-6).",

    hebrewAnchor "SRC.SE4.ISA.52.13-53.2" "Isaiah" "52:13-53:2"
      "Exaltation of the disfigured Servant, reaction of nations, and 1QIsa^a variant"
      "הִנֵּה יַשְׂכִּיל עַבְדִּי יָרוּם וְנִשָּׂא וְגָבַהּ מְאֹד כַּאֲשֶׁר שָׁמְמוּ עָלֶיךָ רַבִּים כֵּן־מִשְׁחַת מֵאִישׁ מַרְאֵהוּ ... כֵּן יַזֶּה גּוֹיִם רַבִּים ... מִי הֶאֱמִין לִשְׁמֻעָתֵנוּ וּזְרוֹעַ יְהוָה עַל־מִי נִגְלָתָה ... לֹא־תֹאַר לוֹ וְלֹא הָדָר"
      "hinnēh yaśkîl ʿabdî yārûm wəniśśāʾ wəgābah məʾōd kaʾăšer šāməmû ʿālêkā rabbîm kēn-mišḥat mēʾîš marʾēhû ... kēn yazzeh gôyim rabbîm ... mî heʾĕmîn lišmuʿātēnû ûzərôaʿ YHWH ʿal-mî niglātâ ... lōʾ-tōʾar lô wəlōʾ hādār"
      [ lexical "מִשְׁחַת" "mišḥat"
          "Construct noun from šāḥat (mar/disfigure) in MT Isaiah 52:14 ('disfigurement beyond a human was his appearance'); 1QIsa^a writes mšḥty, which can also be read from māšaḥ (anoint)."
          ["disfigurement", "marring", "ruined appearance"],
        lexical "נָזָה" "nāzâ"
          "Hiphil imperfect third masculine singular (yazzeh, 52:15), used for sprinkling in Leviticus 4:6 and 16:14, and also compared with a root meaning 'leap/startle' matching LXX thaumasontai."
          ["sprinkle", "startle", "make leap"],
        lexical "שָׂכַל" "śākal"
          "Hiphil imperfect third masculine singular (yaśkîl, 52:13), followed by three verbs of height (yārûm wəniśśāʾ wəgābah)."
          ["act wisely", "succeed", "prosper"] ]
      [ mtWitness "Isaiah 52:13-53:2"
          "Opens the poem continued in Isaiah 53:3-12; shifts from second person (ʿālêkā, 52:14a) to third person (marʾēhû, 52:14b) and then to first-person plural speakers ('our report,' 53:1)."
          "Two lexical difficulties (mišḥat and yazzeh) and the shift of speakers are attested in MT.",
        witness "1QIsa^a and LXX, Isaiah 52:13-53:2 (DJD XXXII)"
          "1QIsa^a reads mšḥty in 52:14; LXX renders 52:15a as 'so many nations shall marvel (thaumasontai) at him,' and 53:1 is cited in John 12:38 and Romans 10:16."
          "Qumran and Greek witnesses record key variants in 52:14-15." ]
      "Opening frame of the Fourth Servant Song"
      "YHWH speaks about his servant before nations and kings (52:13-15); a plural group ('we') then speaks in 53:1-2.",

    hebrewAnchor "SRC.SE4.ISA.56.1-8" "Isaiah" "56:1-8"
      "Foreigners and eunuchs welcomed into a house of prayer for all peoples"
      "וְאַל־יֹאמַר בֶּן־הַנֵּכָר הַנִּלְוָה אֶל־יְהוָה לֵאמֹר הַבְדֵּל יַבְדִּילַנִי יְהוָה מֵעַל עַמּוֹ וְאַל־יֹאמַר הַסָּרִיס הֵן אֲנִי עֵץ יָבֵשׁ ... וְנָתַתִּי לָהֶם בְּבֵיתִי וּבְחוֹמֹתַי יָד וָשֵׁם טוֹב מִבָּנִים וּמִבָּנוֹת ... כִּי בֵיתִי בֵּית־תְּפִלָּה יִקָּרֵא לְכָל־הָעַמִּים"
      "wəʾal-yōʾmar ben-hannēkār hannilwâ ʾel-YHWH lēʾmōr habdēl yabdîlanî YHWH mēʿal ʿammô wəʾal-yōʾmar hassārîs hēn ʾănî ʿēṣ yābēš ... wənātattî lāhem bəbêtî ûbəḥômōtay yād wāšēm ṭôb mibbānîm ûmibbānôt ... kî bêtî bêt-təpillâ yiqqārēʾ ləkol-hāʿammîm"
      [ lexical "סָרִיס" "sārîs"
          "Masculine singular noun with definite article (hassārîs, vv. 3-4), naming a eunuch who calls himself 'a dry tree' and is barred from the assembly in Deuteronomy 23:2 (Eng 23:1)."
          ["eunuch", "castrated court official"],
        lexical "בֶּן־הַנֵּכָר" "ben-hannēkār"
          "Construct noun phrase (vv. 3, 6) modified by Niphal participle hannilwâ (who has joined himself to YHWH), whose offerings are accepted on the altar (v. 7)."
          ["foreigner", "non-Israelite"],
        lexical "יָד וָשֵׁם" "yād wāšēm"
          "Paired nouns (literally 'a hand/monument and a name', v. 5) promised inside YHWH's house and walls as better than sons and daughters."
          ["monument and name", "enduring memorial"] ]
      [ mtWitness "Isaiah 56:3, 5, 7"
          "Opens with a charge to guard justice and do righteousness (v. 1), answers the fears of Sabbath-keeping eunuchs and foreigners (vv. 3-6), and calls the temple a house of prayer for all peoples (v. 7)."
          "The quoted wording is attested in MT and stands beside Deuteronomy 23:1-8.",
        witness "1QIsa^a and LXX, Isaiah 56:1-8"
          "1QIsa^a matches MT closely with fuller spelling; LXX Isaiah 56:7 (ho gar oikos mou oikos proseuchēs klēthēsetai pasin tois ethnesin) is quoted in Mark 11:17."
          "Strong agreement across Qumran, Masoretic, and Greek witnesses." ]
      "Post-exilic prophetic oracle of inclusion"
      "YHWH addresses the restored community in Judah, answering fears of exclusion voiced by foreigners joined to YHWH and by eunuchs.",

    -- =========================================================================
    -- II. Jeremiah (13 anchors)
    -- =========================================================================

    hebrewAnchor "SRC.SE4.JER.1.4-10" "Jeremiah" "1:4-10"
      "Call from the womb and appointment over nations"
      "בְּטֶרֶם אֶצָּרְךָ בַבֶּטֶן יְדַעְתִּיךָ וּבְטֶרֶם תֵּצֵא מֵרֶחֶם הִקְדַּשְׁתִּיךָ נָבִיא לַגּוֹיִם נְתַתִּיךָ ... רְאֵה הִפְקַדְתִּיךָ הַיּוֹם הַזֶּה עַל־הַגּוֹיִם וְעַל־הַמַּמְלָכוֹת לִנְתוֹשׁ וְלִנְתוֹץ ... לִבְנוֹת וְלִנְטוֹעַ"
      "bəṭerem ʾeṣṣorkā babbeṭen yədaʿtîkā ûbəṭerem tēṣēʾ mēreḥem hiqdaštîkā nābîʾ laggôyim nətattîkā ... rəʾēh hipqadtîkā hayyôm hazzeh ʿal-haggôyim wəʿal-hammamlākôt lintôš wəlintôṣ ... libnôt wəlinṭôaʿ"
      [ lexical "יָצַר" "yāṣar"
          "Qal imperfect first common singular with second singular suffix (Qere ʾeṣṣorkā; Ketiv ʾṣwrk, v. 5), preceded by bəṭerem ('before I formed you in the belly')."
          ["form", "fashion", "shape"],
        lexical "קָדַשׁ" "qādaš"
          "Hiphil perfect first common singular with second singular suffix (hiqdaštîkā, v. 5), parallel to yədaʿtîkā (I knew you) and nətattîkā (I appointed you)."
          ["set apart", "consecrate", "dedicate"],
        lexical "פָּקַד" "pāqad"
          "Hiphil perfect first common singular with second singular suffix (hipqadtîkā, v. 10), governing ʿal-haggôyim (over the nations) and six infinitives of uprooting and building."
          ["appoint", "commission", "set in charge"] ]
      [ mtWitness "Jeremiah 1:5, 10"
          "Verse 5 has orthographic Ketiv ʾṣwrk alongside Qere ʾeṣṣorkā; v. 10 pairs four infinitives of plucking up and destroying with two infinitives of building and planting."
          "The quoted wording is attested in the Leningrad tradition.",
        witness "LXX, Jeremiah 1:4-10"
          "Matches MT closely throughout vv. 4-10 (pro tou me plasai se en koilia epistamai se)."
          "High agreement between Hebrew and Greek witnesses." ]
      "Prophetic call narrative"
      "YHWH speaks to Jeremiah of Anathoth, answers his objection 'I am only a youth' (v. 6), and appoints him a prophet to Judah and the nations.",

    hebrewAnchor "SRC.SE4.JER.4.23-26" "Jeremiah" "4:23-26"
      "Vision of the earth returning to tohu wabohu"
      "רָאִיתִי אֶת־הָאָרֶץ וְהִנֵּה־תֹהוּ וָבֹהוּ וְאֶל־הַשָּׁמַיִם וְאֵין אוֹרָם ... רָאִיתִי וְהִנֵּה אֵין הָאָדָם וְכָל־עוֹף הַשָּׁמַיִם נָדָדוּ"
      "rāʾîtî ʾet-hāʾāreṣ wəhinnēh-tōhû wābōhû wəʾel-haššāmayim wəʾên ʾôrām ... rāʾîtî wəhinnēh ʾên hāʾādām wəkol-ʿôp haššāmayim nādādû"
      [ lexical "תֹהוּ וָבֹהוּ" "tōhû wābōhû"
          "Paired nouns attested together elsewhere in the Hebrew Bible only in Genesis 1:2, predicated here of hāʾāreṣ (the earth/land) in v. 23."
          ["formless and void", "waste and emptiness"],
        lexical "רָעַשׁ" "rāʿaš"
          "Qal active participle masculine plural (rōʿăšîm, v. 24), predicate of hehārîm (the mountains)."
          ["quake", "shake", "tremble"],
        lexical "נָדַד" "nādad"
          "Qal perfect third common plural in pausal form (nādādû, v. 25), with kol-ʿôp haššāmayim (all the birds of heaven) as subject."
          ["flee", "wander away", "depart"] ]
      [ mtWitness "Jeremiah 4:23-26"
          "Four consecutive clauses opening with rāʾîtî ('I looked') report the absence of light, quaking mountains, no human being (ʾên hāʾādām), fleeing birds, and ruined farmland (karmel); v. 27 immediately adds 'yet I will not make a full end.'"
          "MT preserves the verbatim verbal echo of Genesis 1:2.",
        witness "LXX, Jeremiah 4:23-26"
          "Renders tōhû wābōhû simply as outhen ('nothing'), differing from LXX Genesis 1:2 (aoratos kai akataskeuastos) while retaining the rest of the vision."
          "Hebrew uniquely preserves the exact verbal pair from Genesis 1:2." ]
      "Prophetic vision poem"
      "Jeremiah reports a vision concerning Judah and Jerusalem amid warnings of an approaching army from the north (Jeremiah 4:6, 19-29).",

    hebrewAnchor "SRC.SE4.JER.6.13-15" "Jeremiah" "6:13-15"
      "Greed for unjust gain and prophets and priests crying 'Peace, peace'"
      "כִּי מִקְּטַנָּם וְעַד־גְּדוֹלָם כֻּלּוֹ בּוֹצֵעַ בָּצַע וּמִנָּבִיא וְעַד־כֹּהֵן כֻּלּוֹ עֹשֶׂה שָּׁקֶר וַיְרַפְּאוּ אֶת־שֶׁבֶר עַמִּי עַל־נְקַלָּה לֵאמֹר שָׁלוֹם שָׁלוֹם וְאֵין שָׁלוֹם"
      "kî miqqəṭannām wəʿad-gədôlām kullô bôṣēaʿ bāṣaʿ ûminnābîʾ wəʿad-kōhēn kullô ʿōśeh šāqer wayərappəʾû ʾet-šeber ʿammî ʿal-nəqallâ lēʾmōr šālôm šālôm wəʾên šālôm"
      [ lexical "בֶּצַע" "beṣaʿ"
          "Masculine singular noun in pausal form (bāṣaʿ, v. 13) governed by cognate participle bôṣēaʿ, predicated of everyone from least to greatest."
          ["unjust gain", "greed", "dishonest profit"],
        lexical "שֶׁקֶר" "šeqer"
          "Masculine singular noun in pausal form (šāqer, v. 13), object of ʿōśeh (practicing) with both prophet and priest as subjects."
          ["falsehood", "deceit", "fraud"],
        lexical "שָׁלוֹם" "šālôm"
          "Doubled direct-speech noun (šālôm šālôm, v. 14), immediately negated by wəʾên šālôm ('and there is no peace') after healing the wound lightly (ʿal-nəqallâ)."
          ["peace", "well-being", "safety"] ]
      [ mtWitness "Jeremiah 6:13-14"
          "Verse 15 adds that they felt no shame and did not know how to blush; MT repeats vv. 13-15 nearly word for word at Jeremiah 8:10b-12."
          "The quoted wording in Jeremiah 6:13-15 is stable in MT.",
        witness "LXX, Jeremiah 6:13-15 (compare MT Jeremiah 8:10b-12)"
          "LXX includes Jeremiah 6:13-15 (eirēnē eirēnē, kai pou estin eirēnē) while omitting the parallel lines in Jeremiah 8:10b-12, reflecting a shorter Hebrew parent text."
          "Hebrew and Greek agree in Jeremiah 6 while differing on the doublet in Jeremiah 8." ]
      "Prophetic judgment oracle"
      "YHWH indicts the inhabitants of Jerusalem from least to greatest, naming prophets and priests who offer light assurances of peace.",

    hebrewAnchor "SRC.SE4.JER.8.8-9" "Jeremiah" "8:8-9"
      "The lying pen of the scribes and rejection of YHWH's word"
      "אֵיכָה תֹאמְרוּ חֲכָמִים אֲנַחְנוּ וְתוֹרַת יְהוָה אִתָּנוּ אָכֵן הִנֵּה לַשֶּׁקֶר עָשָׂה עֵט שֶׁקֶר סֹפְרִים ... הִנֵּה בִדְבַר־יְהוָה מָאָסוּ וְחָכְמַת־מֶה לָהֶם"
      "ʾêkâ tōʾmərû ḥăkāmîm ʾănaḥnû wətôrat YHWH ʾittānû ʾākēn hinnēh laššeqer ʿāśâ ʿēṭ šeqer sōpərîm ... hinnēh bidbar-YHWH māʾāsû wəḥokmat-meh lāhem"
      [ lexical "תּוֹרָה" "tôrâ"
          "Feminine singular construct (tôrat YHWH, v. 8), cited in the quoted boast of the wise and contrasted in v. 9 with dəbar-YHWH (the word of YHWH)."
          ["law", "instruction", "written code"],
        lexical "עֵט" "ʿēṭ"
          "Masculine singular noun in construct with šeqer (ʿēṭ šeqer sōpərîm, v. 8), literally 'a stylus of falsehood of scribes.'"
          ["stylus", "pen"],
        lexical "סֹפֵר" "sōpēr"
          "Masculine plural noun (sōpərîm, v. 8), naming professional writers, copyists, and legal officials."
          ["scribe", "copyist", "writer"] ]
      [ mtWitness "Jeremiah 8:8-9"
          "The compact clause laššeqer ʿāśâ ʿēṭ šeqer sōpərîm (v. 8b) omits an explicit object for ʿāśâ, allowing either 'the lying pen of the scribes has made it [the law] into a lie' or 'the lying pen of the scribes has acted for falsehood.'"
          "Both the omitted object in v. 8b and the exact target of the rebuke are syntactically open.",
        witness "LXX, Jeremiah 8:8-9"
          "Renders v. 8b as eis matēn egenēthē schoinos pseudēs grammateusin ('in vain has the false stylus become for the scribes'), keeping the indictment of scribes without making tôrâ the direct object."
          "Hebrew and Greek both preserve the rebuke of scribal falsehood." ]
      "Prophetic disputation speech"
      "Addressed to Jerusalem's sages and scribes who say 'we are wise and the law of YHWH is with us' while rejecting YHWH's word.",

    hebrewAnchor "SRC.SE4.JER.9.23-24" "Jeremiah" "9:23-24"
      "Boasting only in knowing YHWH who practices steadfast love, justice, and righteousness"
      "אַל־יִתְהַלֵּל חָכָם בְּחָכְמָתוֹ וְאַל־יִתְהַלֵּל הַגִּבּוֹר בִּגְבוּרָתוֹ אַל־יִתְהַלֵּל עָשִׁיר בְּעָשְׁרוֹ כִּי אִם־בְּזֹאת יִתְהַלֵּל הַמִּתְהַלֵּל הַשְׂכֵּל וְיָדֹעַ אוֹתִי כִּי אֲנִי יְהוָה עֹשֶׂה חֶסֶד מִשְׁפָּט וּצְדָקָה בָּאָרֶץ כִּי־בְאֵלֶּה חָפַצְתִּי"
      "ʾal-yithallēl ḥākām bəḥokmātô wəʾal-yithallēl haggibbôr bigbûrātô ʾal-yithallēl ʿāšîr bəʿošrô kî ʾim-bəzōʾt yithallēl hammithallēl haśkēl wəyādōaʿ ʾôtî kî ʾănî YHWH ʿōśeh ḥesed mišpāṭ ûṣədāqâ bāʾāreṣ kî-bəʾēlleh ḥāpaṣtî"
      [ lexical "הָלַל" "hālal"
          "Hithpael jussive (yithallēl) and participle (hammithallēl, MT 9:22-23), prohibiting boasting in wisdom, might, or riches."
          ["boast", "glory in", "pride oneself"],
        lexical "חֶסֶד" "ḥesed"
          "Masculine singular noun opening the three objects of ʿōśeh (ḥesed, mišpāṭ, ṣədāqâ, MT 9:23), followed by kî-bəʾēlleh ḥāpaṣtî ('for in these I delight')."
          ["steadfast love", "covenant loyalty", "mercy"],
        lexical "מִשְׁפָּט וּצְדָקָה" "mišpāṭ ûṣədāqâ"
          "Paired nouns governed by ʿōśeh and localized by bāʾāreṣ ('in the earth/land')."
          ["justice and righteousness", "right judgment"] ]
      [ mtWitness "MT Jeremiah 9:22-23 (English Jeremiah 9:23-24)"
          "English 9:23-24 corresponds to MT 9:22-23 because English 9:1 is MT 8:23. Paired infinitives absolute (haśkēl wəyādōaʿ, 'understanding and knowing me') explain bəzōʾt ('in this')."
          "The quoted wording is attested in the Leningrad tradition.",
        witness "LXX, Jeremiah 9:22-23 (Rahlfs)"
          "Follows MT closely, adding 'for in these is my will, says the Lord'; a shortened form of the saying is quoted in 1 Corinthians 1:31 and 2 Corinthians 10:17."
          "Close agreement between MT and LXX." ]
      "Prophetic wisdom saying"
      "YHWH addresses wise, mighty, and wealthy listeners in Judah, naming what alone warrants boasting.",

    hebrewAnchor "SRC.SE4.JER.12.1-4" "Jeremiah" "12:1-4"
      "Questioning why the way of the wicked succeeds"
      "צַדִּיק אַתָּה יְהוָה כִּי אָרִיב אֵלֶיךָ אַךְ מִשְׁפָּטִים אֲדַבֵּר אוֹתָךְ מַדּוּעַ דֶּרֶךְ רְשָׁעִים צָלֵחָה שָׁלוּ כָּל־בֹּגְדֵי בָגֶד ... עַד־מָתַי תֶּאֱבַל הָאָרֶץ וְעֵשֶׂב כָּל־הַשָּׂדֶה יִיבָשׁ מֵרָעַת יֹשְׁבֵי־בָהּ"
      "ṣaddîq ʾattâ YHWH kî ʾārîb ʾēlêkā ʾak mišpāṭîm ʾădabēr ʾôtāk maddûaʿ derek rəšāʿîm ṣālēḥâ šālû kol-bōgədê bāged ... ʿad-mātay teʾĕbal hāʾāreṣ wəʿēśeb kol-haśśādeh yîbāš mērāʿat yōšəbê-bāh"
      [ lexical "רִיב" "rîb"
          "Qal imperfect first common singular (ʾārîb, v. 1) paired with mišpāṭîm ʾădabēr ('I will speak legal cases with you'), framing the address in courtroom terms."
          ["contend", "plead a case", "dispute"],
        lexical "צָלֵחַ" "ṣālēaḥ"
          "Qal perfect third feminine singular (ṣālēḥâ, v. 1), predicate of derek rəšāʿîm (the way of the wicked) in the question introduced by maddûaʿ (why)."
          ["succeed", "thrive", "go well"],
        lexical "בָּגַד" "bāgad"
          "Qal participle plural construct with cognate pausal noun (bōgədê bāged, v. 1), subject of šālû (they are at ease) while land, animals, and birds perish (v. 4)."
          ["act treacherously", "betray", "deal faithlessly"] ]
      [ mtWitness "Jeremiah 12:1, 4"
          "Opens by affirming YHWH's righteousness (ṣaddîq ʾattâ) before asking why treacherous people live at ease; MT v. 4b ends 'he will not see our latter end (ʾaḥărîtēnû).' YHWH answers in v. 5 with a question about running with footmen and horses."
          "The quoted wording is attested in MT.",
        witness "LXX, Jeremiah 12:1-4"
          "Follows MT closely in vv. 1-4a; in v. 4b LXX reads 'our ways' (hodous hēmōn, reflecting ʾorḥōtēnû) where MT has ʾaḥărîtēnû ('our end')."
          "One minor noun variant in v. 4b; full agreement on the opening legal question." ]
      "Prophetic lament and legal dispute (rîb)"
      "Jeremiah speaks directly to YHWH after discovering a murder plot by his own kinsmen from Anathoth (Jeremiah 11:18-23).",

    hebrewAnchor "SRC.SE4.JER.18.1-12" "Jeremiah" "18:1-12"
      "The potter's house and conditional declarations to nations"
      "וְנִשְׁחַת הַכְּלִי אֲשֶׁר הוּא עֹשֶׂה בַּחֹמֶר בְּיַד הַיּוֹצֵר וְשָׁב וַיַּעֲשֵׂהוּ כְּלִי אַחֵר ... הִנֵּה כַחֹמֶר בְּיַד הַיּוֹצֵר כֵּן־אַתֶּם בְּיָדִי בֵּית יִשְׂרָאֵל ... וְשָׁב הַגּוֹי הַהוּא מֵרָעָתוֹ אֲשֶׁר דִּבַּרְתִּי עָלָיו וְנִחַמְתִּי עַל־הָרָעָה אֲשֶׁר חָשַׁבְתִּי לַעֲשׂוֹת לוֹ"
      "wənišḥat hakkəlî ʾăšer hûʾ ʿōśeh baḥōmer bəyad hayyôṣēr wəšāb wayyaʿăśēhû kəlî ʾaḥēr ... hinnēh kaḥōmer bəyad hayyôṣēr kēn-ʾattem bəyādî bêt yiśrāʾēl ... wəšāb haggôy hahûʾ mērāʿātô ʾăšer dibbartî ʿālāyw wəniḥamtî ʿal-hārāʿâ ʾăšer ḥāšabtî laʿăśôt lô"
      [ lexical "יָצַר" "yāṣar"
          "Qal active participle with definite article (hayyôṣēr, vv. 4, 6), subject of wəšāb wayyaʿăśēhû ('he reworked it into another vessel as seemed right in the potter's eyes')."
          ["potter", "maker", "artisan"],
        lexical "שׁוּב" "šûb"
          "Qal perfect third masculine singular (wəšāb, v. 8; imperative šûbû, v. 11), naming a nation's turning from its evil in the conditional clause."
          ["turn back", "repent", "do again"],
        lexical "נָחַם" "nāḥam"
          "Niphal perfect first common singular (wəniḥamtî, vv. 8, 10), naming YHWH's relenting both from announced disaster upon turning and from promised good upon doing evil."
          ["relent", "reconsider", "change course"] ]
      [ mtWitness "Jeremiah 18:4, 6, 8"
          "States a paired conditional rule in vv. 7-10 applying to any nation or kingdom; in v. 4 MT reads baḥōmer ('in/of clay') while some medieval Hebrew manuscripts read kaḥōmer."
          "The quoted wording is attested in the Leningrad tradition.",
        witness "4QJer^a and LXX, Jeremiah 18:1-12"
          "Fragmentary 4QJer^a and LXX match MT's paired conditional clauses (LXX renders niḥamtî as metanoēsō in vv. 8 and 10)."
          "Strong agreement across Qumran, Masoretic, and Greek witnesses." ]
      "Symbolic workshop vision and conditional oracle"
      "YHWH sends Jeremiah to the potter's house and then speaks through him to the house of Israel and the people of Judah (vv. 6, 11).",

    hebrewAnchor "SRC.SE4.JER.20.7-18" "Jeremiah" "20:7-18"
      "Lament of being persuaded and overpowered, and cursing the day of birth"
      "פִּתִּיתַנִי יְהוָה וָאֶפָּת חֲזַקְתַּנִי וַתּוּכָל הָיִיתִי לִשְׂחוֹק כָּל־הַיּוֹם ... וְהָיָה בְלִבִּי כְּאֵשׁ בֹּעֶרֶת עָצֻר בְּעַצְמֹתָי ... אָרוּר הַיּוֹם אֲשֶׁר יֻלַּדְתִּי בּוֹ ... לָמָּה זֶּה מֵרֶחֶם יָצָאתִי לִרְאוֹת עָמָל וְיָגוֹן"
      "pittîtanî YHWH wāʾeppāt ḥăzaqtanî wattûkāl hāyîtî liśḥôq kol-hayyôm ... wəhāyâ bəlibbî kəʾēš bōʿeret ʿāṣur bəʿaṣmōtāy ... ʾārûr hayyôm ʾăšer yulladtî bô ... lāmmâ zzeh mēreḥem yāṣāʾtî lirʾôt ʿāmāl wəyāgôn"
      [ lexical "פָּתָה" "pātâ"
          "Piel perfect second masculine singular with first singular suffix (pittîtanî) followed by Niphal wāʾeppāt (v. 7); the root is used elsewhere for enticement or deception (Exodus 22:15; 1 Kings 22:20)."
          ["entice", "deceive", "persuade"],
        lexical "חָזַק" "ḥāzaq"
          "Qal perfect second masculine singular with first singular suffix (ḥăzaqtanî, v. 7), paired with wattûkāl ('you prevailed'); used elsewhere of physical seizing (Deuteronomy 22:25)."
          ["overpower", "seize", "be stronger than"],
        lexical "אָרַר" "ʾārar"
          "Qal passive participle masculine singular (ʾārûr, vv. 14-15), pronouncing a curse on the day of birth and on the messenger who announced it (compare Job 3:3)."
          ["cursed", "under a curse"] ]
      [ mtWitness "Jeremiah 20:7, 9, 14, 18"
          "Moves from accusation against YHWH (v. 7) and the burning fire shut in the prophet's bones (v. 9) to praise in v. 13 and then directly to cursing his birth in vv. 14-18 without a closing resolution."
          "The quoted wording is attested in MT; the precise register of pātâ and ḥāzaq (persuasion versus coercive force) is open to more than one reading.",
        witness "LXX, Jeremiah 20:7-18"
          "Translates pittîtanî directly as ēpatēsas me ('you deceived me, O Lord, and I was deceived'), preserving the blunt verb of deception."
          "Hebrew and Greek agree in preserving the sharp complaint and closing birth-curse." ]
      "Individual prophetic lament and birth-curse"
      "Jeremiah speaks directly to YHWH immediately after the priest Pashhur beat him and put him in the stocks at the temple gate (Jeremiah 20:1-6).",

    hebrewAnchor "SRC.SE4.JER.22.13-17" "Jeremiah" "22:13-17"
      "Woe against unpaid labor; knowing YHWH equated with judging the poor's cause"
      "הוֹי בֹּנֶה בֵיתוֹ בְּלֹא־צֶדֶק וַעֲלִיּוֹתָיו בְּלֹא מִשְׁפָּט בְּרֵעֵהוּ יַעֲבֹד חִנָּם וּפֹעֲלוֹ לֹא יִתֶּן־לוֹ ... דָּן דִּין־עָנִי וְאֶבְיוֹן אָז טוֹב הֲלוֹא־הִיא הַדַּעַת אֹתִי נְאֻם־יְהוָה"
      "hôy bōneh bêtô bəlōʾ-ṣedeq waʿăliyyōtāyw bəlōʾ mišpāṭ bərēʿēhû yaʿăbōd ḥinnām ûpōʿălô lōʾ yitten-lô ... dān dîn-ʿānî wəʾebyôn ʾāz ṭôb hălôʾ-hîʾ haddaʿat ʾōtî nəʾum-YHWH"
      [ lexical "חִנָּם" "ḥinnām"
          "Adverb modifying Qal imperfect yaʿăbōd (v. 13, 'he makes his neighbor serve for nothing'), paired with withholding wages."
          ["for nothing", "unpaid", "without wages"],
        lexical "פֹּעַל" "pōʿal"
          "Masculine singular noun with third singular suffix (pōʿălô, v. 13), object of lōʾ yitten-lô ('he does not give him his pay'; compare Leviticus 19:13 and Deuteronomy 24:14-15)."
          ["wages", "earned pay", "reward of work"],
        lexical "דַּעַת" "daʿat"
          "Feminine singular verbal noun with article taking direct object ʾōtî (haddaʿat ʾōtî, 'the knowing of me,' v. 16), equated by rhetorical question with judging the cause of the poor and needy (dān dîn-ʿānî wəʾebyôn)."
          ["knowledge", "knowing"] ]
      [ mtWitness "Jeremiah 22:13, 16"
          "Contrasts King Jehoiakim's cedar palace built with unpaid work and shed innocent blood (vv. 13-14, 17) with his father Josiah, who ate and drank, practiced justice and righteousness, and judged the cause of the poor and needy (vv. 15-16)."
          "The quoted wording is attested in the Leningrad tradition.",
        witness "4QJer^a and LXX, Jeremiah 22:13-17"
          "Fragmentary 4QJer^a and LXX agree with MT on the unpaid labor indictment and the closing question 'is not this to know me?' (ouk touto estin to gnōnai se me)."
          "Close agreement across Hebrew and Greek witnesses." ]
      "Prophetic woe oracle against a king"
      "Addressed to King Jehoiakim of Judah (609 to 598 BCE), comparing his reign with that of his father Josiah (vv. 15-18).",

    hebrewAnchor "SRC.SE4.JER.23.16-32" "Jeremiah" "23:16-32"
      "Prophets speaking visions of their own heart rather than YHWH's word"
      "אַל־תִּשְׁמְעוּ עַל־דִּבְרֵי הַנְּבִאִים הַנִּבְּאִים לָכֶם מַהְבִּלִים הֵמָּה אֶתְכֶם חֲזוֹן לִבָּם יְדַבֵּרוּ לֹא מִפִּי יְהוָה ... הַנָּבִיא אֲשֶׁר־אִתּוֹ חֲלוֹם יְסַפֵּר חֲלוֹם וַאֲשֶׁר דְּבָרִי אִתּוֹ יְדַבֵּר דְּבָרִי אֱמֶת מַה־לַתֶּבֶן אֶת־הַבָּר ... הֲלוֹא כֹה דְבָרִי כָּאֵשׁ נְאֻם־יְהוָה וּכְפַטִּישׁ יְפֹצֵץ סָלַע"
      "ʾal-tišməʿû ʿal-dibrê hannəbîʾîm hannibbəʾîm lākem mahbilîm hēmmâ ʾetkem ḥăzôn libbām yədabbērû lōʾ mippî YHWH ... hannābîʾ ʾăšer-ʾittô ḥălôm yəsappēr ḥălôm waʾăšer dəbārî ʾittô yədabbēr dəbārî ʾĕmet mah-latteben ʾet-habbār ... hălôʾ kōh dəbārî kāʾēš nəʾum-YHWH ûkəpaṭṭîš yəpōṣēṣ sālaʿ"
      [ lexical "חֲזוֹן לִבָּם" "ḥăzôn libbām"
          "Construct noun phrase (v. 16), object of yədabbērû ('they speak a vision of their own heart'), set in direct contrast to lōʾ mippî YHWH ('not from the mouth of YHWH')."
          ["vision of their own heart", "vision of their own mind"],
        lexical "סוֹד" "sôd"
          "Masculine singular noun (vv. 18, 22) naming YHWH's council; v. 22 links standing in that council to turning the people back from their evil way."
          ["council", "assembly", "deliberation"],
        lexical "תֶּבֶן" "teben"
          "Masculine singular noun paired with bār (grain, v. 28) in the rhetorical question mah-latteben ʾet-habbār ('what has straw in common with grain?')."
          ["straw", "chaff"] ]
      [ mtWitness "Jeremiah 23:16, 28-29"
          "Contrasts prophets who promise 'you shall have peace' (v. 17) and steal words from one another (v. 30) with one who stood in YHWH's council and turns hearers from evil (v. 22), comparing YHWH's word to fire and a rock-breaking hammer (v. 29)."
          "The quoted wording is attested in the Leningrad tradition.",
        witness "LXX, Jeremiah 23:16-32"
          "Follows MT closely on the false dreams, stolen words, and straw-versus-grain contrast, rendering mahbilîm as mataiousin ('they lead you into emptiness')."
          "High agreement across Hebrew and Greek witnesses." ]
      "Prophetic speech concerning rival prophets"
      "YHWH warns the people of Jerusalem not to listen to competing prophets who speak assurances of peace in YHWH's name.",

    hebrewAnchor "SRC.SE4.JER.26.1-19" "Jeremiah" "26:1-19"
      "Trial over the temple sermon and the precedent of Micah of Moresheth"
      "וַאֲנִי הִנְנִי בְיֶדְכֶם עֲשׂוּ־לִי כַּטּוֹב וְכַיָּשָׁר בְּעֵינֵיכֶם אַךְ יָדֹעַ תֵּדְעוּ כִּי אִם־מְמִתִים אַתֶּם אֹתִי כִּי־דָם נָקִי אַתֶּם נֹתְנִים עֲלֵיכֶם ... מִיכָה הַמּוֹרַשְׁתִּי הָיָה נִבָּא בִּימֵי חִזְקִיָּהוּ מֶלֶךְ־יְהוּדָה ... הֶהָמֵת הֱמִתֻהוּ חִזְקִיָּהוּ מֶלֶךְ־יְהוּדָה וְכָל־יְהוּדָה"
      "waʾănî hinənî bəyedkem ʿăśû-lî kaṭṭôb wəkayyāšār bəʿênêkem ʾak yādōaʿ tēdəʿû kî ʾim-məmitîm ʾattem ʾōtî kî-dām nāqî ʾattem nōtənîm ʿălêkem ... mîkâ hammôraštî hāyâ nibbāʾ bîmê ḥizqiyyāhû melek-yəhûdâ ... hehāmēt hĕmituhû ḥizqiyyāhû melek-yəhûdâ wəkol-yəhûdâ"
      [ lexical "דָּם נָקִי" "dām nāqî"
          "Noun and adjective phrase (v. 15), naming the bloodguilt Jeremiah warns the officials and city will bring upon themselves if they put him to death."
          ["innocent blood", "wrongful killing"],
        lexical "מִשְׁפַּט־מָוֶת" "mišpaṭ-māwet"
          "Construct legal phrase (vv. 11, 16) naming the death sentence demanded by priests and prophets and rejected by the officials and all the people."
          ["death sentence", "judgment of death"],
        lexical "נָחַם" "nāḥam"
          "Niphal imperfect with waw (wayyinnāḥem, v. 19), reporting that YHWH relented from the disaster announced by Micah after Hezekiah entreated YHWH."
          ["relent", "withhold announced disaster"] ]
      [ mtWitness "Jeremiah 26:14-15, 18-19"
          "Elders of the land quote Micah 3:12 verbatim by name and cite Hezekiah's restraint as precedent; v. 18 carries Ketiv mykyh alongside Qere mîkâ. Immediately after the acquittal, vv. 20-24 record Jehoiakim killing the prophet Uriah while Ahikam protects Jeremiah."
          "The quoted wording is attested in MT.",
        witness "LXX, Jeremiah 33:1-19"
          "Because LXX places the Oracles Against the Nations earlier in the book, MT Jeremiah 26 appears as LXX Jeremiah 33; LXX closely preserves the trial, Micah quotation, and Hezekiah precedent."
          "Different section placement in LXX with close local wording agreement." ]
      "Prose trial narrative"
      "Set in the temple court at the start of Jehoiakim's reign (609 BCE), where priests and prophets accuse Jeremiah before royal officials, elders of the land, and the gathered people.",

    hebrewAnchor "SRC.SE4.JER.31.29-30" "Jeremiah" "31:29-30"
      "End of the sour-grapes proverb and each dying for his own iniquity"
      "בַּיָּמִים הָהֵם לֹא־יֹאמְרוּ עוֹד אָבוֹת אָכְלוּ בֹסֶר וְשִׁנֵּי בָנִים תִּקְהֶינָה כִּי אִם־אִישׁ בַּעֲוֺנוֹ יָמוּת כָּל־הָאָדָם הָאֹכֵל הַבֹּסֶר תִּקְהֶינָה שִׁנָּיו"
      "bayyāmîm hāhēm lōʾ-yōʾmərû ʿôd ʾābôt ʾākəlû bōser wəšinnê bānîm tiqheynâ kî ʾim-ʾîš baʿăwōnô yāmût kol-hāʾādām hāʾōkēl habbōser tiqheynâ šinnāyw"
      [ lexical "בֹּסֶר" "bōser"
          "Masculine singular noun (MT 31:28-29) naming unripe sour grapes in the quoted saying about fathers eating and children's teeth reacting (compare Ezekiel 18:2)."
          ["sour grapes", "unripe grapes"],
        lexical "קָהָה" "qāhâ"
          "Qal imperfect third feminine plural (tiqheynâ, MT 31:28-29) with šinnê bānîm (children's teeth) and then šinnāyw (his own teeth) as subject."
          ["be blunted", "be set on edge"],
        lexical "עָוֺן" "ʿāwōn"
          "Masculine singular noun with third singular suffix (baʿăwōnô, MT 31:29), governed by bə- in ʾîš baʿăwōnô yāmût ('each shall die for his own iniquity')."
          ["iniquity", "guilt", "wrongdoing"] ]
      [ mtWitness "MT Jeremiah 31:28-29 (English Jeremiah 31:29-30)"
          "English 31:29-30 corresponds to MT 31:28-29 because MT 30:25 is English 31:1. Opens with the future marker bayyāmîm hāhēm ('in those days') immediately before the new-covenant promise of English 31:31-34."
          "The quoted wording is attested in MT and stands beside Exodus 20:5, Exodus 34:7, and Lamentations 5:7.",
        witness "LXX, Jeremiah 38:29-30"
          "Appears at LXX Jeremiah 38:29-30 and agrees closely with MT on ending the proverb and linking each person's teeth to his own eating."
          "Strong wording agreement across MT and LXX." ]
      "Prophetic promise oracle"
      "Spoken to the house of Israel and the house of Judah within the restoration promises of Jeremiah 30 to 31.",

    hebrewAnchor "SRC.SE4.JER.34.8-17" "Jeremiah" "34:8-17"
      "Broken slave-release covenant and release to sword, pestilence, and famine"
      "לִקְרֹא לָהֶם דְּרוֹר לְשַׁלַּח אִישׁ אֶת־עַבְדּוֹ וְאִישׁ אֶת־שִׁפְחָתוֹ הָעִבְרִי וְהָעִבְרִיָּה חָפְשִׁים ... וַתָּשֻׁבוּ וַתְּחַלְּלוּ אֶת־שְׁמִי ... הִנְנִי קֹרֵא לָכֶם דְּרוֹר נְאֻם־יְהוָה אֶל־הַחֶרֶב אֶל־הַדֶּבֶר וְאֶל־הָרָעָב"
      "liqrōʾ lāhem dərôr ləšallaḥ ʾîš ʾet-ʿabdô wəʾîš ʾet-šipḥātô hāʿibrî wəhāʿibriyyâ ḥopšîm ... wattāšubû wattəḥalləlû ʾet-šəmî ... hinənî qōrēʾ lākem dərôr nəʾum-YHWH ʾel-haḥereb ʾel-haddeber wəʾel-hārāʿāb"
      [ lexical "דְּרוֹר" "dərôr"
          "Masculine singular noun (vv. 8, 15, 17), used for proclaiming release in Leviticus 25:10 and turned back upon the covenant-breakers in v. 17 ('a release to the sword, pestilence, and famine')."
          ["release", "emancipation", "liberty"],
        lexical "חָפְשִׁי" "ḥopšî"
          "Masculine plural adjective (ḥopšîm, vv. 9, 10, 11, 16) matching seventh-year release wording in Deuteronomy 15:12."
          ["free", "released", "at liberty"],
        lexical "חָלַל" "ḥālal"
          "Piel imperfect with waw, second masculine plural (wattəḥalləlû ʾet-šəmî, v. 16), describing the taking back of released servants as profaning YHWH's name."
          ["profane", "treat as common", "defile"] ]
      [ mtWitness "Jeremiah 34:8-9, 16-17"
          "Reports King Zedekiah's covenant in Jerusalem to release Hebrew male and female slaves (hāʿibrî wəhāʿibriyyâ, v. 9; citing the seventh-year rule in v. 14), followed by the owners forcing them back into service (vv. 11, 16) and YHWH's pronouncement of release to sword, pestilence, and famine (v. 17)."
          "The quoted wording is attested in MT.",
        witness "LXX, Jeremiah 41:8-17"
          "Appears as LXX Jeremiah 41:8-17, rendering dərôr as aphesin ('release') and retaining the reversal to sword, famine, and death."
          "Close agreement across Hebrew and Greek witnesses." ]
      "Historical prose narrative and covenant-curse oracle"
      "Addressed to King Zedekiah, Jerusalem's officials, and slaveholders during Nebuchadnezzar's siege of Jerusalem (c. 588 BCE).",

    -- =========================================================================
    -- III. Lamentations (4 anchors)
    -- =========================================================================

    hebrewAnchor "SRC.SE4.LAM.1.1-12" "Lamentations" "1:1-12"
      "Solitary Zion without a comforter calling passersby to look at her pain"
      "אֵיכָה יָשְׁבָה בָדָד הָעִיר רַבָּתִי עָם הָיְתָה כְּאַלְמָנָה ... אֵין־לָהּ מְנַחֵם מִכָּל־אֹהֲבֶיהָ ... לוֹא אֲלֵיכֶם כָּל־עֹבְרֵי דֶרֶךְ הַבִּיטוּ וּרְאוּ אִם־יֵשׁ מַכְאוֹב כְּמַכְאֹבִי אֲשֶׁר עוֹלַל לִי אֲשֶׁר הוֹגָה יְהוָה בְּיוֹם חֲרוֹן אַפּוֹ"
      "ʾêkâ yāšəbâ bādād hāʿîr rabbātî ʿām hāyətâ kəʾalmānâ ... ʾên-lāh mənaḥēm mikkol-ʾōhăbêhā ... lôʾ ʾălêkem kol-ʿōbərê derek habbîṭû ûrəʾû ʾim-yēš makʾôb kəmakʾōbî ʾăšer ʿôlal lî ʾăšer hôgâ YHWH bəyôm ḥărôn ʾappô"
      [ lexical "אֵיכָה" "ʾêkâ"
          "Exclamatory interrogative opening the dirge (v. 1) and supplying the Hebrew title of the book."
          ["how!", "alas!"],
        lexical "מְנַחֵם" "mənaḥēm"
          "Piel active participle masculine singular of nāḥam (v. 2, recurring five times in Lamentations 1), negated by ʾên-lāh ('she has no comforter')."
          ["comforter", "consoler"],
        lexical "מַכְאוֹב" "makʾôb"
          "Masculine singular noun (v. 12), governed by the relative clauses ʾăšer ʿôlal lî ('which was dealt to me') and ʾăšer hôgâ YHWH ('which YHWH inflicted')."
          ["pain", "grief", "sorrow"] ]
      [ mtWitness "Lamentations 1:1-2, 12"
          "Follows ayin-pe alphabetic acrostic order (unlike Lamentations 2, 3, and 4); v. 12 begins the lamed strophe with plene lôʾ ('Is it nothing to you?'). Verses 5, 8, and 18 confess Zion's transgressions while v. 12 names YHWH as the inflictor of her pain."
          "The quoted wording is attested in the Leningrad tradition.",
        witness "4QLam (4Q111, DJD XVI) and LXX, Lamentations 1:1-12"
          "4QLam preserves early variants in Lamentations 1:1-18, including alternate wording, first-person shifts, and pe-ayin acrostic order; LXX adds a prose heading attributing the poem to Jeremiah."
          "Qumran and LXX preserve early variations in acrostic order and superscription." ]
      "Alphabetic acrostic city lament (qînâ meter)"
      "A narrator describes ruined Jerusalem (vv. 1-11), and personified Zion addresses passersby in v. 12 after the 586 BCE fall.",

    hebrewAnchor "SRC.SE4.LAM.2.11-22" "Lamentations" "2:11-22"
      "Fainting infants in the streets and calling YHWH to look at pitiless slaughter"
      "כָּלוּ בַדְּמָעוֹת עֵינַי חֳמַרְמְרוּ מֵעַי ... בְּעָטֵף עוֹלֵל וְיוֹנֵק בִּרְחֹבוֹת קִרְיָה ... רְאֵה יְהוָה וְהַבִּיטָה לְמִי עוֹלַלְתָּ כֹּה אִם־תֹּאכַלְנָה נָשִׁים פִּרְיָם עֹלְלֵי טִפֻּחִים ... הָרַגְתָּ בְּיוֹם אַפֶּךָ טָבַחְתָּ לֹא חָמָלְתָּ"
      "kālû baddəmāʿôt ʿênay ḥŏmarmərû mēʿay ... baʿăṭōp ʿôlēl wəyônēq birḥōbôt qiryâ ... rəʾēh YHWH wəhabbîṭâ ləmî ʿôlaltā kōh ʾim-tōʾkalnâ nāšîm piryām ʿōlălê ṭippuḥîm ... hāragtā bəyôm ʾappekā ṭābaḥtā lōʾ ḥāmāltā"
      [ lexical "עוֹלֵל" "ʿôlēl"
          "Masculine singular noun paired with yônēq (nursing infant, v. 11) and plural construct ʿōlălê ṭippuḥîm (children cared for in the arms, v. 20)."
          ["young child", "toddler", "infant"],
        lexical "עָלַל" "ʿālal"
          "Poel perfect second masculine singular (ʿôlaltā, v. 20), governed by ləmî ('Look, YHWH, and see to whom you have dealt thus')."
          ["deal severely with", "treat harshly"],
        lexical "חָמַל" "ḥāmal"
          "Qal perfect second masculine singular negated by lōʾ (lōʾ ḥāmāltā, v. 21), following hāragtā (you killed) and ṭābaḥtā (you slaughtered)."
          ["spare", "have pity", "show compassion"] ]
      [ mtWitness "Lamentations 2:11, 20-21"
          "Uses pe-ayin alphabetic acrostic order (v. 16 pe, v. 17 ayin); v. 20 asks YHWH directly whether women should eat their own young children (compare Deuteronomy 28:53-57) and v. 21 says 'you killed on the day of your anger, you slaughtered, you did not spare.'"
          "The quoted wording is attested in the Leningrad tradition.",
        witness "LXX, Lamentations 2:11-22"
          "Translates v. 21 directly (esphaxas, ouk epheisō, 'you slaughtered, you did not spare'), matching MT's direct address to God."
          "Close agreement between Hebrew and Greek witnesses." ]
      "Alphabetic acrostic protest lament"
      "An eyewitness narrator mourns starving children and urges Zion to cry to God (vv. 11-19); Zion then addresses YHWH directly in vv. 20-22.",

    hebrewAnchor "SRC.SE4.LAM.4.1-13" "Lamentations" "4:1-13"
      "Siege famine compared to Sodom and blood shed by prophets and priests"
      "אֵיכָה יוּעַם זָהָב יִשְׁנֶא הַכֶּתֶם הַטּוֹב ... דָּבַק לְשׁוֹן יוֹנֵק אֶל־חִכּוֹ בַּצָּמָא ... וַיִּגְדַּל עֲוֺן בַּת־עַמִּי מֵחַטַּאת סְדֹם ... מֵחַטֹּאת נְבִיאֶיהָ עֲוֺנוֹת כֹּהֲנֶיהָ הַשֹּׁפְכִים בְּקִרְבָּהּ דַּם צַדִּיקִים"
      "ʾêkâ yûʿam zāhāb yišneʾ hakketem haṭṭôb ... dābaq ləšôn yônēq ʾel-ḥikkô baṣṣāmāʾ ... wayyigdal ʿăwōn bat-ʿammî mēḥaṭṭaʾt sədōm ... mēḥaṭṭōʾt nəbîʾêhā ʿăwōnôt kōhănêhā haššōpəkîm bəqirbāh dam ṣaddîqîm"
      [ lexical "עָוֺן" "ʿāwōn"
          "Masculine singular construct (ʿăwōn bat-ʿammî, v. 6), used in Hebrew for both iniquity and its punishment, here compared with ḥaṭṭaʾt sədōm (the sin/punishment of Sodom)."
          ["iniquity", "punishment", "chastisement"],
        lexical "נָבִיא" "nābîʾ"
          "Masculine plural noun with third feminine singular suffix (nəbîʾêhā, v. 13), paired with kōhănêhā (her priests) after causal min ('because of the sins of her prophets, the iniquities of her priests')."
          ["prophet", "spokesperson"],
        lexical "דַּם צַדִּיקִים" "dam ṣaddîqîm"
          "Construct noun phrase (v. 13), direct object of haššōpəkîm bəqirbāh ('who shed in her midst the blood of the righteous')."
          ["blood of the righteous", "shedding of innocent blood"] ]
      [ mtWitness "Lamentations 4:1, 4, 6, 13"
          "Uses pe-ayin alphabetic acrostic order; v. 6 contrasts Jerusalem's drawn-out famine (vv. 3-10) with Sodom overthrown in a moment, and v. 13 traces the city's fall to prophets and priests shedding righteous blood inside Jerusalem."
          "The quoted wording is attested in the Leningrad tradition.",
        witness "LXX, Lamentations 4:1-13"
          "Translates ʿăwōn in v. 6 as anomia ('lawlessness') and closely renders the accusation against prophets and priests in v. 13."
          "Strong agreement between MT and LXX." ]
      "Alphabetic acrostic siege lament"
      "A speaker within the ruined city laments the suffering of children, nobles, and leaders after the 586 BCE siege of Jerusalem.",

    hebrewAnchor "SRC.SE4.LAM.5.1-22" "Lamentations" "5:1-22"
      "Communal plea, ancestors' iniquity, and the open closing question"
      "זְכֹר יְהוָה מֶה־הָיָה לָנוּ הַבִּיטָה וּרְאֵה אֶת־חֶרְפָּתֵנוּ ... אֲבֹתֵינוּ חָטְאוּ וְאֵינָם וַאֲנַחְנוּ עֲוֺנֹתֵיהֶם סָבָלְנוּ ... אַתָּה יְהוָה לְעוֹלָם תֵּשֵׁב ... הֲשִׁיבֵנוּ יְהוָה אֵלֶיךָ וְנָשׁוּבָה חַדֵּשׁ יָמֵינוּ כְּקֶדֶם כִּי אִם־מָאֹס מְאַסְתָּנוּ קָצַפְתָּ עָלֵינוּ עַד־מְאֹד"
      "zəkōr YHWH meh-hāyâ lānû habbîṭâ ûrəʾēh ʾet-ḥerpātēnû ... ʾăbōtênû ḥāṭəʾû wəʾênām waʾănaḥnû ʿăwōnōtêhem sābālnû ... ʾattâ YHWH ləʿôlām tēšēb ... hăšîbēnû YHWH ʾēlêkā wənāšûbâ ḥaddēš yāmênû kəqedem kî ʾim-māʾōs məʾastānû qāṣaptā ʿālênû ʿad-məʾōd"
      [ lexical "זָכַר" "zākar"
          "Qal imperative masculine singular (zəkōr, v. 1), opening the 22-verse communal petition alongside habbîṭâ (look) and rəʾēh (see)."
          ["remember", "call to mind", "take notice"],
        lexical "שׁוּב" "šûb"
          "Hiphil imperative with first plural suffix (hăšîbēnû, 'bring us back') paired with Qal cohortative Qere wənāšûbâ ('that we may return,' v. 21)."
          ["restore", "turn back", "bring back"],
        lexical "מָאַס" "māʾas"
          "Qal infinitive absolute plus perfect second masculine singular with first plural suffix (māʾōs məʾastānû, v. 22), following the conjunction kî ʾim ('unless' or 'for indeed / or have you utterly rejected us?')."
          ["utterly reject", "spurn", "cast away"] ]
      [ mtWitness "Lamentations 5:1, 7, 19, 21-22"
          "Contains minor Ketiv/Qere notes in v. 1 (hbyṭ / habbîṭâ), v. 7 (missing waws / wəʾênām waʾănaḥnû), and v. 21 (wnšwb / wənāšûbâ); v. 7 states 'our fathers sinned and are no more, and we bear their iniquities.' A Masoretic reading note repeats v. 21 after v. 22 in public recitation."
          "The conjunction kî ʾim in v. 22 permits both a conditional ('unless') and a declarative or interrogative ('for indeed / or have you') rendering.",
        witness "5QLam^a and LXX, Lamentations 5:1-22"
          "5QLam^a preserves fragments of Lamentations 5; LXX translates v. 22 as hoti apōthoumenos apōsō hēmas ('for utterly rejecting, you have rejected us'), closing on the statement of rejection."
          "Early Hebrew and Greek witnesses preserve the closing tension of vv. 21-22." ]
      "Non-acrostic 22-verse communal lament"
      "Survivors in Judah speak in the first-person plural (naming orphans, widows, forced laborers, violated women, and silenced elders) in direct prayer to YHWH.",

    -- =========================================================================
    -- IV. Ezekiel (10 anchors)
    -- =========================================================================

    hebrewAnchor "SRC.SE4.EZEK.1.4-28" "Ezekiel" "1:4-28"
      "Wheeled throne-chariot vision of YHWH's glory by the Kebar canal"
      "וָאֵרֶא וְהִנֵּה רוּחַ סְעָרָה בָּאָה מִן־הַצָּפוֹן עָנָן גָּדוֹל וְאֵשׁ מִתְלַקַּחַת ... וָאֵרֶא הַחַיּוֹת וְהִנֵּה אוֹפַן אֶחָד בָּאָרֶץ ... וְעַל דְּמוּת הַכִּסֵּא דְּמוּת כְּמַרְאֵה אָדָם עָלָיו מִלְמָעְלָה ... הוּא מַרְאֵה דְּמוּת כְּבוֹד־יְהוָה"
      "wāʾēreʾ wəhinnēh rûaḥ səʿārâ bāʾâ min-haṣṣāpôn ʿānān gādôl wəʾēš mitlaqqaḥat ... wāʾēreʾ haḥayyôt wəhinnēh ʾôpan ʾeḥād bāʾāreṣ ... wəʿal dəmût hakkissēʾ dəmût kəmarʾēh ʾādām ʿālāyw milmāʿlâ ... hûʾ marʾēh dəmût kəbôd-YHWH"
      [ lexical "כְּבוֹד־יְהוָה" "kəbôd-YHWH"
          "Construct phrase (v. 28) preceded by two comparison nouns, marʾēh dəmût ('the appearance of the likeness of the glory of YHWH'), seen outside Judah."
          ["glory of YHWH", "radiant presence of YHWH"],
        lexical "דְּמוּת" "dəmût"
          "Feminine singular noun recurring throughout vv. 5-28, notably in dəmût kəmarʾēh ʾādām ('a likeness like the appearance of a human,' v. 26)."
          ["likeness", "resemblance", "form"],
        lexical "אוֹפַן" "ʾôpan"
          "Masculine singular noun (vv. 15-21) naming wheels moving in all four directions beside the four living creatures (ḥayyôt)."
          ["wheel", "chariot wheel"] ]
      [ mtWitness "Ezekiel 1:4, 15, 26, 28"
          "MT preserves irregular masculine and feminine gender agreement on verbs and suffixes referring to the four living creatures (ḥayyôt) and stacks comparison nouns (kə-, dəmût, marʾēh) around the throne figure."
          "The quoted wording is attested in the Leningrad tradition and stands beside Deuteronomy 4:15.",
        witness "LXX and 4QEzek^a, Ezekiel 1:4-28"
          "LXX smooths several rough Hebrew pronoun agreements and condenses repeated clauses while retaining the wheeled throne, humanlike likeness, and rainbow glow; Revelation 4 draws on the imagery."
          "MT preserves the rougher visionary syntax while LXX offers a smoother Greek rendering." ]
      "Inaugural prophetic throne vision"
      "Seen by the priest Ezekiel among Judean exiles beside the Kebar canal in Babylonia (593 BCE).",

    hebrewAnchor "SRC.SE4.EZEK.3.16-21" "Ezekiel" "3:16-21"
      "The watchman's duty to warn and personal accountability"
      "בֶּן־אָדָם צֹפֶה נְתַתִּיךָ לְבֵית יִשְׂרָאֵל וְשָׁמַעְתָּ מִפִּי דָּבָר וְהִזְהַרְתָּ אוֹתָם מִמֶּנִּי ... וְלֹא הִזְהַרְתּוֹ ... הוּא רָשָׁע בַּעֲוֺנוֹ יָמוּת וְדָמוֹ מִיָּדְךָ אֲבַקֵּשׁ וְאַתָּה כִּי־הִזְהַרְתָּ רָשָׁע וְלֹא־שָׁב מֵרִשְׁעוֹ ... הוּא בַּעֲוֺנוֹ יָמוּת וְאַתָּה אֶת־נַפְשְׁךָ הִצַּלְתָּ"
      "ben-ʾādām ṣōpeh nətattîkā ləbêt yiśrāʾēl wəšāmaʿtā mippî dābār wəhizhartā ʾôtām mimmennî ... wəlōʾ hizhartô ... hûʾ rāšāʿ baʿăwōnô yāmût wədāmô miyyādəkā ʾăbaqqēš wəʾattâ kî-hizhartā rāšāʿ wəlōʾ-šāb mērišʿô ... hûʾ baʿăwōnô yāmût wəʾattâ ʾet-napšəkā hiṣṣaltā"
      [ lexical "צֹפֶה" "ṣōpeh"
          "Qal active participle masculine singular of ṣāpâ (v. 17), naming the lookout appointed by YHWH over the house of Israel."
          ["watchman", "sentinel", "lookout"],
        lexical "זָהַר" "zāhar"
          "Hiphil perfect second masculine singular (hizhartā, vv. 17-21), the repeated verb defining the watchman's task of sounding warning."
          ["warn", "admonish", "put on guard"],
        lexical "בָּקַשׁ" "bāqaš"
          "Piel imperfect first common singular (ʾăbaqqēš, vv. 18, 20) governing dāmô miyyādəkā ('I will require his blood from your hand'), contrasted with hiṣṣaltā ('you have delivered your life')."
          ["require an accounting", "seek", "hold accountable for"] ]
      [ mtWitness "Ezekiel 3:17-19"
          "Repeated and expanded in Ezekiel 33:1-9; treats both the wicked person who does not turn and the righteous person who turns aside (v. 20), distinguishing failure to warn from a hearer's refusal to heed."
          "The quoted wording is attested in the Leningrad tradition.",
        witness "LXX, Ezekiel 3:16-21"
          "Matches MT closely (rendering ṣōpeh as skopon and dāmô miyyādəkā as to haima autou ek tēs cheiros sou ekzētēsō); similar phrasing appears in Acts 20:26-27."
          "Close agreement across Hebrew and Greek witnesses." ]
      "Prophetic commissioning charge"
      "YHWH addresses Ezekiel seven days after his inaugural vision, charging him as watchman for the house of Israel.",

    hebrewAnchor "SRC.SE4.EZEK.8.5-18" "Ezekiel" "8:5-18"
      "Hidden temple rites, 'YHWH does not see us,' and violence filling the land"
      "הֲרֹאֶה אַתָּה מָהֵם עֹשִׂים תּוֹעֵבוֹת גְּדֹלוֹת ... אִישׁ בְּחַדְרֵי מַשְׂכִּיתוֹ כִּי אֹמְרִים אֵין יְהוָה רֹאֶה אֹתָנוּ עָזַב יְהוָה אֶת־הָאָרֶץ ... כִּי־מָלְאוּ אֶת־הָאָרֶץ חָמָס"
      "hărōʾeh ʾattâ māhēm ʿōśîm tôʿēbôt gədōlôt ... ʾîš bəḥadrê maśkîtô kî ʾōmərîm ʾên YHWH rōʾeh ʾōtānû ʿāzab YHWH ʾet-hāʾāreṣ ... kî-māləʾû ʾet-hāʾāreṣ ḥāmās"
      [ lexical "תּוֹעֵבָה" "tôʿēbâ"
          "Feminine plural noun (tôʿēbôt gədōlôt, vv. 6, 9, 13, 15, 17), recurring across four scenes shown to Ezekiel inside the Jerusalem temple."
          ["abomination", "detestable practice"],
        lexical "מַשְׂכִּית" "maśkît"
          "Feminine singular noun with third singular suffix (bəḥadrê maśkîtô, v. 12), naming the dark rooms covered with carved images where seventy elders burn incense."
          ["carved imagery", "figured room", "image"],
        lexical "חָמָס" "ḥāmās"
          "Masculine singular noun (v. 17), object of māləʾû ʾet-hāʾāreṣ ('they have filled the land with violence'), paired with the temple rites."
          ["violence", "wrongdoing", "bloodshed"] ]
      [ mtWitness "Ezekiel 8:6, 12, 17"
          "Verse 6 writes the contraction māhēm (= mâ hēm, 'what they'); in v. 17 'putting the branch to their nose' (ʾel-ʾappām) is noted in Masoretic lists among the eighteen scribal corrections (tiqqunê sōpərîm) for ʾappî ('my nose'). Verse 18 closes with YHWH's declaration not to spare or listen."
          "The quoted wording is attested in MT with one traditional scribal note in v. 17.",
        witness "LXX, Ezekiel 8:5-18"
          "Condenses a few repeated introductory lines while retaining the seventy elders' saying ('the Lord does not see us; the Lord has forsaken the earth'), the violence filling the land, and the closing refusal to spare."
          "Close agreement on the core temple scenes and indictment." ]
      "Visionary tour of the temple and judgment oracle"
      "Ezekiel reports this vision while the elders of Judah sit before him in his house in Babylonia (Ezekiel 8:1).",

    hebrewAnchor "SRC.SE4.EZEK.13.1-16" "Ezekiel" "13:1-16"
      "Prophets following their own spirit and daubing a flimsy wall with whitewash"
      "הוֹי עַל־הַנְּבִיאִים הַנְּבָלִים אֲשֶׁר הֹלְכִים אַחַר רוּחָם וּלְבִלְתִּי רָאוּ ... יַעַן וּבְיַעַן הִטְעוּ אֶת־עַמִּי לֵאמֹר שָׁלוֹם וְאֵין שָׁלוֹם וְהוּא בֹּנֶה חַיִץ וְהִנָּם טָחִים אֹתוֹ תָּפֵל ... וְהָרַסְתִּי אֶת־הַקִּיר אֲשֶׁר־טַחְתֶּם תָּפֵל ... וִידַעְתֶּם כִּי־אֲנִי יְהוָה"
      "hôy ʿal-hannəbîʾîm hannəbālîm ʾăšer hōləkîm ʾaḥar rûḥām ûləbiltî rāʾû ... yaʿan ûbəyaʿan hiṭʿû ʾet-ʿammî lēʾmōr šālôm wəʾên šālôm wəhûʾ bōneh ḥayiṣ wəhinnām ṭāḥîm ʾōtô tāpēl ... wəhārastî ʾet-haqqîr ʾăšer-ṭaḥtem tāpēl ... wîdaʿtem kî-ʾănî YHWH"
      [ lexical "תָּפֵל" "tāpēl"
          "Masculine singular noun or adjective (vv. 10, 11, 14, 15) naming thin whitewash or weak plaster applied over an unstable wall."
          ["whitewash", "untempered plaster", "thin coating"],
        lexical "חַיִץ" "ḥayiṣ"
          "Masculine singular noun occurring only here (v. 10), naming a thin partition wall built by the people, contrasted with repairing breaches in the wall (v. 5)."
          ["flimsy wall", "thin partition"],
        lexical "טוּחַ" "ṭûaḥ"
          "Qal active participle plural (ṭāḥîm, v. 10) and perfect second plural (ṭaḥtem, v. 14), describing prophets coating the weak wall before storm winds and hailstones tear it down (vv. 11-14)."
          ["daub", "coat", "plaster over"] ]
      [ mtWitness "Ezekiel 13:3, 10, 14"
          "Accuses prophets who did not go up into the breaches (v. 5) of leading the people astray by saying 'Peace' when there is no peace (v. 10), then pronounces the wall's collapse in a storm until its foundation is exposed (v. 14)."
          "The quoted wording is attested in the Leningrad tradition.",
        witness "LXX, Ezekiel 13:1-16"
          "Renders tāpēl by connecting it to the verb 'fall' (pesountai, 'they will fall') while preserving the indictment of prophets speaking from their own spirit without a vision."
          "MT preserves the plastering figure while LXX reads a form of 'fall.'" ]
      "Prophetic woe oracle"
      "YHWH commands Ezekiel to prophesy against foolish prophets of Israel who speak from their own heart and promise peace to Jerusalem.",

    hebrewAnchor "SRC.SE4.EZEK.16.48-50" "Ezekiel" "16:48-50"
      "Sodom's iniquity described as pride, excess bread, ease, and neglecting the poor"
      "הִנֵּה־זֶה הָיָה עֲוֺן סְדֹם אֲחוֹתֵךְ גָּאוֹן שִׂבְעַת־לֶחֶם וְשַׁלְוַת הַשְׁקֵט הָיָה לָהּ וְלִבְנוֹתֶיהָ וְיַד־עָנִי וְאֶבְיוֹן לֹא הֶחֱזִיקָה וַתִּגְבְּהֶינָה וַתַּעֲשֶׂינָה תוֹעֵבָה לְפָנָי"
      "hinnēh-zeh hāyâ ʿăwōn sədōm ʾăḥôtēk gāʾôn śibʿat-leḥem wəšalwat hašqēṭ hāyâ lāh wəlibnôtêhā wəyad-ʿānî wəʾebyôn lōʾ heḥĕzîqâ wattigbəheynâ wattaʿăśeynâ tôʿēbâ ləpānāy"
      [ lexical "גָּאוֹן" "gāʾôn"
          "Masculine singular noun opening the list of Sodom's iniquity (v. 49), followed by śibʿat-leḥem (fullness of bread) and šalwat hašqēṭ (carefree ease)."
          ["pride", "arrogance", "haughtiness"],
        lexical "עָנִי וְאֶבְיוֹן" "ʿānî wəʾebyôn"
          "Paired singular nouns in construct with yad (v. 49), object of lōʾ heḥĕzîqâ ('she did not strengthen the hand of the poor and needy')."
          ["poor and needy", "afflicted and destitute"],
        lexical "תּוֹעֵבָה" "tôʿēbâ"
          "Feminine singular noun (v. 50), direct object of wattaʿăśeynâ ('they grew haughty and did an abomination before me')."
          ["abomination", "detestable deed"] ]
      [ mtWitness "Ezekiel 16:49-50"
          "Lists Sodom's guilt in vv. 49-50 inside a comparison arguing that Jerusalem's corruptions exceed those of both Samaria and Sodom (vv. 48, 51-52)."
          "The quoted wording is attested in MT; v. 49 lists material neglect while v. 50 adds haughtiness and tôʿēbâ.",
        witness "LXX, Ezekiel 16:48-50"
          "Matches v. 49 closely (hyperēphania, en plēsmonē artōn ... kai cheira ptōchou kai penētos ouk antelambanonto) and renders singular tôʿēbâ in v. 50 as plural anomēmata ('lawless deeds')."
          "Close agreement in v. 49; singular Hebrew tôʿēbâ appears in the plural in LXX." ]
      "Prophetic allegory and comparative indictment"
      "Spoken to personified Jerusalem in the long covenant allegory of Ezekiel 16, comparing Jerusalem with her sisters Samaria and Sodom.",

    hebrewAnchor "SRC.SE4.EZEK.20.25-26" "Ezekiel" "20:25-26"
      "Statutes that were not good and defilement through firstborn offerings"
      "וְגַם־אֲנִי נָתַתִּי לָהֶם חֻקִּים לֹא טוֹבִים וּמִשְׁפָּטִים לֹא יִחְיוּ בָּהֶם וָאֲטַמֵּא אוֹתָם בְּמַתְּנוֹתָם בְּהַעֲבִיר כָּל־פֶּטֶר רָחַם לְמַעַן אֲשִׁמֵּם לְמַעַן אֲשֶׁר יֵדְעוּ אֲשֶׁר אֲנִי יְהוָה"
      "wəgam-ʾănî nātattî lāhem ḥuqqîm lōʾ ṭôbîm ûmišpāṭîm lōʾ yiḥyû bāhem wāʾăṭammēʾ ʾôtām bəmattənôtām bəhaʿăbîr kol-peṭer rāḥam ləmaʿan ʾăšimmēm ləmaʿan ʾăšer yēdəʿû ʾăšer ʾănî YHWH"
      [ lexical "חֻקִּים לֹא טוֹבִים" "ḥuqqîm lōʾ ṭôbîm"
          "Noun phrase directly inverting vv. 11, 13, and 21 ('my statutes and ordinances by which a person shall live,' echoing Leviticus 18:5)."
          ["statutes that were not good", "rules not leading to life"],
        lexical "טָמֵא" "ṭāmēʾ"
          "Piel imperfect with waw, first common singular (wāʾăṭammēʾ, v. 26), taking ʾôtām ('them') as object and bəmattənôtām ('through their gifts') as instrument."
          ["defile", "pronounce impure"],
        lexical "פֶּטֶר רֶחֶם" "peṭer reḥem"
          "Construct legal phrase in pausal form (peṭer rāḥam, v. 26), matching Exodus 13:12 and 22:28-29 and paired here with Hiphil infinitive haʿăbîr (making pass over / offering up)."
          ["firstborn opening the womb", "first issue of the womb"] ]
      [ mtWitness "Ezekiel 20:25-26"
          "Follows Israel's repeated wilderness rebellions (vv. 10-24) with first-person nātattî ('I also gave them') and two purpose clauses: ləmaʿan ʾăšimmēm ('so that I might horrify/desolate them') and ləmaʿan ʾăšer yēdəʿû ('so that they might know that I am YHWH'). Compare Jeremiah 7:31 and 19:5."
          "The Hebrew consonantal text is stable; its wording stands beside Jeremiah 7:31 and Exodus 22:28-29 and is paraphrased in Targum Jonathan.",
        witness "LXX and Targum Jonathan, Ezekiel 20:25-26"
          "LXX translates the first-person verb literally (kai egō edōka autois prostagmata ou kala); Targum Jonathan paraphrases ('I handed them over to follow their own foolish desires and decrees that were not good')."
          "LXX preserves the literal wording while Targum Jonathan paraphrases nātattî as handing them over." ]
      "Prophetic historical review and indictment"
      "YHWH speaks through Ezekiel to elders of Israel who came to inquire of YHWH in 591 BCE (Ezekiel 20:1-3), recounting Israel's rebellions from Egypt onward.",

    hebrewAnchor "SRC.SE4.EZEK.22.6-13.29-31" "Ezekiel" "22:6-13, 29-31"
      "Extortion, interest on loans, and the search for someone to stand in the breach"
      "גֵּר עָשׂוּ בָעֹשֶׁק בְּתוֹכֵךְ יָתוֹם וְאַלְמָנָה הוֹנוּ בָךְ ... שֹׁחַד לָקְחוּ־בָךְ לְמַעַן שְׁפָךְ־דָּם נֶשֶׁךְ וְתַרְבִּית לָקַחַתְּ ... עַם הָאָרֶץ עָשְׁקוּ עֹשֶׁק וְגָזְלוּ גָּזֵל וְעָנִי וְאֶבְיוֹן הוֹנוּ וְאֶת־הַגֵּר עָשְׁקוּ בְּלֹא מִשְׁפָּט וָאֲבַקֵּשׁ מֵהֶם אִישׁ גֹּדֵר גָּדֵר וְעֹמֵד בַּפֶּרֶץ לְפָנַי בְּעַד הָאָרֶץ לְבִלְתִּי שַׁחֲתָהּ וְלֹא מָצָאתִי"
      "gēr ʿāśû bāʿōšeq bətôkēk yātôm wəʾalmānâ hônû bāk ... šōḥad lāqəḥû-bāk ləmaʿan šəpok-dām nešek wətarbît lāqaḥat ... ʿam hāʾāreṣ ʿāšəqû ʿōšeq wəgāzəlû gāzēl wəʿānî wəʾebyôn hônû wəʾet-haggēr ʿāšəqû bəlōʾ mišpāṭ wāʾăbaqqēš mēhem ʾîš gōdēr gādēr wəʿōmēd bappereṣ ləpānay bəʿad hāʾāreṣ ləbiltî šaḥătāh wəlōʾ māṣāʾtî"
      [ lexical "עֹשֶׁק" "ʿōšeq"
          "Masculine singular noun paired with cognate verb ʿāšəqû (vv. 7, 29), naming extortion practiced against resident aliens (gēr), orphans, widows, and the poor."
          ["extortion", "oppression", "wrongful exaction"],
        lexical "נֶשֶׁךְ וְתַרְבִּית" "nešek wətarbît"
          "Paired loan-interest terms matching Leviticus 25:36-37 (v. 12), objects of lāqaḥat ('you have taken')."
          ["interest and increase", "usury"],
        lexical "פֶּרֶץ" "pereṣ"
          "Masculine singular noun in wəʿōmēd bappereṣ ('standing in the breach,' v. 30; compare Psalm 106:23), paired with gōdēr gādēr (building up the wall) and concluded by wəlōʾ māṣāʾtî ('but I found none')."
          ["breach", "gap in a wall"] ]
      [ mtWitness "Ezekiel 22:7, 12, 29-30"
          "Names wrongs across princes (v. 6), priests, officials, and prophets (vv. 25-28), and the people of the land (ʿam hāʾāreṣ, v. 29), echoing statutes from Leviticus 19 and 25, then reports YHWH's unanswered search for one person to stand in the breach (v. 30)."
          "The quoted wording is attested in the Leningrad tradition.",
        witness "LXX, Ezekiel 22:6-13, 29-31"
          "Closely supports MT's list of bribes, interest, mistreatment of resident aliens and orphans, and the unanswered search in v. 30."
          "High agreement across Hebrew and Greek witnesses." ]
      "Prophetic judgment oracle against Jerusalem"
      "Spoken by YHWH through Ezekiel against 'the bloody city' (Ezekiel 22:2), naming its princes, priests, prophets, and landowning citizens.",

    hebrewAnchor "SRC.SE4.EZEK.28.11-19" "Ezekiel" "28:11-19"
      "Lament over the king of Tyre in Eden, the cherub, and violent trade"
      "אַתָּה חוֹתֵם תָּכְנִית מָלֵא חָכְמָה וּכְלִיל יֹפִי בְּעֵדֶן גַּן־אֱלֹהִים הָיִיתָ ... אַתְּ־כְּרוּב מִמְשַׁח הַסּוֹכֵךְ וּנְתַתִּיךָ בְּהַר קֹדֶשׁ אֱלֹהִים הָיִיתָ ... תָּמִים אַתָּה בִּדְרָכֶיךָ מִיּוֹם הִבָּרְאָךְ עַד־נִמְצָא עַוְלָתָה בָּךְ בְּרֹב רְכֻלָּתְךָ מָלוּ תוֹכְךָ חָמָס וַתֶּחֱטָא"
      "ʾattâ ḥôtēm toknît mālēʾ ḥokmâ ûkəlîl yōpî bəʿēden gan-ʾĕlōhîm hāyîtā ... ʾatt-kərûb mimšaḥ hassôkēk ûnətattîkā bəhar qōdeš ʾĕlōhîm hāyîtā ... tāmîm ʾattâ bidrākêkā miyyôm hibbārəʾāk ʿad-nimṣāʾ ʿawlātâ bāk bərōb rəkullātəkā mālû tôkəkā ḥāmās watteḥĕṭāʾ"
      [ lexical "כְּרוּב" "kərûb"
          "Masculine singular noun in v. 14: MT vocalizes the preceding consonants ʾt as masculine pronoun ʾatt ('you were an anointed covering cherub'), whereas LXX reads preposition ʾet ('with the cherub')."
          ["cherub", "winged guardian figure"],
        lexical "תָּמִים" "tāmîm"
          "Masculine singular predicate adjective (v. 15), modified by miyyôm hibbārəʾāk ('from the day you were created') until ʿawlātâ (unrighteousness) was found in him."
          ["blameless", "whole", "unblemished"],
        lexical "רְכֻלָּה" "rəkullâ"
          "Feminine singular noun with second singular suffix (rəkullātəkā, vv. 16, 18), naming Tyre's abundant trade that filled its midst with violence (ḥāmās)."
          ["merchandise", "trade", "commerce"] ]
      [ mtWitness "Ezekiel 28:12-16"
          "Explicitly headed as a lament (qînâ) over the king of Tyre (melek ṣôr, v. 12; compare v. 2, 'you are a human and not a god'); lists nine precious stones in v. 13, uses defective spelling mālû (for mālʾû) in v. 16, and ends with ashes before watching kings (vv. 17-19)."
          "MT vocalization of ʾt in v. 14 differs from the preposition reading preserved in LXX.",
        witness "LXX, Ezekiel 28:11-19"
          "Reads meta tou cheroub ('with the cherub I placed you on the holy mountain') in v. 14, keeping the king distinct from the cherub, and lists twelve stones in v. 13 matching Exodus 28:17-20."
          "MT and LXX present two distinct textual profiles for vv. 13-14." ]
      "Prophetic funerary lament (qînâ) over a foreign king"
      "Addressed to the king of Tyre (c. 587 BCE), using Eden and sanctuary stone imagery to lament Tyre's pride and violent commerce.",

    hebrewAnchor "SRC.SE4.EZEK.33.10-20" "Ezekiel" "33:10-20"
      "Sworn oath of no delight in the wicked's death and concrete restitution"
      "חַי־אָנִי נְאֻם אֲדֹנָי יְהוִה אִם־אֶחְפֹּץ בְּמוֹת הָרָשָׁע כִּי אִם־בְּשׁוּב רָשָׁע מִדַּרְכּוֹ וְחָיָה שׁוּבוּ שׁוּבוּ מִדַּרְכֵיכֶם הָרָעִים וְלָמָּה תָמוּתוּ בֵּית יִשְׂרָאֵל ... חֲבֹל יָשִׁיב רָשָׁע גְּזֵלָה יְשַׁלֵּם בְּחֻקּוֹת הַחַיִּים הָלַךְ לְבִלְתִּי עֲשׂוֹת עָוֶל חָיוֹ יִחְיֶה לֹא יָמוּת"
      "ḥay-ʾānî nəʾum ʾădōnāy YHWH ʾim-ʾeḥpōṣ bəmôt hārāšāʿ kî ʾim-bəšûb rāšāʿ middarkô wəḥāyâ šûbû šûbû middarkêkem hārāʿîm wəlāmmâ tāmûtû bêt yiśrāʾēl ... ḥăbōl yāšîb rāšāʿ gəzēlâ yəšallēm bəḥuqqôt haḥayyîm hālak ləbiltî ʿăśôt ʿāwel ḥāyô yiḥyeh lōʾ yāmût"
      [ lexical "חָפֵץ" "ḥāpēṣ"
          "Qal imperfect first common singular inside the oath clause ḥay-ʾānî ... ʾim-ʾeḥpōṣ ('as I live, I do not delight in the death of the wicked,' v. 11)."
          ["delight in", "take pleasure in", "desire"],
        lexical "שׁוּב" "šûb"
          "Doubled Qal imperative masculine plural (šûbû šûbû, v. 11) and infinitive construct (bəšûb), answering the exiles' despairing question 'how then can we live?' (v. 10)."
          ["turn back", "repent", "change course"],
        lexical "חֲבֹל" "ḥăbōl"
          "Masculine singular noun paired with gəzēlâ (what was robbed, v. 15) as objects of yāšîb (restore) and yəšallēm (repay)."
          ["pledge", "collateral security"] ]
      [ mtWitness "Ezekiel 33:11, 15"
          "Parallels Ezekiel 18:23-32 while answering the exiles' quotation in v. 10 ('our transgressions are upon us, and we waste away in them') and their complaint in vv. 17 and 20 ('the way of the Lord is not just')."
          "The quoted wording is attested in the Leningrad tradition.",
        witness "LXX, Ezekiel 33:10-20"
          "Translates the oath closely (zō egō ... ou boulomai ton thanaton tou asebous) and preserves the exact restitution list in v. 15."
          "Strong agreement across Hebrew and Greek witnesses." ]
      "Prophetic disputation speech"
      "YHWH instructs Ezekiel to answer the house of Israel in exile, who say they are wasting away under past sins and question whether YHWH's way is fair.",

    hebrewAnchor "SRC.SE4.EZEK.47.1-12.22-23" "Ezekiel" "47:1-12, 22-23"
      "Sanctuary river healing the Dead Sea and resident aliens allotted tribal land"
      "וְנִרְפְּאוּ הַמָּיִם ... וְעַל־הַנַּחַל יַעֲלֶה עַל־שְׂפָתוֹ מִזֶּה וּמִזֶּה כָּל־עֵץ־מַאֲכָל ... וְהָיָה פִרְיוֹ לְמַאֲכָל וְעָלֵהוּ לִתְרוּפָה ... תַּפִּלוּ אוֹתָהּ בְּנַחֲלָה לָכֶם וּלְהַגֵּרִים הַגָּרִים בְּתוֹכְכֶם אֲשֶׁר־הוֹלִדוּ בָנִים בְּתוֹכְכֶם וְהָיוּ לָכֶם כְּאֶזְרָח בִּבְנֵי יִשְׂרָאֵל אִתְּכֶם יִפְּלוּ בְנַחֲלָה"
      "wənirpəʾû hammāyim ... wəʿal-hannaḥal yaʿăleh ʿal-śəpātô mizzeh ûmizzeh kol-ʿēṣ-maʾăkāl ... wəhāyâ piryô ləmaʾăkāl wəʿālēhû litrûpâ ... tappilû ʾôtāh bənaḥălâ lākem ûləhaggērîm haggārîm bətôkəkem ʾăšer-hôlidû bānîm bətôkəkem wəhāyû lākem kəʾezrāḥ bibnê yiśrāʾēl ʾittəkem yippəlû bənaḥălâ"
      [ lexical "רָפָא" "rāpāʾ"
          "Niphal perfect third common plural with waw (wənirpəʾû, vv. 8, 9, 11), predicated of the salt waters of the Dead Sea when the temple stream enters them."
          ["be healed", "be made fresh", "be restored"],
        lexical "תְּרוּפָה" "tərûpâ"
          "Feminine singular noun occurring only here (litrûpâ, v. 12), naming the healing use of the riverside trees' leaves (echoed in Revelation 22:2)."
          ["healing", "medicine", "remedy"],
        lexical "גֵּר" "gēr"
          "Masculine plural with uncontracted article (ûləhaggērîm, v. 22), naming resident aliens who have fathered children in Israel and are counted like native-born (kəʾezrāḥ) for tribal land inheritance (naḥălâ)."
          ["resident alien", "sojourner", "resident foreigner"] ]
      [ mtWitness "Ezekiel 47:8, 12, 22"
          "Describes water deepening from the temple threshold into a river (vv. 3-5) that makes the Dead Sea fresh while leaving marshes for salt (v. 11), then assigns land by lot to both Israelite tribes and resident aliens (vv. 22-23; compare Ezekiel 44:9 on sanctuary access)."
          "The quoted wording is attested in the Leningrad tradition.",
        witness "LXX, Ezekiel 47:1-12, 22-23"
          "Preserves both the healing leaves (eis hygieian, v. 12) and equal land lots for resident aliens (tois prosēlytois tois paroikousin en mesō hymōn, v. 22); Revelation 22:1-2 echoes vv. 1-12."
          "Close agreement across Hebrew and Greek witnesses." ]
      "Visionary restoration oracle and land-division statute"
      "Shown to Ezekiel in 573 BCE as part of the temple and land vision for restored Israel (Ezekiel 40 to 48).",

    -- =========================================================================
    -- V. Daniel (8 anchors: 3 Hebrew, 5 Imperial Aramaic)
    -- =========================================================================

    hebrewAnchor "SRC.SE4.DAN.1.8-20" "Daniel" "1:8-20"
      "Refusing the king's rations, ten-day test, and Babylonian learning"
      "וַיָּשֶׂם דָּנִיֵּאל עַל־לִבּוֹ אֲשֶׁר לֹא־יִתְגָּאַל בְּפַתְבַּג הַמֶּלֶךְ וּבְיֵין מִשְׁתָּיו ... נַס־נָא אֶת־עֲבָדֶיךָ יָמִים עֲשָׂרָה וְיִתְּנוּ־לָנוּ מִן־הַזֵּרֹעִים וְנֹאכְלָה וּמַיִם וְנִשְׁתֶּה ... וְהַיְלָדִים הָאֵלֶּה אַרְבַּעְתָּם נָתַן לָהֶם הָאֱלֹהִים מַדָּע וְהַשְׂכֵּל בְּכָל־סֵפֶר וְחָכְמָה"
      "wayyāśem dāniyyēʾl ʿal-libbô ʾăšer lōʾ-yitgāʾal bəpatbag hammelek ûbəyên mištāyw ... nas-nāʾ ʾet-ʿăbādêkā yāmîm ʿăśārâ wəyittənû-lānû min-hazzērōʿîm wənōʾkəlâ ûmayim wəništeh ... wəhayəlādîm hāʾēlleh ʾarbaʿtām nātan lāhem hāʾĕlōhîm maddāʿ wəhaśkēl bəkol-sēper wəḥokmâ"
      [ lexical "גָּאַל" "gāʾal"
          "Hithpael imperfect third masculine singular of gāʾal II (yitgāʾal, v. 8), expressing Daniel's resolve not to defile himself with the king's rations and wine."
          ["defile oneself", "become ritually polluted"],
        lexical "פַּתְבַּג" "patbag"
          "Old Persian loanword (patibāga, vv. 5, 8, 13, 15, 16) naming allotted portions from the royal table."
          ["royal rations", "king's portion", "allotted food"],
        lexical "נָסָה" "nāsâ"
          "Piel imperative singular with particle of entreaty (nas-nāʾ, 'please test,' v. 12), requesting a ten-day trial on vegetables and water."
          ["test", "try", "examine"] ]
      [ mtWitness "Daniel 1:8, 12, 17"
          "Composed in Late Biblical Hebrew; pairs Daniel's refusal of the king's food and wine (v. 8) with the youths receiving Babylonian names (v. 7) and God giving them knowledge and skill in all literature and wisdom (v. 17)."
          "The quoted wording is attested in MT; the reason for avoiding the food and the cause of the ten-day result are left implicit in the narrative.",
        witness "1QDan^a (1Q71), Old Greek, and Theodotion, Daniel 1:8-20"
          "1QDan^a preserves Daniel 1:10-17 agreeing closely with MT; Old Greek and Theodotion both keep the ten-day vegetable-and-water test and the youths' superior appearance and learning."
          "Close agreement across Qumran, Masoretic, and Greek witnesses." ]
      "Hebrew court narrative"
      "Set in Nebuchadnezzar's court in Babylon, narrating how Daniel and three Judean companions negotiate royal rations and court training.",

    aramaicAnchor "SRC.SE4.DAN.2.31-45" "Daniel" "2:31-45"
      "Four-metal statue shattered by a stone cut without hands"
      "חָזֵה הֲוַיְתָ עַד דִּי הִתְגְּזֶרֶת אֶבֶן דִּי־לָא בִידַיִן וּמְחָת לְצַלְמָא עַל־רַגְלוֹהִי דִּי פַרְזְלָא וְחַסְפָּא וְהַדֵּקֶת הִמּוֹן ... וּבְיוֹמֵיהוֹן דִּי מַלְכַיָּא אִנּוּן יְקִים אֱלָהּ שְׁמַיָּא מַלְכוּ דִּי לְעָלְמִין לָא תִתְחַבַּל ... תַּדִּק וְתָסֵף כָּל־אִלֵּין מַלְכְוָתָא וְהִיא תְּקוּם לְעָלְמַיָּא"
      "ḥāzēh hăwaytā ʿad dî hitgəzeret ʾeben dî-lāʾ bîdayin ûməḥāt ləṣalmāʾ ʿal-raglôhî dî parzəlāʾ wəḥaspāʾ wəhaddēqet himmôn ... ûbəyômêhôn dî malkayyāʾ ʾinnûn yəqîm ʾĕlāh šəmayyāʾ malkû dî ləʿālmîn lāʾ titḥabbal ... taddiq wətāsēp kol-ʾillên malkəwātāʾ wəhîʾ təqûm ləʿālmayyāʾ"
      [ lexical "צְלֵם" "ṣəlēm"
          "Biblical Aramaic emphatic singular noun (ṣalmāʾ, vv. 31-35), naming the four-metal statue whose feet of iron and clay are struck by the stone."
          ["statue", "image"],
        lexical "דִּי־לָא בִידַיִן" "dî-lāʾ bîdayin"
          "Aramaic relative and prepositional phrase (vv. 34, 45) modifying the stone cut from the mountain without human hands."
          ["not by hands", "without human hands"],
        lexical "מַלְכוּ" "malkû"
          "Biblical Aramaic feminine singular noun (vv. 37-44), contrasting the four temporary earthly kingdoms with the kingdom set up by the God of heaven (ʾĕlāh šəmayyāʾ) that stands forever."
          ["kingdom", "sovereignty", "reign"] ]
      [ mtWitness "Daniel 2:34, 44 (Biblical Aramaic)"
          "Stands inside Daniel's Aramaic section (Daniel 2:4b-7:28); identifies Babylon alone by name as the head of gold (v. 38) while leaving the second, third, and fourth kingdoms unnamed."
          "The Aramaic text is stable; the historical identities of the second through fourth kingdoms are unstated in the text.",
        witness "4QDan^a (4Q112), Old Greek (Papyrus 967 / Codex 88), and Theodotion, Daniel 2:31-45"
          "4QDan^a preserves fragments matching MT Aramaic; Old Greek and Theodotion agree closely on the four metals and uncut stone, with Old Greek adding short clarifying phrases in v. 44."
          "Strong agreement across Qumran, Masoretic, and Greek witnesses." ]
      "Aramaic dream-interpretation court narrative"
      "Daniel recounts and interprets Nebuchadnezzar's dream before the Babylonian king and his court.",

    aramaicAnchor "SRC.SE4.DAN.3.16-18" "Daniel" "3:16-18"
      "Refusing to worship the golden statue even if not rescued"
      "הֵן אִיתַי אֱלָהַנָא דִּי־אֲנַחְנָא פָלְחִין יָכִל לְשֵׁיזָבוּתַנָא מִן־אַתּוּן נוּרָא יָקִדְתָּא וּמִן־יְדָךְ מַלְכָּא יְשֵׁיזִב וְהֵן לָא יְדִיעַ לֶהֱוֵא־לָךְ מַלְכָּא דִּי לֶאֱלָהָךְ לָא־אִיתַנָא פָלְחִין וּלְצֶלֶם דַּהֲבָא דִּי הֲקֵימְתָּ לָא נִסְגֻּד"
      "hēn ʾîtay ʾĕlāhănāʾ dî-ʾănaḥnāʾ pālāḥîn yākil ləšêzābûtănāʾ min-ʾattûn nûrāʾ yāqidətāʾ ûmin-yədāk malkāʾ yəšêzib wəhēn lāʾ yədîaʿ lehĕwēʾ-lāk malkāʾ dî leʾĕlāhāk lāʾ-ʾîtānāʾ pālāḥîn ûləṣelem dahăbāʾ dî hăqêmtā lāʾ nisgud"
      [ lexical "שֵׁיזִב" "šêzib"
          "Biblical Aramaic Shaphel infinitive with suffix (ləšêzābûtănāʾ) and imperfect (yəšêzib, v. 17), an Akkadian loanword denoting rescue from the furnace and from the king's hand."
          ["deliver", "rescue", "save"],
        lexical "וְהֵן לָא" "wəhēn lāʾ"
          "Short conditional clause ('and if not,' v. 18) introducing the refusal to serve the king's god or bow to the golden image."
          ["and if not", "even if he does not"],
        lexical "פְּלַח" "pəlaḥ"
          "Biblical Aramaic Peal participle masculine plural (pālāḥîn, vv. 17-18), paired with Peal imperfect nisgud ('we will not bow down')."
          ["serve", "worship", "render allegiance"] ]
      [ mtWitness "Daniel 3:17-18 (Biblical Aramaic)"
          "Opening hēn ʾîtay in v. 17 can be parsed conditionally ('If our God whom we serve is able...') or asseveratively ('If it be so, our God whom we serve is able...'); v. 18 has Ketiv lʾlhyk ('your gods') alongside Qere leʾĕlāhāk ('your god') and Ketiv ʾytynʾ alongside Qere ʾîtānāʾ."
          "The refusal in v. 18 stands clearly under either parsing of v. 17.",
        witness "Old Greek and Theodotion, Daniel 3:16-18"
          "Both Greek witnesses preserve 'and if not' (kai ean mē) in v. 18; both also include the Prayer of Azariah and Song of the Three Young Men after v. 23."
          "Close agreement on vv. 16-18 alongside Greek expansions later in the narrative." ]
      "Aramaic court-conflict narrative"
      "Shadrach, Meshach, and Abednego answer King Nebuchadnezzar when ordered to bow to the golden statue on the plain of Dura under threat of the fiery furnace.",

    aramaicAnchor "SRC.SE4.DAN.4.24-34" "Daniel" "4:24-34"
      "Counsel to show mercy to the oppressed, Nebuchadnezzar's humbling, and restoration"
      "לָהֵן מַלְכָּא מִלְכִּי יִשְׁפַּר עֲלָךְ וַחֲטָאָךְ בְּצִדְקָה פְרֻק וַעֲוָיָתָךְ בְּמִחַן עֲנָיִן הֵן תֶּהֱוֵא אַרְכָה לִשְׁלֵוְתָךְ ... הֲלָא דָא הִיא בָּבֶל רַבְּתָא דִּי־אֲנָה בֱנַיְתַהּ לְבֵית מַלְכוּ בִּתְקַף חִסְנִי ... וּלְקְצָת יוֹמַיָּא אֲנָה נְבוּכַדְנֶצַּר עַיְנַי לִשְׁמַיָּא נִטְלֵת וּמַנְדְּעִי עֲלַי יְתוּב וּלְעִלָּיָא בָּרְכֵת"
      "lāhēn malkāʾ milkî yišpar ʿălāk waḥăṭāʾāk bəṣidqâ pəruq waʿăwāyātāk bəmiḥan ʿănāyin hēn tehĕwēʾ ʾarkâ lišlêwətāk ... hălāʾ dāʾ hîʾ bābel rabtāʾ dî-ʾănâ bənaytah ləbêt malkû bitqap ḥisnî ... ûliqsāt yômayyāʾ ʾănâ nəbûkadneṣṣar ʿaynay lišmayyāʾ niṭlēt ûmandəʿî ʿălay yətûb ûləʿillāyāʾ bārəkēt"
      [ lexical "פְּרַק" "pəraq"
          "Biblical Aramaic Peal imperative masculine singular (pəruq, MT 4:24 / Eng 4:27), urging the king to break off or redeem his sins by righteousness (bəṣidqâ)."
          ["break off", "redeem", "put away"],
        lexical "חֲנַן" "ḥănan"
          "Biblical Aramaic Peal infinitive construct (bəmiḥan, MT 4:24 / Eng 4:27) taking ʿănāyin ('the oppressed/poor') as object."
          ["show mercy", "deal graciously with"],
        lexical "עִלַּי" "ʿillay"
          "Biblical Aramaic emphatic adjective (ʿillāyāʾ, MT 4:31 / Eng 4:34), naming the Most High whom Nebuchadnezzar blesses when his reason (mandəʿî) returns."
          ["Most High", "Supreme Sovereign"] ]
      [ mtWitness "MT Aramaic Daniel 4:21-31 (English Daniel 4:24-34)"
          "English Daniel 4:24-34 corresponds to MT Aramaic Daniel 4:21-31 because MT 3:31-33 is English 4:1-3. MT 4:24 (Eng 4:27) has Ketiv wḥṭyk alongside Qere waḥăṭāʾāk. The passage moves from Daniel's counsel to the king's boast over Babylon (MT 4:27), seven periods of madness, and his blessing of the Most High (MT 4:31)."
          "The Aramaic wording is attested in MT; its historical relation to Nabonidus is compared with Qumran and Greek witnesses.",
        witness "Old Greek (Papyrus 967 / Codex 88), Theodotion, and 4QPrNab (4Q242)"
          "Old Greek Daniel 4 differs widely from MT and Theodotion in length, wording, and framing; Qumran's Aramaic Prayer of Nabonidus (4Q242) tells a similar story of Babylon's king Nabonidus afflicted for seven years and healed after turning to the Most High."
          "Old Greek and 4Q242 preserve substantial textual and historical parallels." ]
      "Aramaic royal edict and narrative"
      "Framed as a letter from King Nebuchadnezzar to all peoples, nations, and languages (MT 3:31 / Eng 4:1) recounting Daniel's warning, his humbling, and his restoration.",

    aramaicAnchor "SRC.SE4.DAN.5.22-28" "Daniel" "5:22-28"
      "Belshazzar's profaning of temple vessels and 'Mene, Mene, Tekel, Upharsin'"
      "וְלֵאלָהָא דִּי־נִשְׁמְתָךְ בִּידֵהּ וְכָל־אֹרְחָתָךְ לֵהּ לָא הַדַּרְתָּ ... וּדְנָה כְתָבָא דִּי רְשִׁים מְנֵא מְנֵא תְּקֵל וּפַרְסִין ... תְּקֵל תְּקִילְתָּה בְמֹאזַנְיָא וְהִשְׁתְּכַחַתְּ חַסִּיר"
      "wəlēʾlāhāʾ dî-nišmətāk bîdēh wəkol-ʾorḥātāk lēh lāʾ haddartā ... ûdənâ kətābāʾ dî rəšîm mənēʾ mənēʾ təqēl ûparsîn ... təqēl təqîltâ bəmōʾzanyāʾ wəhištəkaḥat ḥassîr"
      [ lexical "מְנֵא" "mənēʾ"
          "Biblical Aramaic weight noun and passive participle wordplay (vv. 25-26), linking 'mina' with 'numbered' (mənâ, God has numbered the days of your kingdom)."
          ["mina", "numbered", "counted out"],
        lexical "תְּקֵל" "təqēl"
          "Biblical Aramaic weight noun and verb root (vv. 25, 27), linking 'shekel' with Peil passive təqîltâ ('you have been weighed on the scales and found lacking,' ḥassîr)."
          ["shekel", "weighed", "measured on scales"],
        lexical "פְּרַס" "pəras"
          "Plural ûparsîn (v. 25) and singular pərēs (v. 28), playing on 'half-minas,' 'divided' (pərîsat), and 'Persians' (pārās)."
          ["half-mina", "divided", "Persia"] ]
      [ mtWitness "Daniel 5:23, 25, 27 (Biblical Aramaic)"
          "Rebukes Belshazzar for knowing Nebuchadnezzar's humbling yet failing to humble his heart and dishonoring the God 'in whose hand is your breath' (nišmətāk bîdēh, v. 23), then reads and interprets the wall inscription."
          "The Aramaic weight wordplay is clear; Belshazzar's relation to Nebuchadnezzar (v. 22) and the figure 'Darius the Mede' (v. 31) differ from external Babylonian records.",
        witness "4QDan^a (4Q112), Old Greek, and Theodotion, Daniel 5:22-28"
          "4QDan^a preserves parts of Aramaic Daniel 5 matching MT; Old Greek is much shorter, begins with a brief summary, and lists the wall words as manē, phares, thekel, while Theodotion matches MT closely."
          "Old Greek and MT/Theodotion diverge markedly in length and inscription order." ]
      "Aramaic banquet-judgment court narrative"
      "Daniel addresses King Belshazzar at his feast in Babylon after temple vessels from Jerusalem are used to toast images of gold, silver, bronze, iron, wood, and stone.",

    aramaicAnchor "SRC.SE4.DAN.6.10-23" "Daniel" "6:10-23"
      "Open prayer after the royal ban and deliverance from the lions' den"
      "וְדָנִיֵּאל כְּדִי יְדַע דִּי־רְשִׁים כְּתָבָא עַל לְבַיְתֵהּ וְכַוִּין פְּתִיחָן לֵהּ בְּעִלִּיתֵהּ נֶגֶד יְרוּשְׁלֶם וְזִמְנִין תְּלָתָה בְיוֹמָא הוּא בָּרֵךְ עַל־בִּרְכוֹהִי וּמְצַלֵּא וּמוֹדֵא קֳדָם אֱלָהֵהּ כָּל־קֳבֵל דִּי־הֲוָא עָבֵד מִן־קַדְמַת דְּנָה ... אֱלָהִי שְׁלַח מַלְאֲכֵהּ וּסְגַר פֻּם אַרְיָוָתָא וְלָא חַבְּלוּנִי כָּל־קֳבֵל דִּי קֳדָמוֹהִי זָכוּ הִשְׁתְּכַחַת לִי וְאַף קֳדָמָךְ מַלְכָּא חֲבוּלָה לָא עַבְדֵת"
      "wədāniyyēʾl kədî yədaʿ dî-rəšîm kətābāʾ ʿal ləbaytēh wəkawwîn pətîḥān lēh bəʿillîtēh neged yərûšəlem wəzimnîn təlātâ bəyômāʾ hûʾ bārēk ʿal-birkôhî ûməṣallēʾ ûmôdēʾ qŏdām ʾĕlāhēh kol-qŏbēl dî-hăwāʾ ʿābēd min-qadmat dənâ ... ʾĕlāhî šəlaḥ malʾăkēh ûsəgar pum ʾaryāwātāʾ wəlāʾ ḥabbəlûnî kol-qŏbēl dî qŏdāmôhî zākû hištəkaḥat lî wəʾap qŏdāmāk malkāʾ ḥăbûlâ lāʾ ʿabdēt"
      [ lexical "צְלָא" "ṣəlāʾ"
          "Biblical Aramaic Pael participle masculine singular (məṣallēʾ, MT 6:11 / Eng 6:10), paired with Haphel môdēʾ (giving thanks) at open windows toward Jerusalem three times a day."
          ["pray", "offer petition"],
        lexical "זָכוּ" "zākû"
          "Biblical Aramaic feminine singular noun (MT 6:23 / Eng 6:22) naming innocence found before God, followed by ḥăbûlâ lāʾ ʿabdēt ('before you also, O king, I have done no harm')."
          ["innocence", "blamelessness", "uprightness"],
        lexical "דָּת" "dāt"
          "Old Persian loanword (dātā, MT 6:6, 9, 13, 16) naming the signed law of the Medes and Persians forbidding petition to any god or person except the king for thirty days."
          ["decree", "law", "royal edict"] ]
      [ mtWitness "MT Aramaic Daniel 6:11-24 (English Daniel 6:10-23)"
          "English Daniel 6:10-23 corresponds to MT Aramaic Daniel 6:11-24 because MT 6:1 is English 5:31. Immediately afterward, MT 6:25 (Eng 6:24) reports Darius throwing the accusers together with their children and wives into the lions' den."
          "The Aramaic wording is attested in MT; the immediate sequel in MT 6:25 stands alongside Deuteronomy 24:16.",
        witness "Old Greek and Theodotion, Daniel 6:10-23"
          "Both Greek witnesses preserve Daniel's open prayer after the decree is signed and his rescue from the lions; Old Greek differs in several court details while Theodotion closely matches MT."
          "Close agreement on the core prayer and deliverance narrative." ]
      "Aramaic court-conflict narrative"
      "Set under King Darius, narrating Daniel's continued daily prayer toward Jerusalem after the royal ban and his answer to the king from the lions' den.",

    hebrewAnchor "SRC.SE4.DAN.9.3-19" "Daniel" "9:3-19"
      "Corporate confession grounded in God's mercies rather than human righteousness"
      "חָטָאנוּ וְעָוִינוּ וְהִרְשַׁעְנוּ וּמָרָדְנוּ וְסוֹר מִמִּצְוֺתֶךָ וּמִמִּשְׁפָּטֶיךָ ... לְךָ אֲדֹנָי הַצְּדָקָה וְלָנוּ בֹּשֶׁת הַפָּנִים ... כִּי לֹא עַל־צִדְקֹתֵינוּ אֲנַחְנוּ מַפִּילִים תַּחֲנוּנֵינוּ לְפָנֶיךָ כִּי עַל־רַחֲמֶיךָ הָרַבִּים אֲדֹנָי שְׁמָעָה אֲדֹנָי סְלָחָה"
      "ḥāṭāʾnû wəʿāwînû wəhiršaʿnû ûmāradnû wəsôr mimmiṣwōtêkā ûmimmišpāṭêkā ... ləkā ʾădōnāy haṣṣədāqâ wəlānû bōšet happānîm ... kî lōʾ ʿal-ṣidqōtênû ʾănaḥnû mappîlîm taḥănûnênû ləpānêkā kî ʿal-raḥămêkā hārabbîm ʾădōnāy šəmāʿâ ʾădōnāy səlāḥâ"
      [ lexical "צְדָקָה" "ṣədāqâ"
          "Feminine singular noun assigned to God (v. 7, 'to you, Lord, belongs righteousness') and contrasted with plural ṣidqōtênû ('not on account of our righteous deeds,' v. 18)."
          ["righteousness", "rightness"],
        lexical "בֹּשֶׁת הַפָּנִים" "bōšet happānîm"
          "Construct idiom (vv. 7-8) applied to kings, officials, ancestors, and all Israel."
          ["open shame", "shame of face"],
        lexical "רַחֲמִים" "raḥămîm"
          "Masculine plural noun modified by hārabbîm (vv. 9, 18), naming God's abundant mercies as the stated ground of the petition."
          ["mercies", "compassion"] ]
      [ mtWitness "Daniel 9:5, 7, 18-19"
          "Written in Hebrew (Daniel 8-12); Daniel 9 is the only section of the book using the name YHWH (seven times), referring explicitly to Moses's law (vv. 11, 13) and Jeremiah's seventy years (v. 2)."
          "The quoted wording is attested in the Leningrad tradition.",
        witness "4QDan^e (4Q116), Old Greek, and Theodotion, Daniel 9:3-19"
          "4QDan^e preserves fragments exclusively from this prayer; Old Greek and Theodotion both match v. 18's contrast between human righteous deeds and God's mercies."
          "Strong agreement across Qumran, Masoretic, and Greek witnesses." ]
      "Hebrew corporate penitential prayer"
      "Daniel prays in fasting, sackcloth, and ashes after reading Jeremiah's seventy-year scroll (v. 2), confessing in the first-person plural for all Israel.",

    hebrewAnchor "SRC.SE4.DAN.9.24-27" "Daniel" "9:24-27"
      "Seventy sevens, an anointed one cut off, and the desolating abomination"
      "שָׁבֻעִים שִׁבְעִים נֶחְתַּךְ עַל־עַמְּךָ וְעַל־עִיר קָדְשֶׁךָ לְכַלֵּא הַפֶּשַׁע וּלְהָתֵם חַטָּאת וּלְכַפֵּר עָוֺן וּלְהָבִיא צֶדֶק עֹלָמִים ... עַד־מָשִׁיחַ נָגִיד שָׁבֻעִים שִׁבְעָה וְשָׁבֻעִים שִׁשִּׁים וּשְׁנַיִם ... יִכָּרֵת מָשִׁיחַ וְאֵין לוֹ ... וְעַל כְּנַף שִׁקּוּצִים מְשֹׁמֵם"
      "šābuʿîm šibʿîm neḥtak ʿal-ʿamməkā wəʿal-ʿîr qodšekā ləkallēʾ happešaʿ ûləhātēm ḥaṭṭāʾt ûləkappēr ʿāwōn ûləhābîʾ ṣedeq ʿōlāmîm ... ʿad-māšîaḥ nāgîd šābuʿîm šibʿâ wəšābuʿîm šiššîm ûšənayim ... yikkārēt māšîaḥ wəʾên lô ... wəʿal kənap šiqqûṣîm məšōmēm"
      [ lexical "שָׁבוּעַ" "šābûaʿ"
          "Masculine plural noun (šābuʿîm šibʿîm, 'seventy sevens,' vv. 24-27), multiplying Jeremiah's seventy years (v. 2) sevenfold (490, or ten sabbatical cycles of Leviticus 25-26)."
          ["week", "seven", "period of seven"],
        lexical "מָשִׁיחַ נָגִיד" "māšîaḥ nāgîd"
          "Anarthrous noun pair ('an anointed one, a prince,' v. 25), followed in v. 26 by anarthrous māšîaḥ ('an anointed one shall be cut off and have nothing')."
          ["anointed leader", "anointed prince"],
        lexical "שִׁקּוּץ" "šiqqûṣ"
          "Masculine plural noun in ʿal kənap šiqqûṣîm məšōmēm ('upon the wing of abominations one who makes desolate,' v. 27), compared with Daniel 11:31 and echoed in Mark 13:14 and Matthew 24:15."
          ["abomination", "detestable thing"] ]
      [ mtWitness "Daniel 9:24-27"
          "Verse 24 has Ketiv wlḥtm ḥṭʾwt ('to seal up sins') alongside Qere ûləhātēm ḥaṭṭāʾt ('to finish sin'). In v. 25 MT places its major disjunctive accent (athnach) after šābuʿîm šibʿâ (7 sevens), separating 7 sevens from 62 sevens, whereas readings without that break combine 7 and 62 into 69 sevens."
          "The Hebrew syntax and Masoretic accent placement in v. 25 yield different chronological divisions.",
        witness "Old Greek and Theodotion, Daniel 9:24-27"
          "Old Greek paraphrases freely with a divergent numerical sequence (7 and 70 and 62 years), whereas Theodotion tracks MT much more closely and punctuates v. 25 so 7 and 62 can be read together."
          "Old Greek and Theodotion diverge substantially in v. 25." ]
      "Hebrew angelic interpretation speech"
      "The angel Gabriel speaks to Daniel in answer to his prayer over Jeremiah's seventy years, setting out a span of seventy sevens for his people and holy city.",

    hebrewAnchor "SRC.SE4.JER.33.25" "Jeremiah" "33:25"
      "Covenant with day and night and ordinances of heaven and earth"
      "כֹּה אָמַר יְהוָה אִם־לֹא בְרִיתִי יוֹמָם וָלָיְלָה חֻקּוֹת שָׁמַיִם וָאָרֶץ לֹא־שָׂמְתִּי"
      "kōh ʾāmar YHWH ʾim-lōʾ bərītī yōmām wālāylāh ḥuqqōt šāmayim wāʾāreṣ lōʾ-śāmtī"
      [ lexical "חֻקּוֹת" "ḥuqqōt"
          "Feminine plural construct of חֻקָּה (plene spelling חֻקּוֹת) governing šāmayim wāʾāreṣ ('ordinances of heaven and earth') in MT Jeremiah 33:25."
          ["ordinances", "fixed decrees", "statutes"],
        lexical "בְּרִית" "bərīt"
          "Feminine singular noun with first-person suffix (bərītī) linking day and night to the fixed order of heaven and earth."
          ["covenant", "binding commitment", "compact"] ]
      [ mtWitness "Jeremiah 33:25"
          "Attested in WLC / MT as part of the oracle in 33:14-26 linking the stability of day, night, and the ordinances of heaven and earth to God's pledge to Jacob and David."
          "Present in MT; absent from the shorter Old Greek text of Jeremiah.",
        witness "Old Greek (LXX), Jeremiah 33:14-26"
          "Jeremiah 33:14-26 is the longest plus in MT Jeremiah and is absent from the shorter Old Greek edition."
          "Edition-level divergence between MT and shorter Old Greek." ]
      "Prophetic covenant oracle"
      "Spoken to Judah concerning the permanence of YHWH's promises to David and Jacob, grounded by comparison with the appointed order of day, night, heaven, and earth.",

    hebrewAnchor "SRC.SE4.JER.31.35-36" "Jeremiah" "31:35-36"
      "Fixed ordinances of sun, moon, and stars as measure of covenant constancy"
      "כֹּה אָמַר יְהוָה נֹתֵן שֶׁמֶשׁ לְאוֹר יוֹמָם חֻקֹּת יָרֵחַ וְכוֹכָבִים לְאוֹר לָיְלָה … אִם־יָמֻשׁוּ הַחֻקִּים הָאֵלֶּה מִלְּפָנַי נְאֻם־יְהוָה"
      "kōh ʾāmar YHWH nōtēn šemeš ləʾōr yōmām ḥuqqōt yārēaḥ wəkōkābīm ləʾōr lāylāh … ʾim-yāmušū haḥuqqīm hāʾēlleh milləpānay nəʾum-YHWH"
      [ lexical "חֻקֹּת" "ḥuqqōt"
          "Defective feminine plural construct (חֻקֹּת) in v. 35 ('ordinances of moon and stars'), resumed in v. 36 by masculine plural הַחֻקִּים הָאֵלֶּה ('these ordinances')."
          ["ordinances", "appointed regulations", "fixed orders"],
        lexical "מוּשׁ" "mūš"
          "Qal imperfect third masculine plural (יָמֻשׁוּ) in v. 36 expressing the counterfactual departure of these heavenly ordinances from before YHWH."
          ["depart", "cease", "be removed"] ]
      [ mtWitness "Jeremiah 31:35-36"
          "Preserves both the defective feminine plural construct חֻקֹּת (v. 35) and the masculine plural הַחֻקִּים (v. 36) within one oracle."
          "MT places these verses at 31:35-36; LXX places them at Jeremiah 38:35-36.",
        witness "Old Greek (LXX), Jeremiah 38:35-36"
          "Matches the solar, lunar, and stellar ordinance sequence while arranging the two clauses of vv. 35-37 in slightly different order."
          "Stable across MT and LXX with known verse-order variation." ]
      "Prophetic covenant oracle"
      "Addressed to Israel right after the new-covenant promise (31:31-34), comparing Israel's continuance as a people before YHWH to the fixed order of sun, moon, and stars.",

    hebrewAnchor "SRC.SE4.JER.5.22" "Jeremiah" "5:22"
      "Sand set as a perpetual boundary for the sea"
      "אֲשֶׁר־שַׂמְתִּי חוֹל גְּבוּל לַיָּם חָק־עוֹלָם וְלֹא יַעַבְרֶנְהוּ וַיִּתְגָּעֲשׁוּ וְלֹא יוּכָלוּ וְהָמוּ גַלָּיו וְלֹא יַעַבְרֻנְהוּ"
      "ʾăšer-śamtī ḥōl gəbūl layyām ḥoq-ʿōlām wəlōʾ yaʿabrenhū wayyitgāʿăšū wəlōʾ yūkālū wəhāmū gallāw wəlōʾ yaʿabrunhū"
      [ lexical "חָק־עוֹלָם" "ḥoq-ʿōlām"
          "Masculine singular construct joined by maqqef (חָק־עוֹלָם) in Jeremiah 5:22, the lone natural-boundary use of this phrase alongside 32 Pentateuchal cultic uses (22 feminine singular חֻקַּת עוֹלָם and 10 masculine singular חָק־עוֹלָם)."
          ["perpetual boundary", "lasting decree", "enduring limit"],
        lexical "גְּבוּל" "gəbūl"
          "Masculine singular noun ('boundary/border') identifying sand (ḥōl) as the shoreline limit the waves cannot cross."
          ["boundary", "border", "shoreline limit"] ]
      [ mtWitness "Jeremiah 5:22"
          "WLC reads masculine singular חָק־עוֹלָם in apposition to חוֹל גְּבוּל לַיָּם ('sand as a boundary for the sea')."
          "Stable across MT and Old Greek (πρόσταγμα αἰώνιον)." ]
      "Prophetic indictment oracle"
      "YHWH rebukes a stubborn people by contrasting human rebellion with the roaring sea that respects the shoreline boundary placed upon it.",

    hebrewAnchor "SRC.SE4.EZEK.46.14" "Ezekiel" "46:14"
      "Perpetual ordinances for the daily temple grain offering (lexical control)"
      "וּמִנְחָה תַעֲשֶׂה עָלָיו בַּבֹּקֶר בַּבֹּקֶר … מִנְחָה לַיהוָה חֻקּוֹת עוֹלָם תָּמִיד"
      "ūminḥāh taʿăśeh ʿālāw babbōqer babbōqer … minḥāh laYHWH ḥuqqōt ʿōlām tāmīd"
      [ lexical "חֻקּוֹת עוֹלָם" "ḥuqqōt ʿōlām"
          "Plene feminine plural construct followed by עוֹלָם in Ezekiel 46:14, the sole occurrence of plural חֻקּוֹת עוֹלָם in the Hebrew Bible, specifying a cultic grain-offering statute rather than cosmic laws."
          ["perpetual statutes", "standing cultic ordinances"] ]
      [ mtWitness "Ezekiel 46:14"
          "WLC reads plene חֻקּוֹת עוֹלָם in temple liturgy instructions for the morning grain offering; defective חֻקֹּת עוֹלָם does not occur in MT."
          "Stable lexical control in MT and LXX (νόμιμον αἰώνιον)." ]
      "Temple cultic statute"
      "Temple-vision instructions specifying the daily morning grain offering and oil measure as a standing ritual ordinance."
  ]

/-- Candidate readings for all 52 Major Prophets passages, noting contested
wordings, textual variants, and differing contextual readings (`isContested := true`). -/
def se4MajorProphetsReadings : List ReadingOption :=
  [
    -- =========================================================================
    -- I. Isaiah Readings (31 readings across 17 anchors)
    -- =========================================================================

    { readingId := "R.SE4.ISA5.ANTI_MONOPOLY_AND_MORAL_INVERSION"
      sourceId := "SRC.SE4.ISA.5.8-23"
      label := "Joining house to house, reversing good and evil, and taking bribes in court appear together in one series of woes"
      originalBasis := "Six consecutive hôy sayings link adding house to house and field to field (v. 8), calling evil good and good evil (v. 20), and acquitting the guilty for a bribe while stripping the right of the righteous (v. 23)."
      formalParameterTag := "ethics.isa5.land_monopoly_semantic_inversion_bribery"
      isContested := false },

    { readingId := "R.SE4.ISA7.HISTORICAL_AHAZ_CONTEMPORARY_SIGN"
      sourceId := "SRC.SE4.ISA.7.14"
      label := "A known young woman soon bears a son whose early years mark the end of the Aram-Ephraim threat"
      originalBasis := "MT reads definite hāʿalmâ (young woman of marriageable age, distinct from bətûlâ) with adjective hārâ and participle yōledet; vv. 15-16 tie the boy's infancy directly to the abandoning of the two kings Ahaz dreads."
      formalParameterTag := "exegesis.isa7.historical_ahaz_almah_sign"
      isContested := true },
    { readingId := "R.SE4.ISA7.LXX_PARTHENOS_TYPOLOGICAL_MESSIANIC"
      sourceId := "SRC.SE4.ISA.7.14"
      label := "The Greek wording parthenos and the plural address to David's house allow a future virgin-born royal child"
      originalBasis := "LXX translates hāʿalmâ as hē parthenos (the virgin) with the future verb en gastri hexei (shall conceive), while lākem addresses the plural house of David; Matthew 1:23 cites this Greek text alongside the royal child of Isaiah 9:6-7."
      formalParameterTag := "christology.isa7.lxx_parthenos_immanuel_fulfillment"
      isContested := true },

    { readingId := "R.SE4.ISA10.CODIFIED_STATUTORY_INJUSTICE"
      sourceId := "SRC.SE4.ISA.10.1-4"
      label := "Written decrees and official statutes can themselves be condemned as robbery of the poor"
      originalBasis := "The woe targets haḥōqəqîm ḥiqəqê-ʾāwen (those enacting decrees of iniquity) and writers of trouble whose edicts turn the needy from justice and turn widows and orphans into spoil (vv. 1-2)."
      formalParameterTag := "justice.isa10.unjust_decrees_and_legalized_plunder"
      isContested := false },

    { readingId := "R.SE4.ISA13.ANCIENT_WARFARE_ORACLE_DESCRIPTIVE"
      sourceId := "SRC.SE4.ISA.13.9-16"
      label := "The oracle uses standard ancient siege language to announce Babylon's fall to the Medes rather than commending atrocities"
      originalBasis := "Verse 11 states the sentence as punishing the world for evil and halting the pride of the arrogant, and v. 17 names the Medes as the army stirred up against Babylon."
      formalParameterTag := "hermeneutics.isa13.descriptive_siege_judgment_idiom"
      isContested := true },
    { readingId := "R.SE4.ISA13.DIVINE_ATROCITY_MORAL_DIFFICULTY"
      sourceId := "SRC.SE4.ISA.13.9-16"
      label := "Placing the dashing of infants and violation of women under YHWH's cruel day collides with protections for innocent life"
      originalBasis := "Verse 9 calls the coming event yôm-YHWH bāʾ ʾakzārî (the day of YHWH coming, cruel), and v. 16 directly sets the dashing of infants (yəruṭṭəšû) and Ketiv tiššāgalnâ within that day."
      formalParameterTag := "criticism.isa13.wartime_atrocity_theodicy_tension"
      isContested := true },

    { readingId := "R.SE4.ISA14.POLITICAL_TYRANT_TAUNT_MASHAL"
      sourceId := "SRC.SE4.ISA.14.12-15"
      label := "The taunt mocks the mortal king of Babylon using dawn-star imagery to contrast his boasts with an unburied death"
      originalBasis := "Isaiah 14:4 explicitly directs this māšāl against the king of Babylon, v. 16 asks 'Is this the man who made the earth tremble?', and vv. 19-20 describe his unburied corpse."
      formalParameterTag := "exegesis.isa14.babylonian_tyrant_astral_taunt"
      isContested := true },
    { readingId := "R.SE4.ISA14.PATRISTIC_LUCIFER_COSMIC_FALL"
      sourceId := "SRC.SE4.ISA.14.12-15"
      label := "The speech about ascending above the clouds to become like the Most High can be read beyond Babylon as a heavenly rebel's fall"
      originalBasis := "Verse 14 quotes the boast ʾeʿĕleh ʿal-bomŏtê ʿāb ʾeddammeh ləʿelyôn (I will ascend above the clouds and make myself like the Most High); LXX renders hêlēl as heōsphoros and the Vulgate renders it Lucifer, later linked with Luke 10:18."
      formalParameterTag := "theology.isa14.typological_lucifer_cosmic_fall"
      isContested := true },

    { readingId := "R.SE4.ISA19.RADICAL_COVENANT_EXPANSION_ENEMIES"
      sourceId := "SRC.SE4.ISA.19.23-25"
      label := "MT extends Israel's own titles directly to former oppressors Egypt and Assyria alongside Israel"
      originalBasis := "Both MT and 1QIsa^a read bārûk ʿammî miṣrayim ûmaʿăśēh yāday ʾaššûr wənaḥălātî yiśrāʾēl, placing Egypt ('my people'), Assyria ('work of my hands'), and Israel ('my inheritance') in parallel apposition."
      formalParameterTag := "covenant.isa19.former_enemies_blessed_as_peoples"
      isContested := true },
    { readingId := "R.SE4.ISA19.LXX_DIASPORA_AND_ESCHATOLOGICAL_SCOPE"
      sourceId := "SRC.SE4.ISA.19.23-25"
      label := "LXX narrows the blessing to Israelite communities in Egypt and Assyria, and MT sets the reunion in a future day after judgment"
      originalBasis := "LXX renders v. 25 as 'Blessed is my people who are in Egypt and who are in Assyria' (ho laos mou ho en Aigyptō kai ho en Assyriois), while MT introduces vv. 23-25 with bayyôm hahûʾ ('in that day') after the blows of vv. 1-22."
      formalParameterTag := "exegesis.isa19.lxx_diaspora_restriction_and_horizon"
      isContested := true },

    { readingId := "R.SE4.ISA29.ANTI_FORMALISM_AND_CREATURELY_HUMILITY"
      sourceId := "SRC.SE4.ISA.29.13-16"
      label := "Rehearsed human rules cannot replace a faithful heart, and hidden plans cannot be concealed from the Maker"
      originalBasis := "Verse 13 contrasts mouth and lips with a distant heart and a rote human commandment (miṣwat ʾănāšîm məlummādâ), while v. 16 asks whether the potter (hayyōṣēr) should be treated as clay."
      formalParameterTag := "epistemics.isa29.anti_formalism_and_maker_humility"
      isContested := true },
    { readingId := "R.SE4.ISA29.POTTER_METAPHOR_POLITICAL_NOT_FATALISTIC"
      sourceId := "SRC.SE4.ISA.29.13-16"
      label := "The potter-and-clay question rebukes counselors hiding secret plans rather than denying human choice"
      originalBasis := "Verse 15 immediately precedes the image with a woe on those who hide their counsel deep from YHWH and say 'Who sees us?', and v. 16 answers the made thing saying of its maker 'He has no understanding.'"
      formalParameterTag := "hermeneutics.isa29.potter_anti_concealment_not_fatalism"
      isContested := true },

    { readingId := "R.SE4.ISA35.RESTORATIVE_ECOLOGICAL_AND_BODILY_RENEWAL"
      sourceId := "SRC.SE4.ISA.35.1-10"
      label := "Restoration combines a watered desert, healed sight and hearing, and a safe highway back to Zion"
      originalBasis := "Verses 1-10 pair the blossoming wilderness (yəśuśûm midbār wəṣiyyâ), opened eyes and ears (tippāqaḥnâ ʿênê ʿiwrîm), and the Way of Holiness (derek haqqōdeš) on which the ransomed return to Zion."
      formalParameterTag := "eschatology.isa35.holistic_ecological_and_bodily_healing"
      isContested := false },

    { readingId := "R.SE4.ISA40.EXILIC_RETURN_HIGHWAY_CONSOLATION"
      sourceId := "SRC.SE4.ISA.40.1-11"
      label := "Following Masoretic accents, a road is cleared across the desert for YHWH to lead exiles home like a shepherd"
      originalBasis := "MT accents align bammidbār pannû derek YHWH ('in the wilderness clear the way of YHWH') with bāʿărābâ ('in the desert'), leading into v. 11 where YHWH tends his flock and carries lambs in his arms."
      formalParameterTag := "covenant.isa40.exilic_return_and_shepherd_consolation"
      isContested := true },
    { readingId := "R.SE4.ISA40.SECOND_TEMPLE_AND_GOSPEL_HERALD_RECEPTION"
      sourceId := "SRC.SE4.ISA.40.1-11"
      label := "Joining 'in the wilderness' to the crying voice presents a desert herald preparing the way for God's coming"
      originalBasis := "LXX divides v. 3 as phōnē boōntos en tē erēmō ('a voice of one crying in the wilderness'), echoed in Mark 1:3, while Qumran's 1QS 8:14 applies v. 3 to retiring to the wilderness to study Torah."
      formalParameterTag := "reception.isa40.eschatological_wilderness_herald"
      isContested := true },

    { readingId := "R.SE4.ISA43.COVENANT_PRESENCE_THROUGH_ORDEAL"
      sourceId := "SRC.SE4.ISA.43.1-7"
      label := "YHWH promises presence while Israel crosses water and fire rather than exemption from passing through danger"
      originalBasis := "Verse 2 uses temporal clauses kî-taʿăbōr bammayim ʾittəkā-ʾānî ('when you pass through the waters, I will be with you'), grounded in redemption by name (v. 1) and being precious and loved in YHWH's eyes (v. 4)."
      formalParameterTag := "theology.isa43.presence_through_ordeal_not_exemption"
      isContested := true },
    { readingId := "R.SE4.ISA43.IMPERIAL_RANSOM_ETHICAL_TENSION"
      sourceId := "SRC.SE4.ISA.43.1-7"
      label := "Offering Egypt, Cush, and Seba as a ransom price for Israel stands in tension with Isaiah 19:25's blessing on Egypt"
      originalBasis := "Verse 3 states nātattî koprəkā miṣrayim kûš ûsəbāʾ taḥtêkā ('I give Egypt as your ransom, Cush and Seba in exchange for you'), treating other nations as exchange payment for Israel's release."
      formalParameterTag := "criticism.isa43.imperial_ransom_particularism_tension"
      isContested := true },

    { readingId := "R.SE4.ISA.43.10-13.NO_GOD_FORMED_BEFORE_OR_AFTER"
      sourceId := "SRC.SE4.ISA.43.10-13"
      label := "YHWH denies that any god was formed before him or will follow him"
      originalBasis := "In v. 10 ləpānay governs the denial that a god was formed and wəʾaḥăray introduces the second negation. The repeated first-person pronoun in v. 11 identifies YHWH as the sole savior."
      formalParameterTag := "theology.isa43.divine_uniqueness"
      isContested := false },
    { readingId := "R.SE4.ISA.43.10-13.EXILIC_WITNESS_TRIAL_CONTEXT"
      sourceId := "SRC.SE4.ISA.43.10-13"
      label := "Israel testifies to deliverance in a trial scene set against Babylon"
      originalBasis := "The nations bring witnesses in v. 9. In vv. 10-12 YHWH twice calls Israel 'my witnesses' and appeals to what he announced and brought about. The next oracle names Babylon in v. 14."
      formalParameterTag := "exegesis.isa43.exilic_witness_trial"
      isContested := false },

    { readingId := "R.SE4.ISA44.EPISTEMIC_SELF_DECEPTION_IDOLATRY"
      sourceId := "SRC.SE4.ISA.44.9-20"
      label := "Worshiping the leftover half of cooking wood exposes self-deception that fails to question a falsehood in one's hand"
      originalBasis := "Verses 16-17 place baking and roasting beside bowing to the same tree's remainder, and v. 20 concludes that a deceived heart (lēb hûtal) keeps the maker from asking hălôʾ šeqer bîmînî ('Is there not a lie in my right hand?')."
      formalParameterTag := "epistemics.isa44.idolatry_as_cognitive_self_deception"
      isContested := true },
    { readingId := "R.SE4.ISA44.SATIRICAL_POLEMIC_VS_ANE_STATUE_THEOLOGY"
      sourceId := "SRC.SE4.ISA.44.9-20"
      label := "The satire treats the carved wood as bare material rather than describing how Babylonian worshipers understood their rites"
      originalBasis := "Verses 12-20 reduce the statue strictly to cut timber, ironwork, and ash (rōʿeh ʾēper), whereas Babylonian mouth-washing (mīs pî) texts treated consecrated statues as ritual vessels for a god's presence rather than unworked wood."
      formalParameterTag := "history.isa44.satirical_polemic_vs_mesopotamian_cult"
      isContested := true },

    { readingId := "R.SE4.ISA45.UNIVERSAL_PROVIDENCE_NON_ISRAELITE_AGENT"
      sourceId := "SRC.SE4.ISA.45.1-4"
      label := "Calling Cyrus 'his anointed' even though he does not know YHWH shows God can commission a foreign king to free Israel"
      originalBasis := "Verse 1 applies limšîḥô directly to Cyrus (ləkôreš) while v. 4 explicitly adds wəlōʾ yədaʿtānî ('though you do not know me'), stating the commission is for Jacob's sake and so all from east to west may know YHWH (vv. 4-6)."
      formalParameterTag := "providence.isa45.pagan_monarch_as_divine_anointed"
      isContested := true },
    { readingId := "R.SE4.ISA45.EXILIC_DATE_VS_PREDICTIVE_AUTHORSHIP"
      sourceId := "SRC.SE4.ISA.45.1-4"
      label := "Naming Cyrus is read either as an exilic oracle spoken near his rise or as an eighth-century announcement spoken beforehand"
      originalBasis := "Isaiah 45:1 uses the proper name kôreš (Cyrus II, 559 to 530 BCE) within a Babylonian exile setting and royal language resembling the sixth-century Cyrus Cylinder; readers differ on whether the oracle dates to the exile or to eighth-century Isaiah."
      formalParameterTag := "criticism.isa45.cyrus_exilic_vs_predictive_dating"
      isContested := true },

    { readingId := "R.SE4.ISA.45.18-23.CREATOR_MONO_AND_UNIVERSAL_OATH"
      sourceId := "SRC.SE4.ISA.45.18-23"
      label := "The sole Creator pledges universal acknowledgment"
      originalBasis := "YHWH identifies himself as the maker of the inhabited earth in v. 18. The denial of another god in v. 21 grounds the invitation to all the ends of the earth in v. 22 and the oath about every knee and tongue in v. 23."
      formalParameterTag := "theology.isa45.creator_universal_oath"
      isContested := false },
    { readingId := "R.SE4.ISA.45.18-23.PHIL2_LXX_ALLUSION_BRIDGE"
      sourceId := "SRC.SE4.ISA.45.18-23"
      label := "Philippians echoes the Greek oath in its confession of Jesus as Lord"
      originalBasis := "LXX Isaiah 45:23 pairs πᾶν γόνυ with πᾶσα γλῶσσα. Philippians 2:10-11 preserves both phrases, directs the kneeling to the name of Jesus, and makes the tongue confess Jesus Christ as Lord to the glory of God the Father. The echo raises the question of how Jesus shares in YHWH's honor."
      formalParameterTag := "christology.isa45.phil2_oath_allusion"
      isContested := true },

    { readingId := "R.SE4.ISA49.CORPORATE_REMNANT_ISRAEL_SERVANT"
      sourceId := "SRC.SE4.ISA.49.1-6"
      label := "Verse 3 explicitly names the Servant Israel, pointing to Israel or a faithful core sent to restore Jacob and enlighten the nations"
      originalBasis := "MT, 1QIsa^a, and LXX all preserve ʿabdî-ʾāttâ yiśrāʾēl ('You are my servant, Israel') in Isaiah 49:3 before extending the task to be a light of the nations (v. 6)."
      formalParameterTag := "exegesis.isa49.corporate_israel_servant_mission"
      isContested := true },
    { readingId := "R.SE4.ISA49.INDIVIDUAL_REPRESENTATIVE_SERVANT"
      sourceId := "SRC.SE4.ISA.49.1-6"
      label := "Verses 5 and 6 distinguish the Servant from Jacob and Israel, pointing to an individual envoy representing Israel's calling"
      originalBasis := "The Servant is commissioned in vv. 5-6 to bring Jacob back to YHWH and raise up the tribes of Jacob (ləhāqîm ʾet-šibṭê yaʿăqōb) while also becoming a light to the nations (quoted in Acts 13:47)."
      formalParameterTag := "christology.isa49.individual_representative_light_to_nations"
      isContested := true },

    { readingId := "R.SE4.ISA52.MESSIANIC_SUFFERING_PURIFYING_SERVANT"
      sourceId := "SRC.SE4.ISA.52.13-53.2"
      label := "The move from disfigured form to supreme height and priestly sprinkling points to an individual Servant who purifies many nations"
      originalBasis := "Isaiah 52:13 uses the threefold height phrase yārûm wəniśśāʾ wəgābah (echoing Isaiah 6:1) alongside MT mišḥat (disfigured, v. 14) and yazzeh (sprinkle, as in Leviticus 4:6; 16:14) before the stunned 'we' speakers of 53:1-2."
      formalParameterTag := "christology.isa52.exalted_marred_purifying_servant"
      isContested := true },
    { readingId := "R.SE4.ISA52.COLLECTIVE_ISRAEL_STARTLING_KINGS"
      sourceId := "SRC.SE4.ISA.52.13-53.2"
      label := "Reading yazzeh as 'startle' with LXX and noting 1QIsa^a mšḥty fits humbled exilic Israel astonishing foreign kings"
      originalBasis := "LXX translates 52:15a as thaumasontai ethnē polla ('many nations shall marvel'), 1QIsa^a reads mšḥty in 52:14, and earlier songs in Isaiah 41 to 49 repeatedly call Israel YHWH's servant."
      formalParameterTag := "exegesis.isa52.collective_israel_astonishing_nations"
      isContested := true },

    { readingId := "R.SE4.ISA56.CANONICAL_INCLUSION_SUPERSEDING_DEUT23"
      sourceId := "SRC.SE4.ISA.56.1-8"
      label := "Promising temple membership to eunuchs and altar acceptance to foreigners revises the exclusions of Deuteronomy 23:1-8"
      originalBasis := "Verses 3-7 forbid foreigners and eunuchs from calling themselves cut off or a dry tree, promising yād wāšēm (a monument and a name) better than children and naming the temple a house of prayer for all peoples."
      formalParameterTag := "covenant.isa56.inclusion_of_eunuchs_and_foreigners"
      isContested := true },
    { readingId := "R.SE4.ISA56.COVENANT_CONDITIONAL_OBSERVANCE_BOUNDARY"
      sourceId := "SRC.SE4.ISA.56.1-8"
      label := "Welcome into the house of prayer remains explicitly conditioned on keeping Sabbath, justice, and YHWH's covenant"
      originalBasis := "Both the eunuch promise (v. 4) and the foreigner promise (v. 6) state explicit conditions: keeping YHWH's Sabbaths, choosing what pleases him, and holding fast to his covenant (šōmərîm ʾet-šabbətôtay ûmaḥăzîqîm bibərîtî)."
      formalParameterTag := "covenant.isa56.sabbath_and_covenant_conditioned_inclusion"
      isContested := true },

    -- =========================================================================
    -- II. Jeremiah Readings (23 readings across 13 anchors)
    -- =========================================================================

    { readingId := "R.SE4.JER1.PRENATAL_PERSONHOOD_AND_VOCATION"
      sourceId := "SRC.SE4.JER.1.4-10"
      label := "YHWH's knowing and setting Jeremiah apart before birth affirms personal worth in the womb and a calling before birth"
      originalBasis := "Verse 5 joins three first-person verbs addressed directly to Jeremiah before birth: bəṭerem ʾeṣṣorkā babbeṭen yədaʿtîkā ('before I formed you in the womb I knew you') and hiqdaštîkā ('I set you apart')."
      formalParameterTag := "anthropology.jer1.prenatal_knowledge_and_vocation"
      isContested := true },
    { readingId := "R.SE4.JER1.ANCIENT_PROPHETIC_CALL_CONVENTION"
      sourceId := "SRC.SE4.JER.1.4-10"
      label := "The womb-election language serves specifically to validate Jeremiah's prophetic commission against his objection of youth"
      originalBasis := "Verse 5 ends nābîʾ laggôyim nətattîkā ('a prophet to the nations I appointed you'), directly answering Jeremiah's protest kî-naʿar ʾānōkî ('I am only a youth,' v. 6) in the style of ancient royal and prophetic call speeches."
      formalParameterTag := "hermeneutics.jer1.specialized_prophetic_election_idiom"
      isContested := true },

    { readingId := "R.SE4.JER4.MORAL_UNMAKING_OF_CREATION_ORDER"
      sourceId := "SRC.SE4.JER.4.23-26"
      label := "Rebellion reverses ordered creation back toward primordial waste, though YHWH stops short of a complete end"
      originalBasis := "Verse 23 repeats Genesis 1:2's exact pair tōhû wābōhû alongside lost light, empty land, and fleeing birds (vv. 23-26), while v. 27 immediately adds wəkālâ lōʾ ʾeʿĕśeh ('yet I will not make a full end')."
      formalParameterTag := "creation.jer4.moral_unmaking_toward_tohu_wabohu"
      isContested := true },
    { readingId := "R.SE4.JER4.POETIC_HYPERBOLE_HISTORICAL_INVASION"
      sourceId := "SRC.SE4.JER.4.23-26"
      label := "The darkening and emptying of the land depict the coming invasion of sixth-century Judah in heightened poetic imagery"
      originalBasis := "The verses immediately surrounding the vision (Jeremiah 4:19-22, 27-29) describe trumpets, battle cries, Judean towns emptied of residents, and armies advancing from the north."
      formalParameterTag := "hermeneutics.jer4.cosmic_hyperbole_for_local_invasion"
      isContested := true },

    { readingId := "R.SE4.JER6.FALSE_REASSURANCE_INSTITUTIONAL_CAPTURE"
      sourceId := "SRC.SE4.JER.6.13-15"
      label := "Prophets and priests pursuing unjust gain treat a deep communal wound lightly by repeating 'Peace, peace' when there is no peace"
      originalBasis := "Verses 13-14 pair pursuit of unjust gain from least to greatest (bôṣēaʿ bāṣaʿ) and deceit by prophet and priest with healing the people's fracture superficially (ʿal-nəqallâ) through the slogan šālôm šālôm wəʾên šālôm."
      formalParameterTag := "institutions.jer6.financial_capture_and_false_peace"
      isContested := false },

    { readingId := "R.SE4.JER8.CORRUPT_INTERPRETIVE_TRANSMISSION_CRITIQUE"
      sourceId := "SRC.SE4.JER.8.8-9"
      label := "The rebuke targets scribes who twist or misapply YHWH's law into falsehood while affirming YHWH's true word"
      originalBasis := "Verses 8-9 contrast the boast tôrat YHWH ʾittānû ('the law of YHWH is with us') with rejecting dəbar-YHWH ('the word of YHWH'), and LXX avoids making tôrâ the direct object of the false stylus."
      formalParameterTag := "epistemics.jer8.scribal_misuse_versus_true_word"
      isContested := true },
    { readingId := "R.SE4.JER8.TEXTUAL_FALSIFICATION_SCRIBAL_POLEMIC"
      sourceId := "SRC.SE4.JER.8.8-9"
      label := "Saying 'the lying pen of the scribes has made it into a lie' indicts written scribal activity itself as vulnerable to falsification"
      originalBasis := "MT v. 8b reads ʾākēn hinnēh laššeqer ʿāśâ ʿēṭ šeqer sōpərîm directly after tôrat YHWH, allowing the implicit object of ʿāśâ ('made into a lie') to be the written law handled by Judah's scribes."
      formalParameterTag := "criticism.jer8.written_torah_scribal_falsification_risk"
      isContested := true },

    { readingId := "R.SE4.JER9.RELATIONAL_KNOWLEDGE_OVER_STATUS_BOASTING"
      sourceId := "SRC.SE4.JER.9.23-24"
      label := "Boasting in wisdom, strength, or wealth is ruled out in favor of knowing YHWH who practices steadfast love, justice, and righteousness"
      originalBasis := "MT 9:22-23 forbids boasting by the wise, mighty, and rich and defines proper boasting by paired infinitives haśkēl wəyādōaʿ ʾôtî ('understanding and knowing me') as the YHWH who does ḥesed, mišpāṭ, and ṣədāqâ in the earth."
      formalParameterTag := "ethics.jer9.knowing_god_in_hesed_justice_righteousness"
      isContested := false },

    { readingId := "R.SE4.JER12.COVENANT_LITIGATION_HONEST_THEODICY"
      sourceId := "SRC.SE4.JER.12.1-4"
      label := "Jeremiah brings a direct legal question to YHWH about why treacherous people thrive while still addressing YHWH as righteous"
      originalBasis := "Verse 1 begins ṣaddîq ʾattâ YHWH kî ʾārîb ʾēlêkā ('righteous are you, YHWH, when I contend with you') before asking maddûaʿ derek rəšāʿîm ṣālēḥâ ('why does the way of the wicked succeed?')."
      formalParameterTag := "theodicy.jer12.faithful_courtroom_protest_over_injustice"
      isContested := true },
    { readingId := "R.SE4.JER12.UNANSWERED_PROSPERITY_THEODICY_TENSION"
      sourceId := "SRC.SE4.JER.12.1-4"
      label := "YHWH's reply warns of harder trials ahead without explaining why treacherous people flourish while the land mourns"
      originalBasis := "Jeremiah's complaint that the land mourns and animals perish because of the wicked (v. 4) receives no explanation in v. 5, only the question of how he will compete with horses if footmen have tired him."
      formalParameterTag := "criticism.jer12.unanswered_prosperity_of_wicked"
      isContested := true },

    { readingId := "R.SE4.JER18.CONDITIONAL_PROPHECY_RESPONSIVE_RELENTING"
      sourceId := "SRC.SE4.JER.18.1-12"
      label := "The potter reworking clay illustrates conditional prophecy in which both doom and promise depend on a nation's turning"
      originalBasis := "Verses 7-10 set out parallel conditions: if a warned nation turns (wəšāb) from evil, YHWH relents (wəniḥamtî) of the disaster, and if a promised nation does evil, YHWH relents of the good."
      formalParameterTag := "providence.jer18.conditional_prophecy_and_divine_relenting"
      isContested := true },
    { readingId := "R.SE4.JER18.SOVEREIGN_POTTER_FREEDOM_READING"
      sourceId := "SRC.SE4.JER.18.1-12"
      label := "Comparing Israel to clay in the potter's hand highlights YHWH's sovereign freedom to reshape nations as he sees right"
      originalBasis := "Verse 4 notes the potter remade the marred clay 'as seemed good in the potter's eyes,' and v. 6 applies kaḥōmer bəyad hayyôṣēr directly to YHWH's authority over the house of Israel (echoed in Romans 9:20-21)."
      formalParameterTag := "theology.jer18.sovereign_potter_prerogative"
      isContested := true },

    { readingId := "R.SE4.JER20.VOCATIONAL_ANGUISH_WITHIN_TRUST"
      sourceId := "SRC.SE4.JER.20.7-18"
      label := "The burning compulsion to speak and the burst of praise in verse 13 show deep distress voiced within prophetic obedience"
      originalBasis := "Verse 9 describes YHWH's word as a burning fire shut in Jeremiah's bones (kəʾēš bōʿeret ʿāṣur bəʿaṣmōtāy) that he cannot hold in, followed by praise to YHWH as deliverer of the needy in vv. 11-13."
      formalParameterTag := "spirituality.jer20.honest_vocational_anguish"
      isContested := true },
    { readingId := "R.SE4.JER20.COERCIVE_DECEPTION_VIOLENCE_METAPHOR"
      sourceId := "SRC.SE4.JER.20.7-18"
      label := "The verbs of enticing and overpowering accuse YHWH directly and end unresolved in cursing the day of birth"
      originalBasis := "Verse 7 pairs pittîtanî (enticed/deceived, LXX ēpatēsas me; compare Exodus 22:15) with ḥăzaqtanî (overpowered; compare Deuteronomy 22:25), and vv. 14-18 close the poem with ʾārûr hayyôm ('cursed be the day I was born')."
      formalParameterTag := "criticism.jer20.coercive_overpowering_and_birth_curse"
      isContested := true },

    { readingId := "R.SE4.JER22.KNOWING_GOD_DEFINED_BY_JUSTICE_FOR_POOR"
      sourceId := "SRC.SE4.JER.22.13-17"
      label := "Building a house through unpaid labor draws woe, while knowing YHWH is equated with defending the poor and needy"
      originalBasis := "Verse 13 condemns making a neighbor work without pay (yaʿăbōd ḥinnām ûpōʿălô lōʾ yitten-lô), and v. 16 praises Josiah's judging the cause of the poor and needy (dān dîn-ʿānî wəʾebyôn) with the question hălôʾ-hîʾ haddaʿat ʾōtî ('is not this knowing me?')."
      formalParameterTag := "justice.jer22.wage_theft_and_knowing_god_via_poor"
      isContested := false },

    { readingId := "R.SE4.JER23.ETHICAL_TESTING_OF_PROPHETIC_AUTHORITY"
      sourceId := "SRC.SE4.JER.23.16-32"
      label := "True prophetic speech is distinguished from self-invented dreams by whether it turns hearers back from evil"
      originalBasis := "Verse 16 rejects prophets speaking a vision of their own heart (ḥăzôn libbām), v. 22 links standing in YHWH's council (sôd) with turning the people from evil ways, and v. 28 contrasts straw (teben) with grain (bār)."
      formalParameterTag := "epistemics.jer23.ethical_criterion_for_prophecy"
      isContested := true },
    { readingId := "R.SE4.JER23.CIRCULAR_PROPHETIC_VERIFICATION_PROBLEM"
      sourceId := "SRC.SE4.JER.23.16-32"
      label := "Because rival prophets also spoke in YHWH's name before events unfolded, hearers lacked an immediate test to verify who was sent"
      originalBasis := "Verses 25 and 31 show competing Jerusalem prophets using the same formula nəʾum-YHWH ('declares YHWH') and reporting dreams, leaving listeners without an external court to settle the dispute before 586 BCE."
      formalParameterTag := "criticism.jer23.prophetic_discernment_epistemic_problem"
      isContested := true },

    { readingId := "R.SE4.JER26.PRECEDENT_PROTECTION_FOR_PROPHETIC_DISSENT"
      sourceId := "SRC.SE4.JER.26.1-19"
      label := "Elders cite Micah 3:12 and Hezekiah's restraint as precedent that frees a prophet announcing judgment from a death sentence"
      originalBasis := "In vv. 16-19 officials and elders quote Micah of Moresheth's doom oracle against Zion, note that Hezekiah did not kill him and YHWH relented (wayyinnāḥem), and overturn the death sentence (mišpaṭ-māwet)."
      formalParameterTag := "institutions.jer26.legal_precedent_for_dissent_and_relenting"
      isContested := true },
    { readingId := "R.SE4.JER26.FRAGILITY_OF_DISSENT_UNDER_ROYAL_POWER"
      sourceId := "SRC.SE4.JER.26.1-19"
      label := "The immediate sequel about King Jehoiakim killing Uriah shows that Jeremiah's survival rested on powerful protection rather than settled legal safety"
      originalBasis := "Verses 20-24 follow the acquittal by reporting that Jehoiakim had the prophet Uriah brought back from Egypt and executed for speaking 'just like all the words of Jeremiah,' while Ahikam son of Shaphan shielded Jeremiah."
      formalParameterTag := "politics.jer26.fragile_protection_of_prophetic_dissent"
      isContested := true },

    { readingId := "R.SE4.JER31.INDIVIDUAL_MORAL_ACCOUNTABILITY_SHIFT"
      sourceId := "SRC.SE4.JER.31.29-30"
      label := "Ending the sour-grapes proverb assigns lethal guilt to each person's own wrongdoing rather than to ancestors"
      originalBasis := "MT 31:28-29 announces that people will no longer say 'fathers ate sour grapes and children's teeth are set on edge,' stating instead ʾîš baʿăwōnô yāmût ('each person shall die for his own iniquity')."
      formalParameterTag := "ethics.jer31.individual_culpability_over_sour_grapes"
      isContested := true },
    { readingId := "R.SE4.JER31.TENSION_WITH_TRANSGENERATIONAL_CONSEQUENCE"
      sourceId := "SRC.SE4.JER.31.29-30"
      label := "Placing the end of the proverb in future days leaves intact the present generation's experience of ancestral fallout"
      originalBasis := "MT 31:28 begins with the future horizon bayyāmîm hāhēm ('in those days'), standing alongside Exodus 34:7's visitation across generations and Lamentations 5:7's lament that survivors bear their ancestors' iniquities."
      formalParameterTag := "criticism.jer31.corporate_versus_individual_retribution_tension"
      isContested := true },

    { readingId := "R.SE4.JER34.COVENANT_EMANCIPATION_ENFORCEMENT"
      sourceId := "SRC.SE4.JER.34.8-17"
      label := "Forcing released servants back into bondage breaks a solemn temple oath and profanes YHWH's name"
      originalBasis := "Verses 15-17 equate reversing the proclaimed release (dərôr) with profaning YHWH's name (wattəḥalləlû ʾet-šəmî) and answer it with an ironic release to sword, pestilence, and famine."
      formalParameterTag := "justice.jer34.broken_emancipation_covenant_judgment"
      isContested := true },
    { readingId := "R.SE4.JER34.ETHNIC_SCOPE_LIMIT_OF_HEBREW_RELEASE"
      sourceId := "SRC.SE4.JER.34.8-17"
      label := "The cited release covenant applies specifically to Hebrew men and women rather than abolishing foreign slavery"
      originalBasis := "Verses 9 and 14 specify the seventh-year rule for hāʿibrî wəhāʿibriyyâ ('the Hebrew man and Hebrew woman') so that no one should keep a fellow Judean kinsperson (bîhûdî ʾāḥîhû) in bondage."
      formalParameterTag := "criticism.jer34.ethnic_limit_on_debt_servant_release"
      isContested := true },

    -- =========================================================================
    -- III. Lamentations Readings (8 readings across 4 anchors)
    -- =========================================================================

    { readingId := "R.SE4.LAM1.WITNESSING_TRAUMA_AND_CONFESSED_GRIEF"
      sourceId := "SRC.SE4.LAM.1.1-12"
      label := "Zion calls passersby to witness her uncomforted grief even while acknowledging her own transgressions"
      originalBasis := "Verse 2 repeats that she has no comforter (ʾên-lāh mənaḥēm) and v. 12 summons passersby to look upon her pain (habbîṭû ûrəʾû ʾim-yēš makʾôb kəmakʾōbî), while vv. 5 and 18 confess Zion's rebellion."
      formalParameterTag := "lament.lam1.witnessing_uncomforted_trauma"
      isContested := true },
    { readingId := "R.SE4.LAM1.DIVINE_AFFLICTION_INFLICTOR_TENSION"
      sourceId := "SRC.SE4.LAM.1.1-12"
      label := "Naming YHWH directly as the one who inflicted Zion's pain sharpens the contrast between divine anger and the absence of comfort"
      originalBasis := "Verse 12 concludes with the relative clause ʾăšer hôgâ YHWH bəyôm ḥărôn ʾappô ('which YHWH inflicted on the day of his fierce anger'), placing the grief directly at YHWH's hand."
      formalParameterTag := "criticism.lam1.divine_inflictor_theodicy_tension"
      isContested := true },

    { readingId := "R.SE4.LAM2.CANONICAL_PROTEST_FOR_INNOCENT_CHILDREN"
      sourceId := "SRC.SE4.LAM.2.11-22"
      label := "The lament compels YHWH to look directly at starving infants and mothers in the streets without smoothing over the suffering"
      originalBasis := "Verse 11 mourns young children and nursing infants fainting in the city squares (baʿăṭōp ʿôlēl wəyônēq birḥōbôt qiryâ), and v. 20 commands rəʾēh YHWH wəhabbîṭâ ləmî ʿôlaltā kōh ('Look, YHWH, and see to whom you have done this')."
      formalParameterTag := "theodicy.lam2.canonical_protest_over_suffering_children"
      isContested := true },
    { readingId := "R.SE4.LAM2.SOVEREIGN_WRATH_ATTRIBUTED_WITHOUT_PITY"
      sourceId := "SRC.SE4.LAM.2.11-22"
      label := "The poet charges YHWH directly with slaughtering young and old without pity, exposing stark tension with infant innocence"
      originalBasis := "Verse 21 addresses YHWH in the second person: hāragtā bəyôm ʾappekā ṭābaḥtā lōʾ ḥāmāltā ('you killed on the day of your anger, you slaughtered, you did not spare'; LXX esphaxas, ouk epheisō)."
      formalParameterTag := "criticism.lam2.pitiless_slaughter_attributed_to_god"
      isContested := true },

    { readingId := "R.SE4.LAM4.CLERICAL_BLOODGUILT_ROOT_OF_COLLAPSE"
      sourceId := "SRC.SE4.LAM.4.1-13"
      label := "The dirge attributes Jerusalem's fall internally to prophets and priests who shed the blood of the righteous within the city"
      originalBasis := "Verse 13 assigns the cause with causal min: mēḥaṭṭōʾt nəbîʾêhā ʿăwōnôt kōhănêhā haššōpəkîm bəqirbāh dam ṣaddîqîm ('because of the sins of her prophets and the iniquities of her priests who shed in her midst the blood of the righteous')."
      formalParameterTag := "institutions.lam4.clerical_bloodguilt_and_collapse"
      isContested := true },
    { readingId := "R.SE4.LAM4.PROLONGED_FAMINE_WORSE_THAN_SODOM"
      sourceId := "SRC.SE4.LAM.4.1-13"
      label := "Judging Jerusalem's slow starvation of nursing infants worse than Sodom's sudden fall stresses the severity of drawn-out siege suffering"
      originalBasis := "Verse 4 depicts a nursing infant's tongue sticking to its palate from thirst (dābaq ləšôn yônēq ʾel-ḥikkô baṣṣāmāʾ), and v. 6 declares Jerusalem's punishment greater than Sodom's, which was overthrown in a moment."
      formalParameterTag := "criticism.lam4.prolonged_siege_suffering_disproportion"
      isContested := true },

    { readingId := "R.SE4.LAM5.OPEN_ENDED_CONDITIONAL_HOPE_PRAYER"
      sourceId := "SRC.SE4.LAM.5.1-22"
      label := "Reading kî ʾim as 'unless' leaves the closing prayer open to restoration grounded in YHWH's enduring throne"
      originalBasis := "Verse 19 affirms ʾattâ YHWH ləʿôlām tēšēb ('you, YHWH, reign forever') and v. 21 petitions hăšîbēnû YHWH ʾēlêkā wənāšûbâ ('bring us back, YHWH, to yourself, that we may return'), making v. 22 a conditional clause ('unless you have utterly rejected us')."
      formalParameterTag := "lament.lam5.open_conditional_restoration_plea"
      isContested := true },
    { readingId := "R.SE4.LAM5.UNRESOLVED_REJECTION_LITURGICAL_DISSONANCE"
      sourceId := "SRC.SE4.LAM.5.1-22"
      label := "Reading kî ʾim as 'for indeed' or 'or have you' ends the book on unanswered rejection, which the Masoretic reading custom offsets by repeating verse 21"
      originalBasis := "MT closes with kî ʾim-māʾōs məʾastānû and LXX renders it hoti apōthoumenos apōsō hēmas ('for utterly rejecting, you have rejected us'); Masoretic public-reading notes repeat v. 21 after v. 22."
      formalParameterTag := "criticism.lam5.unresolved_canonical_ending_dissonance"
      isContested := true },

    -- =========================================================================
    -- IV. Ezekiel Readings (18 readings across 10 anchors)
    -- =========================================================================

    { readingId := "R.SE4.EZEK1.MOBILE_TRANSCENDENT_PRESENCE_IN_EXILE"
      sourceId := "SRC.SE4.EZEK.1.4-28"
      label := "The wheeled throne appearing beside the Kebar canal shows YHWH's glory is not confined to Jerusalem, while layered comparison nouns guard against literal depiction"
      originalBasis := "Ezekiel sees the four-way wheels (ʾôpan) in Babylonia (v. 15) and hedges the closing summary with two nouns of resemblance: marʾēh dəmût kəbôd-YHWH ('the appearance of the likeness of the glory of YHWH,' v. 28)."
      formalParameterTag := "theology.ezek1.mobile_transcendent_glory_in_exile"
      isContested := true },
    { readingId := "R.SE4.EZEK1.ANTHROPOMORPHIC_THEOPHANY_TENSION"
      sourceId := "SRC.SE4.EZEK.1.4-28"
      label := "Seeing a luminous likeness like a human form on the throne stands in tension with Deuteronomy 4:15's denial that Israel saw any form"
      originalBasis := "Verse 26 describes dəmût kəmarʾēh ʾādām ('a likeness as the appearance of a human') above the throne, contrasting with Deuteronomy 4:15's emphasis that Israel saw no visible form (təmûnâ) at Horeb."
      formalParameterTag := "hermeneutics.ezek1.anthropomorphic_throne_versus_aniconism"
      isContested := true },

    { readingId := "R.SE4.EZEK3.WATCHMAN_NON_COMPLICITY_AND_BOUNDED_DUTY"
      sourceId := "SRC.SE4.EZEK.3.16-21"
      label := "Silence makes the watchman answerable for another's blood, while delivering the warning frees the watchman even if the hearer refuses to turn"
      originalBasis := "Verses 17-19 contrast failure to warn, where YHWH says dāmô miyyādəkā ʾăbaqqēš ('I will require his blood from your hand'), with faithful warning, where YHWH says ʾet-napšəkā hiṣṣaltā ('you have delivered your life')."
      formalParameterTag := "ethics.ezek3.watchman_duty_and_bounded_responsibility"
      isContested := false },

    { readingId := "R.SE4.EZEK8.INSTITUTIONAL_DUPLICITY_AND_SOCIAL_VIOLENCE"
      sourceId := "SRC.SE4.EZEK.8.5-18"
      label := "Hidden image-rites justified by saying 'YHWH does not see us' stand alongside filling the land with violence"
      originalBasis := "Verse 12 quotes seventy elders in dark chambers saying ʾên YHWH rōʾeh ʾōtānû ('YHWH does not see us'), and v. 17 joins those temple abominations to kî-māləʾû ʾet-hāʾāreṣ ḥāmās ('for they have filled the land with violence')."
      formalParameterTag := "institutions.ezek8.hidden_duplicity_and_social_violence"
      isContested := true },
    { readingId := "R.SE4.EZEK8.VISIONARY_POLEMIC_AND_UNSPARING_WRATH"
      sourceId := "SRC.SE4.EZEK.8.5-18"
      label := "Whether the visionary tour reports simultaneous literal rites or a composite indictment, verse 18 vows judgment without pity or listening"
      originalBasis := "Ezekiel is brought from Babylonia in visions of God (Ezekiel 8:3) through four graded scenes that culminate in v. 18's vow lōʾ-tāḥôs ʿênî wəlōʾ ʾeḥmōl ... wəlōʾ ʾešmaʿ ʾôtām ('my eye will not spare, I will not pity, and I will not hear them')."
      formalParameterTag := "criticism.ezek8.composite_polemic_and_severe_wrath"
      isContested := true },

    { readingId := "R.SE4.EZEK13.COSMETIC_WHITEWASH_OF_STRUCTURAL_FAILURE"
      sourceId := "SRC.SE4.EZEK.13.1-16"
      label := "Prophets who cry 'peace' when there is no peace are compared to plasterers coating a flimsy wall with whitewash instead of repairing breaches"
      originalBasis := "Verse 5 faults prophets for not entering the breaches, and vv. 10-14 depict the people building a flimsy partition (ḥayiṣ) while prophets daub it with whitewash (ṭāḥîm ʾōtô tāpēl) that storm rain and hail tear down."
      formalParameterTag := "institutions.ezek13.whitewashing_structural_collapse"
      isContested := false },

    { readingId := "R.SE4.EZEK16.SOCIOECONOMIC_ARROGANCE_IN_SODOM"
      sourceId := "SRC.SE4.EZEK.16.48-50"
      label := "Ezekiel explicitly identifies Sodom's iniquity as pride, excess bread, carefree ease, and refusing to uphold the poor and needy"
      originalBasis := "Verse 49 lists Sodom's guilt directly: gāʾôn śibʿat-leḥem wəšalwat hašqēṭ ('pride, fullness of bread, and carefree ease') joined with wəyad-ʿānî wəʾebyôn lōʾ heḥĕzîqâ ('and she did not strengthen the hand of the poor and needy')."
      formalParameterTag := "justice.ezek16.sodom_arrogance_and_neglect_of_poor"
      isContested := true },
    { readingId := "R.SE4.EZEK16.COMPOSITE_SIN_INCLUDING_TOEVAH"
      sourceId := "SRC.SE4.EZEK.16.48-50"
      label := "Verse 50 adds haughtiness and committing an abomination before YHWH, linking material neglect with other offenses in Genesis 19"
      originalBasis := "Verse 50 follows v. 49 with wattigbəheynâ wattaʿăśeynâ tôʿēbâ ləpānāy ('they grew haughty and did an abomination before me'; LXX plural anomēmata), leaving room to include the assault of Genesis 19 alongside v. 49."
      formalParameterTag := "exegesis.ezek16.composite_social_and_toevah_indictment"
      isContested := true },

    { readingId := "R.SE4.EZEK20.JUDICIAL_HANDING_OVER_TO_IDOLATRY"
      sourceId := "SRC.SE4.EZEK.20.25-26"
      label := "Following Targum Jonathan and the sequence of rebellion in verses 11 to 24, YHWH's giving 'statutes not good' can be read as handing rebels over to destructive practices"
      originalBasis := "Verses 11-24 recount Israel's repeated rejection of YHWH's life-giving statutes, and Targum Jonathan paraphrases v. 25's nātattî as handing them over to their own foolish desires and bad decrees (compare Romans 1:24)."
      formalParameterTag := "theology.ezek20.judicial_handing_over_to_bad_statutes"
      isContested := true },
    { readingId := "R.SE4.EZEK20.LITERAL_PUNITIVE_FIRSTBORN_LAW_CRUX"
      sourceId := "SRC.SE4.EZEK.20.25-26"
      label := "Read literally in MT and LXX, Ezekiel says YHWH himself gave bad statutes tied to firstborn offerings, colliding sharply with Jeremiah 7:31"
      originalBasis := "Both MT (wəgam-ʾănî nātattî lāhem ḥuqqîm lōʾ ṭôbîm) and LXX (kai egō edōka autois prostagmata ou kala) use a direct first-person verb linked to bəhaʿăbîr kol-peṭer rāḥam (compare Exodus 22:28-29), contrasting directly with Jeremiah 7:31 and 19:5."
      formalParameterTag := "criticism.ezek20.punitive_bad_statutes_canonical_collision"
      isContested := true },
    { readingId := "R.SE4.EZEK20.SHOCK_PEDAGOGY_TOWARD_KNOWLEDGE"
      sourceId := "SRC.SE4.EZEK.20.25-26"
      label := "The double purpose clause frames the harsh wording as severe shock intended to bring Israel to know YHWH"
      originalBasis := "Verse 26 explicitly attaches two purpose clauses introduced by ləmaʿan: ləmaʿan ʾăšimmēm ('so that I might horrify/devastate them') and ləmaʿan ʾăšer yēdəʿû ʾăšer ʾănî YHWH ('so that they might know that I am YHWH')."
      formalParameterTag := "hermeneutics.ezek20.shock_irony_leading_to_knowledge"
      isContested := true },

    { readingId := "R.SE4.EZEK22.SYSTEMIC_EXTORTION_AND_INTERCESSORY_VACUUM"
      sourceId := "SRC.SE4.EZEK.22.6-13.29-31"
      label := "Every social group in Jerusalem is accused of extortion, bribes, and interest against the vulnerable, while YHWH finds no one to stand in the breach"
      originalBasis := "Verses 6-13 and 29 indict princes, priests, prophets, and landowners for oppressing the resident alien, orphan, widow, and poor (ʿāšəqû ʿōšeq ... bəlōʾ mišpāṭ), and v. 30 reports YHWH sought someone standing in the breach (ʿōmēd bappereṣ) and found none."
      formalParameterTag := "justice.ezek22.systemic_extortion_and_missing_intercessor"
      isContested := false },

    { readingId := "R.SE4.EZEK28.KING_OF_TYRE_EDENIC_HUBRIS_DIRGE"
      sourceId := "SRC.SE4.EZEK.28.11-19"
      label := "Addressed explicitly to the mortal king of Tyre, the lament uses Eden and sanctuary stone imagery to mourn pride fueled by violent trade"
      originalBasis := "Verse 12 addresses the king of Tyre (called a mortal human in v. 2), LXX reads meta tou cheroub ('with the cherub,' v. 14) and twelve stones (v. 13), and v. 16 traces the fall to abundant commerce filling his midst with violence (bərōb rəkullātəkā mālû tôkəkā ḥāmās)."
      formalParameterTag := "exegesis.ezek28.tyrian_king_commercial_hubris_eden_dirge"
      isContested := true },
    { readingId := "R.SE4.EZEK28.PRIMORDIAL_ANGELIC_FALL_SATANOLOGY"
      sourceId := "SRC.SE4.EZEK.28.11-19"
      label := "Following MT's 'you were an anointed covering cherub' in Eden, the lament can be read as pointing behind Tyre's king to a blameless heavenly being who fell"
      originalBasis := "MT v. 14 reads ʾatt-kərûb mimšaḥ hassôkēk ('you were an anointed covering cherub') placed in Eden, garden of God, and v. 15 states tāmîm ʾattâ bidrākêkā miyyôm hibbārəʾāk ('blameless from the day you were created') until unrighteousness was found."
      formalParameterTag := "theology.ezek28.primordial_guardian_cherub_fall"
      isContested := true },

    { readingId := "R.SE4.EZEK33.UNIVERSAL_SALVIFIC_DESIRE_AND_RESTITUTION"
      sourceId := "SRC.SE4.EZEK.33.10-20"
      label := "YHWH's sworn denial of delight in the wicked's death, paired with returning pledges and stolen goods, invites genuine turning"
      originalBasis := "Verse 11 swears ḥay-ʾānî ... ʾim-ʾeḥpōṣ bəmôt hārāšāʿ ('as I live, I have no delight in the death of the wicked') and calls šûbû šûbû ('turn back'), while v. 15 defines turning through returning pledges (ḥăbōl yāšîb) and repaying robbery (gəzēlâ yəšallēm)."
      formalParameterTag := "soteriology.ezek33.divine_desire_for_life_and_restitution"
      isContested := true },
    { readingId := "R.SE4.EZEK33.DECRETIVE_VS_PRECEPTIVE_WILL_DEBATE"
      sourceId := "SRC.SE4.EZEK.33.10-20"
      label := "The sworn call for the wicked to turn stands alongside texts where YHWH himself grants a new heart and causes obedience"
      originalBasis := "Verse 11's unqualified oath (ʾim-ʾeḥpōṣ) and imperative call (šûbû šûbû) are read either at face value as open human turning or in relation to passages such as Ezekiel 36:26-27 where YHWH promises to place a new spirit within Israel."
      formalParameterTag := "theology.ezek33.preceptive_versus_decretive_will_debate"
      isContested := true },

    { readingId := "R.SE4.EZEK47.ECOLOGICAL_HEALING_AND_LAND_EQUALITY"
      sourceId := "SRC.SE4.EZEK.47.1-12.22-23"
      label := "Waters from the sanctuary make the Dead Sea fresh, and resident aliens with children in Israel receive hereditary land allotments like native-born Israelites"
      originalBasis := "Verses 8-12 report healed waters (wənirpəʾû hammāyim) and trees with healing leaves (litrûpâ), and vv. 22-23 command that resident aliens (haggērîm) be treated like native-born Israelites (kəʾezrāḥ) and receive tribal land by lot (bənaḥălâ)."
      formalParameterTag := "justice.ezek47.ecological_healing_and_immigrant_land_inheritance"
      isContested := true },
    { readingId := "R.SE4.EZEK47.SYMBOLIC_ESCHATOLOGY_VS_LITERAL_TEMPLE"
      sourceId := "SRC.SE4.EZEK.47.1-12.22-23"
      label := "The temple river and land allotments are read either as a literal future restoration or as symbolic imagery of renewal, standing beside Ezekiel 44:9's sanctuary restriction"
      originalBasis := "Ezekiel 47:22-23 grants tribal land inheritance to resident aliens while Ezekiel 44:9 bars uncircumcised foreigners from entering the sanctuary, and Revelation 22:1-2 reuses the river and healing leaves as symbolic new-creation imagery."
      formalParameterTag := "eschatology.ezek47.symbolic_versus_literal_restoration_scope"
      isContested := true },

    -- =========================================================================
    -- V. Daniel Readings (16 readings across 8 anchors)
    -- =========================================================================

    { readingId := "R.SE4.DAN1.CONSCIENTIOUS_BOUNDARY_AND_EMPIRICAL_TRIAL"
      sourceId := "SRC.SE4.DAN.1.8-20"
      label := "Daniel sets a boundary against the king's rations through a polite ten-day test while mastering Babylonian literature and wisdom"
      originalBasis := "Verse 12 quotes the courteous request nas-nāʾ ʾet-ʿăbādêkā yāmîm ʿăśārâ ('please test your servants ten days') on vegetables and water, while v. 17 reports God gave the four youths knowledge and skill in all literature and wisdom (maddāʿ wəhaśkēl bəkol-sēper wəḥokmâ)."
      formalParameterTag := "epistemics.dan1.courteous_empirical_trial_and_integrity"
      isContested := true },
    { readingId := "R.SE4.DAN1.MIRACULOUS_COURT_TALE_VS_NUTRITION_PROTOCOL"
      sourceId := "SRC.SE4.DAN.1.8-20"
      label := "The visibly superior health achieved in just ten days functions as a court story of divine favor rather than an ordinary diet rule"
      originalBasis := "Verses 12-15 compress visible bodily improvement into ten days (yāmîm ʿăśārâ) on vegetables and water, and vv. 9 and 17 attribute both the steward's favor and the youths' wisdom directly to God's action."
      formalParameterTag := "hermeneutics.dan1.diaspora_court_tale_divine_vindication"
      isContested := true },

    { readingId := "R.SE4.DAN2.FOUR_KINGDOMS_ROME_MESSIANIC_KINGDOM"
      sourceId := "SRC.SE4.DAN.2.31-45"
      label := "Counting the four metals as Babylon, Medo-Persia, Greece, and Rome places the stone's indestructible kingdom in the Roman period"
      originalBasis := "Aramaic Daniel 2:34 and 44 depict a stone cut without hands (ʾeben dî-lāʾ bîdayin) shattering the statue so the God of heaven sets up a kingdom that will never be destroyed (malkû dî ləʿālmîn lāʾ titḥabbal); identifying the fourth metal with Rome locates that kingdom in the Roman era."
      formalParameterTag := "eschatology.dan2.rome_fourth_kingdom_messianic_stone"
      isContested := true },
    { readingId := "R.SE4.DAN2.FOUR_KINGDOMS_MACCABEAN_GREECE_SCHEME"
      sourceId := "SRC.SE4.DAN.2.31-45"
      label := "Counting the four kingdoms as Babylon, Media, Persia, and Greece links the mixed iron and clay to Hellenistic dynastic marriages"
      originalBasis := "Daniel 2:38 names only Babylon, leaving the next three unnamed; counting Media, Persia, and Greece (parallel to Daniel 7 and 8) matches Aramaic mitʿārəbîn bizraʿ ʾănāšāʾ ('mingling by human seed,' v. 43) with the Seleucid and Ptolemaic marriages in Daniel 11:6 and 17."
      formalParameterTag := "history.dan2.hellenistic_fourth_kingdom_anti_imperial"
      isContested := true },

    { readingId := "R.SE4.DAN3.NON_TRANSACTIONAL_LOYALTY_EVEN_IF_NOT"
      sourceId := "SRC.SE4.DAN.3.16-18"
      label := "The words 'and if not' separate refusal to worship the golden statue from any guarantee of rescue"
      originalBasis := "Aramaic v. 18 states wəhēn lāʾ yədîaʿ lehĕwēʾ-lāk malkāʾ ... ûləṣelem dahăbāʾ ... lāʾ nisgud ('and if not, be it known to you, O king, we will not serve your god or bow to the golden statue')."
      formalParameterTag := "ethics.dan3.unconditional_non_transactional_fidelity"
      isContested := true },
    { readingId := "R.SE4.DAN3.SYNTAX_OF_ABILITY_AND_MIRACULOUS_VINDICATION"
      sourceId := "SRC.SE4.DAN.3.16-18"
      label := "Aramaic hēn ʾîtay in verse 17 can express either confidence or uncertainty, and the immediate rescue contrasts with unrescued martyrs"
      originalBasis := "The opening conditional clause hēn ʾîtay ʾĕlāhănāʾ ... yākil ləšêzābûtănāʾ (v. 17) is grammatically open between 'if our God is able' and 'if it be so, our God is able,' while vv. 25-27 narrate immediate fireproof deliverance (compare Hebrews 11:35-38)."
      formalParameterTag := "hermeneutics.dan3.syntax_and_martyrdom_rescue_tension"
      isContested := true },

    { readingId := "R.SE4.DAN4.MERCY_TO_OPPRESSED_AND_IMPERIAL_HUMILITY"
      sourceId := "SRC.SE4.DAN.4.24-34"
      label := "Daniel urges the king to practice righteousness and mercy toward the oppressed, and Nebuchadnezzar's reason returns when he acknowledges the Most High"
      originalBasis := "Aramaic MT 4:24 urges waḥăṭāʾāk bəṣidqâ pəruq waʿăwāyātāk bəmiḥan ʿănāyin ('break off your sins by righteousness and your iniquities by showing mercy to the oppressed'), and MT 4:31 links raising his eyes to heaven with the return of his reason (mandəʿî)."
      formalParameterTag := "politics.dan4.mercy_to_oppressed_and_sovereign_humility"
      isContested := true },
    { readingId := "R.SE4.DAN4.NABONIDUS_TRADITION_HISTORY_DEBATE"
      sourceId := "SRC.SE4.DAN.4.24-34"
      label := "Comparison with Qumran's Prayer of Nabonidus and Old Greek Daniel 4 points to an earlier account of Nabonidus later linked with Nebuchadnezzar"
      originalBasis := "Aramaic 4QPrNab (4Q242) narrates a seven-year affliction of Babylon's king Nabonidus healed after turning to the Most High, and Old Greek Daniel 4 (Papyrus 967 / Codex 88) differs widely from MT and Theodotion in wording and structure."
      formalParameterTag := "history.dan4.nabonidus_4q242_tradition_history"
      isContested := true },

    { readingId := "R.SE4.DAN5.MORAL_WEIGHING_OF_IMPERIAL_ARROGANCE"
      sourceId := "SRC.SE4.DAN.5.22-28"
      label := "A ruler holds his breath in God's hand and is weighed on God's scales when he ignores past warnings"
      originalBasis := "Aramaic v. 23 rebukes Belshazzar for failing to honor the God 'in whose hand is your breath' (dî-nišmətāk bîdēh), and v. 27 interprets təqēl as təqîltâ bəmōʾzanyāʾ wəhištəkaḥat ḥassîr ('you have been weighed on the scales and found lacking')."
      formalParameterTag := "justice.dan5.borrowed_breath_and_weighed_empires"
      isContested := true },
    { readingId := "R.SE4.DAN5.HISTORICAL_BELSHAZZAR_DARIUS_CHRONOLOGY"
      sourceId := "SRC.SE4.DAN.5.22-28"
      label := "Babylonian records confirm Belshazzar's coregency under Nabonidus while calling Nebuchadnezzar his father and naming Darius the Mede remain unresolved"
      originalBasis := "Cuneiform texts show Belshazzar served as coregent under Nabonidus (matching the offer of third rank in Daniel 5:29), whereas Daniel 5:2 and 22 call Nebuchadnezzar his father and v. 31 introduces Darius the Mede; Old Greek also shortens the tale and alters the inscription order."
      formalParameterTag := "history.dan5.belshazzar_coregency_and_darius_mede_crux"
      isContested := true },

    { readingId := "R.SE4.DAN6.NONVIOLENT_CIVIL_DISOBEDIENCE_TO_UNJUST_LAW"
      sourceId := "SRC.SE4.DAN.6.10-23"
      label := "Daniel continues open prayer when a royal statute forbids petitioning God, while maintaining blameless conduct before the king in other matters"
      originalBasis := "Aramaic MT 6:11 reports Daniel praying as before at open windows toward Jerusalem (kawwîn pətîḥān ... ûməṣallēʾ ... qŏdām ʾĕlāhēh), and MT 6:23 joins innocence before God (zākû) with ḥăbûlâ lāʾ ʿabdēt ('before you also, O king, I have done no harm')."
      formalParameterTag := "politics.dan6.transparent_nonviolent_civil_disobedience"
      isContested := true },
    { readingId := "R.SE4.DAN6.COLLECTIVE_EXECUTION_OF_ACCUSERS_FAMILIES"
      sourceId := "SRC.SE4.DAN.6.10-23"
      label := "Immediately after Daniel's deliverance, Darius throws the accusers' wives and children into the lions' den without comment, contrasting with Deuteronomy 24:16"
      originalBasis := "The next verse, MT Daniel 6:25 (Eng 6:24), states that the king commanded the accusers, their children, and their wives (hinnûn bənêhôn ûnəšêhôn) to be thrown to the lions, narrated without prophetic rebuke."
      formalParameterTag := "criticism.dan6.imperial_collective_punishment_of_families"
      isContested := true },

    { readingId := "R.SE4.DAN9.CORPORATE_CONFESSION_AND_MERCY_APPEAL"
      sourceId := "SRC.SE4.DAN.9.3-19"
      label := "Daniel confesses Israel's sin in the first-person plural and rests the plea solely on God's abundant mercies rather than human righteous deeds"
      originalBasis := "Verse 5 opens with plural verbs ḥāṭāʾnû wəʿāwînû ('we have sinned and done wrong'), and v. 18 explicitly states kî lōʾ ʿal-ṣidqōtênû ... kî ʿal-raḥămêkā hārabbîm ('not because of our righteous deeds ... but because of your abundant mercies')."
      formalParameterTag := "spirituality.dan9.corporate_confession_and_sole_mercy"
      isContested := false },

    { readingId := "R.SE4.DAN9.MESSIANIC_FIRST_CENTURY_CHRONOLOGY"
      sourceId := "SRC.SE4.DAN.9.24-27"
      label := "Joining the seven and sixty-two sevens places the cut-off anointed one and the ruin of city and sanctuary in the first century"
      originalBasis := "Reading šābuʿîm šibʿâ and šābuʿîm šiššîm ûšənayim continuously as 69 sevens (483 years, compatible with Theodotion's punctuation of v. 25) aligns yikkārēt māšîaḥ wəʾên lô (v. 26) and the destruction of city and sanctuary with the first century, as echoed in Mark 13:14."
      formalParameterTag := "christology.dan9.seventy_weeks_messianic_first_century"
      isContested := true },
    { readingId := "R.SE4.DAN9.MACCABEAN_ANTIOCHUS_ONIAS_CHRONOLOGY"
      sourceId := "SRC.SE4.DAN.9.24-27"
      label := "Following MT's accent break after seven sevens aligns the cut-off anointed one with High Priest Onias III and the final half-week with Antiochus IV"
      originalBasis := "MT places its primary disjunctive accent (athnach) after šābuʿîm šibʿâ in v. 25, separating an initial anointed ruler from the anointed one cut off in v. 26 (171 BCE) and pairing the desolating abomination of v. 27 with Daniel 11:31 under Antiochus IV (167 to 164 BCE)."
      formalParameterTag := "history.dan9.seventy_weeks_antiochus_onias_maccabean"
      isContested := true },
    { readingId := "R.SE4.DAN9.SYMBOLIC_SABBATICAL_JUBILEE_THEOLOGY"
      sourceId := "SRC.SE4.DAN.9.24-27"
      label := "Multiplying Jeremiah's seventy years sevenfold serves as a schematic ten-jubilee span of atonement and lasting righteousness rather than an exact timetable"
      originalBasis := "Verse 24 speaks of šābuʿîm šibʿîm (seventy sevens, or ten jubilee cycles of Leviticus 25) ordered toward six stated ends, including ləkappēr ʿāwōn (to atone for iniquity) and ləhābîʾ ṣedeq ʿōlāmîm (to bring in enduring righteousness)."
      formalParameterTag := "hermeneutics.dan9.symbolic_ten_jubilee_restoration"
      isContested := true },

    { readingId := "R.SE4.JER.33.25.HEAVEN_AND_EARTH_ORDINANCES"
      sourceId := "SRC.SE4.JER.33.25"
      label := "MT Jeremiah 33:25 names the fixed regularities of heaven and earth as חֻקּוֹת שָׁמַיִם וָאָרֶץ"
      originalBasis := "MT Jeremiah 33:25 pairs בְרִיתִי יוֹמָם וָלָיְלָה ('my covenant with day and night') with חֻקּוֹת שָׁמַיִם וָאָרֶץ ('ordinances of heaven and earth'), while vv. 14-26 are absent from the shorter Old Greek edition."
      formalParameterTag := "creation.jer33.ordinances_of_heaven_and_earth"
      isContested := false },
    { readingId := "R.SE4.JER.31.35-36.FIXED_HEAVENLY_ORDER"
      sourceId := "SRC.SE4.JER.31.35-36"
      label := "Jeremiah 31:35-36 pairs defective חֻקֹּת of moon and stars with masculine plural הַחֻקִּים"
      originalBasis := "Verse 35 writes defective feminine plural construct חֻקֹּת יָרֵחַ וְכוֹכָבִים ('ordinances of moon and stars') and v. 36 resumes with הַחֻקִּים הָאֵלֶּה ('these fixed orders') as the benchmark for Israel's permanence."
      formalParameterTag := "creation.jer31.fixed_celestial_ordinances"
      isContested := false },
    { readingId := "R.SE4.JER.5.22.SHORELINE_BOUNDARY"
      sourceId := "SRC.SE4.JER.5.22"
      label := "Jeremiah 5:22 uses masculine singular חָק־עוֹלָם for the sand boundary holding back the sea"
      originalBasis := "Jeremiah 5:22 applies חָק־עוֹלָם specifically to חוֹל גְּבוּל לַיָּם ('sand as a boundary for the sea') that the surging waves cannot cross."
      formalParameterTag := "creation.jer5.shoreline_perpetual_boundary"
      isContested := false },
    { readingId := "R.SE4.EZEK.46.14.CULTIC_PLURAL_CONTROL"
      sourceId := "SRC.SE4.EZEK.46.14"
      label := "Ezekiel 46:14 uses the sole biblical plural חֻקּוֹת עוֹלָם for a temple grain-offering statute"
      originalBasis := "In Ezekiel 46:14 plene חֻקּוֹת עוֹלָם modifies the daily morning minḥāh ('grain offering'), establishing a cultic lexical control distinct from cosmic-order phrases."
      formalParameterTag := "lexical.ezek46.cultic_plural_control"
      isContested := false }
  ]

/-- Every source ID in `se4MajorProphetsSources` is non-empty and unique. -/
theorem se4MajorProphetsSources_valid : sourceIdsValid se4MajorProphetsSources = true := by decide

/-- Every reading in `se4MajorProphetsReadings` has a unique non-empty ID and resolves to a
source in `se4MajorProphetsSources`. -/
theorem se4MajorProphetsReadings_valid :
    readingsValid se4MajorProphetsSources se4MajorProphetsReadings = true := by decide

/-- `se4MajorProphetsSources` contains at least 56 primary Major Prophets anchors. -/
theorem se4MajorProphetsSources_count : 56 ≤ se4MajorProphetsSources.length := by decide

end DDF.Sources
