import DDF.Sources.Schema

/-!
# Additional Old and New Testament Scripture Sources

Original-language Hebrew and Greek passages and grammatical reading options
covering eleven additional books (2 Kings, 1 Chronicles, 2 Chronicles, Ezra,
Esther, Joel, Obadiah, Nahum, Zephaniah, Haggai, and 2 John) together with six
further passages from Deuteronomy, Psalms, Ecclesiastes, Romans, and 1 Timothy.

All source IDs use the `SRC.CC.*` prefix and all reading IDs use the `R.CC.*`
prefix. Pointed Hebrew excerpts follow the Westminster Leningrad Codex
tradition (BHS / MT) with cantillation accents omitted. Hebrew transliteration
distinguishes aleph (`ʾ`) from ayin (`ʿ`), marks long vowels, and renders the
Tetragrammaton as `YHWH`. Greek excerpts follow Nestle-Aland 28th edition
(NA28) and SBLGNT, with transliterations marking rough breathing (`h`), long
vowels (`ē`, `ō`), and subscript iota (`i`).
-/

namespace DDF.Sources

namespace InternalScriptureCanonicalCompletion

def lexical (headword transliteration morphology : String)
    (glossRange : List String) : LexicalTerm :=
  { headword, transliteration, morphology, glossRange }

def witness (editionOrManuscript variantNote stability : String) : TextualWitness :=
  { editionOrManuscript, variantNote, stability }

def mtWitness (locus observation stability : String) : TextualWitness :=
  witness "BHS / MT (Codex Leningradensis B19A)" (s!"{locus}. {observation}") stability

def ntWitness (editionOrManuscript locus observation stability : String) : TextualWitness :=
  witness editionOrManuscript (s!"{locus}. {observation}") stability

def otAnchor (id bookName verses subject : String)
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

def ntAnchor (id bookName verses subject : String)
    (originalText transliteration : String) (keyTerms : List LexicalTerm)
    (witnesses : List TextualWitness) (genre addresseeScope : String) : SourceRecord :=
  let passage := s!"{bookName} {verses}"
  { id
    title := s!"{passage} ({subject})"
    payload := .scripture {
      testament := "New Testament"
      bookName
      passage
      language := .greek
      originalText
      transliteration
      keyTerms
      witnesses
      genre
      addresseeScope } }

end InternalScriptureCanonicalCompletion

open InternalScriptureCanonicalCompletion

/-- Seventeen original-language Scripture passages with lexical forms,
manuscript witnesses, and immediate historical addressees. -/
def canonicalCompletionSources : List SourceRecord :=
  [
    -- =========================================================================
    -- A. Eleven additional biblical books
    -- =========================================================================

    otAnchor "SRC.CC.2KGS.22.8-13" "2 Kings" "22:8-13"
      "Hilkiah reports finding the scroll of the law and Josiah sends officials to inquire of YHWH"
      "וַיֹּאמֶר חִלְקִיָּהוּ הַכֹּהֵן הַגָּדוֹל עַל־שָׁפָן הַסֹּפֵר סֵפֶר הַתּוֹרָה מָצָאתִי בְּבֵית יְהוָה ... וַיְהִי כִּשְׁמֹעַ הַמֶּלֶךְ אֶת־דִּבְרֵי סֵפֶר הַתּוֹרָה וַיִּקְרַע אֶת־בְּגָדָיו ... לְכוּ דִרְשׁוּ אֶת־יְהוָה בַּעֲדִי וּבְעַד־הָעָם וּבְעַד כָּל־יְהוּדָה עַל־דִּבְרֵי הַסֵּפֶר הַנִּמְצָא הַזֶּה"
      "wayyōʾmer ḥilqiyyāhû hakkōhēn haggādôl ʿal-šāpān hassōpēr sēper hattôrâ māṣāʾtî bəbêt YHWH ... wayəhî kišmōaʿ hammelek ʾet-dibrê sēper hattôrâ wayyiqraʿ ʾet-bəgādāyw ... ləkû diršû ʾet-YHWH baʿădî ûbəʿad-hāʿām ûbəʿad kol-yəhûdâ ʿal-dibrê hassēper hannimṣāʾ hazzeh"
      [ lexical "סֵפֶר הַתּוֹרָה" "sēper hattôrâ"
          "Construct chain of masculine singular sēper with definite feminine singular hattôrâ (vv. 8, 11)."
          ["scroll of the law", "book of the instruction", "written scroll of instruction"],
        lexical "מָצָא" "māṣāʾ"
          "Qal perfect 1st common singular (māṣāʾtî, v. 8) and Niphal participle masculine singular with article (hannimṣāʾ, v. 13)."
          ["find", "come upon", "locate"],
        lexical "דָּרַשׁ" "dāraš"
          "Qal imperative masculine plural (diršû, v. 13), commanding royal officials to seek an oracle from YHWH (carried out through the prophetess Huldah in vv. 14-20)."
          ["inquire of", "consult", "seek an oracle from"] ]
      [ mtWitness "2 Kings 22:8-13"
          "Quoted from vv. 8, 11, and 13. The preposition ʿal before Shaphan in v. 8 reflects the common Kings interchange with ʾel. The parallel account in 2 Chronicles 34:14-21 expands the title to 'the scroll of the law of YHWH by the hand of Moses'."
          "Consonantal and vocalized Hebrew are stable.",
        witness "LXX (4 Kingdoms 22:8-13, Codices Vaticanus and Alexandrinus)"
          "Falls in the kaige section of 4 Kingdoms in Vaticanus and tracks MT closely: biblion tou nomou heuron en oikōi kyriou ('I found the scroll of the law in the house of the Lord')."
          "Early Greek witness matching the MT discovery and inquiry sequence." ]
      "Royal narrative of temple repair and scroll discovery"
      "High priest Hilkiah speaks to the scribe Shaphan during repairs to the Jerusalem temple in Josiah's eighteenth year. After Shaphan reads the scroll aloud to King Josiah, the king addresses five named court and priestly officials.",

    otAnchor "SRC.CC.1CHR.29.11-14" "1 Chronicles" "29:11-14"
      "David blesses YHWH before the assembly and declares that all offerings come from YHWH's hand"
      "לְךָ יְהוָה הַגְּדֻלָּה וְהַגְּבוּרָה וְהַתִּפְאֶרֶת וְהַנֵּצַח וְהַהוֹד כִּי־כֹל בַּשָּׁמַיִם וּבָאָרֶץ לְךָ יְהוָה הַמַּמְלָכָה ... וְכִי מִי אֲנִי וּמִי עַמִּי כִּי־נַעְצֹר כֹּחַ לְהִתְנַדֵּב כָּזֹאת כִּי־מִמְּךָ הַכֹּל וּמִיָּדְךָ נָתַנּוּ לָךְ"
      "ləkā YHWH haggədullâ wəhaggəbûrâ wəhattipʾeret wəhannēṣaḥ wəhahôd kî-kōl baššāmayim ûbāʾāreṣ ləkā YHWH hammamlākâ ... wəkî mî ʾănî ûmî ʿammî kî-naʿṣōr kōaḥ ləhitnaddēb kāzōʾt kî-mimməkā hakkōl ûmiyyādəkā nātannû lāk"
      [ lexical "הַכֹּל" "hakkōl"
          "Definite noun with article (vv. 12, 14; also kōl in v. 11), serving as subject of the verbless clause kî-mimməkā hakkōl ('for from you is everything')."
          ["everything", "the whole", "all things"],
        lexical "מַמְלָכָה" "mamlākâ"
          "Feminine singular noun with definite article (hammamlākâ, v. 11), predicate after the fronted possessive ləkā YHWH ('yours, YHWH')."
          ["kingdom", "kingship", "royal rule"],
        lexical "נָדַב" "nādab"
          "Hithpael infinitive construct (ləhitnaddēb, v. 14) after the idiom naʿṣōr kōaḥ ('retain strength'), denoting voluntary offering."
          ["offer willingly", "give voluntarily", "volunteer"] ]
      [ mtWitness "1 Chronicles 29:11-14"
          "Quoted from vv. 11 and 14. The verbless clause kî-kōl baššāmayim ûbāʾāreṣ in v. 11 omits an explicit predicate ('for all in the heavens and on the earth [is yours]')."
          "Stable Masoretic text.",
        witness "LXX (1 Paralipomenon 29:11-14, Codices Vaticanus and Alexandrinus)"
          "Renders v. 11 as soi, kyrie, hē megalōsynē kai hē dynamis ('yours, Lord, are the greatness and the power') and v. 14b as hoti sa ta panta, kai ek tōn sōn dedōkamen soi ('for all things are yours, and from what is yours we have given to you')."
          "Early Greek witness matching the MT clauses." ]
      "Public prayer and blessing before a gathered assembly"
      "King David prays to YHWH in the hearing of the whole assembly of Israel after leaders and people present voluntary contributions for building the temple.",

    otAnchor "SRC.CC.2CHR.19.6-7" "2 Chronicles" "19:6-7"
      "Jehoshaphat charges Judah's judges to judge for YHWH without injustice, partiality, or bribes"
      "וַיֹּאמֶר אֶל־הַשֹּׁפְטִים רְאוּ מָה־אַתֶּם עֹשִׂים כִּי לֹא לְאָדָם תִּשְׁפְּטוּ כִּי לַיהוָה וְעִמָּכֶם בִּדְבַר מִשְׁפָּט ... כִּי־אֵין עִם־יְהוָה אֱלֹהֵינוּ עַוְלָה וּמַשֹּׂא פָנִים וּמִקַּח־שֹׁחַד"
      "wayyōʾmer ʾel-haššōpəṭîm rəʾû mâ-ʾattem ʿōśîm kî lōʾ ləʾādām tišpəṭû kî laYHWH wəʿimmākem bidbar mišpāṭ ... kî-ʾên ʿim-YHWH ʾĕlōhênû ʿawlâ ûmaśśōʾ pānîm ûmiqqaḥ-šōḥad"
      [ lexical "עַוְלָה" "ʿawlâ"
          "Feminine singular noun (v. 7), first item negated by ʾên ʿim-YHWH ('there is not with YHWH')."
          ["injustice", "wrong", "unrighteousness"],
        lexical "מַשֹּׂא פָנִים" "maśśōʾ pānîm"
          "Construct phrase of the verbal noun maśśōʾ (from nāśāʾ) plus plural pānîm (v. 7), literally 'lifting of faces'."
          ["partiality", "favoritism", "showing favor to rank"],
        lexical "מִקַּח־שֹׁחַד" "miqqaḥ-šōḥad"
          "Construct phrase joining the hapax noun miqqaḥ (from lāqaḥ) with šōḥad (v. 7), nominalizing the verbal prohibition of Deuteronomy 10:17 and 16:19."
          ["taking of a bribe", "accepting a bribe", "bribery"] ]
      [ mtWitness "2 Chronicles 19:6-7"
          "Quoted from vv. 6 and 7b. Echoes Deuteronomy 10:17 (lōʾ-yiśśāʾ pānîm wəlōʾ yiqqaḥ šōḥad) and Deuteronomy 16:19 in nominalized construct form."
          "Consonantal and vocalized text are stable.",
        witness "LXX (2 Paralipomenon 19:6-7, Codices Vaticanus and Alexandrinus)"
          "Renders the three negated nouns as adikia oude thaumasai prosōpon oude labein dōra ('neither injustice nor admiring a face nor taking gifts')."
          "Early Greek witness agreeing on all three prohibitions." ]
      "Royal speech instructing appointed judges"
      "King Jehoshaphat addresses the judges he has just appointed across the fortified cities of Judah before establishing a central bench in Jerusalem in vv. 8-11.",

    otAnchor "SRC.CC.EZRA.1.1-4" "Ezra" "1:1-4"
      "In Cyrus's first year YHWH stirs his spirit and Cyrus issues a decree to rebuild the Jerusalem temple"
      "וּבִשְׁנַת אַחַת לְכוֹרֶשׁ מֶלֶךְ פָּרַס לִכְלוֹת דְּבַר־יְהוָה מִפִּי יִרְמְיָה הֵעִיר יְהוָה אֶת־רוּחַ כֹּרֶשׁ מֶלֶךְ־פָּרַס ... כֹּה אָמַר כֹּרֶשׁ מֶלֶךְ פָּרַס כֹּל מַמְלְכוֹת הָאָרֶץ נָתַן לִי יְהוָה אֱלֹהֵי הַשָּׁמַיִם וְהוּא־פָקַד עָלַי לִבְנוֹת־לוֹ בַיִת בִּירוּשָׁלִַם אֲשֶׁר בִּיהוּדָה"
      "ûbišnat ʾaḥat ləkôreš melek pāras liklôt dəbar-YHWH mippî yirməyâ hēʿîr YHWH ʾet-rûaḥ kōreš melek-pāras ... kōh ʾāmar kōreš melek pāras kōl mamləkôt hāʾāreṣ nātan lî YHWH ʾĕlōhê haššāmayim wəhûʾ-pāqad ʿālay libnôt-lô bayit bîrûšālayim ʾăšer bîhûdâ"
      [ lexical "עוּר" "ʿûr"
          "Hiphil perfect 3rd masculine singular (hēʿîr, v. 1), with YHWH as subject and rûaḥ kōreš ('the spirit of Cyrus') as direct object."
          ["stir up", "rouse", "awaken"],
        lexical "אֱלֹהֵי הַשָּׁמַיִם" "ʾĕlōhê haššāmayim"
          "Construct noun phrase (v. 2), a Persian-period title for YHWH also attested in Ezra-Nehemiah and the Aramaic Elephantine papyri."
          ["God of the heavens", "God of heaven"],
        lexical "פָּקַד" "pāqad"
          "Qal perfect 3rd masculine singular followed by preposition ʿal with 1st singular suffix (pāqad ʿālay, v. 2) and infinitive construct libnôt ('to build')."
          ["charge", "commission", "appoint"] ]
      [ mtWitness "Ezra 1:1-4"
          "Quoted from vv. 1-2; vv. 3-4 authorize Judeans to go up and instruct neighbors to supply silver, gold, goods, and livestock. Ezra 1:1-3a overlaps closely with 2 Chronicles 36:22-23, where Ezra reads mippî yirməyâ and 2 Chronicles 36:22 reads bəpî yirməyāhû."
          "Stable Masoretic text in vv. 1-4.",
        witness "LXX (2 Esdras 1:1-4, Codices Vaticanus and Alexandrinus) and 1 Esdras 2:1-7"
          "Both Greek witnesses record the first-year proclamation of Cyrus (539/538 BCE) authorizing the rebuilding of the Jerusalem temple. Compare the Aramaic memorandum in Ezra 6:3-5 and the Babylonian Cyrus Cylinder (BM 90920) on Achaemenid temple restoration."
          "Early Greek witnesses matching the dated decree and temple commission." ]
      "Post-exilic historical narrative incorporating a royal proclamation"
      "The narrator introduces Cyrus's written and oral proclamation addressed throughout the Persian kingdom to exiled Judeans authorized to return to Jerusalem and rebuild the house of YHWH.",

    otAnchor "SRC.CC.ESTH.4.13-16" "Esther" "4:13-16"
      "Mordecai warns Esther that relief will arise from another place and Esther resolves to approach the king"
      "כִּי אִם־הַחֲרֵשׁ תַּחֲרִישִׁי בָּעֵת הַזֹּאת רֶוַח וְהַצָּלָה יַעֲמוֹד לַיְּהוּדִים מִמָּקוֹם אַחֵר ... וּמִי יוֹדֵעַ אִם־לְעֵת כָּזֹאת הִגַּעַתְּ לַמַּלְכוּת ... וּבְכֵן אָבוֹא אֶל־הַמֶּלֶךְ אֲשֶׁר לֹא־כַדָּת וְכַאֲשֶׁר אָבַדְתִּי אָבָדְתִּי"
      "kî ʾim-haḥărēš taḥărîšî bāʿēt hazzōʾt rewaḥ wəhaṣṣālâ yaʿămôd layyəhûdîm mimmāqôm ʾaḥēr ... ûmî yôdēaʿ ʾim-ləʿēt kāzōʾt higgaʿat lammalkût ... ûbəkēn ʾābôʾ ʾel-hammelek ʾăšer lōʾ-kaddāt wəkaʾăšer ʾābadtî ʾābādtî"
      [ lexical "רֶוַח וְהַצָּלָה" "rewaḥ wəhaṣṣālâ"
          "Masculine singular noun rewaḥ ('breathing space, relief') paired with the hapax feminine singular noun haṣṣālâ (from Hiphil nāṣal, 'deliverance', v. 14), taking a singular verb yaʿămôd."
          ["relief and deliverance", "respite and rescue"],
        lexical "מִמָּקוֹם אַחֵר" "mimmāqôm ʾaḥēr"
          "Preposition min with masculine singular noun māqôm and adjective ʾaḥēr (v. 14), naming no divine subject in a Hebrew book that never contains YHWH or ʾĕlōhîm."
          ["from another place", "from another quarter", "from elsewhere"],
        lexical "אָבַד" "ʾābad"
          "Qal perfect 1st common singular repeated in conditional resignation (wəkaʾăšer ʾābadtî ʾābādtî, v. 16), accepting the death penalty attached to entering the king's presence unsummoned."
          ["perish", "be lost", "die"] ]
      [ mtWitness "Esther 4:13-16"
          "Quoted from vv. 14 and 16. The Hebrew Masoretic text preserves the exchange without naming God; Esther is not attested among the recovered Dead Sea Scrolls."
          "Stable Masoretic text.",
        witness "LXX (Old Greek Esther 4:13-16, Codices Sinaiticus, Vaticanus, and Alexandrinus)"
          "Renders mimmāqôm ʾaḥēr as allothen ('from elsewhere'), while the Greek Additions (Addition C after 4:17) insert explicit prayers by Mordecai and Esther naming God."
          "Early Greek witness showing both the literal rendering of v. 14 and the later inserted prayers." ]
      "Diaspora court narrative and dialogue"
      "Mordecai and Queen Esther exchange messages through the royal attendant Hathach in Susa after Haman's decree ordering the destruction of all Jews across the Persian provinces.",

    otAnchor "SRC.CC.JOEL.2.28-32" "Joel" "2:28-32 (MT 3:1-5)"
      "YHWH promises to pour out his spirit on all flesh and deliver everyone who calls on his name"
      "וְהָיָה אַחֲרֵי־כֵן אֶשְׁפּוֹךְ אֶת־רוּחִי עַל־כָּל־בָּשָׂר וְנִבְּאוּ בְּנֵיכֶם וּבְנוֹתֵיכֶם ... וְגַם עַל־הָעֲבָדִים וְעַל־הַשְּׁפָחוֹת בַּיָּמִים הָהֵמָּה אֶשְׁפּוֹךְ אֶת־רוּחִי ... וְהָיָה כֹּל אֲשֶׁר־יִקְרָא בְּשֵׁם יְהוָה יִמָּלֵט"
      "wəhāyâ ʾaḥărê-kēn ʾešpôk ʾet-rûḥî ʿal-kol-bāśār wənibbəʾû bənêkem ûbənôtêkem ... wəgam ʿal-hāʿăbādîm wəʿal-haššəpāḥôt bayyāmîm hāhēmmâ ʾešpôk ʾet-rûḥî ... wəhāyâ kōl ʾăšer-yiqrāʾ bəšēm YHWH yimmālēṭ"
      [ lexical "כָּל־בָּשָׂר" "kol-bāśār"
          "Construct noun phrase (MT 3:1 / Eng 2:28), specified in the following clauses through sons, daughters, old men, young men, male servants (hāʿăbādîm), and female servants (haššəpāḥôt)."
          ["all flesh", "all people", "every living person"],
        lexical "שָׁפַךְ / רוּחַ" "šāpak / rûaḥ"
          "Qal imperfect 1st common singular (ʾešpôk) with direct object rûḥî ('my spirit', MT 3:1-2), repeated twice for the pouring out of prophetic speech."
          ["pour out my spirit", "bestow my spirit"],
        lexical "מָלַט" "mālaṭ"
          "Niphal imperfect 3rd masculine singular (yimmālēṭ, MT 3:5 / Eng 2:32), apodosis for anyone who calls on the name of YHWH."
          ["escape", "be delivered", "be spared"] ]
      [ mtWitness "Joel 3:1-5 (English 2:28-32)"
          "Quoted from MT 3:1, 3:2, and 3:5a. MT numbers these five verses as 3:1-5, while English translations follow the Vulgate numbering 2:28-32."
          "Stable Masoretic text.",
        witness "LXX (Joel 3:1-5, Codices Sinaiticus, Vaticanus, and Alexandrinus)"
          "Translates yimmālēṭ as sōthēsetai ('shall be saved') and hāʿăbādîm / haššəpāḥôt as tous doulous / tas doulas. Acts 2:17-21 quotes the Greek wording while adding possessive mou ('my servants'), and Romans 10:13 quotes 3:5a."
          "Early Greek witness preserved across the major uncials and quoted in Acts 2 and Romans 10." ]
      "Prophetic oracle of spirit outpouring and escape"
      "YHWH speaks in the first person through the prophet Joel to the people of Judah and Jerusalem ('your sons and your daughters') after a locust devastation and promise of restored harvests.",

    otAnchor "SRC.CC.OBAD.1.10-15" "Obadiah" "1:10-15"
      "Obadiah indicts Edom for standing aloof, looting, and betraying fugitives when Jerusalem fell"
      "מֵחֲמַס אָחִיךָ יַעֲקֹב תְּכַסְּךָ בוּשָׁה ... בְּיוֹם עֲמָדְךָ מִנֶּגֶד בְּיוֹם שְׁבוֹת זָרִים חֵילוֹ ... גַּם־אַתָּה כְּאַחַד מֵהֶם ... כַּאֲשֶׁר עָשִׂיתָ יֵעָשֶׂה לָּךְ גְּמֻלְךָ יָשׁוּב בְּרֹאשֶׁךָ"
      "mēḥămas ʾāḥîkā yaʿăqōb təkassəkā bûšâ ... bəyôm ʿămādəkā minneged bəyôm šəbôt zārîm ḥêlô ... gam-ʾattâ kəʾaḥad mēhem ... kaʾăšer ʿāśîtā yēʿāśeh lāk gəmulkā yāšûb bərōʾšekā"
      [ lexical "עָמַד מִנֶּגֶד" "ʿāmad minneged"
          "Qal infinitive construct with 2nd masculine singular suffix (ʿămādəkā) plus compound preposition minneged (v. 11), literally 'your standing from opposite'."
          ["stand aloof", "stand opposite", "watch from a distance"],
        lexical "חָמָס" "ḥāmās"
          "Masculine singular noun in construct before ʾāḥîkā ('your brother', v. 10), introduced by causal min ('because of')."
          ["violence", "wrong", "injury"],
        lexical "גְּמוּל" "gəmûl"
          "Masculine singular noun with 2nd masculine singular suffix (gəmulkā, v. 15), subject of the Qal imperfect yāšûb ('will return') upon the perpetrator's head."
          ["deed", "recompense", "what one has done"] ]
      [ mtWitness "Obadiah 1:10-15"
          "Quoted from vv. 10, 11, and 15b. Verses 12-14 chain eight negated jussives ('do not gloat', 'do not loot', 'do not hand over survivors') detailing Edom's actions."
          "Stable Masoretic text.",
        witness "LXX (Obadiah 1:10-15, Codices Sinaiticus, Vaticanus, and Alexandrinus)"
          "Renders ʿămādəkā minneged as antistēnai se ex enantias ('when you stood opposite') and v. 15b as hon tropon epoiēsas, houtōs estai soi ('in the manner you did, so shall it be to you')."
          "Consistent early Greek witness." ]
      "Prophetic judgment oracle against a neighboring nation"
      "The prophet Obadiah addresses Edom in the 2nd person masculine singular, charging it with standing aloof, gloating, entering Jerusalem's gate to plunder, and cutting off Judean fugitives when foreign armies sacked the city.",

    otAnchor "SRC.CC.NAH.1.3-7" "Nahum" "1:3, 7"
      "YHWH is slow to anger, will not clear the guilty, and is a stronghold in a day of distress"
      "יְהוָה אֶרֶךְ אַפַּיִם וּגְדָל־כֹּחַ וְנַקֵּה לֹא יְנַקֶּה ... טוֹב יְהוָה לְמָעוֹז בְּיוֹם צָרָה וְיֹדֵעַ חֹסֵי בוֹ"
      "YHWH ʾerek ʾappayim ûgədol-kōaḥ wənaqqēh lōʾ yənaqqeh ... ṭôb YHWH ləmāʿôz bəyôm ṣārâ wəyōdēaʿ ḥōsê bô"
      [ lexical "אֶרֶךְ אַפַּיִם" "ʾerek ʾappayim"
          "Construct adjective phrase (v. 3), literally 'long of nostrils', reusing the character wording of Exodus 34:6."
          ["slow to anger", "patient", "forbearing"],
        lexical "נָקָה" "nāqâ"
          "Piel infinitive absolute plus negative particle and Piel imperfect 3rd masculine singular (wənaqqēh lōʾ yənaqqeh, v. 3), an emphatic negation echoing Exodus 34:7."
          ["by no means clear", "not leave unpunished", "not acquit"],
        lexical "מָעוֹז / חָסָה" "māʿôz / ḥāsâ"
          "Masculine singular noun with preposition lə- (ləmāʿôz, 'for a stronghold') paired with Qal active participle masculine plural construct (ḥōsê bô, 'those taking refuge in him', v. 7)."
          ["stronghold / take refuge", "fortress / seek shelter"] ]
      [ mtWitness "Nahum 1:3, 7"
          "Quoted from vv. 3a and 7 inside a partial alphabetic acrostic hymn (vv. 2-8; v. 7 begins with ṭêt). Verse 3 carries an orthographic Ketiv/Qere (gdwl / gdl) with the same sense ('great in power')."
          "Consonantal and vocalized text are stable.",
        witness "LXX (Nahum 1:3, 7, Codices Sinaiticus, Vaticanus, and Alexandrinus)"
          "Renders v. 3 as makrothymos ... kai athōiōn ouk athōiōsei ('slow to anger ... and acquitting he will not acquit'). In v. 7 LXX reads tois hypomenousin auton ('to those who wait for him') for MT ləmāʿôz, reflecting a different consonantal reading while retaining 'the Lord is good in a day of affliction'."
          "Early Greek witness confirming v. 3 and recording one consonantal variant in v. 7." ]
      "Opening acrostic hymn preceding an oracle against Nineveh"
      "The prophet Nahum opens an oracle concerning Nineveh before hearers in Judah under Assyrian rule, describing YHWH's restraint, refusal to acquit the guilty, and protection of those who seek refuge in him.",

    otAnchor "SRC.CC.ZEPH.3.17" "Zephaniah" "3:17"
      "YHWH is in Zion's midst as a saving warrior who rejoices and exults over her in love"
      "יְהוָה אֱלֹהַיִךְ בְּקִרְבֵּךְ גִּבּוֹר יוֹשִׁיעַ יָשִׂישׂ עָלַיִךְ בְּשִׂמְחָה יַחֲרִישׁ בְּאַהֲבָתוֹ יָגִיל עָלַיִךְ בְּרִנָּה"
      "YHWH ʾĕlōhayik bəqirbēk gibbôr yôšîaʿ yāśîś ʿālayik bəśimḥâ yaḥărîš bəʾahăbātô yāgîl ʿālayik bərinnâ"
      [ lexical "שׂוּשׂ / גִּיל" "śûś / gîl"
          "Paired Qal imperfect 3rd masculine singular verbs (yāśîś ... yāgîl) governing ʿālayik ('over you', 2nd feminine singular), with YHWH as subject."
          ["rejoice", "exult", "be glad"],
        lexical "רִנָּה" "rinnâ"
          "Feminine singular noun with preposition bə- (bərinnâ), modifying yāgîl in the closing clause."
          ["ringing cry", "shout of joy", "joyful song"],
        lexical "חָרַשׁ" "ḥāraš"
          "Hiphil imperfect 3rd masculine singular (yaḥărîš bəʾahăbātô); MT reads yḥrš ('be silent / quiet'), while LXX and Peshitta reflect yḥdš ('renew')."
          ["be silent", "be quiet", "renew (LXX/Peshitta variant)"] ]
      [ mtWitness "Zephaniah 3:17"
          "Full verse quoted. MT reads yaḥărîš bəʾahăbātô ('he will be silent/quiet in his love') between the two clauses of gladness and joyful shouting."
          "Stable MT, with one well-known dalet/resh variant in the middle verb.",
        witness "LXX (Zephaniah 3:17, Codices Sinaiticus, Vaticanus, and Alexandrinus) and Syriac Peshitta"
          "LXX reads kainiei se en tēi agapēsei autou ('he will renew you in his love'), matching Peshitta and reflecting Hebrew yḥdš in place of MT yḥrš, while agreeing on YHWH's presence and gladness over Zion."
          "Early versions attest the single graphic variant in the middle colon." ]
      "Restoration song addressed to Zion"
      "The prophet addresses Daughter Zion in the 2nd person feminine singular (following 3:14-16), assuring the restored remnant of Jerusalem that YHWH dwells in her midst.",

    otAnchor "SRC.CC.HAG.2.6-9" "Haggai" "2:6-9"
      "YHWH declares he will shake heavens, earth, and nations and give greater glory and peace to the rebuilt house"
      "עוֹד אַחַת מְעַט הִיא וַאֲנִי מַרְעִישׁ אֶת־הַשָּׁמַיִם וְאֶת־הָאָרֶץ וְאֶת־הַיָּם וְאֶת־הֶחָרָבָה ... וְהִרְעַשְׁתִּי אֶת־כָּל־הַגּוֹיִם וּבָאוּ חֶמְדַּת כָּל־הַגּוֹיִם ... גָּדוֹל יִהְיֶה כְּבוֹד הַבַּיִת הַזֶּה הָאַחֲרוֹן מִן־הָרִאשׁוֹן אָמַר יְהוָה צְבָאוֹת וּבַמָּקוֹם הַזֶּה אֶתֵּן שָׁלוֹם"
      "ʿôd ʾaḥat məʿaṭ hîʾ waʾănî marʿîš ʾet-haššāmayim wəʾet-hāʾāreṣ wəʾet-hayyām wəʾet-heḥārābâ ... wəhirʿaštî ʾet-kol-haggôyim ûbāʾû ḥemdat kol-haggôyim ... gādôl yihyeh kəbôd habbayit hazzeh hāʾaḥărôn min-hāriʾšôn ʾāmar YHWH ṣəbāʾôt ûbammāqôm hazzeh ʾettēn šālôm"
      [ lexical "רָעַשׁ" "rāʿaš"
          "Hiphil participle masculine singular (marʿîš, v. 6) and Hiphil weqatal 1st common singular (wəhirʿaštî, v. 7), taking heavens, earth, sea, dry land, and all nations as direct objects."
          ["shake", "cause to quake", "make tremble"],
        lexical "חֶמְדַּת כָּל־הַגּוֹיִם" "ḥemdat kol-haggôyim"
          "Feminine singular construct noun ḥemdat governed by the plural verb ûbāʾû (v. 7), indicating a collective plural ('desired things / treasures', followed by silver and gold in v. 8); the Latin Vulgate later rendered it as a singular personal subject (desideratus)."
          ["treasures of all nations", "desired things of all nations", "desired one (Vulgate rendering)"],
        lexical "כָּבוֹד / שָׁלוֹם" "kābôd / šālôm"
          "Masculine singular nouns (v. 9), naming the promised splendor of the latter temple and the welfare or peace YHWH will give in this place."
          ["glory / peace", "splendor / well-being"] ]
      [ mtWitness "Haggai 2:6-9"
          "Quoted from vv. 6, 7, and 9. The plural verb ûbāʾû with feminine singular construct ḥemdat points to a collective sense ('the desired treasures')."
          "Stable Masoretic text.",
        witness "LXX (Haggai 2:6-9, Codices Sinaiticus, Vaticanus, and Alexandrinus)"
          "Renders v. 6 as eti hapax egō seisō ton ouranon kai tēn gēn (without translating məʿaṭ hîʾ, wording quoted in Hebrews 12:26-27) and v. 7 as ta eklekta pantōn tōn ethnōn ('the choice things of all the nations')."
          "Early Greek witness preserved in the uncials and echoed in Hebrews 12:26-27." ]
      "Dated post-exilic prophetic oracle"
      "Dated to the twenty-first day of the seventh month in King Darius's second year (520 BCE), Haggai speaks YHWH's word to Governor Zerubbabel, High Priest Joshua, and the remnant builders comparing the rebuilt house with Solomon's earlier temple.",

    ntAnchor "SRC.CC.2JOHN.7-11" "2 John" "7-11"
      "The elder warns against deceivers denying Jesus Christ in flesh and forbids hosting or greeting them"
      "Ὅτι πολλοὶ πλάνοι ἐξῆλθον εἰς τὸν κόσμον, οἱ μὴ ὁμολογοῦντες Ἰησοῦν Χριστὸν ἐρχόμενον ἐν σαρκί· οὗτός ἐστιν ὁ πλάνος καὶ ὁ ἀντίχριστος. ... πᾶς ὁ προάγων καὶ μὴ μένων ἐν τῇ διδαχῇ τοῦ Χριστοῦ θεὸν οὐκ ἔχει· ... εἴ τις ἔρχεται πρὸς ὑμᾶς καὶ ταύτην τὴν διδαχὴν οὐ φέρει, μὴ λαμβάνετε αὐτὸν εἰς οἰκίαν καὶ χαίρειν αὐτῷ μὴ λέγετε· ὁ λέγων γὰρ αὐτῷ χαίρειν κοινωνεῖ τοῖς ἔργοις αὐτοῦ τοῖς πονηροῖς."
      "Hoti polloi planoi exēlthon eis ton kosmon, hoi mē homologountes Iēsoun Christon erchomenon en sarki; houtos estin ho planos kai ho antichristos. ... pas ho proagōn kai mē menōn en tēi didachēi tou Christou theon ouk echei; ... ei tis erchetai pros hymas kai tautēn tēn didachēn ou pherei, mē lambanete auton eis oikian kai chairein autōi mē legete; ho legōn gar autōi chairein koinōnei tois ergois autou tois ponērois."
      [ lexical "ἐρχόμενον ἐν σαρκί" "erchomenon en sarki"
          "Present middle/passive participle accusative masculine singular (erchomai) with en plus dative feminine singular (sarx, v. 7), complement of homologountes ('confessing')."
          ["coming in flesh", "coming in the flesh", "having come in real flesh"],
        lexical "προάγω" "proagō"
          "Present active participle nominative masculine singular (ho proagōn, v. 9), paired with mē menōn ('not remaining') in the teaching of Christ."
          ["go ahead", "run ahead", "go beyond"],
        lexical "κοινωνέω" "koinōneō"
          "Present active indicative 3rd singular (koinōnei, v. 11) with dative object tois ergois autou tois ponērois ('in his wicked deeds')."
          ["share in", "participate in", "partner in"] ]
      [ ntWitness "NA28 / SBLGNT / Codices Sinaiticus (01), Vaticanus (03), and Alexandrinus (02)" "2 John 7-11"
          "Quoted from vv. 7, 9, and 10-11. Early uncials 01, 02, and 03 read exēlthon ('went out', v. 7) and proagōn ('goes ahead', v. 9), whereas later Byzantine manuscripts read eisēlthon and parabainōn."
          "Stable text in the earliest uncials for vv. 7 and 9-11.",
        ntWitness "Irenaeus (Adversus Haereses 1.16.3; 3.16.8)" "2 John 7-8, 10-11"
          "Late second-century citations quote both the confession of Jesus Christ coming in flesh (v. 7) and the refusal to receive or greet traveling teachers who do not bring this teaching (vv. 10-11)."
          "Second-century patristic witness independent of medieval minuscules." ]
      "Brief pastoral letter to a local congregation"
      "The elder writes to a house-church congregation ('the elect lady and her children', v. 1), instructing them how to respond when traveling teachers arrive without the teaching that Jesus Christ comes in flesh.",

    -- =========================================================================
    -- B. Six additional passages from Deuteronomy, Psalms, Ecclesiastes,
    --    Romans, and 1 Timothy
    -- =========================================================================

    otAnchor "SRC.CC.DEUT.23.15-16" "Deuteronomy" "23:15-16 (MT 23:16-17)"
      "Law forbidding the return of an escaped slave and granting residence without mistreatment"
      "לֹא־תַסְגִּיר עֶבֶד אֶל־אֲדֹנָיו אֲשֶׁר־יִנָּצֵל אֵלֶיךָ מֵעִם אֲדֹנָיו עִמְּךָ יֵשֵׁב בְּקִרְבְּךָ בַּמָּקוֹם אֲשֶׁר־יִבְחַר בְּאַחַד שְׁעָרֶיךָ בַּטּוֹב לוֹ לֹא תוֹנֶנּוּ"
      "lōʾ-tasgîr ʿebed ʾel-ʾădōnāyw ʾăšer-yinnāṣēl ʾēlêkā mēʿim ʾădōnāyw ʿimməkā yēšēb bəqirbəkā bammāqôm ʾăšer-yibḥar bəʾaḥad šəʿārêkā baṭṭôb lô lōʾ tônennû"
      [ lexical "סָגַר" "sāgar"
          "Hiphil imperfect 2nd masculine singular with negation (lōʾ-tasgîr, MT v. 16), taking ʿebed ('slave') as direct object."
          ["hand over", "surrender", "deliver up"],
        lexical "נָצַל" "nāṣal"
          "Niphal imperfect 3rd masculine singular (yinnāṣēl, MT v. 16), followed by ʾēlêkā ('to you') and mēʿim ʾădōnāyw ('from with his master')."
          ["escape", "get away", "flee to safety"],
        lexical "יָנָה" "yānâ"
          "Hiphil imperfect 2nd masculine singular with 3rd masculine singular object suffix and negation (lōʾ tônennû, MT v. 17)."
          ["mistreat", "oppress", "wrong"] ]
      [ mtWitness "Deuteronomy 23:16-17 (English 23:15-16)"
          "Full two-verse statute quoted. Samaritan Pentateuch agrees throughout apart from the singular suffix ʾădōnô where MT has the plural-of-majesty form ʾădōnāyw."
          "Consonantal and vocalized Hebrew are stable.",
        witness "LXX (Deuteronomy 23:16-17, Codices Vaticanus and Alexandrinus) and ANE legal comparison"
          "LXX renders ou paradōseis paida tōi kyriōi autou ... ou thlipseis auton ('you shall not hand over a slave to his master ... you shall not afflict him'). By comparison, Laws of Hammurabi §§15-20 prescribe death for harboring a runaway slave."
          "Consistent early Greek witness; sharp contrast with Mesopotamian fugitive-slave laws." ]
      "Covenant statute on an escaped slave"
      "Moses addresses Israel in the 2nd person masculine singular as the community preparing to live in its towns ('in one of your gates'), instructing how to treat a slave who flees from a master.",

    ntAnchor "SRC.CC.1TIM.1.8-11" "1 Timothy" "1:8-11"
      "The law restrains lawless deeds, listing enslavers alongside murderers, liars, and perjurers"
      "Οἴδαμεν δὲ ὅτι καλὸς ὁ νόμος, ἐάν τις αὐτῷ νομίμως χρῆται, εἰδὼς τοῦτο, ὅτι δικαίῳ νόμος οὐ κεῖται, ἀνόμοις δὲ καὶ ἀνυποτάκτοις, ... πατρολῴαις καὶ μητρολῴαις, ἀνδροφόνοις, πόρνοις, ἀρσενοκοίταις, ἀνδραποδισταῖς, ψεύσταις, ἐπιόρκοις, καὶ εἴ τι ἕτερον τῇ ὑγιαινούσῃ διδασκαλίᾳ ἀντίκειται, κατὰ τὸ εὐαγγέλιον τῆς δόξης τοῦ μακαρίου θεοῦ"
      "Oidamen de hoti kalos ho nomos, ean tis autōi nomimōs chrētai, eidōs touto, hoti dikaiōi nomos ou keitai, anomois de kai anypotaktois, ... patrolōiais kai mētrolōiais, androphonois, pornois, arsenokoitais, andrapodistais, pseustais, epiorkois, kai ei ti heteron tēi hygiainousēi didaskaliai antikeitai, kata to euangelion tēs doxēs tou makariou theou"
      [ lexical "ἀνδραποδιστής" "andrapodistēs"
          "Dative masculine plural noun (andrapodistais, v. 10, NT hapax), Greek legal term for one who kidnaps or sells people into slavery, standing in the theft position of the Decalogue sequence (cf. Exod 21:16; Deut 24:7)."
          ["enslaver", "slave-trader", "kidnapper"],
        lexical "ἀνδροφόνος" "androphonos"
          "Dative masculine plural noun (androphonois, v. 9, NT hapax), placed in the same list of lawless offenses as andrapodistais."
          ["murderer", "manslayer", "killer"],
        lexical "ὑγιαίνουσα διδασκαλία" "hygiainousa didaskalia"
          "Present active participle feminine dative singular (hygiainō) modifying didaskalia (v. 10), linked by kata ('according to') with 'the gospel of the glory of the blessed God' (v. 11)."
          ["sound teaching", "healthy teaching", "wholesome instruction"] ]
      [ ntWitness "NA28 / SBLGNT / Codices Sinaiticus (01), Alexandrinus (02), and Claromontanus (06)" "1 Timothy 1:8-11"
          "Quoted from vv. 8-11. Sinaiticus, Alexandrinus, Claromontanus, and minuscule 1739 all read andrapodistais without variant; P46, Codex Vaticanus (03), and Codex Ephraemi (04) are lacunose in 1 Timothy 1."
          "Uniformly attested across all extant early manuscripts.",
        ntWitness "Decalogue-order legal background (LXX Exodus 21:16 / Deuteronomy 24:7)" "1 Timothy 1:9-10"
          "The sequence of offenses follows the order of Commandments 5 through 9 (parents, killing, sexual offenses, stealing persons, false witness), linking andrapodistais to the Torah ban on kidnapping a person to sell or enslave."
          "Matches the order of Commandments 5 through 9." ]
      "Epistolary list of lawless offenses and instruction on the use of the law"
      "The letter addresses Timothy in Ephesus regarding teachers who wish to be teachers of the law (1:3-7), explaining that law is laid down to restrain concrete lawless offenders rather than righteous persons.",

    otAnchor "SRC.CC.DEUT.7.1-6" "Deuteronomy" "7:1-6"
      "Command to place seven Canaanite nations under the ban and forbid treaties or intermarriage"
      "הַחֲרֵם תַּחֲרִים אֹתָם לֹא־תִכְרֹת לָהֶם בְּרִית וְלֹא תְחָנֵּם וְלֹא תִתְחַתֵּן בָּם ... כִּי עַם קָדוֹשׁ אַתָּה לַיהוָה אֱלֹהֶיךָ"
      "haḥărēm taḥărîm ʾōtām lōʾ-tikrōt lāhem bərît wəlōʾ təḥonnēm wəlōʾ titḥattēn bām ... kî ʿam qādôš ʾattâ laYHWH ʾĕlōhêkā"
      [ lexical "חָרַם" "ḥāram"
          "Hiphil infinitive absolute plus Hiphil imperfect 2nd masculine singular (haḥărēm taḥărîm, v. 2), cognate with Moabite ḥrm on the Mesha Stele (KAI 181)."
          ["utterly destroy", "devote to destruction", "place under the ban"],
        lexical "חָנַן" "ḥānan"
          "Qal imperfect 2nd masculine singular with 3rd masculine plural object suffix and negation (wəlōʾ təḥonnēm, v. 2), following the prohibition on cutting a covenant."
          ["show favor to", "show mercy to", "spare"],
        lexical "חָתַן" "ḥātan"
          "Hithpael imperfect 2nd masculine singular with negation (wəlōʾ titḥattēn bām, v. 3), prohibiting marriage alliances immediately after the ḥērem command."
          ["intermarry with", "make marriage alliances with"] ]
      [ mtWitness "Deuteronomy 7:1-6"
          "Quoted from vv. 2-3 and 6. Samaritan Pentateuch agrees closely; within the passage itself, v. 2 commands haḥărēm taḥărîm ('devote to destruction') while vv. 3-5 forbid intermarriage and order tearing down altars and sacred poles."
          "Consonantal and vocalized Hebrew are stable.",
        witness "LXX (Deuteronomy 7:1-6, Codices Vaticanus and Alexandrinus) and Mesha Stele (KAI 181)"
          "LXX translates haḥărēm taḥărîm as aphanismōi aphanieis ('with utter wiping out you shall wipe out') and wəlōʾ təḥonnēm as oude mē eleēsēte autous ('nor show them mercy'). KAI 181 (c. 840 BCE) attests the cognate West Semitic verb ḥrm in Iron Age royal warfare."
          "Stable Hebrew and Greek text; cognate war-ban usage attested in ninth-century BCE Moabite." ]
      "Deuteronomic speech on entering Canaan"
      "Moses addresses Israel on the plains of Moab before crossing the Jordan, instructing them how to deal with seven named nations in Canaan so they do not turn away to serve other gods.",

    ntAnchor "SRC.CC.ROM.13.1-7" "Romans" "13:1-7"
      "Paul instructs believers in Rome to be subject to governing authorities as God's servant for the good and to pay taxes"
      "Πᾶσα ψυχὴ ἐξουσίαις ὑπερεχούσαις ὑποτασσέσθω. οὐ γὰρ ἔστιν ἐξουσία εἰ μὴ ὑπὸ θεοῦ, αἱ δὲ οὖσαι ὑπὸ θεοῦ τεταγμέναι εἰσίν. ... οἱ γὰρ ἄρχοντες οὐκ εἰσὶν φόβος τῷ ἀγαθῷ ἔργῳ ἀλλὰ τῷ κακῷ. ... θεοῦ γὰρ διάκονός ἐστίν σοι εἰς τὸ ἀγαθόν. ... ἀπόδοτε πᾶσιν τὰς ὀφειλάς, τῷ τὸν φόρον τὸν φόρον, τῷ τὸ τέλος τὸ τέλος, τῷ τὸν φόβον τὸν φόβον, τῷ τὴν τιμὴν τὴν τιμήν."
      "Pasa psychē exousiais hyperechousais hypotassesthō. ou gar estin exousia ei mē hypo theou, hai de ousai hypo theou tetagmenai eisin. ... hoi gar archontes ouk eisin phobos tōi agathōi ergōi alla tōi kakōi. ... theou gar diakonos estin soi eis to agathon. ... apodote pasin tas opheilas, tōi ton phoron ton phoron, tōi to telos to telos, tōi ton phobon ton phobon, tōi tēn timēn tēn timēn."
      [ lexical "ὑποτάσσω" "hypotassō"
          "Present middle/passive imperative 3rd singular (hypotassesthō, v. 1) governing dative exousiais hyperechousais ('governing authorities'), distinct from worship verbs such as proskyneō."
          ["be subject to", "place oneself under", "submit to"],
        lexical "διάκονος" "diakonos"
          "Nominative masculine singular noun (theou gar diakonos estin soi eis to agathon, v. 4; paired with leitourgoi in v. 6), describing the ruler as an agent serving under God for the good."
          ["servant", "attendant", "minister"],
        lexical "συνείδησις" "syneidēsis"
          "Accusative feminine singular noun (dia tēn syneidēsin, v. 5), paired with dia tēn orgēn ('because of wrath') as the reason for being subject."
          ["conscience", "moral awareness", "inner judgment"] ]
      [ ntWitness "NA28 / SBLGNT / P46 (c. 200 CE) / Codices Sinaiticus (01), Vaticanus (03), and Alexandrinus (02)" "Romans 13:1-7"
          "Quoted from vv. 1, 3, 4, and 7. Early uncials 01, 02, 03, and 06* read hypo theou ('by God') in v. 1 against later apo theou, and P46, 01, 02, 03, and 06* read the singular datives tōi agathōi ergōi ... tōi kakōi in v. 3."
          "Strongly attested across papyrus P46 and the major early uncials.",
        ntWitness "Codex Claromontanus (06) and Irenaeus (Adversus Haereses 5.24.1)" "Romans 13:1-7"
          "Irenaeus quotes Romans 13:1-6 in the late second century and reads civil rulers as a God-appointed check on mutual human harm rather than a license for tyranny."
          "Early patristic witness confirming the text of vv. 1-6." ]
      "Epistolary instruction on civic conduct following Romans 12:14-21"
      "The apostle Paul writes to Jewish and Gentile believers meeting in house churches in Rome under Nero (c. 57 CE), addressing submission to local magistrates, payment of taxes and tolls, and honor owed to officials.",

    otAnchor "SRC.CC.PS.73.1-17" "Psalm" "73:1-17"
      "Asaph nearly stumbles at seeing the well-being of the wicked until entering God's sanctuary"
      "וַאֲנִי כִּמְעַט נָטָיוּ רַגְלָי כְּאַיִן שֻׁפְּכוּ אֲשֻׁרָי כִּי־קִנֵּאתִי בַּהוֹלְלִים שְׁלוֹם רְשָׁעִים אֶרְאֶה ... אַךְ־רִיק זִכִּיתִי לְבָבִי ... וָאֲחַשְּׁבָה לָדַעַת זֹאת עָמָל הִיא בְעֵינָי עַד־אָבוֹא אֶל־מִקְדְּשֵׁי־אֵל אָבִינָה לְאַחֲרִיתָם"
      "waʾănî kimʿaṭ nāṭāyû raglāy kəʾayin šuppəkû ʾăšurāy kî-qinnēʾtî bahôləlîm šəlôm rəšāʿîm ʾerʾeh ... ʾak-rîq zikkîtî ləbābî ... wāʾăḥaššəbâ lādaʿat zōʾt ʿāmāl hîʾ bəʿênāy ʿad-ʾābôʾ ʾel-miqdəšê-ʾēl ʾābînâ ləʾaḥărîtām"
      [ lexical "שְׁלוֹם רְשָׁעִים" "šəlôm rəšāʿîm"
          "Construct noun phrase (v. 3), direct object of the imperfect verb ʾerʾeh ('I see'), naming the untroubled ease of wrongdoers."
          ["well-being of the wicked", "peace of wrongdoers", "untroubled ease of the wicked"],
        lexical "עָמָל" "ʿāmāl"
          "Masculine singular predicate noun in the nominal clause ʿāmāl hîʾ bəʿênāy ('it was a wearisome burden in my eyes', v. 16; compare v. 5)."
          ["wearisome burden", "trouble", "painful toil"],
        lexical "אַחֲרִית" "ʾaḥărît"
          "Feminine singular noun with preposition lə- and 3rd masculine plural suffix (ləʾaḥărîtām, v. 17), object of the cohortative verb ʾābînâ ('I discerned')."
          ["final end", "aftermath", "latter outcome"] ]
      [ mtWitness "Psalm 73:1-17"
          "Quoted from vv. 2-3, 13, and 16-17. Minor Ketiv/Qere variants occur in v. 2 (nṭwy / nṭyw; špkh / špkw) and v. 16 (hwʾ / hyʾ) without changing the sense."
          "Stable Masoretic text.",
        witness "LXX (Psalm 72:1-17, Codices Sinaiticus, Vaticanus, and Alexandrinus)"
          "Numbered Psalm 72 in LXX; translates šəlôm rəšāʿîm as eirēnēn hamartōlōn ('peace of sinners', v. 3) and ləʾaḥărîtām as eis ta eschata autōn ('unto their final end', v. 17)."
          "Consistent early Greek witness." ]
      "First-person wisdom psalm of lament (Psalm of Asaph)"
      "The psalmist Asaph speaks in the first person before Israel (vv. 1, 15), recounting how watching wrongdoers live in ease nearly caused him to abandon integrity before he entered God's sanctuary.",

    otAnchor "SRC.CC.ECCL.9.11-12" "Ecclesiastes" "9:11-12"
      "Qoheleth observes under the sun that time and unforeseen occurrence befall swift, strong, and wise alike"
      "שַׁבְתִּי וְרָאֹה תַחַת־הַשֶּׁמֶשׁ כִּי לֹא לַקַּלִּים הַמֵּרוֹץ וְלֹא לַגִּבּוֹרִים הַמִּלְחָמָה וְגַם לֹא לַחֲכָמִים לֶחֶם וְגַם לֹא לַנְּבֹנִים עֹשֶׁר וְגַם לֹא לַיֹּדְעִים חֵן כִּי־עֵת וָפֶגַע יִקְרֶה אֶת־כֻּלָּם כִּי גַּם לֹא־יֵדַע הָאָדָם אֶת־עִתּוֹ"
      "šabtî wərāʾōh taḥat-haššemeš kî lōʾ laqqallîm hammērôṣ wəlōʾ laggibbôrîm hammilḥāmâ wəgam lōʾ laḥăkāmîm leḥem wəgam lōʾ lannəbōnîm ʿōšer wəgam lōʾ layyōdəʿîm ḥēn kî-ʿēt wāpegaʿ yiqreh ʾet-kullām kî gam lōʾ-yēdaʿ hāʾādām ʾet-ʿittô"
      [ lexical "עֵת וָפֶגַע" "ʿēt wāpegaʿ"
          "Feminine singular noun ʿēt ('time, juncture') joined with masculine singular noun pegaʿ ('occurrence, chance happening, unexpected encounter', v. 11), taking the singular verb yiqreh."
          ["time and chance", "time and occurrence", "juncture and unforeseen event"],
        lexical "קָרָה" "qārâ"
          "Qal imperfect 3rd masculine singular (yiqreh, v. 11) with direct object ʾet-kullām ('all of them')."
          ["befall", "happen to", "meet"],
        lexical "תַּחַת־הַשֶּׁמֶשׁ" "taḥat-haššemeš"
          "Prepositional phrase (v. 11) recurring throughout Qoheleth to specify life observable on earth."
          ["under the sun", "in earthly life", "in mortal experience"] ]
      [ mtWitness "Ecclesiastes 9:11-12"
          "Quoted from v. 11 and v. 12a. The finite verb followed by an infinitive absolute (šabtî wərāʾōh, 'I turned and saw') is a Late Biblical Hebrew construction characteristic of Qoheleth."
          "Consonantal and vocalized Hebrew are stable.",
        witness "LXX (Ecclesiastes 9:11-12, Codices Sinaiticus, Vaticanus, and Alexandrinus)"
          "Renders kî-ʿēt wāpegaʿ yiqreh ʾet-kullām as hoti kairos kai apantēma synantēsetai tois pasin autois ('for time and an unforeseen encounter shall meet all of them')."
          "Literal early Greek witness matching the Hebrew wording." ]
      "First-person wisdom observation"
      "Qoheleth speaks in the first person to mortal hearers 'under the sun', reporting what he has observed about speed, strength, wisdom, discernment, and skill in ordinary earthly outcomes."
  ]

/-- Thirty-four interpretive reading options (two per passage) recording
competing readings grounded in the Hebrew or Greek grammar, clause structure,
and manuscript witnesses. -/
def canonicalCompletionReadings : List ReadingOption :=
  [
    -- 1. 2 Kings 22:8-13
    { readingId := "R.CC.2KGS22.INSTITUTIONAL_REDISCOVERY_AUDIT"
      sourceId := "SRC.CC.2KGS.22.8-13"
      label := "Josiah treats the found scroll as an inherited written standard requiring prophetic inquiry"
      originalBasis := "Hilkiah reports sēper hattôrâ māṣāʾtî bəbêt YHWH ('I have found the scroll of the law in the house of YHWH'). Upon hearing its words read aloud, Josiah tears his garments and issues the plural imperative ləkû diršû ʾet-YHWH ('go, inquire of YHWH') concerning hassēper hannimṣāʾ hazzeh ('this scroll that was found'), sending officials to consult Huldah in vv. 14-20 rather than suppressing the text."
      formalParameterTag := "institutions.2kgs22.external_normative_audit_and_rediscovery"
      isContested := true },
    { readingId := "R.CC.2KGS22.DEUTERONOMIC_COMPOSITION_REFORM"
      sourceId := "SRC.CC.2KGS.22.8-13"
      label := "The narrative leaves open how old the scroll was and what portion of Deuteronomy it contained"
      originalBasis := "Verses 8-13 call the document only sēper hattôrâ ('the scroll of the law') without naming Moses, whereas 2 Chronicles 34:14 adds 'by the hand of Moses'. Because the text does not quote the scroll's contents directly and links its reading to Josiah's centralization measures in 2 Kings 23, readers debate whether the scroll was an older temple copy or a seventh-century BCE Deuteronomic draft compiled for that reform."
      formalParameterTag := "criticism.2kgs22.josianic_deuteronomic_composition_hypothesis"
      isContested := true },

    -- 2. 1 Chronicles 29:11-14
    { readingId := "R.CC.1CHR29.DERIVATIVE_STEWARDSHIP_ONTOLOGY"
      sourceId := "SRC.CC.1CHR.29.11-14"
      label := "All things in heaven and earth belong to YHWH so human gifts return what comes from his hand"
      originalBasis := "David fronts ləkā YHWH ('yours, YHWH') twice in v. 11 over heaven, earth, and hammamlākâ ('the kingdom'), then grounds voluntary giving (ləhitnaddēb) in the causal clause kî-mimməkā hakkōl ûmiyyādəkā nātannû lāk ('for from you is everything, and from your hand we have given to you'). Human ownership and capacity to give are traced directly to prior divine supply."
      formalParameterTag := "stewardship.1chr29.derivative_creaturely_fiduciary_ownership"
      isContested := true },
    { readingId := "R.CC.1CHR29.POSTEXILIC_TEMPLE_LEGITIMATION"
      sourceId := "SRC.CC.1CHR.29.11-14"
      label := "The prayer addresses temple contributions for a post-exilic audience rather than stating a general property theory"
      originalBasis := "Within 1 Chronicles 29:1-17 David speaks specifically after listing gold, silver, and stone gathered for the Jerusalem sanctuary. Because the Chronicler writes for post-exilic Judah rebuilding and sustaining temple worship, the exclamation mimməkā hakkōl can be read as public praise motivating temple offerings rather than a general account of property outside the temple setting."
      formalParameterTag := "history.1chr29.postexilic_temple_fundraising_legitimation"
      isContested := true },

    -- 3. 2 Chronicles 19:6-7
    { readingId := "R.CC.2CHR19.IMPARTIAL_JUDICIAL_INDEPENDENCE"
      sourceId := "SRC.CC.2CHR.19.6-7"
      label := "Judges answer to YHWH rather than human patrons and must refuse injustice, favoritism, and bribes"
      originalBasis := "Jehoshaphat contrasts lōʾ ləʾādām tišpəṭû ('not for a human do you judge') with kî laYHWH ('but for YHWH'), then grounds the charge in a causal kî clause stating that with YHWH there is no ʿawlâ ('injustice'), maśśōʾ pānîm ('lifting of faces'), or miqqaḥ-šōḥad ('taking of a bribe'). The syntax places judicial verdicts under divine accountability rather than human favor."
      formalParameterTag := "justice.2chr19.impartial_anti_bribery_judiciary"
      isContested := true },
    { readingId := "R.CC.2CHR19.ROYAL_CENTRALIZATION_IDEOLOGY"
      sourceId := "SRC.CC.2CHR.19.6-7"
      label := "The narrative frames local courts under royal appointment and a Jerusalem appellate bench"
      originalBasis := "In 2 Chronicles 19:5-11 the king himself stations judges in fortified cities and sets Levites, priests, and family heads in Jerusalem over disputed cases, echoing Deuteronomy 10:17 and 16:19. Read within that administrative setting, the speech binds local judges to crown-appointed oversight from Jerusalem as much as it forbids bribery."
      formalParameterTag := "history.2chr19.royal_priestly_judicial_centralization"
      isContested := true },

    -- 4. Ezra 1:1-4
    { readingId := "R.CC.EZRA1.PROVIDENTIAL_PERSIAN_ANCHORING"
      sourceId := "SRC.CC.EZRA.1.1-4"
      label := "The narrative dates the return to Cyrus's first year while attributing the king's action to YHWH"
      originalBasis := "Verse 1 anchors the edict in bišnat ʾaḥat ləkôreš melek pāras ('the first year of Cyrus king of Persia', 539/538 BCE) and states that YHWH hēʿîr ('stirred up') Cyrus's spirit to complete Jeremiah's word. The title ʾĕlōhê haššāmayim ('God of heaven') matches Persian-era Judean usage, and the policy of restoring local sanctuaries parallels the Cyrus Cylinder."
      formalParameterTag := "history.ezra1.persian_anchored_providential_repatriation"
      isContested := true },
    { readingId := "R.CC.EZRA1.JEWISH_ADAPTATION_IMPERIAL_DECREE"
      sourceId := "SRC.CC.EZRA.1.1-4"
      label := "The Hebrew proclamation reads as a Judean rendering of an imperial policy rather than a verbatim archive copy"
      originalBasis := "Ezra 1:2 quotes Cyrus in Hebrew naming YHWH directly as giver of all earthly kingdoms, whereas the Aramaic archival record in Ezra 6:3-5 records only building dimensions and treasury funding without that confession, and the Babylonian Cyrus Cylinder attributes Cyrus's conquest to Marduk. The wording in 1:2-4 may therefore represent a Judean public summary cast in Hebrew idiom."
      formalParameterTag := "criticism.ezra1.judean_literary_adaptation_of_edict"
      isContested := true },

    -- 5. Esther 4:13-16
    { readingId := "R.CC.ESTH4.VEILED_PROVIDENCE_AND_COURAGE"
      sourceId := "SRC.CC.ESTH.4.13-16"
      label := "Mordecai implies hidden divine help while insisting that Esther must still risk her life"
      originalBasis := "Mordecai states that if Esther keeps silent (haḥărēš taḥărîšî), rewaḥ wəhaṣṣālâ ('relief and deliverance') will arise mimmāqôm ʾaḥēr ('from another place'), and asks mî yôdēaʿ ('who knows') whether she reached royalty for such a time. Combined with the three-day fast in v. 16, many readers take 'another place' as an oblique allusion to God while Esther's resolve ʾābadtî ʾābādtî ('if I perish, I perish') requires costly human action."
      formalParameterTag := "agency.esth4.veiled_providence_and_courageous_intervention"
      isContested := true },
    { readingId := "R.CC.ESTH4.SECULAR_DIASPORA_AGENCY"
      sourceId := "SRC.CC.ESTH.4.13-16"
      label := "The Hebrew text leaves the source of relief unnamed and centers on human risk in a crisis"
      originalBasis := "MT Esther never mentions YHWH or ʾĕlōhîm, and mimmāqôm ʾaḥēr (LXX allothen, 'from elsewhere') can denote another human rescuer or unexpected political turn rather than an explicit divine title. Mordecai's open question mî yôdēaʿ ('who knows?') avoids claiming certainty about destiny, in contrast with the explicit prayers later added in Greek Esther."
      formalParameterTag := "criticism.esth4.non_theistic_diaspora_political_agency"
      isContested := true },

    -- 6. Joel 2:28-32 (MT 3:1-5)
    { readingId := "R.CC.JOEL2.UNIVERSAL_SPIRIT_DEMOCRATIZATION"
      sourceId := "SRC.CC.JOEL.2.28-32"
      label := "The oracle extends prophetic spirit across age, sex, and servitude and opens rescue to anyone who calls on YHWH"
      originalBasis := "YHWH declares ʾešpôk ʾet-rûḥî ʿal-kol-bāśār ('I will pour out my spirit upon all flesh'), explicitly naming sons, daughters, elders, youths, hāʿăbādîm ('male servants'), and haššəpāḥôt ('female servants'), then adds kōl ʾăšer-yiqrāʾ bəšēm YHWH yimmālēṭ ('everyone who calls on the name of YHWH shall escape'; LXX sōthēsetai). Acts 2:17-21 and Romans 10:13 read kol-bāśār and kōl broadly across peoples."
      formalParameterTag := "pneumatology.joel2.universal_spirit_and_salvation_democratization"
      isContested := true },
    { readingId := "R.CC.JOEL2.COVENANTAL_ZION_SCOPE"
      sourceId := "SRC.CC.JOEL.2.28-32"
      label := "Within Joel's immediate oracle the promise addresses every rank inside Judah and Jerusalem"
      originalBasis := "The 2nd-person plural suffixes in bənêkem ûbənôtêkem ('your sons and your daughters') address the Judahite hearers of Joel 2, and MT 3:5 locates the survivors on Mount Zion and in Jerusalem immediately before judgment against surrounding nations in MT 4:1-17. On this contextual reading, kol-bāśār means every age, sex, and servant class within Israel rather than foreign nations."
      formalParameterTag := "exegesis.joel2.intra_israel_zion_remnant_scope"
      isContested := true },

    -- 7. Obadiah 1:10-15
    { readingId := "R.CC.OBAD1.BYSTANDER_COMPLICITY_ETHIC"
      sourceId := "SRC.CC.OBAD.1.10-15"
      label := "Standing aloof and profiting during a neighbor's disaster counts Edom as one of the attackers"
      originalBasis := "Verse 11 pairs bəyôm ʿămādəkā minneged ('on the day you stood opposite') with the verdict gam-ʾattâ kəʾaḥad mēhem ('you also were like one of them'), followed in vv. 12-14 by gloating, looting, and handing over fugitives. Verse 15 states the proportional measure kaʾăšer ʿāśîtā yēʿāśeh lāk ('as you have done, it shall be done to you'), holding opportunistic onlookers equally liable with the invaders."
      formalParameterTag := "ethics.obad1.bystander_complicity_moral_accountability"
      isContested := true },
    { readingId := "R.CC.OBAD1.POST_586_NATIONAL_ORACLE"
      sourceId := "SRC.CC.OBAD.1.10-15"
      label := "The oracle voices a specific Judean indictment of Edom after Jerusalem's sack in 586 BCE"
      originalBasis := "Verse 10 opens with kinship language specific to Esau and Jacob (mēḥămas ʾāḥîkā yaʿăqōb, 'because of violence to your brother Jacob'), and vv. 11-14 recount concrete acts during a foreign siege of Jerusalem. Read strictly in its historical setting, the text pronounces judgment on a neighboring rival after 586 BCE rather than laying down a general rule for unrelated nations."
      formalParameterTag := "history.obad1.post_586_judean_edomite_political_polemic"
      isContested := true },

    -- 8. Nahum 1:3, 7
    { readingId := "R.CC.NAH1.PATIENCE_NONIMPUNITY_REFUGE"
      sourceId := "SRC.CC.NAH.1.3-7"
      label := "The hymn joins YHWH's slowness to anger with refusal to acquit the guilty and shelter in distress"
      originalBasis := "Verse 3 combines ʾerek ʾappayim ('slow to anger') with the emphatic Piel construction wənaqqēh lōʾ yənaqqeh ('by no means clearing [the guilty]'), while v. 7 adds ṭôb YHWH ləmāʿôz bəyôm ṣārâ wəyōdēaʿ ḥōsê bô ('good is YHWH, a stronghold in a day of distress, and he knows those who take refuge in him'). Taken together, patience does not cancel judgment on violent wrongdoers, and judgment accompanies care for the distressed."
      formalParameterTag := "theodicy.nah1.patience_nonimpunity_and_refuge_synthesis"
      isContested := true },
    { readingId := "R.CC.NAH1.SELECTIVE_VENGEANCE_THEOPHANY"
      sourceId := "SRC.CC.NAH.1.3-7"
      label := "Nahum quotes the judgment half of Exodus 34:6-7 while omitting its clauses on mercy and forgiveness"
      originalBasis := "Verse 2 repeats the participle nōqēm ('avenging') three times, and v. 3 borrows ʾerek ʾappayim and wənaqqēh lōʾ yənaqqeh from Exodus 34:6-7 while replacing 'abounding in steadfast love and faithfulness' with 'great in power' (gədol-kōaḥ). Compared with Jonah's quotation of the mercy clauses for Nineveh in Jonah 4:2, Nahum's selection highlights a sharp contrast between the two prophetic books."
      formalParameterTag := "criticism.nah1.selective_vengeance_tension_with_jonah"
      isContested := true },

    -- 9. Zephaniah 3:17
    { readingId := "R.CC.ZEPH3.PERSONAL_RELATIONAL_JOY"
      sourceId := "SRC.CC.ZEPH.3.17"
      label := "The verse portrays YHWH actively delighting, loving, and shouting with joy over his people"
      originalBasis := "Three finite verbs with YHWH as subject frame his stance toward Zion (2nd feminine singular): yāśîś ʿālayik bəśimḥâ ('he will rejoice over you with gladness'), yaḥărîš bəʾahăbātô ('he will be quiet in his love', or LXX 'renew you in his love'), and yāgîl ʿālayik bərinnâ ('he will exult over you with a ringing cry'). The grammar attributes personal affection and vocal delight directly to YHWH in her midst (bəqirbēk)."
      formalParameterTag := "theology.zeph3.personal_divine_relational_joy"
      isContested := true },
    { readingId := "R.CC.ZEPH3.COVENANTAL_ANTHROPOPATHIC_METAPHOR"
      sourceId := "SRC.CC.ZEPH.3.17"
      label := "The lyric uses poetic warrior and bridegroom figures to assure Jerusalem of restored favor"
      originalBasis := "Addressing a city as a woman (Daughter Zion, 3:14) and calling YHWH gibbôr yôšîaʿ ('a mighty warrior who saves') places the whole verse in heightened poetic imagery. Alongside the textual uncertainty between MT yaḥărîš ('be silent/quiet') and LXX kainiei ('renew'), readers can take the joy and shouting as figurative speech conveying secure restoration rather than literal human emotion in God."
      formalParameterTag := "theology.zeph3.anthropopathic_covenant_assurance_metaphor"
      isContested := true },

    -- 10. Haggai 2:6-9
    { readingId := "R.CC.HAG2.ESCHATOLOGICAL_SHAKING_UNSHAKABLE"
      sourceId := "SRC.CC.HAG.2.6-9"
      label := "The shaking of heaven and earth points to a final transformation and lasting peace beyond the rebuilt structure"
      originalBasis := "Verse 6 joins ʿôd ʾaḥat ('yet once more') with the fourfold object haššāmayim, hāʾāreṣ, hayyām, and heḥārābâ ('the heavens, the earth, the sea, and the dry land'), promising surpassing kābôd ('glory') and šālôm ('peace') in v. 9. Hebrews 12:26-27 quotes the LXX phrase eti hapax egō seisō ('yet once more I will shake') to read the single final shaking as revealing an unshakable kingdom."
      formalParameterTag := "eschatology.hag2.cosmic_shaking_and_unshakable_realm"
      isContested := true },
    { readingId := "R.CC.HAG2.PERSIAN_TEMPLE_PATRONAGE_ORACLE"
      sourceId := "SRC.CC.HAG.2.6-9"
      label := "In 520 BCE the oracle promises near-term upheaval that brings foreign wealth into the Second Temple"
      originalBasis := "MT includes the temporal phrase məʿaṭ hîʾ ('it is a little while', v. 6), pairs the plural verb ûbāʾû with collective ḥemdat kol-haggôyim (LXX ta eklekta, 'the choice things of all the nations', v. 7), and immediately adds in v. 8 'the silver is mine and the gold is mine'. Spoken directly to Zerubbabel and discouraged builders comparing the new structure to Solomon's temple (2:3), the promise addresses the physical temple's adornment and stability in the near future."
      formalParameterTag := "history.hag2.second_temple_material_tribute_oracle"
      isContested := true },

    -- 11. 2 John 7-11
    { readingId := "R.CC.2JOHN.INCARNATIONAL_SAFEGUARDING_BOUNDARY"
      sourceId := "SRC.CC.2JOHN.7-11"
      label := "The prohibition targets hosting and endorsing traveling teachers who deny Jesus Christ coming in flesh"
      originalBasis := "Verse 10 uses the conditional clause ei tis erchetai pros hymas ('if anyone comes to you') and the phrase eis oikian ('into a house'), language fitting visiting preachers seeking lodging and a meeting place. Verse 11 explains the ban on chairein ('greeting') through koinōnei tois ergois autou tois ponērois ('shares in his wicked deeds'), tying the restriction specifically to those who refuse to confess Iēsoun Christon erchomenon en sarki (v. 7)."
      formalParameterTag := "safeguarding.2john.incarnational_anti_deception_boundary"
      isContested := true },
    { readingId := "R.CC.2JOHN.SECTARIAN_SHUNNING_RISK"
      sourceId := "SRC.CC.2JOHN.7-11"
      label := "The blanket command not to receive or greet a dissenter leaves the boundary open to harsh social exclusion"
      originalBasis := "Verse 10 issues two direct present imperatives, mē lambanete auton eis oikian kai chairein autōi mē legete ('do not receive him into a house and do not say greetings to him'), and v. 7 labels the opponent ho planos kai ho antichristos ('the deceiver and the antichrist'). Because the text names no procedural limit on who counts as ho proagōn ('one who goes ahead', v. 9), readers note that the wording can be applied broadly to cut off ordinary social contact with dissenters."
      formalParameterTag := "criticism.2john.sectarian_shunning_abuse_risk"
      isContested := true },

    -- 12. Deuteronomy 23:15-16 (MT 23:16-17)
    { readingId := "R.CC.DEUT23.ANTI_EXTRADITION_SANCTUARY_LAW"
      sourceId := "SRC.CC.DEUT.23.15-16"
      label := "The statute forbids returning any escaped slave and grants free choice of residence without oppression"
      originalBasis := "MT states lōʾ-tasgîr ʿebed ʾel-ʾădōnāyw ('you shall not hand over a slave to his master') without qualifying ʿebed as foreign, then specifies bammāqôm ʾăšer-yibḥar ... baṭṭôb lô lōʾ tônennû ('in the place he chooses, where it is good for him; you shall not mistreat him'). Read plainly alongside Laws of Hammurabi §§15-20, which punish harboring a fugitive with death, the wording bars returning an escaped slave to a master."
      formalParameterTag := "ethics.deut23.anti_extradition_sanctuary_trajectory"
      isContested := true },
    { readingId := "R.CC.DEUT23.FOREIGN_FUGITIVE_LIMITED_SCOPE"
      sourceId := "SRC.CC.DEUT.23.15-16"
      label := "The law may protect only a slave fleeing from a foreign master into Israel while domestic servitude remains"
      originalBasis := "The clause ʾăšer-yinnāṣēl ʾēlêkā ('who escapes to you') uses 2nd singular address for Israel as a land ('in your midst, in one of your gates'), which rabbinic and other interpreters read as shelter for a slave fleeing from abroad. That narrower scope leaves intact the separate statutes permitting Israelite debt-service and foreign slaves in Exodus 21:2-11 and Leviticus 25:44-46."
      formalParameterTag := "criticism.deut23.foreign_fugitive_limited_legal_scope"
      isContested := true },

    -- 13. 1 Timothy 1:8-11
    { readingId := "R.CC.1TIM1.CATEGORICAL_CONDEMNATION_OF_SLAVE_TRADING"
      sourceId := "SRC.CC.1TIM.1.8-11"
      label := "Listing enslavers with murderers and perjurers declares the slave trade contrary to the gospel"
      originalBasis := "Verses 9-10 place andrapodistais ('enslavers / slave-traders') directly beside androphonois ('murderers'), pseustais ('liars'), and epiorkois ('perjurers'), then sum up the whole list as opposed to tēi hygiainousēi didaskaliai ('sound teaching') kata to euangelion ('according to the gospel', v. 11). Because andrapodistēs names one who seizes or sells enslaved human beings, the passage explicitly condemns the trade that supplies slavery."
      formalParameterTag := "ethics.1tim1.categorical_condemnation_of_enslavers"
      isContested := true },
    { readingId := "R.CC.1TIM1.ILLEGAL_KIDNAPPING_NOT_SYSTEMIC_ABOLITION"
      sourceId := "SRC.CC.1TIM.1.8-11"
      label := "In Greco-Roman law andrapodistēs targets unlawful kidnappers rather than legal household slaveholders"
      originalBasis := "In Attic and Roman-period Greek, andrapodistēs was the legal term for a kidnapper who stole free people or another owner's slaves (matching Roman plagium and Exodus 21:16), not for every master holding slaves under civil law. Because the same letter later instructs believing slaves and masters in 1 Timothy 6:1-2 without ordering emancipation, this reading confines v. 10 to unlawful kidnapping."
      formalParameterTag := "criticism.1tim1.kidnapping_scope_without_legal_abolition"
      isContested := true },

    -- 14. Deuteronomy 7:1-6
    { readingId := "R.CC.DEUT7.ANE_HYPERBOLE_AND_EXPULSION_IDIOM"
      sourceId := "SRC.CC.DEUT.7.1-6"
      label := "The bans on treaties, intermarriage, and altars point to driving out peoples and removing their worship sites"
      originalBasis := "Immediately after haḥărēm taḥărîm ʾōtām (v. 2), the speech forbids cutting a covenant (v. 2), forbids intermarriage (wəlōʾ titḥattēn bām, v. 3) lest their sons and daughters turn Israel to other gods (v. 4), orders tearing down altars and sacred poles (v. 5), and later speaks of driving out nations little by little (v. 22). Read alongside ancient Near Eastern warfare expressions, the surrounding clauses assume surviving populations and focus on ending Canaanite religious influence rather than literal total killing."
      formalParameterTag := "hermeneutics.deut7.ane_warfare_hyperbole_and_cultic_boundary"
      isContested := true },
    { readingId := "R.CC.DEUT7.LITERAL_CONQUEST_MORAL_TENSION"
      sourceId := "SRC.CC.DEUT.7.1-6"
      label := "The emphatic command to destroy without mercy carries literal killing force that creates acute moral conflict"
      originalBasis := "The infinitive absolute construction haḥărēm taḥărîm ('you shall surely devote to destruction') joined with wəlōʾ təḥonnēm ('and you shall not show them mercy'; LXX aphanismōi aphanieis ... oude mē eleēsēte) states a direct command of lethal destruction, matching the cognate usage of ḥrm on the Mesha Stele and the literal slaughter accounts in Joshua and 1 Samuel 15. Taken at plain lexical value, the command stands in sharp tension with commands of mercy and love of neighbor."
      formalParameterTag := "criticism.deut7.literal_herem_moral_tension"
      isContested := true },

    -- 15. Romans 13:1-7
    { readingId := "R.CC.ROM13.FUNCTIONAL_SERVANT_SCOPE_LIMIT"
      sourceId := "SRC.CC.ROM.13.1-7"
      label := "Calling the ruler God's servant for the good and invoking conscience places a moral limit on obedience"
      originalBasis := "Paul defines the magistrate as theou gar diakonos estin soi eis to agathon ('for he is God's servant to you for the good', v. 4), explains that rulers check evil rather than good (v. 3), and adds dia tēn syneidēsin ('because of conscience', v. 5). Together with the use of hypotassō rather than worship language, and read alongside Acts 5:29 and Revelation 13, these purpose clauses indicate that civil authority is subordinate to God and does not oblige doing evil."
      formalParameterTag := "politics.rom13.functional_servant_limited_mandate"
      isContested := true },
    { readingId := "R.CC.ROM13.DEFERENTIAL_STATE_ABSOLUTISM_RISK"
      sourceId := "SRC.CC.ROM.13.1-7"
      label := "The universal command to submit to existing authorities states no explicit exception for unjust regimes"
      originalBasis := "Verse 1 opens with pasa psychē exousiais hyperechousais hypotassesthō ('let every person be subject to governing authorities') and states categorically hai de ousai hypo theou tetagmenai eisin ('those that exist have been appointed by God'), without inserting a revolt or disobedience clause in vv. 1-7. Taken strictly on its own wording, the passage has repeatedly been read to require quiet submission even under unjust rulers."
      formalParameterTag := "criticism.rom13.state_absolutism_and_quietism_risk"
      isContested := true },

    -- 16. Psalms 73:1-17
    { readingId := "R.CC.PS73.HONEST_EMPIRICAL_LAMENT_AND_HORIZON"
      sourceId := "SRC.CC.PS.73.1-17"
      label := "The psalmist admits visible unfairness and finds perspective only by considering the final end in the sanctuary"
      originalBasis := "Asaph directly states šəlôm rəšāʿîm ʾerʾeh ('I see the well-being of the wicked', v. 3), confesses ʾak-rîq zikkîtî ləbābî ('surely in vain I kept my heart clean', v. 13), and calls the puzzle ʿāmāl hîʾ bəʿênāy ('a wearisome burden in my eyes', v. 16). The clause pivots on ʿad-ʾābôʾ ʾel-miqdəšê-ʾēl ʾābînâ ləʾaḥărîtām ('until I came into the sanctuaries of God; then I discerned their end', v. 17), shifting judgment from immediate ease to ultimate outcome without denying what he saw."
      formalParameterTag := "epistemics.ps73.honest_empirical_lament_and_long_horizon"
      isContested := true },
    { readingId := "R.CC.PS73.DEFERRED_RETRIBUTION_THEODICY_TENSION"
      sourceId := "SRC.CC.PS.73.1-17"
      label := "Appealing to an unseen later downfall leaves the present ease of wrongdoers unresolved in the meantime"
      originalBasis := "Verses 3-14 describe sustained observable ease for the wicked and daily affliction for the speaker, whereas v. 17 turns abruptly to ləʾaḥărîtām ('their end') and vv. 18-20 depict sudden future ruin. Because the psalm offers no immediate visible reversal in present life, readers note a persistent tension between present suffering and a deferred reckoning."
      formalParameterTag := "criticism.ps73.deferred_retribution_unverified_theodicy"
      isContested := true },

    -- 17. Ecclesiastes 9:11-12
    { readingId := "R.CC.ECCL9.ANTI_PROSPERITY_EMPIRICAL_REALISM"
      sourceId := "SRC.CC.ECCL.9.11-12"
      label := "Qoheleth denies that skill or wisdom guarantees earthly wealth or victory and notes human ignorance of timing"
      originalBasis := "Five parallel negated clauses deny automatic reward to the swift, the strong, the wise, the discerning, and the knowledgeable, giving the reason kî-ʿēt wāpegaʿ yiqreh ʾet-kullām ('for time and occurrence befall them all', v. 11) and adding lōʾ-yēdaʿ hāʾādām ʾet-ʿittô ('a human does not know his time', v. 12). Qualified by taḥat-haššemeš ('under the sun'), the text rules out reading visible wealth or success as a reliable measure of merit."
      formalParameterTag := "epistemics.eccl9.anti_prosperity_empirical_realism"
      isContested := true },
    { readingId := "R.CC.ECCL9.RADICAL_SKEPTICAL_CONTINGENCY"
      sourceId := "SRC.CC.ECCL.9.11-12"
      label := "Assigning all earthly outcomes to time and unforeseen chance sits in tension with regular moral reward"
      originalBasis := "The universal clause yiqreh ʾet-kullām ('befalls them all', v. 11) treats timing and chance (ʿēt wāpegaʿ) as leveling every human excellence alike, and v. 12 compares mortals to fish caught suddenly in an evil net and birds trapped in a snare. Read at face value, the passage challenges any expectation that earthly events distribute reward and punishment cleanly according to character."
      formalParameterTag := "criticism.eccl9.radical_chance_tension_with_providence"
      isContested := true }
  ]

/-- Every source ID in `canonicalCompletionSources` is non-empty and unique. -/
theorem canonicalCompletionSources_valid : sourceIdsValid canonicalCompletionSources = true := by
  decide

/-- Every reading in `canonicalCompletionReadings` has a unique non-empty ID and
resolves to a source in `canonicalCompletionSources`. -/
theorem canonicalCompletionReadings_valid :
    readingsValid canonicalCompletionSources canonicalCompletionReadings = true := by
  decide

/-- `canonicalCompletionSources` contains at least 17 primary Scripture anchors. -/
theorem canonicalCompletionSources_count : 17 ≤ canonicalCompletionSources.length := by
  decide

end DDF.Sources
