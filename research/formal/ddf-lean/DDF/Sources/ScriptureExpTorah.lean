import DDF.Sources.Schema

/-!
# Expanded Torah Scripture Sources and Multi-Sided Readings

Fifty-seven primary Hebrew Scripture anchors across Genesis, Exodus,
Leviticus, Numbers, and Deuteronomy, paired with explicit
multi-sided `ReadingOption` bridges.

The Hebrew excerpts follow the Westminster Leningrad Codex (BHS / WLC 4.20),
retaining vocalization and maqqef while omitting cantillation accents and
meteg. An ellipsis (`…`) marks omitted text between quoted clauses.
Transliteration marks aleph (`ʾ`) and ayin (`ʿ`), distinguishes `š` and `ś`,
and renders the Tetragrammaton as `YHWH`. Passage headings follow standard
English verse numbering; where Masoretic or Septuagint verse numbering
differs, the textual witness notes specify the exact Masoretic or Greek locus.
Variant witnesses note the Samaritan Pentateuch (SP), the Old Greek
Septuagint (LXX), and Dead Sea Scrolls (DSS) manuscripts where attested.
-/

namespace DDF.Sources

namespace InternalScriptureExpTorah

def hebrewSource (id title bookName passage originalText transliteration : String)
    (keyTerms : List LexicalTerm) (witnesses : List TextualWitness)
    (genre addresseeScope : String) : SourceRecord :=
  { id, title
    payload := .scripture {
      testament := "Old Testament"
      bookName, passage
      language := .hebrew
      originalText, transliteration, keyTerms, witnesses, genre, addresseeScope } }

def mtWitness (excerptVerses note : String)
    (stability : String := "Stable in the Leningrad Masoretic tradition.") : TextualWitness :=
  { editionOrManuscript := "Masoretic Text, Codex Leningradensis B19a (BHS / WLC 4.20)"
    variantNote := excerptVerses ++ ". " ++ note
    stability }

end InternalScriptureExpTorah
open InternalScriptureExpTorah

/-- Fifty-seven Torah passages across Genesis through Deuteronomy with their attested
Hebrew wording, lexical forms, textual witnesses, and historical addressees. -/
def se1TorahSources : List SourceRecord :=
  [
    hebrewSource "SRC.SE1.DEUT.30.1-10" "Return, gathering and circumcision of the heart" "Deuteronomy" "Deuteronomy 30:1-10"
      "וְהָיָה כִי־יָבֹאוּ עָלֶיךָ כָּל־הַדְּבָרִים הָאֵלֶּה הַבְּרָכָה וְהַקְּלָלָה אֲשֶׁר נָתַתִּי לְפָנֶיךָ וַהֲשֵׁבֹתָ אֶל־לְבָבֶךָ בְּכָל־הַגּוֹיִם אֲשֶׁר הִדִּיחֲךָ יְהוָה אֱלֹהֶיךָ שָׁמָּה׃ \
       וְשַׁבְתָּ עַד־יְהוָה אֱלֹהֶיךָ וְשָׁמַעְתָּ בְקֹלוֹ כְּכֹל אֲשֶׁר־אָנֹכִי מְצַוְּךָ הַיּוֹם אַתָּה וּבָנֶיךָ בְּכָל־לְבָבְךָ וּבְכָל־נַפְשֶׁךָ׃ \
       וְשָׁב יְהוָה אֱלֹהֶיךָ אֶת־שְׁבוּתְךָ וְרִחֲמֶךָ וְשָׁב וְקִבֶּצְךָ מִכָּל־הָעַמִּים אֲשֶׁר הֱפִיצְךָ יְהוָה אֱלֹהֶיךָ שָׁמָּה׃ \
       אִם־יִהְיֶה נִדַּחֲךָ בִּקְצֵה הַשָּׁמָיִם מִשָּׁם יְקַבֶּצְךָ יְהוָה אֱלֹהֶיךָ וּמִשָּׁם יִקָּחֶךָ׃ \
       וֶהֱבִיאֲךָ יְהוָה אֱלֹהֶיךָ אֶל־הָאָרֶץ אֲשֶׁר־יָרְשׁוּ אֲבֹתֶיךָ וִירִשְׁתָּהּ וְהֵיטִבְךָ וְהִרְבְּךָ מֵאֲבֹתֶיךָ׃ \
       וּמָל יְהוָה אֱלֹהֶיךָ אֶת־לְבָבְךָ וְאֶת־לְבַב זַרְעֶךָ לְאַהֲבָה אֶת־יְהוָה אֱלֹהֶיךָ בְּכָל־לְבָבְךָ וּבְכָל־נַפְשְׁךָ לְמַעַן חַיֶּיךָ׃ \
       וְנָתַן יְהוָה אֱלֹהֶיךָ אֵת כָּל־הָאָלוֹת הָאֵלֶּה עַל־אֹיְבֶיךָ וְעַל־שֹׂנְאֶיךָ אֲשֶׁר רְדָפוּךָ׃ \
       וְאַתָּה תָשׁוּב וְשָׁמַעְתָּ בְּקוֹל יְהוָה וְעָשִׂיתָ אֶת־כָּל־מִצְוֺתָיו אֲשֶׁר אָנֹכִי מְצַוְּךָ הַיּוֹם׃ \
       וְהוֹתִירְךָ יְהוָה אֱלֹהֶיךָ בְּכֹל ׀ מַעֲשֵׂה יָדֶךָ בִּפְרִי בִטְנְךָ וּבִפְרִי בְהֶמְתְּךָ וּבִפְרִי אַדְמָתְךָ לְטוֹבָה כִּי ׀ יָשׁוּב יְהוָה לָשׂוּשׂ עָלֶיךָ לְטוֹב כַּאֲשֶׁר־שָׂשׂ עַל־אֲבֹתֶיךָ׃ \
       כִּי תִשְׁמַע בְּקוֹל יְהוָה אֱלֹהֶיךָ לִשְׁמֹר מִצְוֺתָיו וְחֻקֹּתָיו הַכְּתוּבָה בְּסֵפֶר הַתּוֹרָה הַזֶּה כִּי תָשׁוּב אֶל־יְהוָה אֱלֹהֶיךָ בְּכָל־לְבָבְךָ וּבְכָל־נַפְשֶׁךָ׃"
      "ûmāl YHWH ʾĕlōhêkā ʾet-ləbābəkā"
      [⟨"מוּל", "mûl", "Qal third masculine singular וּמָל in v. 6. YHWH is the subject and the heart the direct object.", ["circumcise"]⟩]
      [⟨"Westminster Leningrad Codex 4.20, Open Scriptures Hebrew Bible (B19a)",
          "Pointed consonantal text of Deuteronomy 30:1-10. Cantillation and meteg omitted. The transliteration selects the focal clause.",
          "Text of the named edition."⟩]
      "Covenant address"
      "Moses addresses Israel concerning return to YHWH after dispersion.",

    hebrewSource "SRC.SE1.NUM.15.27-31" "Inadvertent sin and action with an uplifted hand" "Numbers" "Numbers 15:27-31"
      "וְאִם־נֶפֶשׁ אַחַת תֶּחֱטָא בִשְׁגָגָה וְהִקְרִיבָה עֵז בַּת־שְׁנָתָהּ לְחַטָּאת׃ \
       וְכִפֶּר הַכֹּהֵן עַל־הַנֶּפֶשׁ הַשֹּׁגֶגֶת בְּחֶטְאָה בִשְׁגָגָה לִפְנֵי יְהוָה לְכַפֵּר עָלָיו וְנִסְלַח לוֹ׃ \
       הָאֶזְרָח בִּבְנֵי יִשְׂרָאֵל וְלַגֵּר הַגָּר בְּתוֹכָם תּוֹרָה אַחַת יִהְיֶה לָכֶם לָעֹשֶׂה בִּשְׁגָגָה׃ \
       וְהַנֶּפֶשׁ אֲשֶׁר־תַּעֲשֶׂה ׀ בְּיָד רָמָה מִן־הָאֶזְרָח וּמִן־הַגֵּר אֶת־יְהוָה הוּא מְגַדֵּף וְנִכְרְתָה הַנֶּפֶשׁ הַהִוא מִקֶּרֶב עַמָּהּ׃ \
       כִּי דְבַר־יְהוָה בָּזָה וְאֶת־מִצְוָתוֹ הֵפַר הִכָּרֵת ׀ תִּכָּרֵת הַנֶּפֶשׁ הַהִוא עֲוֺנָה בָהּ׃"
      "bišgāgâ … bəyād rāmâ"
      [⟨"שְׁגָגָה", "šəgāgâ", "Feminine singular noun with preposition ב in v. 27. In v. 30 רָמָה agrees with יָד.", ["inadvertence"]⟩]
      [⟨"Westminster Leningrad Codex 4.20, Open Scriptures Hebrew Bible (B19a)",
          "Pointed consonantal text of Numbers 15:27-31. Cantillation and meteg omitted. The transliteration selects the focal clause.",
          "Text of the named edition."⟩]
      "Pentateuchal instruction"
      "The instructions distinguish offerings for individual error from defiant action by native or resident alien.",

    hebrewSource "SRC.SE1.NUM.3.7-8" "Levitical charge at the tent of meeting" "Numbers" "Numbers 3:7-8"
      "וְשָׁמְרוּ אֶת־מִשְׁמַרְתּוֹ וְאֶת־מִשְׁמֶרֶת כָּל־הָעֵדָה לִפְנֵי אֹהֶל מוֹעֵד לַעֲבֹד אֶת־עֲבֹדַת הַמִּשְׁכָּן׃ \
       וְשָׁמְרוּ אֶת־כָּל־כְּלֵי אֹהֶל מוֹעֵד וְאֶת־מִשְׁמֶרֶת בְּנֵי יִשְׂרָאֵל לַעֲבֹד אֶת־עֲבֹדַת הַמִּשְׁכָּן׃"
      "wəšāmərû ʾet-mišmartô … laʿăbōd ʾet-ʿăbōdat hammiškān"
      [⟨"מִשְׁמֶרֶת", "mišmeret", "Cognate object of וְשָׁמְרוּ. לַעֲבֹד introduces the service.", ["charge"]⟩]
      [⟨"Westminster Leningrad Codex 4.20, Open Scriptures Hebrew Bible (B19a)",
          "Pointed consonantal text of Numbers 3:7-8. Cantillation and meteg omitted. The transliteration selects the focal clause.",
          "Text of the named edition."⟩]
      "Pentateuchal instruction"
      "YHWH instructs Moses about the Levites' duties before Aaron.",

    hebrewSource "SRC.SE1.NUM.8.26" "Guard duty after regular Levitical service" "Numbers" "Numbers 8:26"
      "וְשֵׁרֵת אֶת־אֶחָיו בְּאֹהֶל מוֹעֵד לִשְׁמֹר מִשְׁמֶרֶת וַעֲבֹדָה לֹא יַעֲבֹד כָּכָה תַּעֲשֶׂה לַלְוִיִּם בְּמִשְׁמְרֹתָם׃"
      "lišmōr mišmeret waʿăbōdâ lōʾ yaʿăbōd"
      [⟨"שָׁמַר", "šāmar", "Infinitive construct לִשְׁמֹר with מִשְׁמֶרֶת as object.", ["keep watch"]⟩]
      [⟨"Westminster Leningrad Codex 4.20, Open Scriptures Hebrew Bible (B19a)",
          "Pointed consonantal text of Numbers 8:26. Cantillation and meteg omitted. The transliteration selects the focal clause.",
          "Text of the named edition."⟩]
      "Pentateuchal instruction"
      "Moses receives instructions on the work of Levites after the age specified in v. 25.",

    -- =========================================================================
    -- GENESIS (13)
    -- =========================================================================
    hebrewSource "SRC.SE1.GEN.2.1-3" "The seventh day blessed and sanctified"
      "Genesis" "Genesis 2:1-3"
      "וַיִּשְׁבֹּת בַּיּוֹם הַשְּׁבִיעִי מִכָּל־מְלַאכְתּוֹ אֲשֶׁר עָשָׂה … וַיְבָרֶךְ אֱלֹהִים אֶת־יוֹם הַשְּׁבִיעִי וַיְקַדֵּשׁ אֹתוֹ"
      "wayyišbōt bayyōm haššəbīʿī mikkol-məlaʾktō ʾăšer ʿāśāh … wayəbārek ʾĕlōhīm ʾet-yōm haššəbīʿī wayəqaddēš ʾōtō"
      [ ⟨"שָׁבַת", "šābat", "Qal wayyiqtol third masculine singular in 2:2 and Qal perfect in 2:3.",
          ["cease", "desist", "rest from work"]⟩,
        ⟨"מְלָאכָה", "məlāʾkāh", "Feminine singular noun with third masculine singular suffix, repeated three times in 2:2-3.",
          ["work", "craft", "undertaking"]⟩,
        ⟨"קָדַשׁ", "qādaš", "Piel wayyiqtol third masculine singular with the seventh day as its direct object.",
          ["sanctify", "set apart", "declare holy"]⟩ ]
      [ mtWitness "Genesis 2:2-3"
          "MT states in 2:2 that God finished his work on the seventh day before ceasing from all work.",
        ⟨"Samaritan Pentateuch and Septuagint (Old Greek), Genesis 2:2",
          "SP (הששי), LXX (ἐν τῇ ἡμέρᾳ τῇ ἕκτῃ), and the Peshitta read 'the sixth day' in 2:2a rather than 'the seventh day'.",
          "Ancient versional divergence on the day number in 2:2a."⟩ ]
      "Creation narrative and seventh-day etiology"
      "The narrator reports God finishing his work, ceasing on the seventh day, and blessing and setting apart that day at the close of the creation account.",

    hebrewSource "SRC.SE1.GEN.4.1-7" "YHWH's warning to Cain at the door"
      "Genesis" "Genesis 4:1-7"
      "הֲלוֹא אִם־תֵּיטִיב שְׂאֵת וְאִם לֹא תֵיטִיב לַפֶּתַח חַטָּאת רֹבֵץ וְאֵלֶיךָ תְּשׁוּקָתוֹ וְאַתָּה תִּמְשָׁל־בּוֹ"
      "hălōʾ ʾim-tēṭīb śəʾēt wəʾim lōʾ tēṭīb lappetaḥ ḥaṭṭāʾt rōbēṣ wəʾēleykā təšūqātō wəʾattāh timšol-bō"
      [ ⟨"חַטָּאת", "ḥaṭṭāʾt", "Feminine singular noun paired with the masculine singular participle rōbēṣ.",
          ["sin", "offense", "sin offering"]⟩,
        ⟨"רָבַץ", "rābaṣ", "Qal active participle masculine singular, used elsewhere of an animal lying down.",
          ["crouch", "lie down", "lurk"]⟩,
        ⟨"מָשַׁל", "māšal", "Qal imperfect second masculine singular governing bō, grammatically open between modal command and capability.",
          ["rule over", "master", "govern"]⟩ ]
      [ mtWitness "Genesis 4:7"
          "MT has compressed syntax and gender discord between feminine ḥaṭṭāʾt and masculine rōbēṣ.",
        ⟨"Septuagint (Old Greek), Genesis 4:7",
          "LXX reads 'if you offered rightly but did not divide rightly, did you not sin? Be still' (οὐκ, ἐὰν ὀρθῶς προσενέγκῃς, ὀρθῶς δὲ μὴ διέλῃς, ἥμαρτες; ἡσύχασον), construing the opening clause around ritual division.",
          "Substantial Greek divergence in 4:7."⟩ ]
      "Primeval narrative with direct divine speech"
      "YHWH addresses Cain directly after regarding Abel's offering and not Cain's, before Cain speaks to Abel in the field.",

    hebrewSource "SRC.SE1.GEN.6.1-4" "The sons of God, the daughters of humanity, and the Nephilim"
      "Genesis" "Genesis 6:1-4"
      "וַיִּרְאוּ בְנֵי־הָאֱלֹהִים אֶת־בְּנוֹת הָאָדָם כִּי טֹבֹת הֵנָּה … לֹא־יָדוֹן רוּחִי בָאָדָם לְעֹלָם … הַנְּפִלִים הָיוּ בָאָרֶץ בַּיָּמִים הָהֵם"
      "wayyirʾū bənē-hāʾĕlōhīm ʾet-bənōt hāʾādām kī ṭōbōt hēnnāh … lōʾ-yādōn rūḥī bāʾādām ləʿōlām … hannəpilīm hāyū bāʾāreṣ bayyāmīm hāhēm"
      [ ⟨"בְּנֵי־הָאֱלֹהִים", "bənē-hāʾĕlōhīm", "Plural construct phrase occurring also in Job 1:6 and 38:7.",
          ["sons of God", "divine beings", "heavenly assembly members"]⟩,
        ⟨"דוּן", "dūn", "Hapax Qal imperfect third masculine singular yādōn in 6:3, of disputed root and sense.",
          ["abide", "remain", "contend", "be humbled"]⟩,
        ⟨"נְפִלִים", "nəpilīm", "Masculine plural noun with definite article in 6:4, also attested in Numbers 13:33.",
          ["Nephilim", "fallen ones", "ancient giants"]⟩ ]
      [ mtWitness "Genesis 6:2-4"
          "MT has the rare verb yādōn and states that human days shall be one hundred and twenty years in 6:3.",
        ⟨"Septuagint (Old Greek) and Dead Sea Scrolls (4Q252), Genesis 6:2-4",
          "LXX translates bənē-hāʾĕlōhīm as 'sons of God' (Codex Alexandrinus reads 'angels of God'), yādōn as καταμείνῃ ('abide'), and nəpilīm as γίγαντες ('giants'). 4Q252 col. I applies the 120 years to the interval before the flood.",
          "Divergent ancient renderings of bənē-hāʾĕlōhīm and yādōn."⟩ ]
      "Primeval narrative and ancestral note"
      "The narrator reports unions between the sons of God and the daughters of humanity, followed by YHWH's declaration regarding his spirit in human flesh and a note on the Nephilim.",

    hebrewSource "SRC.SE1.GEN.9.20-27" "Noah's drunkenness, Ham's act, and the curse on Canaan"
      "Genesis" "Genesis 9:20-27"
      "וַיַּרְא חָם אֲבִי כְנַעַן אֵת עֶרְוַת אָבִיו … וַיֹּאמֶר אָרוּר כְּנָעַן עֶבֶד עֲבָדִים יִהְיֶה לְאֶחָיו"
      "wayyarʾ ḥām ʾăbī kənaʿan ʾēt ʿerwat ʾābīw … wayyōʾmer ʾārūr kənāʿan ʿebed ʿăbādīm yihyeh ləʾeḥāw"
      [ ⟨"עֶרְוָה", "ʿerwāh", "Feminine singular construct before ʾābīw; used for bodily nakedness and, in Leviticus 18, sexual idioms.",
          ["nakedness", "exposure", "shameful uncovering"]⟩,
        ⟨"אָרַר", "ʾārar", "Qal passive participle masculine singular ʾārūr spoken by Noah rather than YHWH.",
          ["cursed", "placed under a ban"]⟩,
        ⟨"עֶבֶד עֲבָדִים", "ʿebed ʿăbādīm", "Construct phrase pairing singular and plural forms to express lowest servitude.",
          ["slave of slaves", "lowest servant"]⟩ ]
      [ mtWitness "Genesis 9:22, Genesis 9:25"
          "MT names Canaan (כְּנָעַן) as the object of Noah's curse in 9:25, 26, and 27, rather than Ham.",
        ⟨"Septuagint (Old Greek) and Dead Sea Scrolls (4Q252), Genesis 9:25",
          "The oldest LXX witnesses read Χανααν in 9:25 (only a few late Greek manuscripts substitute Ham). 4Q252 col. II notes that Noah cursed Canaan because God had blessed Ham in 9:1.",
          "Stable naming of Canaan across earliest witnesses."⟩ ]
      "Post-flood family narrative and poetic oracle"
      "Noah wakes from wine, learns what his youngest son did, and speaks poetic sayings concerning Canaan, Shem, and Japheth.",

    hebrewSource "SRC.SE1.GEN.14.18-20" "Melchizedek blesses Abram in the name of El Elyon"
      "Genesis" "Genesis 14:18-20"
      "וּמַלְכִּי־צֶדֶק מֶלֶךְ שָׁלֵם הוֹצִיא לֶחֶם וָיָיִן וְהוּא כֹהֵן לְאֵל עֶלְיוֹן … בָּרוּךְ אַבְרָם לְאֵל עֶלְיוֹן קֹנֵה שָׁמַיִם וָאָרֶץ … וַיִּתֶּן־לוֹ מַעֲשֵׂר מִכֹּל"
      "ūmalkī-ṣedeq melek šālēm hōṣīʾ leḥem wāyāyin wəhūʾ kōhēn ləʾēl ʿelyōn … bārūk ʾabrām ləʾēl ʿelyōn qōnēh šāmayim wāʾāreṣ … wayyitten-lō maʿăśēr mikkōl"
      [ ⟨"כֹּהֵן", "kōhēn", "Masculine singular predicate noun, the first occurrence of the title priest in Genesis.",
          ["priest", "cultic mediator"]⟩,
        ⟨"אֵל עֶלְיוֹן", "ʾēl ʿelyōn", "Divine title combining ʾēl and ʿelyōn; Abram joins YHWH to this title in 14:22.",
          ["God Most High", "El Elyon"]⟩,
        ⟨"קָנָה", "qānāh", "Qal active participle construct qōnēh, used in Hebrew for both creating and acquiring.",
          ["creator", "maker", "possessor"]⟩ ]
      [ mtWitness "Genesis 14:18-20"
          "MT leaves the grammatical subject of wayyitten-lō ('and he gave him a tenth') unexpressed in 14:20.",
        ⟨"Genesis Apocryphon (1QapGen col. XXII) and Septuagint, Genesis 14:19-20",
          "LXX renders qōnēh as ὃς ἔκτισεν ('who created') and retains the implicit subject in 14:20; 1QapGen explicitly identifies Abram as the one giving the tithe.",
          "Stable base wording with syntactic ambiguity in 14:20."⟩ ]
      "Ancestral narrative and priestly blessing"
      "Melchizedek, king of Salem, brings out bread and wine to Abram after his rescue of Lot and speaks a blessing in the name of El Elyon.",

    hebrewSource "SRC.SE1.GEN.16.1-14" "Hagar's flight, return directive, and naming of El-Roi"
      "Genesis" "Genesis 16:1-14"
      "שׁוּבִי אֶל־גְּבִרְתֵּךְ וְהִתְעַנִּי תַּחַת יָדֶיהָ … כִּי־שָׁמַע יְהוָה אֶל־עָנְיֵךְ … וַתִּקְרָא שֵׁם־יְהוָה הַדֹּבֵר אֵלֶיהָ אַתָּה אֵל רֳאִי"
      "šūbī ʾel-gəbirtēk wəhitʿannī taḥat yādeyhā … kī-šāmaʿ YHWH ʾel-ʿonyēk … wattiqrāʾ šēm-YHWH haddōbēr ʾēleyhā ʾattāh ʾēl rŏʾī"
      [ ⟨"עָנָה", "ʿānāh", "Piel in 16:6 ('afflict'), Hithpael imperative feminine singular hitʿannī in 16:9 ('humble yourself'), and noun ʿŏnī in 16:11 ('affliction').",
          ["afflict", "humble oneself", "submit under harsh treatment"]⟩,
        ⟨"אֵל רֳאִי", "ʾēl rŏʾī", "Divine title spoken by Hagar, vocalized in MT as noun rŏʾī ('seeing') alongside participle rōʾī in 16:13b.",
          ["God of seeing", "God who sees me"]⟩,
        ⟨"שָׁמַע", "šāmaʿ", "Qal perfect third masculine singular explaining the child's name Ishmael (yišmāʿēʾl).",
          ["hear", "heed", "attend to affliction"]⟩ ]
      [ mtWitness "Genesis 16:9, Genesis 16:11, Genesis 16:13"
          "MT vocalizes rŏʾī (seeing/vision) in 16:13a and rōʾī (one who sees me) in 16:13b.",
        ⟨"Septuagint (Old Greek), Genesis 16:13",
          "LXX translates σὺ ὁ θεὸς ὁ ἐπιδών με ('you are the God who looked upon me'), vocalizing the first form participially.",
          "Minor vocalization difference in a well-attested text."⟩ ]
      "Ancestral household narrative and wilderness encounter"
      "The messenger of YHWH speaks to Hagar, Sarai's fleeing Egyptian servant, beside a spring in the wilderness, and Hagar names YHWH who spoke to her.",

    hebrewSource "SRC.SE1.GEN.17.1-8" "El Shaddai promises Abram an enduring covenant"
      "Genesis" "Genesis 17:1-8"
      "אֲנִי־אֵל שַׁדַּי הִתְהַלֵּךְ לְפָנַי וֶהְיֵה תָמִים … וַהֲקִמֹתִי אֶת־בְּרִיתִי בֵּינִי וּבֵינֶךָ … לִבְרִית עוֹלָם"
      "ʾănī-ʾēl šadday hithallēk ləpānay wehəyēh tāmīm … wahăqimōtī ʾet-bərītī bēnī ūbēnekā … librīt ʿōlām"
      [ ⟨"אֵל שַׁדַּי", "ʾēl šadday", "Divine title following the independent first-person pronoun in v. 1.",
          ["El Shaddai", "God Almighty (traditional rendering)"]⟩,
        ⟨"קוּם", "qūm", "Hiphil first singular with prefixed waw in v. 7, governing 'my covenant'.",
          ["establish", "confirm", "uphold"]⟩,
        ⟨"בְּרִית", "bərīt", "Feminine singular noun with a first singular suffix and again in construct with ʿōlām in v. 7.",
          ["covenant", "binding commitment"]⟩ ]
      [ mtWitness "Genesis 17:1, 7" "The narrator names YHWH in v. 1. The speaker calls himself El Shaddai and establishes his covenant with Abram and his descendants.",
        ⟨"Septuagint (Old Greek), Genesis 17:1", "Greek ἐγώ εἰμι ὁ θεός σου renders the self-identification as 'I am your God'.",
          "The Greek expresses the relationship with σου and gives no separate equivalent for šadday."⟩ ]
      "Ancestral appearance and covenant speech"
      "YHWH addresses Abram, gives him the name Abraham, and promises descendants and the land of Canaan.",

    hebrewSource "SRC.SE1.GEN.19.1-14" "The men of Sodom at Lot's door and Lot's offer"
      "Genesis" "Genesis 19:1-14"
      "כָּל־הָעָם מִקָּצֶה … הוֹצִיאֵם אֵלֵינוּ וְנֵדְעָה אֹתָם … הִנֵּה־נָא לִי שְׁתֵּי בָנוֹת אֲשֶׁר לֹא־יָדְעוּ אִישׁ אוֹצִיאָה־נָּא אֶתְהֶן אֲלֵיכֶם … הָאֶחָד בָּא־לָגוּר וַיִּשְׁפֹּט שָׁפוֹט"
      "kol-hāʿām miqqāṣeh … hōṣīʾēm ʾēlēnū wənēdəʿāh ʾōtām … hinnēh-nāʾ lī šətē bānōt ʾăšer lōʾ-yādəʿū ʾīš ʾōṣīʾāh-nāʾ ʾethen ʾălēkem … hāʾeḥād bāʾ-lāgūr wayyišpōṭ šāpōṭ"
      [ ⟨"יָדַע", "yādaʿ", "Qal cohortative first plural wənēdəʿāh in 19:5 alongside the idiom lōʾ-yādəʿū ʾīš ('have not known a man') in 19:8.",
          ["know", "have sexual intercourse with", "violate"]⟩,
        ⟨"גּוּר", "gūr", "Qal infinitive construct lāgūr in 19:9, used by the crowd to describe Lot's status as a resident outsider.",
          ["sojourn", "live as a resident outsider"]⟩,
        ⟨"קָצֶה", "qāṣeh", "Prepositional phrase miqqāṣeh in 19:4 stating that all the people of the town surrounded the house.",
          ["from every quarter", "without exception", "to the last man"]⟩ ]
      [ mtWitness "Genesis 19:4-5, Genesis 19:8-9"
          "MT sets the gathering of all Sodom's men beside Lot's offer of his daughters and the crowd's rebuke of Lot as a resident outsider.",
        ⟨"Septuagint (Old Greek), Genesis 19:5, Genesis 19:9",
          "LXX renders wənēdəʿāh as ἵνα συγγενώμεθα αὐτοῖς ('so that we may have intercourse with them') and renders lāgūr with παροικεῖν ('to dwell as an alien').",
          "Stable textual witness across MT, SP, and LXX."⟩ ]
      "Hospitality narrative and city judgment account"
      "Two messengers lodge in Lot's house in Sodom; the men of the city surround the door, Lot speaks to them, and the messengers pull Lot inside and warn his household.",

    hebrewSource "SRC.SE1.GEN.21.8-21" "Hagar and Ishmael sent away and heard in the wilderness"
      "Genesis" "Genesis 21:8-21"
      "כֹּל אֲשֶׁר תֹּאמַר אֵלֶיךָ שָׂרָה שְׁמַע בְּקֹלָהּ כִּי בְיִצְחָק יִקָּרֵא לְךָ זָרַע … וַיִּשְׁמַע אֱלֹהִים אֶת־קוֹל הַנַּעַר … כִּי־שָׁמַע אֱלֹהִים אֶל־קוֹל הַנַּעַר בַּאֲשֶׁר הוּא־שָׁם … כִּי־לְגוֹי גָּדוֹל אֲשִׂימֶנּוּ"
      "kōl ʾăšer tōʾmar ʾēleykā śārāh šəmaʿ bəqōlāh kī bəyiṣḥāq yiqqārēʾ ləkā zāraʿ … wayyišmaʿ ʾĕlōhīm ʾet-qōl hannaʿar … kī-šāmaʿ ʾĕlōhīm ʾel-qōl hannaʿar baʾăšer hūʾ-šām … kī-ləgōy gādōl ʾăśīmennū"
      [ ⟨"צָחַק", "ṣāḥaq", "Piel participle məṣaḥēq in 21:9, sharing the root of Isaac's name; its gloss ranges across playing, laughing, and mocking.",
          ["laugh", "play", "jest", "mock"]⟩,
        ⟨"שָׁמַע", "šāmaʿ", "Qal verb used in 21:12 (listen to Sarah) and twice in 21:17 (God hears the voice of the boy).",
          ["hear", "heed", "respond to a cry"]⟩,
        ⟨"גּוֹי גָּדוֹל", "gōy gādōl", "Noun phrase used earlier in Genesis 12:2 and spoken of Ishmael in 21:18.",
          ["great nation", "populous people"]⟩ ]
      [ mtWitness "Genesis 21:12, Genesis 21:17-18"
          "MT states that Hagar wept in 21:16, yet states in 21:17 that God heard the voice of the boy (qōl hannaʿar).",
        ⟨"Septuagint (Old Greek), Genesis 21:9, Genesis 21:16",
          "LXX adds 'with Isaac her son' after məṣaḥēq in 21:9 and makes the child weep in 21:16, aligning 21:16 with 21:17.",
          "Early Greek expansion in 21:9 and subject shift in 21:16."⟩ ]
      "Household dismissal and wilderness rescue narrative"
      "Sarah addresses Abraham, God speaks to Abraham regarding Sarah's demand and Ishmael's future, and God's messenger calls to Hagar in the wilderness of Beersheba.",

    hebrewSource "SRC.SE1.GEN.28.10-22" "Jacob's dream at Bethel and the gate of heaven"
      "Genesis" "Genesis 28:10-22"
      "וְהִנֵּה סֻלָּם מֻצָּב אַרְצָה וְרֹאשׁוֹ מַגִּיעַ הַשָּׁמָיְמָה … אָכֵן יֵשׁ יְהוָה בַּמָּקוֹם הַזֶּה וְאָנֹכִי לֹא יָדָעְתִּי … בֵּית אֱלֹהִים וְזֶה שַׁעַר הַשָּׁמָיִם"
      "wəhinnēh sullām muṣṣāb ʾarṣāh wərōʾšō maggīaʿ haššāmāyəmāh … ʾākēn yēš YHWH bammāqōm hazzeh wəʾānōkī lōʾ yādāʿtī … bēt ʾĕlōhīm wəzeh šaʿar haššāmayim"
      [ ⟨"סֻלָּם", "sullām", "Masculine singular hapax legomenon denoting a stairway, ramp, or ladder set on the earth.",
          ["stairway", "ramp", "ladder"]⟩,
        ⟨"מַלְאָךְ", "malʾāk", "Masculine plural construct malʾăkē ʾĕlōhīm in 28:12 ascending and descending on the stairway.",
          ["messenger", "angel"]⟩,
        ⟨"שַׁעַר הַשָּׁמַיִם", "šaʿar haššāmayim", "Construct phrase spoken by Jacob on waking to describe the place.",
          ["gate of heaven", "portal of the sky"]⟩ ]
      [ mtWitness "Genesis 28:12, Genesis 28:16-17"
          "MT's preposition ʿālāw in 28:13 is grammatically open between YHWH standing 'upon it' (the stairway) or 'beside him' (Jacob).",
        ⟨"Septuagint (Old Greek), Genesis 28:12-13",
          "LXX renders sullām as κλίμαξ ('ladder/stairway') and resolves ʿālāw in 28:13 as ἐπ’ αὐτῆς ('upon it').",
          "Stable textual tradition with minor pronominal resolution."⟩ ]
      "Dream narrative and vow at a sanctuary site"
      "YHWH speaks the ancestral promise to Jacob alone in a dream at Luz, and Jacob wakes to name the place Bethel and swear a conditional vow.",

    hebrewSource "SRC.SE1.GEN.32.22-32" "Jacob wrestles until daybreak and receives the name Israel"
      "Genesis" "Genesis 32:22-32"
      "וַיֵּאָבֵק אִישׁ עִמּוֹ עַד עֲלוֹת הַשָּׁחַר … כִּי אִם־יִשְׂרָאֵל כִּי־שָׂרִיתָ עִם־אֱלֹהִים וְעִם־אֲנָשִׁים וַתּוּכָל … כִּי־רָאִיתִי אֱלֹהִים פָּנִים אֶל־פָּנִים וַתִּנָּצֵל נַפְשִׁי"
      "wayyēʾābēq ʾīš ʿimmō ʿad ʿălōt haššāḥar … kī ʾim-yiśrāʾēl kī-śārītā ʿim-ʾĕlōhīm wəʿim-ʾănāšīm wattūkāl … kī-rāʾītī ʾĕlōhīm pānīm ʾel-pānīm wattinnāṣēl napšī"
      [ ⟨"אָבַק", "ʾābaq", "Niphal wayyiqtol hapax verb punning on Jabbok (yabbōq) and Jacob (yaʿăqōb).",
          ["wrestle", "grapple in the dust"]⟩,
        ⟨"שָׂרָה", "śārāh", "Qal perfect second masculine singular śārītā, giving the narrative etymology of Israel.",
          ["strive", "contend", "persevere in struggle"]⟩,
        ⟨"פָּנִים אֶל־פָּנִים", "pānīm ʾel-pānīm", "Idiomatic expression of unmediated encounter grounding the place-name Peniel.",
          ["face to face", "in direct presence"]⟩ ]
      [ mtWitness "Genesis 32:25, Genesis 32:29, Genesis 32:31 (MT 32:23-33)"
          "English 32:22-32 corresponds to MT 32:23-33. The opponent is called ʾīš ('man') in MT 32:25 and linked with ʾĕlōhīm in MT 32:29 and 32:31.",
        ⟨"Septuagint (Old Greek) and Hosea 12:4-5, Genesis 32:28",
          "LXX renders śārītā as ἐνίσχυσας ('you have been strong with God'). Hosea 12:4-5 refers to the struggle using both ʾĕlōhīm and malʾāk ('messenger/angel').",
          "Stable wording in Genesis 32, alongside the later reference in Hosea 12:4-5."⟩ ]
      "Night-struggle narrative and naming etiology"
      "Alone by the ford of the Jabbok before meeting Esau, Jacob wrestles an unnamed opponent who blesses him and renames him Israel.",

    hebrewSource "SRC.SE1.GEN.34.1-31" "Dinah at Shechem, the brothers' slaughter, and Jacob's complaint"
      "Genesis" "Genesis 34:1-31"
      "וַיִּקַּח אֹתָהּ וַיִּשְׁכַּב אֹתָהּ וַיְעַנֶּהָ … כִּי־נְבָלָה עָשָׂה בְיִשְׂרָאֵל … עֲכַרְתֶּם אֹתִי לְהַבְאִישֵׁנִי בְּיֹשֵׁב הָאָרֶץ … וַיֹּאמְרוּ הַכְזוֹנָה יַעֲשֶׂה אֶת־אֲחוֹתֵנוּ"
      "wayyiqqaḥ ʾōtāh wayyiškab ʾōtāh wayəʿannehā … kī-nəbālāh ʿāśāh bəyiśrāʾēl … ʿăkartem ʾōtī ləhabʾīšēnī bəyōšēb hāʾāreṣ … wayyōʾmərū hakəzōnāh yaʿăśeh ʾet-ʾăḥōtēnū"
      [ ⟨"עָנָה", "ʿānāh", "Piel wayyiqtol with feminine object suffix in 34:2, denoting humiliation or forced sexual intercourse.",
          ["violate", "humiliate", "subjugate"]⟩,
        ⟨"נְבָלָה", "nəbālāh", "Feminine singular noun used in 34:7 by Jacob's sons for a social outrage.",
          ["outrage", "disgraceful folly", "gross violation"]⟩,
        ⟨"עָכַר", "ʿākar", "Qal perfect second masculine plural spoken by Jacob in 34:30 to Simeon and Levi.",
          ["bring trouble upon", "ruin", "make odious"]⟩ ]
      [ mtWitness "Genesis 34:2, Genesis 34:7, Genesis 34:30-31"
          "MT records no speech by Dinah and no closing narrator verdict; Genesis 49:5-7 later includes Jacob's dying words condemning Simeon and Levi's violent anger.",
        ⟨"Septuagint (Old Greek), Genesis 34:2, Genesis 34:31",
          "LXX translates wayəʿannehā as ἐταπείνωσεν αὐτήν ('humbled her') and retains the brothers' closing question.",
          "Stable wording across MT, SP, and LXX."⟩ ]
      "Ancestral household conflict and vengeance narrative"
      "Shechem takes Dinah; Jacob's sons negotiate deceitfully with Hamor and Shechem; Simeon and Levi kill the town's men; Jacob rebukes them and they answer him.",

    hebrewSource "SRC.SE1.GEN.38.1-26" "Tamar, the levirate duty, and Judah's public admission"
      "Genesis" "Genesis 38:1-26"
      "הוֹצִיאוּהָ וְתִשָּׂרֵף … וַיַּכֵּר יְהוּדָה וַיֹּאמֶר צָדְקָה מִמֶּנִּי כִּי־עַל־כֵּן לֹא־נְתַתִּיהָ לְשֵׁלָה בְנִי"
      "hōṣīʾūhā wətiśśārēp … wayyakkēr yəhūdāh wayyōʾmer ṣādəqāh mimmennī kī-ʿal-kēn lōʾ-nətattīhā ləšēlāh bənī"
      [ ⟨"צָדַק", "ṣādaq", "Qal perfect third feminine singular followed by comparative min, spoken by Judah in 38:26.",
          ["be in the right", "be more righteous than", "be vindicated"]⟩,
        ⟨"יָבַם", "yābam", "Piel imperative yabbēm in 38:8 naming the duty to raise offspring for a deceased brother.",
          ["perform levirate marriage duty"]⟩,
        ⟨"נָכַר", "nākar", "Hiphil wayyiqtol wayyakkēr in 38:26, the same recognition verb used over Joseph's garment in 37:32-33.",
          ["recognize", "identify", "acknowledge"]⟩ ]
      [ mtWitness "Genesis 38:24, Genesis 38:26"
          "MT sets Judah's order to burn Tamar in 38:24 right before his admission in 38:26 upon recognizing his signet, cord, and staff.",
        ⟨"Septuagint (Old Greek), Genesis 38:26",
          "LXX reads δεδικαίωται Θαμαρ ἢ ἐγώ ('Tamar has been justified rather than I'), supplying Tamar's name explicitly.",
          "Stable core text across MT, SP, and LXX."⟩ ]
      "Ancestral family custom narrative"
      "Judah orders judgment on his widowed daughter-in-law Tamar, then retracts it when she displays his pledges and identifies him as the owner.",

    -- =========================================================================
    -- EXODUS (11)
    -- =========================================================================
    hebrewSource "SRC.SE1.EXOD.1.15-21" "Shiphrah and Puah disobey the king's order to kill newborn boys"
      "Exodus" "Exodus 1:15-21"
      "וַתִּירֶאןָ הַמְיַלְּדֹת אֶת־הָאֱלֹהִים וְלֹא עָשׂוּ כַּאֲשֶׁר דִּבֶּר אֲלֵיהֶן מֶלֶךְ מִצְרָיִם וַתְּחַיֶּיןָ אֶת־הַיְלָדִים … וַיֵּיטֶב אֱלֹהִים לַמְיַלְּדֹת"
      "wattīreʾnā hamyallədōt ʾet-hāʾĕlōhīm wəlōʾ ʿāśū kaʾăšer dibber ʾălēhen melek miṣrāyim wattəḥayyeynā ʾet-hayəlādīm … wayyēṭeb ʾĕlōhīm lamyallədōt"
      [ ⟨"יָרֵא", "yārēʾ", "Qal wayyiqtol third feminine plural wattīreʾnā governing ʾet-hāʾĕlōhīm as the stated reason for their refusal.",
          ["fear", "revere", "stand in awe of"]⟩,
        ⟨"חָיָה", "ḥāyāh", "Piel wayyiqtol third feminine plural wattəḥayyeynā in 1:17, repeated in 1:18.",
          ["let live", "preserve alive", "save"]⟩,
        ⟨"יָטַב", "yāṭab", "Hiphil wayyiqtol third masculine singular wayyēṭeb reporting that God dealt well with the midwives.",
          ["deal well with", "benefit", "reward"]⟩ ]
      [ mtWitness "Exodus 1:17, Exodus 1:20"
          "MT names the two midwives while leaving Pharaoh unnamed; the phrase lamyallədōt hāʿibriyyōt in 1:15 can be read either as 'Hebrew midwives' or 'midwives to the Hebrew women'.",
        ⟨"Septuagint (Old Greek), Exodus 1:15, Exodus 1:17",
          "LXX reads ταῖς μαίαις τῶν Ἑβραίων ('the midwives of the Hebrews') in 1:15 and confirms their God-fearing refusal in 1:17.",
          "Stable wording with minor ethnic-genitive ambiguity in 1:15."⟩ ]
      "Oppression narrative and refusal of a royal decree"
      "The king of Egypt commands the midwives Shiphrah and Puah to kill newborn Hebrew boys; they let the boys live, answer the king, and receive households from God.",

    hebrewSource "SRC.SE1.EXOD.4.10-21" "Moses' speech objection and the foretelling of Pharaoh's hardened heart"
      "Exodus" "Exodus 4:10-21"
      "כִּי כְבַד־פֶּה וּכְבַד לָשׁוֹן אָנֹכִי … מִי שָׂם פֶּה לָאָדָם … הֲלֹא אָנֹכִי יְהוָה … וַאֲנִי אֲחַזֵּק אֶת־לִבּוֹ וְלֹא יְשַׁלַּח אֶת־הָעָם"
      "kī kəbad-peh ūkəbad lāšōn ʾānōkī … mī śām peh lāʾādām … hălōʾ ʾānōkī YHWH … waʾănī ʾăḥazzēq ʾet-libbō wəlōʾ yəšallaḥ ʾet-hāʿām"
      [ ⟨"כָּבֵד", "kābēd", "Construct adjective kəbad modifying mouth and tongue in 4:10, the same root used later for Pharaoh's heavy heart.",
          ["heavy", "slow", "impeded"]⟩,
        ⟨"חָזַק", "ḥāzaq", "Piel imperfect first singular ʾăḥazzēq in 4:21, one of three Hebrew roots used for hardening Pharaoh's heart.",
          ["strengthen", "make resolute", "harden"]⟩,
        ⟨"לֵב", "lēb", "Masculine singular noun denoting seat of will, discernment, and resolve.",
          ["heart", "will", "mind"]⟩ ]
      [ mtWitness "Exodus 4:10-11, Exodus 4:21"
          "MT places the first divine announcement of hardening (ʾăḥazzēq ʾet-libbō) before Moses arrives in Egypt.",
        ⟨"Septuagint (Old Greek) and 4QExod-Levᶠ (4Q17), Exodus 4:10, Exodus 4:21",
          "LXX translates ʾăḥazzēq with σκληρυνῶ ('I will harden') and renders kəbad-peh as ἰσχνόφωνος ('thin-voiced/halting of speech'). 4Q17 preserves adjacent sections of Exodus 4.",
          "Stable across ancient witnesses."⟩ ]
      "Commissioning dialogue and advance warning"
      "YHWH answers Moses' objection about his speech at Horeb and instructs him before his return to Egypt that YHWH will stiffen Pharaoh's heart.",

    hebrewSource "SRC.SE1.EXOD.6.2-8" "YHWH recalls the ancestral covenant and promises deliverance"
      "Exodus" "Exodus 6:2-8"
      "אֲנִי יְהוָה … וָאֵרָא אֶל־אַבְרָהָם אֶל־יִצְחָק וְאֶל־יַעֲקֹב בְּאֵל שַׁדָּי וּשְׁמִי יְהוָה לֹא נוֹדַעְתִּי לָהֶם … וְגָאַלְתִּי אֶתְכֶם"
      "ʾănī YHWH … wāʾērāʾ ʾel-ʾabrāhām ʾel-yiṣḥāq wəʾel-yaʿăqōb bəʾēl šaddāy ūšəmī YHWH lōʾ nōdaʿtī lāhem … wəgāʾaltī ʾetkem"
      [ ⟨"רָאָה", "rāʾāh", "Niphal wayyiqtol first singular in v. 3, followed by the names of the three ancestors.",
          ["appear", "be seen"]⟩,
        ⟨"יָדַע", "yādaʿ", "Niphal perfect first singular in the negated clause about the name YHWH in v. 3.",
          ["be known", "make oneself known"]⟩,
        ⟨"גָּאַל", "gāʾal", "Qal first singular with prefixed waw in v. 6, addressing Israel in the plural.",
          ["redeem", "reclaim"]⟩ ]
      [ mtWitness "Exodus 6:2-3, 6" "The name YHWH frames the reference to the appearance as El Shaddai and introduces the promise to redeem Israel.",
        ⟨"Septuagint (Old Greek), Exodus 6:3", "θεὸς ὢν αὐτῶν describes the ancestors' God. The following clause uses οὐκ ἐδήλωσα for the disclosure of the name.",
          "The Greek retains the distinction between the ancestral appearance and the revelation to Moses."⟩ ]
      "Divine commissioning speech and covenant remembrance"
      "God speaks to Moses in Egypt and sends him to tell the Israelites of their coming release and the land promised to their ancestors.",

    hebrewSource "SRC.SE1.EXOD.9.12-16" "YHWH hardens Pharaoh's heart and keeps him standing"
      "Exodus" "Exodus 9:12-16"
      "וַיְחַזֵּק יְהוָה אֶת־לֵב פַּרְעֹה וְלֹא שָׁמַע אֲלֵהֶם … וְאוּלָם בַּעֲבוּר זֹאת הֶעֱמַדְתִּיךָ בַּעֲבוּר הַרְאֹתְךָ אֶת־כֹּחִי וּלְמַעַן סַפֵּר שְׁמִי בְּכָל־הָאָרֶץ"
      "wayəḥazzēq YHWH ʾet-lēb parʿōh wəlōʾ šāmaʿ ʾălēhem … wəʾūlām baʿăbūr zōʾt heʿĕmadtīkā baʿăbūr harʾōtkā ʾet-kōḥī ūləmaʿan sappēr šəmī bəkol-hāʾāreṣ"
      [ ⟨"חָזַק", "ḥāzaq", "Piel wayyiqtol wayəḥazzēq in 9:12, the first clause in the plague cycle where YHWH is the explicit grammatical subject of hardening.",
          ["harden", "stiffen", "make obstinate"]⟩,
        ⟨"עָמַד", "ʿāmad", "Hiphil perfect first singular with second masculine singular suffix heʿĕmadtīkā in 9:16.",
          ["keep standing", "preserve alive", "raise up"]⟩,
        ⟨"סָפַר", "sāpar", "Piel infinitive construct sappēr stating the aim that YHWH's name be recounted throughout the earth.",
          ["recount", "proclaim", "declare"]⟩ ]
      [ mtWitness "Exodus 9:12, Exodus 9:16"
          "MT uses Hiphil heʿĕmadtīkā ('I have kept you standing') right after 9:15 states that Pharaoh could already have been cut off by pestilence.",
        ⟨"Septuagint (Old Greek) and 4QpaleoExodᵐ (4Q22), Exodus 9:16",
          "LXX renders heʿĕmadtīkā passively as διετηρήθης ('you have been preserved/kept alive'), whereas Romans 9:17 cites the verse with ἐξήγειρά σε ('I raised you up'). 4Q22 attests Exodus 9 with Samaritan-type speech expansions.",
          "Verb divergence across MT, LXX, and the later Greek citation in Romans 9:17."⟩ ]
      "Plague warning speech"
      "After the sixth plague, YHWH sends Moses to stand before Pharaoh and state why Pharaoh has been left standing before the hail.",

    hebrewSource "SRC.SE1.EXOD.15.1-18" "The Song of the Sea praising YHWH's deliverance and reign"
      "Exodus" "Exodus 15:1-18"
      "אָשִׁירָה לַיהוָה כִּי־גָאֹה גָּאָה … יְהוָה אִישׁ מִלְחָמָה יְהוָה שְׁמוֹ … מִי־כָמֹכָה בָּאֵלִם יְהוָה מִי כָּמֹכָה נֶאְדָּר בַּקֹּדֶשׁ … יְהוָה יִמְלֹךְ לְעֹלָם וָעֶד"
      "ʾāšīrāh laYHWH kī-gāʾōh gāʾāh … YHWH ʾīš milḥāmāh YHWH šəmō … mī-kāmōkāh bāʾēlim YHWH mī kāmōkāh neʾdār baqqōdeš … YHWH yimlōk ləʿōlām wāʿed"
      [ ⟨"גָּאָה", "gāʾāh", "Qal infinitive absolute plus perfect gāʾōh gāʾāh opening the victory song.",
          ["rise up", "triumph gloriously", "be exalted"]⟩,
        ⟨"אֵלִים", "ʾēlim", "Masculine plural noun in 15:11 in a rhetorical question comparing YHWH with other gods.",
          ["gods", "heavenly beings", "mighty ones"]⟩,
        ⟨"מָלַךְ", "mālak", "Qal imperfect third masculine singular closing the song with enduring kingship.",
          ["reign", "be king", "hold sovereignty"]⟩ ]
      [ mtWitness "Exodus 15:1, Exodus 15:3, Exodus 15:11, Exodus 15:18"
          "MT preserves archaic Hebrew verbal and pronominal forms and reads YHWH ʾīš milḥāmāh ('YHWH is a man of war') in 15:3.",
        ⟨"Samaritan Pentateuch, Septuagint, and 4QExodᶜ (4Q14), Exodus 15:3",
          "SP reads יהוה גבר במלחמה ('YHWH is a hero in war') and LXX reads κύριος συντρίβων πολέμους ('the Lord who shatters wars'), avoiding the phrase 'man of war'. 4Q14 preserves poetic spacing.",
          "Well-attested ancient variations on the warrior phrase in 15:3."⟩ ]
      "Archaic victory song"
      "Moses and the Israelites sing to YHWH at the sea after the Egyptian pursuit ends, followed by Miriam's refrain in 15:20-21.",

    hebrewSource "SRC.SE1.EXOD.18.13-27" "Jethro advises Moses to appoint tiered judges"
      "Exodus" "Exodus 18:13-27"
      "נָבֹל תִּבֹּל גַּם־אַתָּה גַּם־הָעָם הַזֶּה … אַנְשֵׁי־חַיִל יִרְאֵי אֱלֹהִים אַנְשֵׁי אֱמֶת שֹׂנְאֵי בָצַע"
      "nābōl tibbōl gam-ʾattāh gam-hāʿām hazzeh … ʾanšē-ḥayil yirʾē ʾĕlōhīm ʾanšē ʾĕmet śōnəʾē bāṣaʿ"
      [ ⟨"חַיִל", "ḥayil", "Masculine singular noun in construct ʾanšē-ḥayil denoting capable men.",
          ["ability", "strength of character", "competence"]⟩,
        ⟨"אֱמֶת", "ʾĕmet", "Feminine singular noun paired with fearing God among the stated qualifications.",
          ["truth", "trustworthiness", "reliability"]⟩,
        ⟨"בֶּצַע", "beṣaʿ", "Masculine singular object of the participle śōnəʾē ('hating dishonest gain').",
          ["unjust gain", "bribe", "dishonest profit"]⟩ ]
      [ mtWitness "Exodus 18:18, Exodus 18:21"
          "MT attributes the tiered court structure directly to Jethro, priest of Midian, whose advice Moses accepts.",
        ⟨"Samaritan Pentateuch and 4QpaleoExodᵐ (4Q22), Exodus 18:25",
          "SP and 4Q22 harmonize Exodus 18 with Moses' parallel recollection in Deuteronomy 1:9-18 by inserting material from Deuteronomy.",
          "Harmonizing expansion attested in pre-Samaritan Qumran tradition."⟩ ]
      "Narrative of judicial reorganization"
      "Jethro, priest of Midian, watches Moses adjudicate disputes alone near the mountain of God and advises him to delegate lower cases to appointed judges.",

    hebrewSource "SRC.SE1.EXOD.21.1-11" "Statutes on a Hebrew servant and a daughter sold as a female servant"
      "Exodus" "Exodus 21:1-11"
      "כִּי תִקְנֶה עֶבֶד עִבְרִי שֵׁשׁ שָׁנִים יַעֲבֹד וּבַשְּׁבִעִת יֵצֵא לַחָפְשִׁי חִנָּם … הָאִשָּׁה וִילָדֶיהָ תִּהְיֶה לַאדֹנֶיהָ … וְכִי־יִמְכֹּר אִישׁ אֶת־בִּתּוֹ לְאָמָה … שְׁאֵרָהּ כְּסוּתָהּ וְעֹנָתָהּ לֹא יִגְרָע"
      "kī tiqneh ʿebed ʿibrī šēš šānīm yaʿăbōd ūbaššəbiʿit yēṣēʾ laḥopšī ḥinnām … hāʾiššāh wīlādeyhā tihyeh laʾdōneyhā … wəkī-yimkōr ʾīš ʾet-bittō ləʾāmāh … šəʾērāh kəsūtāh wəʿōnātāh lōʾ yigrāʿ"
      [ ⟨"עֶבֶד עִבְרִי", "ʿebed ʿibrī", "Noun phrase opening the Covenant Code, denoting a Hebrew debt-servant or bondworker.",
          ["Hebrew servant", "Hebrew debt-slave"]⟩,
        ⟨"חָפְשִׁי", "ḥopšī", "Adjective with preposition laḥopšī marking release from debt bondage.",
          ["free", "manumitted", "released"]⟩,
        ⟨"עֹנָה", "ʿōnāh", "Feminine singular hapax legomenon in 21:10 alongside food (šəʾēr) and clothing (kəsūt).",
          ["marital rights", "cohabitation", "oil/ointment"]⟩ ]
      [ mtWitness "Exodus 21:2, Exodus 21:4, Exodus 21:7, Exodus 21:10"
          "MT sets a seventh-year release rule for a male Hebrew servant and separate provisions for a daughter sold as an ʾāmāh; Deuteronomy 15:12-17 later states seventh-year release for both male and female Hebrew servants.",
        ⟨"Septuagint (Old Greek), Exodus 21:7, Exodus 21:10",
          "LXX translates hāʿăbādīm in 21:7 as αἱ δοῦλαι ('female slaves') and renders ʿōnātāh as τὴν ὁμιλίαν αὐτῆς ('her marital association').",
          "Stable consonantal base with notable Greek interpretive choices."⟩ ]
      "Casuistic household and debt-servitude law"
      "YHWH gives Moses case-laws to set before Israel governing Hebrew servants, ear-pierced lifelong service, and daughters sold as female servants.",

    hebrewSource "SRC.SE1.EXOD.21.16" "Death penalty for kidnapping and selling a person"
      "Exodus" "Exodus 21:16"
      "וְגֹנֵב אִישׁ וּמְכָרוֹ וְנִמְצָא בְיָדוֹ מוֹת יוּמָת"
      "wəgōnēb ʾīš ūməkārō wənimṣāʾ bəyādō mōt yūmāt"
      [ ⟨"גָּנַב", "gānab", "Qal active participle masculine singular gōnēb with direct object ʾīš ('a person').",
          ["steal", "kidnap", "abduct"]⟩,
        ⟨"מָכַר", "mākar", "Qal perfect third masculine singular with third masculine singular suffix.",
          ["sell", "traffic"]⟩,
        ⟨"מוֹת יוּמָת", "mōt yūmāt", "Qal infinitive absolute plus Hophal imperfect specifying the death penalty.",
          ["shall surely be put to death"]⟩ ]
      [ mtWitness "Exodus 21:16"
          "MT applies the statute to stealing any person (ʾīš) without naming an ethnic group, whether already sold or still found in the abductor's hand.",
        ⟨"Septuagint (Old Greek), Exodus 21:16",
          "LXX places this verse after 21:17 and specifies τινα τῶν υἱῶν Ισραηλ ('someone of the sons of Israel'), matching the narrower wording of Deuteronomy 24:7.",
          "Scope divergence between MT ('a person') and LXX ('one of the sons of Israel')."⟩ ]
      "Capital case statute"
      "Israel is given a mandatory death-penalty statute against abducting a person to sell or keep.",

    hebrewSource "SRC.SE1.EXOD.21.20-21.26-27" "Liability for beating a servant and release for eye or tooth injury"
      "Exodus" "Exodus 21:20-21, 26-27"
      "וּמֵת תַּחַת יָדוֹ נָקֹם יִנָּקֵם׃ אַךְ אִם־יוֹם אוֹ יוֹמַיִם יַעֲמֹד לֹא יֻקַּם כִּי כַסְפּוֹ הוּא … וְכִי־יַכֶּה אִישׁ אֶת־עֵין עַבְדּוֹ … וְשִׁחֲתָהּ לַחָפְשִׁי יְשַׁלְּחֶנּוּ תַּחַת עֵינוֹ"
      "ūmēt taḥat yādō nāqōm yinnāqēm / ʾak ʾim-yōm ʾō yōmayim yaʿămōd lōʾ yuqqam kī kaspō hūʾ … wəkī-yakkeh ʾīš ʾet-ʿēn ʿabdō … wəšiḥătāh laḥopšī yəšalləḥennū taḥat ʿēnō"
      [ ⟨"נָקַם", "nāqam", "Qal infinitive absolute plus Niphal imperfect nāqōm yinnāqēm in 21:20, contrasted with Hophal yuqqam in 21:21.",
          ["be avenged", "be punished", "incur penal reckoning"]⟩,
        ⟨"כֶּסֶף", "kesep", "Masculine singular noun with suffix in the clause kī kaspō hūʾ ('for he is his silver').",
          ["silver", "money", "financial asset"]⟩,
        ⟨"שָׁלַח", "šālaḥ", "Piel imperfect third masculine singular with suffix yəšalləḥennū paired with laḥopšī in 21:26-27.",
          ["release", "set free", "send away free"]⟩ ]
      [ mtWitness "Exodus 21:20-21, Exodus 21:26-27"
          "MT uses nāqōm yinnāqēm ('shall surely be avenged/punished') in 21:20 rather than the explicit death formula mōt yūmāt, and gives the clause kī kaspō hūʾ in 21:21.",
        ⟨"Samaritan Pentateuch and Septuagint, Exodus 21:20-21",
          "SP replaces nāqōm yinnāqēm with מות יומת ('shall surely be put to death') in 21:20; LXX renders δίκῃ ἐκδικηθήτω ('let him be punished by judicial penalty') and retains 'for he is his money' in 21:21.",
          "Variant penalty wording in SP at 21:20."⟩ ]
      "Casuistic bodily-injury and release law"
      "Israelite masters and judges are given rules setting penalty for fatal beating, an exception if the beaten servant survives a day or two, and release upon loss of an eye or tooth.",

    hebrewSource "SRC.SE1.EXOD.22.25-27" "Ban on interest to the poor and nightly return of a pledged cloak"
      "Exodus" "Exodus 22:25-27"
      "לֹא־תִהְיֶה לוֹ כְּנֹשֶׁה לֹא־תְשִׂימוּן עָלָיו נֶשֶׁךְ׃ אִם־חָבֹל תַּחְבֹּל שַׂלְמַת רֵעֶךָ עַד־בֹּא הַשֶּׁמֶשׁ תְּשִׁיבֶנּוּ לוֹ … כִּי־יִצְעַק אֵלַי וְשָׁמַעְתִּי כִּי־חַנּוּן אָנִי"
      "lōʾ-tihyeh lō kənōšeh lōʾ-təśīmūn ʿālāw nešek / ʾim-ḥābōl taḥbōl śalmat rēʿekā ʿad-bōʾ haššemeš təšībennū lō … kī-yiṣʿaq ʾēlay wəšāmaʿtī kī-ḥannūn ʾānī"
      [ ⟨"נֶשֶׁךְ", "nešek", "Masculine singular noun from the root meaning 'bite', naming interest charged on a loan to the poor.",
          ["interest", "usury"]⟩,
        ⟨"חָבַל", "ḥābal", "Qal infinitive absolute plus imperfect ḥābōl taḥbōl governing a neighbor's outer cloak.",
          ["take in pledge", "seize as collateral"]⟩,
        ⟨"חַנּוּן", "ḥannūn", "Adjective predicated exclusively of God in Hebrew Scripture, closing the statute in 22:27.",
          ["gracious", "compassionate"]⟩ ]
      [ mtWitness "Exodus 22:24-26 (English 22:25-27)"
          "English 22:25-27 corresponds to MT 22:24-26. MT retains the orthographic forms הִוא and כְסוּתֹה in MT 22:26.",
        ⟨"Septuagint and Yavneh-Yam Ostracon (7th c. BCE), Exodus 22:25-27",
          "LXX matches MT closely (ἐλεήμων γάρ εἰμι for kī-ḥannūn ʾānī). The seventh-century BCE Judean Yavneh-Yam ostracon preserves an extra-biblical appeal to an official over a seized garment.",
          "Stable textual witness with a contemporary Judean epigraphic parallel."⟩ ]
      "Credit and pledge law"
      "Israelite lenders are addressed in singular and plural second-person verbs and warned that YHWH hears the poor debtor who cries out.",

    hebrewSource "SRC.SE1.EXOD.33.18-23" "Moses asks to see God's glory and sees only his goodness and back"
      "Exodus" "Exodus 33:18-23"
      "הַרְאֵנִי נָא אֶת־כְּבֹדֶךָ׃ וַיֹּאמֶר אֲנִי אַעֲבִיר כָּל־טוּבִי עַל־פָּנֶיךָ … לֹא תוּכַל לִרְאֹת אֶת־פָּנָי כִּי לֹא־יִרְאַנִי הָאָדָם וָחָי … וְרָאִיתָ אֶת־אֲחֹרָי וּפָנַי לֹא יֵרָאוּ"
      "harʾēnī nāʾ ʾet-kəbōdekā / wayyōʾmer ʾănī ʾaʿăbīr kol-ṭūbī ʿal-pāneykā … lōʾ tūkal lirʾōt ʾet-pānāy kī lōʾ-yirʾanī hāʾādām wāḥāy … wərāʾītā ʾet-ʾăḥōrāy ūpānay lōʾ yērāʾū"
      [ ⟨"כָּבוֹד", "kābōd", "Masculine singular noun requested by Moses in 33:18 and sheltered as it passes by in 33:22.",
          ["glory", "manifest splendor", "weighty presence"]⟩,
        ⟨"טוּב", "ṭūb", "Masculine singular noun spoken by YHWH in 33:19 alongside the proclamation of the Name.",
          ["goodness", "beauty", "benevolence"]⟩,
        ⟨"אָחוֹר", "ʾāḥōr", "Masculine plural with first singular suffix ʾăḥōrāy contrasting with unseen pānay ('my face').",
          ["back", "afterglow", "wake"]⟩ ]
      [ mtWitness "Exodus 33:18-20, Exodus 33:23"
          "MT pairs Moses' request for kābōd with YHWH's promise to pass all his ṭūb ('goodness') before Moses and proclaim the Name.",
        ⟨"Septuagint (Old Greek), Exodus 33:19",
          "LXX translates kol-ṭūbī as τῇ δόξῃ μου ('my glory'), matching kābōd in 33:18 rather than MT's shift to ṭūb.",
          "Lexical harmonization in Greek at 33:19."⟩ ]
      "Sinai intercession and theophany dialogue"
      "After the golden calf episode, Moses asks to see YHWH's glory; YHWH promises to pass his goodness before Moses and proclaim his Name while withholding sight of his face.",

    -- =========================================================================
    -- LEVITICUS (10)
    -- =========================================================================
    hebrewSource "SRC.SE1.LEV.1.1-9" "Voluntary burnt offering, hand-pressing, and altar atonement"
      "Leviticus" "Leviticus 1:1-9"
      "זָכָר תָּמִים יַקְרִיבֶנּוּ … לִרְצֹנוֹ לִפְנֵי יְהוָה׃ וְסָמַךְ יָדוֹ עַל רֹאשׁ הָעֹלָה וְנִרְצָה לוֹ לְכַפֵּר עָלָיו … רֵיחַ־נִיחוֹחַ לַיהוָה"
      "zākār tāmīm yaqrībennū … lirṣōnō lipnē YHWH / wəsāmak yādō ʿal rōʾš hāʿōlāh wənirṣāh lō ləkappēr ʿālāw … rēaḥ-nīḥōaḥ laYHWH"
      [ ⟨"עֹלָה", "ʿōlāh", "Feminine singular noun denoting the offering burned wholly on the altar.",
          ["burnt offering", "ascent offering", "whole offering"]⟩,
        ⟨"סָמַךְ", "sāmak", "Qal perfect third masculine singular with waw consecutive in 1:4, naming the offerer's hand placed on the animal's head.",
          ["press upon", "lean hand upon"]⟩,
        ⟨"כָּפַר", "kāpar", "Piel infinitive construct ləkappēr stating the purpose of the accepted offering.",
          ["make atonement", "effect reconciliation", "ransom"]⟩ ]
      [ mtWitness "Leviticus 1:3-4, Leviticus 1:9"
          "MT uses lirṣōnō in 1:3, open between 'of his own free will' and 'for his acceptance', followed by Niphal wənirṣāh ('and it shall be accepted') in 1:4.",
        ⟨"Septuagint (Old Greek) and 4QLevᵇ (4Q24), Leviticus 1:3-4",
          "LXX renders lirṣōnō as δεκτὸν αὐτῷ ('acceptable for him'), favoring cultic acceptance. 4Q24 attests early Hebrew text of Leviticus 1.",
          "Stable consonantal wording with translational nuance in 1:3."⟩ ]
      "Priestly sacrificial instruction"
      "YHWH calls to Moses from the tent of meeting with instructions for any Israelite bringing a herd burnt offering and for the Aaronic priests officiating at the altar.",

    hebrewSource "SRC.SE1.LEV.5.1-6" "Failure to testify, spoken confession, and guilt offering"
      "Leviticus" "Leviticus 5:1-6"
      "וְשָׁמְעָה קוֹל אָלָה וְהוּא עֵד אוֹ רָאָה אוֹ יָדָע אִם־לוֹא יַגִּיד וְנָשָׂא עֲוֺנוֹ … וְהִתְוַדָּה אֲשֶׁר חָטָא עָלֶיהָ"
      "wəšāməʿāh qōl ʾālāh wəhūʾ ʿēd ʾō rāʾāh ʾō yādāʿ ʾim-lōʾ yaggīd wənāśāʾ ʿăwōnō … wəhitwaddāh ʾăšer ḥāṭāʾ ʿāleyhā"
      [ ⟨"עֵד", "ʿēd", "Masculine singular noun for a person who saw or knew something under a public adjuration.",
          ["witness", "testifier"]⟩,
        ⟨"יָדָה", "yādāh", "Hithpael perfect third masculine singular wəhitwaddāh in 5:5, specifying spoken admission before the offering.",
          ["confess", "acknowledge wrongdoing"]⟩,
        ⟨"אָשַׁם", "ʾāšam", "Qal imperfect yeʾšam in 5:5 denoting incurring guilt or realizing culpability.",
          ["incur guilt", "realize culpability"]⟩ ]
      [ mtWitness "Leviticus 5:1, Leviticus 5:5"
          "MT joins silence by a witness under a public oath-curse with spoken confession before the offering, followed by graded offerings for the poor in 5:7-13.",
        ⟨"Septuagint (Old Greek) and 11QpaleoLevᵃ (11Q1), Leviticus 5:1-5",
          "LXX renders wəhitwaddāh as ἐξαγορεύσει τὴν ἁμαρτίαν ('he shall confess the sin'); 11Q1 preserves portions of the surrounding Leviticus legal text.",
          "Stable textual witness."⟩ ]
      "Priestly casuistic guilt and confession law"
      "Any person (nepeš) in the assembly who withholds testimony under adjuration, contracts impurity, or swears rashly is instructed to confess and bring an offering.",

    hebrewSource "SRC.SE1.LEV.11.44-45" "Call to be holy grounded in being brought out of Egypt"
      "Leviticus" "Leviticus 11:44-45"
      "וְהִתְקַדִּשְׁתֶּם וִהְיִיתֶם קְדֹשִׁים כִּי קָדוֹשׁ אָנִי׃ כִּי אֲנִי יְהוָה הַמַּעֲלֶה אֶתְכֶם מֵאֶרֶץ מִצְרַיִם לִהְיֹת לָכֶם לֵאלֹהִים"
      "wəhitqaddištem wihyītem qədōšīm kī qādōš ʾānī / kī ʾănī YHWH hammaʿăleh ʾetkem mēʾereṣ miṣrayim lihyōt lākem lēʾlōhīm"
      [ ⟨"קָדוֹשׁ", "qādōš", "Adjective predicated of YHWH and commanded of the Israelites in 11:44-45.",
          ["holy", "set apart", "consecrated"]⟩,
        ⟨"קָדַשׁ", "qādaš", "Hithpael perfect with waw consecutive wəhitqaddištem expressing active consecration.",
          ["consecrate oneself", "keep oneself holy"]⟩,
        ⟨"עָלָה", "ʿālāh", "Hiphil participle with article hammaʿăleh naming YHWH as the one who brought Israel up from Egypt.",
          ["bring up", "deliver out of"]⟩ ]
      [ mtWitness "Leviticus 11:44-45"
          "MT closes the dietary regulations with the holiness refrain tied directly to bringing Israel up from Egypt.",
        ⟨"Septuagint (Old Greek) and Samaritan Pentateuch, Leviticus 11:44-45",
          "SP and LXX closely match MT's pairing of divine holiness and Exodus deliverance.",
          "Highly stable across MT, SP, and LXX."⟩ ]
      "Priestly holiness exhortation"
      "Israel is addressed at the close of the clean-and-unclean animal rules and called to consecrate themselves because YHWH brought them out of Egypt to be their God.",

    hebrewSource "SRC.SE1.LEV.18.21-28" "Prohibition of Molech offerings and the land vomiting out inhabitants"
      "Leviticus" "Leviticus 18:21-28"
      "וּמִזַּרְעֲךָ לֹא־תִתֵּן לְהַעֲבִיר לַמֹּלֶךְ וְלֹא תְחַלֵּל אֶת־שֵׁם אֱלֹהֶיךָ … וַתִּטְמָא הָאָרֶץ וָאֶפְקֹד עֲוֺנָהּ עָלֶיהָ וַתָּקִא הָאָרֶץ אֶת־יֹשְׁבֶיהָ … וְלֹא־תָקִיא הָאָרֶץ אֶתְכֶם"
      "ūmizzarʿăkā lōʾ-tittēn ləhaʿăbīr lammōlek wəlōʾ təḥallēl ʾet-šēm ʾĕlōheykā … wattiṭmāʾ hāʾāreṣ wāʾepqōd ʿăwōnāh ʿāleyhā wattāqiʾ hāʾāreṣ ʾet-yōšəbeyhā … wəlōʾ-tāqīʾ hāʾāreṣ ʾetkem"
      [ ⟨"מֹלֶךְ", "mōlek", "Noun with definite article lammōlek, variously construed as a deity title or a Phoenician-Punic mlk sacrifice term.",
          ["Molech", "mlk-offering", "child-sacrifice cult"]⟩,
        ⟨"חָלַל", "ḥālal", "Piel imperfect second masculine singular təḥallēl prohibiting profaning God's name.",
          ["profane", "defile", "desecrate"]⟩,
        ⟨"קִיא", "qīʾ", "Hiphil verbs wattāqiʾ (18:25) and tāqīʾ (18:28) depicting the land as vomiting out prior inhabitants and warning Israel of the same fate.",
          ["vomit out", "expel"]⟩ ]
      [ mtWitness "Leviticus 18:21, Leviticus 18:25, Leviticus 18:28"
          "MT places the Molech clause beside sexual prohibitions in 18:22-23 and warns Israel in 18:24-28 that the land will vomit them out if they defile it.",
        ⟨"Septuagint (Old Greek) and 11QpaleoLevᵃ (11Q1), Leviticus 18:21, Leviticus 18:25-28",
          "LXX renders lammōlek as ἄρχοντι ('to a ruler', reading consonantal mlk as 'king/ruler') and translates qīʾ as προσοχθίζω ('be provoked with'). 11Q1 preserves fragments of 18:27.",
          "Notable translational interpretation of mōlek in LXX."⟩ ]
      "Holiness Code legal prohibitions and warning"
      "Native Israelites and resident aliens (18:26) are instructed not to commit these acts lest the land expel them as it expelled the prior nations.",

    hebrewSource "SRC.SE1.LEV.19.9-14" "Gleaning edges, overnight wages, and treatment of the deaf and blind"
      "Leviticus" "Leviticus 19:9-14"
      "לֶעָנִי וְלַגֵּר תַּעֲזֹב אֹתָם … לֹא־תָלִין פְּעֻלַּת שָׂכִיר אִתְּךָ עַד־בֹּקֶר׃ לֹא־תְקַלֵּל חֵרֵשׁ וְלִפְנֵי עִוֵּר לֹא תִתֵּן מִכְשֹׁל וְיָרֵאתָ מֵאֱלֹהֶיךָ"
      "leʿānī wəlaggēr taʿăzōb ʾōtām … lōʾ-tālīn pəʿullat śākīr ʾittəkā ʿad-bōqer / lōʾ-təqallēl ḥērēš wəlipnē ʿiwwēr lōʾ tittēn mikšōl wəyārēʾtā mēʾĕlōheykā"
      [ ⟨"פֵּאָה", "pēʾāh", "Feminine singular construct in 19:9 denoting the unharvested edge of a field left for the poor and resident alien.",
          ["edge", "corner of a field"]⟩,
        ⟨"שָׂכִיר", "śākīr", "Masculine singular noun for a hired day-laborer whose wages are due before morning.",
          ["hired worker", "day-laborer"]⟩,
        ⟨"מִכְשֹׁל", "mikšōl", "Masculine singular noun forbidden to be placed before a blind person in 19:14.",
          ["stumbling block", "obstacle", "trap"]⟩ ]
      [ mtWitness "Leviticus 19:10, Leviticus 19:13-14"
          "MT groups field gleaning and overnight wage rules with prohibitions against cursing the deaf and tripping the blind, closing with 'you shall fear your God'.",
        ⟨"Septuagint (Old Greek) and Samaritan Pentateuch, Leviticus 19:9-14",
          "LXX renders mikšōl as σκάνδαλον ('stumbling block') and matches the wage rule across MT, SP, and LXX (fragmentary Qumran witness 4QLev-Numᵃ [4Q23] preserves Lev 19:3-8 elsewhere in the chapter rather than vv. 9-14).",
          "Stable across MT, SP, and LXX."⟩ ]
      "Holiness Code social statutes"
      "Israelite landowners, employers, and neighbors are commanded in second-person address regarding the poor, resident aliens, hired workers, the deaf, and the blind.",

    hebrewSource "SRC.SE1.LEV.19.26-32" "Bans on divination and blood-eating alongside rising for the aged"
      "Leviticus" "Leviticus 19:26-32"
      "לֹא תֹאכְלוּ עַל־הַדָּם לֹא תְנַחֲשׁוּ וְלֹא תְעוֹנֵנוּ … מִפְּנֵי שֵׂיבָה תָּקוּם וְהָדַרְתָּ פְּנֵי זָקֵן וְיָרֵאתָ מֵאֱלֹהֶיךָ אֲנִי יְהוָה"
      "lōʾ tōʾkəlū ʿal-haddām lōʾ tənaḥăšū wəlōʾ təʿōnēnū … mippənē śēbāh tāqūm wəhādartā pənē zāqēn wəyārēʾtā mēʾĕlōheykā ʾănī YHWH"
      [ ⟨"נָחַשׁ", "nāḥaš", "Piel imperfect second masculine plural tənaḥăšū prohibiting omen-reading or divination.",
          ["practice divination", "seek omens"]⟩,
        ⟨"שֵׂיבָה", "śēbāh", "Feminine singular noun denoting a gray-haired person before whom an Israelite must rise.",
          ["gray head", "hoary age", "elderly person"]⟩,
        ⟨"הָדַר", "hādar", "Qal perfect with waw consecutive wəhādartā commanding public honor toward the face of an elder.",
          ["honor", "show deference to", "esteem"]⟩ ]
      [ mtWitness "Leviticus 19:26, Leviticus 19:32"
          "MT groups prohibitions against eating with blood, divination, necromancy, and prostituting a daughter (19:29) alongside rising before the gray-haired.",
        ⟨"Septuagint (Old Greek), Leviticus 19:26, Leviticus 19:32",
          "LXX reads μὴ ἔσθετε ἐπὶ τῶν ὀρέων ('do not eat upon the mountains') in 19:26, reflecting dalet/resh graphic confusion (הדם vs הרים), while matching MT on honoring the aged in 19:32.",
          "Graphic dalet/resh variant in 19:26; stable in 19:32."⟩ ]
      "Holiness Code ritual and community statutes"
      "The congregation of Israel receives rules banning blood-eating, divination, and household degradation, followed by the command to rise before an elder.",

    hebrewSource "SRC.SE1.LEV.20.1-5" "Penalty for Molech offerings and for the people hiding their eyes"
      "Leviticus" "Leviticus 20:1-5"
      "אֲשֶׁר יִתֵּן מִזַּרְעוֹ לַמֹּלֶךְ מוֹת יוּמָת … וְאִם הַעְלֵם יַעְלִימוּ עַם הָאָרֶץ אֶת־עֵינֵיהֶם מִן־הָאִישׁ הַהוּא … וְשַׂמְתִּי אֲנִי אֶת־פָּנַי בָּאִישׁ הַהוּא וּבְמִשְׁפַּחְתּוֹ"
      "ʾăšer yittēn mizzarʿō lammōlek mōt yūmāt … wəʾim haʿlēm yaʿlīmū ʿam hāʾāreṣ ʾet-ʿēnēhem min-hāʾīš hahūʾ … wəśamtī ʾănī ʾet-pānay bāʾīš hahūʾ ūbəmišpaḥtō"
      [ ⟨"עָלַם", "ʿālam", "Hiphil infinitive absolute plus imperfect haʿlēm yaʿlīmū governing 'their eyes', describing bystanders who look away.",
          ["hide the eyes", "deliberately look away", "connive by silence"]⟩,
        ⟨"עַם הָאָרֶץ", "ʿam hāʾāreṣ", "Construct phrase naming the local people charged with stoning the offender (20:2).",
          ["people of the land", "local citizenry"]⟩,
        ⟨"כָּרַת", "kārat", "Hiphil imperfect in 20:3 and 20:5 naming divine cutting off from the midst of the people.",
          ["cut off", "exclude", "extirpate"]⟩ ]
      [ mtWitness "Leviticus 20:2, Leviticus 20:4-5"
          "MT applies the Molech ban to both Israelites and resident aliens (20:2) and declares that YHWH will set his face against the offender and his clan if the people of the land hide their eyes.",
        ⟨"Septuagint (Old Greek) and 11QpaleoLevᵃ (11Q1), Leviticus 20:2-5",
          "LXX translates lammōlek as ἄρχοντι ('ruler') and renders the infinitive-absolute idiom as ὑπερόψει ὑπερίδωσιν ('utterly overlook'). 11Q1 preserves portions of 20:2-3.",
          "Stable consonantal wording across ancient witnesses."⟩ ]
      "Holiness Code penal statute"
      "Israelites and resident aliens are warned of capital stoning for giving offspring to Molech and of divine action against the offender's household if the local people look away.",

    hebrewSource "SRC.SE1.LEV.24.17-22" "One legal standard for resident alien and native citizen"
      "Leviticus" "Leviticus 24:17-22"
      "וְאִישׁ כִּי יַכֶּה כָּל־נֶפֶשׁ אָדָם מוֹת יוּמָת … שֶׁבֶר תַּחַת שֶׁבֶר עַיִן תַּחַת עַיִן שֵׁן תַּחַת שֵׁן … מִשְׁפַּט אֶחָד יִהְיֶה לָכֶם כַּגֵּר כָּאֶזְרָח יִהְיֶה"
      "wəʾīš kī yakkeh kol-nepeš ʾādām mōt yūmāt … šeber taḥat šeber ʿayin taḥat ʿayin šēn taḥat šēn … mišpaṭ ʾeḥād yihyeh lākem kaggēr kāʾezrāḥ yihyeh"
      [ ⟨"מִשְׁפָּט", "mišpāṭ", "Masculine singular noun in mišpaṭ ʾeḥād ('one legal standard') closing the statute in 24:22.",
          ["judgment", "legal standard", "statute"]⟩,
        ⟨"גֵּר", "gēr", "Masculine singular noun paired symmetrically with ʾezrāḥ by doubled preposition kə-.",
          ["resident alien", "sojourner", "settled outsider"]⟩,
        ⟨"אֶזְרָח", "ʾezrāḥ", "Masculine singular noun for the native-born Israelite.",
          ["native", "citizen by birth"]⟩ ]
      [ mtWitness "Leviticus 24:17, Leviticus 24:20, Leviticus 24:22"
          "MT groups homicide, animal restitution, and bodily-injury retaliation clauses under one stated legal standard for resident alien and native.",
        ⟨"Septuagint (Old Greek) and 11QpaleoLevᵃ (11Q1), Leviticus 24:17-22",
          "LXX reads δικαίωσις μία ἔσται τῷ προσηλύτῳ καὶ τῷ ἐγχωρίῳ ('one ordinance shall be for the proselyte and the native'). 11Q1 matches the MT sequence closely.",
          "Highly stable across MT, SP, DSS, and LXX."⟩ ]
      "Priestly homicide and injury statute"
      "YHWH instructs Moses after the blasphemer's case that Israel shall apply one statute alike to the resident alien and the native.",

    hebrewSource "SRC.SE1.LEV.25.35-46" "Rules for impoverished Israelite kin and for purchasing foreign slaves"
      "Leviticus" "Leviticus 25:35-46"
      "כִּי־עֲבָדַי הֵם … לֹא־תִרְדֶּה בוֹ בְּפָרֶךְ׃ וְעַבְדְּךָ וַאֲמָתְךָ … מֵאֵת הַגּוֹיִם אֲשֶׁר סְבִיבֹתֵיכֶם מֵהֶם תִּקְנוּ עֶבֶד וְאָמָה … וְהִתְנַחַלְתֶּם אֹתָם לִבְנֵיכֶם אַחֲרֵיכֶם לָרֶשֶׁת אֲחֻזָּה לְעֹלָם בָּהֶם תַּעֲבֹדוּ"
      "kī-ʿăbāday hēm … lōʾ-tirdeh bō bəpārek / wəʿabdəkā waʾămātkā … mēʾēt haggōyim ʾăšer səbībōtēkem mēhem tiqnū ʿebed wəʾāmāh … wəhitnaḥaltem ʾōtām libnēkem ʾaḥărēkem lārešet ʾăḥuzzāh ləʿōlām bāhem taʿăbōdū"
      [ ⟨"פֶּרֶךְ", "perek", "Masculine singular noun in bəpārek ('with harshness'), the same noun used for Egypt's labor over Israel in Exodus 1:13-14.",
          ["ruthlessness", "harshness", "crushing severity"]⟩,
        ⟨"אֲחֻזָּה", "ʾăḥuzzāh", "Feminine singular noun elsewhere denoting landed possession, applied in 25:46 to purchased foreign slaves.",
          ["heritable property", "permanent possession", "estate"]⟩,
        ⟨"נָחַל", "nāḥal", "Hithpael perfect second masculine plural wəhitnaḥaltem permitting the bequest of foreign slaves to heirs.",
          ["bequeath as inheritance", "pass down permanently"]⟩ ]
      [ mtWitness "Leviticus 25:42-46"
          "MT forbids interest and harsh service (bəpārek) over destitute Israelites as YHWH's servants from Egypt (25:35-43), while permitting Israelites to buy foreigners and resident sojourners' offspring as permanent, heritable property (25:44-46).",
        ⟨"Septuagint (Old Greek) and 11QpaleoLevᵃ (11Q1), Leviticus 25:35-46",
          "LXX translates ləʿōlām as εἰς τὸν αἰῶνα ('forever') and confirms heritable ownership (καταμεριεῖτε αὐτοὺς τοῖς τέκνοις ὑμῶν). 11Q1 preserves parts of 25:28-36.",
          "Consistent wording across MT, SP, and LXX."⟩ ]
      "Holiness Code debt and servitude statutes"
      "Israelite landholders are given distinct rules prohibiting harsh servitude over fellow Israelites while permitting permanent purchase and inheritance of foreign slaves.",

    hebrewSource "SRC.SE1.LEV.26.40-45" "Exilic confession, humbled hearts, and remembrance of the covenant"
      "Leviticus" "Leviticus 26:40-45"
      "וְהִתְוַדּוּ אֶת־עֲוֺנָם … אוֹ־אָז יִכָּנַע לְבָבָם הֶעָרֵל … לֹא־מְאַסְתִּים וְלֹא־גְעַלְתִּים לְכַלֹּתָם לְהָפֵר בְּרִיתִי אִתָּם … וְזָכַרְתִּי לָהֶם בְּרִית רִאשֹׁנִים"
      "wəhitwaddū ʾet-ʿăwōnām … ʾō-ʾāz yikkānaʿ ləbābām heʿārēl … lōʾ-məʾastīm wəlōʾ-gəʿaltīm ləkallōtām ləhāpēr bərītī ʾittām … wəzākartī lāhem bərīt riʾšōnīm"
      [ ⟨"כָּנַע", "kānaʿ", "Niphal imperfect third masculine singular yikkānaʿ describing a humbled heart in exile.",
          ["be humbled", "yield", "relent in pride"]⟩,
        ⟨"עָרֵל", "ʿārēl", "Adjective modifying ləbābām ('their uncircumcised heart') in 26:41.",
          ["uncircumcised", "closed", "unresponsive"]⟩,
        ⟨"גָּעַל", "gāʿal", "Qal perfect negated alongside māʾas in 26:44 in YHWH's promise not to destroy Israel utterly.",
          ["abhor", "loathe", "cast off"]⟩ ]
      [ mtWitness "Leviticus 26:40-41, Leviticus 26:44-45"
          "MT follows the covenant curse section with a conditional promise of remembrance when exiled Israel confesses its iniquity and its uncircumcised heart is humbled.",
        ⟨"Septuagint (Old Greek) and 11QpaleoLevᵃ (11Q1), Leviticus 26:40-45",
          "LXX renders heʿārēl as ἡ ἀπερίτμητος and bərīt riʾšōnīm as διαθήκης τῆς προτέρας ('the former covenant'). 11Q1 preserves sections of Leviticus 26.",
          "Stable across MT, SP, and LXX."⟩ ]
      "Covenant sanction epilogue"
      "Israel is told in advance that even in the land of their enemies, YHWH will not utterly destroy them or break his covenant, and will remember the covenant with their ancestors.",

    -- =========================================================================
    -- NUMBERS (10)
    -- =========================================================================
    hebrewSource "SRC.SE1.NUM.5.11-31" "The bitter-water ritual for a husband's spirit of jealousy"
      "Numbers" "Numbers 5:11-31"
      "וְעָבַר עָלָיו רוּחַ־קִנְאָה וְקִנֵּא אֶת־אִשְׁתּוֹ … וּבְיַד הַכֹּהֵן יִהְיוּ מֵי הַמָּרִים הַמְאָרְרִים … וְצָבְתָה בִטְנָהּ וְנָפְלָה יְרֵכָהּ … וְנִקְּתָה וְנִזְרְעָה זָרַע"
      "wəʿābar ʿālāw rūaḥ-qinʾāh wəqinnēʾ ʾet-ʾištō … ūbəyad hakkōhēn yihyū mē hammārīm haməʾārərīm … wəṣābətāh biṭnāh wənāpəlāh yərēkāh … wəniqqətāh wənizrəʿāh zāraʿ"
      [ ⟨"רוּחַ־קִנְאָה", "rūaḥ-qinʾāh", "Construct phrase describing a husband's suspicion, explicitly covering cases where the wife has not been unfaithful (5:14).",
          ["spirit of jealousy", "fit of suspicion"]⟩,
        ⟨"מֵי הַמָּרִים", "mē hammārīm", "Construct phrase for sanctuary water mixed with floor dust and washed-off ink from a written oath-curse.",
          ["water of bitterness", "bitter curse-bringing water"]⟩,
        ⟨"נָקָה", "nāqāh", "Niphal perfect feminine singular wəniqqətāh in 5:28 clearing an innocent wife, alongside masculine wəniqqāh for the husband in 5:31.",
          ["be exonerated", "be free of guilt", "go unpunished"]⟩ ]
      [ mtWitness "Numbers 5:14, Numbers 5:18, Numbers 5:27-28"
          "MT applies the ritual solely to a suspected wife with no corresponding procedure for a husband, and declares in 5:31 that the husband is free of iniquity.",
        ⟨"Septuagint (Old Greek) and 4QNumᵇ (4Q27), Numbers 5:18, Numbers 5:27",
          "LXX renders mē hammārīm as τὸ ὕδωρ τοῦ ἐλεγμοῦ ('the water of testing') and wənāpəlāh yərēkāh as διαπεσεῖται ὁ μηρὸς αὐτῆς ('her thigh shall fall away'), an anatomical idiom variously glossed as prolapse, infertility, or miscarriage.",
          "Stable text with lexical uncertainty in the physical idiom of 5:27."⟩ ]
      "Priestly ritual ordeal statute"
      "YHWH instructs Moses on a sanctuary procedure for a jealous husband, his wife accused without witnesses, and the officiating priest.",

    hebrewSource "SRC.SE1.NUM.12.1-15" "Miriam and Aaron speak against Moses over his Kushite wife"
      "Numbers" "Numbers 12:1-15"
      "וַתְּדַבֵּר מִרְיָם וְאַהֲרֹן בְּמֹשֶׁה עַל־אֹדוֹת הָאִשָּׁה הַכֻּשִׁית … לֹא־כֵן עַבְדִּי מֹשֶׁה בְּכָל־בֵּיתִי נֶאֱמָן הוּא׃ פֶּה אֶל־פֶּה אֲדַבֶּר־בּוֹ … וְהִנֵּה מִרְיָם מְצֹרַעַת כַּשָּׁלֶג"
      "wattədabbēr miryām wəʾahărōn bəmōšeh ʿal-ʾōdōt hāʾiššāh hakkušīt … lōʾ-kēn ʿabdī mōšeh bəkol-bētī neʾĕmān hūʾ / peh ʾel-peh ʾădabber-bō … wəhinnēh miryām məṣōraʿat kaššāleg"
      [ ⟨"כּוּשִׁית", "kūšīt", "Feminine gentilic adjective (spelled defectively kušīt in MT 12:1) denoting a woman from Kush (Nubia/Ethiopia).",
          ["Kushite woman", "Nubian woman", "Ethiopian woman"]⟩,
        ⟨"עָנָו", "ʿānāw", "Adjective in 12:3 (Ketib ענו, Qere עָנָו) describing Moses in a narratorial aside.",
          ["humble", "meek", "patient under injury"]⟩,
        ⟨"צָרַעַת", "ṣāraʿat", "Pual participle feminine singular məṣōraʿat in 12:10 naming the skin condition requiring seven-day camp exclusion.",
          ["afflicted with scale-disease", "ritually stricken skin"]⟩ ]
      [ mtWitness "Numbers 12:1, Numbers 12:7-8, Numbers 12:10"
          "MT opens with a feminine singular verb (wattədabbēr) placing Miriam first alongside Aaron, and reports skin affliction falling on Miriam alone.",
        ⟨"Septuagint (Old Greek) and 4QNumᵇ (4Q27), Numbers 12:1",
          "LXX translates hakkušīt as τῆς γυναικὸς τῆς Αἰθιοπίσσης ('the Ethiopian woman'); SP and 4Q27 match MT's feminine singular verb.",
          "Stable across ancient witnesses."⟩ ]
      "Wilderness prophetic-authority narrative"
      "Miriam and Aaron speak against Moses; YHWH summons the three to the tent of meeting, defends Moses' direct speech with God, afflicts Miriam, and heals her after Moses' plea.",

    hebrewSource "SRC.SE1.NUM.15.32-36" "Custody and stoning of the Sabbath wood-gatherer"
      "Numbers" "Numbers 15:32-36"
      "וַיִּמְצְאוּ אִישׁ מְקֹשֵׁשׁ עֵצִים בְּיוֹם הַשַּׁבָּת … כִּי לֹא פֹרַשׁ מַה־יֵּעָשֶׂה לוֹ׃ … מוֹת יוּמַת הָאִישׁ רָגוֹם אֹתוֹ בָאֲבָנִים כָּל־הָעֵדָה"
      "wayyimṣəʾū ʾīš məqōšēš ʿēṣīm bəyōm haššabbāt … kī lōʾ pōraš mah-yyēʿāśeh lō / … mōt yūmat hāʾīš rāgōm ʾōtō bāʾăbānīm kol-hāʿēdāh"
      [ ⟨"קָשַׁשׁ", "qāšaš", "Poel participle masculine singular məqōšēš describing gathering sticks on the Sabbath.",
          ["gather sticks", "collect kindling"]⟩,
        ⟨"פָּרַשׁ", "pāraš", "Pual perfect third masculine singular pōraš explaining why the man was held in custody awaiting a ruling.",
          ["be made explicit", "be specified", "be clarified"]⟩,
        ⟨"עֵדָה", "ʿēdāh", "Feminine singular noun naming the whole congregation instructed to stone the man outside the camp.",
          ["congregation", "assembly"]⟩ ]
      [ mtWitness "Numbers 15:32, Numbers 15:34-35"
          "MT places this episode immediately after the statute separating inadvertent sin from high-handed defiance (bəyād rāmāh, 15:30-31).",
        ⟨"Septuagint (Old Greek), Numbers 15:34-35",
          "At 15:34 the Old Greek renders לֹא פֹרַשׁ (lōʾ pōraš) with οὐ γὰρ συνέκριναν, ‘for they had not determined’.",
          "The Masoretic Text and the Old Greek both give the uncertainty in verse 34 and the divine reply in verse 35."⟩ ]
      "Wilderness legal case narrative"
      "Bystanders bring a man found gathering sticks on the Sabbath to Moses, Aaron, and the assembly, who hold him in custody until YHWH directs the congregation to stone him.",

    hebrewSource "SRC.SE1.NUM.16.1-35" "Korah's challenge to Moses and Aaron and the engulfing of households"
      "Numbers" "Numbers 16:1-35"
      "כִּי כָל־הָעֵדָה כֻּלָּם קְדֹשִׁים וּבְתוֹכָם יְהוָה … אֵל אֱלֹהֵי הָרוּחֹת לְכָל־בָּשָׂר הָאִישׁ אֶחָד יֶחֱטָא וְעַל כָּל־הָעֵדָה תִּקְצֹף … וַתִּפְתַּח הָאָרֶץ אֶת־פִּיהָ וַתִּבְלַע אֹתָם וְאֶת־בָּתֵּיהֶם"
      "kī kol-hāʿēdāh kullām qədōšīm ūbətōkām YHWH … ʾēl ʾĕlōhē hārūḥōt ləkol-bāśār hāʾīš ʾeḥād yeḥĕṭāʾ wəʿal kol-hāʿēdāh tiqṣōp … wattiptaḥ hāʾāreṣ ʾet-pīhā wattiblaʿ ʾōtām wəʾet-battēhem"
      [ ⟨"קָדוֹשׁ", "qādōš", "Adjective cited by Korah's group in 16:3 to contest the distinct roles of Moses and Aaron.",
          ["holy", "consecrated"]⟩,
        ⟨"אֱלֹהֵי הָרוּחֹת", "ʾĕlōhē hārūḥōt", "Divine invocation spoken by Moses and Aaron in 16:22 asking whether one man's sin should bring wrath on the whole assembly.",
          ["God of the spirits of all flesh"]⟩,
        ⟨"בָּלַע", "bālaʿ", "Qal wayyiqtol feminine singular wattiblaʿ reporting that the earth opened and swallowed the rebels and their households.",
          ["swallow up", "engulf"]⟩ ]
      [ mtWitness "Numbers 16:3, Numbers 16:22, Numbers 16:32"
          "MT combines the dispute over priesthood (Korah) with the refusal of Dathan and Abiram, reporting the engulfing of households in 16:27-33 while Numbers 26:11 later notes that Korah's sons did not die.",
        ⟨"Septuagint (Old Greek) and Numbers 26:11, Numbers 16:32",
          "LXX largely matches MT; the census note in Numbers 26:11 (וּבְנֵי־קֹרַח לֹא־מֵתוּ) states that Korah's sons survived, distinct from Dathan and Abiram's households.",
          "Stable text in Numbers 16, qualified by the later census note in Numbers 26:11."⟩ ]
      "Wilderness rebellion and judgment narrative"
      "Korah, Dathan, Abiram, and two hundred fifty leaders confront Moses and Aaron before the assembly; Moses and Aaron intercede for the congregation, and the earth swallows the rebels' tents.",

    hebrewSource "SRC.SE1.NUM.21.4-9" "The bronze serpent raised on a pole for healing"
      "Numbers" "Numbers 21:4-9"
      "חָטָאנוּ כִּי־דִבַּרְנוּ בַיהוָה וָבָךְ … עֲשֵׂה לְךָ שָׂרָף וְשִׂים אֹתוֹ עַל־נֵס וְהָיָה כָּל־הַנָּשׁוּךְ וְרָאָה אֹתוֹ וָחָי׃ וַיַּעַשׂ מֹשֶׁה נְחַשׁ נְחֹשֶׁת"
      "ḥāṭāʾnū kī-dibbarnū baYHWH wābāk … ʿăśēh ləkā śārāp wəśīm ʾōtō ʿal-nēs wəhāyāh kol-hannāšūk wərāʾāh ʾōtō wāḥāy / wayyaʿaś mōšeh nəḥaš nəḥōšet"
      [ ⟨"שָׂרָף", "śārāp", "Masculine singular noun in 21:8 (plural śərāpīm in 21:6) denoting venomous, burning-bite serpents.",
          ["venomous serpent", "fiery serpent"]⟩,
        ⟨"נֵס", "nēs", "Masculine singular noun for a lifted pole, banner, or visible rally standard.",
          ["standard", "pole", "sign"]⟩,
        ⟨"נְחַשׁ נְחֹשֶׁת", "nəḥaš nəḥōšet", "Alliterative construct phrase pairing serpent (nāḥāš) with bronze/copper (nəḥōšet).",
          ["bronze serpent", "copper snake"]⟩ ]
      [ mtWitness "Numbers 21:7-9"
          "MT reports Israel's confession (ḥāṭāʾnū) and Moses' prayer before YHWH directs Moses to make a bronze serpent on a pole.",
        ⟨"Septuagint (Old Greek) and 2 Kings 18:4, Numbers 21:8-9",
          "LXX translates ʿal-nēs as ἐπὶ σημείου ('upon a sign'). 2 Kings 18:4 later reports Hezekiah breaking this bronze serpent (Nehushtan) when Israelites burned incense to it.",
          "Stable across ancient witnesses, alongside the later account in 2 Kings 18:4."⟩ ]
      "Wilderness complaint and healing narrative"
      "After venomous serpents bite the complaining people, the Israelites confess to Moses, Moses prays, and YHWH instructs him to set a bronze serpent on a pole for anyone bitten to look at and live.",

    hebrewSource "SRC.SE1.NUM.23.19-20" "Balaam declares that God is not human to lie or change his mind"
      "Numbers" "Numbers 23:19-20"
      "לֹא אִישׁ אֵל וִיכַזֵּב וּבֶן־אָדָם וְיִתְנֶחָם הַהוּא אָמַר וְלֹא יַעֲשֶׂה וְדִבֶּר וְלֹא יְקִימֶנָּה׃ הִנֵּה בָרֵךְ לָקָחְתִּי וּבֵרֵךְ וְלֹא אֲשִׁיבֶנָּה"
      "lōʾ ʾīš ʾēl wīkazzēb ūben-ʾādām wəyitneḥām hahūʾ ʾāmar wəlōʾ yaʿăśeh wədibber wəlōʾ yəqīmennāh / hinnēh bārēk lāqāḥtī ūbērēk wəlōʾ ʾăšībennāh"
      [ ⟨"כָּזַב", "kāzab", "Piel imperfect with waw wīkazzēb denying that God lies.",
          ["lie", "deceive", "prove false"]⟩,
        ⟨"נָחַם", "nāḥam", "Hithpael imperfect pausal wəyitneḥām denying that God changes his mind like a human.",
          ["change one's mind", "regret", "relent"]⟩,
        ⟨"קוּם", "qūm", "Hiphil imperfect with feminine object suffix yəqīmennāh asking whether God speaks and does not fulfill it.",
          ["fulfill", "establish", "make stand"]⟩ ]
      [ mtWitness "Numbers 23:19-20"
          "MT reads third masculine singular ūbērēk ('and he has blessed') in 23:20.",
        ⟨"Samaritan Pentateuch and Septuagint, Numbers 23:19-20",
          "SP (אברך) and LXX (εὐλογήσω) read first person ('I will bless') in 23:20; LXX translates wīkazzēb in 23:19 as διαρτηθῆναι ('be hung in suspense/deceived').",
          "First-person versus third-person verbal variant in 23:20."⟩ ]
      "Prophetic oracle spoken by a non-Israelite"
      "Balaam delivers YHWH's second oracle to Balak king of Moab, explaining why he cannot reverse the blessing spoken over Israel.",

    hebrewSource "SRC.SE1.NUM.25.1-13" "Phinehas' spear, the end of the plague, and the covenant of peace"
      "Numbers" "Numbers 25:1-13"
      "וַיִּקַּח רֹמַח בְּיָדוֹ … וַיִּדְקֹר אֶת־שְׁנֵיהֶם … וַתֵּעָצַר הַמַּגֵּפָה … בְּקַנְאוֹ אֶת־קִנְאָתִי בְּתוֹכָם … הִנְנִי נֹתֵן לוֹ אֶת־בְּרִיתִי שָׁלוֹם"
      "wayyiqqaḥ rōmaḥ bəyādō … wayyidqōr ʾet-šənēhem … wattēʿāṣar hammaggēpāh … bəqanʾō ʾet-qinʾātī bətōkām … hinənī nōtēn lō ʾet-bərītī šālōm"
      [ ⟨"קִנְאָה", "qinʾāh", "Piel infinitive construct plus cognate noun bəqanʾō ʾet-qinʾātī in 25:11 characterizing Phinehas' act.",
          ["zeal", "jealous devotion", "ardor"]⟩,
        ⟨"בְּרִיתִי שָׁלוֹם", "bərītī šālōm", "Appositional phrase naming the priestly covenant granted to Phinehas in 25:12.",
          ["my covenant of peace", "covenant of wholeness"]⟩,
        ⟨"כָּפַר", "kāpar", "Piel wayyiqtol wayəkappēr in 25:13 stating that Phinehas made atonement for the Israelites.",
          ["make atonement", "avert wrath"]⟩ ]
      [ mtWitness "Numbers 25:7-8, Numbers 25:11-12"
          "MT scribal tradition preserves a broken waw (waw qetiʿah) in šālōm at 25:12, which later rabbinic and medieval commentators noted in discussion of the text.",
        ⟨"Septuagint (Old Greek) and 4QNumᵇ (4Q27), Numbers 25:11-13",
          "LXX translates bəqanʾō ʾet-qinʾātī as ἐν τῷ ζηλῶσαί μου τὸν ζῆλον, vocabulary later echoed in 1 Maccabees 2:26, 54. 4Q27 preserves portions of Numbers 25.",
          "Stable consonantal wording across ancient witnesses."⟩ ]
      "Wilderness apostasy and priestly-covenant narrative"
      "During a plague at Shittim after Baal-Peor apostasy, Phinehas spears an Israelite man and a Midianite woman, the plague stops, and YHWH speaks to Moses granting Phinehas a covenant of priesthood.",

    hebrewSource "SRC.SE1.NUM.27.1-11" "The daughters of Zelophehad petition for inheritance rights"
      "Numbers" "Numbers 27:1-11"
      "לָמָּה יִגָּרַע שֵׁם־אָבִינוּ מִתּוֹךְ מִשְׁפַּחְתּוֹ … כֵּן בְּנוֹת צְלָפְחָד דֹּבְרֹת נָתֹן תִּתֵּן לָהֶם אֲחֻזַּת נַחֲלָה … אִישׁ כִּי־יָמוּת וּבֵן אֵין לוֹ וְהַעֲבַרְתֶּם אֶת־נַחֲלָתוֹ לְבִתּוֹ"
      "lāmmāh yiggāraʿ šēm-ʾābīnū mittōk mišpaḥtō … kēn bənōt ṣəlopḥād dōbərōt nātōn tittēn lāhem ʾăḥuzzat naḥălāh … ʾīš kī-yāmūt ūbēn ʾēn lō wəhaʿăbartem ʾet-naḥălātō ləbittō"
      [ ⟨"כֵּן", "kēn", "Predicate adverb/adjective in 27:7 expressing YHWH's affirmation that the five sisters speak rightly.",
          ["right", "just", "sound"]⟩,
        ⟨"נַחֲלָה", "naḥălāh", "Feminine singular noun denoting ancestral tribal land allotment.",
          ["inheritance", "patrimony", "heritable allotment"]⟩,
        ⟨"חֻקַּת מִשְׁפָּט", "ḥuqqat mišpāṭ", "Construct legal formula in 27:11 establishing a standing inheritance statute.",
          ["statute of judgment", "binding legal precedent"]⟩ ]
      [ mtWitness "Numbers 27:4, Numbers 27:7-8"
          "MT has masculine plural suffix lāhem in 27:7 referring to the five daughters; Numbers 36:1-12 later adds an intra-tribal marriage proviso to keep the land within Manasseh.",
        ⟨"Samaritan Pentateuch and Septuagint, Numbers 27:7",
          "SP regularizes the pronoun to feminine להן, and LXX confirms YHWH's approval (ὀρθῶς θυγατέρες Σαλπααδ λελαλήκασιν, 'rightly have the daughters of Zelophehad spoken').",
          "Stable across MT, SP, DSS (4Q27), and LXX."⟩ ]
      "Public legal petition and statutory ruling"
      "Mahlah, Noah, Hoglah, Milcah, and Tirzah stand before Moses, Eleazar, the leaders, and the assembly at the tent of meeting; Moses brings their case to YHWH, who issues an inheritance statute.",

    hebrewSource "SRC.SE1.NUM.31.7-18" "The Midian campaign and Moses' order regarding the captives"
      "Numbers" "Numbers 31:7-18"
      "וַיַּהַרְגוּ כָּל־זָכָר … וְעַתָּה הִרְגוּ כָל־זָכָר בַּטָּף וְכָל־אִשָּׁה יֹדַעַת אִישׁ לְמִשְׁכַּב זָכָר הֲרֹגוּ׃ וְכֹל הַטַּף בַּנָּשִׁים אֲשֶׁר לֹא־יָדְעוּ מִשְׁכַּב זָכָר הַחֲיוּ לָכֶם"
      "wayyahargū kol-zākār … wəʿattāh hirgū kol-zākār baṭṭāp wəkol-ʾiššāh yōdaʿat ʾīš ləmiškab zākār hărōgū / wəkōl haṭṭap bannāšīm ʾăšer lōʾ-yādəʿū miškab zākār haḥăyū lākem"
      [ ⟨"טַף", "ṭap", "Collective masculine singular noun designating young children and household dependents.",
          ["children", "little ones", "dependents"]⟩,
        ⟨"הָרַג", "hārag", "Qal imperative masculine plural hirgū and pausal hărōgū in 31:17 ordering the killing of male children and non-virgin women.",
          ["kill", "slay", "put to death"]⟩,
        ⟨"חָיָה", "ḥāyāh", "Hiphil imperative masculine plural haḥăyū followed by lākem ('for yourselves') in 31:18.",
          ["keep alive", "spare as captives"]⟩ ]
      [ mtWitness "Numbers 31:7, Numbers 31:17-18"
          "MT reports YHWH's command to avenge Israel on Midian in 31:1-2, while the specific order in 31:14-18 to kill captive boys and non-virgin women and spare virgin girls is spoken by an angry Moses.",
        ⟨"Septuagint (Old Greek) and 4QNumᵇ (4Q27), Numbers 31:17-18",
          "LXX translates haḥăyū lākem as ζωγρήσατε αὐτάς ('take them alive') and reproduces the commands of 31:17-18 directly; SP and 4Q27 align with MT.",
          "Consistent wording across MT, SP, DSS, and LXX."⟩ ]
      "Priestly war and spoil narrative"
      "Moses goes out to meet the returning Israelite officers outside the camp after the Midian campaign and issues directives concerning the captives.",

    hebrewSource "SRC.SE1.NUM.35.9-34" "Cities of refuge, witness threshold, and ban on blood-ransom"
      "Numbers" "Numbers 35:9-34"
      "עָרֵי מִקְלָט תִּהְיֶינָה לָכֶם וְנָס שָׁמָּה רֹצֵחַ מַכֵּה־נֶפֶשׁ בִּשְׁגָגָה … עַד־עָמְדוֹ לִפְנֵי הָעֵדָה לַמִּשְׁפָּט … וְעֵד אֶחָד לֹא־יַעֲנֶה בְנֶפֶשׁ לָמוּת׃ וְלֹא־תִקְחוּ כֹפֶר לְנֶפֶשׁ רֹצֵחַ"
      "ʿārē miqlāṭ tihyeynāh lākem wənās šāmmāh rōṣēaḥ makkēh-nepeš bišgāgāh … ʿad-ʿomdō lipnē hāʿēdāh lammišpāṭ … wəʿēd ʾeḥād lōʾ-yaʿăneh bənepeš lāmūt / wəlōʾ-tiqḥū kōper lənepeš rōṣēaḥ"
      [ ⟨"מִקְלָט", "miqlāṭ", "Masculine singular noun naming six asylum cities distributed on both sides of the Jordan.",
          ["refuge", "asylum", "sanctuary town"]⟩,
        ⟨"בִּשְׁגָגָה", "bišgāgāh", "Prepositional phrase distinguishing unintended killing from intentional murder.",
          ["unintentionally", "by accident", "without malice"]⟩,
        ⟨"כֹּפֶר", "kōper", "Masculine singular noun forbidden in 35:31-32 as a monetary buyout for a murderer's life.",
          ["ransom", "monetary buyout", "blood-money"]⟩ ]
      [ mtWitness "Numbers 35:11-12, Numbers 35:30-31"
          "MT opens the asylum cities to native Israelites, resident aliens, and temporary sojourners alike (35:15), requires more than one witness for a death sentence (35:30), and forbids taking kōper for a murderer (35:31).",
        ⟨"Septuagint (Old Greek) and 4QNumᵇ (4Q27), Numbers 35:11-31",
          "LXX renders ʿārē miqlāṭ as φυγαδευτήρια ('refuge places') and kōper as λύτρα ('ransom'); 4Q27 preserves parts of Numbers 35.",
          "Highly stable across MT, SP, DSS, and LXX."⟩ ]
      "Priestly homicide and asylum statute"
      "YHWH instructs Moses regarding Israelite courts, blood avengers, and all residents in Canaan on asylum cities, assembly trials, witness thresholds, and the ban on blood-ransom.",

    -- =========================================================================
    -- DEUTERONOMY (8)
    -- =========================================================================
    hebrewSource "SRC.SE1.DEUT.1.16-17" "Moses' charge to judges for fearless and impartial hearing"
      "Deuteronomy" "Deuteronomy 1:16-17"
      "שָׁמֹעַ בֵּין־אֲחֵיכֶם וּשְׁפַטְתֶּם צֶדֶק … וּבֵין גֵּרוֹ׃ לֹא־תַכִּירוּ פָנִים בַּמִּשְׁפָּט כַּקָּטֹן כַּגָּדֹל תִּשְׁמָעוּן לֹא תָגוּרוּ מִפְּנֵי־אִישׁ כִּי הַמִּשְׁפָּט לֵאלֹהִים הוּא"
      "šāmōaʿ bēn-ʾăḥēkem ūšəpaṭtem ṣedeq … ūbēn gērō / lōʾ-takkīrū pānīm bammišpāṭ kaqqāṭōn kaggādōl tišmāʿūn lōʾ tāgūrū mippənē-ʾīš kī hammišpāṭ lēʾlōhīm hūʾ"
      [ ⟨"נָכַר פָּנִים", "nākar pānīm", "Hiphil idiom ('recognize faces') forbidding partiality in judgment.",
          ["show partiality", "play favorites"]⟩,
        ⟨"גּוּר", "gūr", "Qal imperfect second masculine plural tāgūrū (root II: 'dread/be afraid of'), forbidding fear of any person in court.",
          ["fear", "be intimidated by", "shrink from"]⟩,
        ⟨"מִשְׁפָּט", "mišpāṭ", "Masculine singular noun with definite article declared in 1:17 to belong to God.",
          ["judgment", "justice", "adjudication"]⟩ ]
      [ mtWitness "Deuteronomy 1:16-17"
          "MT pairs hearing cases involving a resident alien (gērō) and small and great alike with the closing clause 'for judgment belongs to God'.",
        ⟨"Septuagint (Old Greek) and 4QDeutʰ (4Q35), Deuteronomy 1:16-17",
          "LXX translates lōʾ-takkīrū pānīm as οὐκ ἐπιγνώσῃ πρόσωπον ἐν κρίσει; 4Q35 preserves early Qumran text of Deuteronomy 1.",
          "Stable across MT, SP, DSS, and LXX."⟩ ]
      "Deuteronomic historical prologue and judicial charge"
      "Moses recalls before Israel in Moab the charge he gave to the appointed judges at Horeb.",

    hebrewSource "SRC.SE1.DEUT.13.1-11" "Signs from a prophet urging other gods and capital penalties"
      "Deuteronomy" "Deuteronomy 13:1-11"
      "וְנָתַן אֵלֶיךָ אוֹת אוֹ מוֹפֵת׃ וּבָא הָאוֹת וְהַמּוֹפֵת … לֹא תִשְׁמַע אֶל־דִּבְרֵי הַנָּבִיא הַהוּא … כִּי מְנַסֶּה יְהוָה אֱלֹהֵיכֶם אֶתְכֶם … כִּי הָרֹג תַּהַרְגֶנּוּ"
      "wənātan ʾēleykā ʾōt ʾō mōpēt / ūbāʾ hāʾōt wəhammōpēt … lōʾ tišmaʿ ʾel-dibrē hannābīʾ hahūʾ … kī mənasseh YHWH ʾĕlōhēkem ʾetkem … kī hārōg tahargennū"
      [ ⟨"אוֹת וּמוֹפֵת", "ʾōt ūmōpēt", "Paired nouns for signs or wonders announced by a prophet or dreamer in 13:2-3.",
          ["sign and wonder", "portent", "miracle"]⟩,
        ⟨"נָסָה", "nāsāh", "Piel participle masculine singular mənasseh explaining the event as YHWH testing Israel's love.",
          ["test", "prove", "examine"]⟩,
        ⟨"סָרָה", "sārāh", "Feminine singular noun in MT 13:6 (English 13:5) designating turning aside or rebellion against YHWH.",
          ["rebellion", "defection", "apostasy"]⟩ ]
      [ mtWitness "Deuteronomy 13:2-4, Deuteronomy 13:10 (English 13:1-11)"
          "English 13:1-11 corresponds to MT 13:2-12. In MT 13:10 (English 13:9), MT reads kī hārōg tahargennū ('you shall surely kill him'), followed by 'your hand shall be first against him to put him to death'.",
        ⟨"Septuagint (Old Greek) and Temple Scroll (11Q19 col. LIV), Deuteronomy 13:9",
          "LXX reads ἀναγγέλλων ἀναγγελεῖς περὶ αὐτοῦ ('you shall surely report about him'), reflecting Hebrew הגד תגיד rather than MT's הרג תהרגנו. 11Q19 adapts Deuteronomy 13 closely.",
          "MT versus LXX verbal variant at 13:9 (MT 13:10)."⟩ ]
      "Deuteronomic loyalty and apostasy statute"
      "Moses instructs Israel on how to respond to a prophet whose sign comes true and to a family member or friend who secretly urges worship of other gods.",

    hebrewSource "SRC.SE1.DEUT.20.10-20" "Siege terms, local-city ban, and fruit-tree prohibition"
      "Deuteronomy" "Deuteronomy 20:10-20"
      "וְקָרָאתָ אֵלֶיהָ לְשָׁלוֹם … יִהְיוּ לְךָ לָמַס וַעֲבָדוּךָ … רַק מֵעָרֵי הָעַמִּים הָאֵלֶּה … לֹא תְחַיֶּה כָּל־נְשָׁמָה׃ כִּי־הַחֲרֵם תַּחֲרִימֵם … לֹא־תַשְׁחִית אֶת־עֵצָהּ … כִּי הָאָדָם עֵץ הַשָּׂדֶה"
      "wəqārāʾtā ʾēleyhā ləšālōm … yihyū ləkā lāmas waʿăbādūkā … raq mēʿārē hāʿammīm hāʾēlleh … lōʾ təḥayyeh kol-nəšāmāh / kī-haḥărēm taḥărīmēm … lōʾ-tašḥīt ʾet-ʿēṣāh … kī hāʾādām ʿēṣ haśśādeh"
      [ ⟨"מַס", "mas", "Masculine singular noun for tributary forced labor imposed on distant cities that accept terms of peace.",
          ["forced labor", "corvee tribute"]⟩,
        ⟨"חָרַם", "ḥāram", "Hiphil infinitive absolute plus imperfect haḥărēm taḥărīmēm commanding complete destruction of named local peoples in 20:16-18.",
          ["devote utterly to destruction", "place under the ban"]⟩,
        ⟨"שָׁחַת", "šāḥat", "Hiphil imperfect lōʾ-tašḥīt in 20:19 forbidding cutting down fruit-bearing trees during a siege.",
          ["destroy", "ruin", "lay waste"]⟩ ]
      [ mtWitness "Deuteronomy 20:10-11, Deuteronomy 20:16-17, Deuteronomy 20:19"
          "MT vocalizes hāʾādām in 20:19 with the definite article rather than an interrogative prefix, producing a longstanding syntactic crux in the clause kī hāʾādām ʿēṣ haśśādeh.",
        ⟨"Septuagint (Old Greek) and 4QDeutᶠ (4Q33), Deuteronomy 20:19",
          "LXX reads μὴ ἄνθρωπος τὸ ξύλον τὸ ἐν τῷ ἀγρῷ ('is the tree in the field a human?'), vocalizing an interrogative prefix (הַאָדָם). 4Q33 attests Deuteronomic war laws.",
          "Vocalization and syntax crux in 20:19; warfare commands stable across witnesses."⟩ ]
      "Deuteronomic siege and warfare statute"
      "Moses gives Israelite military forces separate rules for distant besieged cities, specified Canaanite cities, and fruit-bearing trees around a besieged town.",

    hebrewSource "SRC.SE1.DEUT.21.10-17" "A captive woman taken in war and the firstborn of an unloved wife"
      "Deuteronomy" "Deuteronomy 21:10-17"
      "וּבָכְתָה אֶת־אָבִיהָ וְאֶת־אִמָּהּ יֶרַח יָמִים … וְשִׁלַּחְתָּהּ לְנַפְשָׁהּ וּמָכֹר לֹא־תִמְכְּרֶנָּה בַּכָּסֶף לֹא־תִתְעַמֵּר בָּהּ תַּחַת אֲשֶׁר עִנִּיתָהּ … לֹא יוּכַל לְבַכֵּר אֶת־בֶּן־הָאֲהוּבָה עַל־פְּנֵי בֶן־הַשְּׂנוּאָה הַבְּכֹר"
      "ūbākətāh ʾet-ʾābīhā wəʾet-ʾimmāh yeraḥ yāmīm … wəšillaḥtāh lənapšāh ūmākōr lōʾ-timkərennāh bakkāsep lōʾ-titʿammēr bāh taḥat ʾăšer ʿinnītāh … lōʾ yūkal ləbakkēr ʾet-ben-hāʾăhūbāh ʿal-pənē ben-haśśənūʾāh habbəkōr"
      [ ⟨"עָמַר", "ʿāmar", "Rare Hithpael imperfect titʿammēr (occurring only here and Deuteronomy 24:7), forbidding treating a dismissed captive as merchandise or a slave.",
          ["treat as a slave", "exploit commercially", "deal brutally with"]⟩,
        ⟨"עָנָה", "ʿānāh", "Piel perfect second masculine singular with feminine suffix ʿinnītāh in 21:14 stating the reason she may not be sold.",
          ["humble", "subjugate", "violate"]⟩,
        ⟨"בְּכֹרָה", "bəkōrāh", "Feminine singular noun in 21:17 naming the double portion owed to the firstborn son.",
          ["birthright", "firstborn double portion"]⟩ ]
      [ mtWitness "Deuteronomy 21:13-14, Deuteronomy 21:16"
          "MT places the captive-woman statute directly before the two-wives firstborn inheritance statute.",
        ⟨"Septuagint (Old Greek) and Temple Scroll (11Q19 col. LXIII), Deuteronomy 21:13-14",
          "LXX renders titʿammēr as οὐκ ἀθετήσεις ('you shall not deal treacherously with') and ʿinnītāh as ἐταπείνωσας ('you humbled her'). 11Q19 adds a seven-year ritual purity period before she may touch pure food.",
          "Stable base wording with an expanded purity interval at Qumran."⟩ ]
      "Deuteronomic captive and family-inheritance law"
      "Israelite soldiers taking a captive woman and fathers with two wives are addressed with rules on mourning, dismissal without sale, and the firstborn's double share.",

    hebrewSource "SRC.SE1.DEUT.22.23-29" "Statutes on betrothed and unbetrothed young women in town and field"
      "Deuteronomy" "Deuteronomy 22:23-29"
      "וְהֶחֱזִיק־בָּהּ הָאִישׁ וְשָׁכַב עִמָּהּ וּמֵת הָאִישׁ … לְבַדּוֹ׃ וְלַנַּעֲרָ לֹא־תַעֲשֶׂה דָבָר אֵין לַנַּעֲרָ חֵטְא מָוֶת … כִּי־יִמְצָא אִישׁ נַעֲרָ בְתוּלָה … וּתְפָשָׂהּ וְשָׁכַב עִמָּהּ … וְנָתַן … חֲמִשִּׁים כֶּסֶף וְלוֹ־תִהְיֶה לְאִשָּׁה תַּחַת אֲשֶׁר עִנָּהּ"
      "wəheḥĕzīq-bāh hāʾīš wəšākab ʿimmāh ūmēt hāʾīš … ləbaddō / wəlannaʿărāh lōʾ-taʿăśeh dābār ʾēn lannaʿărāh ḥēṭʾ māwet … kī-yimṣāʾ ʾīš naʿărāh bətūlāh … ūtəpāśāh wəšākab ʿimmāh … wənātan … ḥămiššīm kesep wəlō-tihyeh ləʾiššāh taḥat ʾăšer ʿinnāh"
      [ ⟨"חָזַק", "ḥāzaq", "Hiphil perfect wəheḥĕzīq-bāh in 22:25 denoting grabbing or overpowering a betrothed young woman in the open country.",
          ["overpower", "seize by force", "assault"]⟩,
        ⟨"תָּפַשׂ", "tāpaś", "Qal perfect with suffix ūtəpāśāh in 22:28, variously read as forcible seizure or laying hold of an unbetrothed young woman.",
          ["seize", "grasp", "lay hold of"]⟩,
        ⟨"עָנָה", "ʿānāh", "Piel perfect ʿinnāh in 22:24 and 22:29 denoting sexual humiliation or violation.",
          ["humble", "violate", "dishonor"]⟩ ]
      [ mtWitness "Deuteronomy 22:25-26, Deuteronomy 22:28-29"
          "MT preserves the Pentateuchal epicene Ketib נער pointed for Qere נַעֲרָה ('young woman') throughout 22:23-29 and uses Hiphil ḥzq in 22:25 alongside Qal tpś in 22:28.",
        ⟨"Samaritan Pentateuch, Septuagint, and Temple Scroll (11Q19 col. LXVI), Deuteronomy 22:25-29",
          "SP regularizes the spelling to נערה; LXX renders both ḥzq (22:25) and tpś (22:28) with forms of βιάζομαι ('force/overpower'). 11Q19 reproduces the sequence closely.",
          "Lexical contrast between MT's two verbs (ḥzq vs tpś) and LXX's uniform rendering with βιάζομαι."⟩ ]
      "Deuteronomic sexual-offense case law"
      "Israelite elders and courts receive three case-laws covering a betrothed young woman in town, a betrothed young woman in open country, and an unbetrothed young woman.",

    hebrewSource "SRC.SE1.DEUT.25.1-3" "Judicial flogging numbered in proportion to guilt and capped at forty"
      "Deuteronomy" "Deuteronomy 25:1-3"
      "כְּדֵי רִשְׁעָתוֹ בְּמִסְפָּר׃ אַרְבָּעִים יַכֶּנּוּ לֹא יֹסִיף פֶּן־יֹסִיף לְהַכֹּתוֹ עַל־אֵלֶּה מַכָּה רַבָּה וְנִקְלָה אָחִיךָ לְעֵינֶיךָ"
      "kədē rišʿātō bəmispār / ʾarbāʿīm yakkennū lōʾ yōsīp pen-yōsīp ləhakkōtō ʿal-ʾēlleh makkāh rabbāh wəniqlāh ʾāḥīkā ləʿēneykā"
      [ ⟨"כְּדֵי", "kədē", "Compound preposition specifying that the number of lashes must match the offense.",
          ["in proportion to", "commensurate with"]⟩,
        ⟨"קָלָה", "qālāh", "Niphal perfect with waw consecutive wəniqlāh (root II) naming the degradation prevented by the forty-lash cap.",
          ["be degraded", "be treated as worthless", "be humiliated"]⟩,
        ⟨"אָח", "ʾāḥ", "Masculine singular noun with suffix ʾāḥīkā ('your brother') applied to the convicted man in 25:3.",
          ["brother", "fellow citizen", "kin"]⟩ ]
      [ mtWitness "Deuteronomy 25:2-3"
          "MT requires the judge to oversee the flogging in his presence (ləpānāw, 25:2), number the strokes in proportion to guilt, and stop at forty.",
        ⟨"Septuagint (Old Greek) and Second Temple Practice (2 Corinthians 11:24; m. Makkot 3:10), Deuteronomy 25:3",
          "LXX translates wəniqlāh as ἀσχημονήσει ('be disgraced/dishonored'). Later Jewish practice limited lashes to thirty-nine so the forty-lash cap would not be exceeded.",
          "Stable textual witness across MT, SP, and LXX."⟩ ]
      "Deuteronomic corporal-penalty statute"
      "Israelite judges administering corporal punishment are bound to proportionate numbered strokes and a forty-lash maximum lest the convicted kinsman be degraded.",

    hebrewSource "SRC.SE1.DEUT.28.1-14" "Conditional blessings spoken over Israel in Moab"
      "Deuteronomy" "Deuteronomy 28:1-14"
      "וְהָיָה אִם־שָׁמוֹעַ תִּשְׁמַע בְּקוֹל יְהוָה אֱלֹהֶיךָ … וּבָאוּ עָלֶיךָ כָּל־הַבְּרָכוֹת הָאֵלֶּה וְהִשִּׂיגֻךָ … וּנְתָנְךָ יְהוָה לְרֹאשׁ וְלֹא לְזָנָב"
      "wəhāyāh ʾim-šāmōaʿ tišmaʿ bəqōl YHWH ʾĕlōheykā … ūbāʾū ʿāleykā kol-habbərākōt hāʾēlleh wəhiśśīgukā … ūnətānəkā YHWH lərōʾš wəlōʾ ləzānāb"
      [ ⟨"שָׁמַע", "šāmaʿ", "Qal infinitive absolute plus imperfect šāmōaʿ tišmaʿ forming the conditional clause in 28:1.",
          ["diligently heed", "listen attentively", "obey"]⟩,
        ⟨"בְּרָכָה", "bərākāh", "Feminine plural noun with definite article said to come upon and overtake the obedient nation.",
          ["blessing", "well-being", "abundant provision"]⟩,
        ⟨"נָשַׂג", "nāśag", "Hiphil perfect third plural with second singular suffix wəhiśśīgukā.",
          ["overtake", "reach", "come upon"]⟩ ]
      [ mtWitness "Deuteronomy 28:1-2, Deuteronomy 28:13"
          "MT opens the covenant sanction list with fourteen verses of blessings before the longer curse list in 28:15-68.",
        ⟨"Septuagint (Old Greek) and 4QDeutᵒ (4Q42) / 4QDeutᶜ (4Q30), Deuteronomy 28:1-14",
          "LXX renders wəhiśśīgukā as εὑρήσουσίν σε ('will find you') and preserves the collective singular national address. Qumran copies confirm the MT structure closely.",
          "Stable across MT, SP, DSS, and LXX."⟩ ]
      "Covenant blessing series"
      "Moses addresses Israel collectively in the second-person singular in Moab before crossing the Jordan.",

    hebrewSource "SRC.SE1.DEUT.32.8-9" "The Most High divides the nations and YHWH's portion is Israel"
      "Deuteronomy" "Deuteronomy 32:8-9"
      "בְּהַנְחֵל עֶלְיוֹן גּוֹיִם בְּהַפְרִידוֹ בְּנֵי אָדָם יַצֵּב גְּבֻלֹת עַמִּים לְמִסְפַּר בְּנֵי יִשְׂרָאֵל׃ כִּי חֵלֶק יְהוָה עַמּוֹ יַעֲקֹב חֶבֶל נַחֲלָתוֹ"
      "bəhanḥēl ʿelyōn gōyim bəhaprīdō bənē ʾādām yaṣṣēb gəbulōt ʿammīm ləmispar bənē yiśrāʾēl / kī ḥēleq YHWH ʿammō yaʿăqōb ḥebel naḥălātō"
      [ ⟨"עֶלְיוֹן", "ʿelyōn", "Divine epithet meaning Most High, followed in 32:9 by the covenant name YHWH.",
          ["Most High", "Elyon"]⟩,
        ⟨"בְּנֵי אֱלֹהִים", "bənē ʾĕlōhīm", "Variant phrase attested at Qumran (4QDeutʲ בני אלוהים) and Old Greek (υἱῶν θεοῦ) where MT and SP read bənē yiśrāʾēl.",
          ["sons of God", "divine beings", "heavenly assembly"]⟩,
        ⟨"חֵלֶק", "ḥēleq", "Masculine singular noun paired with ḥebel naḥălātō ('allotted inheritance') naming Israel as YHWH's share.",
          ["portion", "allotted share", "lot"]⟩ ]
      [ mtWitness "Deuteronomy 32:8-9"
          "MT and the Samaritan Pentateuch read ləmispar bənē yiśrāʾēl ('according to the number of the sons of Israel') at the close of 32:8.",
        ⟨"Dead Sea Scrolls, 4Q37 (4QDeutʲ), Deuteronomy 32:8",
          "Preserves the unvocalized Hebrew reading בני אלוהים (bny ʾlwhym, 'sons of God') in place of MT's 'sons of Israel'.",
          "Earliest surviving Hebrew manuscript witness to 32:8."⟩,
        ⟨"Septuagint (Old Greek), Deuteronomy 32:8 (including P.Fouad 266 / 848)",
          "P.Fouad 266 and related witnesses read υἱῶν θεοῦ ('sons of God'), while major uncials read ἀγγέλων θεοῦ ('angels of God'), matching a Hebrew Vorlage reading 'sons of God'.",
          "Textual divergence between MT/SP and Qumran/LXX."⟩ ]
      "Archaic song (Song of Moses)"
      "Moses recites a poetic witness before the assembly of Israel recounting the division of the nations and Israel's status as YHWH's allotted people.",

    hebrewSource "SRC.SE1.GEN.1.11-14" "The earth brings forth vegetation and lights mark appointed times"
      "Genesis" "Genesis 1:11-14"
      "וַיֹּאמֶר אֱלֹהִים תַּדְשֵׁא הָאָרֶץ דֶּשֶׁא עֵשֶׂב מַזְרִיעַ זֶרַע עֵץ פְּרִי עֹשֶׂה פְּרִי לְמִינוֹ אֲשֶׁר זַרְעוֹ־בוֹ עַל־הָאָרֶץ וַיְהִי־כֵן׃ וַתּוֹצֵא הָאָרֶץ דֶּשֶׁא … יְהִי מְאֹרֹת בִּרְקִיעַ הַשָּׁמַיִם לְהַבְדִּיל בֵּין הַיּוֹם וּבֵין הַלָּיְלָה וְהָיוּ לְאֹתֹת וּלְמוֹעֲדִים וּלְיָמִים וְשָׁנִים"
      "wayyōʾmer ʾĕlōhīm tadšēʾ hāʾāreṣ dešeʾ ʿēśeb mazrīaʿ zeraʿ ʿēṣ pərī ʿōśeh pərī ləmīnō ʾăšer zarʿō-bō ʿal-hāʾāreṣ wayəhī-kēn / wattōṣēʾ hāʾāreṣ dešeʾ … yəhī məʾōrōt birqīaʿ haššāmayim ləhabdīl bēn hayyōm ūbēn hallāylāh wəhāyū ləʾōtōt ūləmōʿădīm ūləyāmīm wəšānīm"
      [ ⟨"דָּשָׁא", "dāšāʾ", "Hiphil jussive third feminine singular (תַּדְשֵׁא, HVhj3fs) in 1:11 with hāʾāreṣ ('the earth') as grammatical subject.",
          ["sprout", "put forth vegetation", "bring forth greenery"]⟩,
        ⟨"יָצָא", "yāṣāʾ", "Hiphil wayyiqtol third feminine singular (וַתּוֹצֵא) in 1:12 reporting the earth's active execution of the v. 11 command.",
          ["bring forth", "produce", "cause to come out"]⟩,
        ⟨"בָּדַל", "bādal", "Hiphil infinitive construct with lamed (לְהַבְדִּיל) in 1:14 assigning the lights the role of distinguishing day and night.",
          ["divide", "distinguish", "separate"]⟩,
        ⟨"מוֹעֵד", "mōʿēd", "Masculine plural noun (לְמוֹעֲדִים) paired with signs, days, and years in 1:14.",
          ["appointed times", "seasons", "festival calendar markers"]⟩ ]
      [ mtWitness "Genesis 1:11-14"
          "WLC preserves the shift from God's jussive address to the earth (תַּדְשֵׁא הָאָרֶץ, v. 11) to the narrated action of the earth (וַתּוֹצֵא הָאָרֶץ, v. 12), followed by the appointment of lights in v. 14.",
        ⟨"Septuagint (Old Greek) and 4QGen^b / 4QGen^g, Genesis 1:11-14",
          "LXX renders תַּדְשֵׁא as βλαστησάτω ἡ γῆ ('let the earth sprout') and וַתּוֹצֵא as ἐξήνεγκεν ἡ γῆ ('the earth brought forth'), matching MT's subject structure.",
          "Strong agreement across MT, DSS, and Old Greek."⟩ ]
      "Creation narrative"
      "The opening creation narrative reports God commanding the earth to bring forth seed-bearing vegetation and appointing heavenly lights to mark days, seasons, and years."
  ]

/-- Interpretive bridges separating attested Torah Hebrew wording from candidate
readings, including separately identified alternatives for disputed passages. -/
def se1TorahReadings : List ReadingOption :=
  [
    { readingId := "R.SE1.DEUT.30.1-10.HEART_CIRCUMCISION"
      sourceId := "SRC.SE1.DEUT.30.1-10"
      label := "Return, gathering and circumcision of the heart"
      originalBasis := "The same sentence joins circumcision of the heart of the addressee and descendants to loving YHWH."
      formalParameterTag := "formation.heart_circumcision"
      isContested := false },

    { readingId := "R.SE1.NUM.15.27-31.INTENT_AND_ERROR"
      sourceId := "SRC.SE1.NUM.15.27-31"
      label := "Inadvertent sin and action with an uplifted hand"
      originalBasis := "The prepositional phrases בִּשְׁגָגָה and בְּיָד רָמָה mark distinct ways of acting."
      formalParameterTag := "formation.intent_and_error"
      isContested := false },

    { readingId := "R.SE1.NUM.3.7-8.GUARD_AND_SERVE"
      sourceId := "SRC.SE1.NUM.3.7-8"
      label := "Levitical charge at the tent of meeting"
      originalBasis := "The Levites keep the charge and perform service connected with the tabernacle and its furnishings."
      formalParameterTag := "formation.guard_and_serve"
      isContested := false },

    { readingId := "R.SE1.NUM.8.26.GUARD_DUTY"
      sourceId := "SRC.SE1.NUM.8.26"
      label := "Guard duty after regular Levitical service"
      originalBasis := "Verse 26 permits assisting one's brothers in keeping charge while distinguishing the labor from which the Levite retires."
      formalParameterTag := "formation.guard_duty"
      isContested := false },

    -- =========================================================================
    -- GENESIS READINGS (24)
    -- =========================================================================
    { readingId := "R.SE1.GEN.2.1-3.CREATION_REST"
      sourceId := "SRC.SE1.GEN.2.1-3"
      label := "God ceases from work and sets apart the seventh day at creation"
      originalBasis :=
        "In Genesis 2:2-3 God ceases from all the work he made (wayyišbōt), blesses the seventh day, and sanctifies it (wayəqaddēš). Because the verbs occur at the close of creation before Sinai, this reading treats seventh-day rest as established in the creation order itself."
      formalParameterTag := "creation.seventhDayConsecration"
      isContested := false },

    { readingId := "R.SE1.GEN.4.1-7.MORAL_MASTERY"
      sourceId := "SRC.SE1.GEN.4.1-7"
      label := "YHWH warns Cain to master crouching sin before acting"
      originalBasis :=
        "Taking ḥaṭṭāʾt as sin crouching at the doorway (rōbēṣ) and reading the imperfect timšol-bō as a directive ('you must rule over it') makes YHWH's speech a direct summons to Cain to master the threat before attacking Abel."
      formalParameterTag := "agency.moralMasteryOverSin"
      isContested := true },
    { readingId := "R.SE1.GEN.4.1-7.RITUAL_SYNTAX_AMBIGUITY"
      sourceId := "SRC.SE1.GEN.4.1-7"
      label := "Compressed syntax and the Greek variant leave the cause of rejection unspecified"
      originalBasis :=
        "MT states no explicit reason why Abel's offering is regarded and Cain's is not, joins feminine ḥaṭṭāʾt with masculine participle rōbēṣ, and leaves śəʾēt elliptical. LXX translates the clause around ritual division ('if you offered rightly but did not divide rightly'), showing early uncertainty over the Hebrew wording."
      formalParameterTag := "exegesis.cainOfferingSyntaxAmbiguity"
      isContested := true },

    { readingId := "R.SE1.GEN.6.1-4.DIVINE_COUNCIL"
      sourceId := "SRC.SE1.GEN.6.1-4"
      label := "The phrase bənē-hāʾĕlōhīm denotes heavenly beings taking human women"
      originalBasis :=
        "In Job 1:6 and 38:7, bənē-hāʾĕlōhīm designates members of the heavenly assembly. Reading the phrase the same way here, as in Codex Alexandrinus ('angels of God'), 1 Enoch, and Jubilees, takes 6:1-4 to report unions between divine beings and human women before the flood."
      formalParameterTag := "cosmology.heavenlyBoundaryTransgression"
      isContested := true },
    { readingId := "R.SE1.GEN.6.1-4.HUMAN_DYNASTIC"
      sourceId := "SRC.SE1.GEN.6.1-4"
      label := "Human rulers or a separate human line explain bənē-hāʾĕlōhīm"
      originalBasis :=
        "Other Jewish and Christian readers take bənē-hāʾĕlōhīm to refer to human rulers or to the descendants of Seth taking wives from the line of Cain. On either reading, the 120 years in 6:3 can denote a human lifespan cap or a pre-flood countdown, as in 4Q252."
      formalParameterTag := "exegesis.humanDynasticNephilim"
      isContested := true },

    { readingId := "R.SE1.GEN.9.20-27.BOUNDED_CANAAN_ETIOLOGY"
      sourceId := "SRC.SE1.GEN.9.20-27"
      label := "Noah's curse names Canaan alone, not Ham or other descendants"
      originalBasis :=
        "MT, SP, the oldest LXX manuscripts, and 4Q252 all name Canaan (kənāʿan), not Ham, as the object of Noah's spoken curse (ʾārūr kənāʿan). The saying is uttered by Noah rather than YHWH and applies strictly to Canaan in relation to Shem and Japheth."
      formalParameterTag := "ethics.curseLimitedToCanaan"
      isContested := true },
    { readingId := "R.SE1.GEN.9.20-27.VICARIOUS_CURSE_TENSION"
      sourceId := "SRC.SE1.GEN.9.20-27"
      label := "The curse transfers servitude to Canaan for his father Ham's act"
      originalBasis :=
        "In the narrative sequence, Ham sees his father's nakedness (9:22), yet Noah pronounces ʿebed ʿăbādīm ('slave of slaves') upon Ham's son Canaan (9:25-27). The text records this transfer of penalty to a descendant without narratorial explanation or dissent."
      formalParameterTag := "ethics.vicariousCurseTension"
      isContested := true },

    { readingId := "R.SE1.GEN.14.18-20.NON_ISRAELITE_PRIEST"
      sourceId := "SRC.SE1.GEN.14.18-20"
      label := "Melchizedek acts as a priest of El Elyon outside Abram's household"
      originalBasis :=
        "Melchizedek, king of Salem, is explicitly called kōhēn ləʾēl ʿelyōn ('priest of God Most High', qōnēh šāmayim wāʾāreṣ) and blesses Abram. In 14:22 Abram swears by YHWH ʾĒl ʿElyōn, linking the title to Israel's God."
      formalParameterTag := "revelation.nonIsraelitePriestRecognition"
      isContested := true },
    { readingId := "R.SE1.GEN.14.18-20.TYPOLOGICAL_EXPANSION"
      sourceId := "SRC.SE1.GEN.14.18-20"
      label := "Genesis 14:20 leaves the tithe-giver implicit and gives no priestly succession"
      originalBasis :=
        "MT leaves the subject of wayyitten-lō ('and he gave him a tenth') unexpressed in 14:20 (1QapGen supplies Abram explicitly). The narrative names no ongoing priestly order; that connection enters only in later texts such as Psalm 110:4 and Hebrews 7."
      formalParameterTag := "exegesis.melchizedekTypologyBridge"
      isContested := true },

    { readingId := "R.SE1.GEN.16.1-14.DIVINE_SOLIDARITY_EL_ROI"
      sourceId := "SRC.SE1.GEN.16.1-14"
      label := "YHWH hears Hagar's affliction, promises offspring, and receives the name El-Roi"
      originalBasis :=
        "The messenger tells Hagar that YHWH has heard her affliction (kī-šāmaʿ YHWH ʾel-ʿonyēk), promises to multiply her offspring greatly (16:10), and receives from her the name ʾĒl Rŏʾī ('God of seeing'), the only scene in Genesis where a human character names God."
      formalParameterTag := "justice.godSeesAbusedHagar"
      isContested := true },
    { readingId := "R.SE1.GEN.16.1-14.SUBMISSION_DIRECTIVE_TENSION"
      sourceId := "SRC.SE1.GEN.16.1-14"
      label := "The messenger commands Hagar to return and submit under Sarai's hand"
      originalBasis :=
        "Using the same root ʿnh that described Sarai's harsh treatment in 16:6 (watəʿannehā), the messenger commands Hagar in 16:9 to return and submit (šūbī ... wəhitʿannī taḥat yādeyhā). The narrative leaves open whether the command serves her immediate wilderness survival or leaves her subject to Sarai's household control."
      formalParameterTag := "ethics.hagarReturnDirectiveTension"
      isContested := true },

    { readingId := "R.SE1.GEN.17.1-8.EL_SHADDAI_COVENANT"
      sourceId := "SRC.SE1.GEN.17.1-8"
      label := "El Shaddai pledges a covenant extending to Abraham's descendants"
      originalBasis :=
        "The speaker identifies himself in v. 1 and calls the covenant 'my covenant' in v. 7. Its named beneficiaries are Abraham and his descendants through their generations, and v. 8 attaches the promise of Canaan."
      formalParameterTag := "covenant.elShaddaiPatriarchalPromise"
      isContested := false },
    { readingId := "R.SE1.GEN.17.1-8.SHADDAI_ETYMOLOGY_DEBATED"
      sourceId := "SRC.SE1.GEN.17.1-8"
      label := "The derivation of the title Shaddai remains disputed"
      originalBasis :=
        "Genesis gives no gloss for šadday. One proposal compares Akkadian šadû ('mountain'). Another relates the title to Hebrew šādad ('devastate'), echoed in the wordplay šōd miššadday in Isaiah 13:6. The cognate plural šdyn at Deir 'Alla leaves the derivation open."
      formalParameterTag := "philology.shaddaiEtymology"
      isContested := true },

    { readingId := "R.SE1.GEN.19.1-14.MOB_VIOLENCE_INHOSPITALITY"
      sourceId := "SRC.SE1.GEN.19.1-14"
      label := "All the town's men demand to violate Lot's guests and mock his alien status"
      originalBasis :=
        "Genesis 19:4 states that all the people from every quarter (kol-hāʿām miqqāṣeh) surrounded Lot's house, demanded wənēdəʿāh ʾōtām (echoed by the sexual idiom in 19:8 and LXX συγγενώμεθα), and taunted Lot for coming to sojourn (lāgūr, 19:9). Ezekiel 16:49-50 later summarizes Sodom's guilt as pride, excess, and neglect of the poor and needy."
      formalParameterTag := "ethics.sodomMobAssaultInhospitality"
      isContested := true },
    { readingId := "R.SE1.GEN.19.1-14.LOT_MORAL_COMPROMISE"
      sourceId := "SRC.SE1.GEN.19.1-14"
      label := "Lot offers his two virgin daughters to the crowd in place of his guests"
      originalBasis :=
        "In 19:8 Lot offers to bring out his two daughters who have not known a man (ʾăšer lōʾ-yādəʿū ʾīš) so the crowd may do to them as they see fit, while shielding his male guests under his roof. The narrator records the offer directly without excusing it."
      formalParameterTag := "ethics.lotDaughtersOfferHorror"
      isContested := true },

    { readingId := "R.SE1.GEN.21.8-21.ISHMAEL_HEARD_PROMISED"
      sourceId := "SRC.SE1.GEN.21.8-21"
      label := "God designates offspring through Isaac while hearing and blessing Ishmael"
      originalBasis :=
        "While 21:12 specifies that Abraham's named offspring will be through Isaac, 21:17-20 states twice that God heard the boy's voice where he is (baʾăšer hūʾ-šām), opens Hagar's eyes to a well, pledges to make Ishmael a great nation (gōy gādōl), and states that God was with the boy as he grew."
      formalParameterTag := "election.particularityWithoutAbandonment"
      isContested := true },
    { readingId := "R.SE1.GEN.21.8-21.EXPULSION_ENDORSEMENT_TENSION"
      sourceId := "SRC.SE1.GEN.21.8-21"
      label := "God tells Abraham to heed Sarah's demand to cast out Hagar and Ishmael"
      originalBasis :=
        "Although Sarah's demand distresses Abraham greatly (21:11), God instructs him šəmaʿ bəqōlāh ('listen to her voice', 21:12). Abraham then sends Hagar and Ishmael away with bread and a skin of water into the wilderness of Beersheba, where the water runs out before the messenger intervenes."
      formalParameterTag := "ethics.hagarExpulsionTension"
      isContested := true },

    { readingId := "R.SE1.GEN.28.10-22.UNMERITED_PRESENCE"
      sourceId := "SRC.SE1.GEN.28.10-22"
      label := "YHWH appears to fleeing Jacob at Luz and renews the ancestral promise"
      originalBasis :=
        "While Jacob flees alone from Esau, YHWH stands beside him or above the stairway (ʿālāw, 28:13), promises land, protection, and blessing for all families of the earth (28:14-15), and draws from Jacob the recognition ʾākēn yēš YHWH bammāqōm hazzeh wəʾānōkī lōʾ yādāʿtī ('surely YHWH is in this place and I did not know it')."
      formalParameterTag := "presence.unmeritedBethelEncounter"
      isContested := false },

    { readingId := "R.SE1.GEN.32.22-32.DIRECT_THEOPHANY"
      sourceId := "SRC.SE1.GEN.32.22-32"
      label := "The naming and Peniel sayings identify the wrestler directly with God"
      originalBasis :=
        "The renaming clause in MT 32:29 (śārītā ʿim-ʾĕlōhīm, 'you have striven with God') and Jacob's naming of Peniel in 32:31 (rāʾītī ʾĕlōhīm pānīm ʾel-pānīm, 'I have seen God face to face') identify the night opponent directly with God, leaving Jacob blessed and limping."
      formalParameterTag := "theophany.directWrestlingEncounter"
      isContested := true },
    { readingId := "R.SE1.GEN.32.22-32.ANGELIC_MEDIATION"
      sourceId := "SRC.SE1.GEN.32.22-32"
      label := "Genesis 32:25 and Hosea 12:4-5 permit reading the wrestler as an angel"
      originalBasis :=
        "MT 32:25 first introduces the wrestler as ʾīš ('a man'), and Hosea 12:4-5 parallels ʾĕlōhīm with malʾāk ('messenger/angel') when recalling the event. Reading Genesis 32 through that parallel treats the physical encounter as mediated by a divine messenger."
      formalParameterTag := "theophany.angelicMediationReading"
      isContested := true },

    { readingId := "R.SE1.GEN.34.1-31.DUAL_CONDEMNATION"
      sourceId := "SRC.SE1.GEN.34.1-31"
      label := "Genesis 34 and 49 condemn both Shechem's act and the brothers' violence"
      originalBasis :=
        "Genesis 34:2 uses the verb wayəʿannehā ('he humbled/violated her') and 34:7 names the deed nəbālāh ('an outrage') in Israel. Jacob rebukes Simeon and Levi in 34:30, and in Genesis 49:5-7 he explicitly curses their anger and calls their weapons instruments of violence."
      formalParameterTag := "ethics.condemnViolationAndMassacre"
      isContested := true },
    { readingId := "R.SE1.GEN.34.1-31.UNRESOLVED_TEXTUAL_SILENCE"
      sourceId := "SRC.SE1.GEN.34.1-31"
      label := "Inside Genesis 34 Jacob objects to regional danger and Dinah has no speech"
      originalBasis :=
        "Within Genesis 34 itself, Jacob's complaint in 34:30 cites the danger of being made odious (ləhabʾīšēnī) among the inhabitants of the land rather than the killing itself. Dinah speaks no words in the chapter, and the brothers' closing question in 34:31 receives no reply."
      formalParameterTag := "ethics.dinahUnresolvedSilence"
      isContested := true },

    { readingId := "R.SE1.GEN.38.1-26.PATRIARCHAL_HYPOCRISY_EXPOSED"
      sourceId := "SRC.SE1.GEN.38.1-26"
      label := "Judah publicly declares Tamar more in the right than himself"
      originalBasis :=
        "Having withheld his son Shelah from levirate duty and ordered Tamar brought out to be burned (38:24), Judah recognizes his pledges (wayyakkēr) and declares ṣādəqāh mimmennī ('she is more in the right than I, because I did not give her to my son Shelah', 38:26)."
      formalParameterTag := "justice.tamarVindicatedOverHypocrisy"
      isContested := true },
    { readingId := "R.SE1.GEN.38.1-26.STRUCTURAL_COERCION_TENSION"
      sourceId := "SRC.SE1.GEN.38.1-26"
      label := "Tamar enforces levirate duty only by disguise under threat of death"
      originalBasis :=
        "In the narrative, the childless widow Tamar has no independent court remedy when Judah withholds Shelah, faces his immediate order hōṣīʾūhā wətiśśārēp ('bring her out and let her be burned', 38:24), and secures her right only by disguising herself and retaining Judah's signet, cord, and staff as proof."
      formalParameterTag := "ethics.levirateStructuralAsymmetry"
      isContested := true },

    -- =========================================================================
    -- EXODUS READINGS (17)
    -- =========================================================================
    { readingId := "R.SE1.EXOD.1.15-21.CIVIL_DISOBEDIENCE"
      sourceId := "SRC.SE1.EXOD.1.15-21"
      label := "The midwives fear God, disobey the king's kill order, and receive divine favor"
      originalBasis :=
        "Because the midwives feared God (wattīreʾnā ... ʾet-hāʾĕlōhīm, 1:17), they did not do what the king of Egypt commanded and kept the newborn boys alive (wattəḥayyeynā). The narrator then reports that God dealt well with them (wayyēṭeb ʾĕlōhīm, 1:20) and gave them households (1:21)."
      formalParameterTag := "politics.civilDisobedienceForLife"
      isContested := true },
    { readingId := "R.SE1.EXOD.1.15-21.DECEPTION_CASUISTRY"
      sourceId := "SRC.SE1.EXOD.1.15-21"
      label := "The narrative leaves open whether divine favor extends to the midwives' report"
      originalBasis :=
        "Exodus 1:19 records the midwives' report to Pharaoh that Hebrew women give birth before a midwife arrives, while 1:20-21 states that God dealt well with them because they feared God (kī-yārəʾū ... ʾet-hāʾĕlōhīm). The wording leaves readers divided on whether God approved only their refusal to kill or also their false explanation to the king."
      formalParameterTag := "ethics.defensiveDeceptionCasuistry"
      isContested := true },

    { readingId := "R.SE1.EXOD.4.10-21.PROLEPTIC_JUDICIAL_HARDENING"
      sourceId := "SRC.SE1.EXOD.4.10-21"
      label := "Exodus 4:21 previews hardening that follows Pharaoh's own refusals"
      originalBasis :=
        "In the surrounding book, Egypt has already enslaved Israel and killed newborn boys (Exodus 1), and across the first five plagues Pharaoh's heart is stated to grow heavy or be hardened by Pharaoh himself before YHWH is made active subject in 9:12. On this reading, 4:21 summarizes the endpoint of that sequence."
      formalParameterTag := "agency.prolepticJudicialHardening"
      isContested := true },
    { readingId := "R.SE1.EXOD.4.10-21.CAUSAL_DETERMINISM_TENSION"
      sourceId := "SRC.SE1.EXOD.4.10-21"
      label := "Exodus 4:21 states YHWH will harden Pharaoh's heart before Moses arrives"
      originalBasis :=
        "In 4:21 YHWH tells Moses before he reaches Egypt, waʾănī ʾăḥazzēq ʾet-libbō wəlōʾ yəšallaḥ ʾet-hāʿām ('and I will harden his heart so that he will not send the people out'). Taken at face value, the first-person Piel verb assigns active causation of Pharaoh's refusal directly to YHWH in advance."
      formalParameterTag := "agency.hardeningDeterminismTension"
      isContested := true },

    { readingId := "R.SE1.EXOD.6.2-8.PATRIARCHAL_CONTINUITY_REVEALED_NAME"
      sourceId := "SRC.SE1.EXOD.6.2-8"
      label := "The God who appeared to the patriarchs pledges to redeem Israel as YHWH"
      originalBasis :=
        "The same first-person speaker says 'I am YHWH' and 'I appeared' to Abraham, Isaac, and Jacob as El Shaddai. Remembering that covenant in vv. 4-5 grounds the promises of deliverance, belonging, and land in vv. 6-8."
      formalParameterTag := "covenant.patriarchalContinuityRevealedName"
      isContested := false },
    { readingId := "R.SE1.EXOD.6.2-8.DIACHRONIC_STRATUM_TENSION"
      sourceId := "SRC.SE1.EXOD.6.2-8"
      label := "The name disclosure has been read as a sign of distinct Pentateuchal traditions"
      originalBasis :=
        "Exodus 6:3 denies that the patriarchs knew God by the name YHWH, while Genesis 12:8 depicts Abram calling on that name. A diachronic reading assigns the accounts to different literary strata. A narrative reading relates knowing the name to the deliverance promised in Exodus 6:6-7."
      formalParameterTag := "exegesis.exodusDivineNameStrata"
      isContested := true },

    { readingId := "R.SE1.EXOD.9.12-16.JUDICIAL_PRESERVATION"
      sourceId := "SRC.SE1.EXOD.9.12-16"
      label := "YHWH's hardening in 9:12 follows prior refusals and heʿĕmadtīkā means keeping alive"
      originalBasis :=
        "Exodus 9:12 is the first plague clause in which YHWH is the explicit subject of hardening (wayəḥazzēq YHWH) after earlier plagues attribute refusal to Pharaoh himself. Immediately after 9:15 states that pestilence could already have cut Pharaoh off, Hiphil heʿĕmadtīkā ('I have kept you standing'; LXX διετηρήθης, 'you have been preserved') explains his continued survival."
      formalParameterTag := "agency.judicialHardeningAfterRefusal"
      isContested := true },
    { readingId := "R.SE1.EXOD.9.12-16.INSTRUMENTAL_SOVEREIGNTY"
      sourceId := "SRC.SE1.EXOD.9.12-16"
      label := "YHWH hardens and keeps Pharaoh standing to display divine power and name"
      originalBasis :=
        "Exodus 9:12 explicitly attributes the hardening to YHWH (wayəḥazzēq YHWH), and 9:16 gives a purpose clause (baʿăbūr harʾōtkā ʾet-kōḥī ūləmaʿan sappēr šəmī) stating that Pharaoh was kept standing to display YHWH's power and proclaim his name throughout the earth (later cited with ἐξήγειρά σε in Romans 9:17)."
      formalParameterTag := "sovereignty.pharaohInstrumentalTension"
      isContested := true },

    { readingId := "R.SE1.EXOD.15.1-18.LIBERATION_KINGSHIP"
      sourceId := "SRC.SE1.EXOD.15.1-18"
      label := "The song acclaims YHWH as king because he rescued Israel at the sea"
      originalBasis :=
        "The victory song opens by praising YHWH for casting horse and rider into the sea (15:1), declares him incomparable among the gods (mī-kāmōkāh bāʾēlim, 15:11), states that he led the redeemed people in steadfast love (15:13), and concludes with the royal acclamation YHWH yimlōk ləʿōlām wāʿed (15:18)."
      formalParameterTag := "deliverance.exodusKingshipHymn"
      isContested := false },

    { readingId := "R.SE1.EXOD.18.13-27.DISTRIBUTED_GOVERNANCE"
      sourceId := "SRC.SE1.EXOD.18.13-27"
      label := "Moses adopts a Midianite priest's counsel to appoint vetted tiered judges"
      originalBasis :=
        "When Jethro, priest of Midian, warns that judging alone will wear out both Moses and the people (nābōl tibbōl, 18:18), Moses follows his advice to appoint tiered leaders over thousands, hundreds, fifties, and tens who are capable, fear God, are trustworthy (ʾanšē ʾĕmet), and hate unjust gain (śōnəʾē bāṣaʿ, 18:21)."
      formalParameterTag := "governance.tieredJudicialDelegation"
      isContested := false },

    { readingId := "R.SE1.EXOD.21.1-11.REGULATORY_CONTAINMENT"
      sourceId := "SRC.SE1.EXOD.21.1-11"
      label := "The statute limits male Hebrew service to six years and specifies duties to a sold daughter"
      originalBasis :=
        "Exodus 21:2 limits a male Hebrew servant's term to six years with free release in the seventh (laḥopšī ḥinnām). For a daughter sold as an ʾāmāh, 21:8-11 forbids sale to a foreign people and requires food, clothing, and marital rights (šəʾērāh kəsūtāh wəʿōnātāh) or release without payment; Deuteronomy 15:12-17 later states seventh-year release for female Hebrew servants as well."
      formalParameterTag := "slavery.debtServiceRegulatoryCaps"
      isContested := true },
    { readingId := "R.SE1.EXOD.21.1-11.PATRIARCHAL_SERVITUDE_STRUCTURE"
      sourceId := "SRC.SE1.EXOD.21.1-11"
      label := "The statute permits a father to sell a daughter and a master to keep a servant's wife and children"
      originalBasis :=
        "Under Exodus 21:4, if a master gives a Hebrew servant a wife, the wife and her children belong to the master (hāʾiššāh wīlādeyhā tihyeh laʾdōneyhā), leaving the servant to choose between departing alone or piercing his ear to serve permanently (ləʿōlām, 21:6). Verse 21:7 also regulates a father selling his daughter as an ʾāmāh without the male seventh-year release rule."
      formalParameterTag := "slavery.exodus21PatriarchalAsymmetry"
      isContested := true },

    { readingId := "R.SE1.EXOD.21.16.ANTI_TRAFFICKING_BAN"
      sourceId := "SRC.SE1.EXOD.21.16"
      label := "Stealing and selling or holding a person carries the death penalty"
      originalBasis :=
        "MT sets the capital formula mōt yūmāt ('shall surely be put to death') on anyone who steals a person (gōnēb ʾīš), whether already sold or still found in the abductor's hand. MT names no ethnic restriction, whereas LXX narrows the object to 'one of the sons of Israel', aligning with Deuteronomy 24:7."
      formalParameterTag := "slavery.kidnappingCapitalBan"
      isContested := false },

    { readingId := "R.SE1.EXOD.21.20-21.26-27.PROTECTIVE_INNOVATION"
      sourceId := "SRC.SE1.EXOD.21.20-21.26-27"
      label := "The law punishes fatal beating and mandates freedom for loss of an eye or tooth"
      originalBasis :=
        "Exodus 21:20 imposes penal reckoning (nāqōm yinnāqēm in MT; explicitly capital mōt yūmāt in SP) on an owner who strikes a male or female servant so that the servant dies under his hand. Verses 21:26-27 require the owner to release the servant free (laḥopšī yəšalləḥennū) for destroying an eye or knocking out a tooth."
      formalParameterTag := "slavery.injuryEmancipationLimit"
      isContested := true },
    { readingId := "R.SE1.EXOD.21.20-21.26-27.PROPERTY_RATIONALE_LOOPHOLE"
      sourceId := "SRC.SE1.EXOD.21.20-21.26-27"
      label := "Surviving a day or two exempts the master because the servant is called his silver"
      originalBasis :=
        "Exodus 21:21 states that if the beaten servant continues for a day or two, the owner shall not be punished (lōʾ yuqqam), giving the explicit reason kī kaspō hūʾ ('for he is his silver'). The statute allows physical beating short of immediate death and treats the servant's value in financial terms."
      formalParameterTag := "slavery.delayedDeathPropertyLoophole"
      isContested := true },

    { readingId := "R.SE1.EXOD.22.25-27.SUBSISTENCE_CREDIT_ETHIC"
      sourceId := "SRC.SE1.EXOD.22.25-27"
      label := "Interest on the poor is banned and a pledged cloak must return by sunset"
      originalBasis :=
        "Exodus 22:25-27 (MT 22:24-26) prohibits acting as a creditor or imposing interest (nešek) on the poor, requires returning a neighbor's pledged cloak before sunset because it is his only covering for sleep, and backs the rule with YHWH's pledge to hear the debtor's outcry (kī-ḥannūn ʾānī, 'for I am gracious')."
      formalParameterTag := "economics.subsistenceProtectionCredit"
      isContested := false },

    { readingId := "R.SE1.EXOD.33.18-23.HIDDENNESS_AND_GOODNESS"
      sourceId := "SRC.SE1.EXOD.33.18-23"
      label := "YHWH answers the request for glory by proclaiming his goodness while veiling his face"
      originalBasis :=
        "When Moses asks to see YHWH's glory (kābōd, 33:18), YHWH replies that he will cause all his goodness (kol-ṭūbī; LXX 'my glory') to pass by and proclaim his Name (33:19), while stating that no human can see his face and live (33:20) and allowing Moses to see only his back (ʾăḥōrāy, 33:23)."
      formalParameterTag := "epistemology.divineHiddennessAndGoodness"
      isContested := false },

    -- =========================================================================
    -- LEVITICUS READINGS (14)
    -- =========================================================================
    { readingId := "R.SE1.LEV.1.1-9.VOLUNTARY_DEVOTION_ATONEMENT"
      sourceId := "SRC.SE1.LEV.1.1-9"
      label := "The offerer presses a hand on the whole offering and priests apply blood for atonement"
      originalBasis :=
        "Leviticus 1:3-9 instructs the offerer to bring an unblemished male animal, press his hand on its head (wəsāmak yādō) so that it is accepted for him to make atonement (wənirṣāh lō ləkappēr ʿālāw), and leave blood handling and altar burning to Aaron's sons."
      formalParameterTag := "worship.burntOfferingIdentification"
      isContested := false },

    { readingId := "R.SE1.LEV.5.1-6.TESTIMONY_AND_CONFESSION"
      sourceId := "SRC.SE1.LEV.5.1-6"
      label := "Withholding testimony incurs guilt and requires spoken confession before offering"
      originalBasis :=
        "Leviticus 5:1 declares that a person who hears a public adjuration while being a witness (ʿēd) who saw or knew the matter bears iniquity (wənāśāʾ ʿăwōnō) if he does not tell. Verse 5:5 requires the guilty party to confess what he sinned in (wəhitwaddāh) before bringing the offering."
      formalParameterTag := "justice.eyewitnessDutyAndConfession"
      isContested := false },

    { readingId := "R.SE1.LEV.11.44-45.LIBERATION_HOLINESS_GROUND"
      sourceId := "SRC.SE1.LEV.11.44-45"
      label := "Israel's call to be holy rests on YHWH's holiness and deliverance from Egypt"
      originalBasis :=
        "Leviticus 11:44-45 joins the command wəhitqaddištem wihyītem qədōšīm ('consecrate yourselves and be holy') to two causal kī clauses: YHWH himself is holy (kī qādōš ʾānī), and YHWH is the one who brought Israel up from Egypt to be their God (hammaʿăleh ʾetkem mēʾereṣ miṣrayim)."
      formalParameterTag := "ethics.holinessGroundedInExodus"
      isContested := false },

    { readingId := "R.SE1.LEV.18.21-28.SYMMETRICAL_LAND_ACCOUNTABILITY"
      sourceId := "SRC.SE1.LEV.18.21-28"
      label := "The Molech ban and expulsion from the land apply alike to prior nations and Israel"
      originalBasis :=
        "Leviticus 18:21 forbids giving any of one's offspring to Molech (ləhaʿăbīr lammōlek), and 18:24-28 warns native Israelites and resident aliens alike that if they defile the land by these practices, the land will vomit them out (tāqīʾ) just as it vomited out the nations before them."
      formalParameterTag := "justice.symmetricalLandAccountability"
      isContested := true },
    { readingId := "R.SE1.LEV.18.21-28.PURITY_VS_MORAL_SCOPE"
      sourceId := "SRC.SE1.LEV.18.21-28"
      label := "Shared defilement terms and LXX's mlk gloss leave ritual versus general scope disputed"
      originalBasis :=
        "Leviticus 18:21-28 groups the Molech clause with sexual prohibitions under shared terms of defilement and abomination (ṭāmēʾ, tōʿēbāh), while LXX renders lammōlek as ἄρχοντι ('to a ruler'). That shared vocabulary leaves open whether the prohibitions function as land-purity boundaries for Canaan or as general rules for all peoples."
      formalParameterTag := "exegesis.leviticus18PurityMoralBoundary"
      isContested := true },

    { readingId := "R.SE1.LEV.19.9-14.UNSEEN_VULNERABILITY_ETHIC"
      sourceId := "SRC.SE1.LEV.19.9-14"
      label := "Gleaning, prompt pay, and protection of the deaf and blind rest on fearing God"
      originalBasis :=
        "Leviticus 19:9-14 mandates leaving field edges and gleanings for the poor and resident alien (leʿānī wəlaggēr), bars holding a hired worker's wages overnight, and forbids cursing a deaf person or placing a stumbling block (mikšōl) before a blind person, concluding with wəyārēʾtā mēʾĕlōheykā ('and you shall fear your God')."
      formalParameterTag := "ethics.protectVulnerableAndDisabled"
      isContested := false },

    { readingId := "R.SE1.LEV.19.26-32.CULTIC_LOYALTY_ELDER_HONOR"
      sourceId := "SRC.SE1.LEV.19.26-32"
      label := "Bans on divination and blood-eating stand beside rising before the aged"
      originalBasis :=
        "Leviticus 19:26-32 forbids eating with blood (LXX 'on the mountains'), seeking omens (tənaḥăšū), consulting mediums, and prostituting a daughter, and then commands rising before a gray head (mippənē śēbāh tāqūm) and honoring an elder's face, closing with 'you shall fear your God; I am YHWH'."
      formalParameterTag := "ethics.elderHonorAndAntiDivination"
      isContested := false },

    { readingId := "R.SE1.LEV.20.1-5.ANTI_COMPLICITY_PRINCIPLE"
      sourceId := "SRC.SE1.LEV.20.1-5"
      label := "If the local people hide their eyes from Molech offerings, YHWH acts directly"
      originalBasis :=
        "After ordering the people of the land (ʿam hāʾāreṣ) to stone anyone giving offspring to Molech (20:2), Leviticus 20:4-5 adds that if they hide their eyes from that man (haʿlēm yaʿlīmū ... ʾet-ʿēnēhem), YHWH himself will set his face against that man and his clan and cut off both him and all who follow him."
      formalParameterTag := "justice.communityComplicityLiability"
      isContested := false },

    { readingId := "R.SE1.LEV.24.17-22.EQUAL_LAW_PROPORTIONAL_CAP"
      sourceId := "SRC.SE1.LEV.24.17-22"
      label := "One statute governs alien and native and caps retaliation in proportion to injury"
      originalBasis :=
        "Leviticus 24:22 closes the homicide and injury clauses with mišpaṭ ʾeḥād yihyeh lākem kaggēr kāʾezrāḥ ('you shall have one legal standard, alike for the resident alien and the native'). Reading fracture-for-fracture and eye-for-eye as a limit on escalation matches later rabbinic law, which assessed monetary compensation for non-fatal injury."
      formalParameterTag := "justice.equalLawForAlienAndNative"
      isContested := true },
    { readingId := "R.SE1.LEV.24.17-22.LITERAL_CORPORAL_TALION"
      sourceId := "SRC.SE1.LEV.24.17-22"
      label := "The clause 'as he did, so shall it be done to him' reads as bodily talion"
      originalBasis :=
        "Leviticus 24:19-20 states kaʾăšer ʿāśāh kēn yēʿāśeh lō ('as he has done, so shall it be done to him') and pairs it with šeber taḥat šeber ('fracture for fracture'), ʿayin taḥat ʿayin ('eye for eye'), and šēn taḥat šēn ('tooth for tooth'), wording that on its face prescribes matching physical retaliation."
      formalParameterTag := "law.literalCorporalTalion"
      isContested := true },

    { readingId := "R.SE1.LEV.25.35-46.PLAIN_CHATTEL_AUTHORIZATION"
      sourceId := "SRC.SE1.LEV.25.35-46"
      label := "Verses 44-46 permit buying foreign slaves as permanent, heritable property"
      originalBasis :=
        "While 25:39-43 and 25:46b bar ruling with harshness (bəpārek) over fellow Israelites, 25:44-46a explicitly permit buying male and female slaves from surrounding nations and resident sojourners' families, bequeathing them to heirs (wəhitnaḥaltem), and holding them as permanent possession (ʾăḥuzzāh, ləʿōlām)."
      formalParameterTag := "slavery.leviticus25ForeignChattelPlain"
      isContested := true },
    { readingId := "R.SE1.LEV.25.35-46.CONCESSIVE_TRAJECTORY"
      sourceId := "SRC.SE1.LEV.25.35-46"
      label := "Concessive readings treat the rule as a bounded ancient regulation, not an ideal"
      originalBasis :=
        "Some readers distinguish the regulated household servitude of Leviticus 25:44-46 from the creation text (Genesis 1:27) and from other Torah rules protecting servants (Sabbath rest in Deuteronomy 5:14, fugitive shelter in Deuteronomy 23:15-16, and injury release in Exodus 21:26-27), treating the statute as a historical concession rather than a permanent ideal."
      formalParameterTag := "slavery.concessiveTrajectoryReading"
      isContested := true },
    { readingId := "R.SE1.LEV.25.35-46.INTRA_CANONICAL_FRICTION"
      sourceId := "SRC.SE1.LEV.25.35-46"
      label := "Permanent foreign slavery stands in tension with Exodus memory and love of the gēr"
      originalBasis :=
        "Leviticus 25:42 grounds the protection of Israelites in their release from Egypt as YHWH's servants, yet 25:44-46 permits permanent ownership of foreign slaves and children of resident sojourners, creating direct tension with the command to love the gēr as oneself (Leviticus 19:33-34) and the kidnapping ban (Exodus 21:16)."
      formalParameterTag := "slavery.intraCanonicalEthicalFriction"
      isContested := true },

    { readingId := "R.SE1.LEV.26.40-45.UNBROKEN_COVENANT_HOPE"
      sourceId := "SRC.SE1.LEV.26.40-45"
      label := "When exiled Israel confesses and humbles its heart, YHWH remembers the covenant"
      originalBasis :=
        "After announcing exile, Leviticus 26:40-45 states that if the people confess their iniquity (wəhitwaddū) and their uncircumcised heart is humbled (yikkānaʿ ləbābām heʿārēl), YHWH will not spurn or abhor them to break his covenant (lōʾ-məʾastīm wəlōʾ-gəʿaltīm ... ləhāpēr bərītī) and will remember the ancestral covenant."
      formalParameterTag := "covenant.exilicConfessionAndMemory"
      isContested := false },

    -- =========================================================================
    -- NUMBERS READINGS (17)
    -- =========================================================================
    { readingId := "R.SE1.NUM.5.11-31.VIGILANTE_DIVERSION"
      sourceId := "SRC.SE1.NUM.5.11-31"
      label := "The ritual moves a husband's unproven suspicion to the sanctuary and can clear the wife"
      originalBasis :=
        "When a husband has a spirit of jealousy without witnesses (5:13-14), the statute channels the dispute to the priest at the sanctuary using water, tabernacle dust, and washed-off ink, with explicit provision for public exoneration (wəniqqətāh, 5:28). Later rabbinic law ended the practice (m. Sotah 9:9)."
      formalParameterTag := "law.sotahVigilanteDiversion"
      isContested := true },
    { readingId := "R.SE1.NUM.5.11-31.GENDERED_HUMILIATION_ASYMMETRY"
      sourceId := "SRC.SE1.NUM.5.11-31"
      label := "Only the accused wife undergoes the public curse ritual while the husband bears no penalty"
      originalBasis :=
        "Numbers 5:11-31 applies only to a wife suspected by her husband, requires unbinding her hair and making her drink curse-water before YHWH even when she has not been unfaithful (5:14, 18), provides no reciprocal procedure for a suspected husband, and declares the husband free of iniquity in 5:31 (wəniqqāh hāʾīš mēʿāwōn)."
      formalParameterTag := "ethics.sotahPatriarchalAsymmetry"
      isContested := true },

    { readingId := "R.SE1.NUM.12.1-15.PROPHETIC_AND_ETHNIC_DEFENSE"
      sourceId := "SRC.SE1.NUM.12.1-15"
      label := "YHWH defends Moses' unique speech with God after the siblings attack his Kushite marriage"
      originalBasis :=
        "After Miriam and Aaron speak against Moses over his Kushite wife (hāʾiššāh hakkušīt, 12:1) and question his sole prophetic role, YHWH defends Moses as faithful in all his house with whom he speaks mouth to mouth (peh ʾel-peh, 12:7-8), answers Moses' brief prayer for Miriam's healing, and halts the camp's march until she returns."
      formalParameterTag := "leadership.mosesKushiteMarriageVindicated"
      isContested := true },
    { readingId := "R.SE1.NUM.12.1-15.MIRIAM_AARON_ASYMMETRY"
      sourceId := "SRC.SE1.NUM.12.1-15"
      label := "Both Miriam and Aaron oppose Moses, yet skin affliction falls on Miriam alone"
      originalBasis :=
        "Numbers 12:1 opens with a feminine singular verb (wattədabbēr) naming Miriam before Aaron, and 12:2 attributes the speech to both; Aaron later admits 'we have acted foolishly' (12:11). Yet skin affliction (məṣōraʿat kaššāleg) and seven-day camp exclusion fall solely on Miriam, while Aaron as priest suffers no physical penalty."
      formalParameterTag := "ethics.miriamAaronPenaltyAsymmetry"
      isContested := true },

    { readingId := "R.SE1.NUM.15.32-36.HIGH_HANDED_CASE_PRECEDENT"
      sourceId := "SRC.SE1.NUM.15.32-36"
      label := "Placed after the high-handed sin law, the assembly holds the man pending a ruling"
      originalBasis :=
        "Immediately following 15:30-31's distinction between inadvertent sin and defiant sin (bəyād rāmāh), the narrative shows bystanders bringing the wood-gatherer to Moses, Aaron, and the assembly, placing him in custody (mišmār) because the penalty was not yet specified (kī lōʾ pōraš, 15:34), and acting only after YHWH's ruling."
      formalParameterTag := "law.highHandedSabbathPrecedent"
      isContested := true },
    { readingId := "R.SE1.NUM.15.32-36.CAPITAL_SEVERITY_TENSION"
      sourceId := "SRC.SE1.NUM.15.32-36"
      label := "The case prescribes stoning by the whole assembly for gathering sticks on the Sabbath"
      originalBasis :=
        "Numbers 15:32-36 specifies no motive or prior warning for the man found gathering sticks (məqōšēš ʿēṣīm) yet records YHWH's command that the whole congregation stone him to death outside the camp (mōt yūmat ... rāgōm ʾōtō bāʾăbānīm), creating tension with later Sabbath sayings such as Mark 2:27."
      formalParameterTag := "ethics.sabbathExecutionDisproportion"
      isContested := true },

    { readingId := "R.SE1.NUM.16.1-35.MEDIATION_AND_INTERCESSION"
      sourceId := "SRC.SE1.NUM.16.1-35"
      label := "YHWH confirms appointed priesthood while Moses pleads to spare the wider assembly"
      originalBasis :=
        "Korah's group cites the holiness of the whole congregation (kol-hāʿēdāh kullām qədōšīm, 16:3) while Moses charges that they seek the priesthood itself (16:10). When wrath threatens the camp, Moses and Aaron appeal to the 'God of the spirits of all flesh' (16:22) not to strike the whole assembly for one man's sin, and the wider crowd is told to step back."
      formalParameterTag := "leadership.korahMediationVindicated"
      isContested := true },
    { readingId := "R.SE1.NUM.16.1-35.HOUSEHOLD_DESTRUCTION_TENSION"
      sourceId := "SRC.SE1.NUM.16.1-35"
      label := "The earth swallows Dathan and Abiram's wives and children alongside the rebels"
      originalBasis :=
        "After Moses appeals in 16:22 against punishing the assembly for one man's sin, the earth opens and swallows Dathan and Abiram together with their wives, sons, and little children standing at their tents (16:27-33). That household destruction contrasts with the individual-liability rule of Deuteronomy 24:16, while Numbers 26:11 later notes that Korah's sons did not die."
      formalParameterTag := "ethics.korahHouseholdCollectiveHarm"
      isContested := true },

    { readingId := "R.SE1.NUM.21.4-9.OBEDIENT_SIGN_NOT_MAGIC"
      sourceId := "SRC.SE1.NUM.21.4-9"
      label := "After Israel confesses, looking at the commanded bronze sign brings life"
      originalBasis :=
        "The sequence begins with Israel's confession (ḥāṭāʾnū, 21:7) and Moses' prayer; YHWH then instructs Moses to mount a bronze serpent on a pole (ʿal-nēs) so that any bitten person who looks at it lives. In 2 Kings 18:4 Hezekiah later breaks the bronze object when people burn incense to it, showing it was not treated as divine in itself."
      formalParameterTag := "healing.obedientSignNotIdol"
      isContested := false },

    { readingId := "R.SE1.NUM.23.19-20.COVENANT_VERACITY"
      sourceId := "SRC.SE1.NUM.23.19-20"
      label := "Balaam's oracle states that God does not lie or reverse a spoken blessing"
      originalBasis :=
        "In answer to Balak's bid to curse Israel, Balaam declares that God is not a human to lie (wīkazzēb) or change his mind (wəyitneḥām), asks whether God speaks without fulfilling it (yəqīmennāh), and states that he cannot turn back the blessing already given (lōʾ ʾăšībennāh, 23:20)."
      formalParameterTag := "theology.divineVeracityUnbought"
      isContested := true },
    { readingId := "R.SE1.NUM.23.19-20.DIVINE_RELENTING_TENSION"
      sourceId := "SRC.SE1.NUM.23.19-20"
      label := "The negated verb yitneḥām contrasts with passages where YHWH relents using the same root"
      originalBasis :=
        "Numbers 23:19 negates the Hithpael of nḥm (wəyitneḥām) of God, whereas Exodus 32:14, 1 Samuel 15:11, and Jonah 3:10 use Niphal forms of the same root nḥm to state that YHWH relented or regretted. Comparing those verses leaves open whether 23:19 denies fickle promise-breaking in context or rules out divine change altogether."
      formalParameterTag := "theology.immutabilityVsRelentingTension"
      isContested := true },

    { readingId := "R.SE1.NUM.25.1-13.EMERGENCY_PLAGUE_INTERVENTION"
      sourceId := "SRC.SE1.NUM.25.1-13"
      label := "Phinehas intervenes during an active plague after Moses' execution order"
      originalBasis :=
        "The narrative sets Phinehas' act amid an ongoing plague that kills 24,000 (25:9) and immediately after Moses orders Israel's judges to execute those yoked to Baal of Peor (25:5). When an Israelite man brings a Midianite woman into the camp in sight of Moses and the assembly, Phinehas spears both and the plague stops (wattēʿāṣar hammaggēpāh, 25:8)."
      formalParameterTag := "crisis.phinehasPlagueHalt"
      isContested := true },
    { readingId := "R.SE1.NUM.25.1-13.ZEALOTRY_VIGILANTISM_HAZARD"
      sourceId := "SRC.SE1.NUM.25.1-13"
      label := "Praising summary spearing as atoning zeal raised concern over imitation"
      originalBasis :=
        "Numbers 25:11-13 praises Phinehas' unilateral spearing without trial as zeal (bəqanʾō ʾet-qinʾātī) that made atonement (wayəkappēr) and grants him a covenant of peace (bərītī šālōm). Later texts show contrasting receptions: 1 Maccabees 2:26, 54 cites Phinehas as a model for armed zeal, whereas rabbinic law (b. Sanhedrin 82a) tightly restricted any attempt to imitate the act."
      formalParameterTag := "ethics.phinehasZealotryVigilantismHazard"
      isContested := true },

    { readingId := "R.SE1.NUM.27.1-11.LEGAL_PRECEDENT_BY_PETITION"
      sourceId := "SRC.SE1.NUM.27.1-11"
      label := "The five sisters' public petition wins divine approval and a permanent inheritance statute"
      originalBasis :=
        "Mahlah, Noah, Hoglah, Milcah, and Tirzah appeal before Moses, Eleazar, the leaders, and the whole congregation that their father's name not be lost for lack of a son (27:1-4). YHWH answers kēn bənōt ṣəlopḥād dōbərōt ('the daughters of Zelophehad speak rightly', 27:7) and issues a standing statute of judgment (ḥuqqat mišpāṭ, 27:8-11), later bounded by the intra-tribal marriage clause in Numbers 36."
      formalParameterTag := "justice.zelophehadDaughtersPrecedent"
      isContested := false },

    { readingId := "R.SE1.NUM.31.7-18.PLAIN_WAR_ATROCITY"
      sourceId := "SRC.SE1.NUM.31.7-18"
      label := "Moses commands killing captive boys and non-virgin women and keeping virgin girls"
      originalBasis :=
        "In Numbers 31:17-18, attested without mitigation across MT, SP, 4Q27, and LXX, Moses commands the officers to kill every male among the little ones (hirgū kol-zākār baṭṭāp) and every woman who has known a man, and to keep alive for themselves (haḥăyū lākem) the young girls who have not known a man."
      formalParameterTag := "warfare.midianCaptiveAtrocityPlain"
      isContested := true },
    { readingId := "R.SE1.NUM.31.7-18.NON_NORMATIVE_CRITICAL_READING"
      sourceId := "SRC.SE1.NUM.31.7-18"
      label := "Moses speaks in anger without a quoted divine order for 31:17-18, amid schematic numbers"
      originalBasis :=
        "While YHWH commands vengeance on Midian in 31:1-2, the specific directive of 31:14-18 is spoken by an angry Moses without a quoted divine instruction for those terms. The chapter also reports zero Israelite casualties (31:49), and Judges 6 later depicts Midian as a numerous people, indicating schematic war reporting rather than a standing rule."
      formalParameterTag := "warfare.midianSchematicNonNormative"
      isContested := true },

    { readingId := "R.SE1.NUM.35.9-34.DUE_PROCESS_ANTI_BRIBERY"
      sourceId := "SRC.SE1.NUM.35.9-34"
      label := "Asylum cities separate unintentional killing from murder and forbid blood-ransom"
      originalBasis :=
        "Numbers 35:9-34 opens six refuge cities to native, resident alien, and sojourner (35:15) for unintentional killing (bišgāgāh), requires the accused to stand before the assembly for judgment (lipnē hāʿēdāh lammišpāṭ, 35:12), bars capital conviction on one witness (35:30), and prohibits accepting monetary ransom (kōper, 35:31-32) for a murderer's life."
      formalParameterTag := "justice.refugeDueProcessNoRansom"
      isContested := false },

    -- =========================================================================
    -- DEUTERONOMY READINGS (15)
    -- =========================================================================
    { readingId := "R.SE1.DEUT.1.16-17.IMPARTIAL_JUDICIAL_CHARTER"
      sourceId := "SRC.SE1.DEUT.1.16-17"
      label := "Judges must hear small, great, and resident alien without partiality or fear"
      originalBasis :=
        "Moses charges the judges to hear disputes between kin and resident alien (gērō), show no partiality (lōʾ-takkīrū pānīm), hear small and great alike (kaqqāṭōn kaggādōl), and dread no person (lōʾ tāgūrū mippənē-ʾīš), giving the reason kī hammišpāṭ lēʾlōhīm hūʾ ('for judgment belongs to God')."
      formalParameterTag := "justice.impartialJudicialCharter"
      isContested := false },

    { readingId := "R.SE1.DEUT.13.1-11.EPISTEMIC_SIGN_TESTING"
      sourceId := "SRC.SE1.DEUT.13.1-11"
      label := "A fulfilled sign does not authorize a prophet who urges worship of other gods"
      originalBasis :=
        "Deuteronomy 13:2-4 (English 13:1-3) expressly allows that a prophet's announced sign or wonder may come to pass (ūbāʾ hāʾōt wəhammōpēt) yet commands Israel not to listen if the speaker says 'let us go after other gods', explaining the event as YHWH testing Israel's love (mənasseh YHWH)."
      formalParameterTag := "epistemology.miraclesSubordinateToTruth"
      isContested := true },
    { readingId := "R.SE1.DEUT.13.1-11.APOSTASY_CAPITAL_COERCION"
      sourceId := "SRC.SE1.DEUT.13.1-11"
      label := "MT orders stoning close kin who urge other gods, while LXX reads 'report him'"
      originalBasis :=
        "Deuteronomy 13:6-11 (MT 13:7-12) directs an Israelite not to spare or conceal a brother, child, wife, or close friend who secretly urges worship of other gods, commanding that one's own hand be first in stoning. At MT 13:10 (English 13:9), MT reads kī hārōg tahargennū ('you shall surely kill him'), whereas LXX reads 'you shall surely report about him' (reflecting הגד תגיד), pointing to formal accusation rather than summary killing."
      formalParameterTag := "politics.apostasyCapitalTreasonTension"
      isContested := true },

    { readingId := "R.SE1.DEUT.20.10-20.ECOLOGICAL_AND_SIEGE_RESTRAINT"
      sourceId := "SRC.SE1.DEUT.20.10-20"
      label := "The law requires peace offers to distant towns and forbids felling fruit trees"
      originalBasis :=
        "Deuteronomy 20:10 requires calling out terms of peace (ləšālōm) before besieging a distant city, and 20:19-20 forbids swinging an ax against food-bearing trees around a besieged town (lōʾ-tašḥīt ʾet-ʿēṣāh), permitting only non-fruit trees to be cut for siegeworks. Later rabbinic law derived the general ban on wasteful destruction (bal tashḥit) from 20:19."
      formalParameterTag := "warfare.ecologicalFruitTreeLimit"
      isContested := true },
    { readingId := "R.SE1.DEUT.20.10-20.HEREM_AND_FORCED_LABOR_CRISIS"
      sourceId := "SRC.SE1.DEUT.20.10-20"
      label := "Distant towns face forced labor or male slaughter, and local Canaanite towns face total ḥērem"
      originalBasis :=
        "Under 20:11-14, a distant city that surrenders is placed under forced labor (lāmas), and one that resists has all its males put to the sword while women, children, and livestock are taken as spoil. For the specified Canaanite cities in 20:16-18, the text commands lōʾ təḥayyeh kol-nəšāmāh ('you shall not leave alive anything that breathes') and haḥărēm taḥărīmēm ('devote them utterly to destruction')."
      formalParameterTag := "warfare.deut20HeremMoralCrisis"
      isContested := true },

    { readingId := "R.SE1.DEUT.21.10-17.RESTRAINT_ON_CAPTORS_AND_FAVORITISM"
      sourceId := "SRC.SE1.DEUT.21.10-17"
      label := "The law mandates a month of mourning, forbids selling a dismissed captive, and guards the firstborn"
      originalBasis :=
        "Deuteronomy 21:12-14 requires a month of mourning (yeraḥ yāmīm) before a captor approaches a captive woman, and if he later dismisses her he must let her go free (lənapšāh) and neither sell her for silver nor treat her as a slave (lōʾ-titʿammēr bāh). Verses 21:15-17 bar a father from transferring the double birthright from an unloved wife's firstborn to a favored wife's son."
      formalParameterTag := "law.captiveMourningAndFirstbornProtection"
      isContested := true },
    { readingId := "R.SE1.DEUT.21.10-17.COERCIVE_WARTIME_CAPTURE"
      sourceId := "SRC.SE1.DEUT.21.10-17"
      label := "The statute records no consent from the captive woman and calls the act humbling her"
      originalBasis :=
        "Deuteronomy 21:10-14 permits a soldier to take a captive woman into his house without mentioning her consent, requires shaving her head, paring her nails, and removing her captive clothes, and closes the non-sale clause with taḥat ʾăšer ʿinnītāh ('because you have humbled/violated her', 21:14)."
      formalParameterTag := "ethics.captiveWomanConsentCoercion"
      isContested := true },

    { readingId := "R.SE1.DEUT.22.23-29.VICTIM_INNOCENCE_AND_MAINTENANCE"
      sourceId := "SRC.SE1.DEUT.22.23-29"
      label := "Open-country assault clears the betrothed woman, and 22:28 uses tpś rather than ḥzq"
      originalBasis :=
        "Deuteronomy 22:25-27 compares overpowering a betrothed woman in the field (heḥĕzīq-bāh) to murder and declares her wholly without capital guilt (ʾēn lannaʿărāh ḥēṭʾ māwet). Because 22:28 shifts to Qal tpś ('grasp/lay hold of') for an unbetrothed woman, some readers treat 22:28-29 as non-forcible seduction parallel to Exodus 22:16-17, obligating the man to pay fifty shekels and support her without divorce."
      formalParameterTag := "law.assaultVictimInnocenceEquatedToMurder"
      isContested := true },
    { readingId := "R.SE1.DEUT.22.23-29.URBAN_SILENCE_AND_FORCED_MARRIAGE"
      sourceId := "SRC.SE1.DEUT.22.23-29"
      label := "The town rule condemns a silent betrothed woman, and LXX reads 22:28 as forcible assault"
      originalBasis :=
        "Deuteronomy 22:23-24 orders both parties stoned if a betrothed woman does not cry out in town, making outcry the sole test of non-consent. In 22:28-29, LXX renders tpś with the same verb of force (βιάζομαι) used for ḥzq in 22:25; on that reading, paired with ʿinnāh ('he humbled/violated her'), the statute requires the assailant to pay the father fifty shekels and marry the victim without divorce."
      formalParameterTag := "ethics.deut22UrbanPresumptionForcedMarriage"
      isContested := true },

    { readingId := "R.SE1.DEUT.25.1-3.DIGNITY_CAP_ON_PUNISHMENT"
      sourceId := "SRC.SE1.DEUT.25.1-3"
      label := "Flogging is limited by proportion to guilt and a forty-lash cap to avoid degrading a brother"
      originalBasis :=
        "Deuteronomy 25:2-3 requires the guilty party to be beaten in the judge's presence by a count matching his offense (kədē rišʿātō bəmispār) and never exceeding forty strokes, giving the explicit reason pen-yōsīp ... wəniqlāh ʾāḥīkā ləʿēneykā ('lest he add more ... and your brother be degraded in your eyes')."
      formalParameterTag := "justice.penalProportionalityAndDignityCap"
      isContested := false },

    { readingId := "R.SE1.DEUT.28.1-14.CORPORATE_TREATY_BLESSING"
      sourceId := "SRC.SE1.DEUT.28.1-14"
      label := "The conditional blessings address Israel collectively as a nation in the land"
      originalBasis :=
        "Deuteronomy 28:1-14 addresses Israel collectively in the second-person singular, linking attentive obedience (ʾim-šāmōaʿ tišmaʿ) to national outcomes such as rainfall, harvests, livestock increase, and security from enemies in the land, matching ancient Near Eastern treaty blessing lists rather than individual wealth guarantees."
      formalParameterTag := "covenant.corporateTreatyBlessings"
      isContested := true },
    { readingId := "R.SE1.DEUT.28.1-14.RETRIBUTION_THEOLOGY_TENSION"
      sourceId := "SRC.SE1.DEUT.28.1-14"
      label := "Applying the blessing-curse pattern to individuals conflicts with Job, Psalm 73, and Ecclesiastes"
      originalBasis :=
        "When the conditional blessing-and-curse pattern of Deuteronomy 28 is extended as a rule explaining every individual's good fortune or hardship, it conflicts directly with Job, Psalm 73, Ecclesiastes, and biblical accounts in which righteous persons suffer without corresponding guilt."
      formalParameterTag := "theodicy.deuteronomicRetributionTension"
      isContested := true },

    { readingId := "R.SE1.DEUT.32.8-9.DIVINE_COUNCIL_QUMRAN_LXX"
      sourceId := "SRC.SE1.DEUT.32.8-9"
      label := "4QDeutʲ and Old Greek read 'sons of God' for the boundaries of the peoples"
      originalBasis :=
        "In 4Q37 (4QDeutʲ, בני אלוהים) and the oldest Greek witness (P.Fouad 266, υἱῶν θεοῦ; major uncials ἀγγέλων θεοῦ), 32:8 sets the boundaries of the peoples according to the number of the 'sons of God', while 32:9 states that YHWH's portion (ḥēleq YHWH) is his people Jacob, echoing heavenly-assembly imagery in Psalm 82 and Daniel 10:13."
      formalParameterTag := "textual.deut32SonsOfGodQumranLXX"
      isContested := true },
    { readingId := "R.SE1.DEUT.32.8-9.MASORETIC_ISRAEL_HARMONIZATION"
      sourceId := "SRC.SE1.DEUT.32.8-9"
      label := "MT and Samaritan Pentateuch read 'according to the number of the sons of Israel'"
      originalBasis :=
        "MT and SP read ləmispar bənē yiśrāʾēl ('according to the number of the sons of Israel') at the close of 32:8, linking the number of nations to the seventy descendants of Jacob in Genesis 46:27 rather than the 'sons of God' reading attested in 4Q37 and Old Greek."
      formalParameterTag := "textual.deut32MasoreticIsraelReading"
      isContested := true },
    { readingId := "R.SE1.DEUT.32.8-9.ELYON_YHWH_IDENTIFICATION_VS_PANTHEON"
      sourceId := "SRC.SE1.DEUT.32.8-9"
      label := "Readers divide on whether Elyon and YHWH are one subject or reflect older two-tier idiom"
      originalBasis :=
        "Within the Song of Moses, 32:39 declares 'there is no god beside me', leading one reading to treat ʿElyōn (32:8) and YHWH (32:9) as poetic parallel names for one God. Another reading takes the shift from ʿElyōn dividing the nations to YHWH receiving Israel as his portion (ḥēleq) as reflecting older West Semitic imagery of El apportioning realms."
      formalParameterTag := "theology.elyonYhwhMonotheismVsCouncil"
      isContested := true },

    { readingId := "R.SE1.GEN.1.11-14.EARTH_BRINGS_FORTH"
      sourceId := "SRC.SE1.GEN.1.11-14"
      label := "God commands the earth to produce vegetation and narrates the earth carrying out that command"
      originalBasis :=
        "Genesis 1:11 uses Hiphil jussive third feminine singular תַּדְשֵׁא with hāʾāreṣ ('the earth') as subject, and v. 12 narrates fulfillment with וַתּוֹצֵא הָאָרֶץ ('and the earth brought forth') producing seed-bearing plants after their kind."
      formalParameterTag := "creation.gen1.earth_brings_forth_vegetation"
      isContested := false },
    { readingId := "R.SE1.GEN.1.11-14.LIGHTS_MARK_TIMES"
      sourceId := "SRC.SE1.GEN.1.11-14"
      label := "The heavenly lights are assigned functional roles as time-markers rather than autonomous deities"
      originalBasis :=
        "Genesis 1:14 calls the sun and moon plain məʾōrōt ('lights/lamps') placed in the expanse ləhabdīl ('to distinguish') day from night and to serve ləʾōtōt ūləmōʿădīm ūləyāmīm wəšānīm ('for signs, appointed times, days, and years')."
      formalParameterTag := "creation.gen1.lights_mark_appointed_times"
      isContested := false }
  ]

theorem se1TorahSources_valid : sourceIdsValid se1TorahSources = true := by decide

theorem se1TorahReadings_valid :
    readingsValid se1TorahSources se1TorahReadings = true := by decide

theorem se1TorahSources_count : se1TorahSources.length = 57 ∧ se1TorahReadings.length = 93 := by decide

end DDF.Sources
