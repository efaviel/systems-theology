import DDF.Sources.Schema

/-!
# Hebrew sources from the Torah and the historical books

The Hebrew excerpts follow the Westminster Leningrad Codex (WLC 4.20).
They retain the vowels and maqqef. Cantillation, meteg and extraordinary
points are omitted. An ellipsis marks a jump between excerpts. The Latin
transcription uses ʾ and ʿ for the gutturals, š and ś for the two sibilants
written with shin, and YHWH for the divine name. It leaves spirantization
unmarked. Each Masoretic witness identifies the excerpt verses in order.

Each record names a primary passage locus. Where a record pairs a main
passage with a related parallel, the passage field notes the comparison
and the Hebrew includes both texts. Deuteronomy 32:4 and Deuteronomy 32:39
are read within one song, alongside the accusation in Deuteronomy 32:21.

Text and morphology were checked against the Open Scriptures Hebrew Bible
(https://github.com/openscriptures/morphhb, morphology CC BY 4.0).
Greek comparisons follow the editions identified in NETS
(https://ccat.sas.upenn.edu/nets/edition/).
-/

namespace DDF.Sources

namespace InternalScriptureOTTorahHistory1
def hebrewSource (id title bookName passage originalText transliteration : String)
    (keyTerms : List LexicalTerm) (witnesses : List TextualWitness)
    (genre addresseeScope : String) : SourceRecord :=
  { id, title
    payload := .scripture {
      testament := "Old Testament"
      bookName, passage
      language := .hebrew
      originalText, transliteration, keyTerms, witnesses, genre, addresseeScope } }

def mtWitness (harvestCitation excerptVerses note : String) : TextualWitness :=
  { editionOrManuscript := "Masoretic Text, Codex Leningradensis B19a (BHS base), WLC 4.20"
    variantNote := "Primary locus: " ++ harvestCitation ++ ". The Hebrew excerpts follow " ++
      excerptVerses ++ ". " ++ note
    stability := "The quoted wording is attested in the Leningrad tradition." }

end InternalScriptureOTTorahHistory1
open InternalScriptureOTTorahHistory1

/-- Hebrew passages with their attested wording, lexical forms and historical addressees. -/
def otTorahHistorySources : List SourceRecord :=
  [ hebrewSource "SRC.OT.TH.GEN.1.31" "The verdict on the completed creation"
      "Genesis" "Genesis 1:31"
      "וַיַּרְא אֱלֹהִים אֶת־כָּל־אֲשֶׁר עָשָׂה וְהִנֵּה־טוֹב מְאֹד"
      "wayyarʾ ʾĕlōhīm ʾet-kol-ʾăšer ʿāśāh wəhinnēh-ṭōb məʾōd"
      [ ⟨"טוֹב", "ṭōb", "Masculine singular predicate adjective in the final evaluation.",
          ["good", "fitting", "beneficial"]⟩,
        ⟨"מְאֹד", "məʾōd", "Adverb of degree following the predicate adjective.",
          ["very", "exceedingly"]⟩ ]
      [ mtWitness "Genesis 1:31"
          "Genesis 1:31"
          "The intensifier follows ṭōb. The object of divine sight is the whole of what God made." ]
      "Creation narrative with a closing evaluation"
      "The narrator reports God's assessment of the whole created order at the close of the sixth day.",

    hebrewSource "SRC.OT.TH.GEN.2.15-25" "Garden work, companionship and one flesh"
      "Genesis" "Genesis 2:15-25"
      "לְעָבְדָהּ וּלְשָׁמְרָהּ … עֵזֶר כְּנֶגְדּוֹ … וְדָבַק בְּאִשְׁתּוֹ וְהָיוּ לְבָשָׂר אֶחָד"
      "ləʿobdāh ūləšomrāh … ʿēzer kənegdō … wədābaq bəʾištō wəhāyū ləbāśār ʾeḥād"
      [ ⟨"עֵזֶר", "ʿēzer", "Masculine singular noun followed by a phrase expressing correspondence.",
          ["help", "helper"]⟩,
        ⟨"דָּבַק", "dābaq", "Qal third masculine singular with sequential waw in 2:24, governing bə-.",
          ["cling", "hold fast", "remain attached"]⟩,
        ⟨"בָּשָׂר", "bāśār", "Masculine singular noun after lə-, modified by ʾeḥād.",
          ["flesh", "body", "kin"]⟩ ]
      [ mtWitness "Genesis 2:18"
          "Genesis 2:15, Genesis 2:18, Genesis 2:24"
          "The Hebrew conclusion has a plural verb and the singular complement one flesh.",
        ⟨"Septuagint (Old Greek), Genesis 2:24",
          "The Greek supplies an explicit numeral for the two who become one flesh.",
          "The numerical subject is explicit in this version."⟩ ]
      "Garden narrative with a marriage etiology"
      "God assesses the human's solitude. The narrator extends the first pair's story to a man leaving his parents and cleaving to his wife.",

    hebrewSource "SRC.OT.TH.GEN.4.8-10" "Abel's blood cries from the ground"
      "Genesis" "Genesis 4:8-10"
      "וַיָּקָם קַיִן אֶל־הֶבֶל אָחִיו וַיַּהַרְגֵהוּ … קוֹל דְּמֵי אָחִיךָ צֹעֲקִים אֵלַי מִן־הָאֲדָמָה"
      "wayyāqom qayin ʾel-hebel ʾāḥīw wayyahargēhū … qōl dəmē ʾāḥīkā ṣōʿăqīm ʾēlay min-hāʾădāmāh"
      [ ⟨"דָּם", "dām", "Plural construct dəmē before the possessor, with a plural participle in 4:10.",
          ["blood", "shed blood", "bloodguilt"]⟩,
        ⟨"צָעַק", "ṣāʿaq", "Qal active participle masculine plural, followed by ʾēlay.",
          ["cry out", "call for help"]⟩ ]
      [ mtWitness "Genesis 4:8"
          "Genesis 4:8, Genesis 4:10"
          "MT moves from Cain speaking to the brothers being in the field without quoting an invitation.",
        ⟨"Samaritan Pentateuch, MS Nablus 6 (Florentin and Tal, 2024), Genesis 4:8",
          "The consonants נלכה השדה give Cain an invitation to go into the field.",
          "The Samaritan text preserves direct speech at this point."⟩,
        ⟨"Septuagint (Old Greek), Genesis 4:8",
          "Cain invites Abel out to the plain before they go there. This is a Greek witness to the longer speech.",
          "The invitation is also present in the Samaritan text."⟩ ]
      "Narrative of fratricide and divine interrogation"
      "God questions Cain about Abel. The victim's blood is personified as the speaker of an appeal.",

    hebrewSource "SRC.OT.TH.GEN.6.5-13" "Inclination of the heart and violence in the land"
      "Genesis" "Genesis 6:5-13"
      "וְכָל־יֵצֶר מַחְשְׁבֹת לִבּוֹ רַק רַע כָּל־הַיּוֹם … וַתִּמָּלֵא הָאָרֶץ חָמָס"
      "wəkol-yēṣer maḥšəbōt libbō raq raʿ kol-hayyōm … wattimmālēʾ hāʾāreṣ ḥāmās"
      [ ⟨"יֵצֶר", "yēṣer", "Masculine singular construct before the plural thoughts of his heart.",
          ["formation", "inclination", "disposition"]⟩,
        ⟨"חָמָס", "ḥāmās", "Masculine singular noun identifying what fills the earth in 6:11.",
          ["violence", "wrong", "outrage"]⟩ ]
      [ mtWitness "Genesis 6:5"
          "Genesis 6:5, Genesis 6:11"
          "The heart diagnosis in 6:5 and the report of violence in 6:11 stand in separate clauses with different subjects." ]
      "Prelude to the flood"
      "The narrator describes humanity before the flood and the earth in God's sight. Noah receives the announcement in 6:13.",

    hebrewSource "SRC.OT.TH.GEN.9.5-6" "An accounting for human blood"
      "Genesis" "Genesis 9:5-6"
      "אֶדְרֹשׁ אֶת־נֶפֶשׁ הָאָדָם׃ שֹׁפֵךְ דַּם הָאָדָם בָּאָדָם דָּמוֹ יִשָּׁפֵךְ כִּי בְּצֶלֶם אֱלֹהִים עָשָׂה אֶת־הָאָדָם"
      "ʾedrōš ʾet-nepeš hāʾādām / šōpēk dam hāʾādām bāʾādām dāmō yiššāpēk kī bəṣelem ʾĕlōhīm ʿāśāh ʾet-hāʾādām"
      [ ⟨"דָּרַשׁ", "dāraš", "Qal imperfect first common singular in God's declaration in 9:5.",
          ["seek", "demand", "require an accounting"]⟩,
        ⟨"שָׁפַךְ", "šāpak", "Qal active participle masculine singular followed by a Niphal imperfect third masculine singular of the same root in 9:6.",
          ["pour out", "shed"]⟩,
        ⟨"צֶלֶם", "ṣelem", "Masculine singular construct with bə- before ʾĕlōhīm.",
          ["image", "likeness", "representation"]⟩ ]
      [ mtWitness "Genesis 9:6"
          "Genesis 9:5, Genesis 9:6"
          "The sequence reverses shedder and shed blood before giving the image of God as the reason." ]
      "Postflood covenant speech with a poetic sanction"
      "God addresses Noah and his sons. The reason given for accountability concerns human beings as such.",

    hebrewSource "SRC.OT.TH.GEN.11.1-9" "A shared language, a city and dispersal"
      "Genesis" "Genesis 11:1-9"
      "וְנַעֲשֶׂה־לָּנוּ שֵׁם פֶּן־נָפוּץ … שָׁם בָּלַל יְהוָה שְׂפַת כָּל־הָאָרֶץ"
      "wənaʿăśeh-llānū šēm pen-nāpūṣ … šām bālal YHWH śəpat kol-hāʾāreṣ"
      [ ⟨"שֵׁם", "šēm", "Masculine singular object of the builders' proposal in 11:4.",
          ["name", "renown", "reputation"]⟩,
        ⟨"בָּלַל", "bālal", "Qal perfect third masculine singular, with YHWH as subject in 11:9.",
          ["mix", "confuse", "mingle"]⟩ ]
      [ mtWitness "Genesis 11:1-9"
          "Genesis 11:4, Genesis 11:9"
          "The narrator plays on Bābel and bālal. The sound correspondence functions as a Hebrew literary etiology." ]
      "City and language etiology"
      "The builders voice their fear of dispersal. The narrator locates the later diversity of speech in a story about the whole earth.",

    hebrewSource "SRC.OT.TH.GEN.15.1-6" "Abram trusts the promise"
      "Genesis" "Genesis 15:1-6"
      "וְהֶאֱמִן בַּיהוָה וַיַּחְשְׁבֶהָ לּוֹ צְדָקָה"
      "wəheʾĕmin baYHWH wayyaḥšəbehā llō ṣədāqāh"
      [ ⟨"אָמַן", "ʾāman", "Hiphil perfect third masculine singular with waw, followed by bə- and the divine name.",
          ["trust", "rely on", "believe"]⟩,
        ⟨"חָשַׁב", "ḥāšab", "Qal wayyiqtol third masculine singular with a third feminine singular object suffix.",
          ["reckon", "consider", "credit"]⟩,
        ⟨"צְדָקָה", "ṣədāqāh", "Feminine singular noun functioning as a predicative complement.",
          ["righteousness", "right standing", "right conduct"]⟩ ]
      [ mtWitness "Genesis 15:6"
          "Genesis 15:6"
          "The second Hebrew verb is active. Its subject is implicit and the recipient is marked by lō.",
        ⟨"Septuagint (Old Greek), Genesis 15:6",
          "The reckoning clause uses a passive verb with a recipient in the dative.",
          "The Greek leaves the agent of the reckoning unexpressed."⟩ ]
      "Promise narrative and narrator's evaluation"
      "Abram hears a promise of descendants despite lacking an heir. The narrator reports his trust.",

    hebrewSource "SRC.OT.TH.GEN.18.19-25" "Abraham appeals to the Judge of all the earth"
      "Genesis" "Genesis 18:19-25 (compare Genesis 19:24)"
      "לַעֲשׂוֹת צְדָקָה וּמִשְׁפָּט … הֲשֹׁפֵט כָּל־הָאָרֶץ לֹא יַעֲשֶׂה מִשְׁפָּט … וַיהוָה הִמְטִיר עַל־סְדֹם וְעַל־עֲמֹרָה"
      "laʿăśōt ṣədāqāh ūmišpāṭ … hăšōpēṭ kol-hāʾāreṣ lōʾ yaʿăśeh mišpāṭ … waYHWH himṭīr ʿal-sədōm wəʿal-ʿămōrāh"
      [ ⟨"מִשְׁפָּט", "mišpāṭ", "Masculine singular noun in both the household commission and Abraham's question.",
          ["justice", "judgment", "a just decision"]⟩,
        ⟨"שָׁפַט", "šāpaṭ", "Qal active participle masculine singular used substantivally after interrogative hă-.",
          ["judge", "adjudicate", "govern"]⟩ ]
      [ mtWitness "Genesis 19:24"
          "Genesis 18:19, Genesis 18:25, Genesis 19:24"
          "Mišpāṭ recurs at the close of Abraham's challenge. The later destruction report names the cities." ]
      "Divine deliberation and intercession with a subsequent judgment report"
      "Abraham speaks for the righteous who might be among the guilty in Sodom. His earlier household commission supplies the terms of his appeal.",

    hebrewSource "SRC.OT.TH.GEN.22.1-14" "The binding of Isaac and the voice that stays Abraham"
      "Genesis" "Genesis 22:1-14"
      "וְהָאֱלֹהִים נִסָּה אֶת־אַבְרָהָם … אַל־תִּשְׁלַח יָדְךָ אֶל־הַנַּעַר … יְהוָה יִרְאֶה"
      "wəhāʾĕlōhīm nissāh ʾet-ʾabrāhām … ʾal-tišlaḥ yādəkā ʾel-hannaʿar … YHWH yirʾeh"
      [ ⟨"נָסָה", "nāsāh", "Piel perfect third masculine singular introducing the test in 22:1.",
          ["put to the test", "try"]⟩,
        ⟨"שָׁלַח", "šālaḥ", "Qal second masculine singular with prohibitive ʾal in 22:12.",
          ["send", "stretch out", "extend"]⟩,
        ⟨"רָאָה", "rāʾāh", "Qal imperfect third masculine singular in the place name of 22:14.",
          ["see", "see to", "provide"]⟩ ]
      [ mtWitness "Genesis 22:1"
          "Genesis 22:1, Genesis 22:12, Genesis 22:14"
          "The narrator calls the event a test before Abraham hears the command. The prohibition is addressed to him at the decisive moment." ]
      "Ancestral test narrative and place-name etiology"
      "Abraham receives the commands concerning Isaac. The messenger halts his hand, and a ram becomes the offering.",

    hebrewSource "SRC.OT.TH.GEN.50.20" "Joseph names two intentions in the same history"
      "Genesis" "Genesis 50:20 (compare Genesis 45:1-8)"
      "וְאַתֶּם חֲשַׁבְתֶּם עָלַי רָעָה אֱלֹהִים חֲשָׁבָהּ לְטֹבָה … בְּהִתְוַדַּע יוֹסֵף אֶל־אֶחָיו … כִּי לְמִחְיָה שְׁלָחַנִי אֱלֹהִים לִפְנֵיכֶם"
      "wəʾattem ḥăšabtem ʿālay rāʿāh ʾĕlōhīm ḥăšābāh ləṭōbāh … bəhitwaddaʿ yōsēp ʾel-ʾeḥāyw … kī ləmiḥyāh šəlāḥanī ʾĕlōhīm lipnēkem"
      [ ⟨"חָשַׁב", "ḥāšab", "Two Qal perfects in 50:20, second masculine plural and third masculine singular with a feminine object suffix.",
          ["intend", "plan", "devise"]⟩,
        ⟨"רָעָה", "rāʿāh", "Feminine singular substantive naming the brothers' intended outcome.",
          ["harm", "evil", "calamity"]⟩,
        ⟨"טוֹבָה", "ṭōbāh", "Feminine singular substantive after lə-, marking the good end.",
          ["good", "benefit", "welfare"]⟩ ]
      [ mtWitness "Genesis 45:1"
          "Genesis 50:20, Genesis 45:1, Genesis 45:5"
          "The repeated verb changes subjects. The closing purpose clause speaks of keeping a numerous people alive." ]
      "Two retrospective speeches of reconciliation"
      "Joseph interprets his sale for the brothers who sold him. Famine relief gives the good end a concrete referent.",

    hebrewSource "SRC.OT.TH.EXOD.2.23-25" "Israel's groaning and the remembered covenant"
      "Exodus" "Exodus 2:23-25 (compare Exodus 1:8)"
      "וַיִּשְׁמַע אֱלֹהִים אֶת־נַאֲקָתָם וַיִּזְכֹּר אֱלֹהִים אֶת־בְּרִיתוֹ … אֲשֶׁר לֹא־יָדַע אֶת־יוֹסֵף"
      "wayyišmaʿ ʾĕlōhīm ʾet-naʾăqātām wayyizkōr ʾĕlōhīm ʾet-bərītō … ʾăšer lōʾ-yādaʿ ʾet-yōsēp"
      [ ⟨"נְאָקָה", "nəʾāqāh", "Feminine singular noun with third masculine plural possessive suffix.",
          ["groaning", "anguished cry"]⟩,
        ⟨"זָכַר", "zākar", "Qal wayyiqtol third masculine singular with the covenant as direct object.",
          ["remember", "call to mind", "act in remembrance"]⟩ ]
      [ mtWitness "Exodus 1:8"
          "Exodus 2:24, Exodus 1:8"
          "The king's failure to know Joseph opens the oppression narrative. Hearing and remembering are coordinated in 2:24." ]
      "Oppression narrative at the transition to Moses' commission"
      "The narrator speaks about enslaved Israelites in Egypt and the covenant with their ancestors.",

    hebrewSource "SRC.OT.TH.EXOD.12.1-14" "The marked houses and the night of vigil"
      "Exodus" "Exodus 12:1-14 (compare Exodus 12:42)"
      "וְהָיָה הַדָּם לָכֶם לְאֹת עַל הַבָּתִּים … וְהָיָה הַיּוֹם הַזֶּה לָכֶם לְזִכָּרוֹן … לֵיל שִׁמֻּרִים הוּא לַיהוָה"
      "wəhāyāh haddām lākem ləʾōt ʿal habbāttīm … wəhāyāh hayyōm hazzeh lākem ləzikkārōn … lēl šimmurīm hūʾ laYHWH"
      [ ⟨"אוֹת", "ʾōt", "Singular noun after lə-, predicated of the blood on the houses.",
          ["sign", "token", "mark"]⟩,
        ⟨"זִכָּרוֹן", "zikkārōn", "Masculine singular noun after lə-, predicated of the day.",
          ["memorial", "reminder", "commemoration"]⟩,
        ⟨"שִׁמֻּרִים", "šimmurīm", "Masculine plural noun following the construct form of night.",
          ["watchfulness", "vigil", "observance"]⟩ ]
      [ mtWitness "Exodus 12:42"
          "Exodus 12:13, Exodus 12:14, Exodus 12:42"
          "The blood is called a sign in 12:13, the day a memorial in 12:14 and the night a vigil in 12:42." ]
      "Passover ritual instructions and liturgical commemoration"
      "Moses and Aaron receive instructions for Israelite households in Egypt. The observance extends to their descendants.",

    hebrewSource "SRC.OT.TH.EXOD.19.4-6" "Rescue before the vocation at Sinai"
      "Exodus" "Exodus 19:4-6"
      "וָאָבִא אֶתְכֶם אֵלָי … וִהְיִיתֶם לִי סְגֻלָּה מִכָּל־הָעַמִּים … מַמְלֶכֶת כֹּהֲנִים וְגוֹי קָדוֹשׁ"
      "wāʾābiʾ ʾetkem ʾēlay … wihyītem lī səgullāh mikkol-hāʿammīm … mamleket kōhănīm wəgōy qādōš"
      [ ⟨"סְגֻלָּה", "səgullāh", "Feminine singular noun in the result clause of the conditional address.",
          ["treasured possession", "special property"]⟩,
        ⟨"מַמְלָכָה", "mamlākāh", "Feminine singular construct mamleket before the plural priests.",
          ["kingdom", "royal domain"]⟩,
        ⟨"קָדוֹשׁ", "qādōš", "Masculine singular adjective modifying the nation.",
          ["holy", "consecrated"]⟩ ]
      [ mtWitness "Exodus 19:4"
          "Exodus 19:4, Exodus 19:5, Exodus 19:6"
          "The prior rescue is recalled in 19:4. Hearing and keeping the covenant introduce the designation in 19:5-6." ]
      "Covenant proposal at Sinai"
      "God gives Moses words for the house of Jacob and the people of Israel. The vocation belongs to this people among the nations.",

    hebrewSource "SRC.OT.TH.EXOD.20.1-17" "The liberator's words to Israel"
      "Exodus" "Exodus 20:1-17"
      "אֲשֶׁר הוֹצֵאתִיךָ מֵאֶרֶץ מִצְרַיִם מִבֵּית עֲבָדִים … זָכוֹר אֶת־יוֹם הַשַּׁבָּת לְקַדְּשׁוֹ"
      "ʾăšer hōṣēʾtīkā mēʾereṣ miṣrayim mibbēt ʿăbādīm … zākōr ʾet-yōm haššabbāt ləqaddəšō"
      [ ⟨"יָצָא", "yāṣāʾ", "Hiphil perfect first common singular with second masculine singular object in 20:2.",
          ["bring out", "lead out", "deliver"]⟩,
        ⟨"זָכַר", "zākar", "Qal infinitive absolute with directive force at the head of 20:8.",
          ["remember", "keep in mind", "commemorate"]⟩ ]
      [ mtWitness "Exodus 20:8"
          "Exodus 20:2, Exodus 20:8"
          "Under WLC versification the coveting prohibitions stand together in 20:17. Exodus introduces the Sabbath command with zākōr. Deuteronomy 5:12 opens the parallel command with šāmōr." ]
      "Decalogue, covenantal self-identification followed by direct commands"
      "Israel at Sinai hears the second singular address. The Sabbath provision reaches dependants, livestock and the resident foreigner.",

    hebrewSource "SRC.OT.TH.EXOD.21.22-25" "Injury in a brawl and proportional liability"
      "Exodus" "Exodus 21:22-25 (compare Exodus 21:1)"
      "וְיָצְאוּ יְלָדֶיהָ וְלֹא יִהְיֶה אָסוֹן עָנוֹשׁ יֵעָנֵשׁ … נֶפֶשׁ תַּחַת נָפֶשׁ … וְאֵלֶּה הַמִּשְׁפָּטִים"
      "wəyāṣəʾū yəlādeyhā wəlōʾ yihyeh ʾāsōn ʿānōš yēʿānēš … nepeš taḥat nāpeš … wəʾēlleh hammišpāṭīm"
      [ ⟨"אָסוֹן", "ʾāsōn", "Masculine singular noun in the conditional alternatives in 21:22-23. The sufferer is implicit.",
          ["harm", "calamity", "serious injury"]⟩,
        ⟨"עָנַשׁ", "ʿānaš", "Qal infinitive absolute followed by Niphal imperfect third masculine singular.",
          ["impose a penalty", "fine"]⟩,
        ⟨"תַּחַת", "taḥat", "Preposition between the two occurrences of nepeš in 21:23.",
          ["in place of", "in exchange for"]⟩ ]
      [ mtWitness "Exodus 21:1"
          "Exodus 21:22, Exodus 21:23, Exodus 21:1"
          "The Hebrew moves from children coming out to the condition of harm, then to a fine or a corresponding injury.",
        ⟨"Septuagint (Old Greek), Exodus 21:22-23",
          "The Greek makes the child's state of formation decisive for the two outcomes. MT frames the distinction in terms of ʾāsōn.",
          "The versions formulate different legal conditions."⟩ ]
      "Casuistic injury law under the heading of judicial ordinances"
      "The case addresses liability when fighting men strike a pregnant woman. The husband and judicial assessment enter the settlement.",

    hebrewSource "SRC.OT.TH.EXOD.23.1-9" "False reports, bribes and the stranger in court"
      "Exodus" "Exodus 23:1-9"
      "לֹא תִשָּׂא שֵׁמַע שָׁוְא … וְשֹׁחַד לֹא תִקָּח … וְגֵר לֹא תִלְחָץ"
      "lōʾ tiśśāʾ šēmaʿ šāwʾ … wəšōḥad lōʾ tiqqāḥ … wəgēr lōʾ tilḥāṣ"
      [ ⟨"שָׁוְא", "šāwʾ", "Masculine singular noun qualifying a report in 23:1.",
          ["falsehood", "emptiness", "deceit"]⟩,
        ⟨"שֹׁחַד", "šōḥad", "Masculine singular object placed before the prohibition in 23:8.",
          ["bribe", "inducement"]⟩,
        ⟨"לָחַץ", "lāḥaṣ", "Qal imperfect second masculine singular after a negative in 23:9.",
          ["press", "oppress", "constrain"]⟩ ]
      [ mtWitness "Exodus 23:1"
          "Exodus 23:1, Exodus 23:8, Exodus 23:9"
          "The prohibitions address carrying a report, accepting a bribe and putting pressure on a resident foreigner." ]
      "Judicial and neighborly duties in the covenant ordinances"
      "Individual Israelites, witnesses and those judging disputes are addressed. Even an enemy's straying animal calls for assistance.",

    hebrewSource "SRC.OT.TH.EXOD.32.1-14" "The calf, Moses' intercession and the threatened calamity"
      "Exodus" "Exodus 32:1-14 (compare Deuteronomy 32:16)"
      "עֵגֶל מַסֵּכָה … וַיִּנָּחֶם יְהוָה עַל־הָרָעָה … יַקְנִאֻהוּ בְּזָרִים"
      "ʿēgel massēkāh … wayyinnāḥem YHWH ʿal-hārāʿāh … yaqniʾuhū bəzārīm"
      [ ⟨"עֵגֶל", "ʿēgel", "Masculine singular noun in a construct phrase with the term for cast metalwork.",
          ["calf", "young bull"]⟩,
        ⟨"נָחַם", "nāḥam", "Niphal wayyiqtol third masculine singular in 32:14, followed by ʿal.",
          ["relent", "regret", "reconsider"]⟩ ]
      [ mtWitness "Deuteronomy 32:16"
          "Exodus 32:4, Exodus 32:14, Deuteronomy 32:16"
          "In Exodus the object of relenting is the announced calamity. The song in Deuteronomy describes provocation by alien gods." ]
      "Sinai rebellion and intercessory dialogue with a poetic parallel"
      "The camp acclaims the image. Moses intercedes for Israel by recalling the exodus and the ancestral oath.",

    hebrewSource "SRC.OT.TH.EXOD.34.6-7" "Mercy, guilt and the reach of consequences"
      "Exodus" "Exodus 34:6-7"
      "אֵל רַחוּם וְחַנּוּן אֶרֶךְ אַפַּיִם וְרַב־חֶסֶד וֶאֱמֶת … וְנַקֵּה לֹא יְנַקֶּה פֹּקֵד עֲוֺן אָבוֹת עַל־בָּנִים"
      "ʾēl raḥūm wəḥannūn ʾerek ʾappayim wərab-ḥesed weʾĕmet … wənaqqēh lōʾ yənaqqeh pōqēd ʿăwōn ʾābōt ʿal-bānīm"
      [ ⟨"חֶסֶד", "ḥesed", "Masculine singular noun governed by rab in 34:6.",
          ["steadfast love", "loyalty", "kindness"]⟩,
        ⟨"נָקָה", "nāqāh", "Piel infinitive absolute and negated Piel imperfect third masculine singular in 34:7.",
          ["clear of guilt", "leave unpunished", "acquit"]⟩,
        ⟨"פָּקַד", "pāqad", "Qal active participle masculine singular with ancestral iniquity as object.",
          ["attend to", "call to account", "visit"]⟩ ]
      [ mtWitness "Exodus 34:6"
          "Exodus 34:6, Exodus 34:7"
          "The proclamation joins bearing iniquity, a negative clearing formula and visitation across named generations." ]
      "Divine self-proclamation at covenant renewal"
      "Moses hears the name proclaimed after the calf episode. The saying encompasses offenders and their descendants.",

    hebrewSource "SRC.OT.TH.LEV.16.1-34" "Annual purgation and the gift of blood at the altar"
      "Leviticus" "Leviticus 16:1-34 (compare Leviticus 17:11)"
      "יְכַפֵּר עֲלֵיכֶם לְטַהֵר אֶתְכֶם מִכֹּל חַטֹּאתֵיכֶם … עַל־הַמִּזְבֵּחַ לְכַפֵּר עַל־נַפְשֹׁתֵיכֶם"
      "yəkappēr ʿălēkem ləṭahēr ʾetkem mikkōl ḥaṭṭōʾtēkem … ʿal-hammizbēaḥ ləkappēr ʿal-napšōtēkem"
      [ ⟨"כָּפַר", "kāpar", "Piel imperfect third masculine singular in 16:30 and Piel infinitive construct in 17:11.",
          ["make atonement", "effect purgation"]⟩,
        ⟨"טָהֵר", "ṭāhēr", "Piel infinitive construct with lə- before the plural object in 16:30.",
          ["cleanse", "purify"]⟩ ]
      [ mtWitness "Leviticus 17:11"
          "Leviticus 16:30, Leviticus 17:11"
          "Both clauses use Piel forms of kpr. The annual rite also names cleansing, sanctuary rites and the dispatch of the live goat." ]
      "Priestly ritual prescription and altar legislation"
      "Aaron, his successors and the assembled people of Israel have distinct roles in the annual rite. The altar saying addresses Israel.",

    hebrewSource "SRC.OT.TH.LEV.19.33-36" "Love for the resident foreigner and honest measures"
      "Leviticus" "Leviticus 19:33-36 (compare Leviticus 19:2)"
      "וְאָהַבְתָּ לוֹ כָּמוֹךָ … מֹאזְנֵי צֶדֶק אַבְנֵי־צֶדֶק … קְדֹשִׁים תִּהְיוּ"
      "wəʾāhabtā lō kāmōkā … mōʾzənē ṣedeq ʾabnē-ṣedeq … qədōšīm tihyū"
      [ ⟨"אָהֵב", "ʾāhēb", "Qal second masculine singular with sequential waw, followed by lō referring to the resident foreigner.",
          ["love", "show affection", "cherish"]⟩,
        ⟨"צֶדֶק", "ṣedeq", "Masculine singular noun qualifying balances and weights in construct phrases.",
          ["justice", "accuracy", "fair dealing"]⟩ ]
      [ mtWitness "Leviticus 19:2"
          "Leviticus 19:34, Leviticus 19:36, Leviticus 19:2"
          "The repeated ṣedeq modifies measures in 19:36. The holiness address at 19:2 frames both the command to love and the market rules." ]
      "Holiness instruction governing residence and exchange"
      "The Israelite congregation is addressed as former strangers in Egypt and as participants in daily exchange.",

    hebrewSource "SRC.OT.TH.LEV.25.8-55" "Jubilee liberty, family holdings and the limits of release"
      "Leviticus" "Leviticus 25:8-55"
      "וּקְרָאתֶם דְּרוֹר בָּאָרֶץ לְכָל־יֹשְׁבֶיהָ … וְשַׁבְתֶּם אִישׁ אֶל־אֲחֻזָּתוֹ … כִּי־לִי הָאָרֶץ"
      "ūqərāʾtem dərōr bāʾāreṣ ləkol-yōšəbeyhā … wəšabtem ʾīš ʾel-ʾăḥuzzātō … kī-lī hāʾāreṣ"
      [ ⟨"דְּרוֹר", "dərōr", "Masculine singular object of the proclamation in 25:10.",
          ["liberty", "release", "emancipation"]⟩,
        ⟨"אֲחֻזָּה", "ʾăḥuzzāh", "Feminine singular noun with a third masculine singular suffix after ʾel.",
          ["landholding", "possession", "inherited holding"]⟩,
        ⟨"יוֹבֵל", "yōbēl", "Masculine singular noun designating the fiftieth year in 25:10.",
          ["jubilee", "year of release"]⟩ ]
      [ mtWitness "Leviticus 25:10"
          "Leviticus 25:10, Leviticus 25:23"
          "The return to a holding and the recognition of divine landownership frame the laws. Verses 44-46 expressly permit inheriting foreign slaves." ]
      "Priestly land tenure, redemption and servitude law"
      "Israelite kin, purchasers and indebted households are addressed. Ancestral fields, walled-city houses and foreign slaves receive differing treatment.",

    hebrewSource "SRC.OT.TH.NUM.6.24-26" "The priestly blessing"
      "Numbers" "Numbers 6:24-26"
      "יְבָרֶכְךָ יְהוָה וְיִשְׁמְרֶךָ׃ יָאֵר יְהוָה פָּנָיו אֵלֶיךָ וִיחֻנֶּךָּ׃ יִשָּׂא יְהוָה פָּנָיו אֵלֶיךָ וְיָשֵׂם לְךָ שָׁלוֹם"
      "yəbārekəkā YHWH wəyišmərekā / yāʾēr YHWH pānāw ʾēleykā wīḥunnekkā / yiśśāʾ YHWH pānāw ʾēleykā wəyāśēm ləkā šālōm"
      [ ⟨"בָּרַךְ", "bārak", "Piel prefix form third masculine singular with second masculine singular object, used as a blessing.",
          ["bless", "invoke benefit"]⟩,
        ⟨"שָׁלוֹם", "šālōm", "Masculine singular object of the final petition.",
          ["peace", "well-being", "wholeness"]⟩ ]
      [ mtWitness "Numbers 6:24"
          "Numbers 6:24, Numbers 6:25, Numbers 6:26"
          "The three lines name YHWH in succession and expand from three to five to seven Hebrew words.",
        ⟨"Ketef Hinnom II, silver amulet (Barkay et al., BASOR 334, 2004)",
          "The inscription contains overlapping blessing, protection and peace formulas in a shorter sequence.",
          "Independent epigraphic parallel to the blessing."⟩ ]
      "Priestly benediction"
      "Aaron and his sons are given words to speak over Israel. The singular second person addresses the recipient directly.",

    hebrewSource "SRC.OT.TH.NUM.11.24-29" "The Spirit among elders and artisans"
      "Numbers" "Numbers 11:24-29 (compare Exodus 31:1-3)"
      "וּמִי יִתֵּן כָּל־עַם יְהוָה נְבִיאִים … וַיְדַבֵּר יְהוָה אֶל־מֹשֶׁה … וָאֲמַלֵּא אֹתוֹ רוּחַ אֱלֹהִים"
      "ūmī yittēn kol-ʿam YHWH nəbīʾīm … wayədabbēr YHWH ʾel-mōšeh … wāʾămallēʾ ʾōtō rūaḥ ʾĕlōhīm"
      [ ⟨"נָבִיא", "nābīʾ", "Masculine plural predicate nəbīʾīm in Moses' wish.",
          ["prophet", "spokesperson"]⟩,
        ⟨"רוּחַ", "rūaḥ", "Singular noun with a third masculine singular suffix in Numbers 11:29 and in construct with ʾĕlōhīm in Exodus 31:3.",
          ["spirit", "breath", "wind"]⟩ ]
      [ mtWitness "Exodus 31:1"
          "Numbers 11:29, Exodus 31:1, Exodus 31:3"
          "The idiom mī yittēn introduces a wish in Numbers. Exodus describes Bezalel as filled for skilled work." ]
      "Wilderness dispute over prophecy with a tabernacle commission for comparison"
      "Moses answers Joshua about Eldad and Medad prophesying in the camp. Bezalel receives a distinct commission as an artisan.",

    hebrewSource "SRC.OT.TH.NUM.14.18-19" "A plea for pardon after the scouts' report"
      "Numbers" "Numbers 14:18-19 (compare Numbers 15:30)"
      "אֶרֶךְ אַפַּיִם וְרַב־חֶסֶד … סְלַח־נָא לַעֲוֺן הָעָם הַזֶּה כְּגֹדֶל חַסְדֶּךָ … תַּעֲשֶׂה בְּיָד רָמָה"
      "ʾerek ʾappayim wərab-ḥesed … səlaḥ-nāʾ laʿăwōn hāʿām hazzeh kəgōdel ḥasdekā … taʿăśeh bəyād rāmāh"
      [ ⟨"סָלַח", "sālaḥ", "Qal imperative masculine singular with the particle nāʾ, addressed to God.",
          ["forgive", "pardon"]⟩,
        ⟨"עָוֹן", "ʿāwōn", "Masculine singular construct in the phrase concerning the people's wrongdoing.",
          ["iniquity", "guilt", "liability"]⟩ ]
      [ mtWitness "Numbers 15:30"
          "Numbers 14:18, Numbers 14:19, Numbers 15:30"
          "Moses turns the divine character formula into a direct appeal. The adjacent legal material distinguishes deliberate high-handed action." ]
      "Intercessory prayer with a legal parallel on defiance"
      "Moses petitions for the wilderness community. Numbers 15:30 addresses both the native and the resident foreigner.",

    hebrewSource "SRC.OT.TH.DEUT.4.35-39" "What Israel saw at Horeb and what it could know"
      "Deuteronomy" "Deuteronomy 4:35-39 (compare Deuteronomy 4:15)"
      "אַתָּה הָרְאֵתָ לָדַעַת כִּי יְהוָה הוּא הָאֱלֹהִים אֵין עוֹד מִלְבַדּוֹ … לֹא רְאִיתֶם כָּל־תְּמוּנָה"
      "ʾattāh horʾētā lādaʿat kī YHWH hūʾ hāʾĕlōhīm ʾēn ʿōd milləbaddō … lōʾ rəʾītem kol-təmūnāh"
      [ ⟨"רָאָה", "rāʾāh", "Hophal perfect second masculine singular in 4:35. The corresponding Qal plural in 4:15 describes what Israel saw.",
          ["see", "be shown"]⟩,
        ⟨"תְּמוּנָה", "təmūnāh", "Feminine singular noun within the negated visual report of 4:15.",
          ["form", "likeness", "visible shape"]⟩,
        ⟨"יָדַע", "yādaʿ", "Qal infinitive construct with lə- expressing the purpose of the disclosure in 4:35.",
          ["know", "recognize", "acknowledge"]⟩ ]
      [ mtWitness "Deuteronomy 4:15"
          "Deuteronomy 4:35, Deuteronomy 4:15"
          "The address juxtaposes public disclosure at Horeb with the absence of a visible form. The denial of a rival is repeated in 4:39." ]
      "Covenant exhortation recalling Sinai"
      "Moses addresses Israel in Moab about the experiences of the exodus and Horeb and their bearing on worship.",

    hebrewSource "SRC.OT.TH.DEUT.5.12-15" "Rest for the worker who serves your household"
      "Deuteronomy" "Deuteronomy 5:12-15"
      "שָׁמוֹר אֶת־יוֹם הַשַׁבָּת לְקַדְּשׁוֹ … לְמַעַן יָנוּחַ עַבְדְּךָ וַאֲמָתְךָ כָּמוֹךָ׃ וְזָכַרְתָּ כִּי־עֶבֶד הָיִיתָ בְּאֶרֶץ מִצְרַיִם"
      "šāmōr ʾet-yōm haššabbāt ləqaddəšō … ləmaʿan yānūaḥ ʿabdəkā waʾămātkā kāmōkā / wəzākartā kī-ʿebed hāyītā bəʾereṣ miṣrayim"
      [ ⟨"שָׁמַר", "šāmar", "Qal infinitive absolute with directive force in 5:12.",
          ["keep", "observe", "guard"]⟩,
        ⟨"נוּחַ", "nūaḥ", "Qal imperfect third masculine singular after the purpose conjunction in 5:14.",
          ["rest", "settle", "cease from labor"]⟩,
        ⟨"עֶבֶד", "ʿebed", "Masculine singular noun, suffixed in 5:14 and predicated of the addressee in 5:15.",
          ["slave", "servant", "bondworker"]⟩ ]
      [ mtWitness "Deuteronomy 5:12-15"
          "Deuteronomy 5:12, Deuteronomy 5:14, Deuteronomy 5:15"
          "The purpose clause gives the male and female servant rest like the household head. The next verse recalls slavery in Egypt.",
        ⟨"Dead Sea Scrolls, 4Q41 (4QDeutⁿ), Sabbath commandment",
          "This Qumran copy brings the creation rationale into the Sabbath command alongside the exodus rationale.",
          "The expanded form witnesses an early combination of the two rationales."⟩ ]
      "Decalogue in Moses' covenant address"
      "Israelite households must extend the weekly rest to dependants, resident foreigners and animals.",

    hebrewSource "SRC.OT.TH.DEUT.7.6-9" "Election, affection and an ancestral oath"
      "Deuteronomy" "Deuteronomy 7:6-9"
      "בְּךָ בָּחַר יְהוָה אֱלֹהֶיךָ לִהְיוֹת לוֹ לְעַם סְגֻלָּה … הָאֵל הַנֶּאֱמָן שֹׁמֵר הַבְּרִית וְהַחֶסֶד"
      "bəkā bāḥar YHWH ʾĕlōheykā lihyōt lō ləʿam səgullāh … hāʾēl hanneʾĕmān šōmēr habbərīt wəhaḥesed"
      [ ⟨"בָּחַר", "bāḥar", "Qal perfect third masculine singular, with the chosen people marked by bə-.",
          ["choose", "select"]⟩,
        ⟨"אָמַן", "ʾāman", "Niphal participle masculine singular with article modifying ʾēl in 7:9.",
          ["be faithful", "be reliable", "endure"]⟩ ]
      [ mtWitness "Deuteronomy 7:6"
          "Deuteronomy 7:6, Deuteronomy 7:9"
          "The speech grounds election in love and the ancestral oath in 7:8 and describes covenant keeping in 7:9." ]
      "Covenant election discourse"
      "Moses addresses Israel on its entry into the land. The comparison with more numerous peoples concerns the ground of its election.",

    hebrewSource "SRC.OT.TH.DEUT.10.17-19" "Divine impartiality and love of the stranger"
      "Deuteronomy" "Deuteronomy 10:17-19"
      "לֹא־יִשָּׂא פָנִים וְלֹא יִקַּח שֹׁחַד׃ עֹשֶׂה מִשְׁפַּט יָתוֹם וְאַלְמָנָה וְאֹהֵב גֵּר … וַאֲהַבְתֶּם אֶת־הַגֵּר"
      "lōʾ-yiśśāʾ pānīm wəlōʾ yiqqaḥ šōḥad / ʿōśeh mišpaṭ yātōm wəʾalmānāh wəʾōhēb gēr … waʾăhabtem ʾet-haggēr"
      [ ⟨"גֵּר", "gēr", "Masculine singular noun, object of the participle of love in 10:18 and of the addressed plural verb in 10:19.",
          ["resident foreigner", "sojourner"]⟩,
        ⟨"שֹׁחַד", "šōḥad", "Masculine singular object of the negated taking verb in 10:17.",
          ["bribe", "inducement"]⟩ ]
      [ mtWitness "Deuteronomy 10:17"
          "Deuteronomy 10:17, Deuteronomy 10:18, Deuteronomy 10:19"
          "The object gēr is carried from God's action into Israel's duty. The accompanying gifts are bread and clothing." ]
      "Covenant exhortation grounded in the divine character"
      "Moses addresses Israel collectively about just treatment of the orphan, widow and resident foreigner.",

    hebrewSource "SRC.OT.TH.DEUT.15.1-11" "Release, lending and the approach of the seventh year"
      "Deuteronomy" "Deuteronomy 15:1-11"
      "מִקֵּץ שֶׁבַע־שָׁנִים תַּעֲשֶׂה שְׁמִטָּה … פָתֹחַ תִּפְתַּח אֶת־יָדְךָ לוֹ"
      "miqqēṣ šebaʿ-šānīm taʿăśeh šəmiṭṭāh … pātōaḥ tiptaḥ ʾet-yādkā lō"
      [ ⟨"שְׁמִטָּה", "šəmiṭṭāh", "Feminine singular noun naming the periodic release in 15:1.",
          ["release", "remission"]⟩,
        ⟨"פָּתַח", "pātaḥ", "Qal infinitive absolute followed by Qal imperfect second masculine singular with hand as object.",
          ["open", "open freely"]⟩ ]
      [ mtWitness "Deuteronomy 15:1"
          "Deuteronomy 15:1, Deuteronomy 15:8"
          "The law places the open-hand instruction beside the release. Verse 9 identifies the temptation to withhold a loan as the year approaches." ]
      "Sabbatical release and lending law"
      "Israelite creditors are addressed about poor kin. Verse 3 distinguishes collection from a foreigner.",

    hebrewSource "SRC.OT.TH.DEUT.17.14-20" "A king under a written law"
      "Deuteronomy" "Deuteronomy 17:14-20"
      "אָשִׂימָה עָלַי מֶלֶךְ כְּכָל־הַגּוֹיִם … וְכָתַב לוֹ אֶת־מִשְׁנֵה הַתּוֹרָה הַזֹּאת … לְבִלְתִּי רוּם־לְבָבוֹ מֵאֶחָיו"
      "ʾāśīmāh ʿālay melek kəkol-haggōyim … wəkātab lō ʾet-mišnēh hattōrāh hazzōʾt … ləbiltī rūm-ləbābō mēʾeḥāyw"
      [ ⟨"מִשְׁנֶה", "mišneh", "Masculine singular construct before the instruction in 17:18.",
          ["copy", "duplicate", "repetition"]⟩,
        ⟨"רוּם", "rūm", "Qal infinitive construct after ləbiltī in 17:20, with his heart as subject.",
          ["rise", "be high", "be exalted"]⟩ ]
      [ mtWitness "Deuteronomy 17:14"
          "Deuteronomy 17:14, Deuteronomy 17:18, Deuteronomy 17:20"
          "The people's request is followed by rules for the king. The copy is written in relation to the Levitical priests' text and read throughout his life." ]
      "Law of the king in Deuteronomy's legal collection"
      "Israel may set over itself a chosen kinsman. The duties concerning horses, wives, wealth and the written instruction bind the officeholder.",

    hebrewSource "SRC.OT.TH.DEUT.18.15-22" "Prophetic authority and the failure of a prediction"
      "Deuteronomy" "Deuteronomy 18:15-22 (compare 1 Samuel 3:19)"
      "אֵלָיו תִּשְׁמָעוּן … בְּזָדוֹן דִּבְּרוֹ הַנָּבִיא לֹא תָגוּר מִמֶּנּוּ … וְלֹא־הִפִּיל מִכָּל־דְּבָרָיו אָרְצָה"
      "ʾēlāw tišmāʿūn … bəzādōn dibbərō hannābīʾ lōʾ tāgūr mimmennū … wəlōʾ-hippīl mikkol-dəbārāw ʾārṣāh"
      [ ⟨"נָבִיא", "nābīʾ", "Masculine singular noun, subject of the speech verb in 18:22.",
          ["prophet", "spokesperson"]⟩,
        ⟨"זָדוֹן", "zādōn", "Masculine singular noun after bə-, characterizing the speaker's manner.",
          ["presumption", "arrogance", "insolence"]⟩ ]
      [ mtWitness "1 Samuel 3:19"
          "Deuteronomy 18:15, Deuteronomy 18:22, 1 Samuel 3:19"
          "The law considers an oracle that fails to occur. Samuel's accreditation uses the complementary image of words falling to the ground." ]
      "Law concerning prophetic speech with a prophetic call narrative for comparison"
      "Moses addresses Israel about a prophet raised from its midst and hearers deciding whether to fear a speaker.",

    hebrewSource "SRC.OT.TH.DEUT.24.14-22" "Wages by sundown and food left in the field"
      "Deuteronomy" "Deuteronomy 24:14-22 (compare Leviticus 19:9)"
      "בְּיוֹמוֹ תִתֵּן שְׂכָרוֹ … לַגֵּר לַיָּתוֹם וְלָאַלְמָנָה יִהְיֶה … וְלֶקֶט קְצִירְךָ לֹא תְלַקֵּט"
      "bəyōmō tittēn śəkārō … laggēr layyātōm wəlāʾalmānāh yihyeh … wəleqeṭ qəṣīrəkā lōʾ təlaqqēṭ"
      [ ⟨"שָׂכָר", "śākār", "Masculine singular noun with a third masculine singular possessive suffix in 24:15.",
          ["wages", "hire", "payment"]⟩,
        ⟨"לֶקֶט", "leqeṭ", "Masculine singular construct before the suffixed word for harvest in Leviticus 19:9.",
          ["gleanings", "what is left to gather"]⟩ ]
      [ mtWitness "Leviticus 19:9"
          "Deuteronomy 24:15, Deuteronomy 24:19, Leviticus 19:9"
          "The wage clause fixes a time. The forgotten sheaf is assigned to the foreigner, the orphan and the widow. Leviticus supplies a parallel gleaning rule." ]
      "Household labor and harvest prescriptions"
      "Employers owe poor day laborers timely payment. Landholders owe access to food to people without reliable support.",

    hebrewSource "SRC.OT.TH.DEUT.29.29" "Hidden things and the instruction entrusted to families"
      "Deuteronomy" "Deuteronomy 29:29 (compare Deuteronomy 6:20)"
      "הַנִּסְתָּרֹת לַיהוָה אֱלֹהֵינוּ וְהַנִּגְלֹת לָנוּ וּלְבָנֵינוּ עַד־עוֹלָם לַעֲשׂוֹת אֶת־כָּל־דִּבְרֵי הַתּוֹרָה הַזֹּאת … כִּי־יִשְׁאָלְךָ בִנְךָ מָחָר"
      "hannistārōt laYHWH ʾĕlōhēnū wəhanniglōt lānū ūləbānēnū ʿad-ʿōlām laʿăśōt ʾet-kol-dibrē hattōrāh hazzōʾt … kī-yišʾālkā binkā māḥār"
      [ ⟨"סָתַר", "sātar", "Niphal participle feminine plural with article, used substantivally of hidden matters.",
          ["be concealed", "be hidden"]⟩,
        ⟨"גָּלָה", "gālāh", "Niphal participle feminine plural with article, used substantivally of disclosed matters.",
          ["be uncovered", "be revealed"]⟩ ]
      [ mtWitness "Deuteronomy 6:20"
          "Deuteronomy 29:28, Deuteronomy 6:20"
          "English 29:29 corresponds to MT 29:28. Masoretic extraordinary dots mark lānū, ūləbānēnū and the first letter of ʿad." ]
      "Covenant conclusion with a parallel on teaching children"
      "Israel and its descendants receive the disclosed teaching for practice. In 6:20 a child asks the meaning of the stipulations.",

    hebrewSource "SRC.OT.TH.DEUT.30.11-20" "A near commandment and the choice of life"
      "Deuteronomy" "Deuteronomy 30:11-20"
      "בְּפִיךָ וּבִלְבָבְךָ לַעֲשֹׂתוֹ … הַחַיִּים וְהַמָּוֶת נָתַתִּי לְפָנֶיךָ … וּבָחַרְתָּ בַּחַיִּים לְמַעַן תִּחְיֶה"
      "bəpīkā ūbilbābəkā laʿăśōtō … haḥayyīm wəhammāwet nātattī ləpāneykā … ūbāḥartā baḥayyīm ləmaʿan tiḥyeh"
      [ ⟨"בָּחַר", "bāḥar", "Qal second masculine singular with sequential waw and directive force in 30:19.",
          ["choose", "select"]⟩,
        ⟨"חַיִּים", "ḥayyīm", "Masculine plural noun with singular abstract sense, governed by bə- in the choice formula.",
          ["life", "continued life", "vitality"]⟩ ]
      [ mtWitness "Deuteronomy 30:19"
          "Deuteronomy 30:14, Deuteronomy 30:19"
          "The near word is in mouth and heart for doing. Heaven and earth witness the alternatives set before the addressee." ]
      "Covenant appeal with witnesses and sanctions"
      "Moses addresses Israel and its descendants as they approach the land. The singular addressee bears a collective history and future.",

    hebrewSource "SRC.OT.TH.DEUT.32.4-39" "The Rock's justice and the power to wound and heal"
      "Deuteronomy" "Deuteronomy 32:4 and Deuteronomy 32:39 (compare Deuteronomy 32:21)"
      "הַצּוּר תָּמִים פָּעֳלוֹ כִּי כָל־דְּרָכָיו מִשְׁפָּט … הֵם קִנְאוּנִי בְלֹא־אֵל … אֲנִי אָמִית וַאֲחַיֶּה מָחַצְתִּי וַאֲנִי אֶרְפָּא"
      "haṣṣūr tāmīm poʿŏlō kī kol-dərākāw mišpāṭ … hēm qinʾūnī bəlōʾ-ʾēl … ʾănī ʾāmīt waʾăḥayyeh māḥaṣtī waʾănī ʾerpāʾ"
      [ ⟨"צוּר", "ṣūr", "Masculine singular noun with article, used as a divine epithet in 32:4.",
          ["rock", "crag", "stronghold"]⟩,
        ⟨"תָּמִים", "tāmīm", "Masculine singular predicate adjective applied to the Rock's work.",
          ["whole", "blameless", "sound"]⟩,
        ⟨"רָפָא", "rāpāʾ", "Qal imperfect first common singular in the divine speech of 32:39.",
          ["heal", "restore"]⟩ ]
      [ mtWitness "Deuteronomy 32:21"
          "Deuteronomy 32:4, Deuteronomy 32:21, Deuteronomy 32:39"
          "The opening tribute to the Rock, the accusation of rival worship and the first-person speech belong to the same song." ]
      "Covenant song with accusation and divine response"
      "Moses recites the song before Israel. In the final divine speech hearers are summoned to recognize God's sole power to deliver.",

    hebrewSource "SRC.OT.TH.JOSH.24.14-15" "Choosing whom to serve at Shechem"
      "Joshua" "Joshua 24:14-15"
      "בַּחֲרוּ לָכֶם הַיּוֹם אֶת־מִי תַעֲבֹדוּן … וְאָנֹכִי וּבֵיתִי נַעֲבֹד אֶת־יְהוָה"
      "baḥărū lākem hayyōm ʾet-mī taʿăbōdūn … wəʾānōkī ūbētī naʿăbōd ʾet-YHWH"
      [ ⟨"בָּחַר", "bāḥar", "Qal imperative masculine plural with lākem in 24:15.",
          ["choose", "select"]⟩,
        ⟨"עָבַד", "ʿābad", "Qal imperfect second masculine plural with final nun, then first common plural in Joshua's reply.",
          ["serve", "labor for", "worship"]⟩ ]
      [ mtWitness "Joshua 24:15"
          "Joshua 24:15"
          "Joshua moves from a plural imperative addressed to the assembly to a first plural commitment for his household." ]
      "Covenant renewal speech"
      "Joshua challenges Israel's gathered tribes at Shechem. His declaration names his own household as a participant.",

    hebrewSource "SRC.OT.TH.JUDG.21.25" "The kingless refrain at the end of Judges"
      "Judges" "Judges 21:25 (compare Judges 2:6-10)"
      "אֵין מֶלֶךְ בְּיִשְׂרָאֵל אִישׁ הַיָּשָׁר בְּעֵינָיו יַעֲשֶׂה … אִישׁ לְנַחֲלָתוֹ לָרֶשֶׁת אֶת־הָאָרֶץ"
      "ʾēn melek bəyiśrāʾēl ʾīš hayyāšār bəʿēnāyw yaʿăśeh … ʾīš lənaḥălātō lārešet ʾet-hāʾāreṣ"
      [ ⟨"מֶלֶךְ", "melek", "Masculine singular noun following the negative existential in 21:25.",
          ["king", "ruler"]⟩,
        ⟨"יָשָׁר", "yāšār", "Masculine singular adjective with article used substantivally, qualified by in his eyes.",
          ["right", "upright", "straight"]⟩ ]
      [ mtWitness "Judges 2:6"
          "Judges 21:25, Judges 2:6"
          "The phrase naming what is right in one's own eyes follows the absence of a king. The earlier dispersal under Joshua provides a narrative point of comparison." ]
      "Editorial refrain closing a narrative of civil violence"
      "The narrator addresses readers after the war with Benjamin and the seizure of women. The assessment concerns Israel's conduct as a people.",

    hebrewSource "SRC.OT.TH.RUTH.1.16-17" "Ruth binds her future to Naomi's"
      "Ruth" "Ruth 1:16-17"
      "עַמֵּךְ עַמִּי וֵאלֹהַיִךְ אֱלֹהָי׃ בַּאֲשֶׁר תָּמוּתִי אָמוּת וְשָׁם אֶקָּבֵר"
      "ʿammēk ʿammī wēʾlōhayik ʾĕlōhāy / baʾăšer tāmūtī ʾāmūt wəšām ʾeqqābēr"
      [ ⟨"עַם", "ʿam", "Masculine singular noun with second feminine singular and first common singular suffixes in two matching forms.",
          ["people", "kindred", "community"]⟩,
        ⟨"קָבַר", "qābar", "Niphal imperfect first common singular in Ruth's declaration about burial.",
          ["be buried", "be interred"]⟩ ]
      [ mtWitness "Ruth 1:16"
          "Ruth 1:16, Ruth 1:17"
          "The suffixes in the nominal clauses distinguish Naomi's people and God from Ruth's avowal of them as her own." ]
      "Travel narrative with a personal oath of loyalty"
      "Ruth, a Moabite widow, speaks to her Israelite mother-in-law Naomi on the road back to Judah.",

    hebrewSource "SRC.OT.TH.1SAM.8.6-18" "Samuel's warning about what a king will take"
      "1 Samuel" "1 Samuel 8:6-18 (compare 1 Samuel 14:47)"
      "מִשְׁפַּט הַמֶּלֶךְ … אֶת־בְּנֵיכֶם יִקָּח … וְאַתֶּם תִּהְיוּ־לוֹ לַעֲבָדִים … וְשָׁאוּל לָכַד הַמְּלוּכָה עַל־יִשְׂרָאֵל"
      "mišpaṭ hammelek … ʾet-bənēkem yiqqāḥ … wəʾattem tihyū-lō laʿăbādīm … wəšāʾūl lākad hamməlūkāh ʿal-yiśrāʾēl"
      [ ⟨"מִשְׁפָּט", "mišpāṭ", "Masculine singular construct before the king in Samuel's description of royal practice.",
          ["custom", "prerogative", "rule"]⟩,
        ⟨"לָקַח", "lāqaḥ", "Qal imperfect third masculine singular of repeated taking, here with your sons as object.",
          ["take", "seize", "acquire"]⟩ ]
      [ mtWitness "1 Samuel 14:47"
          "1 Samuel 8:11, 1 Samuel 8:17, 1 Samuel 14:47"
          "The warning catalogs sons, daughters, fields, produce and labor. The later regnal summary presents Saul taking up kingship and waging war." ]
      "Prophetic warning about royal custom with a regnal summary"
      "Samuel speaks to the people who requested a king. Their households supply the personnel and resources described.",

    hebrewSource "SRC.OT.TH.1SAM.16.7" "The seer's limits when choosing a king"
      "1 Samuel" "1 Samuel 16:7 (compare 1 Samuel 15:24)"
      "הָאָדָם יִרְאֶה לַעֵינַיִם וַיהוָה יִרְאֶה לַלֵּבָב … כִּי יָרֵאתִי אֶת־הָעָם וָאֶשְׁמַע בְּקוֹלָם"
      "hāʾādām yirʾeh laʿēnayim waYHWH yirʾeh lallēbāb … kī yārēʾtī ʾet-hāʿām wāʾešmaʿ bəqōlām"
      [ ⟨"עַיִן", "ʿayin", "Dual noun with preposition and article in the account of human seeing.",
          ["eye", "sight", "visible aspect"]⟩,
        ⟨"לֵבָב", "lēbāb", "Masculine singular noun with preposition and article in the parallel clause of 16:7.",
          ["heart", "mind", "inner disposition"]⟩ ]
      [ mtWitness "1 Samuel 15:24"
          "1 Samuel 16:7, 1 Samuel 15:24"
          "MT repeats yirʾeh with different observers and complements. Saul's confession of fear in 15:24 supplies a narrative instance of concealed motive." ]
      "Prophetic correction in a royal selection narrative"
      "God corrects Samuel as he considers Eliab among Jesse's sons. Saul has separately acknowledged yielding to the people.",

    hebrewSource "SRC.OT.TH.2SAM.7.8-16" "The house promised to David"
      "2 Samuel" "2 Samuel 7:8-16 (compare 2 Kings 10:30)"
      "אֲנִי אֶהְיֶה־לּוֹ לְאָב וְהוּא יִהְיֶה־לִּי לְבֵן … וְנֶאְמַן בֵּיתְךָ וּמַמְלַכְתְּךָ עַד־עוֹלָם … בְּנֵי רְבִעִים יֵשְׁבוּ לְךָ עַל־כִּסֵּא יִשְׂרָאֵל"
      "ʾănī ʾehyeh-llō ləʾāb wəhūʾ yihyeh-llī ləbēn … wəneʾman bētkā ūmamlaktəkā ʿad-ʿōlām … bənē rəbīʿīm yēšəbū ləkā ʿal-kissēʾ yiśrāʾēl"
      [ ⟨"בַּיִת", "bayit", "Masculine singular with second masculine singular suffix, bētkā in 7:16.",
          ["house", "household", "dynasty"]⟩,
        ⟨"מַמְלָכָה", "mamlākāh", "Feminine singular noun with second masculine singular suffix alongside house in 7:16.",
          ["kingdom", "sovereignty", "reign"]⟩ ]
      [ mtWitness "2 Kings 10:30"
          "2 Samuel 7:14, 2 Samuel 7:16, 2 Kings 10:30"
          "The MT addresses David in the second person in 7:16. The separate promise to Jehu specifies a fourth generation.",
        ⟨"Septuagint (Old Greek), 2 Reigns 7:16",
          "The Greek speaks of his house and kingdom before me where MT reads your house and kingdom before you.",
          "Pronominal perspective differs across the two witnesses."⟩ ]
      "Dynastic oracle with a comparative northern royal oracle"
      "Nathan receives a word for David concerning his offspring. Jehu is the distinct addressee of the limited promise in 2 Kings.",

    hebrewSource "SRC.OT.TH.2SAM.12.1-14" "Nathan confronts David over Uriah and his wife"
      "2 Samuel" "2 Samuel 12:1-14"
      "וַיִּשְׁלַח יְהוָה אֶת־נָתָן אֶל־דָּוִד … אַתָּה הָאִישׁ … אֵת אוּרִיָּה הַחִתִּי הִכִּיתָ בַחֶרֶב … חָטָאתִי לַיהוָה"
      "wayyišlaḥ YHWH ʾet-nātān ʾel-dāwid … ʾattāh hāʾīš … ʾēt ʾūriyyāh haḥittī hikkītā baḥereb … ḥāṭāʾtī laYHWH"
      [ ⟨"שָׁלַח", "šālaḥ", "Qal wayyiqtol third masculine singular, with YHWH as sender and Nathan as object in 12:1.",
          ["send", "dispatch", "commission"]⟩,
        ⟨"נָכָה", "nākāh", "Hiphil perfect second masculine singular addressing David about Uriah in 12:9.",
          ["strike", "strike down", "kill"]⟩,
        ⟨"חָטָא", "ḥāṭāʾ", "Qal perfect first common singular in David's response in 12:13.",
          ["sin", "do wrong", "offend"]⟩ ]
      [ mtWitness "2 Samuel 12:1"
          "2 Samuel 12:1, 2 Samuel 12:7, 2 Samuel 12:9, 2 Samuel 12:13"
          "The narrator identifies Nathan's sender before the ewe-lamb story. The accusation names Uriah and assigns the killing to David." ]
      "Prophetic indictment by judicial parable and sentencing oracle"
      "Nathan confronts the reigning king. David's judgment on the rich man prepares his recognition of his own conduct.",

    hebrewSource "SRC.OT.TH.1KGS.8.27-30" "A house for prayer before the God the heavens cannot contain"
      "1 Kings" "1 Kings 8:27-30"
      "הַשָּׁמַיִם וּשְׁמֵי הַשָּׁמַיִם לֹא יְכַלְכְּלוּךָ … וְשָׁמַעְתָּ וְסָלָחְתָּ"
      "haššāmayim ūšəmē haššāmayim lōʾ yəkalkəlūkā … wəšāmaʿtā wəsālāḥtā"
      [ ⟨"כּוּל", "kūl", "Reduplicated Pilpel imperfect third masculine plural with second masculine singular object in 8:27.",
          ["contain", "hold", "sustain"]⟩,
        ⟨"סָלַח", "sālaḥ", "Qal second masculine singular with sequential waw in a petition following hear in 8:30.",
          ["pardon", "forgive"]⟩ ]
      [ mtWitness "1 Kings 8:27"
          "1 Kings 8:27, 1 Kings 8:30"
          "The prayer uses the heavens of heavens in its spatial question and closes this petition with hearing and pardon." ]
      "Temple dedication prayer"
      "Solomon addresses Israel's God before the assembly. The petition concerns the king and the people praying toward the sanctuary.",

    hebrewSource "SRC.OT.TH.1KGS.19.11-13" "Elijah hears a sound after the fire"
      "1 Kings" "1 Kings 19:11-13 (compare Exodus 19:16)"
      "וְאַחַר הָאֵשׁ קוֹל דְּמָמָה דַקָּה … וַיָּלֶט פָּנָיו בְּאַדַּרְתּוֹ … קֹלֹת וּבְרָקִים"
      "wəʾaḥar hāʾēš qōl dəmāmāh daqqāh … wayyāleṭ pānāw bəʾaddartō … qōlōt ūbərāqīm"
      [ ⟨"דְּמָמָה", "dəmāmāh", "Feminine singular noun dependent on qōl in 19:12.",
          ["stillness", "quiet", "silence"]⟩,
        ⟨"דַּק", "daq", "Feminine singular adjective daqqāh agreeing with dəmāmāh.",
          ["fine", "thin", "slight"]⟩ ]
      [ mtWitness "Exodus 19:16"
          "1 Kings 19:12, 1 Kings 19:13, Exodus 19:16"
          "MT places the fine stillness after fire and then narrates Elijah covering his face. Exodus recalls thunder and lightning at Sinai.",
        ⟨"Septuagint, 3 Reigns 19:12",
          "The Greek describes a light breeze and explicitly locates the Lord there.",
          "The Greek is more explicit about presence after the fire."⟩ ]
      "Theophany narrative with a Sinai comparison"
      "Elijah stands at Horeb and receives a renewed address. The thunder at Sinai in Exodus was heard by the assembled people.",

    hebrewSource "SRC.OT.TH.NEH.5.1-13" "An outcry over pledged fields and debt servitude"
      "Nehemiah" "Nehemiah 5:1-13 (compare Deuteronomy 15:12)"
      "צַעֲקַת הָעָם וּנְשֵׁיהֶם גְּדוֹלָה … הָשִׁיבוּ נָא לָהֶם כְּהַיּוֹם שְׂדֹתֵיהֶם כַּרְמֵיהֶם זֵיתֵיהֶם וּבָתֵּיהֶם … תְּשַׁלְּחֶנּוּ חָפְשִׁי מֵעִמָּךְ"
      "ṣaʿăqat hāʿām ūnəšēhem gədōlāh … hāšībū nāʾ lāhem kəhayyōm śədōtēhem karmēhem zētēhem ūbāttēhem … təšalləḥennū ḥopšī mēʿimmāk"
      [ ⟨"צְעָקָה", "ṣəʿāqāh", "Feminine singular construct ṣaʿăqat introducing the people's outcry.",
          ["outcry", "cry for redress"]⟩,
        ⟨"שׁוּב", "šūb", "Hiphil imperative masculine plural in the demand of 5:11, with recipients and property specified.",
          ["return", "restore", "give back"]⟩ ]
      [ mtWitness "Deuteronomy 15:12"
          "Nehemiah 5:1, Nehemiah 5:11, Deuteronomy 15:12"
          "The narrator records a demand for restitution and an oath before priests. The parallel law concerns the release of a Hebrew servant." ]
      "First-person governor's account of a public economic dispute"
      "Judean families and their wives bring the complaint. Nehemiah addresses nobles and officials, includes his own lending circle and summons the assembly." ]

/-- Interpretive bridges, including separately identified alternatives for disputed readings. -/
def otTorahHistoryReadings : List ReadingOption :=
  [ { readingId := "R.OTTH.GEN.1.31.WHOLE"
      sourceId := "SRC.OT.TH.GEN.1.31"
      label := "Cosmic goodness can include pre-human predation"
      originalBasis :=
        "God sees kol-ʾăšer ʿāśāh, the whole of what he made. Taking the whole order as the object of ṭōb məʾōd allows predator and prey to belong to a good creation before human beings appear."
      formalParameterTag := "creation.goodWholeCompatibleWithPredation"
      isContested := true },
    { readingId := "R.OTTH.GEN.1.31.PEACE"
      sourceId := "SRC.OT.TH.GEN.1.31"
      label := "The initial verdict describes a peaceable animal order"
      originalBasis :=
        "The food allocation to humans and land animals in Genesis 1:29-30 immediately precedes the final verdict. Reading that allocation as exhaustive and the sequence as temporal supports an initial order free of predation, including before human agency."
      formalParameterTag := "creation.originalPeaceExcludesPredation"
      isContested := true },
    { readingId := "R.OTTH.GEN.2.15-25.MUTUALITY"
      sourceId := "SRC.OT.TH.GEN.2.15-25"
      label := "A corresponding partner and shared kinship"
      originalBasis :=
        "Genesis 2:18-24 answers solitude with ʿēzer kənegdō, a helper corresponding to the human. The man's recognition of shared bone and flesh and the plural wəhāyū support reciprocal obligations within the household."
      formalParameterTag := "household.correspondingPartners"
      isContested := true },
    { readingId := "R.OTTH.GEN.2.15-25.ORDER"
      sourceId := "SRC.OT.TH.GEN.2.15-25"
      label := "The creation sequence grounds an ordered household"
      originalBasis :=
        "The helper is made for the already formed human, who first received the garden command and then identifies the woman as his own flesh. Treating that narrative sequence as binding yields ordered authority within shared kinship."
      formalParameterTag := "household.creationOrderAuthority"
      isContested := true },
    { readingId := "R.OTTH.GEN.2.15-25.GARDEN"
      sourceId := "SRC.OT.TH.GEN.2.15-25"
      label := "Garden work includes a duty of care"
      originalBasis :=
        "The two infinitives in Genesis 2:15 assign working and keeping the garden to its human occupant, joining cultivation and preservation as paired duties."
      formalParameterTag := "creation.cultivationAndCare"
      isContested := false },
    { readingId := "R.OTTH.GEN.4.8-10.OUTCRY"
      sourceId := "SRC.OT.TH.GEN.4.8-10"
      label := "The victim's blood supplies the accusation"
      originalBasis :=
        "After Cain kills Abel, dəmē ʾāḥīkā takes a plural participle of crying out. Divine inquiry proceeds on behalf of a victim who can no longer speak, even before the killer gives a truthful account."
      formalParameterTag := "justice.victimOutcry"
      isContested := false },
    { readingId := "R.OTTH.GEN.6.5-13.VIOLENCE"
      sourceId := "SRC.OT.TH.GEN.6.5-13"
      label := "The flood diagnosis has personal and public dimensions"
      originalBasis :=
        "Genesis 6:5 describes the yēṣer of human thought, while 6:11 describes earth filled with ḥāmās. Together the two clauses tie the flood judgment to both inward inclination and widespread violence."
      formalParameterTag := "judgment.inclinationAndViolence"
      isContested := false },
    { readingId := "R.OTTH.GEN.9.5-6.IMAGE"
      sourceId := "SRC.OT.TH.GEN.9.5-6"
      label := "The image supplies a reason to answer for bloodshed"
      originalBasis :=
        "The causal kī in Genesis 9:6 gives creation in the divine image as the reason attached to the shedder's fate. The demand for an accounting in 9:5 extends that concern beyond a single kin group."
      formalParameterTag := "humanLife.imageGroundedAccountability"
      isContested := false },
    { readingId := "R.OTTH.GEN.11.1-9.DISPERSAL"
      sourceId := "SRC.OT.TH.GEN.11.1-9"
      label := "The builders seek a name and security against dispersion"
      originalBasis :=
        "The builders say their purpose is to make a šēm and avert scattering. The final reversal, expressed through bālal and dispersal, makes this particular city's project the object of judgment."
      formalParameterTag := "collectivePower.nameAndDispersion"
      isContested := false },
    { readingId := "R.OTTH.GEN.15.1-6.TRUST"
      sourceId := "SRC.OT.TH.GEN.15.1-6"
      label := "Trust in the giver of a specific promise is reckoned as righteousness"
      originalBasis :=
        "Abram asks about an heir, hears the promise about his offspring and trusts YHWH. Reading God as the implicit subject of the reckoning makes ṣədāqāh a divine evaluation of that trust."
      formalParameterTag := "covenant.promiseTrustReckoned"
      isContested := true },
    { readingId := "R.OTTH.GEN.15.1-6.RECKONER"
      sourceId := "SRC.OT.TH.GEN.15.1-6"
      label := "Abram can be read as recognizing the promiser's righteousness"
      originalBasis :=
        "MT leaves the masculine singular subject of wayyaḥšəbehā unexpressed. Keeping Abram as subject takes the promise as evidence he credits to God as righteousness. This option depends on how the pronouns are resolved."
      formalParameterTag := "covenant.promiseRecognizedAsRight"
      isContested := true },
    { readingId := "R.OTTH.GEN.18.19-25.INTERCESSION"
      sourceId := "SRC.OT.TH.GEN.18.19-25"
      label := "Intercession appeals to discrimination in judgment"
      originalBasis :=
        "Abraham's household is charged with ṣədāqāh and mišpāṭ. His question about the Judge of all the earth applies that vocabulary to the fate of righteous persons among the guilty before the cities fall."
      formalParameterTag := "justice.distinguishRighteousFromGuilty"
      isContested := false },
    { readingId := "R.OTTH.GEN.22.1-14.TEST"
      sourceId := "SRC.OT.TH.GEN.22.1-14"
      label := "The test reaches its narrated end when the command is stayed"
      originalBasis :=
        "The narrator identifies a test before Abraham acts. The messenger then forbids the stroke, and a ram is offered in Isaac's place. Any inference about obedience must include the second command and its beneficiary."
      formalParameterTag := "obedience.testIncludesRestraint"
      isContested := false },
    { readingId := "R.OTTH.GEN.50.20.REDIRECTION"
      sourceId := "SRC.OT.TH.GEN.50.20"
      label := "Providence repurposes an evil human act"
      originalBasis :=
        "The brothers intend rāʿāh and Joseph names their act as such. The divine purpose terminates in preservation through famine. A redemptive reading assigns the malicious intent to the brothers and God's agency to turning its effects toward life."
      formalParameterTag := "providence.repurposesHarm"
      isContested := true },
    { readingId := "R.OTTH.GEN.50.20.ORDINATION"
      sourceId := "SRC.OT.TH.GEN.50.20"
      label := "Providence intends the same event under a different end"
      originalBasis :=
        "Both subjects govern ḥāšab, and the feminine object suffix carries the matter into the second clause. On this reading God intended the sale itself for preservation while the brothers meant it for harm, placing divine intention at the level of the event."
      formalParameterTag := "providence.intendsEventForGood"
      isContested := true },
    { readingId := "R.OTTH.EXOD.2.23-25.REMEMBRANCE"
      sourceId := "SRC.OT.TH.EXOD.2.23-25"
      label := "The slaves' cry elicits covenant remembrance"
      originalBasis :=
        "The change of regime begins with a king who does not know Joseph. Israel's groaning is heard, and the object of divine remembrance is the covenant with the ancestors. This makes the appeal historically and relationally specific."
      formalParameterTag := "deliverance.heardCovenantCry"
      isContested := false },
    { readingId := "R.OTTH.EXOD.12.1-14.MEMORIAL"
      sourceId := "SRC.OT.TH.EXOD.12.1-14"
      label := "Household observance carries the memory of deliverance forward"
      originalBasis :=
        "The blood is a sign on houses and the day a zikkārōn. The later night of vigil extends this memory to successive generations, linking a past household rescue to recurring communal practice."
      formalParameterTag := "worship.intergenerationalPassover"
      isContested := false },
    { readingId := "R.OTTH.EXOD.19.4-6.VOCATION"
      sourceId := "SRC.OT.TH.EXOD.19.4-6"
      label := "Rescue precedes the people's priestly vocation"
      originalBasis :=
        "God first says he brought Israel to himself. The conditional summons to hear and keep the covenant then names a səgullāh and a mamleket kōhănīm. The order distinguishes prior rescue from the obligations of the people so called."
      formalParameterTag := "covenant.rescuePrecedesVocation"
      isContested := false },
    { readingId := "R.OTTH.EXOD.20.1-17.LIBERATION"
      sourceId := "SRC.OT.TH.EXOD.20.1-17"
      label := "The commands speak with the authority of Israel's liberator"
      originalBasis :=
        "The speaker identifies himself by bringing Israel out of the house of slaves before giving commands. Within the Decalogue, the rest commanded by zākōr extends into each household's arrangements for work."
      formalParameterTag := "law.obligationAfterDeliverance"
      isContested := false },
    { readingId := "R.OTTH.EXOD.21.22-25.MOTHER"
      sourceId := "SRC.OT.TH.EXOD.21.22-25"
      label := "The fine and the talion distinguish fetal loss from harm to the woman"
      originalBasis :=
        "Taking the children going out as miscarriage yields a fine for pregnancy loss and talion for further injury to the woman. This reading supplies the woman as the implicit bearer of ʾāsōn."
      formalParameterTag := "injury.harmToWomanAfterMiscarriage"
      isContested := true },
    { readingId := "R.OTTH.EXOD.21.22-25.EITHER"
      sourceId := "SRC.OT.TH.EXOD.21.22-25"
      label := "The harm condition can reach mother or child"
      originalBasis :=
        "Taking the children going out as premature delivery leaves their outcome open. Since the Hebrew names no bearer of ʾāsōn, proportional liability can apply to injury suffered by either mother or child. The Greek introduces a separate criterion of formation."
      formalParameterTag := "injury.harmToEitherAfterDelivery"
      isContested := true },
    { readingId := "R.OTTH.EXOD.23.1-9.EVIDENCE"
      sourceId := "SRC.OT.TH.EXOD.23.1-9"
      label := "Judgment requires insulation from falsehood, crowds and gifts"
      originalBasis :=
        "The bans on a false report, following many into wrongdoing, and taking šōḥad identify distinct routes by which a case can be distorted. The command regarding a gēr brings the vulnerable party within the same judicial ethic."
      formalParameterTag := "justice.resistDistortedTestimony"
      isContested := false },
    { readingId := "R.OTTH.EXOD.32.1-14.INTERCESSION"
      sourceId := "SRC.OT.TH.EXOD.32.1-14"
      label := "Moses' appeal matters to the narrated outcome"
      originalBasis :=
        "Israel credits the calf with deliverance. Moses invokes the exodus and God's oath after judgment is announced, and wayyinnāḥem reports the withdrawal of that calamity. The sequence gives intercession a role in the outcome."
      formalParameterTag := "intercession.announcedJudgmentWithdrawn"
      isContested := false },
    { readingId := "R.OTTH.EXOD.34.6-7.MERCY"
      sourceId := "SRC.OT.TH.EXOD.34.6-7"
      label := "Mercy predominates while wrongdoing has consequences across generations"
      originalBasis :=
        "The proclamation gives keeping ḥesed a horizon of thousands and visitation a horizon of three and four generations. This reading treats the disparity as an emphasis on mercy and the later harm as the enduring reach of ancestral wrong."
      formalParameterTag := "mercy.enduringConsequences"
      isContested := true },
    { readingId := "R.OTTH.EXOD.34.6-7.VISITATION"
      sourceId := "SRC.OT.TH.EXOD.34.6-7"
      label := "The proclamation includes active intergenerational judgment"
      originalBasis :=
        "The agent of pōqēd is YHWH, and children and grandchildren are named after the language of guilt and clearing. On this reading God actively calls a household to account across generations alongside his declared readiness to forgive."
      formalParameterTag := "judgment.activeGenerationalVisitation"
      isContested := true },
    { readingId := "R.OTTH.LEV.16.1-34.PURGATION"
      sourceId := "SRC.OT.TH.LEV.16.1-34"
      label := "Atonement includes purgation of holy space and cleansing of the people"
      originalBasis :=
        "The annual rite treats the sanctuary, altar and people. In Leviticus 16:30 the purpose of yəkappēr is expressed by ləṭahēr. Leviticus 17:11 places the given blood at the altar, specifying one means within a larger rite."
      formalParameterTag := "atonement.sanctuaryAndPeople"
      isContested := false },
    { readingId := "R.OTTH.LEV.19.33-36.HOLINESS"
      sourceId := "SRC.OT.TH.LEV.19.33-36"
      label := "Holiness reaches the resident foreigner and the merchant's weights"
      originalBasis :=
        "The command to love the resident foreigner appeals to Israel's experience in Egypt. Repeated ṣedeq specifies fair weights and measures. Both practices give concrete obligations under the holiness summons of Leviticus 19:2."
      formalParameterTag := "holiness.residenceAndExchange"
      isContested := false },
    { readingId := "R.OTTH.LEV.25.8-55.RESTORATION"
      sourceId := "SRC.OT.TH.LEV.25.8-55"
      label := "Jubilee prescribes a material reset for debt-bound households"
      originalBasis :=
        "The fiftieth year brings a public proclamation of dərōr, return to the family holding and release from Israelite debt service. Prices scaled to remaining crop years set the terms for redeeming land and service. Loan remission has its own rule in Deuteronomy 15:1-2."
      formalParameterTag := "jubilee.enforceableRestoration"
      isContested := true },
    { readingId := "R.OTTH.LEV.25.8-55.CHARTER"
      sourceId := "SRC.OT.TH.LEV.25.8-55"
      label := "Jubilee states an enduring ideal against permanent loss of family land"
      originalBasis :=
        "Because the land belongs to God, permanent loss of ancestral fields contradicts the stated principle of tenure. The cyclical return can guide reflection on dispossession even where historical evidence for regular nationwide observance is unavailable."
      formalParameterTag := "jubilee.normativeEconomicIdeal"
      isContested := true },
    { readingId := "R.OTTH.LEV.25.8-55.SCOPE"
      sourceId := "SRC.OT.TH.LEV.25.8-55"
      label := "The written law differentiates who receives release"
      originalBasis :=
        "Leviticus 25:39-43 limits service by an impoverished Israelite kinsman, while 25:44-46 permits foreign slaves to be inherited. A universal abolition rule would require an ethical extension beyond those legal classes."
      formalParameterTag := "jubilee.releaseHasDefinedRecipients"
      isContested := false },
    { readingId := "R.OTTH.NUM.6.24-26.BLESSING"
      sourceId := "SRC.OT.TH.NUM.6.24-26"
      label := "The priests invoke benefits that come from YHWH"
      originalBasis :=
        "YHWH is the repeated subject of blessing, guarding and the gift of šālōm. The priests speak these petitions over Israel, giving the priestly speaker and the giver of the benefits distinct roles."
      formalParameterTag := "worship.priestlyInvocation"
      isContested := false },
    { readingId := "R.OTTH.NUM.11.24-29.SHARING"
      sourceId := "SRC.OT.TH.NUM.11.24-29"
      label := "Prophetic gifts can appear outside the gathering of the elders"
      originalBasis :=
        "Moses answers Joshua's objection to Eldad and Medad by wishing that all YHWH's people were prophets. The Spirit's gift to Bezalel for craftsmanship offers a further example of a divine gift with a different public function."
      formalParameterTag := "vocation.giftsBeyondCentralGathering"
      isContested := false },
    { readingId := "R.OTTH.NUM.14.18-19.PARDON"
      sourceId := "SRC.OT.TH.NUM.14.18-19"
      label := "Moses makes a specific request for pardon"
      originalBasis :=
        "Moses repeats the description of abundant ḥesed and then says səlaḥ-nāʾ for this people. His appeal asks for an exercise of mercy in the particular rebellion, alongside Israel's legal recognition of high-handed wrongdoing."
      formalParameterTag := "mercy.petitionForRebelliousCommunity"
      isContested := false },
    { readingId := "R.OTTH.DEUT.4.35-39.KNOWLEDGE"
      sourceId := "SRC.OT.TH.DEUT.4.35-39"
      label := "Public disclosure supports exclusive allegiance without an image"
      originalBasis :=
        "Israel saw no təmūnāh at Horeb, yet it was shown enough lādaʿat that YHWH is God. The speech gives the exodus and divine address evidential force while withholding a visible form to reproduce."
      formalParameterTag := "revelation.knowledgeWithoutCultImage"
      isContested := false },
    { readingId := "R.OTTH.DEUT.5.12-15.REST"
      sourceId := "SRC.OT.TH.DEUT.5.12-15"
      label := "Exodus memory gives servants the same rest as the household head"
      originalBasis :=
        "The purpose clause ends kāmōkā, like you, after naming male and female servants. The addressee's remembered slavery makes another person's opportunity to rest part of keeping the Sabbath."
      formalParameterTag := "labor.restForDependants"
      isContested := false },
    { readingId := "R.OTTH.DEUT.7.6-9.ELECTION"
      sourceId := "SRC.OT.TH.DEUT.7.6-9"
      label := "The ground of election lies in love and fidelity to an oath"
      originalBasis :=
        "The discourse calls Israel a treasured people, dismisses its numbers as a ground of selection and recalls love and the sworn promise. Corporate election here carries covenant obligations for the people receiving it."
      formalParameterTag := "election.loveAndAncestralOath"
      isContested := false },
    { readingId := "R.OTTH.DEUT.10.17-19.IMITATION"
      sourceId := "SRC.OT.TH.DEUT.10.17-19"
      label := "Israel's care for foreigners follows a pattern attributed to God"
      originalBasis :=
        "Divine judgment rejects favoritism and bribes. The verb of love then moves from God feeding and clothing the gēr to Israel's charge to love the gēr. The imperative has a material example in the preceding action."
      formalParameterTag := "justice.imitateDivineCare"
      isContested := false },
    { readingId := "R.OTTH.DEUT.15.1-11.RELEASE"
      sourceId := "SRC.OT.TH.DEUT.15.1-11"
      label := "Release includes a duty to lend while the deadline approaches"
      originalBasis :=
        "The seventh-year šəmiṭṭāh limits a creditor's demand on fellow Israelites. The emphatic open-hand instruction addresses the temptation to refuse new credit as release approaches. Enforcement and continued access to support belong together."
      formalParameterTag := "debt.releaseWithContinuingCredit"
      isContested := false },
    { readingId := "R.OTTH.DEUT.17.14-20.LIMIT"
      sourceId := "SRC.OT.TH.DEUT.17.14-20"
      label := "A written law limits even a legitimate king"
      originalBasis :=
        "The king must keep and read a copy of the instruction under limits on horses, wives and silver. The stated end is that his heart should not rise above his kin. Read with 1 Samuel 8:6-18, these provisions give Israel a standard by which to judge royal taking."
      formalParameterTag := "royalPower.constitutionalLimit"
      isContested := true },
    { readingId := "R.OTTH.DEUT.17.14-20.CONCESSION"
      sourceId := "SRC.OT.TH.DEUT.17.14-20"
      label := "The restrictions contain the risks of a conceded office"
      originalBasis :=
        "The law begins with the people's wish for a king like surrounding nations. Its repeated restrictions can be read as a concession that restrains a dangerous imitation. Samuel's warning supplies the corresponding account of what kingship can cost."
      formalParameterTag := "royalPower.concessionUnderConstraint"
      isContested := true },
    { readingId := "R.OTTH.DEUT.18.15-22.PROPHET"
      sourceId := "SRC.OT.TH.DEUT.18.15-22"
      label := "A prediction can expose a speaker's presumption"
      originalBasis :=
        "A word that fails to occur marks presumptuous speech in Deuteronomy 18:22, releasing hearers from fear. In the account of Samuel's accreditation, none of his words falls to the ground. Fulfillment makes this kind of prophetic speech publicly testable."
      formalParameterTag := "prophecy.failedPredictionDefeatsPresumption"
      isContested := false },
    { readingId := "R.OTTH.DEUT.24.14-22.PROVISION"
      sourceId := "SRC.OT.TH.DEUT.24.14-22"
      label := "Timely wages and gleaning protect poor laborers and vulnerable households"
      originalBasis :=
        "The laborer's wage is owed on the day it is earned. A forgotten sheaf is left to the foreigner, orphan and widow, alongside Leviticus' restriction on gathering gleanings. The obligations bind both employers and landholders."
      formalParameterTag := "labor.promptPayAndGleaning"
      isContested := false },
    { readingId := "R.OTTH.DEUT.29.29.BOUNDARY"
      sourceId := "SRC.OT.TH.DEUT.29.29"
      label := "The hidden and the revealed mark a boundary of human knowledge"
      originalBasis :=
        "The two plural participles allocate hidden things to YHWH and disclosed things to the community. A wider reading treats this division as a limit on human access to divine purposes while keeping revealed duties available for action."
      formalParameterTag := "knowledge.divinePurposesPartlyHidden"
      isContested := true },
    { readingId := "R.OTTH.DEUT.29.29.COVENANT"
      sourceId := "SRC.OT.TH.DEUT.29.29"
      label := "The boundary concerns responsibility for disclosed covenant duties"
      originalBasis :=
        "The verse closes with doing the words of this instruction. The surrounding warnings about concealed disloyalty and the household transmission of stipulations in Deuteronomy 6:20 support a narrower account of community responsibility. A general explanation of divine hiddenness would be a further inference."
      formalParameterTag := "knowledge.disclosedCovenantDuties"
      isContested := true },
    { readingId := "R.OTTH.DEUT.30.11-20.ALTERNATIVES"
      sourceId := "SRC.OT.TH.DEUT.30.11-20"
      label := "The appeal presupposes a genuine alternative for Israel"
      originalBasis :=
        "Deuteronomy 30:15-20 places life and death before the hearer and directs a choice under public witness. One reading takes the accessible command and the two stated outcomes to imply a genuine capacity to choose either path."
      formalParameterTag := "agency.alternativePossibilities"
      isContested := true },
    { readingId := "R.OTTH.DEUT.30.11-20.COMPATIBILITY"
      sourceId := "SRC.OT.TH.DEUT.30.11-20"
      label := "An effective summons can coexist with divine determination"
      originalBasis :=
        "Deuteronomy 30:6 promises divine circumcision of Israel's heart, while 30:19 addresses the hearer with reasons and consequences. Another reading holds that the command itself functions as a means by which God brings about a willing response, though reading this as full causal determination adds a premise beyond the passage."
      formalParameterTag := "agency.determinedResponseThroughReasons"
      isContested := true },
    { readingId := "R.OTTH.DEUT.32.4-39.JUSTICE"
      sourceId := "SRC.OT.TH.DEUT.32.4-39"
      label := "The Rock's work is assessed as just"
      originalBasis :=
        "Deuteronomy 32:4 predicates completeness of God's work and describes all his ways as mišpāṭ. That evaluation supplies the song's own frame for the accusation of rival worship in 32:21 and the later speech about judgment."
      formalParameterTag := "judgment.rockActsJustly"
      isContested := false },
    { readingId := "R.OTTH.DEUT.32.4-39.SOVEREIGNTY"
      sourceId := "SRC.OT.TH.DEUT.32.4-39"
      label := "Wounding and healing belong to the same divine speaker"
      originalBasis :=
        "Deuteronomy 32:39 pairs killing and giving life with wounding and healing. After the polemic against a non-god in 32:21, the first-person verbs assert sole power over Israel's fate. The poem leaves the causal history of particular injuries open."
      formalParameterTag := "sovereignty.lifeDeathAndHealing"
      isContested := false },
    { readingId := "R.OTTH.JOSH.24.14-15.SERVICE"
      sourceId := "SRC.OT.TH.JOSH.24.14-15"
      label := "Choice at Shechem takes the form of service"
      originalBasis :=
        "The object of baḥărū is whom Israel will serve, and Joshua answers with a first plural verb for his house. The scene presents a public commitment to a lord, expressed in household practice."
      formalParameterTag := "covenant.chosenService"
      isContested := false },
    { readingId := "R.OTTH.JUDG.21.25.KING"
      sourceId := "SRC.OT.TH.JUDG.21.25"
      label := "The closing refrain invites a royal remedy for anarchy"
      originalBasis :=
        "The juxtaposition of no king with conduct judged by each person's own eyes follows the disaster in Benjamin. One reading hears a retrospective case for a ruler capable of coordinating justice among the tribes."
      formalParameterTag := "government.kingAsProposedRemedy"
      isContested := true },
    { readingId := "R.OTTH.JUDG.21.25.RIGHT"
      sourceId := "SRC.OT.TH.JUDG.21.25"
      label := "The immediate diagnosis is the private standard of right"
      originalBasis :=
        "The refrain specifies what each person finds right in his own eyes. Read from the earlier failure to pass on knowledge of YHWH in Judges 2:6-10, it identifies lost accountability while leaving the performance of any future king open."
      formalParameterTag := "government.commonMoralAccountability"
      isContested := true },
    { readingId := "R.OTTH.RUTH.1.16-17.KINSHIP"
      sourceId := "SRC.OT.TH.RUTH.1.16-17"
      label := "Ruth's oath forms kinship across a boundary of origin"
      originalBasis :=
        "Ruth identifies Naomi's people and God as her own, goes where Naomi goes and commits her burial to the same place. Her vow extends loyalty to a widowed relative across both migration and death."
      formalParameterTag := "kinship.chosenCrossPeopleLoyalty"
      isContested := false },
    { readingId := "R.OTTH.1SAM.8.6-18.LIMIT"
      sourceId := "SRC.OT.TH.1SAM.8.6-18"
      label := "Samuel's inventory exposes royal extraction to public judgment"
      originalBasis :=
        "The repeated yiqqāḥ names what the king will take, from sons to productive property. Read with Deuteronomy 17:14-20, the warning identifies acts by which a community can recognize a ruler who exceeds those limits."
      formalParameterTag := "royalPower.constitutionalLimit"
      isContested := true },
    { readingId := "R.OTTH.1SAM.8.6-18.REJECTION"
      sourceId := "SRC.OT.TH.1SAM.8.6-18"
      label := "The request itself can displace divine kingship"
      originalBasis :=
        "In 1 Samuel 8:7 YHWH interprets the request as rejection of his reign. On this reading the list of exactions exposes the theological cost of seeking security in a king like other nations. Saul's subsequent military success leaves that objection in force."
      formalParameterTag := "royalPower.displacementOfDivineRule"
      isContested := true },
    { readingId := "R.OTTH.1SAM.16.7.DISCERNMENT"
      sourceId := "SRC.OT.TH.1SAM.16.7"
      label := "Prophetic selection corrects a judgment made from appearance"
      originalBasis :=
        "Samuel is told that a human sees with reference to the eyes and YHWH with reference to the heart. Saul's confessed fear of the people illustrates a motive unavailable from stature alone. The divine prerogative places a limit on human inference about leaders."
      formalParameterTag := "discernment.outwardEvidenceHasLimits"
      isContested := false },
    { readingId := "R.OTTH.2SAM.7.8-16.DYNASTY"
      sourceId := "SRC.OT.TH.2SAM.7.8-16"
      label := "The dynastic promise includes correction of the heir"
      originalBasis :=
        "The father-son formula accompanies a provision for chastisement, and the house is promised endurance. Jehu's oracle names a fourth generation, showing how a different royal promise can set an explicit generational horizon."
      formalParameterTag := "covenant.dynastyUnderDiscipline"
      isContested := false },
    { readingId := "R.OTTH.2SAM.12.1-14.ACCOUNTABILITY"
      sourceId := "SRC.OT.TH.2SAM.12.1-14"
      label := "A ruler's abuse warrants independent prophetic confrontation"
      originalBasis :=
        "YHWH sends Nathan to David. The ewe-lamb parable elicits the king's verdict before Nathan applies it to the taking of Uriah's wife and Uriah's killing. This supports a norm of accountability in which the ruler cannot control the accusation against himself."
      formalParameterTag := "authority.independentConfrontation"
      isContested := true },
    { readingId := "R.OTTH.2SAM.12.1-14.COMMISSION"
      sourceId := "SRC.OT.TH.2SAM.12.1-14"
      label := "The episode authorizes this prophet's rebuke through a particular commission"
      originalBasis :=
        "Nathan speaks because YHWH sends him and entrusts an oracle to him. The narrative directly shows this prophet confronting a wrongdoing king independently. Extending the episode to a permanent civic office goes beyond the text itself."
      formalParameterTag := "authority.specificPropheticCommission"
      isContested := true },
    { readingId := "R.OTTH.1KGS.8.27-30.TEMPLE"
      sourceId := "SRC.OT.TH.1KGS.8.27-30"
      label := "A local sanctuary can direct prayer to a God beyond containment"
      originalBasis :=
        "Solomon asks how the house could contain the one whom even the heavens cannot contain. He then asks God to hear petitions directed toward this place and to pardon. The temple locates the supplicant's practice while God hears from heaven."
      formalParameterTag := "presence.templeAsPlaceOfPrayer"
      isContested := false },
    { readingId := "R.OTTH.1KGS.19.11-13.PRESENCE"
      sourceId := "SRC.OT.TH.1KGS.19.11-13"
      label := "The mode of encounter cannot be fixed by the last theophany"
      originalBasis :=
        "The thunder at Sinai gives a comparison for the wind, earthquake and fire at Horeb. Elijah covers his face after qōl dəmāmāh daqqāh and then hears an address. The narrative allows a disclosure whose force does not depend on spectacle."
      formalParameterTag := "revelation.quietTheophany"
      isContested := false },
    { readingId := "R.OTTH.NEH.5.1-13.RESTITUTION"
      sourceId := "SRC.OT.TH.NEH.5.1-13"
      label := "The debt crisis calls for specific and publicly witnessed restitution"
      originalBasis :=
        "The outcry over land, loans and children in service leads to a demand to restore named assets. An oath before priests and the assembly's assent make compliance answerable to the community. The release law in Deuteronomy 15:12 supplies a comparison for kin in service."
      formalParameterTag := "debt.publicRestitution"
      isContested := false } ]

theorem otTorahHistorySources_valid : sourceIdsValid otTorahHistorySources = true := by decide

theorem otTorahHistoryReadings_valid :
    readingsValid otTorahHistorySources otTorahHistoryReadings = true := by decide

theorem otTorahHistorySources_count : 42 ≤ otTorahHistorySources.length := by decide

end DDF.Sources
