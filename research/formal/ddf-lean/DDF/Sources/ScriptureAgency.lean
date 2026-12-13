import DDF.Sources.Schema

namespace DDF.Sources

/-- Chapter 5 primary loci. Interpretive bridges are registered separately. -/
def scriptureAgency : List SourceRecord :=
  [
    { id := "SRC.SE8.AG.EXOD.7"
      title := "Exodus 7:1-14, 22"
      payload := .scripture
        { testament := "Old Testament"
          bookName := "Exodus"
          passage := "Exodus 7:1-14, 22"
          language := .hebrew
          originalText := "וַאֲנִי אַקְשֶׁה אֶת לֵב פַּרְעֹה"
          transliteration := "waʾănî ʾaqšeh ʾet lēb parʿōh"
          genre := "Narrative"
          addresseeScope := "Moses, Pharaoh and Israel"
          keyTerms := [{ headword := "קשה", transliteration := "qšh", morphology := "Hiphil imperfect 1cs", glossRange := ["make hard"] }]
          witnesses := [{ editionOrManuscript := "MT, MACULA Hebrew", variantNote := "The prediction in 7:3 precedes the heart as subject in 7:13 and 22.", stability := "Selected wording only. No inference of unanimity." }] } },
    { id := "SRC.SE8.AG.EXOD.8"
      title := "Exodus 8:15, 19, 32"
      payload := .scripture
        { testament := "Old Testament"
          bookName := "Exodus"
          passage := "Exodus 8:15, 19, 32"
          language := .hebrew
          originalText := "וְהַכְבֵּד אֶת לִבּוֹ"
          transliteration := "wəhakbēd ʾet libbô"
          genre := "Narrative"
          addresseeScope := "Moses, Pharaoh and Israel"
          keyTerms := [{ headword := "כבד", transliteration := "kbd", morphology := "Hiphil infinitive absolute in finite sequence", glossRange := ["make heavy"] }]
          witnesses := [{ editionOrManuscript := "MT, MACULA Hebrew", variantNote := "English 15, 19 and 32 correspond to MT 11, 15 and 28. Greek ἐβαρύνθη makes the heart the passive subject at the first locus.", stability := "Selected wording only. No inference of unanimity." }] } },
    { id := "SRC.SE8.AG.EXOD.9"
      title := "Exodus 9:7, 34-35"
      payload := .scripture
        { testament := "Old Testament"
          bookName := "Exodus"
          passage := "Exodus 9:7, 34-35"
          language := .hebrew
          originalText := "וַיַּכְבֵּד לִבּוֹ הוּא וַעֲבָדָיו"
          transliteration := "wayyakbēd libbô hûʾ waʿăbādāw"
          genre := "Narrative"
          addresseeScope := "Moses, Pharaoh and Israel"
          keyTerms := [{ headword := "כבד", transliteration := "kbd", morphology := "Hiphil wayyiqtol 3ms", glossRange := ["make heavy"] }]
          witnesses := [{ editionOrManuscript := "MT, MACULA Hebrew", variantNote := "Pharaoh and his servants occur in 9:34. Compare the Qal descriptions at 7 and 35.", stability := "Selected wording only. No inference of unanimity." }] } },
    { id := "SRC.SE8.AG.EXOD.10"
      title := "Exodus 10:1-27"
      payload := .scripture
        { testament := "Old Testament"
          bookName := "Exodus"
          passage := "Exodus 10:1-27"
          language := .hebrew
          originalText := "אֲנִי הִכְבַּדְתִּי אֶת לִבּוֹ"
          transliteration := "ʾănî hikbadtî ʾet libbô"
          genre := "Narrative"
          addresseeScope := "Moses, Pharaoh and Israel"
          keyTerms := [{ headword := "כבד", transliteration := "kbd", morphology := "Hiphil perfect 1cs", glossRange := ["make heavy"] }]
          witnesses := [{ editionOrManuscript := "MT, MACULA Hebrew", variantNote := "Direct speech in 10:1 and narrated actions in 20 and 27 distinguish speaker and narrator.", stability := "Selected wording only. No inference of unanimity." }] } },
    { id := "SRC.SE8.AG.EXOD.11"
      title := "Exodus 11:10"
      payload := .scripture
        { testament := "Old Testament"
          bookName := "Exodus"
          passage := "Exodus 11:10"
          language := .hebrew
          originalText := "וַיְחַזֵּק יְהוָה אֶת לֵב פַּרְעֹה"
          transliteration := "wayḥazzēq YHWH ʾet lēb parʿōh"
          genre := "Narrative"
          addresseeScope := "Moses, Pharaoh and Israel"
          keyTerms := [{ headword := "חזק", transliteration := "ḥzq", morphology := "Piel wayyiqtol 3ms", glossRange := ["strengthen", "make firm"] }]
          witnesses := [{ editionOrManuscript := "MT, MACULA Hebrew", variantNote := "The summary supplies the divine subject.", stability := "Selected wording only. No inference of unanimity." }] } },
    { id := "SRC.SE8.AG.EXOD.14"
      title := "Exodus 14:4, 8, 17"
      payload := .scripture
        { testament := "Old Testament"
          bookName := "Exodus"
          passage := "Exodus 14:4, 8, 17"
          language := .hebrew
          originalText := "וְאִכָּבְדָה בְּפַרְעֹה"
          transliteration := "wəʾikkābədâ bəparʿōh"
          genre := "Narrative"
          addresseeScope := "Moses, Pharaoh and Israel"
          keyTerms := [{ headword := "כבד", transliteration := "kbd", morphology := "Niphal cohortative 1cs", glossRange := ["gain glory", "be honored"] }]
          witnesses := [{ editionOrManuscript := "MT, MACULA Hebrew", variantNote := "Compare the Piel of חזק. In 17 the affected group expands to Egypt.", stability := "Selected wording only. No inference of unanimity." }] } },
    { id := "SRC.SE8.AG.EZEK.18"
      title := "Ezekiel 18:30-32"
      payload := .scripture
        { testament := "Old Testament"
          bookName := "Ezekiel"
          passage := "Ezekiel 18:30-32"
          language := .hebrew
          originalText := "וַעֲשׂוּ לָכֶם לֵב חָדָשׁ"
          transliteration := "waʿăśû lākem lēb ḥādāš"
          genre := "Prophetic address"
          addresseeScope := "House of Israel"
          keyTerms := [{ headword := "עשה", transliteration := "ʿśh", morphology := "Qal imperative 2mp", glossRange := ["make", "do"] }]
          witnesses := [{ editionOrManuscript := "MT, MACULA Hebrew", variantNote := "The plural address in verse 31 complements the first person promise in 36:26.", stability := "Selected wording only. No inference of unanimity." }] } },
    { id := "SRC.SE8.AG.JOSH.24"
      title := "Joshua 24:16-19"
      payload := .scripture
        { testament := "Old Testament"
          bookName := "Joshua"
          passage := "Joshua 24:16-19"
          language := .hebrew
          originalText := "לֹא תוּכְלוּ לַעֲבֹד אֶת יְהוָה"
          transliteration := "lōʾ tûkəlû laʿăbōd ʾet YHWH"
          genre := "Narrative"
          addresseeScope := "Israel at Shechem"
          keyTerms := [{ headword := "יכל", transliteration := "ykl", morphology := "Qal imperfect 2mp with negation", glossRange := ["be able"] }]
          witnesses := [{ editionOrManuscript := "MT, MACULA Hebrew", variantNote := "Joshua challenges the reply to his choice address.", stability := "Selected wording only. No inference of unanimity." }] } },
    { id := "SRC.SE8.AG.LUKE.24"
      title := "Luke 24:44-45"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Luke"
          passage := "Luke 24:44-45"
          language := .greek
          originalText := "τότε διήνοιξεν αὐτῶν τὸν νοῦν"
          transliteration := "tote diēnoixen autōn ton noun"
          genre := "Narrative"
          addresseeScope := "Disciples in Jerusalem"
          keyTerms := [{ headword := "διανοίγω", transliteration := "dianoigō", morphology := "aorist active indicative 3sg", glossRange := ["open", "explain"] }]
          witnesses := [{ editionOrManuscript := "SBLGNT, MACULA Greek comparison", variantNote := "The object is mind. Compare the different objects in 24:31 and 32.", stability := "Selected wording only. No inference of unanimity." }] } },
    { id := "SRC.SE8.AG.ROM.6"
      title := "Romans 6:15-22"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Romans"
          passage := "Romans 6:15-22"
          language := .greek
          originalText := "ᾧ παριστάνετε ἑαυτοὺς δούλους"
          transliteration := "hō paristanete heautous doulous"
          genre := "Epistle"
          addresseeScope := "Assembly at Rome"
          keyTerms := [{ headword := "παρίστημι", transliteration := "paristēmi", morphology := "present active indicative 2pl", glossRange := ["present", "place at disposal"] }]
          witnesses := [{ editionOrManuscript := "SBLGNT, MACULA Greek comparison", variantNote := "Verse 16 frames service as a question to the Roman audience.", stability := "Selected wording only. No inference of unanimity." }] } },
    { id := "SRC.SE8.AG.ROM.11"
      title := "Romans 11:23-24"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Romans"
          passage := "Romans 11:23-24"
          language := .greek
          originalText := "δυνατὸς γάρ ἐστιν ὁ θεὸς πάλιν ἐγκεντρίσαι αὐτούς"
          transliteration := "dynatos gar estin ho theos palin enkentrisai autous"
          genre := "Epistle"
          addresseeScope := "Assembly at Rome"
          keyTerms := [{ headword := "ἐγκεντρίζω", transliteration := "enkentrizō", morphology := "aorist active infinitive", glossRange := ["graft in"] }]
          witnesses := [{ editionOrManuscript := "SBLGNT, MACULA Greek comparison", variantNote := "Capability follows the conditional. The existing 11:25-36 record continues the argument.", stability := "Selected wording only. No inference of unanimity." }] } },
    { id := "SRC.SE8.AG.1COR.15"
      title := "1 Corinthians 15:9-11"
      payload := .scripture
        { testament := "New Testament"
          bookName := "1 Corinthians"
          passage := "1 Corinthians 15:9-11"
          language := .greek
          originalText := "περισσότερον αὐτῶν πάντων ἐκοπίασα"
          transliteration := "perissoteron autōn pantōn ekopiasa"
          genre := "Epistle"
          addresseeScope := "Church at Corinth"
          keyTerms := [{ headword := "κοπιάω", transliteration := "kopiaō", morphology := "aorist active indicative 1sg", glossRange := ["labor", "toil"] }]
          witnesses := [{ editionOrManuscript := "SBLGNT, MACULA Greek comparison", variantNote := "Verse 10 retains the first person and corrects credit to grace with me.", stability := "Selected wording only. No inference of unanimity." }] } },
    { id := "SRC.SE8.AG.2TIM.2"
      title := "2 Timothy 2:20-21"
      payload := .scripture
        { testament := "New Testament"
          bookName := "2 Timothy"
          passage := "2 Timothy 2:20-21"
          language := .greek
          originalText := "ἐὰν οὖν τις ἐκκαθάρῃ ἑαυτόν"
          transliteration := "ean oun tis ekkatharē heauton"
          genre := "Epistle"
          addresseeScope := "Timothy"
          keyTerms := [{ headword := "ἐκκαθαίρω", transliteration := "ekkathairō", morphology := "aorist active subjunctive 3sg", glossRange := ["cleanse thoroughly"] }]
          witnesses := [{ editionOrManuscript := "SBLGNT, MACULA Greek comparison", variantNote := "The conditional introduces the honorable vessel. The materials occur in the preceding inventory.", stability := "Selected wording only. No inference of unanimity." }] } },
    { id := "SRC.SE8.AG.PHIL.2"
      title := "Philippians 2:25-30"
      payload := .scripture
        { testament := "New Testament"
          bookName := "Philippians"
          passage := "Philippians 2:25-30"
          language := .greek
          originalText := "μέχρι θανάτου ἤγγισεν"
          transliteration := "mechri thanatou ēngisen"
          genre := "Epistle"
          addresseeScope := "Church at Philippi"
          keyTerms := [{ headword := "ἐγγίζω", transliteration := "engizō", morphology := "aorist active indicative 3sg", glossRange := ["draw near"] }]
          witnesses := [{ editionOrManuscript := "SBLGNT, MACULA Greek comparison", variantNote := "The narrator commends Epaphroditus for service at risk to his life.", stability := "Selected wording only. No inference of unanimity." }] } }
  ]

end DDF.Sources
