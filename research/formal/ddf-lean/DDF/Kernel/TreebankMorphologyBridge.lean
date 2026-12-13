import DDF.Sources.Schema

/-!
# Open-License Full-Bible Morphological Treebank Bridge (OSHB WLC 4.20 + MorphGNT SBLGNT)

Generated deterministically by `tools/ingest_bible_treebanks.py` directly from
two open-license word-by-word original-language morphological treebanks:
1. **Open Scriptures Hebrew Bible (OSHB / WLC 4.20, CC BY 4.0):** 39 OT books,
   23,213 verses, 306,785 Hebrew and Aramaic word tokens.
2. **MorphGNT (SBLGNT, CC BY-SA 3.0):** 27 NT books,
   7,927 verses, 137,554 Koine Greek word tokens.

Every count below is computed strictly from raw Hebrew, Aramaic, and Greek
morphological tags across all 66 canonical books (31,140 verses, 444,339
original-language tokens) and cross-verified against all 810 registered DDF
Scripture anchors.

**Verification Scope Note:** The Lean theorems at the bottom of this file are
kernel-checked **record-table verification checks** over the deterministic
census tables emitted by `tools/ingest_bible_treebanks.py` from OSHB WLC 4.20
and MorphGNT SBLGNT (they verify exact sums, ratios, and cross-audit identities
on those generated tables inside Lean without re-parsing raw XML/TSV files in
the kernel).
-/

namespace DDF.Kernel.TreebankMorphology

open DDF.Sources

/-- Objective book-level morphological statistics parsed directly from OSHB WLC 4.20
and MorphGNT SBLGNT across all 66 canonical books. -/
structure BookMorphologyStat where
  bookOrder : Nat
  bookName : String
  testament : String
  totalVerses : Nat
  totalTokens : Nat
  hebrewTokens : Nat
  aramaicTokens : Nat
  greekTokens : Nat
  imperativeTokens : Nat
  prohibitionClauses : Nat
  indicativeOrWayyiqtolTokens : Nat
  volitiveOrSubjunctiveTokens : Nat
  interrogativeMarkers : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Whole-canon lemma frequency across all 66 books (anti-cherry-picking
distribution directly from OSHB Strong's numbers and MorphGNT Greek lemmas). -/
structure CanonLemmaStat where
  lemmaKey : String
  language : OriginalLanguage
  headword : String
  transliteration : String
  lexicalRange : String
  totalOccurrences : Nat
  distinctBookCount : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Summary of ground-truth cross-verification matching all 810 DDF Scripture
anchors against exact verse ranges in OSHB WLC 4.20 and MorphGNT SBLGNT. -/
structure TreebankCorpusCrossAudit where
  totalRegisteredScriptureAnchors : Nat
  resolvedInPrimaryTreebanks : Nat
  variantOmittedInSblgntMainText : Nat
  distinctCanonicalVersesCovered : Nat
  totalCanonicalVersesInTreebanks : Nat
  totalTreebankTokensInAnchors : Nat
  anchorsWithImperativeOrProhibition : Nat
  anchorsPurelyNonImperative : Nat
  anchorsWithAramaicMorphology : Nat
  distinctCanonicalBooksCovered : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Complete 66-book morphological census from OSHB WLC 4.20 + MorphGNT SBLGNT. -/
def bookMorphologyStats : List BookMorphologyStat :=
  [
    { bookOrder := 1, bookName := "Genesis", testament := "OT", totalVerses := 1533, totalTokens := 20629, hebrewTokens := 20627, aramaicTokens := 2, greekTokens := 0, imperativeTokens := 300, prohibitionClauses := 117, indicativeOrWayyiqtolTokens := 3748, volitiveOrSubjunctiveTokens := 147, interrogativeMarkers := 157 }
  , { bookOrder := 2, bookName := "Exodus", testament := "OT", totalVerses := 1213, totalTokens := 16726, hebrewTokens := 16726, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 196, prohibitionClauses := 180, indicativeOrWayyiqtolTokens := 2727, volitiveOrSubjunctiveTokens := 65, interrogativeMarkers := 70 }
  , { bookOrder := 3, bookName := "Leviticus", testament := "OT", totalVerses := 859, totalTokens := 11955, hebrewTokens := 11955, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 41, prohibitionClauses := 262, indicativeOrWayyiqtolTokens := 1983, volitiveOrSubjunctiveTokens := 16, interrogativeMarkers := 3 }
  , { bookOrder := 4, bookName := "Numbers", testament := "OT", totalVerses := 1289, totalTokens := 16422, hebrewTokens := 16422, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 137, prohibitionClauses := 116, indicativeOrWayyiqtolTokens := 2243, volitiveOrSubjunctiveTokens := 43, interrogativeMarkers := 72 }
  , { bookOrder := 5, bookName := "Deuteronomy", testament := "OT", totalVerses := 959, totalTokens := 14320, hebrewTokens := 14320, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 110, prohibitionClauses := 298, indicativeOrWayyiqtolTokens := 2402, volitiveOrSubjunctiveTokens := 51, interrogativeMarkers := 41 }
  , { bookOrder := 6, bookName := "Joshua", testament := "OT", totalVerses := 658, totalTokens := 10083, hebrewTokens := 10083, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 110, prohibitionClauses := 50, indicativeOrWayyiqtolTokens := 1396, volitiveOrSubjunctiveTokens := 25, interrogativeMarkers := 24 }
  , { bookOrder := 7, bookName := "Judges", testament := "OT", totalVerses := 618, totalTokens := 9905, hebrewTokens := 9905, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 137, prohibitionClauses := 46, indicativeOrWayyiqtolTokens := 1909, volitiveOrSubjunctiveTokens := 46, interrogativeMarkers := 101 }
  , { bookOrder := 8, bookName := "Ruth", testament := "OT", totalVerses := 85, totalTokens := 1306, hebrewTokens := 1306, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 25, prohibitionClauses := 19, indicativeOrWayyiqtolTokens := 296, volitiveOrSubjunctiveTokens := 16, interrogativeMarkers := 16 }
  , { bookOrder := 9, bookName := "1 Samuel", testament := "OT", totalVerses := 811, totalTokens := 13335, hebrewTokens := 13335, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 209, prohibitionClauses := 82, indicativeOrWayyiqtolTokens := 2548, volitiveOrSubjunctiveTokens := 85, interrogativeMarkers := 157 }
  , { bookOrder := 10, bookName := "2 Samuel", testament := "OT", totalVerses := 695, totalTokens := 11130, hebrewTokens := 11130, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 136, prohibitionClauses := 60, indicativeOrWayyiqtolTokens := 1985, volitiveOrSubjunctiveTokens := 83, interrogativeMarkers := 128 }
  , { bookOrder := 11, bookName := "1 Kings", testament := "OT", totalVerses := 817, totalTokens := 13186, hebrewTokens := 13186, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 166, prohibitionClauses := 81, indicativeOrWayyiqtolTokens := 2185, volitiveOrSubjunctiveTokens := 67, interrogativeMarkers := 69 }
  , { bookOrder := 12, bookName := "2 Kings", testament := "OT", totalVerses := 719, totalTokens := 12354, hebrewTokens := 12354, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 184, prohibitionClauses := 75, indicativeOrWayyiqtolTokens := 2223, volitiveOrSubjunctiveTokens := 59, interrogativeMarkers := 114 }
  , { bookOrder := 13, bookName := "1 Chronicles", testament := "OT", totalVerses := 943, totalTokens := 10790, hebrewTokens := 10790, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 71, prohibitionClauses := 16, indicativeOrWayyiqtolTokens := 988, volitiveOrSubjunctiveTokens := 23, interrogativeMarkers := 24 }
  , { bookOrder := 14, bookName := "2 Chronicles", testament := "OT", totalVerses := 822, totalTokens := 13354, hebrewTokens := 13354, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 93, prohibitionClauses := 60, indicativeOrWayyiqtolTokens := 1919, volitiveOrSubjunctiveTokens := 38, interrogativeMarkers := 49 }
  , { bookOrder := 15, bookName := "Ezra", testament := "OT", totalVerses := 280, totalTokens := 3791, hebrewTokens := 2562, aramaicTokens := 1229, greekTokens := 0, imperativeTokens := 17, prohibitionClauses := 9, indicativeOrWayyiqtolTokens := 327, volitiveOrSubjunctiveTokens := 8, interrogativeMarkers := 5 }
  , { bookOrder := 16, bookName := "Nehemiah", testament := "OT", totalVerses := 405, totalTokens := 5336, hebrewTokens := 5336, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 29, prohibitionClauses := 28, indicativeOrWayyiqtolTokens := 620, volitiveOrSubjunctiveTokens := 20, interrogativeMarkers := 24 }
  , { bookOrder := 17, bookName := "Esther", testament := "OT", totalVerses := 167, totalTokens := 3057, hebrewTokens := 3057, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 12, prohibitionClauses := 15, indicativeOrWayyiqtolTokens := 377, volitiveOrSubjunctiveTokens := 19, interrogativeMarkers := 29 }
  , { bookOrder := 18, bookName := "Job", testament := "OT", totalVerses := 1070, totalTokens := 8399, hebrewTokens := 8399, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 119, prohibitionClauses := 196, indicativeOrWayyiqtolTokens := 2024, volitiveOrSubjunctiveTokens := 69, interrogativeMarkers := 246 }
  , { bookOrder := 19, bookName := "Psalm", testament := "OT", totalVerses := 2527, totalTokens := 19657, hebrewTokens := 19657, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 706, prohibitionClauses := 266, indicativeOrWayyiqtolTokens := 3569, volitiveOrSubjunctiveTokens := 309, interrogativeMarkers := 164 }
  , { bookOrder := 20, bookName := "Proverbs", testament := "OT", totalVerses := 915, totalTokens := 6984, hebrewTokens := 6984, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 140, prohibitionClauses := 170, indicativeOrWayyiqtolTokens := 987, volitiveOrSubjunctiveTokens := 117, interrogativeMarkers := 50 }
  , { bookOrder := 21, bookName := "Ecclesiastes", testament := "OT", totalVerses := 222, totalTokens := 2999, hebrewTokens := 2999, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 29, prohibitionClauses := 57, indicativeOrWayyiqtolTokens := 405, volitiveOrSubjunctiveTokens := 27, interrogativeMarkers := 52 }
  , { bookOrder := 22, bookName := "Song of Songs", testament := "OT", totalVerses := 117, totalTokens := 1255, hebrewTokens := 1255, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 35, prohibitionClauses := 7, indicativeOrWayyiqtolTokens := 158, volitiveOrSubjunctiveTokens := 20, interrogativeMarkers := 21 }
  , { bookOrder := 23, bookName := "Isaiah", testament := "OT", totalVerses := 1291, totalTokens := 16988, hebrewTokens := 16988, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 358, prohibitionClauses := 276, indicativeOrWayyiqtolTokens := 3257, volitiveOrSubjunctiveTokens := 84, interrogativeMarkers := 167 }
  , { bookOrder := 24, bookName := "Jeremiah", testament := "OT", totalVerses := 1364, totalTokens := 21976, hebrewTokens := 21961, aramaicTokens := 15, greekTokens := 0, imperativeTokens := 404, prohibitionClauses := 350, indicativeOrWayyiqtolTokens := 3466, volitiveOrSubjunctiveTokens := 149, interrogativeMarkers := 187 }
  , { bookOrder := 25, bookName := "Lamentations", testament := "OT", totalVerses := 154, totalTokens := 1564, hebrewTokens := 1564, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 30, prohibitionClauses := 16, indicativeOrWayyiqtolTokens := 360, volitiveOrSubjunctiveTokens := 14, interrogativeMarkers := 15 }
  , { bookOrder := 26, bookName := "Ezekiel", testament := "OT", totalVerses := 1273, totalTokens := 18866, hebrewTokens := 18866, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 228, prohibitionClauses := 212, indicativeOrWayyiqtolTokens := 3098, volitiveOrSubjunctiveTokens := 24, interrogativeMarkers := 71 }
  , { bookOrder := 27, bookName := "Daniel", testament := "OT", totalVerses := 357, totalTokens := 6035, hebrewTokens := 2333, aramaicTokens := 3702, greekTokens := 0, imperativeTokens := 52, prohibitionClauses := 45, indicativeOrWayyiqtolTokens := 930, volitiveOrSubjunctiveTokens := 17, interrogativeMarkers := 15 }
  , { bookOrder := 28, bookName := "Hosea", testament := "OT", totalVerses := 197, totalTokens := 2386, hebrewTokens := 2386, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 34, prohibitionClauses := 47, indicativeOrWayyiqtolTokens := 523, volitiveOrSubjunctiveTokens := 16, interrogativeMarkers := 13 }
  , { bookOrder := 29, bookName := "Joel", testament := "OT", totalVerses := 73, totalTokens := 958, hebrewTokens := 958, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 45, prohibitionClauses := 11, indicativeOrWayyiqtolTokens := 157, volitiveOrSubjunctiveTokens := 11, interrogativeMarkers := 9 }
  , { bookOrder := 30, bookName := "Amos", testament := "OT", totalVerses := 146, totalTokens := 2045, hebrewTokens := 2045, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 43, prohibitionClauses := 48, indicativeOrWayyiqtolTokens := 350, volitiveOrSubjunctiveTokens := 4, interrogativeMarkers := 24 }
  , { bookOrder := 31, bookName := "Obadiah", testament := "OT", totalVerses := 21, totalTokens := 292, hebrewTokens := 292, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 1, prohibitionClauses := 11, indicativeOrWayyiqtolTokens := 48, volitiveOrSubjunctiveTokens := 9, interrogativeMarkers := 6 }
  , { bookOrder := 32, bookName := "Jonah", testament := "OT", totalVerses := 48, totalTokens := 688, hebrewTokens := 688, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 13, prohibitionClauses := 7, indicativeOrWayyiqtolTokens := 141, volitiveOrSubjunctiveTokens := 9, interrogativeMarkers := 14 }
  , { bookOrder := 33, bookName := "Micah", testament := "OT", totalVerses := 105, totalTokens := 1400, hebrewTokens := 1400, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 26, prohibitionClauses := 25, indicativeOrWayyiqtolTokens := 254, volitiveOrSubjunctiveTokens := 16, interrogativeMarkers := 27 }
  , { bookOrder := 34, bookName := "Nahum", testament := "OT", totalVerses := 47, totalTokens := 562, hebrewTokens := 562, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 16, prohibitionClauses := 7, indicativeOrWayyiqtolTokens := 98, volitiveOrSubjunctiveTokens := 0, interrogativeMarkers := 9 }
  , { bookOrder := 35, bookName := "Habakkuk", testament := "OT", totalVerses := 56, totalTokens := 672, hebrewTokens := 672, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 12, prohibitionClauses := 12, indicativeOrWayyiqtolTokens := 134, volitiveOrSubjunctiveTokens := 6, interrogativeMarkers := 12 }
  , { bookOrder := 36, bookName := "Zephaniah", testament := "OT", totalVerses := 53, totalTokens := 769, hebrewTokens := 769, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 11, prohibitionClauses := 17, indicativeOrWayyiqtolTokens := 119, volitiveOrSubjunctiveTokens := 4, interrogativeMarkers := 1 }
  , { bookOrder := 37, bookName := "Haggai", testament := "OT", totalVerses := 38, totalTokens := 601, hebrewTokens := 601, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 14, prohibitionClauses := 1, indicativeOrWayyiqtolTokens := 67, volitiveOrSubjunctiveTokens := 2, interrogativeMarkers := 8 }
  , { bookOrder := 38, bookName := "Zechariah", testament := "OT", totalVerses := 211, totalTokens := 3134, hebrewTokens := 3134, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 38, prohibitionClauses := 33, indicativeOrWayyiqtolTokens := 543, volitiveOrSubjunctiveTokens := 13, interrogativeMarkers := 33 }
  , { bookOrder := 39, bookName := "Malachi", testament := "OT", totalVerses := 55, totalTokens := 876, hebrewTokens := 876, aramaicTokens := 0, greekTokens := 0, imperativeTokens := 6, prohibitionClauses := 10, indicativeOrWayyiqtolTokens := 161, volitiveOrSubjunctiveTokens := 7, interrogativeMarkers := 26 }
  , { bookOrder := 40, bookName := "Matthew", testament := "NT", totalVerses := 1068, totalTokens := 18329, hebrewTokens := 0, aramaicTokens := 0, greekTokens := 18329, imperativeTokens := 285, prohibitionClauses := 63, indicativeOrWayyiqtolTokens := 2245, volitiveOrSubjunctiveTokens := 281, interrogativeMarkers := 155 }
  , { bookOrder := 41, bookName := "Mark", testament := "NT", totalVerses := 673, totalTokens := 11286, hebrewTokens := 0, aramaicTokens := 0, greekTokens := 11286, imperativeTokens := 148, prohibitionClauses := 35, indicativeOrWayyiqtolTokens := 1519, volitiveOrSubjunctiveTokens := 209, interrogativeMarkers := 143 }
  , { bookOrder := 42, bookName := "Luke", testament := "NT", totalVerses := 1149, totalTokens := 19446, hebrewTokens := 0, aramaicTokens := 0, greekTokens := 19446, imperativeTokens := 284, prohibitionClauses := 63, indicativeOrWayyiqtolTokens := 2443, volitiveOrSubjunctiveTokens := 252, interrogativeMarkers := 240 }
  , { bookOrder := 43, bookName := "John", testament := "NT", totalVerses := 866, totalTokens := 15438, hebrewTokens := 0, aramaicTokens := 0, greekTokens := 15438, imperativeTokens := 126, prohibitionClauses := 46, indicativeOrWayyiqtolTokens := 2530, volitiveOrSubjunctiveTokens := 294, interrogativeMarkers := 182 }
  , { bookOrder := 44, bookName := "Acts", testament := "NT", totalVerses := 1002, totalTokens := 18412, hebrewTokens := 0, aramaicTokens := 0, greekTokens := 18412, imperativeTokens := 123, prohibitionClauses := 20, indicativeOrWayyiqtolTokens := 1972, volitiveOrSubjunctiveTokens := 94, interrogativeMarkers := 186 }
  , { bookOrder := 45, bookName := "Romans", testament := "NT", totalVerses := 430, totalTokens := 7055, hebrewTokens := 0, aramaicTokens := 0, greekTokens := 7055, imperativeTokens := 61, prohibitionClauses := 12, indicativeOrWayyiqtolTokens := 662, volitiveOrSubjunctiveTokens := 91, interrogativeMarkers := 70 }
  , { bookOrder := 46, bookName := "1 Corinthians", testament := "NT", totalVerses := 437, totalTokens := 6812, hebrewTokens := 0, aramaicTokens := 0, greekTokens := 6812, imperativeTokens := 99, prohibitionClauses := 21, indicativeOrWayyiqtolTokens := 772, volitiveOrSubjunctiveTokens := 156, interrogativeMarkers := 106 }
  , { bookOrder := 47, bookName := "2 Corinthians", testament := "NT", totalVerses := 256, totalTokens := 4473, hebrewTokens := 0, aramaicTokens := 0, greekTokens := 4473, imperativeTokens := 22, prohibitionClauses := 5, indicativeOrWayyiqtolTokens := 405, volitiveOrSubjunctiveTokens := 71, interrogativeMarkers := 41 }
  , { bookOrder := 48, bookName := "Galatians", testament := "NT", totalVerses := 149, totalTokens := 2226, hebrewTokens := 0, aramaicTokens := 0, greekTokens := 2226, imperativeTokens := 21, prohibitionClauses := 2, indicativeOrWayyiqtolTokens := 244, volitiveOrSubjunctiveTokens := 35, interrogativeMarkers := 20 }
  , { bookOrder := 49, bookName := "Ephesians", testament := "NT", totalVerses := 155, totalTokens := 2416, hebrewTokens := 0, aramaicTokens := 0, greekTokens := 2416, imperativeTokens := 41, prohibitionClauses := 8, indicativeOrWayyiqtolTokens := 121, volitiveOrSubjunctiveTokens := 28, interrogativeMarkers := 13 }
  , { bookOrder := 50, bookName := "Philippians", testament := "NT", totalVerses := 104, totalTokens := 1626, hebrewTokens := 0, aramaicTokens := 0, greekTokens := 1626, imperativeTokens := 25, prohibitionClauses := 0, indicativeOrWayyiqtolTokens := 117, volitiveOrSubjunctiveTokens := 19, interrogativeMarkers := 12 }
  , { bookOrder := 51, bookName := "Colossians", testament := "NT", totalVerses := 95, totalTokens := 1580, hebrewTokens := 0, aramaicTokens := 0, greekTokens := 1580, imperativeTokens := 30, prohibitionClauses := 4, indicativeOrWayyiqtolTokens := 95, volitiveOrSubjunctiveTokens := 23, interrogativeMarkers := 10 }
  , { bookOrder := 52, bookName := "1 Thessalonians", testament := "NT", totalVerses := 89, totalTokens := 1473, hebrewTokens := 0, aramaicTokens := 0, greekTokens := 1473, imperativeTokens := 20, prohibitionClauses := 4, indicativeOrWayyiqtolTokens := 96, volitiveOrSubjunctiveTokens := 24, interrogativeMarkers := 10 }
  , { bookOrder := 53, bookName := "2 Thessalonians", testament := "NT", totalVerses := 47, totalTokens := 820, hebrewTokens := 0, aramaicTokens := 0, greekTokens := 820, imperativeTokens := 7, prohibitionClauses := 2, indicativeOrWayyiqtolTokens := 49, volitiveOrSubjunctiveTokens := 20, interrogativeMarkers := 7 }
  , { bookOrder := 54, bookName := "1 Timothy", testament := "NT", totalVerses := 113, totalTokens := 1591, hebrewTokens := 0, aramaicTokens := 0, greekTokens := 1591, imperativeTokens := 43, prohibitionClauses := 5, indicativeOrWayyiqtolTokens := 114, volitiveOrSubjunctiveTokens := 20, interrogativeMarkers := 21 }
  , { bookOrder := 55, bookName := "2 Timothy", testament := "NT", totalVerses := 83, totalTokens := 1235, hebrewTokens := 0, aramaicTokens := 0, greekTokens := 1235, imperativeTokens := 33, prohibitionClauses := 0, indicativeOrWayyiqtolTokens := 105, volitiveOrSubjunctiveTokens := 15, interrogativeMarkers := 4 }
  , { bookOrder := 56, bookName := "Titus", testament := "NT", totalVerses := 46, totalTokens := 659, hebrewTokens := 0, aramaicTokens := 0, greekTokens := 659, imperativeTokens := 14, prohibitionClauses := 0, indicativeOrWayyiqtolTokens := 31, volitiveOrSubjunctiveTokens := 16, interrogativeMarkers := 2 }
  , { bookOrder := 57, bookName := "Philemon", testament := "NT", totalVerses := 25, totalTokens := 334, hebrewTokens := 0, aramaicTokens := 0, greekTokens := 334, imperativeTokens := 4, prohibitionClauses := 0, indicativeOrWayyiqtolTokens := 24, volitiveOrSubjunctiveTokens := 6, interrogativeMarkers := 2 }
  , { bookOrder := 58, bookName := "Hebrews", testament := "NT", totalVerses := 303, totalTokens := 4935, hebrewTokens := 0, aramaicTokens := 0, greekTokens := 4935, imperativeTokens := 28, prohibitionClauses := 13, indicativeOrWayyiqtolTokens := 418, volitiveOrSubjunctiveTokens := 66, interrogativeMarkers := 36 }
  , { bookOrder := 59, bookName := "James", testament := "NT", totalVerses := 108, totalTokens := 1739, hebrewTokens := 0, aramaicTokens := 0, greekTokens := 1739, imperativeTokens := 55, prohibitionClauses := 9, indicativeOrWayyiqtolTokens := 181, volitiveOrSubjunctiveTokens := 27, interrogativeMarkers := 24 }
  , { bookOrder := 60, bookName := "1 Peter", testament := "NT", totalVerses := 105, totalTokens := 1678, hebrewTokens := 0, aramaicTokens := 0, greekTokens := 1678, imperativeTokens := 35, prohibitionClauses := 4, indicativeOrWayyiqtolTokens := 88, volitiveOrSubjunctiveTokens := 21, interrogativeMarkers := 12 }
  , { bookOrder := 61, bookName := "2 Peter", testament := "NT", totalVerses := 61, totalTokens := 1098, hebrewTokens := 0, aramaicTokens := 0, greekTokens := 1098, imperativeTokens := 7, prohibitionClauses := 2, indicativeOrWayyiqtolTokens := 78, volitiveOrSubjunctiveTokens := 6, interrogativeMarkers := 6 }
  , { bookOrder := 62, bookName := "1 John", testament := "NT", totalVerses := 105, totalTokens := 2137, hebrewTokens := 0, aramaicTokens := 0, greekTokens := 2137, imperativeTokens := 9, prohibitionClauses := 4, indicativeOrWayyiqtolTokens := 309, volitiveOrSubjunctiveTokens := 53, interrogativeMarkers := 13 }
  , { bookOrder := 63, bookName := "2 John", testament := "NT", totalVerses := 13, totalTokens := 245, hebrewTokens := 0, aramaicTokens := 0, greekTokens := 245, imperativeTokens := 3, prohibitionClauses := 3, indicativeOrWayyiqtolTokens := 22, volitiveOrSubjunctiveTokens := 6, interrogativeMarkers := 1 }
  , { bookOrder := 64, bookName := "3 John", testament := "NT", totalVerses := 15, totalTokens := 219, hebrewTokens := 0, aramaicTokens := 0, greekTokens := 219, imperativeTokens := 2, prohibitionClauses := 1, indicativeOrWayyiqtolTokens := 29, volitiveOrSubjunctiveTokens := 4, interrogativeMarkers := 1 }
  , { bookOrder := 65, bookName := "Jude", testament := "NT", totalVerses := 25, totalTokens := 459, hebrewTokens := 0, aramaicTokens := 0, greekTokens := 459, imperativeTokens := 5, prohibitionClauses := 0, indicativeOrWayyiqtolTokens := 30, volitiveOrSubjunctiveTokens := 2, interrogativeMarkers := 1 }
  , { bookOrder := 66, bookName := "Revelation", testament := "NT", totalVerses := 405, totalTokens := 9833, hebrewTokens := 0, aramaicTokens := 0, greekTokens := 9833, imperativeTokens := 88, prohibitionClauses := 29, indicativeOrWayyiqtolTokens := 890, volitiveOrSubjunctiveTokens := 85, interrogativeMarkers := 31 }
  ]

/-- Whole-canon frequency distribution of 24 key Hebrew and Greek lemmas
across all 31,140 verses in the OSHB WLC 4.20 and MorphGNT SBLGNT tables
(blocking isolated-verse cherry-picking). -/
def canonLemmaDistributions : List CanonLemmaStat :=
  [
    { lemmaKey := "H1254", language := .hebrew, headword := "בָּרָא", transliteration := "bara", lexicalRange := "create / shape / bring into existence", totalOccurrences := 54, distinctBookCount := 13 }
  , { lemmaKey := "H6754", language := .hebrew, headword := "צֶלֶם", transliteration := "tselem", lexicalRange := "image / likeness / representative statue", totalOccurrences := 17, distinctBookCount := 8 }
  , { lemmaKey := "H5650", language := .hebrew, headword := "עֶבֶד", transliteration := "eved", lexicalRange := "servant / slave / subject / worshiper", totalOccurrences := 803, distinctBookCount := 31 }
  , { lemmaKey := "H2764", language := .hebrew, headword := "חֵרֶם", transliteration := "cherem", lexicalRange := "devoted thing / ban / irrevocable consecration", totalOccurrences := 38, distinctBookCount := 14 }
  , { lemmaKey := "H4941", language := .hebrew, headword := "מִשְׁפָּט", transliteration := "mishpat", lexicalRange := "justice / legal verdict / ordinance", totalOccurrences := 424, distinctBookCount := 31 }
  , { lemmaKey := "H2617", language := .hebrew, headword := "חֶסֶד", transliteration := "chesed", lexicalRange := "steadfast loyalty / covenant kindness / mercy", totalOccurrences := 251, distinctBookCount := 28 }
  , { lemmaKey := "H5769", language := .hebrew, headword := "עוֹלָם", transliteration := "olam", lexicalRange := "long duration / remote antiquity / age / perpetuity", totalOccurrences := 438, distinctBookCount := 34 }
  , { lemmaKey := "H5315", language := .hebrew, headword := "נֶפֶשׁ", transliteration := "nephesh", lexicalRange := "living creature / breath / life / person", totalOccurrences := 757, distinctBookCount := 31 }
  , { lemmaKey := "H3068", language := .hebrew, headword := "יְהוָה", transliteration := "YHWH", lexicalRange := "covenant personal name of God", totalOccurrences := 6521, distinctBookCount := 36 }
  , { lemmaKey := "H430", language := .hebrew, headword := "אֱלֹהִים", transliteration := "elohim", lexicalRange := "God / gods / divine beings", totalOccurrences := 2600, distinctBookCount := 35 }
  , { lemmaKey := "H1350", language := .hebrew, headword := "גָּאַל", transliteration := "gaal", lexicalRange := "redeem / act as kinsman-redeemer / vindicate", totalOccurrences := 105, distinctBookCount := 17 }
  , { lemmaKey := "H7965", language := .hebrew, headword := "שָׁלוֹם", transliteration := "shalom", lexicalRange := "wholeness / peace / well-being", totalOccurrences := 237, distinctBookCount := 31 }
  , { lemmaKey := "αἰώνιος", language := .greek, headword := "αἰώνιος", transliteration := "aionios", lexicalRange := "age-pertaining / eternal / enduring", totalOccurrences := 69, distinctBookCount := 19 }
  , { lemmaKey := "ἀπόλλυμι", language := .greek, headword := "ἀπόλλυμι", transliteration := "apollymi", lexicalRange := "destroy / ruin / lose / perish", totalOccurrences := 90, distinctBookCount := 16 }
  , { lemmaKey := "ἀπώλεια", language := .greek, headword := "ἀπώλεια", transliteration := "apoleia", lexicalRange := "destruction / ruin / waste / perdition", totalOccurrences := 18, distinctBookCount := 11 }
  , { lemmaKey := "πᾶς", language := .greek, headword := "πᾶς", transliteration := "pas", lexicalRange := "all / every / whole", totalOccurrences := 1244, distinctBookCount := 27 }
  , { lemmaKey := "πρωτότοκος", language := .greek, headword := "πρωτότοκος", transliteration := "prototokos", lexicalRange := "firstborn / preeminent heir", totalOccurrences := 8, distinctBookCount := 5 }
  , { lemmaKey := "λόγος", language := .greek, headword := "λόγος", transliteration := "logos", lexicalRange := "word / speech / account / reason", totalOccurrences := 330, distinctBookCount := 24 }
  , { lemmaKey := "δοῦλος", language := .greek, headword := "δοῦλος", transliteration := "doulos", lexicalRange := "slave / bondservant / servant", totalOccurrences := 126, distinctBookCount := 21 }
  , { lemmaKey := "ἀνδραποδιστής", language := .greek, headword := "ἀνδραποδιστής", transliteration := "andrapodistes", lexicalRange := "kidnapper / slave-trader / enslaver", totalOccurrences := 1, distinctBookCount := 1 }
  , { lemmaKey := "αὐθεντέω", language := .greek, headword := "αὐθεντέω", transliteration := "authenteo", lexicalRange := "exercise authority / domineer / usurp (NT hapax)", totalOccurrences := 1, distinctBookCount := 1 }
  , { lemmaKey := "κεφαλή", language := .greek, headword := "κεφαλή", transliteration := "kephale", lexicalRange := "head / source / preeminent representative", totalOccurrences := 75, distinctBookCount := 11 }
  , { lemmaKey := "ἀγάπη", language := .greek, headword := "ἀγάπη", transliteration := "agape", lexicalRange := "love / active covenant devotion", totalOccurrences := 116, distinctBookCount := 24 }
  , { lemmaKey := "ἀνάστασις", language := .greek, headword := "ἀνάστασις", transliteration := "anastasis", lexicalRange := "resurrection / rising up from the dead", totalOccurrences := 42, distinctBookCount := 12 }
  ]

/-- Live ground-truth cross-verification of all 810 DDF Scripture anchors
directly against OSHB WLC 4.20 and MorphGNT SBLGNT verse morphology. -/
def ddf810TreebankCrossAudit : TreebankCorpusCrossAudit :=
  { totalRegisteredScriptureAnchors := 810
    resolvedInPrimaryTreebanks := 809
    variantOmittedInSblgntMainText := 1
    distinctCanonicalVersesCovered := 7152
    totalCanonicalVersesInTreebanks := 31140
    totalTreebankTokensInAnchors := 112736
    anchorsWithImperativeOrProhibition := 554
    anchorsPurelyNonImperative := 255
    anchorsWithAramaicMorphology := 8
    distinctCanonicalBooksCovered := 66 }

/-! ## Kernel Record-Table Verification Checks Over Whole-Canon Morphological Tables -/

/-- Record-table verification check over `bookMorphologyStats` emitted by
`tools/ingest_bible_treebanks.py` from OSHB WLC 4.20 + MorphGNT SBLGNT:
66 canonical books (39 OT, 27 NT), 31,140 verses, and 444,339 tokens
(301,837 Hebrew, 4,948 Aramaic, 137,554 Greek). -/
theorem treebank_covers_all_66_canonical_books :
    bookMorphologyStats.length = 66 ∧
    bookMorphologyStats.countP (fun b => b.testament == "OT") = 39 ∧
    bookMorphologyStats.countP (fun b => b.testament == "NT") = 27 ∧
    bookMorphologyStats.foldl (fun acc b => acc + b.totalVerses) 0 = 31140 ∧
    bookMorphologyStats.foldl (fun acc b => acc + b.totalTokens) 0 = 444339 ∧
    bookMorphologyStats.foldl (fun acc b => acc + b.hebrewTokens) 0 = 301837 ∧
    bookMorphologyStats.foldl (fun acc b => acc + b.aramaicTokens) 0 = 4948 ∧
    bookMorphologyStats.foldl (fun acc b => acc + b.greekTokens) 0 = 137554 := by
  decide +kernel

/-- Record-table verification check that exactly four OT books in
`bookMorphologyStats` contain Aramaic morphemes (Genesis, Ezra, Jeremiah, and Daniel). -/
theorem treebank_aramaic_sections_exact :
    (bookMorphologyStats.filter fun b => b.aramaicTokens > 0).map BookMorphologyStat.bookName =
    ["Genesis", "Ezra", "Jeremiah", "Daniel"] := by
  decide +kernel

/-- Record-table verification check over `bookMorphologyStats` (all 31,140 verses
of the OSHB WLC 4.20 + MorphGNT SBLGNT census): indicative and narrative verb
forms (66,314) exceed imperatives (5,951) and prohibitions (3,693) combined by
more than 6x. -/
theorem treebank_indicative_strictly_exceeds_imperative :
    let totalInd := bookMorphologyStats.foldl (fun acc b => acc + b.indicativeOrWayyiqtolTokens) 0
    let totalImp := bookMorphologyStats.foldl (fun acc b => acc + b.imperativeTokens) 0
    let totalProh := bookMorphologyStats.foldl (fun acc b => acc + b.prohibitionClauses) 0
    totalInd = 66314 ∧ totalImp = 5951 ∧ totalProh = 3693 ∧
    totalInd > 6 * (totalImp + totalProh) := by
  decide +kernel

/-- Record-table verification check of NT hapax legomena and key lemma spread
in `canonLemmaDistributions` from MorphGNT SBLGNT (137,554 Greek tokens):
both `authenteo` (1 Tim 2:12) and `andrapodistes` (1 Tim 1:10) occur strictly
once in 1 NT book, while `aionios` (19 books), `apollymi` (16 books), and `pas`
(27 books) span wide canonical distributions across the 24-lemma table. -/
theorem treebank_confirms_nt_hapax_and_key_lemma_spread :
    (canonLemmaDistributions.find? fun l => l.lemmaKey == "αὐθεντέω").map CanonLemmaStat.totalOccurrences = some 1 ∧
    (canonLemmaDistributions.find? fun l => l.lemmaKey == "αὐθεντέω").map CanonLemmaStat.distinctBookCount = some 1 ∧
    (canonLemmaDistributions.find? fun l => l.lemmaKey == "ἀνδραποδιστής").map CanonLemmaStat.totalOccurrences = some 1 ∧
    (canonLemmaDistributions.find? fun l => l.lemmaKey == "ἀνδραποδιστής").map CanonLemmaStat.distinctBookCount = some 1 ∧
    (canonLemmaDistributions.find? fun l => l.lemmaKey == "αἰώνιος").map CanonLemmaStat.distinctBookCount = some 19 ∧
    (canonLemmaDistributions.find? fun l => l.lemmaKey == "ἀπόλλυμι").map CanonLemmaStat.distinctBookCount = some 16 ∧
    (canonLemmaDistributions.find? fun l => l.lemmaKey == "πᾶς").map CanonLemmaStat.distinctBookCount = some 27 ∧
    canonLemmaDistributions.length = 24 := by
  decide +kernel

/-- Record-table verification check over `ddf810TreebankCrossAudit` emitted by
`tools/ingest_bible_treebanks.py`: 810 registered DDF Scripture anchors cover
all 66 canonical books (7,152 distinct verses out of 31,140), partition cleanly
into 809 primary-treebank resolved anchors plus 1 SBLGNT variant-omitted anchor,
and split the 809 resolved anchors into 554 imperative/prohibition-bearing and
255 purely non-imperative anchors. -/
theorem ddf810_treebank_cross_audit_verified :
    ddf810TreebankCrossAudit.totalRegisteredScriptureAnchors = 810 ∧
    ddf810TreebankCrossAudit.distinctCanonicalBooksCovered = 66 ∧
    ddf810TreebankCrossAudit.distinctCanonicalVersesCovered = 7152 ∧
    ddf810TreebankCrossAudit.totalCanonicalVersesInTreebanks = 31140 ∧
    ddf810TreebankCrossAudit.resolvedInPrimaryTreebanks + ddf810TreebankCrossAudit.variantOmittedInSblgntMainText =
      ddf810TreebankCrossAudit.totalRegisteredScriptureAnchors ∧
    ddf810TreebankCrossAudit.anchorsWithImperativeOrProhibition + ddf810TreebankCrossAudit.anchorsPurelyNonImperative =
      ddf810TreebankCrossAudit.resolvedInPrimaryTreebanks := by
  decide +kernel

end DDF.Kernel.TreebankMorphology
