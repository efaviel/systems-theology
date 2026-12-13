import DDF.Kernel.TreebankMorphologyBridge

/-!
# Open-License Septuagint (Rahlfs 1935 LXX) + MT / Qumran / NT Morphology Bridge

Generated deterministically by `tools/ingest_lxx_qumran.py` directly from
three open-license original-language morphological corpora:
1. **CenterBLC/LXX (Rahlfs 1935 Septuagint in Text-Fabric format, MIT License,
   Zenodo DOI 10.5281/zenodo.5807147; derived from Rahlfs 1935 via CATSS UPenn
   and Eliran Wong):** 57 book records, 623693 Greek word tokens
   (22960 verses and 479737 Greek tokens across the 39 protocanonical
   OT primary stream, plus 19 additional deuterocanonical and parallel-recension
   book records totaling 126840 tokens, Psalm 151 totaling 116 tokens,
   and Rahlfs parallel B columns in Joshua and Judges totaling 17000 tokens).
2. **Open Scriptures Hebrew Bible (OSHB / WLC 4.20, CC BY 4.0):** 39 OT books,
   23213 verses, 306785 Hebrew and Aramaic word tokens.
3. **MorphGNT (SBLGNT, CC BY-SA 3.0):** 27 NT books, 7,927 verses, 137,554
   Koine Greek word tokens.

Zero theological commentary enters these metrics: every count, Greek excerpt,
and shared-lemma overlap below is computed mechanically from the raw Hebrew,
Aramaic, and Greek morphological tables.

**Verification Scope Note:** The Lean theorems at the bottom of this file are
kernel-checked **record-table verification checks** over the deterministic
cross-canonical tables emitted by `tools/ingest_lxx_qumran.py` (they verify
exact sums, token conservation, book-name parity with `TreebankMorphologyBridge`,
structural MT/LXX length divergences, cross-canonical lemma anchoring, and
mechanically extracted divergence attestations inside Lean without re-parsing
raw Text-Fabric, XML, or TSV files in the kernel).
-/

namespace DDF.Kernel.LxxQumranMorphology

open DDF.Kernel.TreebankMorphology

/-- Per-book alignment comparing OSHB Masoretic Text (MT) and Rahlfs 1935
Septuagint (LXX) across all 39 protocanonical Old Testament books. -/
structure LxxBookAlignmentStats where
  bookOrder : Nat
  bookName : String
  lxxBookCode : String
  mtVerses : Nat
  mtTokens : Nat
  lxxVerses : Nat
  lxxSubverseUnits : Nat
  lxxTokens : Nat
  verseDiff : Int
  tokenDiff : Int
  lxxToMtTokenPerMille : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Full-corpus transparency summary reconciling the 39 protocanonical OT
primary stream with all 57 book records and 623,693 tokens in CenterBLC Rahlfs 1935. -/
structure LxxCorpusCoverageSummary where
  protocanonicalBookCount : Nat
  additionalDeuterocanonicalAndDoubletBookCount : Nat
  totalRahlfsBookNodes : Nat
  protocanonicalMtVerses : Nat
  protocanonicalMtTokens : Nat
  protocanonicalLxxVerses : Nat
  protocanonicalLxxSubverseUnits : Nat
  protocanonicalLxxTokens : Nat
  additionalBookTokens : Nat
  psalm151Tokens : Nat
  joshuaJudgesParallelBColumnTokens : Nat
  totalRahlfsDatasetTokens : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Cross-canonical Greek lemma alignment bridging Rahlfs 1935 LXX Old Testament
occurrences and MorphGNT SBLGNT New Testament occurrences. -/
structure LxxNtLemmaBridge where
  lemmaGreek : String
  transliteration : String
  semanticDomain : String
  lxxProto39Count : Nat
  lxxProto39DistinctBooks : Nat
  lxxTotalCorpusCount : Nat
  ntMorphGntCount : Nat
  ntDistinctBooks : Nat
  topLxxProto39Book : String
  topLxxProto39BookCount : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Mechanically extracted verse-level attestation of a major MT, LXX, Qumran,
and NT witness-tradition divergence or quotation anchor. -/
structure MechanicallyVerifiedDivergence where
  divergenceId : String
  mtRef : String
  lxxRef : String
  ntRef? : Option String
  mtTokenCount : Nat
  lxxTokenCount : Nat
  ntTokenCount : Nat
  mtKeyExcerpt : String
  lxxAttestedGreekExcerpt : String
  lxxKeyLemmas : List String
  ntAttestedGreekExcerpt? : Option String
  ntKeyLemmas : List String
  sharedLxxNtLemmas : List String
  sharedLxxNtLemmaCount : Nat
  qumranOrManuscriptWitnessNote : String
  deriving DecidableEq, Repr, Inhabited

private def hasNoDups : List String → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && hasNoDups xs

/-- Audited Koine Greek cross-corpus lemma normalization table reconciling
CenterBLC-LXX (Rahlfs 1935) and MorphGNT (SBLGNT) lemmatization conventions:
oblique personal pronouns map to nominative singular citation forms (`ἐγώ`, `σύ`),
orthographic variants (`Δαβίδ` to `Δαυίδ`, `σώζω` to `σῴζω`, `ἀνασώζω` to `ἀνασῴζω`)
align to MorphGNT/BDAG citation forms, suppletive aorist and future stems
(`ἔπω`, `ἐρέω`) merge into `λέγω`, and crasis (`κἀγώ`) decomposes into `["καί", "ἐγώ"]`. -/
def koineLemmaNormalizationRules : List (String × List String) :=
  [
    ("μου", ["ἐγώ"])
  , ("μοι", ["ἐγώ"])
  , ("μέ", ["ἐγώ"])
  , ("με", ["ἐγώ"])
  , ("ἐμοῦ", ["ἐγώ"])
  , ("ἐμοί", ["ἐγώ"])
  , ("ἐμέ", ["ἐγώ"])
  , ("ἡμῶν", ["ἐγώ"])
  , ("ἡμῖν", ["ἐγώ"])
  , ("ἡμᾶς", ["ἐγώ"])
  , ("ἡμεῖς", ["ἐγώ"])
  , ("σοῦ", ["σύ"])
  , ("σοί", ["σύ"])
  , ("σέ", ["σύ"])
  , ("σου", ["σύ"])
  , ("σοι", ["σύ"])
  , ("σε", ["σύ"])
  , ("ὑμῶν", ["σύ"])
  , ("ὑμῖν", ["σύ"])
  , ("ὑμᾶς", ["σύ"])
  , ("ὑμεῖς", ["σύ"])
  , ("Δαβίδ", ["Δαυίδ"])
  , ("ἔπω", ["λέγω"])
  , ("ἐρέω", ["λέγω"])
  , ("σώζω", ["σῴζω"])
  , ("ἀνασώζω", ["ἀνασῴζω"])
  , ("κἀγώ", ["καί", "ἐγώ"])
  ]

/-- Normalize a raw NFC Koine Greek lemma string under `koineLemmaNormalizationRules`,
returning the canonical list of one or more target lemmas (two for crasis `κἀγώ`). -/
def normalizeKoineLemma (rawLemma : String) : List String :=
  match koineLemmaNormalizationRules.find? (fun p => p.1 == rawLemma) with
  | some (_, targets) => targets
  | none => [rawLemma]

private def dedupStrings : List String → List String
  | [] => []
  | x :: xs => if xs.contains x then dedupStrings xs else x :: dedupStrings xs

/-- Compute the exact normalized shared-lemma intersection directly from the
stored LXX and NT lemma lists under `normalizeKoineLemma`. -/
def normalizedSharedLemmas (lxxLemmas ntLemmas : List String) : List String :=
  let normLxx := dedupStrings (lxxLemmas.flatMap normalizeKoineLemma)
  let normNt := dedupStrings (ntLemmas.flatMap normalizeKoineLemma)
  normLxx.filter (fun l => normNt.contains l)

private def hasNonSpaceByte (s : String) : Bool :=
  s.toByteArray.data.toList.any (fun b => b != 32 && b != 9 && b != 10 && b != 13)

private def splitBytesRev (cur : List UInt8) : List UInt8 → List (List UInt8)
  | [] => [cur]
  | b :: bs => if b == 32 then cur :: splitBytesRev [] bs else splitBytesRev (b :: cur) bs

private def scanWords (p1 p2 p3 p4 p5 : List UInt8)
    (b1 b2 b3 b4 b5 : Bool) : List (List UInt8) → Bool
  | [] => b1 && !b2 && b3 && b4 && b5
  | w :: ws =>
    scanWords p1 p2 p3 p4 p5
      (b1 || w == p1) (b2 || w == p2) (b3 || w == p3) (b4 || w == p4) (b5 || w == p5) ws

/-- Single-pass UTF-8 word-boundary check over a space-delimited Greek excerpt:
verifies that `want1`, `want3`, `want4`, `want5` occur as exact tokens while `forbid2` does not. -/
def checkExcerpt5 (excerpt want1 forbid2 want3 want4 want5 : String) : Bool :=
  scanWords
    want1.toByteArray.data.toList.reverse
    forbid2.toByteArray.data.toList.reverse
    want3.toByteArray.data.toList.reverse
    want4.toByteArray.data.toList.reverse
    want5.toByteArray.data.toList.reverse
    false false false false false
    (splitBytesRev [] excerpt.toByteArray.data.toList)

/-- Audited passage-specific CenterBLC-LXX POS erratum overrides:
`(lxxRef, surfaceToken, rawCenterBlcLemma, correctedLemma)`.
In LXX Isa 7:14 (`ἐν γαστρὶ ἕξει`), `ἕξει` is 3rd-person singular future active
indicative of the verb `ἔχω` ('will have / conceive in the womb'), not the noun `ἕξις`. -/
def lxxSurfaceLemmaOverrides : List (String × String × String × String) :=
  [
    ("LXX Isa 7:14", "ἕξει", "ἕξις", "ἔχω")
  ]

/-- Complete 39-book protocanonical OT alignment table comparing OSHB WLC 4.20
against Rahlfs 1935 LXX (splitting 2Esdr 1-10 for Ezra and 2Esdr 11-23 for
Nehemiah, using Ps 1-150 for Psalm, OG Daniel for Daniel, and primary column A
for parallel A/B sections in Joshua and Judges). -/
def lxx39BookAlignments : List LxxBookAlignmentStats :=
  [
    { bookOrder := 1, bookName := "Genesis", lxxBookCode := "Gen", mtVerses := 1533, mtTokens := 20629, lxxVerses := 1531, lxxSubverseUnits := 1531, lxxTokens := 32566, verseDiff := -2, tokenDiff := 11937, lxxToMtTokenPerMille := 1578 }
  , { bookOrder := 2, bookName := "Exodus", lxxBookCode := "Exod", mtVerses := 1213, mtTokens := 16726, lxxVerses := 1163, lxxSubverseUnits := 1163, lxxTokens := 24816, verseDiff := -50, tokenDiff := 8090, lxxToMtTokenPerMille := 1483 }
  , { bookOrder := 3, bookName := "Leviticus", lxxBookCode := "Lev", mtVerses := 859, mtTokens := 11955, lxxVerses := 859, lxxSubverseUnits := 859, lxxTokens := 19082, verseDiff := 0, tokenDiff := 7127, lxxToMtTokenPerMille := 1596 }
  , { bookOrder := 4, bookName := "Numbers", lxxBookCode := "Num", mtVerses := 1289, mtTokens := 16422, lxxVerses := 1287, lxxSubverseUnits := 1287, lxxTokens := 25059, verseDiff := -2, tokenDiff := 8637, lxxToMtTokenPerMille := 1525 }
  , { bookOrder := 5, bookName := "Deuteronomy", lxxBookCode := "Deut", mtVerses := 959, mtTokens := 14320, lxxVerses := 959, lxxSubverseUnits := 959, lxxTokens := 22990, verseDiff := 0, tokenDiff := 8670, lxxToMtTokenPerMille := 1605 }
  , { bookOrder := 6, bookName := "Joshua", lxxBookCode := "Josh (primary A)", mtVerses := 658, mtTokens := 10083, lxxVerses := 643, lxxSubverseUnits := 643, lxxTokens := 14896, verseDiff := -15, tokenDiff := 4813, lxxToMtTokenPerMille := 1477 }
  , { bookOrder := 7, bookName := "Judges", lxxBookCode := "Judg (primary A)", mtVerses := 618, mtTokens := 9905, lxxVerses := 618, lxxSubverseUnits := 618, lxxTokens := 15591, verseDiff := 0, tokenDiff := 5686, lxxToMtTokenPerMille := 1574 }
  , { bookOrder := 8, bookName := "Ruth", lxxBookCode := "Ruth", mtVerses := 85, mtTokens := 1306, lxxVerses := 85, lxxSubverseUnits := 85, lxxTokens := 2072, verseDiff := 0, tokenDiff := 766, lxxToMtTokenPerMille := 1586 }
  , { bookOrder := 9, bookName := "1 Samuel", lxxBookCode := "1Sam (1 Kgdms)", mtVerses := 811, mtTokens := 13335, lxxVerses := 772, lxxSubverseUnits := 772, lxxTokens := 20131, verseDiff := -39, tokenDiff := 6796, lxxToMtTokenPerMille := 1509 }
  , { bookOrder := 10, bookName := "2 Samuel", lxxBookCode := "2Sam (2 Kgdms)", mtVerses := 695, mtTokens := 11130, lxxVerses := 695, lxxSubverseUnits := 695, lxxTokens := 17927, verseDiff := 0, tokenDiff := 6797, lxxToMtTokenPerMille := 1610 }
  , { bookOrder := 11, bookName := "1 Kings", lxxBookCode := "1Kgs (3 Kgdms)", mtVerses := 817, mtTokens := 13186, lxxVerses := 756, lxxSubverseUnits := 777, lxxTokens := 20803, verseDiff := -61, tokenDiff := 7617, lxxToMtTokenPerMille := 1577 }
  , { bookOrder := 12, bookName := "2 Kings", lxxBookCode := "2Kgs (4 Kgdms)", mtVerses := 719, mtTokens := 12354, lxxVerses := 719, lxxSubverseUnits := 719, lxxTokens := 18853, verseDiff := 0, tokenDiff := 6499, lxxToMtTokenPerMille := 1526 }
  , { bookOrder := 13, bookName := "1 Chronicles", lxxBookCode := "1Chr (1 Par)", mtVerses := 943, mtTokens := 10790, lxxVerses := 930, lxxSubverseUnits := 930, lxxTokens := 16244, verseDiff := -13, tokenDiff := 5454, lxxToMtTokenPerMille := 1505 }
  , { bookOrder := 14, bookName := "2 Chronicles", lxxBookCode := "2Chr (2 Par)", mtVerses := 822, mtTokens := 13354, lxxVerses := 821, lxxSubverseUnits := 821, lxxTokens := 21353, verseDiff := -1, tokenDiff := 7999, lxxToMtTokenPerMille := 1598 }
  , { bookOrder := 15, bookName := "Ezra", lxxBookCode := "2Esdr 1-10", mtVerses := 280, mtTokens := 3791, lxxVerses := 280, lxxSubverseUnits := 280, lxxTokens := 5586, verseDiff := 0, tokenDiff := 1795, lxxToMtTokenPerMille := 1473 }
  , { bookOrder := 16, bookName := "Nehemiah", lxxBookCode := "2Esdr 11-23", mtVerses := 405, mtTokens := 5336, lxxVerses := 392, lxxSubverseUnits := 392, lxxTokens := 7676, verseDiff := -13, tokenDiff := 2340, lxxToMtTokenPerMille := 1438 }
  , { bookOrder := 17, bookName := "Esther", lxxBookCode := "Esth", mtVerses := 167, mtTokens := 3057, lxxVerses := 164, lxxSubverseUnits := 189, lxxTokens := 5843, verseDiff := -3, tokenDiff := 2786, lxxToMtTokenPerMille := 1911 }
  , { bookOrder := 18, bookName := "Job", lxxBookCode := "Job", mtVerses := 1070, mtTokens := 8399, lxxVerses := 1069, lxxSubverseUnits := 1069, lxxTokens := 13561, verseDiff := -1, tokenDiff := 5162, lxxToMtTokenPerMille := 1614 }
  , { bookOrder := 19, bookName := "Psalm", lxxBookCode := "Ps 1-150", mtVerses := 2527, mtTokens := 19657, lxxVerses := 2526, lxxSubverseUnits := 2526, lxxTokens := 34848, verseDiff := -1, tokenDiff := 15191, lxxToMtTokenPerMille := 1772 }
  , { bookOrder := 20, bookName := "Proverbs", lxxBookCode := "Prov", mtVerses := 915, mtTokens := 6984, lxxVerses := 891, lxxSubverseUnits := 891, lxxTokens := 11164, verseDiff := -24, tokenDiff := 4180, lxxToMtTokenPerMille := 1598 }
  , { bookOrder := 21, bookName := "Ecclesiastes", lxxBookCode := "Qoh", mtVerses := 222, mtTokens := 2999, lxxVerses := 222, lxxSubverseUnits := 222, lxxTokens := 4546, verseDiff := 0, tokenDiff := 1547, lxxToMtTokenPerMille := 1515 }
  , { bookOrder := 22, bookName := "Song of Songs", lxxBookCode := "Cant", mtVerses := 117, mtTokens := 1255, lxxVerses := 117, lxxSubverseUnits := 117, lxxTokens := 2025, verseDiff := 0, tokenDiff := 770, lxxToMtTokenPerMille := 1613 }
  , { bookOrder := 23, bookName := "Isaiah", lxxBookCode := "Isa", mtVerses := 1291, mtTokens := 16988, lxxVerses := 1289, lxxSubverseUnits := 1289, lxxTokens := 27075, verseDiff := -2, tokenDiff := 10087, lxxToMtTokenPerMille := 1593 }
  , { bookOrder := 24, bookName := "Jeremiah", lxxBookCode := "Jer", mtVerses := 1364, mtTokens := 21976, lxxVerses := 1298, lxxSubverseUnits := 1298, lxxTokens := 28948, verseDiff := -66, tokenDiff := 6972, lxxToMtTokenPerMille := 1317 }
  , { bookOrder := 25, bookName := "Lamentations", lxxBookCode := "Lam", mtVerses := 154, mtTokens := 1564, lxxVerses := 151, lxxSubverseUnits := 151, lxxTokens := 2391, verseDiff := -3, tokenDiff := 827, lxxToMtTokenPerMille := 1528 }
  , { bookOrder := 26, bookName := "Ezekiel", lxxBookCode := "Ezek", mtVerses := 1273, mtTokens := 18866, lxxVerses := 1267, lxxSubverseUnits := 1267, lxxTokens := 29658, verseDiff := -6, tokenDiff := 10792, lxxToMtTokenPerMille := 1572 }
  , { bookOrder := 27, bookName := "Daniel", lxxBookCode := "Dan (OG)", mtVerses := 357, mtTokens := 6035, lxxVerses := 406, lxxSubverseUnits := 406, lxxTokens := 10781, verseDiff := 49, tokenDiff := 4746, lxxToMtTokenPerMille := 1786 }
  , { bookOrder := 28, bookName := "Hosea", lxxBookCode := "Hos", mtVerses := 197, mtTokens := 2386, lxxVerses := 197, lxxSubverseUnits := 197, lxxTokens := 3941, verseDiff := 0, tokenDiff := 1555, lxxToMtTokenPerMille := 1651 }
  , { bookOrder := 29, bookName := "Joel", lxxBookCode := "Joel", mtVerses := 73, mtTokens := 958, lxxVerses := 73, lxxSubverseUnits := 73, lxxTokens := 1580, verseDiff := 0, tokenDiff := 622, lxxToMtTokenPerMille := 1649 }
  , { bookOrder := 30, bookName := "Amos", lxxBookCode := "Amos", mtVerses := 146, mtTokens := 2045, lxxVerses := 146, lxxSubverseUnits := 146, lxxTokens := 3210, verseDiff := 0, tokenDiff := 1165, lxxToMtTokenPerMille := 1569 }
  , { bookOrder := 31, bookName := "Obadiah", lxxBookCode := "Obad", mtVerses := 21, mtTokens := 292, lxxVerses := 21, lxxSubverseUnits := 21, lxxTokens := 472, verseDiff := 0, tokenDiff := 180, lxxToMtTokenPerMille := 1616 }
  , { bookOrder := 32, bookName := "Jonah", lxxBookCode := "Jonah", mtVerses := 48, mtTokens := 688, lxxVerses := 48, lxxSubverseUnits := 48, lxxTokens := 1090, verseDiff := 0, tokenDiff := 402, lxxToMtTokenPerMille := 1584 }
  , { bookOrder := 33, bookName := "Micah", lxxBookCode := "Mic", mtVerses := 105, mtTokens := 1400, lxxVerses := 105, lxxSubverseUnits := 105, lxxTokens := 2368, verseDiff := 0, tokenDiff := 968, lxxToMtTokenPerMille := 1691 }
  , { bookOrder := 34, bookName := "Nahum", lxxBookCode := "Nah", mtVerses := 47, mtTokens := 562, lxxVerses := 47, lxxSubverseUnits := 47, lxxTokens := 937, verseDiff := 0, tokenDiff := 375, lxxToMtTokenPerMille := 1667 }
  , { bookOrder := 35, bookName := "Habakkuk", lxxBookCode := "Hab", mtVerses := 56, mtTokens := 672, lxxVerses := 56, lxxSubverseUnits := 56, lxxTokens := 1105, verseDiff := 0, tokenDiff := 433, lxxToMtTokenPerMille := 1644 }
  , { bookOrder := 36, bookName := "Zephaniah", lxxBookCode := "Zeph", mtVerses := 53, mtTokens := 769, lxxVerses := 53, lxxSubverseUnits := 53, lxxTokens := 1223, verseDiff := 0, tokenDiff := 454, lxxToMtTokenPerMille := 1590 }
  , { bookOrder := 37, bookName := "Haggai", lxxBookCode := "Hag", mtVerses := 38, mtTokens := 601, lxxVerses := 38, lxxSubverseUnits := 38, lxxTokens := 947, verseDiff := 0, tokenDiff := 346, lxxToMtTokenPerMille := 1575 }
  , { bookOrder := 38, bookName := "Zechariah", lxxBookCode := "Zech", mtVerses := 211, mtTokens := 3134, lxxVerses := 211, lxxSubverseUnits := 211, lxxTokens := 4963, verseDiff := 0, tokenDiff := 1829, lxxToMtTokenPerMille := 1583 }
  , { bookOrder := 39, bookName := "Malachi", lxxBookCode := "Mal", mtVerses := 55, mtTokens := 876, lxxVerses := 55, lxxSubverseUnits := 55, lxxTokens := 1416, verseDiff := 0, tokenDiff := 540, lxxToMtTokenPerMille := 1616 }
  ]

/-- Exact corpus coverage reconciliation across the full CenterBLC Rahlfs 1935
dataset (39 protocanonical OT books plus 19 additional deuterocanonical and
parallel-recension book records, Psalm 151, and Josh/Judg parallel B columns). -/
def lxxCorpusCoverageSummary : LxxCorpusCoverageSummary :=
  { protocanonicalBookCount := 39
    additionalDeuterocanonicalAndDoubletBookCount := 19
    totalRahlfsBookNodes := 57
    protocanonicalMtVerses := 23213
    protocanonicalMtTokens := 306785
    protocanonicalLxxVerses := 22960
    protocanonicalLxxSubverseUnits := 23006
    protocanonicalLxxTokens := 479737
    additionalBookTokens := 126840
    psalm151Tokens := 116
    joshuaJudgesParallelBColumnTokens := 17000
    totalRahlfsDatasetTokens := 623693 }

/-- Cross-canonical Greek lemma alignment across 18 core theological, moral,
and covenant terms in Rahlfs 1935 LXX and MorphGNT SBLGNT. -/
def lxxNtLemmaBridges : List LxxNtLemmaBridge :=
  [
    { lemmaGreek := "αἰώνιος", transliteration := "aionios", semanticDomain := "age-pertaining / eternal / enduring", lxxProto39Count := 115, lxxProto39DistinctBooks := 17, lxxTotalCorpusCount := 163, ntMorphGntCount := 69, ntDistinctBooks := 19, topLxxProto39Book := "Isaiah", topLxxProto39BookCount := 22 }
  , { lemmaGreek := "ἀπόλλυμι", transliteration := "apollymi", semanticDomain := "destroy / ruin / lose / perish", lxxProto39Count := 275, lxxProto39DistinctBooks := 28, lxxTotalCorpusCount := 378, ntMorphGntCount := 90, ntDistinctBooks := 16, topLxxProto39Book := "Isaiah", topLxxProto39BookCount := 40 }
  , { lemmaGreek := "ἀπώλεια", transliteration := "apoleia", semanticDomain := "destruction / ruin / waste / perdition", lxxProto39Count := 76, lxxProto39DistinctBooks := 15, lxxTotalCorpusCount := 122, ntMorphGntCount := 18, ntDistinctBooks := 11, topLxxProto39Book := "Proverbs", topLxxProto39BookCount := 15 }
  , { lemmaGreek := "πᾶς", transliteration := "pas", semanticDomain := "all / every / whole", lxxProto39Count := 5276, lxxProto39DistinctBooks := 39, lxxTotalCorpusCount := 6827, ntMorphGntCount := 1244, ntDistinctBooks := 27, topLxxProto39Book := "Jeremiah", topLxxProto39BookCount := 370 }
  , { lemmaGreek := "πρωτότοκος", transliteration := "prototokos", semanticDomain := "firstborn / preeminent heir", lxxProto39Count := 127, lxxProto39DistinctBooks := 19, lxxTotalCorpusCount := 133, ntMorphGntCount := 8, ntDistinctBooks := 5, topLxxProto39Book := "1 Chronicles", topLxxProto39BookCount := 28 }
  , { lemmaGreek := "λόγος", transliteration := "logos", semanticDomain := "word / speech / account / reason", lxxProto39Count := 947, lxxProto39DistinctBooks := 36, lxxTotalCorpusCount := 1239, ntMorphGntCount := 330, ntDistinctBooks := 24, topLxxProto39Book := "Jeremiah", topLxxProto39BookCount := 170 }
  , { lemmaGreek := "δοῦλος", transliteration := "doulos", semanticDomain := "slave / bondservant / servant", lxxProto39Count := 333, lxxProto39DistinctBooks := 27, lxxTotalCorpusCount := 384, ntMorphGntCount := 126, ntDistinctBooks := 21, topLxxProto39Book := "2 Samuel", topLxxProto39BookCount := 65 }
  , { lemmaGreek := "κεφαλή", transliteration := "kephale", semanticDomain := "head / source / preeminent representative", lxxProto39Count := 337, lxxProto39DistinctBooks := 32, lxxTotalCorpusCount := 432, ntMorphGntCount := 75, ntDistinctBooks := 11, topLxxProto39Book := "Leviticus", topLxxProto39BookCount := 40 }
  , { lemmaGreek := "ἀγάπη", transliteration := "agape", semanticDomain := "love / active covenant devotion", lxxProto39Count := 15, lxxProto39DistinctBooks := 4, lxxTotalCorpusCount := 19, ntMorphGntCount := 116, ntDistinctBooks := 24, topLxxProto39Book := "Song of Songs", topLxxProto39BookCount := 11 }
  , { lemmaGreek := "ἀνάστασις", transliteration := "anastasis", semanticDomain := "resurrection / rising up", lxxProto39Count := 4, lxxProto39DistinctBooks := 4, lxxTotalCorpusCount := 6, ntMorphGntCount := 42, ntDistinctBooks := 12, topLxxProto39Book := "Psalm", topLxxProto39BookCount := 1 }
  , { lemmaGreek := "κύριος", transliteration := "kyrios", semanticDomain := "Lord / YHWH covenant rendering / master", lxxProto39Count := 7466, lxxProto39DistinctBooks := 37, lxxTotalCorpusCount := 8605, ntMorphGntCount := 713, ntDistinctBooks := 23, topLxxProto39Book := "Psalm", topLxxProto39BookCount := 815 }
  , { lemmaGreek := "θεός", transliteration := "theos", semanticDomain := "God / deity", lxxProto39Count := 3164, lxxProto39DistinctBooks := 37, lxxTotalCorpusCount := 4009, ntMorphGntCount := 1307, ntDistinctBooks := 27, topLxxProto39Book := "Psalm", topLxxProto39BookCount := 462 }
  , { lemmaGreek := "ψυχή", transliteration := "psyche", semanticDomain := "living life / breath / person / soul", lxxProto39Count := 740, lxxProto39DistinctBooks := 32, lxxTotalCorpusCount := 974, ntMorphGntCount := 102, ntDistinctBooks := 19, topLxxProto39Book := "Psalm", topLxxProto39BookCount := 149 }
  , { lemmaGreek := "παρθένος", transliteration := "parthenos", semanticDomain := "virgin / unmarried young woman", lxxProto39Count := 53, lxxProto39DistinctBooks := 18, lxxTotalCorpusCount := 67, ntMorphGntCount := 15, ntDistinctBooks := 6, topLxxProto39Book := "Genesis", topLxxProto39BookCount := 7 }
  , { lemmaGreek := "διαθήκη", transliteration := "diatheke", semanticDomain := "covenant / testament / binding decree", lxxProto39Count := 299, lxxProto39DistinctBooks := 27, lxxTotalCorpusCount := 358, ntMorphGntCount := 33, ntDistinctBooks := 11, topLxxProto39Book := "Joshua", topLxxProto39BookCount := 31 }
  , { lemmaGreek := "δικαιοσύνη", transliteration := "dikaiosyne", semanticDomain := "righteousness / covenant justice / uprightness", lxxProto39Count := 264, lxxProto39DistinctBooks := 27, lxxTotalCorpusCount := 350, ntMorphGntCount := 91, ntDistinctBooks := 19, topLxxProto39Book := "Psalm", topLxxProto39BookCount := 82 }
  , { lemmaGreek := "ἔλεος", transliteration := "eleos", semanticDomain := "mercy / covenant steadfast kindness", lxxProto39Count := 244, lxxProto39DistinctBooks := 27, lxxTotalCorpusCount := 353, ntMorphGntCount := 27, ntDistinctBooks := 13, topLxxProto39Book := "Psalm", topLxxProto39BookCount := 124 }
  , { lemmaGreek := "κρίσις", transliteration := "krisis", semanticDomain := "judgment / legal verdict / justice", lxxProto39Count := 215, lxxProto39DistinctBooks := 27, lxxTotalCorpusCount := 277, ntMorphGntCount := 47, ntDistinctBooks := 12, topLxxProto39Book := "Isaiah", topLxxProto39BookCount := 47 }
  ]

/-- Twelve mechanically extracted MT, LXX, Qumran, and NT textual-tradition
divergences and quotation anchors with exact attested Greek excerpts and
computed NFC shared-lemma intersections from Rahlfs 1935 LXX and MorphGNT. -/
def mechanicallyVerifiedDivergences : List MechanicallyVerifiedDivergence :=
  [
    { divergenceId := "DIV.01.DEUT32.8"
      mtRef := "Deut 32:8"
      lxxRef := "LXX Deut 32:8"
      ntRef? := none
      mtTokenCount := 12
      lxxTokenCount := 16
      ntTokenCount := 0
      mtKeyExcerpt := "בְּהַנְחֵ֤ל עֶלְיוֹן֙ גּוֹיִ֔ם בְּהַפְרִיד֖וֹ בְּנֵ֣י אָדָ֑ם יַצֵּב֙ גְּבֻלֹ֣ת עַמִּ֔ים לְמִסְפַּ֖ר בְּנֵ֥י יִשְׂרָאֵֽל"
      lxxAttestedGreekExcerpt := "ὅτε διεμέριζεν ὁ ὕψιστος ἔθνη ὡς διέσπειρεν υἱοὺς Αδαμ ἔστησεν ὅρια ἐθνῶν κατὰ ἀριθμὸν ἀγγέλων θεοῦ"
      lxxKeyLemmas := ["διαμερίζω", "διασπείρω", "θεός", "κατά", "υἱός", "ἀριθμός", "ἄγγελος", "Ἀδάμ", "ἔθνος", "ἵστημι", "ὁ", "ὅριον", "ὅτε", "ὕψιστος", "ὥς"]
      ntAttestedGreekExcerpt? := none
      ntKeyLemmas := []
      sharedLxxNtLemmas := []
      sharedLxxNtLemmaCount := 0
      qumranOrManuscriptWitnessNote := "MT reads bene yisrael ('sons of Israel'); 4QDeut^j reads bene elohim ('sons of God'), matching the Old Greek divine-council tradition rendered in Rahlfs 1935 as angelon theou ('angels of God'). No direct NT quotation." }
  , { divergenceId := "DIV.02.PS22.16"
      mtRef := "Ps 22:17 (Eng 22:16)"
      lxxRef := "LXX Ps 21:17"
      ntRef? := none
      mtTokenCount := 9
      lxxTokenCount := 14
      ntTokenCount := 0
      mtKeyExcerpt := "כִּ֥י סְבָב֗וּנִי כְּלָ֫בִ֥ים עֲדַ֣ת מְ֭רֵעִים הִקִּיפ֑וּנִי כָּ֝אֲרִ֗י יָדַ֥י וְרַגְלָֽי"
      lxxAttestedGreekExcerpt := "ὅτι ἐκύκλωσάν με κύνες πολλοί συναγωγὴ πονηρευομένων περιέσχον με ὤρυξαν χεῖράς μου καὶ πόδας"
      lxxKeyLemmas := ["καί", "κυκλόω", "κύων", "περιέχω", "πολύς", "πονηρεύομαι", "πούς", "συναγωγή", "χείρ", "ἐγώ", "ὀρύσσω", "ὅτι"]
      ntAttestedGreekExcerpt? := none
      ntKeyLemmas := []
      sharedLxxNtLemmas := []
      sharedLxxNtLemmaCount := 0
      qumranOrManuscriptWitnessNote := "MT reads ka'ari ('like a lion'); Nahal Hever 5/6HevPs reads ka'aru ('they pierced/dug'), matching Rahlfs 1935 LXX oryxan cheiras mou kai podas ('they dug/pierced my hands and feet'). No direct NT quotation of v. 16 itself." }
  , { divergenceId := "DIV.03.PS40.6_HEB10.5"
      mtRef := "Ps 40:7 (Eng 40:6)"
      lxxRef := "LXX Ps 39:7"
      ntRef? := some "Heb 10:5"
      mtTokenCount := 11
      lxxTokenCount := 15
      ntTokenCount := 15
      mtKeyExcerpt := "זֶ֤בַח וּמִנְחָ֨ה לֹֽא חָפַ֗צְתָּ אָ֭זְנַיִם כָּרִ֣יתָ לִּ֑י עוֹלָ֥ה וַ֝חֲטָאָ֗ה לֹ֣א שָׁאָֽלְתָּ"
      lxxAttestedGreekExcerpt := "θυσίαν καὶ προσφορὰν οὐκ ἠθέλησας ὠτία δὲ κατηρτίσω μοι ὁλοκαύτωμα καὶ περὶ ἁμαρτίας οὐκ ᾔτησας"
      lxxKeyLemmas := ["αἰτέω", "δέ", "θέλω", "θυσία", "καί", "καταρτίζω", "οὐ", "περί", "προσφορά", "ἁμαρτία", "ἐγώ", "ὁλοκαύτωμα", "ὠτίον"]
      ntAttestedGreekExcerpt? := some "διὸ εἰσερχόμενος εἰς τὸν κόσμον λέγει Θυσίαν καὶ προσφορὰν οὐκ ἠθέλησας σῶμα δὲ κατηρτίσω μοι"
      ntKeyLemmas := ["δέ", "διό", "εἰς", "εἰσέρχομαι", "θέλω", "θυσία", "καί", "καταρτίζω", "κόσμος", "λέγω", "οὐ", "προσφορά", "σῶμα", "ἐγώ", "ὁ"]
      sharedLxxNtLemmas := ["δέ", "θέλω", "θυσία", "καί", "καταρτίζω", "οὐ", "προσφορά", "ἐγώ"]
      sharedLxxNtLemmaCount := 8
      qumranOrManuscriptWitnessNote := "MT reads oznayim karita li ('ears you dug/opened for me'). Rahlfs 1935 critical text adopts Hexaplaric/Gallican otia ('ears') in Ps 39:7, whereas major LXX uncials (Sinaiticus, Vaticanus, Alexandrinus) read soma ('a body'), which Heb 10:5 quotes verbatim alongside the shared LXX frame thysian kai prosphoran ouk ethelesas ... katertiso." }
  , { divergenceId := "DIV.04.ISA7.14_MATT1.23"
      mtRef := "Isa 7:14"
      lxxRef := "LXX Isa 7:14"
      ntRef? := some "Matt 1:23"
      mtTokenCount := 15
      lxxTokenCount := 22
      ntTokenCount := 22
      mtKeyExcerpt := "לָ֠כֵן יִתֵּ֨ן אֲדֹנָ֥י ה֛וּא לָכֶ֖ם א֑וֹת הִנֵּ֣ה הָעַלְמָ֗ה הָרָה֙ וְיֹלֶ֣דֶת בֵּ֔ן וְקָרָ֥את שְׁמ֖וֹ עִמָּ֥נוּ אֵֽל"
      lxxAttestedGreekExcerpt := "διὰ τοῦτο δώσει κύριος αὐτὸς ὑμῖν σημεῖον ἰδοὺ ἡ παρθένος ἐν γαστρὶ ἕξει καὶ τέξεται υἱόν καὶ καλέσεις τὸ ὄνομα αὐτοῦ Εμμανουηλ"
      lxxKeyLemmas := ["αὐτός", "γαστήρ", "δίδωμι", "διά", "καί", "καλέω", "κύριος", "οὗτος", "παρθένος", "σημεῖον", "σύ", "τίκτω", "υἱός", "ἐν", "ἔχω", "Ἐμμανουήλ", "ἰδού", "ὁ", "ὄνομα"]
      ntAttestedGreekExcerpt? := some "Ἰδοὺ ἡ παρθένος ἐν γαστρὶ ἕξει καὶ τέξεται υἱόν καὶ καλέσουσιν τὸ ὄνομα αὐτοῦ Ἐμμανουήλ ὅ ἐστιν μεθερμηνευόμενον Μεθ’ ἡμῶν ὁ θεός"
      ntKeyLemmas := ["αὐτός", "γαστήρ", "εἰμί", "θεός", "καί", "καλέω", "μεθερμηνεύω", "μετά", "παρθένος", "τίκτω", "υἱός", "ἐγώ", "ἐν", "ἔχω", "Ἐμμανουήλ", "ἰδού", "ὁ", "ὄνομα", "ὅς"]
      sharedLxxNtLemmas := ["αὐτός", "γαστήρ", "καί", "καλέω", "παρθένος", "τίκτω", "υἱός", "ἐν", "ἔχω", "Ἐμμανουήλ", "ἰδού", "ὁ", "ὄνομα"]
      sharedLxxNtLemmaCount := 13
      qumranOrManuscriptWitnessNote := "MT and 1QIsa^a read ha-almah ('the young woman of marriageable age'); Rahlfs 1935 LXX renders he parthenos ('the virgin'), and Matt 1:23 shares 13 normalized lemmas with LXX, differing in the 2sg vs. 3pl inflection kaleseis/kalesousin (including hexei -> verb echo, correcting the CenterBLC noun tag hexis)." }
  , { divergenceId := "DIV.05.ISA53.11"
      mtRef := "Isa 53:11"
      lxxRef := "LXX Isa 53:11"
      ntRef? := none
      mtTokenCount := 12
      lxxTokenCount := 24
      ntTokenCount := 0
      mtKeyExcerpt := "מֵעֲמַ֤ל נַפְשׁוֹ֙ יִרְאֶ֣ה יִשְׂבָּ֔ע בְּדַעְתּ֗וֹ יַצְדִּ֥יק צַדִּ֛יק עַבְדִּ֖י לָֽרַבִּ֑ים וַעֲוֺנֹתָ֖ם ה֥וּא יִסְבֹּֽל"
      lxxAttestedGreekExcerpt := "ἀπὸ τοῦ πόνου τῆς ψυχῆς αὐτοῦ δεῖξαι αὐτῷ φῶς καὶ πλάσαι τῇ συνέσει δικαιῶσαι δίκαιον εὖ δουλεύοντα πολλοῖς καὶ τὰς ἁμαρτίας αὐτῶν αὐτὸς ἀνοίσει"
      lxxKeyLemmas := ["αὐτός", "δίκαιος", "δεικνύω", "δικαιόω", "δουλεύω", "εὖ", "καί", "πλάσσω", "πολύς", "πόνος", "σύνεσις", "φῶς", "ψυχή", "ἀναφέρω", "ἀπό", "ἁμαρτία", "ὁ"]
      ntAttestedGreekExcerpt? := none
      ntKeyLemmas := []
      sharedLxxNtLemmas := []
      sharedLxxNtLemmaCount := 0
      qumranOrManuscriptWitnessNote := "MT omits an explicit object after yireh ('he shall see and be satisfied'); Qumran scrolls 1QIsa^a, 1QIsa^b, and 4QIsa^d read yireh or ('he shall see light'), matching Rahlfs 1935 LXX deixai auto phos ('to show him light'). No direct NT quotation." }
  , { divergenceId := "DIV.06.JER31.32_HEB8.9"
      mtRef := "Jer 31:32"
      lxxRef := "LXX Jer 38:32"
      ntRef? := some "Heb 8:9"
      mtTokenCount := 22
      lxxTokenCount := 35
      ntTokenCount := 34
      mtKeyExcerpt := "לֹ֣א כַבְּרִ֗ית אֲשֶׁ֤ר כָּרַ֨תִּי֙ אֶת אֲבוֹתָ֔ם בְּיוֹם֙ הֶחֱזִיקִ֣י בְיָדָ֔ם לְהוֹצִיאָ֖ם מֵאֶ֖רֶץ מִצְרָ֑יִם אֲשֶׁר הֵ֜מָּה הֵפֵ֣רוּ אֶת בְּרִיתִ֗י וְאָנֹכִ֛י בָּעַ֥לְתִּי בָ֖ם נְאֻם יְהוָֽה"
      lxxAttestedGreekExcerpt := "οὐ κατὰ τὴν διαθήκην ἣν διεθέμην τοῖς πατράσιν αὐτῶν ἐν ἡμέρᾳ ἐπιλαβομένου μου τῆς χειρὸς αὐτῶν ἐξαγαγεῖν αὐτοὺς ἐκ γῆς Αἰγύπτου ὅτι αὐτοὶ οὐκ ἐνέμειναν ἐν τῇ διαθήκῃ μου καὶ ἐγὼ ἠμέλησα αὐτῶν φησὶν κύριος"
      lxxKeyLemmas := ["Αἴγυπτος", "αὐτός", "γῆ", "διαθήκη", "διατίθεμαι", "καί", "κατά", "κύριος", "οὐ", "πατήρ", "φημί", "χείρ", "ἀμελέω", "ἐγώ", "ἐκ", "ἐμμένω", "ἐν", "ἐξάγω", "ἐπιλαμβάνομαι", "ἡμέρα", "ὁ", "ὅς", "ὅτι"]
      ntAttestedGreekExcerpt? := some "οὐ κατὰ τὴν διαθήκην ἣν ἐποίησα τοῖς πατράσιν αὐτῶν ἐν ἡμέρᾳ ἐπιλαβομένου μου τῆς χειρὸς αὐτῶν ἐξαγαγεῖν αὐτοὺς ἐκ γῆς Αἰγύπτου ὅτι αὐτοὶ οὐκ ἐνέμειναν ἐν τῇ διαθήκῃ μου κἀγὼ ἠμέλησα αὐτῶν λέγει κύριος"
      ntKeyLemmas := ["Αἴγυπτος", "αὐτός", "γῆ", "διαθήκη", "καί", "κατά", "κύριος", "λέγω", "οὐ", "πατήρ", "ποιέω", "χείρ", "ἀμελέω", "ἐγώ", "ἐκ", "ἐμμένω", "ἐν", "ἐξάγω", "ἐπιλαμβάνομαι", "ἡμέρα", "ὁ", "ὅς", "ὅτι"]
      sharedLxxNtLemmas := ["Αἴγυπτος", "αὐτός", "γῆ", "διαθήκη", "καί", "κατά", "κύριος", "οὐ", "πατήρ", "χείρ", "ἀμελέω", "ἐγώ", "ἐκ", "ἐμμένω", "ἐν", "ἐξάγω", "ἐπιλαμβάνομαι", "ἡμέρα", "ὁ", "ὅς", "ὅτι"]
      sharedLxxNtLemmaCount := 21
      qumranOrManuscriptWitnessNote := "MT reads we-anokhi ba'alti bam ('though I was master/husband to them'); Rahlfs 1935 LXX Jer 38:32 reads kai ego emelesa auton ('and I disregarded them'), and Heb 8:9 follows the LXX ameleo reading across 21 exact shared normalized lemmas (differing in diethemen/epoiesa and phesin/legei)." }
  , { divergenceId := "DIV.07.AMOS9.11_ACTS15.16"
      mtRef := "Amos 9:11-12"
      lxxRef := "LXX Amos 9:11-12"
      ntRef? := some "Acts 15:16-17"
      mtTokenCount := 30
      lxxTokenCount := 53
      ntTokenCount := 43
      mtKeyExcerpt := "בַּיּ֣וֹם הַה֔וּא אָקִ֛ים אֶת סֻכַּ֥ת דָּוִ֖יד הַנֹּפֶ֑לֶת וְגָדַרְתִּ֣י אֶת פִּרְצֵיהֶ֗ן וַהֲרִֽסֹתָיו֙ אָקִ֔ים וּבְנִיתִ֖יהָ כִּימֵ֥י עוֹלָֽם לְמַ֨עַן יִֽירְשׁ֜וּ אֶת שְׁאֵרִ֤ית אֱדוֹם֙ וְכָל הַגּוֹיִ֔ם אֲשֶׁר נִקְרָ֥א שְׁמִ֖י עֲלֵיהֶ֑ם נְאֻם יְהוָ֖ה עֹ֥שֶׂה זֹּֽאת"
      lxxAttestedGreekExcerpt := "ἐν τῇ ἡμέρᾳ ἐκείνῃ ἀναστήσω τὴν σκηνὴν Δαυιδ τὴν πεπτωκυῖαν καὶ ἀνοικοδομήσω τὰ πεπτωκότα αὐτῆς καὶ τὰ κατεσκαμμένα αὐτῆς ἀναστήσω καὶ ἀνοικοδομήσω αὐτὴν καθὼς αἱ ἡμέραι τοῦ αἰῶνος ὅπως ἐκζητήσωσιν οἱ κατάλοιποι τῶν ἀνθρώπων καὶ πάντα τὰ ἔθνη ἐφ᾿ οὓς ἐπικέκληται τὸ ὄνομά μου ἐπ᾿ αὐτούς λέγει κύριος ὁ θεὸς ὁ ποιῶν ταῦτα"
      lxxKeyLemmas := ["Δαυίδ", "αἰών", "αὐτός", "θεός", "καί", "καθώς", "κατάλοιπος", "κατασκάπτω", "κύριος", "λέγω", "οὗτος", "πίπτω", "ποιέω", "πᾶς", "σκηνή", "ἀνίστημι", "ἀνοικοδομέω", "ἄνθρωπος", "ἐγώ", "ἐκεῖνος", "ἐκζητέω", "ἐν", "ἐπί", "ἐπικαλέω", "ἔθνος", "ἡμέρα", "ὁ", "ὄνομα", "ὅπως", "ὅς"]
      ntAttestedGreekExcerpt? := some "Μετὰ ταῦτα ἀναστρέψω καὶ ἀνοικοδομήσω τὴν σκηνὴν Δαυὶδ τὴν πεπτωκυῖαν καὶ τὰ κατεσκαμμένα αὐτῆς ἀνοικοδομήσω καὶ ἀνορθώσω αὐτήν ὅπως ἂν ἐκζητήσωσιν οἱ κατάλοιποι τῶν ἀνθρώπων τὸν κύριον καὶ πάντα τὰ ἔθνη ἐφ’ οὓς ἐπικέκληται τὸ ὄνομά μου ἐπ’ αὐτούς λέγει κύριος ποιῶν ταῦτα"
      ntKeyLemmas := ["Δαυίδ", "αὐτός", "καί", "κατάλοιπος", "κατασκάπτω", "κύριος", "λέγω", "μετά", "οὗτος", "πίπτω", "ποιέω", "πᾶς", "σκηνή", "ἀναστρέφω", "ἀνοικοδομέω", "ἀνορθόω", "ἄν", "ἄνθρωπος", "ἐγώ", "ἐκζητέω", "ἐπί", "ἐπικαλέω", "ἔθνος", "ὁ", "ὄνομα", "ὅπως", "ὅς"]
      sharedLxxNtLemmas := ["Δαυίδ", "αὐτός", "καί", "κατάλοιπος", "κατασκάπτω", "κύριος", "λέγω", "οὗτος", "πίπτω", "ποιέω", "πᾶς", "σκηνή", "ἀνοικοδομέω", "ἄνθρωπος", "ἐγώ", "ἐκζητέω", "ἐπί", "ἐπικαλέω", "ἔθνος", "ὁ", "ὄνομα", "ὅπως", "ὅς"]
      sharedLxxNtLemmaCount := 23
      qumranOrManuscriptWitnessNote := "MT reads yirshu eth-she'erit edom ('possess the remnant of Edom'); Rahlfs 1935 LXX reads ekzetesosin hoi kataloipoi ton anthropon ('that the remnant of mankind may seek', reflecting Hebrew consonantal shift yirshu/yidrshu and edom/adam), which Acts 15:16-17 cites directly across 23 exact shared normalized lemmas." }
  , { divergenceId := "DIV.08.HAB2.4_ROM1.17_GAL3.11_HEB10.38"
      mtRef := "Hab 2:4"
      lxxRef := "LXX Hab 2:4"
      ntRef? := some "Rom 1:17; Gal 3:11; Heb 10:38"
      mtTokenCount := 9
      lxxTokenCount := 16
      ntTokenCount := 51
      mtKeyExcerpt := "הִנֵּ֣ה עֻפְּלָ֔ה לֹא יָשְׁרָ֥ה נַפְשׁ֖וֹ בּ֑וֹ וְצַדִּ֖יק בֶּאֱמוּנָת֥וֹ יִחְיֶֽה"
      lxxAttestedGreekExcerpt := "ἐὰν ὑποστείληται οὐκ εὐδοκεῖ ἡ ψυχή μου ἐν αὐτῷ ὁ δὲ δίκαιος ἐκ πίστεώς μου ζήσεται"
      lxxKeyLemmas := ["αὐτός", "δέ", "δίκαιος", "εὐδοκέω", "ζάω", "οὐ", "πίστις", "ψυχή", "ἐάν", "ἐγώ", "ἐκ", "ἐν", "ὁ", "ὑποστέλλω"]
      ntAttestedGreekExcerpt? := some "δικαιοσύνη γὰρ θεοῦ ἐν αὐτῷ ἀποκαλύπτεται ἐκ πίστεως εἰς πίστιν καθὼς γέγραπται Ὁ δὲ δίκαιος ἐκ πίστεως ζήσεται | ὅτι δὲ ἐν νόμῳ οὐδεὶς δικαιοῦται παρὰ τῷ θεῷ δῆλον ὅτι Ὁ δίκαιος ἐκ πίστεως ζήσεται | ὁ δὲ δίκαιός μου ἐκ πίστεως ζήσεται καὶ ἐὰν ὑποστείληται οὐκ εὐδοκεῖ ἡ ψυχή μου ἐν αὐτῷ"
      ntKeyLemmas := ["αὐτός", "γάρ", "γράφω", "δέ", "δίκαιος", "δικαιοσύνη", "δικαιόω", "δῆλος", "εἰς", "εὐδοκέω", "ζάω", "θεός", "καί", "καθώς", "νόμος", "οὐ", "οὐδείς", "πίστις", "παρά", "ψυχή", "ἀποκαλύπτω", "ἐάν", "ἐγώ", "ἐκ", "ἐν", "ὁ", "ὅτι", "ὑποστέλλω"]
      sharedLxxNtLemmas := ["αὐτός", "δέ", "δίκαιος", "εὐδοκέω", "ζάω", "οὐ", "πίστις", "ψυχή", "ἐάν", "ἐγώ", "ἐκ", "ἐν", "ὁ", "ὑποστέλλω"]
      sharedLxxNtLemmaCount := 14
      qumranOrManuscriptWitnessNote := "MT reads be-emunato ('by his faithfulness', cf. 1QpHab); Rahlfs 1935 LXX reads ek pisteos mou ('by my faithfulness'). Rom 1:17 and Gal 3:11 omit the possessive pronoun (ek pisteos), while Heb 10:38 retains mou (ho de dikaios mou) and quotes both clauses of LXX Hab 2:4 across 14 exact shared normalized lemmas." }
  , { divergenceId := "DIV.09.EXOD3.14_REV1.8"
      mtRef := "Exod 3:14"
      lxxRef := "LXX Exod 3:14"
      ntRef? := some "Rev 1:8"
      mtTokenCount := 15
      lxxTokenCount := 23
      ntTokenCount := 21
      mtKeyExcerpt := "וַיֹּ֤אמֶר אֱלֹהִים֙ אֶל מֹשֶׁ֔ה אֶֽהְיֶ֖ה אֲשֶׁ֣ר אֶֽהְיֶ֑ה וַיֹּ֗אמֶר כֹּ֤ה תֹאמַר֙ לִבְנֵ֣י יִשְׂרָאֵ֔ל אֶֽהְיֶ֖ה שְׁלָחַ֥נִי אֲלֵיכֶֽם"
      lxxAttestedGreekExcerpt := "καὶ εἶπεν ὁ θεὸς πρὸς Μωυσῆν ἐγώ εἰμι ὁ ὤν καὶ εἶπεν οὕτως ἐρεῖς τοῖς υἱοῖς Ισραηλ ὁ ὢν ἀπέσταλκέν με πρὸς ὑμᾶς"
      lxxKeyLemmas := ["Μωσεύς", "εἰμί", "θεός", "καί", "λέγω", "οὕτως", "πρός", "σύ", "υἱός", "ἀποστέλλω", "ἐγώ", "Ἰσραήλ", "ὁ"]
      ntAttestedGreekExcerpt? := some "Ἐγώ εἰμι τὸ Ἄλφα καὶ τὸ Ὦ λέγει κύριος ὁ θεός ὁ ὢν καὶ ὁ ἦν καὶ ὁ ἐρχόμενος ὁ παντοκράτωρ"
      ntKeyLemmas := ["εἰμί", "θεός", "καί", "κύριος", "λέγω", "παντοκράτωρ", "Ἄλφα", "ἐγώ", "ἔρχομαι", "ὁ", "Ὦ"]
      sharedLxxNtLemmas := ["εἰμί", "θεός", "καί", "λέγω", "ἐγώ", "ὁ"]
      sharedLxxNtLemmaCount := 6
      qumranOrManuscriptWitnessNote := "MT reads ehyeh asher ehyeh (imperfect verbal self-declaration); Rahlfs 1935 LXX renders ego eimi ho on ('I am the One who is', ontological present participle), echoed in Rev 1:8 (Ego eimi ... ho theos, ho on; cf. also John 8:58 ego eimi)." }
  , { divergenceId := "DIV.10.ISA45.23_PHIL2.10-11"
      mtRef := "Isa 45:23"
      lxxRef := "LXX Isa 45:23"
      ntRef? := some "Phil 2:10-11"
      mtTokenCount := 16
      lxxTokenCount := 27
      ntTokenCount := 25
      mtKeyExcerpt := "בִּ֣י נִשְׁבַּ֔עְתִּי יָצָ֨א מִפִּ֧י צְדָקָ֛ה דָּבָ֖ר וְלֹ֣א יָשׁ֑וּב כִּי לִי֙ תִּכְרַ֣ע כָּל בֶּ֔רֶךְ תִּשָּׁבַ֖ע כָּל לָשֽׁוֹן"
      lxxAttestedGreekExcerpt := "κατ᾿ ἐμαυτοῦ ὀμνύω ἦ μὴν ἐξελεύσεται ἐκ τοῦ στόματός μου δικαιοσύνη οἱ λόγοι μου οὐκ ἀποστραφήσονται ὅτι ἐμοὶ κάμψει πᾶν γόνυ καὶ ἐξομολογήσεται πᾶσα γλῶσσα τῷ θεῷ"
      lxxKeyLemmas := ["γλῶσσα", "γόνυ", "δικαιοσύνη", "θεός", "κάμπτω", "καί", "κατά", "λόγος", "μήν", "οὐ", "πᾶς", "στόμα", "ἀποστρέφω", "ἐγώ", "ἐκ", "ἐμαυτοῦ", "ἐξέρχομαι", "ἐξομολογέω", "ἦ", "ὀμνύω", "ὁ", "ὅτι"]
      ntAttestedGreekExcerpt? := some "ἵνα ἐν τῷ ὀνόματι Ἰησοῦ πᾶν γόνυ κάμψῃ ἐπουρανίων καὶ ἐπιγείων καὶ καταχθονίων καὶ πᾶσα γλῶσσα ἐξομολογήσηται ὅτι κύριος Ἰησοῦς Χριστὸς εἰς δόξαν θεοῦ πατρός"
      ntKeyLemmas := ["Χριστός", "γλῶσσα", "γόνυ", "δόξα", "εἰς", "θεός", "κάμπτω", "καί", "καταχθόνιος", "κύριος", "πατήρ", "πᾶς", "ἐν", "ἐξομολογέω", "ἐπίγειος", "ἐπουράνιος", "ἵνα", "Ἰησοῦς", "ὁ", "ὄνομα", "ὅτι"]
      sharedLxxNtLemmas := ["γλῶσσα", "γόνυ", "θεός", "κάμπτω", "καί", "πᾶς", "ἐξομολογέω", "ὁ", "ὅτι"]
      sharedLxxNtLemmaCount := 9
      qumranOrManuscriptWitnessNote := "MT reads tishava kol-lashon ('every tongue shall swear'); Rahlfs 1935 LXX renders exomologesetai pasa glossa ('every tongue shall confess/acknowledge'). Phil 2:10-11 follows the LXX exomologeo and kampto pan gony vocabulary across 9 exact shared normalized lemmas." }
  , { divergenceId := "DIV.11.PS110.1_MARK12.36"
      mtRef := "Ps 110:1"
      lxxRef := "LXX Ps 109:1"
      ntRef? := some "Mark 12:36"
      mtTokenCount := 12
      lxxTokenCount := 23
      ntTokenCount := 27
      mtKeyExcerpt := "לְדָוִ֗ד מִ֫זְמ֥וֹר נְאֻ֤ם יְהוָ֨ה לַֽאדֹנִ֗י שֵׁ֥ב לִֽימִינִ֑י עַד אָשִׁ֥ית אֹ֝יְבֶ֗יךָ הֲדֹ֣ם לְרַגְלֶֽיךָ"
      lxxAttestedGreekExcerpt := "τῷ Δαυιδ ψαλμός εἶπεν ὁ κύριος τῷ κυρίῳ μου κάθου ἐκ δεξιῶν μου ἕως ἂν θῶ τοὺς ἐχθρούς σου ὑποπόδιον τῶν ποδῶν σου"
      lxxKeyLemmas := ["Δαυίδ", "δεξιός", "κάθημαι", "κύριος", "λέγω", "πούς", "σύ", "τίθημι", "ψαλμός", "ἄν", "ἐγώ", "ἐκ", "ἐχθρός", "ἕως", "ὁ", "ὑποπόδιον"]
      ntAttestedGreekExcerpt? := some "αὐτὸς Δαυὶδ εἶπεν ἐν τῷ πνεύματι τῷ ἁγίῳ Εἶπεν κύριος τῷ κυρίῳ μου Κάθου ἐκ δεξιῶν μου ἕως ἂν θῶ τοὺς ἐχθρούς σου ὑποκάτω τῶν ποδῶν σου"
      ntKeyLemmas := ["Δαυίδ", "αὐτός", "δεξιός", "κάθημαι", "κύριος", "λέγω", "πνεῦμα", "πούς", "σύ", "τίθημι", "ἄν", "ἅγιος", "ἐγώ", "ἐκ", "ἐν", "ἐχθρός", "ἕως", "ὁ", "ὑποκάτω"]
      sharedLxxNtLemmas := ["Δαυίδ", "δεξιός", "κάθημαι", "κύριος", "λέγω", "πούς", "σύ", "τίθημι", "ἄν", "ἐγώ", "ἐκ", "ἐχθρός", "ἕως", "ὁ"]
      sharedLxxNtLemmaCount := 14
      qumranOrManuscriptWitnessNote := "MT distinguishes YHWH and adoni ('oracle of YHWH to my lord'); Rahlfs 1935 LXX Ps 109:1 renders both with kyrios (eipen ho kyrios to kyrio mou), and Mark 12:36 cites the double-kyrios LXX phrasing directly across 14 exact shared normalized lemmas." }
  , { divergenceId := "DIV.12.JOEL2.28-32_ACTS2.17-21"
      mtRef := "Joel 3:1-5 (Eng 2:28-32)"
      lxxRef := "LXX Joel 3:1-5"
      ntRef? := some "Acts 2:17-21"
      mtTokenCount := 67
      lxxTokenCount := 113
      ntTokenCount := 108
      mtKeyExcerpt := "וְהָיָ֣ה אַֽחֲרֵי כֵ֗ן אֶשְׁפּ֤וֹךְ אֶת רוּחִי֙ עַל כָּל בָּשָׂ֔ר וְנִבְּא֖וּ בְּנֵיכֶ֣ם וּבְנֽוֹתֵיכֶ֑ם זִקְנֵיכֶם֙ חֲלֹמ֣וֹת יַחֲלֹמ֔וּן בַּח֣וּרֵיכֶ֔ם חֶזְיֹנ֖וֹת יִרְאֽוּ וְגַ֥ם עַל הָֽעֲבָדִ֖ים וְעַל הַשְּׁפָח֑וֹת בַּיָּמִ֣ים הָהֵ֔מָּה אֶשְׁפּ֖וֹךְ אֶת רוּחִֽי וְנָֽתַתִּי֙ מֽוֹפְתִ֔ים בַּשָּׁמַ֖יִם וּבָאָ֑רֶץ דָּ֣ם וָאֵ֔שׁ וְתִֽימֲר֖וֹת עָשָֽׁן הַשֶּׁ֨מֶשׁ֙ יֵהָפֵ֣ךְ לְחֹ֔שֶׁךְ וְהַיָּרֵ֖חַ לְדָ֑ם לִפְנֵ֗י בּ֚וֹא י֣וֹם יְהוָ֔ה הַגָּד֖וֹל וְהַנּוֹרָֽא וְהָיָ֗ה"
      lxxAttestedGreekExcerpt := "καὶ ἔσται μετὰ ταῦτα καὶ ἐκχεῶ ἀπὸ τοῦ πνεύματός μου ἐπὶ πᾶσαν σάρκα καὶ προφητεύσουσιν οἱ υἱοὶ ὑμῶν καὶ αἱ θυγατέρες ὑμῶν καὶ οἱ πρεσβύτεροι ὑμῶν ἐνύπνια ἐνυπνιασθήσονται καὶ οἱ νεανίσκοι ὑμῶν ὁράσεις ὄψονται καὶ ἐπὶ τοὺς δούλους καὶ ἐπὶ τὰς δούλας ἐν ταῖς ἡμέραις ἐκείναις ἐκχεῶ ἀπὸ τοῦ πνεύματός μου καὶ δώσω τέρατα ἐν τῷ"
      lxxKeyLemmas := ["Σιών", "αἷμα", "γῆ", "δίδωμι", "δούλη", "δοῦλος", "εἰμί", "εἰς", "εὐαγγελίζω", "θυγάτηρ", "καί", "καθότι", "καπνός", "κύριος", "λέγω", "μέγας", "μετά", "μεταστρέφω", "νεανίσκος", "οὐρανός", "οὗτος", "πνεῦμα", "πρίν", "πρεσβύτερος", "προσκαλέω", "προφητεύω", "πᾶς", "πῦρ", "σάρξ", "σελήνη", "σκότος", "σύ", "σῴζω", "τέρας", "υἱός", "ἀνασῴζω", "ἀπό", "ἀτμίς", "ἄν", "ἐγώ", "ἐκεῖνος", "ἐκχέω", "ἐν", "ἐνυπνιάζομαι", "ἐνύπνιον", "ἐπί", "ἐπικαλέω", "ἐπιφανής", "ἔρχομαι", "ἡμέρα", "ἥλιος", "Ἱερουσαλήμ", "ὁ", "ὁράω", "ὄνομα", "ὄρος", "ὅρασις", "ὅς", "ὅτι"]
      ntAttestedGreekExcerpt? := some "Καὶ ἔσται ἐν ταῖς ἐσχάταις ἡμέραις λέγει ὁ θεός ἐκχεῶ ἀπὸ τοῦ πνεύματός μου ἐπὶ πᾶσαν σάρκα καὶ προφητεύσουσιν οἱ υἱοὶ ὑμῶν καὶ αἱ θυγατέρες ὑμῶν καὶ οἱ νεανίσκοι ὑμῶν ὁράσεις ὄψονται καὶ οἱ πρεσβύτεροι ὑμῶν ἐνυπνίοις ἐνυπνιασθήσονται καί γε ἐπὶ τοὺς δούλους μου καὶ ἐπὶ τὰς δούλας"
      ntKeyLemmas := ["αἷμα", "γέ", "γῆ", "δίδωμι", "δούλη", "δοῦλος", "εἰμί", "εἰς", "θεός", "θυγάτηρ", "κάτω", "καί", "καπνός", "κύριος", "λέγω", "μέγας", "μεταστρέφω", "νεανίσκος", "οὐρανός", "πνεῦμα", "πρίν", "πρεσβύτερος", "προφητεύω", "πᾶς", "πῦρ", "σάρξ", "σελήνη", "σημεῖον", "σκότος", "σύ", "σῴζω", "τέρας", "υἱός", "ἀπό", "ἀτμίς", "ἄνω", "ἐάν", "ἐγώ", "ἐκεῖνος", "ἐκχέω", "ἐν", "ἐνυπνιάζομαι", "ἐνύπνιον", "ἐπί", "ἐπικαλέω", "ἐπιφανής", "ἔρχομαι", "ἔσχατος", "ἡμέρα", "ἤ", "ἥλιος", "ὁ", "ὁράω", "ὄνομα", "ὅρασις", "ὅς"]
      sharedLxxNtLemmas := ["αἷμα", "γῆ", "δίδωμι", "δούλη", "δοῦλος", "εἰμί", "εἰς", "θυγάτηρ", "καί", "καπνός", "κύριος", "λέγω", "μέγας", "μεταστρέφω", "νεανίσκος", "οὐρανός", "πνεῦμα", "πρίν", "πρεσβύτερος", "προφητεύω", "πᾶς", "πῦρ", "σάρξ", "σελήνη", "σκότος", "σύ", "σῴζω", "τέρας", "υἱός", "ἀπό", "ἀτμίς", "ἐγώ", "ἐκεῖνος", "ἐκχέω", "ἐν", "ἐνυπνιάζομαι", "ἐνύπνιον", "ἐπί", "ἐπικαλέω", "ἐπιφανής", "ἔρχομαι", "ἡμέρα", "ἥλιος", "ὁ", "ὁράω", "ὄνομα", "ὅρασις", "ὅς"]
      sharedLxxNtLemmaCount := 48
      qumranOrManuscriptWitnessNote := "MT and LXX align at Joel 3:1-5 (English 2:28-32), with LXX rendering YHWH as kyrios in Joel 3:5; Acts 2:17-21 quotes LXX Joel 3:1-5 extensively across 48 exact shared normalized lemmas while adapting 'after these things' (meta tauta) to 'in the last days'." }
  ]

/-! ## Kernel Record-Table Verification Checks Over Cross-Canonical LXX/MT/NT Tables -/

/-- Record-table verification check over `lxx39BookAlignments` and
`lxxCorpusCoverageSummary`: all 39 protocanonical OT books match
`TreebankMorphologyBridge` in exact canonical order and MT counts, sum to
22960 LXX verses and 479737 primary Greek tokens (reconciling exactly
with all 623693 tokens across 57 Rahlfs 1935 book records),
and mechanically quantify major structural divergences: Jeremiah LXX has strictly
fewer verses than MT (1298 vs 1364, diff -66) and the
strictly lowest Greek-to-Hebrew token ratio (1317 per mille) in the
39-book OT, Exodus LXX is shorter by 50 verses, Daniel OG expands by
+49 verses, and Esther LXX exhibits the strictly highest token ratio
(1911 per mille). -/
theorem lxx39_complete_coverage :
    lxx39BookAlignments.length = 39 ∧
    hasNoDups (lxx39BookAlignments.map LxxBookAlignmentStats.bookName) = true ∧
    lxx39BookAlignments.map LxxBookAlignmentStats.bookName =
      (bookMorphologyStats.filter fun b => b.testament == "OT").map BookMorphologyStat.bookName ∧
    lxx39BookAlignments.foldl (fun acc b => acc + b.mtVerses) 0 = 23213 ∧
    lxx39BookAlignments.foldl (fun acc b => acc + b.mtTokens) 0 = 306785 ∧
    lxx39BookAlignments.foldl (fun acc b => acc + b.lxxVerses) 0 = 22960 ∧
    lxx39BookAlignments.foldl (fun acc b => acc + b.lxxTokens) 0 = 479737 ∧
    lxx39BookAlignments.foldl (fun acc b => acc + b.verseDiff) (0 : Int) = -253 ∧
    (lxx39BookAlignments.all fun b =>
      decide (Int.ofNat b.lxxVerses - Int.ofNat b.mtVerses = b.verseDiff ∧
              Int.ofNat b.lxxTokens - Int.ofNat b.mtTokens = b.tokenDiff ∧
              (b.lxxTokens * 1000) / b.mtTokens = b.lxxToMtTokenPerMille)) = true ∧
    lxxCorpusCoverageSummary.protocanonicalBookCount = 39 ∧
    lxxCorpusCoverageSummary.additionalDeuterocanonicalAndDoubletBookCount = 19 ∧
    lxxCorpusCoverageSummary.totalRahlfsBookNodes = 57 ∧
    lxxCorpusCoverageSummary.protocanonicalLxxTokens +
      lxxCorpusCoverageSummary.additionalBookTokens +
      lxxCorpusCoverageSummary.psalm151Tokens +
      lxxCorpusCoverageSummary.joshuaJudgesParallelBColumnTokens =
      lxxCorpusCoverageSummary.totalRahlfsDatasetTokens ∧
    (lxx39BookAlignments.find? fun b => b.bookName == "Jeremiah").map LxxBookAlignmentStats.lxxVerses = some 1298 ∧
    (lxx39BookAlignments.find? fun b => b.bookName == "Jeremiah").map LxxBookAlignmentStats.mtVerses = some 1364 ∧
    (lxx39BookAlignments.find? fun b => b.bookName == "Jeremiah").map LxxBookAlignmentStats.verseDiff = some (-66) ∧
    (lxx39BookAlignments.find? fun b => b.bookName == "Jeremiah").map (fun b => decide (b.lxxVerses < b.mtVerses)) = some true ∧
    (lxx39BookAlignments.find? fun b => b.bookName == "Jeremiah").map LxxBookAlignmentStats.lxxToMtTokenPerMille = some 1317 ∧
    (lxx39BookAlignments.all fun b => b.bookName == "Jeremiah" || decide (1317 < b.lxxToMtTokenPerMille)) = true ∧
    (lxx39BookAlignments.find? fun b => b.bookName == "Esther").map LxxBookAlignmentStats.lxxToMtTokenPerMille = some 1911 ∧
    (lxx39BookAlignments.all fun b => b.bookName == "Esther" || decide (b.lxxToMtTokenPerMille < 1911)) = true ∧
    (lxx39BookAlignments.find? fun b => b.bookName == "Daniel").map LxxBookAlignmentStats.verseDiff = some 49 ∧
    (lxx39BookAlignments.find? fun b => b.bookName == "Daniel").map (fun b => decide (b.mtVerses < b.lxxVerses)) = some true ∧
    (lxx39BookAlignments.find? fun b => b.bookName == "Exodus").map LxxBookAlignmentStats.verseDiff = some (-50) := by
  decide +kernel

/-- Record-table verification check over `lxxNtLemmaBridges`: all 18 core Greek
theological, moral, and covenant lemmas are strictly attested (count > 0) in BOTH
the 39 protocanonical books of the pre-Christian Greek LXX and the MorphGNT New
Testament, and every overlapping lemma matches `TreebankMorphologyBridge` exactly. -/
theorem lxx_nt_lemma_bridge_complete :
    lxxNtLemmaBridges.length = 18 ∧
    hasNoDups (lxxNtLemmaBridges.map LxxNtLemmaBridge.lemmaGreek) = true ∧
    (lxxNtLemmaBridges.all fun l =>
      decide (l.lxxProto39Count > 0 ∧
              l.lxxProto39DistinctBooks > 0 ∧
              l.lxxProto39Count ≤ l.lxxTotalCorpusCount ∧
              l.ntMorphGntCount > 0 ∧
              l.ntDistinctBooks > 0 ∧
              l.topLxxProto39BookCount > 0 ∧
              l.topLxxProto39BookCount ≤ l.lxxProto39Count) &&
      l.topLxxProto39Book != "") = true ∧
    lxxNtLemmaBridges.foldl (fun acc l => acc + l.lxxProto39Count) 0 = 19950 ∧
    lxxNtLemmaBridges.foldl (fun acc l => acc + l.lxxTotalCorpusCount) 0 = 24696 ∧
    lxxNtLemmaBridges.foldl (fun acc l => acc + l.ntMorphGntCount) 0 = 4453 ∧
    (lxxNtLemmaBridges.all fun l =>
      (match canonLemmaDistributions.find? (fun c => c.lemmaKey == l.lemmaGreek) with
      | none => true
      | some c => decide (c.totalOccurrences = l.ntMorphGntCount ∧ c.distinctBookCount = l.ntDistinctBooks))) = true := by
  decide +kernel

/-- Kernel check on the exact Greek surface inflections of `DIV.04.ISA7.14_MATT1.23`:
LXX Isa 7:14 carries 2sg `καλέσεις` (not `καλέσουσιν`), Matt 1:23 carries 3pl `καλέσουσιν`
(not `καλέσεις`), and both excerpts attest `γαστρὶ`, `ἕξει`, and `παρθένος`. -/
theorem div04_isa714_excerpts_checked :
    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.04.ISA7.14_MATT1.23").map
      (fun d =>
        checkExcerpt5 d.lxxAttestedGreekExcerpt "καλέσεις" "καλέσουσιν" "γαστρὶ" "ἕξει" "παρθένος" &&
        (match d.ntAttestedGreekExcerpt? with
        | some ex => checkExcerpt5 ex "καλέσουσιν" "καλέσεις" "γαστρὶ" "ἕξει" "παρθένος"
        | none => false)) = some true := by
  decide +kernel

/-- Record-table verification check over `mechanicallyVerifiedDivergences`: all 12
MT/LXX/Qumran/NT divergence and quotation anchors carry non-empty mechanically
extracted MT and LXX attestations, all 9 NT-quoted passages carry non-empty NT
excerpts, non-empty normalized NT lemma lists, and exact computed LXX/NT shared
normalized NFC lemma intersections, and diagnostic lexical markers and surface
inflections are verified directly in the extracted tables. -/
theorem lxx_divergences_mechanically_attested :
    (mechanicallyVerifiedDivergences.length = 12 ∧
    hasNoDups (mechanicallyVerifiedDivergences.map MechanicallyVerifiedDivergence.divergenceId) = true ∧
    mechanicallyVerifiedDivergences.countP (fun d => d.ntRef?.isSome) = 9 ∧
    mechanicallyVerifiedDivergences.countP (fun d => d.ntRef?.isNone) = 3 ∧
    (mechanicallyVerifiedDivergences.all fun d =>
      decide (d.mtTokenCount > 0 ∧
              d.lxxTokenCount > 0 ∧
              d.lxxKeyLemmas.length > 0 ∧
              d.sharedLxxNtLemmaCount = d.sharedLxxNtLemmas.length) &&
      hasNoDups d.lxxKeyLemmas &&
      hasNoDups d.ntKeyLemmas &&
      hasNoDups d.sharedLxxNtLemmas &&
      (d.lxxKeyLemmas.flatMap normalizeKoineLemma == d.lxxKeyLemmas) &&
      (d.ntKeyLemmas.flatMap normalizeKoineLemma == d.ntKeyLemmas) &&
      (d.sharedLxxNtLemmas == normalizedSharedLemmas d.lxxKeyLemmas d.ntKeyLemmas) &&
      hasNonSpaceByte d.mtKeyExcerpt &&
      hasNonSpaceByte d.lxxAttestedGreekExcerpt &&
      hasNonSpaceByte d.qumranOrManuscriptWitnessNote &&
      (match d.ntRef?, d.ntAttestedGreekExcerpt? with
      | none, none => decide (d.ntTokenCount = 0 ∧ d.ntKeyLemmas.isEmpty ∧ d.sharedLxxNtLemmaCount = 0)
      | some ref, some ex => hasNonSpaceByte ref && hasNonSpaceByte ex && decide (d.ntTokenCount > 0 ∧ !d.ntKeyLemmas.isEmpty ∧ d.sharedLxxNtLemmaCount > 0)
      | _, _ => false)) = true ∧
    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.01.DEUT32.8").map
      (fun d => d.lxxKeyLemmas.contains "ἄγγελος" && d.lxxKeyLemmas.contains "θεός") = some true ∧
    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.02.PS22.16").map
      (fun d => d.lxxKeyLemmas.contains "ὀρύσσω" && d.lxxKeyLemmas.contains "χείρ" && d.lxxKeyLemmas.contains "πούς" && d.lxxKeyLemmas.contains "ἐγώ" && !d.lxxKeyLemmas.contains "μέ" && !d.lxxKeyLemmas.contains "μου") = some true ∧
    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.03.PS40.6_HEB10.5").map
      (fun d => d.lxxKeyLemmas.contains "ὠτίον" && !d.lxxKeyLemmas.contains "μοι" && d.sharedLxxNtLemmas.contains "καταρτίζω" && d.sharedLxxNtLemmas.contains "θυσία" && d.sharedLxxNtLemmas.contains "ἐγώ" && d.sharedLxxNtLemmaCount == 8) = some true ∧
    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.04.ISA7.14_MATT1.23").map
      (fun d =>
        !d.lxxKeyLemmas.contains "ἕξις" && !d.lxxKeyLemmas.contains "ὑμῖν" &&
        d.lxxKeyLemmas.contains "γαστήρ" && d.lxxKeyLemmas.contains "ἔχω" && d.lxxKeyLemmas.contains "παρθένος" &&
        d.ntKeyLemmas.contains "γαστήρ" && d.ntKeyLemmas.contains "ἔχω" && d.ntKeyLemmas.contains "παρθένος" &&
        d.sharedLxxNtLemmas.contains "γαστήρ" && d.sharedLxxNtLemmas.contains "παρθένος" &&
        d.sharedLxxNtLemmas.contains "ἔχω" && d.sharedLxxNtLemmas.contains "καλέω" &&
        d.sharedLxxNtLemmaCount == 13) = some true ∧
    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.05.ISA53.11").map
      (fun d => d.lxxKeyLemmas.contains "δεικνύω" && d.lxxKeyLemmas.contains "φῶς") = some true ∧
    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.06.JER31.32_HEB8.9").map
      (fun d => !d.lxxKeyLemmas.contains "μου" && d.sharedLxxNtLemmas.contains "ἀμελέω" && d.sharedLxxNtLemmas.contains "διαθήκη" && d.sharedLxxNtLemmas.contains "καί" && d.sharedLxxNtLemmas.contains "ἐγώ" && d.sharedLxxNtLemmaCount == 21) = some true ∧
    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.07.AMOS9.11_ACTS15.16").map
      (fun d => !d.lxxKeyLemmas.contains "Δαβίδ" && !d.lxxKeyLemmas.contains "μου" && d.sharedLxxNtLemmas.contains "ἐκζητέω" && d.sharedLxxNtLemmas.contains "κατάλοιπος" && d.sharedLxxNtLemmas.contains "ἄνθρωπος" && d.sharedLxxNtLemmas.contains "Δαυίδ" && d.sharedLxxNtLemmas.contains "ἐγώ" && d.sharedLxxNtLemmaCount == 23) = some true ∧
    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.08.HAB2.4_ROM1.17_GAL3.11_HEB10.38").map
      (fun d => !d.lxxKeyLemmas.contains "μου" && d.sharedLxxNtLemmas.contains "δίκαιος" && d.sharedLxxNtLemmas.contains "πίστις" && d.sharedLxxNtLemmas.contains "ζάω" && d.sharedLxxNtLemmas.contains "ἐγώ" && d.sharedLxxNtLemmaCount == 14) = some true ∧
    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.09.EXOD3.14_REV1.8").map
      (fun d => !d.lxxKeyLemmas.contains "ἔπω" && !d.lxxKeyLemmas.contains "ἐρέω" && d.sharedLxxNtLemmas.contains "ἐγώ" && d.sharedLxxNtLemmas.contains "εἰμί" && d.sharedLxxNtLemmas.contains "θεός" && d.sharedLxxNtLemmas.contains "λέγω" && d.sharedLxxNtLemmaCount == 6) = some true ∧
    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.10.ISA45.23_PHIL2.10-11").map
      (fun d => !d.lxxKeyLemmas.contains "μου" && !d.lxxKeyLemmas.contains "ἐμοί" && d.sharedLxxNtLemmas.contains "γόνυ" && d.sharedLxxNtLemmas.contains "κάμπτω" && d.sharedLxxNtLemmas.contains "ἐξομολογέω" && d.sharedLxxNtLemmaCount == 9) = some true ∧
    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.11.PS110.1_MARK12.36").map
      (fun d => !d.lxxKeyLemmas.contains "Δαβίδ" && !d.lxxKeyLemmas.contains "ἔπω" && !d.lxxKeyLemmas.contains "μου" && !d.lxxKeyLemmas.contains "σοῦ" && d.sharedLxxNtLemmas.contains "κύριος" && d.sharedLxxNtLemmas.contains "κάθημαι" && d.sharedLxxNtLemmas.contains "Δαυίδ" && d.sharedLxxNtLemmas.contains "λέγω" && d.sharedLxxNtLemmas.contains "ἐγώ" && d.sharedLxxNtLemmas.contains "σύ" && d.sharedLxxNtLemmaCount == 14) = some true ∧
    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.12.JOEL2.28-32_ACTS2.17-21").map
      (fun d => !d.lxxKeyLemmas.contains "μου" && !d.lxxKeyLemmas.contains "ὑμῶν" && !d.lxxKeyLemmas.contains "ἔπω" && !d.lxxKeyLemmas.contains "σώζω" && d.sharedLxxNtLemmas.contains "ἐκχέω" && d.sharedLxxNtLemmas.contains "πνεῦμα" && d.sharedLxxNtLemmas.contains "σάρξ" && d.sharedLxxNtLemmas.contains "ἐγώ" && d.sharedLxxNtLemmas.contains "σύ" && d.sharedLxxNtLemmas.contains "λέγω" && d.sharedLxxNtLemmas.contains "σῴζω" && d.sharedLxxNtLemmaCount == 48) = some true) ∧
    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.04.ISA7.14_MATT1.23").map
      (fun d =>
        checkExcerpt5 d.lxxAttestedGreekExcerpt "καλέσεις" "καλέσουσιν" "γαστρὶ" "ἕξει" "παρθένος" &&
        (match d.ntAttestedGreekExcerpt? with
        | some ex => checkExcerpt5 ex "καλέσουσιν" "καλέσεις" "γαστρὶ" "ἕξει" "παρθένος"
        | none => false)) = some true := by
  exact ⟨by decide +kernel, div04_isa714_excerpts_checked⟩

/-- Kernel check on the Koine Greek lemma normalization table: rule keys are
duplicate-free, every target list is non-empty and maps into the 7 canonical
fixed-point target lemmas, and the audited CenterBLC POS override corrects
LXX Isa 7:14 `ἕξει` from `ἕξις` to `ἔχω`. -/
theorem koine_lemma_normalization_audited :
    hasNoDups (koineLemmaNormalizationRules.map Prod.fst) = true ∧
    (let canonicalTargets := ["ἐγώ", "σύ", "Δαυίδ", "λέγω", "σῴζω", "ἀνασῴζω", "καί"]
     (koineLemmaNormalizationRules.all fun p =>
       !p.2.isEmpty && (p.2.all fun t => canonicalTargets.contains t)) &&
     (canonicalTargets.all fun t => normalizeKoineLemma t == [t])) = true ∧
    normalizeKoineLemma "μου" = ["ἐγώ"] ∧
    normalizeKoineLemma "μοι" = ["ἐγώ"] ∧
    normalizeKoineLemma "σοῦ" = ["σύ"] ∧
    normalizeKoineLemma "ὑμῶν" = ["σύ"] ∧
    normalizeKoineLemma "Δαβίδ" = ["Δαυίδ"] ∧
    normalizeKoineLemma "ἔπω" = ["λέγω"] ∧
    normalizeKoineLemma "σώζω" = ["σῴζω"] ∧
    normalizeKoineLemma "κἀγώ" = ["καί", "ἐγώ"] ∧
    lxxSurfaceLemmaOverrides = [("LXX Isa 7:14", "ἕξει", "ἕξις", "ἔχω")] := by
  decide +kernel

/-- Headline master summary combining all verified LXX/MT/Qumran/NT bridge
invariants into a single kernel-checked theorem. -/
theorem lxx_qumran_bridge_master_summary :
    (lxx39BookAlignments.length = 39 ∧
    lxx39BookAlignments.foldl (fun acc b => acc + b.mtVerses) 0 = 23213 ∧
    lxx39BookAlignments.foldl (fun acc b => acc + b.lxxVerses) 0 = 22960 ∧
    lxx39BookAlignments.foldl (fun acc b => acc + b.lxxTokens) 0 = 479737 ∧
    lxxCorpusCoverageSummary.totalRahlfsDatasetTokens = 623693 ∧
    (lxx39BookAlignments.find? fun b => b.bookName == "Jeremiah").map LxxBookAlignmentStats.verseDiff = some (-66) ∧
    (lxx39BookAlignments.find? fun b => b.bookName == "Daniel").map LxxBookAlignmentStats.verseDiff = some 49 ∧
    lxxNtLemmaBridges.length = 18 ∧
    (lxxNtLemmaBridges.all fun l => decide (l.lxxProto39Count > 0 ∧ l.ntMorphGntCount > 0)) = true ∧
    mechanicallyVerifiedDivergences.length = 12 ∧
    mechanicallyVerifiedDivergences.countP (fun d => d.ntRef?.isSome) = 9 ∧
    (mechanicallyVerifiedDivergences.all fun d =>
      decide (d.mtTokenCount > 0 ∧ d.lxxTokenCount > 0) &&
      (d.sharedLxxNtLemmas == normalizedSharedLemmas d.lxxKeyLemmas d.ntKeyLemmas) &&
      d.lxxAttestedGreekExcerpt != "" &&
      (match d.ntRef?, d.ntAttestedGreekExcerpt? with
      | none, none => decide (d.ntTokenCount = 0 ∧ d.ntKeyLemmas.isEmpty ∧ d.sharedLxxNtLemmaCount = 0)
      | some ref, some ex => ref != "" && ex != "" && decide (d.ntTokenCount > 0 ∧ !d.ntKeyLemmas.isEmpty ∧ d.sharedLxxNtLemmaCount > 0)
      | _, _ => false)) = true ∧
    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.04.ISA7.14_MATT1.23").map
      (fun d =>
        d.lxxKeyLemmas.contains "γαστήρ" && d.ntKeyLemmas.contains "γαστήρ" && d.sharedLxxNtLemmas.contains "γαστήρ" &&
        d.sharedLxxNtLemmas.contains "ἔχω" && d.sharedLxxNtLemmas.contains "παρθένος") = some true) ∧
    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.04.ISA7.14_MATT1.23").map
      (fun d =>
        checkExcerpt5 d.lxxAttestedGreekExcerpt "καλέσεις" "καλέσουσιν" "γαστρὶ" "ἕξει" "παρθένος" &&
        (match d.ntAttestedGreekExcerpt? with
        | some ex => checkExcerpt5 ex "καλέσουσιν" "καλέσεις" "γαστρὶ" "ἕξει" "παρθένος"
        | none => false)) = some true := by
  exact ⟨by decide +kernel, div04_isa714_excerpts_checked⟩

end DDF.Kernel.LxxQumranMorphology
