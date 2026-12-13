import DDF.Sources.Schema
import DDF.Sources.FastCheck
import DDF.Sources.ScriptureOT
import DDF.Sources.ScriptureOTTorahHistory
import DDF.Sources.ScriptureOTWisdomProphets
import DDF.Sources.ScriptureGospelsActs
import DDF.Sources.ScriptureSynopticsExtended
import DDF.Sources.ScriptureJohnActsExtended
import DDF.Sources.ScriptureEpistlesRev
import DDF.Sources.ScripturePaulineExtended
import DDF.Sources.ScriptureCatholicRevExtended
import DDF.Sources.ScriptureCanonicalCompletion
import DDF.Sources.ScriptureExpTorah
import DDF.Sources.ScriptureExpOTHistory
import DDF.Sources.ScriptureExpWisdomPsalms
import DDF.Sources.ScriptureExpMajorProphets
import DDF.Sources.ScriptureExpMinorProphets
import DDF.Sources.ScriptureExpSynoptics
import DDF.Sources.ScriptureExpJohnActs
import DDF.Sources.ScriptureExpEpistlesRev
import DDF.Sources.Empirical
import DDF.Sources.EmpiricalExtended
import DDF.Sources.EmpiricalPublishedTables
import DDF.Sources.EmpiricalHingeCalibrationTables
import DDF.Sources.EmpiricalMultiStudyPools
import DDF.Sources.Historical
import DDF.Sources.HistoricalExtended
import DDF.Sources.HistoricalComparativeCompletion
import DDF.Sources.Premises
import DDF.Sources.PremisesExtended
import DDF.Sources.PhilologyRuledOutReadings
import DDF.Sources.ArchiveScriptureOT
import DDF.Sources.ArchiveScriptureNT
import DDF.Sources.ArchiveLiteratureScience
import DDF.Sources.ArchiveLiteratureApplied
import DDF.Sources.ArchiveLiteratureHumanities

/-!
# DDF Standalone Primary Source Registry Umbrella

Master input registry unifying every source record and interpretive reading
entering the standalone DDF formal kernel:
- **28 Deep Tier-1 primary source registries** (`allDeepSources`, exactly
  `1,279` curated primary anchors spanning original-language Scripture across
  all 66 canonical books, empirical studies with kernel-checked rational bounds,
  historical/patristic/archaeological/comparative witnesses, and explicit
  formal modeling premises).
- **5 Repository Reference Archive registries** (`allArchiveSources`, exactly
  `2,453` normalized bibliographic citations and Scripture reference pointers in
  strict lexicographic order).
- **Combined inventory** (`allSources`, exactly `3,732` unique records).
- **29 interpretive reading registries** (`allReadings`, exactly `2,117`
  `ReadingOption` bridges mapping raw sources to candidate formal parameters,
  including registered Stage 1 philologically ruled-out targets).

## Why Deep Tier-1 is Strictly Separated from the Archive

Deep Tier-1 records (`SourceKind.isDeepTier1 = true`) carry primary-language
texts, lexical entries, checked `RationalInterval` measurements, historical
excerpts, or explicit modeling premises and may feed executable profiles and
theorems. Repository Reference Archive records (`SRC.ARC.*`) record wider
bibliographic provenance only and never masquerade as deeply modeled primary
anchors. Their ID namespaces are separated around the lexicographic pivot
`"SRC.B"`: every archive ID starts with `"SRC.ARC."` (`< "SRC.B"`), while every
Deep Tier-1 ID starts with `"SRC.CC."` or later (`> "SRC.B"`).

## Reading ID Prefix Conventions

Every `ReadingOption.readingId` uses a registry-specific prefix so both human
reviewers and the O(1) bucket classifier immediately know its origin:
- `R.OT.*`, `R.OTTH.*`, `R.OTWP.*`: Old Testament core, Torah/History, and Wisdom/Prophets.
- `R.GA.*`, `R.SYN.*`, `R.JA.*`: Gospels/Acts core, Synoptics extended, and John/Acts extended.
- `R.ER.*`, `R.PAUL.*`, `R.CR.*`: Epistles/Revelation core, Pauline extended, and Catholic/Revelation extended.
- `R.CC.*`: Canonical completion anchors covering remaining books across both Testaments.
- `R.SE1.*` through `R.SE8.*`: Eight canonical Scripture expansion modules (Torah, OT History, Wisdom/Psalms, Major Prophets, Minor Prophets, Synoptics, John/Acts, Epistles/Revelation).
- `R.HIS.*`, `R.HISX.*`, `R.HISC.*`: Historical, patristic, archaeological, and comparative witnesses.
- `R.EMP.*`, `R.EMPX.*`, `R.EMPP.*`, `R.EMPH.*`, `R.EMPM.*`: Empirical datasets, extended studies, published tables, Hinge calibration tables, and multi-study pools.
- `R.PREM.*`, `R.PREMX.*`: Explicit philosophical, logical, governance, and probabilistic modeling premises.
- `R.PHIL.*`: Registered philologically ruled-out reading targets audited in Stage 1 dossiers.

## How the O(1) Prefix Buckets Work

Naively proving global duplicate-freedom (`List.Nodup`) across 1,279 source IDs
or 2,117 reading IDs takes quadratic `O(N^2)` kernel work. Instead,
`deepSourceBucket` (buckets `0..27`) and `readingBucket` (buckets `0..28`)
inspect the leading raw UTF-8 bytes of each ID directly via `Nat.beq` (avoiding
Lean string-literal reduction overhead) in O(1) time. Each sub-registry proves
its own local `Nodup` and shows every ID falls into its assigned bucket; since
distinct buckets cannot collide (`nodup_flatten_of_distinct_buckets`), global
uniqueness follows in linear time! Likewise, `allArchiveSources` proves global
uniqueness in linear time by checking strict lexicographic order across the 4
adjacent boundary joins of its 5 pre-sorted archive modules.
-/

namespace DDF.Sources

/-! ## Master Registry Concatenations -/

/-- All 28 Deep Tier-1 primary source registries concatenated into one master
list (exactly `1,279` records verified by `master_source_counts`). -/
def allDeepSources : List SourceRecord :=
  otScriptureSources ++
  otTorahHistorySources ++
  otWisdomProphetsSources ++
  gospelsActsSources ++
  synopticsExtendedSources ++
  johnActsExtendedSources ++
  epistlesRevSources ++
  paulineExtendedSources ++
  catholicRevExtendedSources ++
  empiricalSources ++
  empiricalExtendedSources ++
  historicalSources ++
  historicalExtendedSources ++
  premiseSources ++
  premiseExtendedSources ++
  canonicalCompletionSources ++
  historicalComparativeSources ++
  se1TorahSources ++
  se2OTHistorySources ++
  se3WisdomPsalmsSources ++
  se4MajorProphetsSources ++
  se5MinorProphetsSources ++
  se6SynopticsSources ++
  se7JohnActsSources ++
  se8EpistlesRevSources ++
  empiricalPublishedSources ++
  empiricalHingeCalibrationSources ++
  empiricalMultiStudySources

/-- All 5 separately typed Repository Reference Archive registries ordered in
strict lexicographic prefix order (`SRC.ARC.APP.` < `SRC.ARC.HUM.` <
`SRC.ARC.NT.` < `SRC.ARC.OT.` < `SRC.ARC.SCI.`, totaling `2,453` records). -/
def allArchiveSources : List SourceRecord :=
  archiveLiteratureAppliedSources ++
  archiveLiteratureHumanitiesSources ++
  archiveScriptureNTSources ++
  archiveScriptureOTSources ++
  archiveLiteratureScienceSources

/-- Combined inventory across both Deep Tier-1 primary sources (`1,279`) and the
separately typed Repository Reference Archive (`2,453`), totaling `3,732` records. -/
def allSources : List SourceRecord :=
  allDeepSources ++ allArchiveSources

/-- Complete master list of all `2,117` interpretive reading bridges across all
29 reading registries (including registered Stage 1 philologically ruled-out
reading targets in `philologyRuledOutReadings`). -/
def allReadings : List ReadingOption :=
  otScriptureReadings ++
  otTorahHistoryReadings ++
  otWisdomProphetsReadings ++
  gospelsActsReadings ++
  synopticsExtendedReadings ++
  johnActsExtendedReadings ++
  epistlesRevReadings ++
  paulineExtendedReadings ++
  catholicRevExtendedReadings ++
  empiricalReadings ++
  empiricalExtendedReadings ++
  historicalReadings ++
  historicalExtendedReadings ++
  premiseReadings ++
  premiseExtendedReadings ++
  canonicalCompletionReadings ++
  historicalComparativeReadings ++
  se1TorahReadings ++
  se2OTHistoryReadings ++
  se3WisdomPsalmsReadings ++
  se4MajorProphetsReadings ++
  se5MinorProphetsReadings ++
  se6SynopticsReadings ++
  se7JohnActsReadings ++
  se8EpistlesRevReadings ++
  philologyRuledOutReadings ++
  empiricalPublishedReadings ++
  empiricalHingeCalibrationReadings ++
  empiricalMultiStudyReadings

/-! ## Uniqueness and Strict-Ordering Helper Lemmas -/

/-- Lift the executable boolean `listNoDups` check to propositional `List.Nodup`. -/
private theorem listNoDups_nodup : ∀ {xs : List String}, listNoDups xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [listNoDups, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnot : x ∉ xs := fun hmem => by
      have hc : xs.contains x = true := List.contains_iff_mem.mpr hmem
      rw [h.1] at hc
      exact nomatch hc
    exact List.nodup_cons.mpr ⟨hnot, listNoDups_nodup h.2⟩

private theorem nodup_of_sourceIdsValid {xs : List SourceRecord}
    (h : sourceIdsValid xs = true) : (xs.map SourceRecord.id).Nodup := by
  simp only [sourceIdsValid, Bool.and_eq_true] at h
  exact listNoDups_nodup h.2

private theorem nodup_of_readingsValid {s : List SourceRecord} {r : List ReadingOption}
    (h : readingsValid s r = true) : (r.map ReadingOption.readingId).Nodup := by
  simp only [readingsValid, Bool.and_eq_true] at h
  exact listNoDups_nodup h.2

private theorem isSortedStrict_of_sourceIdsSortedValid {xs : List SourceRecord}
    (h : sourceIdsSortedValid xs = true) : isSortedStrict (xs.map SourceRecord.id) = true := by
  simp only [sourceIdsSortedValid, Bool.and_eq_true] at h
  exact h.2

private theorem isSortedStrict_append :
    ∀ {xs ys : List String},
      isSortedStrict xs = true →
      isSortedStrict ys = true →
      (∀ a, xs.getLast? = some a → ∀ b, ys.head? = some b → compare a b = .lt) →
      isSortedStrict (xs ++ ys) = true
  | [], ys, _, hy, _ => hy
  | [x], [], _, _, _ => by simp [isSortedStrict]
  | [x], y :: ys, _, hy, hjoin => by
    have hxy : compare x y = .lt := hjoin x rfl y rfl
    simp [isSortedStrict, hxy, hy]
  | x :: x' :: xs, ys, hx, hy, hjoin => by
    simp only [isSortedStrict, Bool.and_eq_true, beq_iff_eq] at hx
    have hjoin' : ∀ a, (x' :: xs).getLast? = some a → ∀ b, ys.head? = some b → compare a b = .lt := by
      intro a ha b hb
      exact hjoin a (by simpa [List.getLast?_cons_cons] using ha) b hb
    have htail := isSortedStrict_append hx.2 hy hjoin'
    simpa [List.cons_append, isSortedStrict, hx.1] using htail

private theorem head?_append_left {α : Type*} {xs ys : List α} (h : xs ≠ []) :
    (xs ++ ys).head? = xs.head? := by
  cases xs with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

private theorem getLast?_append_right {α : Type*} {xs ys : List α} (h : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil =>
      cases ys with
      | nil => exact absurd rfl h
      | cons b bs => rfl
    | cons a' as' =>
      simpa [List.cons_append, List.getLast?_cons_cons] using ih

private theorem mem_lt_of_sorted_last_lt :
    ∀ {xs : List String} {bound : String},
      isSortedStrict xs = true →
      (∀ a, xs.getLast? = some a → compare a bound = .lt) →
      ∀ x ∈ xs, compare x bound = .lt
  | [], _, _, _, _, hmem => nomatch hmem
  | [a], bound, _, hlast, x, hmem => by
    have hx : x = a := List.mem_singleton.mp hmem
    subst hx
    exact hlast x rfl
  | a :: b :: rest, bound, hsort, hlast, x, hmem => by
    simp only [isSortedStrict, Bool.and_eq_true, beq_iff_eq] at hsort
    have hlast' : ∀ c, (b :: rest).getLast? = some c → compare c bound = .lt := fun c hc =>
      hlast c (by simpa [List.getLast?_cons_cons] using hc)
    have hrec := mem_lt_of_sorted_last_lt hsort.2 hlast'
    cases List.mem_cons.mp hmem with
    | inl heq =>
      subst heq
      exact Std.TransCmp.lt_trans hsort.1 (hrec b (List.mem_cons_self ..))
    | inr htail => exact hrec x htail

/-! ## O(1) UTF-8 Byte Prefix Bucket Classifiers

To verify global duplicate-freedom across 1,279 Deep Tier-1 source IDs and
2,117 reading IDs in linear kernel time, the two classifiers below inspect only
the leading UTF-8 bytes of an ID using raw `Nat.beq` comparisons (avoiding Lean
kernel overhead from `String.startsWith` and string-literal pattern matching).

ASCII code reference for the byte literals below:
- `46 = '.'`, `49..56 = '1'..'8'`
- `65 = 'A'`, `67 = 'C'`, `69 = 'E'`, `71 = 'G'`, `72 = 'H'`, `73 = 'I'`,
  `74 = 'J'`, `75 = 'K'`, `76 = 'L'`, `77 = 'M'`, `78 = 'N'`, `79 = 'O'`,
  `80 = 'P'`, `82 = 'R'`, `83 = 'S'`, `84 = 'T'`, `85 = 'U'`, `87 = 'W'`,
  `89 = 'Y'`.
-/

/-- Fast raw byte-to-ASCII-code equality check used by `deepSourceBucket` and
`readingBucket` during `decide +kernel` proofs. -/
private abbrev bEq (b : UInt8) (n : Nat) : Bool := Nat.beq b.toNat n

/-- Map ASCII digit byte `'1'`..`'8'` (`49..56`) to Scripture expansion buckets
`17..24` (`se1Torah` through `se8EpistlesRev`), or sentinel `99` otherwise. -/
private def seDigitByteBucket (b : UInt8) : Nat :=
  let n := b.toNat
  if Nat.beq n 49 then 17
  else if Nat.beq n 50 then 18
  else if Nat.beq n 51 then 19
  else if Nat.beq n 52 then 20
  else if Nat.beq n 53 then 21
  else if Nat.beq n 54 then 22
  else if Nat.beq n 55 then 23
  else if Nat.beq n 56 then 24
  else 99

/-- O(1) zero-literal-pattern UTF-8 byte bucket classifier mapping every Deep
Tier-1 `SourceRecord.id` prefix to its unique registry bucket `0..27` (or `99`
if unmatched):
- `0`: `SRC.OT.*` (core OT); `1`: `SRC.OT.TH.*`; `2`: `SRC.OT.WP.*`
- `3`: `SRC.NT.{MATT,MARK,LUKE,JOHN,ACTS}.*`; `4`: `SRC.NT.SYN.*`;
  `5`: `SRC.NT.JA.*`; `6`: `SRC.NT.*` (core Epistles/Rev);
  `7`: `SRC.NT.PAUL.*`; `8`: `SRC.NT.CR.*`
- `9`: `SRC.EMP.*`; `10`: `SRC.EMPX.*`; `25`: `SRC.EMPP.*`;
  `26`: `SRC.EMPH.*`; `27`: `SRC.EMPM.*`
- `11`: `SRC.HIS.*`; `12`: `SRC.HISX.*`; `16`: `SRC.HISC.*`
- `13`: `SRC.PREM.*`; `14`: `SRC.PREMX.*`
- `15`: `SRC.CC.*` (canonical completion)
- `17..24`: `SRC.SE1.*` through `SRC.SE8.*` (eight Scripture expansion modules). -/
def deepSourceBucket (id : String) : Nat :=
  match id.toByteArray.data.toList with
  | c0 :: c1 :: c2 :: c3 :: rest =>
    if bEq c0 83 && bEq c1 82 && bEq c2 67 && bEq c3 46 then
      match rest with
      | a :: b :: r =>
        if bEq a 79 && bEq b 84 then
          match r with
          | d :: x :: y :: e :: _ =>
            if bEq d 46 && bEq x 84 && bEq y 72 && bEq e 46 then 1
            else if bEq d 46 && bEq x 87 && bEq y 80 && bEq e 46 then 2
            else if bEq d 46 then 0 else 99
          | d :: _ => if bEq d 46 then 0 else 99
          | _ => 99
        else if bEq a 78 && bEq b 84 then
          match r with
          | d :: rest2 =>
            if bEq d 46 then
              match rest2 with
              | x0 :: x1 :: x2 :: x3 :: x4 :: _ =>
                if bEq x0 83 && bEq x1 89 && bEq x2 78 && bEq x3 46 then 4
                else if bEq x0 74 && bEq x1 65 && bEq x2 46 then 5
                else if bEq x0 67 && bEq x1 82 && bEq x2 46 then 8
                else if bEq x0 80 && bEq x1 65 && bEq x2 85 && bEq x3 76 && bEq x4 46 then 7
                else if bEq x0 77 && bEq x1 65 && bEq x2 84 && bEq x3 84 && bEq x4 46 then 3
                else if bEq x0 77 && bEq x1 65 && bEq x2 82 && bEq x3 75 && bEq x4 46 then 3
                else if bEq x0 76 && bEq x1 85 && bEq x2 75 && bEq x3 69 && bEq x4 46 then 3
                else if bEq x0 74 && bEq x1 79 && bEq x2 72 && bEq x3 78 && bEq x4 46 then 3
                else if bEq x0 65 && bEq x1 67 && bEq x2 84 && bEq x3 83 && bEq x4 46 then 3
                else 6
              | x0 :: x1 :: x2 :: _ =>
                if bEq x0 74 && bEq x1 65 && bEq x2 46 then 5
                else if bEq x0 67 && bEq x1 82 && bEq x2 46 then 8
                else 6
              | _ => 6
            else 99
          | _ => 99
        else if bEq a 69 && bEq b 77 then
          match r with
          | p :: d :: e :: _ =>
            if bEq p 80 && bEq d 46 then 9
            else if bEq p 80 && bEq d 88 && bEq e 46 then 10
            else if bEq p 80 && bEq d 80 && bEq e 46 then 25
            else if bEq p 80 && bEq d 72 && bEq e 46 then 26
            else if bEq p 80 && bEq d 77 && bEq e 46 then 27
            else 99
          | p :: d :: _ => if bEq p 80 && bEq d 46 then 9 else 99
          | _ => 99
        else if bEq a 72 && bEq b 73 then
          match r with
          | s :: d :: e :: _ =>
            if bEq s 83 && bEq d 46 then 11
            else if bEq s 83 && bEq d 88 && bEq e 46 then 12
            else if bEq s 83 && bEq d 67 && bEq e 46 then 16
            else 99
          | s :: d :: _ => if bEq s 83 && bEq d 46 then 11 else 99
          | _ => 99
        else if bEq a 80 && bEq b 82 then
          match r with
          | e :: m :: d :: f :: _ =>
            if bEq e 69 && bEq m 77 && bEq d 46 then 13
            else if bEq e 69 && bEq m 77 && bEq d 88 && bEq f 46 then 14
            else 99
          | e :: m :: d :: _ => if bEq e 69 && bEq m 77 && bEq d 46 then 13 else 99
          | _ => 99
        else if bEq a 67 && bEq b 67 then
          match r with
          | d :: _ => if bEq d 46 then 15 else 99
          | _ => 99
        else if bEq a 83 && bEq b 69 then
          match r with
          | c :: d :: _ => if bEq d 46 then seDigitByteBucket c else 99
          | _ => 99
        else 99
      | _ => 99
    else 99
  | _ => 99

/-- O(1) zero-literal-pattern UTF-8 byte bucket classifier mapping every
`ReadingOption.readingId` prefix to its unique registry bucket `0..28` (or `99`
if unmatched):
- `0`: `R.OT.*`; `1`: `R.OTTH.*`; `2`: `R.OTWP.*`
- `3`: `R.GA.*`; `4`: `R.SYN.*`; `5`: `R.JA.*`
- `6`: `R.ER.*`; `7`: `R.PAUL.*`; `8`: `R.CR.*`
- `9`: `R.EMP.*`; `10`: `R.EMPX.*`; `26`: `R.EMPP.*`; `27`: `R.EMPH.*`; `28`: `R.EMPM.*`
- `11`: `R.HIS.*`; `12`: `R.HISX.*`; `16`: `R.HISC.*`
- `13`: `R.PREM.*`; `14`: `R.PREMX.*`
- `15`: `R.CC.*` (canonical completion)
- `17..24`: `R.SE1.*` through `R.SE8.*` (eight Scripture expansion modules)
- `25`: `R.PHIL.*` (registered Stage 1 philologically ruled-out targets). -/
def readingBucket (id : String) : Nat :=
  match id.toByteArray.data.toList with
  | c0 :: c1 :: rest =>
    if bEq c0 82 && bEq c1 46 then
      match rest with
      | a :: b :: r =>
        if bEq a 79 && bEq b 84 then
          match r with
          | d :: x :: y :: _ =>
            if bEq d 46 then 0
            else if bEq d 84 && bEq x 72 && bEq y 46 then 1
            else if bEq d 87 && bEq x 80 && bEq y 46 then 2
            else 99
          | d :: _ => if bEq d 46 then 0 else 99
          | _ => 99
        else if bEq a 71 && bEq b 65 then
          match r with
          | d :: _ => if bEq d 46 then 3 else 99
          | _ => 99
        else if bEq a 83 && bEq b 89 then
          match r with
          | n :: d :: _ => if bEq n 78 && bEq d 46 then 4 else 99
          | _ => 99
        else if bEq a 83 && bEq b 69 then
          match r with
          | c :: d :: _ => if bEq d 46 then seDigitByteBucket c else 99
          | _ => 99
        else if bEq a 74 && bEq b 65 then
          match r with
          | d :: _ => if bEq d 46 then 5 else 99
          | _ => 99
        else if bEq a 69 && bEq b 82 then
          match r with
          | d :: _ => if bEq d 46 then 6 else 99
          | _ => 99
        else if bEq a 69 && bEq b 77 then
          match r with
          | p :: d :: e :: _ =>
            if bEq p 80 && bEq d 46 then 9
            else if bEq p 80 && bEq d 88 && bEq e 46 then 10
            else if bEq p 80 && bEq d 80 && bEq e 46 then 26
            else if bEq p 80 && bEq d 72 && bEq e 46 then 27
            else if bEq p 80 && bEq d 77 && bEq e 46 then 28
            else 99
          | p :: d :: _ => if bEq p 80 && bEq d 46 then 9 else 99
          | _ => 99
        else if bEq a 80 && bEq b 65 then
          match r with
          | u :: l :: d :: _ => if bEq u 85 && bEq l 76 && bEq d 46 then 7 else 99
          | _ => 99
        else if bEq a 80 && bEq b 72 then
          match r with
          | i :: l :: d :: _ => if bEq i 73 && bEq l 76 && bEq d 46 then 25 else 99
          | _ => 99
        else if bEq a 80 && bEq b 82 then
          match r with
          | e :: m :: d :: f :: _ =>
            if bEq e 69 && bEq m 77 && bEq d 46 then 13
            else if bEq e 69 && bEq m 77 && bEq d 88 && bEq f 46 then 14
            else 99
          | e :: m :: d :: _ => if bEq e 69 && bEq m 77 && bEq d 46 then 13 else 99
          | _ => 99
        else if bEq a 67 && bEq b 82 then
          match r with
          | d :: _ => if bEq d 46 then 8 else 99
          | _ => 99
        else if bEq a 67 && bEq b 67 then
          match r with
          | d :: _ => if bEq d 46 then 15 else 99
          | _ => 99
        else if bEq a 72 && bEq b 73 then
          match r with
          | s :: d :: e :: _ =>
            if bEq s 83 && bEq d 46 then 11
            else if bEq s 83 && bEq d 88 && bEq e 46 then 12
            else if bEq s 83 && bEq d 67 && bEq e 46 then 16
            else 99
          | s :: d :: _ => if bEq s 83 && bEq d 46 then 11 else 99
          | _ => 99
        else 99
      | _ => 99
    else 99
  | _ => 99

/-! ## Bucket Disjointness and Global Uniqueness Proofs

The key theorem `nodup_flatten_of_distinct_buckets` proves that if every
sub-registry `g.2` is locally duplicate-free and maps uniformly under `f` to a
distinct bucket index `g.1`, then flattening all sub-registries is globally
`Nodup`. This avoids quadratic cross-module comparisons across thousands of IDs.
-/

/-- Generic bucket-disjointness theorem: concatenating locally duplicate-free
groups whose elements all hash to pairwise-distinct bucket keys produces a
globally duplicate-free flat list. -/
private theorem nodup_flatten_of_distinct_buckets (f : String → Nat) :
    ∀ (groups : List (Nat × List String)),
      (groups.map Prod.fst).Nodup →
      (∀ g ∈ groups, g.2.Nodup ∧ g.2.all (fun x => f x == g.1) = true) →
      (groups.flatMap Prod.snd).Nodup
  | [], _, _ => List.nodup_nil
  | (k, xs) :: rest, hkeys, hall => by
    simp only [List.flatMap_cons]
    have hkeyHead : k ∉ rest.map Prod.fst := (List.nodup_cons.mp hkeys).1
    have hkeyTail : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hkeys).2
    have hxs := hall (k, xs) (List.mem_cons_self ..)
    have hrest := nodup_flatten_of_distinct_buckets f rest hkeyTail
      (fun g hg => hall g (List.mem_cons_of_mem _ hg))
    refine List.nodup_append.mpr ⟨hxs.1, hrest, ?_⟩
    intro x hx y hy hxy
    subst hxy
    have hfx : f x = k := by
      have := List.all_eq_true.mp hxs.2 x hx
      simpa using this
    obtain ⟨⟨k', ys⟩, hmem, hy'⟩ := List.mem_flatMap.mp hy
    have hys := hall (k', ys) (List.mem_cons_of_mem _ hmem)
    have hfy : f x = k' := by
      have := List.all_eq_true.mp hys.2 x hy'
      simpa using this
    have hk : k = k' := hfx.symm.trans hfy
    subst hk
    exact hkeyHead (List.mem_map.mpr ⟨(k, ys), hmem, rfl⟩)

private def deepSourceGroups : List (Nat × List String) :=
  [ (0, otScriptureSources.map SourceRecord.id)
  , (1, otTorahHistorySources.map SourceRecord.id)
  , (2, otWisdomProphetsSources.map SourceRecord.id)
  , (3, gospelsActsSources.map SourceRecord.id)
  , (4, synopticsExtendedSources.map SourceRecord.id)
  , (5, johnActsExtendedSources.map SourceRecord.id)
  , (6, epistlesRevSources.map SourceRecord.id)
  , (7, paulineExtendedSources.map SourceRecord.id)
  , (8, catholicRevExtendedSources.map SourceRecord.id)
  , (9, empiricalSources.map SourceRecord.id)
  , (10, empiricalExtendedSources.map SourceRecord.id)
  , (11, historicalSources.map SourceRecord.id)
  , (12, historicalExtendedSources.map SourceRecord.id)
  , (13, premiseSources.map SourceRecord.id)
  , (14, premiseExtendedSources.map SourceRecord.id)
  , (15, canonicalCompletionSources.map SourceRecord.id)
  , (16, historicalComparativeSources.map SourceRecord.id)
  , (17, se1TorahSources.map SourceRecord.id)
  , (18, se2OTHistorySources.map SourceRecord.id)
  , (19, se3WisdomPsalmsSources.map SourceRecord.id)
  , (20, se4MajorProphetsSources.map SourceRecord.id)
  , (21, se5MinorProphetsSources.map SourceRecord.id)
  , (22, se6SynopticsSources.map SourceRecord.id)
  , (23, se7JohnActsSources.map SourceRecord.id)
  , (24, se8EpistlesRevSources.map SourceRecord.id)
  , (25, empiricalPublishedSources.map SourceRecord.id)
  , (26, empiricalHingeCalibrationSources.map SourceRecord.id)
  , (27, empiricalMultiStudySources.map SourceRecord.id)
  ]

private def readingGroups : List (Nat × List String) :=
  [ (0, otScriptureReadings.map ReadingOption.readingId)
  , (1, otTorahHistoryReadings.map ReadingOption.readingId)
  , (2, otWisdomProphetsReadings.map ReadingOption.readingId)
  , (3, gospelsActsReadings.map ReadingOption.readingId)
  , (4, synopticsExtendedReadings.map ReadingOption.readingId)
  , (5, johnActsExtendedReadings.map ReadingOption.readingId)
  , (6, epistlesRevReadings.map ReadingOption.readingId)
  , (7, paulineExtendedReadings.map ReadingOption.readingId)
  , (8, catholicRevExtendedReadings.map ReadingOption.readingId)
  , (9, empiricalReadings.map ReadingOption.readingId)
  , (10, empiricalExtendedReadings.map ReadingOption.readingId)
  , (11, historicalReadings.map ReadingOption.readingId)
  , (12, historicalExtendedReadings.map ReadingOption.readingId)
  , (13, premiseReadings.map ReadingOption.readingId)
  , (14, premiseExtendedReadings.map ReadingOption.readingId)
  , (15, canonicalCompletionReadings.map ReadingOption.readingId)
  , (16, historicalComparativeReadings.map ReadingOption.readingId)
  , (17, se1TorahReadings.map ReadingOption.readingId)
  , (18, se2OTHistoryReadings.map ReadingOption.readingId)
  , (19, se3WisdomPsalmsReadings.map ReadingOption.readingId)
  , (20, se4MajorProphetsReadings.map ReadingOption.readingId)
  , (21, se5MinorProphetsReadings.map ReadingOption.readingId)
  , (22, se6SynopticsReadings.map ReadingOption.readingId)
  , (23, se7JohnActsReadings.map ReadingOption.readingId)
  , (24, se8EpistlesRevReadings.map ReadingOption.readingId)
  , (25, philologyRuledOutReadings.map ReadingOption.readingId)
  , (26, empiricalPublishedReadings.map ReadingOption.readingId)
  , (27, empiricalHingeCalibrationReadings.map ReadingOption.readingId)
  , (28, empiricalMultiStudyReadings.map ReadingOption.readingId)
  ]

private theorem allDeepSources_map_eq :
    allDeepSources.map SourceRecord.id = deepSourceGroups.flatMap Prod.snd := by
  simp [allDeepSources, deepSourceGroups, List.map_append, List.append_assoc]

private theorem allReadings_map_eq :
    allReadings.map ReadingOption.readingId = readingGroups.flatMap Prod.snd := by
  simp [allReadings, readingGroups, List.map_append, List.append_assoc]

private theorem deepSourceGroups_buckets_and_sep_0 : (otScriptureSources.map SourceRecord.id).all (fun x => deepSourceBucket x == 0 && compare "SRC.B" x == .lt) = true := by decide +kernel
private theorem deepSourceGroups_buckets_and_sep_1 : (otTorahHistorySources.map SourceRecord.id).all (fun x => deepSourceBucket x == 1 && compare "SRC.B" x == .lt) = true := by decide +kernel
private theorem deepSourceGroups_buckets_and_sep_2 : (otWisdomProphetsSources.map SourceRecord.id).all (fun x => deepSourceBucket x == 2 && compare "SRC.B" x == .lt) = true := by decide +kernel
private theorem deepSourceGroups_buckets_and_sep_3 : (gospelsActsSources.map SourceRecord.id).all (fun x => deepSourceBucket x == 3 && compare "SRC.B" x == .lt) = true := by decide +kernel
private theorem deepSourceGroups_buckets_and_sep_4 : (synopticsExtendedSources.map SourceRecord.id).all (fun x => deepSourceBucket x == 4 && compare "SRC.B" x == .lt) = true := by decide +kernel
private theorem deepSourceGroups_buckets_and_sep_5 : (johnActsExtendedSources.map SourceRecord.id).all (fun x => deepSourceBucket x == 5 && compare "SRC.B" x == .lt) = true := by decide +kernel
private theorem deepSourceGroups_buckets_and_sep_6 : (epistlesRevSources.map SourceRecord.id).all (fun x => deepSourceBucket x == 6 && compare "SRC.B" x == .lt) = true := by decide +kernel
private theorem deepSourceGroups_buckets_and_sep_7 : (paulineExtendedSources.map SourceRecord.id).all (fun x => deepSourceBucket x == 7 && compare "SRC.B" x == .lt) = true := by decide +kernel
private theorem deepSourceGroups_buckets_and_sep_8 : (catholicRevExtendedSources.map SourceRecord.id).all (fun x => deepSourceBucket x == 8 && compare "SRC.B" x == .lt) = true := by decide +kernel
private theorem deepSourceGroups_buckets_and_sep_9 : (empiricalSources.map SourceRecord.id).all (fun x => deepSourceBucket x == 9 && compare "SRC.B" x == .lt) = true := by decide +kernel
private theorem deepSourceGroups_buckets_and_sep_10 : (empiricalExtendedSources.map SourceRecord.id).all (fun x => deepSourceBucket x == 10 && compare "SRC.B" x == .lt) = true := by decide +kernel
private theorem deepSourceGroups_buckets_and_sep_11 : (historicalSources.map SourceRecord.id).all (fun x => deepSourceBucket x == 11 && compare "SRC.B" x == .lt) = true := by decide +kernel
private theorem deepSourceGroups_buckets_and_sep_12 : (historicalExtendedSources.map SourceRecord.id).all (fun x => deepSourceBucket x == 12 && compare "SRC.B" x == .lt) = true := by decide +kernel
private theorem deepSourceGroups_buckets_and_sep_13 : (premiseSources.map SourceRecord.id).all (fun x => deepSourceBucket x == 13 && compare "SRC.B" x == .lt) = true := by decide +kernel
private theorem deepSourceGroups_buckets_and_sep_14 : (premiseExtendedSources.map SourceRecord.id).all (fun x => deepSourceBucket x == 14 && compare "SRC.B" x == .lt) = true := by decide +kernel
private theorem deepSourceGroups_buckets_and_sep_15 : (canonicalCompletionSources.map SourceRecord.id).all (fun x => deepSourceBucket x == 15 && compare "SRC.B" x == .lt) = true := by decide +kernel
private theorem deepSourceGroups_buckets_and_sep_16 : (historicalComparativeSources.map SourceRecord.id).all (fun x => deepSourceBucket x == 16 && compare "SRC.B" x == .lt) = true := by decide +kernel
private theorem deepSourceGroups_buckets_and_sep_17 : (se1TorahSources.map SourceRecord.id).all (fun x => deepSourceBucket x == 17 && compare "SRC.B" x == .lt) = true := by decide +kernel
private theorem deepSourceGroups_buckets_and_sep_18 : (se2OTHistorySources.map SourceRecord.id).all (fun x => deepSourceBucket x == 18 && compare "SRC.B" x == .lt) = true := by decide +kernel
private theorem deepSourceGroups_buckets_and_sep_19 : (se3WisdomPsalmsSources.map SourceRecord.id).all (fun x => deepSourceBucket x == 19 && compare "SRC.B" x == .lt) = true := by decide +kernel
private theorem deepSourceGroups_buckets_and_sep_20 : (se4MajorProphetsSources.map SourceRecord.id).all (fun x => deepSourceBucket x == 20 && compare "SRC.B" x == .lt) = true := by decide +kernel
private theorem deepSourceGroups_buckets_and_sep_21 : (se5MinorProphetsSources.map SourceRecord.id).all (fun x => deepSourceBucket x == 21 && compare "SRC.B" x == .lt) = true := by decide +kernel
private theorem deepSourceGroups_buckets_and_sep_22 : (se6SynopticsSources.map SourceRecord.id).all (fun x => deepSourceBucket x == 22 && compare "SRC.B" x == .lt) = true := by decide +kernel
private theorem deepSourceGroups_buckets_and_sep_23 : (se7JohnActsSources.map SourceRecord.id).all (fun x => deepSourceBucket x == 23 && compare "SRC.B" x == .lt) = true := by decide +kernel
private theorem deepSourceGroups_buckets_and_sep_24 : (se8EpistlesRevSources.map SourceRecord.id).all (fun x => deepSourceBucket x == 24 && compare "SRC.B" x == .lt) = true := by decide +kernel
private theorem deepSourceGroups_buckets_and_sep_25 : (empiricalPublishedSources.map SourceRecord.id).all (fun x => deepSourceBucket x == 25 && compare "SRC.B" x == .lt) = true := by decide +kernel
private theorem deepSourceGroups_buckets_and_sep_26 : (empiricalHingeCalibrationSources.map SourceRecord.id).all (fun x => deepSourceBucket x == 26 && compare "SRC.B" x == .lt) = true := by decide +kernel
private theorem deepSourceGroups_buckets_and_sep_27 : (empiricalMultiStudySources.map SourceRecord.id).all (fun x => deepSourceBucket x == 27 && compare "SRC.B" x == .lt) = true := by decide +kernel

private theorem all_fst_of_and {xs : List String} {p q : String → Bool}
    (h : xs.all (fun x => p x && q x) = true) : xs.all p = true := by
  simp only [List.all_eq_true, Bool.and_eq_true] at h ⊢
  exact fun x hx => (h x hx).1

private theorem all_snd_of_and {xs : List String} {p q : String → Bool}
    (h : xs.all (fun x => p x && q x) = true) : xs.all q = true := by
  simp only [List.all_eq_true, Bool.and_eq_true] at h ⊢
  exact fun x hx => (h x hx).2

private theorem deepSourceGroups_buckets_ok :
    deepSourceGroups.all (fun g => g.2.all (fun x => deepSourceBucket x == g.1)) = true := by
  simp only [deepSourceGroups, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨all_fst_of_and deepSourceGroups_buckets_and_sep_0,
    all_fst_of_and deepSourceGroups_buckets_and_sep_1,
    all_fst_of_and deepSourceGroups_buckets_and_sep_2,
    all_fst_of_and deepSourceGroups_buckets_and_sep_3,
    all_fst_of_and deepSourceGroups_buckets_and_sep_4,
    all_fst_of_and deepSourceGroups_buckets_and_sep_5,
    all_fst_of_and deepSourceGroups_buckets_and_sep_6,
    all_fst_of_and deepSourceGroups_buckets_and_sep_7,
    all_fst_of_and deepSourceGroups_buckets_and_sep_8,
    all_fst_of_and deepSourceGroups_buckets_and_sep_9,
    all_fst_of_and deepSourceGroups_buckets_and_sep_10,
    all_fst_of_and deepSourceGroups_buckets_and_sep_11,
    all_fst_of_and deepSourceGroups_buckets_and_sep_12,
    all_fst_of_and deepSourceGroups_buckets_and_sep_13,
    all_fst_of_and deepSourceGroups_buckets_and_sep_14,
    all_fst_of_and deepSourceGroups_buckets_and_sep_15,
    all_fst_of_and deepSourceGroups_buckets_and_sep_16,
    all_fst_of_and deepSourceGroups_buckets_and_sep_17,
    all_fst_of_and deepSourceGroups_buckets_and_sep_18,
    all_fst_of_and deepSourceGroups_buckets_and_sep_19,
    all_fst_of_and deepSourceGroups_buckets_and_sep_20,
    all_fst_of_and deepSourceGroups_buckets_and_sep_21,
    all_fst_of_and deepSourceGroups_buckets_and_sep_22,
    all_fst_of_and deepSourceGroups_buckets_and_sep_23,
    all_fst_of_and deepSourceGroups_buckets_and_sep_24,
    all_fst_of_and deepSourceGroups_buckets_and_sep_25,
    all_fst_of_and deepSourceGroups_buckets_and_sep_26,
    all_fst_of_and deepSourceGroups_buckets_and_sep_27⟩

private theorem readingGroups_buckets_0 : (otScriptureReadings.map ReadingOption.readingId).all (fun x => readingBucket x == 0) = true := by decide +kernel
private theorem readingGroups_buckets_1 : (otTorahHistoryReadings.map ReadingOption.readingId).all (fun x => readingBucket x == 1) = true := by decide +kernel
private theorem readingGroups_buckets_2 : (otWisdomProphetsReadings.map ReadingOption.readingId).all (fun x => readingBucket x == 2) = true := by decide +kernel
private theorem readingGroups_buckets_3 : (gospelsActsReadings.map ReadingOption.readingId).all (fun x => readingBucket x == 3) = true := by decide +kernel
private theorem readingGroups_buckets_4 : (synopticsExtendedReadings.map ReadingOption.readingId).all (fun x => readingBucket x == 4) = true := by decide +kernel
private theorem readingGroups_buckets_5 : (johnActsExtendedReadings.map ReadingOption.readingId).all (fun x => readingBucket x == 5) = true := by decide +kernel
private theorem readingGroups_buckets_6 : (epistlesRevReadings.map ReadingOption.readingId).all (fun x => readingBucket x == 6) = true := by decide +kernel
private theorem readingGroups_buckets_7 : (paulineExtendedReadings.map ReadingOption.readingId).all (fun x => readingBucket x == 7) = true := by decide +kernel
private theorem readingGroups_buckets_8 : (catholicRevExtendedReadings.map ReadingOption.readingId).all (fun x => readingBucket x == 8) = true := by decide +kernel
private theorem readingGroups_buckets_9 : (empiricalReadings.map ReadingOption.readingId).all (fun x => readingBucket x == 9) = true := by decide +kernel
private theorem readingGroups_buckets_10 : (empiricalExtendedReadings.map ReadingOption.readingId).all (fun x => readingBucket x == 10) = true := by decide +kernel
private theorem readingGroups_buckets_11 : (historicalReadings.map ReadingOption.readingId).all (fun x => readingBucket x == 11) = true := by decide +kernel
private theorem readingGroups_buckets_12 : (historicalExtendedReadings.map ReadingOption.readingId).all (fun x => readingBucket x == 12) = true := by decide +kernel
private theorem readingGroups_buckets_13 : (premiseReadings.map ReadingOption.readingId).all (fun x => readingBucket x == 13) = true := by decide +kernel
private theorem readingGroups_buckets_14 : (premiseExtendedReadings.map ReadingOption.readingId).all (fun x => readingBucket x == 14) = true := by decide +kernel
private theorem readingGroups_buckets_15 : (canonicalCompletionReadings.map ReadingOption.readingId).all (fun x => readingBucket x == 15) = true := by decide +kernel
private theorem readingGroups_buckets_16 : (historicalComparativeReadings.map ReadingOption.readingId).all (fun x => readingBucket x == 16) = true := by decide +kernel
private theorem readingGroups_buckets_17 : (se1TorahReadings.map ReadingOption.readingId).all (fun x => readingBucket x == 17) = true := by decide +kernel
private theorem readingGroups_buckets_18 : (se2OTHistoryReadings.map ReadingOption.readingId).all (fun x => readingBucket x == 18) = true := by decide +kernel
private theorem readingGroups_buckets_19 : (se3WisdomPsalmsReadings.map ReadingOption.readingId).all (fun x => readingBucket x == 19) = true := by decide +kernel
private theorem readingGroups_buckets_20 : (se4MajorProphetsReadings.map ReadingOption.readingId).all (fun x => readingBucket x == 20) = true := by decide +kernel
private theorem readingGroups_buckets_21 : (se5MinorProphetsReadings.map ReadingOption.readingId).all (fun x => readingBucket x == 21) = true := by decide +kernel
private theorem readingGroups_buckets_22 : (se6SynopticsReadings.map ReadingOption.readingId).all (fun x => readingBucket x == 22) = true := by decide +kernel
private theorem readingGroups_buckets_23 : (se7JohnActsReadings.map ReadingOption.readingId).all (fun x => readingBucket x == 23) = true := by decide +kernel
private theorem readingGroups_buckets_24 : (se8EpistlesRevReadings.map ReadingOption.readingId).all (fun x => readingBucket x == 24) = true := by decide +kernel
private theorem readingGroups_buckets_25 : (philologyRuledOutReadings.map ReadingOption.readingId).all (fun x => readingBucket x == 25) = true := by decide +kernel
private theorem readingGroups_buckets_26 : (empiricalPublishedReadings.map ReadingOption.readingId).all (fun x => readingBucket x == 26) = true := by decide +kernel
private theorem readingGroups_buckets_27 : (empiricalHingeCalibrationReadings.map ReadingOption.readingId).all (fun x => readingBucket x == 27) = true := by decide +kernel
private theorem readingGroups_buckets_28 : (empiricalMultiStudyReadings.map ReadingOption.readingId).all (fun x => readingBucket x == 28) = true := by decide +kernel

private theorem readingGroups_buckets_ok :
    readingGroups.all (fun g => g.2.all (fun x => readingBucket x == g.1)) = true := by
  simp only [readingGroups, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨readingGroups_buckets_0, readingGroups_buckets_1, readingGroups_buckets_2,
    readingGroups_buckets_3, readingGroups_buckets_4, readingGroups_buckets_5,
    readingGroups_buckets_6, readingGroups_buckets_7, readingGroups_buckets_8,
    readingGroups_buckets_9, readingGroups_buckets_10, readingGroups_buckets_11,
    readingGroups_buckets_12, readingGroups_buckets_13, readingGroups_buckets_14,
    readingGroups_buckets_15, readingGroups_buckets_16, readingGroups_buckets_17,
    readingGroups_buckets_18, readingGroups_buckets_19, readingGroups_buckets_20,
    readingGroups_buckets_21, readingGroups_buckets_22, readingGroups_buckets_23,
    readingGroups_buckets_24, readingGroups_buckets_25, readingGroups_buckets_26,
    readingGroups_buckets_27, readingGroups_buckets_28⟩

/-- Kernel-proved global duplicate-freedom across all `1,279` Deep Tier-1 primary
sources (28 registries) via O(1) prefix-bucket disjointness (`deepSourceBucket`). -/
theorem allDeepSources_ids_nodup : (allDeepSources.map SourceRecord.id).Nodup := by
  rw [allDeepSources_map_eq]
  apply nodup_flatten_of_distinct_buckets deepSourceBucket deepSourceGroups (by decide)
  intro g hg
  have hbk := List.all_eq_true.mp deepSourceGroups_buckets_ok g hg
  refine ⟨?_, hbk⟩
  simp only [deepSourceGroups, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact nodup_of_sourceIdsValid otScriptureSources_valid
  · exact nodup_of_sourceIdsValid otTorahHistorySources_valid
  · exact nodup_of_sourceIdsValid otWisdomProphetsSources_valid
  · exact nodup_of_sourceIdsValid gospelsActsSources_valid
  · exact nodup_of_sourceIdsValid synopticsExtendedSources_valid
  · exact nodup_of_sourceIdsValid johnActsExtendedSources_valid
  · exact nodup_of_sourceIdsValid epistlesRevSources_valid
  · exact nodup_of_sourceIdsValid paulineExtendedSources_valid
  · exact nodup_of_sourceIdsValid catholicRevExtendedSources_valid
  · exact nodup_of_sourceIdsValid empiricalSources_valid
  · exact nodup_of_sourceIdsValid empiricalExtendedSources_valid
  · exact nodup_of_sourceIdsValid historicalSources_valid
  · exact nodup_of_sourceIdsValid historicalExtendedSources_valid
  · exact nodup_of_sourceIdsValid premiseSources_valid
  · exact nodup_of_sourceIdsValid premiseExtendedSources_valid
  · exact nodup_of_sourceIdsValid canonicalCompletionSources_valid
  · exact nodup_of_sourceIdsValid historicalComparativeSources_valid
  · exact nodup_of_sourceIdsValid se1TorahSources_valid
  · exact nodup_of_sourceIdsValid se2OTHistorySources_valid
  · exact nodup_of_sourceIdsValid se3WisdomPsalmsSources_valid
  · exact nodup_of_sourceIdsValid se4MajorProphetsSources_valid
  · exact nodup_of_sourceIdsValid se5MinorProphetsSources_valid
  · exact nodup_of_sourceIdsValid se6SynopticsSources_valid
  · exact nodup_of_sourceIdsValid se7JohnActsSources_valid
  · exact nodup_of_sourceIdsValid se8EpistlesRevSources_valid
  · exact nodup_of_sourceIdsValid empiricalPublishedSources_valid
  · exact nodup_of_sourceIdsValid empiricalHingeCalibrationSources_ids_nodup
  · exact nodup_of_sourceIdsValid empiricalMultiStudySources_valid

/-! ## Archive Lexicographic Ordering and `"SRC.B"` Pivot Disjointness

Because all five archive modules are individually pre-sorted under `compare`,
proving that their concatenation is strictly sorted (`allArchiveSources_sorted`)
requires checking only the 4 adjacent boundary pairs via `archiveBoundaryJoin`.
Then, because every archive ID starts with `"SRC.ARC."` (`< "SRC.B"`) and every
Deep Tier-1 ID starts with `"SRC.CC."` or later (`> "SRC.B"`), transitivity of
`compare` establishes global disjointness between `allDeepSources` and
`allArchiveSources` in `allSources_ids_nodup` without pairwise cross-checks.
-/

/-- Check that the last source ID of `xs` sorts strictly before the first source ID of `ys`. -/
private def archiveBoundaryJoin (xs ys : List SourceRecord) : Bool :=
  match (xs.map SourceRecord.id).getLast?, (ys.map SourceRecord.id).head? with
  | some a, some b => compare a b == .lt
  | _, _ => true

private theorem archiveBoundaryJoin_spec {xs ys : List SourceRecord}
    (h : archiveBoundaryJoin xs ys = true) :
    ∀ a, (xs.map SourceRecord.id).getLast? = some a →
      ∀ b, (ys.map SourceRecord.id).head? = some b → compare a b = .lt := by
  intro a ha b hb
  simpa [archiveBoundaryJoin, ha, hb] using h

set_option maxRecDepth 16384 in
private theorem archive_joins_ok :
    archiveBoundaryJoin archiveLiteratureAppliedSources archiveLiteratureHumanitiesSources = true ∧
    archiveBoundaryJoin archiveLiteratureHumanitiesSources archiveScriptureNTSources = true ∧
    archiveBoundaryJoin archiveScriptureNTSources archiveScriptureOTSources = true ∧
    archiveBoundaryJoin archiveScriptureOTSources archiveLiteratureScienceSources = true := by
  decide +kernel

/-- O(1)-boundary proof that all 2,453 corpus archive source IDs are strictly sorted. -/
theorem allArchiveSources_sorted :
    isSortedStrict (allArchiveSources.map SourceRecord.id) = true := by
  have h1 := isSortedStrict_of_sourceIdsSortedValid archiveLiteratureAppliedSources_valid
  have h2 := isSortedStrict_of_sourceIdsSortedValid archiveLiteratureHumanitiesSources_valid
  have h3 := isSortedStrict_of_sourceIdsSortedValid archiveScriptureNTSources_valid
  have h4 := isSortedStrict_of_sourceIdsSortedValid archiveScriptureOTSources_valid
  have h5 := isSortedStrict_of_sourceIdsSortedValid archiveLiteratureScienceSources_valid
  have h45 : isSortedStrict ((archiveScriptureOTSources ++ archiveLiteratureScienceSources).map SourceRecord.id) = true := by
    rw [List.map_append]
    exact isSortedStrict_append h4 h5 (archiveBoundaryJoin_spec archive_joins_ok.2.2.2)
  have h345 : isSortedStrict ((archiveScriptureNTSources ++ (archiveScriptureOTSources ++ archiveLiteratureScienceSources)).map SourceRecord.id) = true := by
    rw [List.map_append]
    refine isSortedStrict_append h3 h45 ?_
    intro a ha b hb
    have hb' : (archiveScriptureOTSources.map SourceRecord.id).head? = some b := by
      have hne : archiveScriptureOTSources.map SourceRecord.id ≠ [] := by decide
      rw [List.map_append, head?_append_left hne] at hb
      exact hb
    exact archiveBoundaryJoin_spec archive_joins_ok.2.2.1 a ha b hb'
  have h2345 : isSortedStrict ((archiveLiteratureHumanitiesSources ++ (archiveScriptureNTSources ++ (archiveScriptureOTSources ++ archiveLiteratureScienceSources))).map SourceRecord.id) = true := by
    rw [List.map_append]
    refine isSortedStrict_append h2 h345 ?_
    intro a ha b hb
    have hb' : (archiveScriptureNTSources.map SourceRecord.id).head? = some b := by
      have hne : archiveScriptureNTSources.map SourceRecord.id ≠ [] := by decide
      rw [List.map_append, head?_append_left hne] at hb
      exact hb
    exact archiveBoundaryJoin_spec archive_joins_ok.2.1 a ha b hb'
  have h12345 : isSortedStrict ((archiveLiteratureAppliedSources ++ (archiveLiteratureHumanitiesSources ++ (archiveScriptureNTSources ++ (archiveScriptureOTSources ++ archiveLiteratureScienceSources)))).map SourceRecord.id) = true := by
    rw [List.map_append]
    refine isSortedStrict_append h1 h2345 ?_
    intro a ha b hb
    have hb' : (archiveLiteratureHumanitiesSources.map SourceRecord.id).head? = some b := by
      have hne : archiveLiteratureHumanitiesSources.map SourceRecord.id ≠ [] := by decide
      rw [List.map_append, head?_append_left hne] at hb
      exact hb
    exact archiveBoundaryJoin_spec archive_joins_ok.1 a ha b hb'
  simpa [allArchiveSources, List.append_assoc] using h12345

/-- Kernel-proved global duplicate-freedom across all `2,453` Reference Archive
records, derived immediately from strict lexicographic ordering (`allArchiveSources_sorted`). -/
theorem allArchiveSources_ids_nodup : (allArchiveSources.map SourceRecord.id).Nodup :=
  isSortedStrict_nodup allArchiveSources_sorted

set_option maxRecDepth 16384 in
private theorem archive_last_lt_sep :
    ∀ a, (archiveLiteratureScienceSources.map SourceRecord.id).getLast? = some a →
      compare a "SRC.B" = .lt := by
  have hcheck :
      (match (archiveLiteratureScienceSources.map SourceRecord.id).getLast? with
       | some a => compare a "SRC.B" == .lt
       | none => true) = true := by decide +kernel
  intro a ha
  simpa [ha] using hcheck

private theorem deep_gt_sep :
    (allDeepSources.map SourceRecord.id).all (fun s => compare "SRC.B" s == .lt) = true := by
  rw [allDeepSources_map_eq]
  simp only [deepSourceGroups, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.all_append, Bool.and_eq_true]
  exact ⟨all_snd_of_and deepSourceGroups_buckets_and_sep_0,
    all_snd_of_and deepSourceGroups_buckets_and_sep_1,
    all_snd_of_and deepSourceGroups_buckets_and_sep_2,
    all_snd_of_and deepSourceGroups_buckets_and_sep_3,
    all_snd_of_and deepSourceGroups_buckets_and_sep_4,
    all_snd_of_and deepSourceGroups_buckets_and_sep_5,
    all_snd_of_and deepSourceGroups_buckets_and_sep_6,
    all_snd_of_and deepSourceGroups_buckets_and_sep_7,
    all_snd_of_and deepSourceGroups_buckets_and_sep_8,
    all_snd_of_and deepSourceGroups_buckets_and_sep_9,
    all_snd_of_and deepSourceGroups_buckets_and_sep_10,
    all_snd_of_and deepSourceGroups_buckets_and_sep_11,
    all_snd_of_and deepSourceGroups_buckets_and_sep_12,
    all_snd_of_and deepSourceGroups_buckets_and_sep_13,
    all_snd_of_and deepSourceGroups_buckets_and_sep_14,
    all_snd_of_and deepSourceGroups_buckets_and_sep_15,
    all_snd_of_and deepSourceGroups_buckets_and_sep_16,
    all_snd_of_and deepSourceGroups_buckets_and_sep_17,
    all_snd_of_and deepSourceGroups_buckets_and_sep_18,
    all_snd_of_and deepSourceGroups_buckets_and_sep_19,
    all_snd_of_and deepSourceGroups_buckets_and_sep_20,
    all_snd_of_and deepSourceGroups_buckets_and_sep_21,
    all_snd_of_and deepSourceGroups_buckets_and_sep_22,
    all_snd_of_and deepSourceGroups_buckets_and_sep_23,
    all_snd_of_and deepSourceGroups_buckets_and_sep_24,
    all_snd_of_and deepSourceGroups_buckets_and_sep_25,
    all_snd_of_and deepSourceGroups_buckets_and_sep_26,
    all_snd_of_and deepSourceGroups_buckets_and_sep_27⟩

/-- Kernel-proved global duplicate-freedom across all `3,732` combined source
and archive records (`1,279` Deep Tier-1 + `2,453` Archive), proved by separating
both halves around the lexicographic pivot `"SRC.B"`. -/
theorem allSources_ids_nodup : (allSources.map SourceRecord.id).Nodup := by
  rw [allSources, List.map_append]
  refine List.nodup_append.mpr ⟨allDeepSources_ids_nodup, allArchiveSources_ids_nodup, ?_⟩
  intro x hx y hy hxy
  subst hxy
  have hgt : compare "SRC.B" x = .lt := by
    have := List.all_eq_true.mp deep_gt_sep x hx
    simpa using this
  have hlt : compare x "SRC.B" = .lt := by
    refine mem_lt_of_sorted_last_lt allArchiveSources_sorted ?_ x hy
    intro a ha
    have hne : archiveLiteratureScienceSources.map SourceRecord.id ≠ [] := by decide
    have ha' : (archiveLiteratureScienceSources.map SourceRecord.id).getLast? = some a := by
      simp only [allArchiveSources, List.map_append] at ha
      rw [getLast?_append_right hne] at ha
      exact ha
    exact archive_last_lt_sep a ha'
  have hself : compare x x = .lt := Std.TransCmp.lt_trans hlt hgt
  have hrefl : compare x x = .eq := Std.ReflCmp.compare_self
  rw [hrefl] at hself
  exact nomatch hself

/-- Kernel-proved global duplicate-freedom across all `2,117` interpretive
reading options (29 registries) via O(1) prefix-bucket disjointness (`readingBucket`). -/
theorem allReadings_ids_nodup : (allReadings.map ReadingOption.readingId).Nodup := by
  rw [allReadings_map_eq]
  apply nodup_flatten_of_distinct_buckets readingBucket readingGroups (by decide)
  intro g hg
  have hbk := List.all_eq_true.mp readingGroups_buckets_ok g hg
  refine ⟨?_, hbk⟩
  simp only [readingGroups, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact nodup_of_readingsValid otScriptureReadings_valid
  · exact nodup_of_readingsValid otTorahHistoryReadings_valid
  · exact nodup_of_readingsValid otWisdomProphetsReadings_valid
  · exact nodup_of_readingsValid gospelsActsReadings_valid
  · exact nodup_of_readingsValid synopticsExtendedReadings_valid
  · exact nodup_of_readingsValid johnActsExtendedReadings_valid
  · exact nodup_of_readingsValid epistlesRevReadings_valid
  · exact nodup_of_readingsValid paulineExtendedReadings_valid
  · exact nodup_of_readingsValid catholicRevExtendedReadings_valid
  · exact nodup_of_readingsValid empiricalReadings_valid
  · exact nodup_of_readingsValid empiricalExtendedReadings_valid
  · exact nodup_of_readingsValid historicalReadings_valid
  · exact nodup_of_readingsValid historicalExtendedReadings_valid
  · exact nodup_of_readingsValid premiseReadings_valid
  · exact nodup_of_readingsValid premiseExtendedReadings_valid
  · exact nodup_of_readingsValid canonicalCompletionReadings_valid
  · exact nodup_of_readingsValid historicalComparativeReadings_valid
  · exact nodup_of_readingsValid se1TorahReadings_valid
  · exact nodup_of_readingsValid se2OTHistoryReadings_valid
  · exact nodup_of_readingsValid se3WisdomPsalmsReadings_valid
  · exact nodup_of_readingsValid se4MajorProphetsReadings_valid
  · exact nodup_of_readingsValid se5MinorProphetsReadings_valid
  · exact nodup_of_readingsValid se6SynopticsReadings_valid
  · exact nodup_of_readingsValid se7JohnActsReadings_valid
  · exact nodup_of_readingsValid se8EpistlesRevReadings_valid
  · exact listNoDups_nodup philologyRuledOutReadings_ids_nodup
  · exact nodup_of_readingsValid empiricalPublishedReadings_valid
  · exact nodup_of_readingsValid empiricalHingeCalibrationReadings_sources_valid
  · exact nodup_of_readingsValid empiricalMultiStudyReadings_valid

/-- Every deep empirical interval across `Empirical`, `EmpiricalExtended`,
`EmpiricalPublishedTables`, `EmpiricalHingeCalibrationTables`, and
`EmpiricalMultiStudyPools` satisfies `lower <= point <= upper`. -/
theorem allDeepIntervals_valid :
    allIntervalsValid empiricalSources = true ∧
    allIntervalsValid empiricalExtendedSources = true ∧
    allIntervalsValid empiricalPublishedSources = true ∧
    allIntervalsValid empiricalHingeCalibrationSources = true ∧
    allIntervalsValid empiricalMultiStudySources = true :=
  ⟨empiricalIntervals_valid, empiricalExtendedIntervals_valid, empiricalPublishedIntervals_valid,
   empiricalHingeCalibrationSources_bounds_ordered, empiricalMultiStudySources_bounds_ordered⟩

/-- Every module's registered readings resolve cleanly to its own source records
(spanning all 28 per-module reading registries, including the three empirical
table registries `empiricalPublishedReadings`, `empiricalHingeCalibrationReadings`,
and `empiricalMultiStudyReadings`). -/
theorem allModuleReadings_resolve :
    readingsValid otScriptureSources otScriptureReadings = true ∧
    readingsValid otTorahHistorySources otTorahHistoryReadings = true ∧
    readingsValid otWisdomProphetsSources otWisdomProphetsReadings = true ∧
    readingsValid gospelsActsSources gospelsActsReadings = true ∧
    readingsValid synopticsExtendedSources synopticsExtendedReadings = true ∧
    readingsValid johnActsExtendedSources johnActsExtendedReadings = true ∧
    readingsValid epistlesRevSources epistlesRevReadings = true ∧
    readingsValid paulineExtendedSources paulineExtendedReadings = true ∧
    readingsValid catholicRevExtendedSources catholicRevExtendedReadings = true ∧
    readingsValid empiricalSources empiricalReadings = true ∧
    readingsValid empiricalExtendedSources empiricalExtendedReadings = true ∧
    readingsValid historicalSources historicalReadings = true ∧
    readingsValid historicalExtendedSources historicalExtendedReadings = true ∧
    readingsValid premiseSources premiseReadings = true ∧
    readingsValid premiseExtendedSources premiseExtendedReadings = true ∧
    readingsValid canonicalCompletionSources canonicalCompletionReadings = true ∧
    readingsValid historicalComparativeSources historicalComparativeReadings = true ∧
    readingsValid se1TorahSources se1TorahReadings = true ∧
    readingsValid se2OTHistorySources se2OTHistoryReadings = true ∧
    readingsValid se3WisdomPsalmsSources se3WisdomPsalmsReadings = true ∧
    readingsValid se4MajorProphetsSources se4MajorProphetsReadings = true ∧
    readingsValid se5MinorProphetsSources se5MinorProphetsReadings = true ∧
    readingsValid se6SynopticsSources se6SynopticsReadings = true ∧
    readingsValid se7JohnActsSources se7JohnActsReadings = true ∧
    readingsValid se8EpistlesRevSources se8EpistlesRevReadings = true ∧
    readingsValid empiricalPublishedSources empiricalPublishedReadings = true ∧
    readingsValid empiricalHingeCalibrationSources empiricalHingeCalibrationReadings = true ∧
    readingsValid empiricalMultiStudySources empiricalMultiStudyReadings = true :=
  ⟨otScriptureReadings_valid, otTorahHistoryReadings_valid, otWisdomProphetsReadings_valid,
   gospelsActsReadings_valid, synopticsExtendedReadings_valid, johnActsExtendedReadings_valid,
   epistlesRevReadings_valid, paulineExtendedReadings_valid, catholicRevExtendedReadings_valid,
   empiricalReadings_valid, empiricalExtendedReadings_valid, historicalReadings_valid,
   historicalExtendedReadings_valid, premiseReadings_valid, premiseExtendedReadings_valid,
   canonicalCompletionReadings_valid, historicalComparativeReadings_valid,
   se1TorahReadings_valid, se2OTHistoryReadings_valid, se3WisdomPsalmsReadings_valid,
   se4MajorProphetsReadings_valid, se5MinorProphetsReadings_valid, se6SynopticsReadings_valid,
   se7JohnActsReadings_valid, se8EpistlesRevReadings_valid,
   empiricalPublishedReadings_valid, empiricalHingeCalibrationReadings_sources_valid,
   empiricalMultiStudyReadings_valid⟩

/-! ## Fast Bucketed Lookup for Ruled-Out Readings and Verified Inventory Floors

Because `philologyRuledOutReadings` references Deep Tier-1 passages spread
across multiple source modules, checking each `sourceId` against the flat
1,279-element list would be slow in the kernel. `hasDeepSourceIdFast` uses
`deepSourceBucket` to look up only the single matching bucket in O(1) prefix
dispatch, and `hasDeepSourceIdFast_sound` proves that lookup sound against
`allDeepSources`.
-/

/-- Retrieve the source-ID list for Deep Tier-1 bucket `k` (`0..27`). -/
private def deepSourceBucketIds (k : Nat) : List String :=
  match deepSourceGroups[k]? with
  | some g => g.2
  | none => []

/-- Soundness lemma: membership in any bucket `k` implies membership in `allDeepSources`. -/
private theorem mem_allDeepSources_id_of_bucket {k : Nat} {sid : String}
    (h : sid ∈ deepSourceBucketIds k) : sid ∈ allDeepSources.map SourceRecord.id := by
  rw [allDeepSources_map_eq, List.mem_flatMap]
  unfold deepSourceBucketIds at h
  cases hget : deepSourceGroups[k]? with
  | none => simp [hget] at h
  | some g =>
    simp [hget] at h
    exact ⟨g, List.mem_of_getElem? hget, h⟩

/-- O(1)-dispatched membership check testing `sid` only within its `deepSourceBucket`. -/
private def hasDeepSourceIdFast (sid : String) : Bool :=
  (deepSourceBucketIds (deepSourceBucket sid)).contains sid

/-- Lift the fast bucketed lookup to standard list membership in `allDeepSources`. -/
private theorem hasDeepSourceIdFast_sound {sid : String} (h : hasDeepSourceIdFast sid = true) :
    (allDeepSources.map SourceRecord.id).contains sid = true := by
  unfold hasDeepSourceIdFast at h
  exact List.contains_iff_mem.mpr (mem_allDeepSources_id_of_bucket (List.contains_iff_mem.mp h))

set_option maxRecDepth 32768 in
private theorem philologyRuledOutReadings_sources_fast_ok :
    philologyRuledOutReadings.all
      (fun r => !r.readingId.isEmpty && hasDeepSourceIdFast r.sourceId) = true := by
  decide +kernel

/-- Every philology ruled-out reading has a unique non-empty ID and resolves cleanly
to a registered Deep Tier-1 primary source in `allDeepSources`. -/
theorem philologyRuledOutReadings_valid :
    readingsValid allDeepSources philologyRuledOutReadings = true := by
  unfold readingsValid
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨?_, philologyRuledOutReadings_ids_nodup⟩
  intro r hr
  have hfast := List.all_eq_true.mp philologyRuledOutReadings_sources_fast_ok r hr
  simp only [Bool.and_eq_true] at hfast
  exact ⟨hfast.1, hasDeepSourceIdFast_sound hfast.2⟩

private theorem allDeepSources_len_part1 :
    (otScriptureSources ++ otTorahHistorySources ++ otWisdomProphetsSources ++
     gospelsActsSources ++ synopticsExtendedSources ++ johnActsExtendedSources ++
     epistlesRevSources ++ paulineExtendedSources ++ catholicRevExtendedSources ++
     empiricalSources ++ empiricalExtendedSources ++ historicalSources ++
     historicalExtendedSources ++ premiseSources).length = 661 := by decide +kernel

private theorem allDeepSources_len_part2 :
    (premiseExtendedSources ++ canonicalCompletionSources ++ historicalComparativeSources ++
     se1TorahSources ++ se2OTHistorySources ++ se3WisdomPsalmsSources ++
     se4MajorProphetsSources ++ se5MinorProphetsSources ++ se6SynopticsSources ++
     se7JohnActsSources ++ se8EpistlesRevSources ++ empiricalPublishedSources ++
     empiricalHingeCalibrationSources ++ empiricalMultiStudySources).length = 618 := by decide +kernel

private theorem arch_len_1 : archiveLiteratureAppliedSources.length = 619 := by decide +kernel
private theorem arch_len_2 : archiveLiteratureHumanitiesSources.length = 650 := by decide +kernel
private theorem arch_len_3 : archiveScriptureNTSources.length = 718 := by decide +kernel
private theorem arch_len_4 : archiveScriptureOTSources.length = 293 := by decide +kernel
private theorem arch_len_5 : archiveLiteratureScienceSources.length = 173 := by decide +kernel

private theorem allArchiveSources_len_eq :
    allArchiveSources.length = 2453 := by
  have h1 := arch_len_1; have h2 := arch_len_2; have h3 := arch_len_3
  have h4 := arch_len_4; have h5 := arch_len_5
  simp only [allArchiveSources, List.length_append]
  omega

private theorem allReadings_len_part1 :
    (otScriptureReadings ++ otTorahHistoryReadings ++ otWisdomProphetsReadings ++
     gospelsActsReadings ++ synopticsExtendedReadings ++ johnActsExtendedReadings ++
     epistlesRevReadings ++ paulineExtendedReadings ++ catholicRevExtendedReadings ++
     empiricalReadings ++ empiricalExtendedReadings ++ historicalReadings ++
     historicalExtendedReadings ++ premiseReadings).length = 880 := by decide +kernel

private theorem allReadings_len_part2 :
    (premiseExtendedReadings ++ canonicalCompletionReadings ++ historicalComparativeReadings ++
     se1TorahReadings ++ se2OTHistoryReadings ++ se3WisdomPsalmsReadings ++
     se4MajorProphetsReadings ++ se5MinorProphetsReadings ++ se6SynopticsReadings ++
     se7JohnActsReadings ++ se8EpistlesRevReadings ++ philologyRuledOutReadings ++
     empiricalPublishedReadings ++ empiricalHingeCalibrationReadings ++
     empiricalMultiStudyReadings).length = 1237 := by decide +kernel

/-- Master source and reading count floors verified inside the Lean kernel
(proving exact totals `allDeepSources.length = 1279`, `allArchiveSources.length
= 2453`, `allSources.length = 3732`, and `allReadings.length = 2117` along the
way). -/
theorem master_source_counts :
    1050 ≤ allDeepSources.length ∧
    3500 ≤ allSources.length ∧
    1850 ≤ allReadings.length := by
  have hdeep : allDeepSources.length = 1279 := by
    have h1 := allDeepSources_len_part1
    have h2 := allDeepSources_len_part2
    simp only [allDeepSources, List.length_append] at h1 h2 ⊢
    omega
  have harch := allArchiveSources_len_eq
  have hsrc : allSources.length = 3732 := by
    simp only [allSources, List.length_append, hdeep, harch]
  have hrdg : allReadings.length = 2117 := by
    have h1 := allReadings_len_part1
    have h2 := allReadings_len_part2
    simp only [allReadings, List.length_append] at h1 h2 ⊢
    omega
  omega

/-! ## Unified Empirical Bound Provenance and Cross-Registry Coherence -/

/-- If a projected key list `(xs.map f)` is duplicate-free, any two members of
`xs` sharing the same key `f a = f b` are identically equal. -/
theorem eq_of_mem_nodup_map {α β : Type*} {f : α → β} {xs : List α}
    (hnd : (xs.map f).Nodup) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (heq : f a = f b) :
    a = b := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact False.elim (hnd.1 (List.mem_map.mpr ⟨b, hb', heq.symm⟩))
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact False.elim (hnd.1 (List.mem_map.mpr ⟨a, ha', heq⟩))
      · exact ih hnd.2 ha' hb'

/-- Trace any successful `lookupBoundIn` hit over a sub-registry of
`allDeepSources` back to its concrete empirical `SourceRecord` inside
`allDeepSources`. -/
theorem lookupBoundIn_provenance {srcs : List SourceRecord} {srcId lbl : String}
    {iv : RationalInterval} (hsub : ∀ s ∈ srcs, s ∈ allDeepSources)
    (h : lookupBoundIn srcs srcId lbl = some iv) :
    ∃ src ∈ allDeepSources, ∃ e,
      src.id = srcId ∧ src.payload = .empirical e ∧ (lbl, iv) ∈ e.quantitativeBounds := by
  obtain ⟨src, hMem, e, hId, hPay, hBnd⟩ := lookupBoundIn_mem h
  exact ⟨src, hsub src hMem, e, hId, hPay, hBnd⟩

/-- Cross-registry lookup coherence (`F16` FT1): any two sub-registries `xs`
and `ys` of `allDeepSources` that both resolve `(s, l)` via `lookupBoundIn`
must return the exact same `RationalInterval`, regardless of sub-list ordering. -/
theorem lookupBoundIn_agree {xs ys : List SourceRecord} {s l : String}
    {a b : RationalInterval}
    (hx : ∀ r ∈ xs, r ∈ allDeepSources) (hy : ∀ r ∈ ys, r ∈ allDeepSources)
    (ha : lookupBoundIn xs s l = some a) (hb : lookupBoundIn ys s l = some b) :
    a = b := by
  cases hxs : xs.find? (fun r => r.id == s) with
  | none => simp [lookupBoundIn, hxs] at ha
  | some r₁ =>
    cases hys : ys.find? (fun r => r.id == s) with
    | none => simp [lookupBoundIn, hys] at hb
    | some r₂ =>
      have hr₁Mem : r₁ ∈ allDeepSources := hx r₁ (List.mem_of_find?_eq_some hxs)
      have hr₂Mem : r₂ ∈ allDeepSources := hy r₂ (List.mem_of_find?_eq_some hys)
      have hr₁Id : r₁.id = s :=
        beq_iff_eq.mp (List.find?_some (p := fun r : SourceRecord => r.id == s) hxs)
      have hr₂Id : r₂.id = s :=
        beq_iff_eq.mp (List.find?_some (p := fun r : SourceRecord => r.id == s) hys)
      have hEq : r₁ = r₂ :=
        eq_of_mem_nodup_map allDeepSources_ids_nodup hr₁Mem hr₂Mem (hr₁Id.trans hr₂Id.symm)
      subst hEq
      cases hPay : r₁.payload with
      | empirical e =>
        simp only [lookupBoundIn, hxs, hPay] at ha
        simp only [lookupBoundIn, hys, hPay] at hb
        exact Option.some.inj (ha.symm.trans hb)
      | _ => simp [lookupBoundIn, hxs, hPay] at ha

/-! ## Fast O(1)-Bucket Dispatch Source and Reading Lookups -/

private def deepSourceBucketList : Nat → List SourceRecord
  | 0 => otScriptureSources
  | 1 => otTorahHistorySources
  | 2 => otWisdomProphetsSources
  | 3 => gospelsActsSources
  | 4 => synopticsExtendedSources
  | 5 => johnActsExtendedSources
  | 6 => epistlesRevSources
  | 7 => paulineExtendedSources
  | 8 => catholicRevExtendedSources
  | 9 => empiricalSources
  | 10 => empiricalExtendedSources
  | 11 => historicalSources
  | 12 => historicalExtendedSources
  | 13 => premiseSources
  | 14 => premiseExtendedSources
  | 15 => canonicalCompletionSources
  | 16 => historicalComparativeSources
  | 17 => se1TorahSources
  | 18 => se2OTHistorySources
  | 19 => se3WisdomPsalmsSources
  | 20 => se4MajorProphetsSources
  | 21 => se5MinorProphetsSources
  | 22 => se6SynopticsSources
  | 23 => se7JohnActsSources
  | 24 => se8EpistlesRevSources
  | 25 => empiricalPublishedSources
  | 26 => empiricalHingeCalibrationSources
  | 27 => empiricalMultiStudySources
  | _ => []

private def readingBucketList : Nat → List ReadingOption
  | 0 => otScriptureReadings
  | 1 => otTorahHistoryReadings
  | 2 => otWisdomProphetsReadings
  | 3 => gospelsActsReadings
  | 4 => synopticsExtendedReadings
  | 5 => johnActsExtendedReadings
  | 6 => epistlesRevReadings
  | 7 => paulineExtendedReadings
  | 8 => catholicRevExtendedReadings
  | 9 => empiricalReadings
  | 10 => empiricalExtendedReadings
  | 11 => historicalReadings
  | 12 => historicalExtendedReadings
  | 13 => premiseReadings
  | 14 => premiseExtendedReadings
  | 15 => canonicalCompletionReadings
  | 16 => historicalComparativeReadings
  | 17 => se1TorahReadings
  | 18 => se2OTHistoryReadings
  | 19 => se3WisdomPsalmsReadings
  | 20 => se4MajorProphetsReadings
  | 21 => se5MinorProphetsReadings
  | 22 => se6SynopticsReadings
  | 23 => se7JohnActsReadings
  | 24 => se8EpistlesRevReadings
  | 25 => philologyRuledOutReadings
  | 26 => empiricalPublishedReadings
  | 27 => empiricalHingeCalibrationReadings
  | 28 => empiricalMultiStudyReadings
  | _ => []

private theorem mem_allDeepSources_of_bucket {k : Nat} {s : SourceRecord}
    (h : s ∈ deepSourceBucketList k) : s ∈ allDeepSources := by
  unfold allDeepSources
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13
  | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 =>
    simp only [deepSourceBucketList] at h
    simp only [List.mem_append, h, true_or, or_true]
  | _ + 28 => simp only [deepSourceBucketList] at h; exact nomatch h

private theorem mem_allReadings_of_bucket {k : Nat} {r : ReadingOption}
    (h : r ∈ readingBucketList k) : r ∈ allReadings := by
  unfold allReadings
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13
  | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 =>
    simp only [readingBucketList] at h
    simp only [List.mem_append, h, true_or, or_true]
  | _ + 29 => simp only [readingBucketList] at h; exact nomatch h

def hasDeepSourceFast (sid : String) : Bool :=
  (deepSourceBucketList (deepSourceBucket sid)).any fun s => s.id == sid

def hasReadingPairFast (sid rid : String) : Bool :=
  (readingBucketList (readingBucket rid)).any fun r => r.sourceId == sid && r.readingId == rid

def hasReadingIdFast (rid : String) : Bool :=
  (readingBucketList (readingBucket rid)).any fun r => r.readingId == rid

theorem hasDeepSourceFast_sound {sid : String} (h : hasDeepSourceFast sid = true) :
    (allDeepSources.map SourceRecord.id).contains sid = true := by
  unfold hasDeepSourceFast at h
  obtain ⟨s, hsMem, hsEq⟩ := List.any_eq_true.mp h
  rw [beq_iff_eq] at hsEq
  exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨s, mem_allDeepSources_of_bucket hsMem, hsEq⟩)

/-- Unique source resolution (`F16` FT2): any `sid` certified by
`hasDeepSourceFast` resolves to a unique `SourceRecord` inside
`DDF.Sources.allDeepSources`, upgrading existence to `∃!` across conclusions,
philology dossiers, tradition rows, and Scripture anchors alike. -/
theorem cited_source_resolves_uniquely {sid : String}
    (h : hasDeepSourceFast sid = true) :
    ∃! s, s ∈ allDeepSources ∧ s.id = sid := by
  have hMem : sid ∈ allDeepSources.map SourceRecord.id :=
    List.contains_iff_mem.mp (hasDeepSourceFast_sound h)
  obtain ⟨s, hsMem, hsId⟩ := List.mem_map.mp hMem
  refine ⟨s, ⟨hsMem, hsId⟩, ?_⟩
  intro s' ⟨hs'Mem, hs'Id⟩
  exact eq_of_mem_nodup_map allDeepSources_ids_nodup hs'Mem hsMem (hs'Id.trans hsId.symm)

theorem hasReadingPairFast_sound {sid rid : String}
    (h : hasReadingPairFast sid rid = true) :
    (allReadings.map fun r => (r.sourceId, r.readingId)).contains (sid, rid) = true := by
  unfold hasReadingPairFast at h
  obtain ⟨r, hrMem, hrEq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at hrEq
  refine List.contains_iff_mem.mpr (List.mem_map.mpr ⟨r, mem_allReadings_of_bucket hrMem, ?_⟩)
  exact Prod.ext hrEq.1 hrEq.2

theorem hasReadingIdFast_sound {rid : String} (h : hasReadingIdFast rid = true) :
    (allReadings.map ReadingOption.readingId).contains rid = true := by
  unfold hasReadingIdFast at h
  obtain ⟨r, hrMem, hrEq⟩ := List.any_eq_true.mp h
  rw [beq_iff_eq] at hrEq
  exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨r, mem_allReadings_of_bucket hrMem, hrEq⟩)

end DDF.Sources
