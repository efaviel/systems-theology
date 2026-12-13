import DDF.Sources
import DDF.Foundations.FrechetCouplingAndCommonShock
import DDF.Interop.AlgorithmicInformationAndMDL

/-!
# Empirical Calibration and Symmetric MDL Coding Lengths for Hinge 3 (Creator vs. Agent)

This module turns registered empirical tables and an explicit binary axiom
codebook into exact rational numbers with zero magic constants and zero
unverified hardcoded shortcuts.

## How This File Calibrates Hinge 3
1. **197 Live Registry Queries (`allHingeCalibrationQueries`):** Every count,
   overlap fraction, and historical/empirical bound is looked up from
   `DDF.Sources.allDeepSources` and verified by `hingeEmpirical_all_queries_resolve`
   (every query resolves, has `lower ≤ upper`, and has a populated point estimate).
   Any O(1) materialized constant (such as `empiricalClassLR`) is proved
   identically equal to its live registry lookup (`empiricalClassLR_eq_live`).
2. **12 Second-Temple Mediator Figures (`SRC.EMPH.SECOND_TEMPLE.MEDIATOR_MATRIX`):**
   Calibrates the 10 Hinge 3 evidence classes (`Hinge3EvidenceClass`) by comparing
   a Creator reading (prevalence `n / n` on a matched denominator of `n = 12`)
   against how many of the 12 Second-Temple intermediary figures (such as Metatron,
   Melchizedek, Wisdom, Logos, Michael, Enoch/Son of Man, Moses, etc.) exhibit
   that prerogative.
3. **Laplace vs. Jeffreys Smoothing and `11Q13` Melchizedek:**
   - Laplace smoothing uses `(k + 1) / (n + 2)`: on `n = 12`, a zero-mediator
     prerogative (`k = 0/12`, such as `soleCosmicCreator` or Hurtado narrow
     `corporateCulticLatreia`) yields `(13/14) / (1/14) = 13`.
   - Jeffreys smoothing uses `(2k + 1) / (2n + 2)`: on `n = 12`, `k = 0/12`
     yields `(25/26) / (1/26) = 25`.
   - Crucially, `11Q13` (Qumran Melchizedek applying Psalm 82's divine title to
     Melchizedek) records `f8_yhwh_text_transfer_count = 1/12`, lowering
     `.yhwhExclusiveTextTransfer` honestly from `13` to `13/2` under Laplace
     (and `25/3` under Jeffreys). Broad Segal-Boyarin veneration (`3/12`) is
     likewise tracked explicitly (`13/4`) in `empiricalClassLR_segalBoyarin`.
4. **Symmetric MDL Specification Lengths (`12` vs. `15` vs. `18` Bits):**
   Both Creator and Commissioned-Agent theories are encoded in the SAME
   prefix-free 8-token binary codebook (`mdlCodebook`, 3 bits per token, exact
   Kraft sum `= 1`, verified by `mdlCodebook_prefixFree_and_kraft_exact`):
   - **Creator (simple):** `specCreatorSimple` = 4 tokens = **12 bits**.
   - **Creator (two-natures / kenotic clause):** `specCreatorTwoNatures` =
     5 tokens = **15 bits** (`+3` bits over strict monotheistic Agent).
   - **Agent (strict monotheism, no cultic worship exception):**
     `specAgentStrictMonotheism` = 4 tokens = **12 bits**.
   - **Agent (minimal ad-hoc cultic-worship exception):**
     `specAgentCulticExceptionMinimal` = 5 tokens = **15 bits** (`0` net bit
     difference against `specCreatorTwoNatures`, exact symmetry!).
   - **Agent (super-angelic sort + cultic exception):**
     `specAgentSuperAngelicCulticException` = 6 tokens = **18 bits** (`-3` bits
     against `specCreatorTwoNatures`, making Creator 3 bits shorter).
5. **SBLGNT Wording Overlap, Monotone Copy-Star Aggregation, and 15-Cell Sensitivity Matrix:**
   Calibrates intra-stream copy rates and cross-stream common-source sensitivity
   rates (`5-gram excess`, `4-gram excess`, and `content 2-gram` means) using the
   axiomatically valid monotone copy-star aggregator (`monotoneCopyStarLR` /
   `empiricalJointLR`), which satisfies permutation invariance, strict
   monotonicity on corroborating evidence, neutral-witness invariance, exact
   boundary laws (`c = 0`, `c = 1`, `0` falsification), and Creator/Agent
   reciprocal symmetry. Proves that all 15 measured cells (and the entire
   continuous overlap interval `[0, 1/10]`) clear both checked MDL thresholds
   (`strictMDLThreshold = 8` for 3 bits and `bridgeMDLThreshold = 1` for 0 bits).

Note on methodological transparency: fixing Creator prevalence at `n / n` on a
matched denominator (`13/14` under Laplace smoothing) and interpreting Greek
wording overlap as a common-source probability are explicit modeling choices
exposed directly in `classLRWithCreatorRate` (parameterized across weaker Creator
base rates such as `3/4` and `5/6`) and `empiricalJointLR` below.
-/

namespace DDF.Kernel.Hinge3EmpiricalAndMDLCalibration

open DDF.Sources
open DDF.Foundations.FrechetCouplingAndCommonShock
open DDF.Foundations.InformationAndCoding
open DDF.Interop.AlgorithmicInformationAndMDL

set_option maxRecDepth 32768

/-! ## Registered intervals -/

/-- Ordered search list across the three empirical source registries checked by
`lookupHingeEmpiricalBound`. -/
private def hingeSources : List SourceRecord :=
  empiricalHingeCalibrationSources ++ empiricalExtendedSources ++ empiricalSources

/-- Look up a `(sourceId, boundLabel)` pair across the empirical registries and
return its registered `RationalInterval`, or `none` if absent. -/
def lookupHingeEmpiricalBound (srcId lbl : String) : Option RationalInterval :=
  lookupBoundIn hingeSources srcId lbl

/-- Extract the point estimate from a registered empirical interval (defaulting
to `0` only if absent; `registered_accessors_exact` proves no registered query
ever hits the fallback). -/
def empPoint (srcId lbl : String) : Rat :=
  ((lookupHingeEmpiricalBound srcId lbl).bind RationalInterval.point).getD 0

/-- Extract the lower bound of a registered empirical interval. -/
def empLower (srcId lbl : String) : Rat :=
  ((lookupHingeEmpiricalBound srcId lbl).map RationalInterval.lower).getD 0

/-- Extract the upper bound of a registered empirical interval. -/
def empUpper (srcId lbl : String) : Rat :=
  ((lookupHingeEmpiricalBound srcId lbl).map RationalInterval.upper).getD 0

private abbrev fossilId := "SRC.EMPX.VANDEKAMP.PARASITOIDS.2018"
private abbrev squidId := "SRC.EMPX.CROOK.PREDATION.2014"
private abbrev synopticId := "SRC.EMPX.HONORE.SYNOPTIC.1968"

/-- Complete list of all 197 `(sourceId, boundLabel)` empirical queries audited
by this module, spanning every entry in `empiricalHingeCalibrationSources`
(Second-Temple mediator counts, MT/LXX predicate counts, SBLGNT intra- and
cross-stream overlaps, controls, and historical Hinge 2/4/5 tables) plus five
extended-registry queries (Honore 1968, Crook 2014, van de Kamp 2018). -/
def allHingeCalibrationQueries : List (String × String) :=
  (empiricalHingeCalibrationSources.flatMap fun src =>
    match src.payload with
    | .empirical e => e.quantitativeBounds.map fun kv => (src.id, kv.1)
    | _ => []) ++
  [(synopticId, "matt_mark_triple_verbatim_share"), (squidId, "survival_injured"),
   (squidId, "survival_injured_anesthesia"), (fossilId, "events_in_reported_eophora_group"),
   (fossilId, "events_recognized_by_adult_wasp")]

/-- Every record in `hingeSources` belongs to `DDF.Sources.allDeepSources`. -/
private theorem hingeSource_mem_deep {src : SourceRecord} (h : src ∈ hingeSources) :
    src ∈ allDeepSources := by
  simp only [hingeSources, List.mem_append, or_assoc] at h
  rcases h with h | h | h <;>
    simp only [allDeepSources, List.mem_append, h, true_or, or_true]

/-- Any successful `lookupHingeEmpiricalBound` call traces back to a concrete
empirical `SourceRecord` inside `allDeepSources`. -/
theorem lookupHingeEmpiricalBound_provenance {srcId lbl : String} {iv : RationalInterval}
    (h : lookupHingeEmpiricalBound srcId lbl = some iv) :
    ∃ src ∈ allDeepSources, ∃ e, src.id = srcId ∧ src.payload = .empirical e ∧
      (lbl, iv) ∈ e.quantitativeBounds :=
  lookupBoundIn_provenance (fun _ => hingeSource_mem_deep) h

private theorem lookup_provenance {srcId lbl : String} {iv : RationalInterval}
    (h : lookupHingeEmpiricalBound srcId lbl = some iv) :
    ∃ src ∈ allDeepSources, ∃ e, src.id = srcId ∧ src.payload = .empirical e ∧
      (lbl, iv) ∈ e.quantitativeBounds :=
  lookupHingeEmpiricalBound_provenance h

/-- Specification asserting that every one of the 197 queries resolves to a
well-ordered (`lower ≤ upper`), point-populated interval inside `allDeepSources`. -/
def HingeQueriesResolve : Prop :=
  ∀ q ∈ allHingeCalibrationQueries, ∃ iv,
    lookupHingeEmpiricalBound q.1 q.2 = some iv ∧ iv.lower ≤ iv.upper ∧
    iv.point.isSome = true ∧ ∃ src ∈ allDeepSources, ∃ e,
      src.id = q.1 ∧ src.payload = .empirical e ∧ (q.2, iv) ∈ e.quantitativeBounds

/-- Kernel-checked proof that all 197 empirical calibration queries resolve cleanly. -/
theorem hingeEmpirical_all_queries_resolve : HingeQueriesResolve := by
  have checked : (allHingeCalibrationQueries.all fun q =>
      (lookupHingeEmpiricalBound q.1 q.2).any fun iv =>
        decide (iv.lower ≤ iv.upper) && iv.point.isSome) = true := by decide +kernel
  intro q hq
  obtain ⟨iv, hit, ok⟩ := (Option.any_eq_true _ _).mp (List.all_eq_true.mp checked q hq)
  obtain ⟨ordered, point⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨iv, hit, of_decide_eq_true ordered, point, lookup_provenance hit⟩

/-- Exact cardinality of `allHingeCalibrationQueries` (`197` audited bounds). -/
theorem hinge_query_count : allHingeCalibrationQueries.length = 197 := by decide +kernel

/-- Exact-accessor guarantee: even when a registered observation equals `0`
(such as zero Second-Temple mediators receiving corporate cultic latreia), it
comes from a genuinely populated `iv.point = some 0` field rather than an absent
key fallback. -/
theorem registered_accessors_exact (q : String × String) (hq : q ∈ allHingeCalibrationQueries) :
    ∃ iv v, lookupHingeEmpiricalBound q.1 q.2 = some iv ∧ iv.point = some v ∧
      empPoint q.1 q.2 = v ∧ empLower q.1 q.2 = iv.lower ∧ empUpper q.1 q.2 = iv.upper := by
  obtain ⟨iv, hit, _, populated, _⟩ := hingeEmpirical_all_queries_resolve q hq
  cases hv : iv.point with
  | none => simp [hv] at populated
  | some v =>
    exact ⟨iv, v, hit, hv, by simp [empPoint, hit, hv], by simp [empLower, hit],
      by simp [empUpper, hit]⟩

/-- Safe registry lookup whose implicit membership proof turns any misspelled
or deleted empirical bound name into an immediate compile-time Lean error. -/
private def registeredPoint (srcId lbl : String)
    (_mem : (srcId, lbl) ∈ allHingeCalibrationQueries := by decide +kernel) : Rat :=
  empPoint srcId lbl

/-! ## Matched contingency tables -/

/-- Laplace (add-one, `Beta(1, 1)` uniform prior) smoothed prevalence rate
`(k + 1) / (n + 2)`. Prevents divide-by-zero when `k = 0` out of `n = 12`
mediators (`1/14`) while pulling `n/n` gently to `13/14`. -/
def laplaceRate (k n : Rat) : Rat := (k + 1) / (n + 2)

/-- Jeffreys (`Beta(1/2, 1/2)` reference prior) smoothed prevalence rate
`(k + 1/2) / (n + 1) = (2k + 1) / (2n + 2)`. Places sharper weight near `0` and
`1` than Laplace: on `n = 12`, `0/12` yields `1/26` and `12/12` yields `25/26`. -/
def jeffreysRate (k n : Rat) : Rat := (2 * k + 1) / (2 * n + 2)

/-- Creator-vs-Agent likelihood ratio under Laplace smoothing:
`laplaceRate kC nC / laplaceRate kA nA`. At `nC = nA = 12` and `kC = 12`,
this simplifies to `13 / (kA + 1)`. -/
def laplaceLR (kC nC kA nA : Rat) : Rat :=
  laplaceRate kC nC / laplaceRate kA nA

/-- Creator-vs-Agent likelihood ratio under Jeffreys smoothing:
`jeffreysRate kC nC / jeffreysRate kA nA`. At `nC = nA = 12` and `kC = 12`,
this simplifies to `25 / (2 * kA + 1)`. -/
def jeffreysLR (kC nC kA nA : Rat) : Rat :=
  jeffreysRate kC nC / jeffreysRate kA nA

/-- The 10 empirically calibrated Hinge 3 evidence classes derived from the
12-figure Second-Temple mediator matrix (`SRC.EMPH.SECOND_TEMPLE.MEDIATOR_MATRIX`):
- `soleCosmicCreator`: unshared creation of all things (`0/12` mediators -> Laplace `13`, Jeffreys `25`).
- `corporateCulticLatreia`: public corporate liturgical worship (`0/12` Hurtado narrow -> `13`; `3/12` Segal-Boyarin broad -> `13/4`).
- `yhwhExclusiveTextTransfer`: transferring an exclusive YHWH text/title to the figure (`1/12` via `11Q13` Melchizedek on Ps 82 -> Laplace `13/2`, Jeffreys `25/3`).
- `instrumentalCreationAgency`: Wisdom/Logos-style instrumental mediation of creation (`2/12` mediators -> Laplace `13/3`, Jeffreys `5`).
- `reverentialProskynesis`: bowing/reverential homage (`3/12` mediators -> Laplace `13/4`, Jeffreys `25/7`).
- `divineTitlePredication`: applying a divine title (`elohim` / `theos` / `kyrios`) (`5/12` mediators -> Laplace `13/6`, Jeffreys `25/11`).
- `exaltedThroneOrJudge`: heavenly enthronement or eschatological judge role (`5/12` mediators -> Laplace `13/6`, Jeffreys `25/11`).
- `subordinationOrLimitation`: explicit ignorance, dependence, or conferred authority (`0/12` Creator vs. `12/12` Agent -> Laplace `1/13`, Jeffreys `1/25`).
- `instrumentalAgentReading`: reciprocal of `instrumentalCreationAgency` when reading a passage as purely instrumental agency (`3/13` Laplace, `1/5` Jeffreys).
- `sharedTitleOrThroneAgentReading`: reciprocal of `divineTitlePredication` when reading a passage as delegated title/throne (`6/13` Laplace, `11/25` Jeffreys). -/
inductive Hinge3EvidenceClass where
  | soleCosmicCreator | corporateCulticLatreia | yhwhExclusiveTextTransfer
  | instrumentalCreationAgency | reverentialProskynesis | divineTitlePredication
  | exaltedThroneOrJudge | subordinationOrLimitation | instrumentalAgentReading
  | sharedTitleOrThroneAgentReading
  deriving DecidableEq, Repr

private abbrev mediatorId := "SRC.EMPH.SECOND_TEMPLE.MEDIATOR_MATRIX"
private abbrev predicateId := "SRC.EMPH.LXX_MT.DIVINE_PREDICATES"

private def mediatorN := registeredPoint mediatorId "mediator_corpus_n"
private def instrumentCount := registeredPoint mediatorId "f3_instrumental_creation_count"
private def titleCount := registeredPoint mediatorId "f1_divine_title_count"
private def soleCount := registeredPoint mediatorId "f4_sole_creator_count"
private def transferCount := registeredPoint mediatorId "f8_yhwh_text_transfer_count"

/-- Compute the smoothed Creator-vs-Agent likelihood ratio for each of the 10
evidence classes directly from the 12-figure Second-Temple mediator registry:
- `lr`: smoothing rule (`laplaceLR` or `jeffreysLR`).
- `broad`: if `false`, uses Hurtado's narrow corporate cultic latreia count
  (`0/12`); if `true`, uses Segal-Boyarin's maximal veneration count (`3/12`).
- `transferCountArg`: explicit YHWH-text transfer tally so sensitivity audits
  can compare `k = 0`, the honest registered `k = 1` (`11Q13` Melchizedek
  applying Ps 82), and broad `k = 2`. -/
def classLRAtTransferCount (lr : Rat → Rat → Rat → Rat → Rat) (broad : Bool)
    (transferCountArg : Rat) (cls : Hinge3EvidenceClass) : Rat :=
  let positive (k : Rat) := lr mediatorN mediatorN k mediatorN
  match cls with
  | .soleCosmicCreator => positive soleCount
  | .corporateCulticLatreia =>
    positive (if broad then
      registeredPoint mediatorId "f7_maximal_veneration_segal_boyarin_sensitivity_count"
    else registeredPoint mediatorId "f7_corporate_cultic_latreia_hurtado_count")
  | .yhwhExclusiveTextTransfer => positive transferCountArg
  | .instrumentalCreationAgency => positive instrumentCount
  | .reverentialProskynesis => positive (registeredPoint mediatorId "f6_proskynesis_count")
  | .divineTitlePredication => positive titleCount
  | .exaltedThroneOrJudge => positive (registeredPoint mediatorId "f5_throne_judge_count")
  | .subordinationOrLimitation =>
    lr 0 mediatorN (registeredPoint mediatorId "s1_subordination_conferred_count") mediatorN
  | .instrumentalAgentReading => (positive instrumentCount)⁻¹
  | .sharedTitleOrThroneAgentReading => (positive titleCount)⁻¹

/-- Live registry computation of the default Laplace class likelihood ratios
from `SRC.EMPH.SECOND_TEMPLE.MEDIATOR_MATRIX`, reading `f8_yhwh_text_transfer_count`
(`1/12`, `11Q13` Melchizedek) directly rather than borrowing `soleCount` (`0/12`). -/
def empiricalClassLR_live (cls : Hinge3EvidenceClass) : Rat :=
  classLRAtTransferCount laplaceLR false transferCount cls

/-- Kernel-verified O(1) materialization of `empiricalClassLR_live`, proved
identically equal to the live registry lookup by `empiricalClassLR_eq_live` so
downstream `decide +kernel` proofs avoid repeated full-registry scans. -/
def empiricalClassLR : Hinge3EvidenceClass → Rat
  | .soleCosmicCreator => 13
  | .corporateCulticLatreia => 13
  | .yhwhExclusiveTextTransfer => 13 / 2
  | .instrumentalCreationAgency => 13 / 3
  | .reverentialProskynesis => 13 / 4
  | .divineTitlePredication => 13 / 6
  | .exaltedThroneOrJudge => 13 / 6
  | .subordinationOrLimitation => 1 / 13
  | .instrumentalAgentReading => 3 / 13
  | .sharedTitleOrThroneAgentReading => 6 / 13

/-- Certifies that every O(1) cached class likelihood ratio in `empiricalClassLR`
matches its live registry formula `empiricalClassLR_live` across all 10 classes. -/
theorem empiricalClassLR_eq_live (cls : Hinge3EvidenceClass) :
    empiricalClassLR cls = empiricalClassLR_live cls := by
  cases cls <;> decide +kernel

/-- Broad sensitivity row using Segal-Boyarin maximal veneration (`3/12` -> `13/4`)
and an upper transfer sensitivity tally of `2/12` (`instrumentCount` -> `13/3`). -/
def empiricalClassLR_segalBoyarin (cls : Hinge3EvidenceClass) : Rat :=
  classLRAtTransferCount laplaceLR true instrumentCount cls

/-- Jeffreys-smoothed class likelihood ratios using the registered
`f8_yhwh_text_transfer_count` tally (`1/12` -> `25/3`, and `0/12` -> `25`). -/
def empiricalClassLR_jeffreys (cls : Hinge3EvidenceClass) : Rat :=
  classLRAtTransferCount jeffreysLR false transferCount cls

/-- Exact Laplace transfer-class likelihood ratios under `k = 0` (`13`), honest
registered `11Q13` `k = 1` (`13/2`), and broad sensitivity `k = 2` (`13/3`). -/
theorem transfer_scenarios (k : Rat) :
    (k = 0 → classLRAtTransferCount laplaceLR false k .yhwhExclusiveTextTransfer = 13) ∧
    (k = 1 → classLRAtTransferCount laplaceLR false k .yhwhExclusiveTextTransfer = 13 / 2) ∧
    (k = 2 → classLRAtTransferCount laplaceLR true k .yhwhExclusiveTextTransfer = 13 / 3) := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> decide +kernel

/-- Canonical column ordering of all 10 Hinge 3 evidence classes used in
`empirical_class_rows_exact`. -/
def evidenceClasses : List Hinge3EvidenceClass :=
  [.soleCosmicCreator, .corporateCulticLatreia, .yhwhExclusiveTextTransfer,
   .instrumentalCreationAgency, .reverentialProskynesis, .divineTitlePredication,
   .exaltedThroneOrJudge, .subordinationOrLimitation, .instrumentalAgentReading,
   .sharedTitleOrThroneAgentReading]

/-- Exact verification of all 10 class likelihood ratios across the three
calibration rows: default Laplace (`[13, 13, 13/2, ...]`), Segal-Boyarin broad
(`corporateCulticLatreia = 13/4`, `yhwhExclusiveTextTransfer = 13/3`), and
Jeffreys (`[25, 25, 25/3, 5, ...]`). -/
theorem empirical_class_rows_exact :
    evidenceClasses.map empiricalClassLR =
      [13, 13, 13/2, 13/3, 13/4, 13/6, 13/6, 1/13, 3/13, 6/13] ∧
    evidenceClasses.map empiricalClassLR_segalBoyarin =
      [13, 13/4, 13/3, 13/3, 13/4, 13/6, 13/6, 1/13, 3/13, 6/13] ∧
    evidenceClasses.map empiricalClassLR_jeffreys =
      [25, 25, 25/3, 5, 25/7, 25/11, 25/11, 1/25, 1/5, 11/25] := by
  decide +kernel

/-- Positivity check ensuring every class likelihood ratio is strictly positive
under Laplace, Segal-Boyarin broad, and Jeffreys calibrations. -/
theorem empirical_class_rates_pos (cls : Hinge3EvidenceClass) :
    0 < empiricalClassLR cls ∧ 0 < empiricalClassLR_segalBoyarin cls ∧
    0 < empiricalClassLR_jeffreys cls := by
  cases cls <;> decide +kernel

/-- Strict positivity of the default Laplace class likelihood ratio. -/
theorem empiricalClassLR_pos (cls : Hinge3EvidenceClass) : 0 < empiricalClassLR cls :=
  (empirical_class_rates_pos cls).1

/-- Explicit Creator base-rate parameterization for Hinge 3 class likelihood
ratios: replaces the implicit `12/12` (`13/14` Laplace-smoothed) Creator hit
rate with an explicit parameter `pCreator ∈ (0, 1)` for `P(feature | Creator)`
(and `1 - pCreator` for `P(subordination | Creator)`), while keeping the exact
Laplace-smoothed Second-Temple mediator denominator `laplaceRate k mediatorN`
from `SRC.EMPH.SECOND_TEMPLE.MEDIATOR_MATRIX`. At `pCreator = 13/14`, recovers
`empiricalClassLR` identically across all 10 classes. -/
def classLRWithCreatorRate (pCreator : Rat) (cls : Hinge3EvidenceClass) : Rat :=
  let positive (k : Rat) := pCreator / laplaceRate k mediatorN
  match cls with
  | .soleCosmicCreator => positive soleCount
  | .corporateCulticLatreia =>
    positive (registeredPoint mediatorId "f7_corporate_cultic_latreia_hurtado_count")
  | .yhwhExclusiveTextTransfer => positive transferCount
  | .instrumentalCreationAgency => positive instrumentCount
  | .reverentialProskynesis => positive (registeredPoint mediatorId "f6_proskynesis_count")
  | .divineTitlePredication => positive titleCount
  | .exaltedThroneOrJudge => positive (registeredPoint mediatorId "f5_throne_judge_count")
  | .subordinationOrLimitation =>
    (1 - pCreator) / laplaceRate (registeredPoint mediatorId "s1_subordination_conferred_count") mediatorN
  | .instrumentalAgentReading => (positive instrumentCount)⁻¹
  | .sharedTitleOrThroneAgentReading => (positive titleCount)⁻¹

/-- At the `12/12` Laplace baseline (`pCreator = 13/14`), `classLRWithCreatorRate`
agrees identically with `empiricalClassLR` across all 10 evidence classes. -/
theorem classLRWithCreatorRate_eq_laplace_baseline (cls : Hinge3EvidenceClass) :
    classLRWithCreatorRate (13 / 14) cls = empiricalClassLR cls := by
  cases cls <;> decide +kernel

/-- Exact sensitivity comparison across `pCreator ∈ {3/4, 5/6, 13/14}` showing how
weaker Creator feature expectations lower positive Creator likelihood ratios and
soften the subordination penalty relative to the `12/12` (`13/14`) Laplace baseline:
- `soleCosmicCreator`: `21/2` (`10.5`) < `35/3` (`~11.67`) < `13` (all `> 8`).
- `yhwhExclusiveTextTransfer`: `21/4` (`5.25`) < `35/6` (`~5.83`) < `13/2` (`6.5`).
- `instrumentalCreationAgency`: `7/2` (`3.5`) < `35/9` (`~3.89`) < `13/3` (`~4.33`).
- `subordinationOrLimitation`: `1/13` < `7/39` < `7/26` (weaker `pCreator` raises `1 - pCreator`). -/
theorem classLRWithCreatorRate_sensitivity_exact :
    classLRWithCreatorRate (3 / 4) .soleCosmicCreator = 21 / 2 ∧
    classLRWithCreatorRate (5 / 6) .soleCosmicCreator = 35 / 3 ∧
    classLRWithCreatorRate (13 / 14) .soleCosmicCreator = 13 ∧
    (8 < classLRWithCreatorRate (3 / 4) .soleCosmicCreator ∧
     classLRWithCreatorRate (3 / 4) .soleCosmicCreator < classLRWithCreatorRate (5 / 6) .soleCosmicCreator ∧
     classLRWithCreatorRate (5 / 6) .soleCosmicCreator < classLRWithCreatorRate (13 / 14) .soleCosmicCreator) ∧
    classLRWithCreatorRate (3 / 4) .yhwhExclusiveTextTransfer = 21 / 4 ∧
    classLRWithCreatorRate (5 / 6) .yhwhExclusiveTextTransfer = 35 / 6 ∧
    classLRWithCreatorRate (13 / 14) .yhwhExclusiveTextTransfer = 13 / 2 ∧
    classLRWithCreatorRate (3 / 4) .instrumentalCreationAgency = 7 / 2 ∧
    classLRWithCreatorRate (5 / 6) .instrumentalCreationAgency = 35 / 9 ∧
    classLRWithCreatorRate (13 / 14) .instrumentalCreationAgency = 13 / 3 ∧
    classLRWithCreatorRate (3 / 4) .subordinationOrLimitation = 7 / 26 ∧
    classLRWithCreatorRate (5 / 6) .subordinationOrLimitation = 7 / 39 ∧
    classLRWithCreatorRate (13 / 14) .subordinationOrLimitation = 1 / 13 ∧
    (classLRWithCreatorRate (13 / 14) .subordinationOrLimitation < classLRWithCreatorRate (5 / 6) .subordinationOrLimitation ∧
     classLRWithCreatorRate (5 / 6) .subordinationOrLimitation < classLRWithCreatorRate (3 / 4) .subordinationOrLimitation) := by
  decide +kernel

/-- Alternative Masoretic-Text-scaled sole-creator likelihood ratio scoring all
48 occurrences of Hebrew `bara` (`H1254`, Qal + Niphal) on the Creator side
against `0/12` mediators (`(49/50) / (1/14) = 343/25 = 13.72`, closely matching
the matched-denominator baseline `13`). -/
def mtScaledSoleCreatorLR : Rat :=
  let n := registeredPoint predicateId "mt_h1254_creation"
  laplaceLR n n soleCount mediatorN

/-- Certifies the MT/LXX predicate-corpus anchors: `bara` totals `48` tokens,
`mtScaledSoleCreatorLR = 343/25`, LXX `latreuo` addresses `kyrios/theos` `87`
times vs. `0` times for angels, and Hurtado's devotional pattern counts `6`
distinctive features. -/
theorem predicate_corpus_anchors :
    registeredPoint predicateId "mt_h1254a_qal" + registeredPoint predicateId "mt_h1254a_niphal" =
      registeredPoint predicateId "mt_h1254_creation" ∧
    registeredPoint predicateId "mt_h1254_creation" = 48 ∧ mtScaledSoleCreatorLR = 343/25 ∧
    registeredPoint predicateId "lxx_latreuo_kyrios_theos" = 87 ∧
    registeredPoint predicateId "lxx_latreuo_aggelos" = 0 ∧
    registeredPoint mediatorId "hurtado_devotional_features_count" = 6 := by
  decide +kernel

/-! ## Binary descriptions of the five formal specifications -/

/-- The 8 primitive sorts and axioms used to build symmetric MDL specifications
for both Creator and Commissioned-Agent hypotheses in one shared 3-bit prefix-free
alphabet (`log2(8) = 3` bits per token, exact Kraft sum `= 1`):
- `sortDivineGround`: ontological sort for the uncreated divine ground.
- `sortCreatedOrder`: ontological sort for contingent created beings.
- `sortSuperAngelicMediator`: extra intermediate ontological sort posited by
  super-angelic Agent models between Creator and ordinary creatures.
- `axiomUnsharedCreationAndLatreia`: baseline monotheistic boundary reserving
  creation and cultic worship to the divine ground.
- `axiomRelationalHypostaticDistinction`: internal relational distinction inside
  the divine identity (shared by both simple and two-natures Creator specs).
- `axiomIncarnateKenoticLimitation`: Creator's extra two-natures/kenotic clause
  accounting for human limitation sayings (`+3` bits: `12 -> 15` bits).
- `axiomDelegatedSubordinateAgency`: Agent's core clause casting the figure as
  a commissioned subordinate envoy (`12` bits total for strict monotheism).
- `axiomAdHocCulticLatreiaException`: Agent's extra exception clause permitting
  corporate cultic worship of a created envoy (`+3` bits: `12 -> 15` bits,
  matching Creator's `15` bits symmetrically). -/
inductive FormalAxiomToken where
  | sortDivineGround | sortCreatedOrder | sortSuperAngelicMediator
  | axiomUnsharedCreationAndLatreia | axiomRelationalHypostaticDistinction
  | axiomIncarnateKenoticLimitation | axiomDelegatedSubordinateAgency
  | axiomAdHocCulticLatreiaException
  deriving DecidableEq, Repr

/-- Exact 3-bit fixed-length binary codeword assigned to each of the 8 primitive
specification tokens (`000` through `111`). -/
def tokenWord : FormalAxiomToken → List Bool
  | .sortDivineGround => [false, false, false]
  | .sortCreatedOrder => [false, false, true]
  | .sortSuperAngelicMediator => [false, true, false]
  | .axiomUnsharedCreationAndLatreia => [false, true, true]
  | .axiomRelationalHypostaticDistinction => [true, false, false]
  | .axiomIncarnateKenoticLimitation => [true, false, true]
  | .axiomDelegatedSubordinateAgency => [true, true, false]
  | .axiomAdHocCulticLatreiaException => [true, true, true]

/-- Complete ordered enumeration of all 8 `FormalAxiomToken` primitives. -/
def formalTokens : List FormalAxiomToken :=
  [.sortDivineGround, .sortCreatedOrder, .sortSuperAngelicMediator,
   .axiomUnsharedCreationAndLatreia, .axiomRelationalHypostaticDistinction,
   .axiomIncarnateKenoticLimitation, .axiomDelegatedSubordinateAgency,
   .axiomAdHocCulticLatreiaException]

/-- Binary codebook consisting of all 8 three-bit codewords (exact Kraft sum `= 1`). -/
def mdlCodebook := formalTokens.map tokenWord

/-- Every `FormalAxiomToken` appears in `formalTokens` and has exact length `3` bits. -/
theorem token_coverage (t : FormalAxiomToken) : t ∈ formalTokens ∧ (tokenWord t).length = 3 := by
  cases t <;> decide

/-- Common monotheistic core (3 tokens = 9 bits) shared identically by every
Creator and Commissioned-Agent specification: divine ground, created order, and
the baseline unshared creation/latreia boundary. -/
private def commonSpecification : List FormalAxiomToken :=
  [.sortDivineGround, .sortCreatedOrder, .axiomUnsharedCreationAndLatreia]

/-- Simple Creator specification without a kenotic two-natures clause:
`commonSpecification` + `axiomRelationalHypostaticDistinction` = **12 bits** (4 tokens). -/
def specCreatorSimple := commonSpecification ++ [.axiomRelationalHypostaticDistinction]

/-- Full incarnational Creator specification paying the two-natures/kenotic
limitation clause: `specCreatorSimple` + `axiomIncarnateKenoticLimitation` = **15 bits** (5 tokens). -/
def specCreatorTwoNatures := specCreatorSimple ++ [.axiomIncarnateKenoticLimitation]

/-- Strict-monotheism Agent specification without any cultic-worship exception:
`commonSpecification` + `axiomDelegatedSubordinateAgency` = **12 bits** (4 tokens). -/
def specAgentStrictMonotheism := commonSpecification ++ [.axiomDelegatedSubordinateAgency]

/-- Minimal Agent specification that pays an explicit cultic-worship exception
clause: `specAgentStrictMonotheism` + `axiomAdHocCulticLatreiaException` = **15 bits** (5 tokens). -/
def specAgentCulticExceptionMinimal := specAgentStrictMonotheism ++ [.axiomAdHocCulticLatreiaException]

/-- Expanded Agent specification adding both an intermediate super-angelic sort
and a cultic-worship exception: **18 bits** (6 tokens). -/
def specAgentSuperAngelicCulticException :=
  specAgentStrictMonotheism ++ [.sortSuperAngelicMediator, .axiomAdHocCulticLatreiaException]

/-- Total bit length of a specification obtained by concatenating its 3-bit token codewords. -/
def specBits (spec : List FormalAxiomToken) : Nat := (spec.flatMap tokenWord).length

/-- Signed MDL bit difference `specBits creator - specBits agent`: positive
penalizes Creator (`2^(-d)`), zero is parity, negative penalizes Agent. -/
def extraBits (creator agent : List FormalAxiomToken) : Int :=
  (specBits creator : Int) - (specBits agent : Int)

/-- `+3` bits: two-natures Creator (`15`) minus strict-monotheism Agent (`12`). -/
def mdlExtraBits_creatorTwoNatures_vs_agentStrict :=
  extraBits specCreatorTwoNatures specAgentStrictMonotheism

/-- `0` bits (exact parity): two-natures Creator (`15`) minus minimal cultic-exception Agent (`15`). -/
def mdlExtraBits_creatorTwoNatures_vs_agentCulticExceptionMinimal :=
  extraBits specCreatorTwoNatures specAgentCulticExceptionMinimal

/-- `-3` bits (Creator shorter): two-natures Creator (`15`) minus super-angelic cultic-exception Agent (`18`). -/
def mdlExtraBits_creatorTwoNatures_vs_agentSuperAngelicCulticException :=
  extraBits specCreatorTwoNatures specAgentSuperAngelicCulticException

/-- `0` bits (exact parity): simple Creator (`12`) minus strict-monotheism Agent (`12`). -/
def mdlExtraBits_creatorSimple_vs_agentStrict := extraBits specCreatorSimple specAgentStrictMonotheism

/-- Audit predicate certifying prefix-freeness, exact Kraft sum `= 1`, valid
coding-prior probability measure, exact specification bit lengths `[12, 15, 12, 15, 18]`,
and all four signed bit differences (`3`, `0`, `-3`, `0`). -/
def MDLCodebookAudit : Prop :=
  IsPrefixFree mdlCodebook ∧
  (mdlCodebook.map (fun w => (1 / 2 : ℝ) ^ w.length)).sum = 1 ∧
  IsProbabilityOn mdlCodebook.toFinset (fun w => codingPrior w.length) ∧
  [specCreatorSimple, specCreatorTwoNatures, specAgentStrictMonotheism,
    specAgentCulticExceptionMinimal, specAgentSuperAngelicCulticException].map specBits =
    [12, 15, 12, 15, 18] ∧
  mdlExtraBits_creatorTwoNatures_vs_agentStrict = 3 ∧
  mdlExtraBits_creatorTwoNatures_vs_agentCulticExceptionMinimal = 0 ∧
  mdlExtraBits_creatorTwoNatures_vs_agentSuperAngelicCulticException = -3 ∧
  mdlExtraBits_creatorSimple_vs_agentStrict = 0

/-- Machine-checked proof of `MDLCodebookAudit`. -/
theorem mdlCodebook_prefixFree_and_kraft_exact : MDLCodebookAudit := by
  have free : IsPrefixFree mdlCodebook := by unfold IsPrefixFree; decide
  have eqOne := le_antisymm (kraft_inequality free) (by
    norm_num [mdlCodebook, formalTokens, tokenWord])
  exact ⟨free, eqOne, (codingPrior_isProbabilityOn_iff free.nodup).2 eqOne,
    by decide, by decide, by decide, by decide, by decide⟩

/-! ## Wording overlap and the other hinge inputs -/

private abbrev intraId := "SRC.EMPH.SBLGNT.INTRA_STREAM_OVERLAP"
private abbrev crossId := "SRC.EMPH.SBLGNT.CROSS_STREAM_OVERLAP"

/-- Live registry lookup of intra-stream wording overlap rates (used as
copy-discounting parameters `c` inside `LogicEngine`):
- `"synoptic_parallel"`: Honore 1968 Matthew/Mark triple-tradition verbatim share (`376/863`).
- `"synoptic"`, `"johannine"`, `"pauline"`: SBLGNT measured content-bigram overlap.
- Six streams without a separate pair calibration (`hebrews_catholic`,
  `catholic_epistles`, `revelation`, `ot`, `second_temple`, `patristic`):
  Romans/Galatians content-bigram proxy (`116/1057`).
- Unrecognized/independent streams (`"independent"`): `0`. -/
def empiricalIntraStreamCopyRate_live : String → Rat
  | "synoptic_parallel" => registeredPoint synopticId "matt_mark_triple_verbatim_share"
  | "synoptic" => registeredPoint intraId "nt_intra_mk_mt_content_2gram"
  | "johannine" => registeredPoint intraId "nt_intra_jn_1jn_content_2gram"
  | "pauline" => registeredPoint intraId "nt_intra_eph_col_content_2gram"
  | "hebrews_catholic" | "catholic_epistles" | "revelation" | "ot" | "second_temple" | "patristic" =>
    registeredPoint intraId "nt_intra_ro_ga_content_2gram"
  | _ => 0

/-- Kernel-verified O(1) materialization of `empiricalIntraStreamCopyRate_live`
(proved identically equal for every stream by `empiricalIntraStreamCopyRate_eq_live`). -/
def empiricalIntraStreamCopyRate : String → Rat
  | "synoptic_parallel" => 376 / 863
  | "synoptic" => 1542 / 4789
  | "johannine" => 147 / 686
  | "pauline" => 98 / 707
  | "hebrews_catholic" | "catholic_epistles" | "revelation" | "ot" | "second_temple" | "patristic" =>
    116 / 1057
  | _ => 0

/-- Certifies that every O(1) cached intra-stream copy rate matches its live
registry lookup for all possible stream strings. -/
theorem empiricalIntraStreamCopyRate_eq_live (stream : String) :
    empiricalIntraStreamCopyRate stream = empiricalIntraStreamCopyRate_live stream := by
  have h1 : (376 / 863 : Rat) = registeredPoint synopticId "matt_mark_triple_verbatim_share" := by decide +kernel
  have h2 : (1542 / 4789 : Rat) = registeredPoint intraId "nt_intra_mk_mt_content_2gram" := by decide +kernel
  have h3 : (147 / 686 : Rat) = registeredPoint intraId "nt_intra_jn_1jn_content_2gram" := by decide +kernel
  have h4 : (98 / 707 : Rat) = registeredPoint intraId "nt_intra_eph_col_content_2gram" := by decide +kernel
  have h5 : (116 / 1057 : Rat) = registeredPoint intraId "nt_intra_ro_ga_content_2gram" := by decide +kernel
  unfold empiricalIntraStreamCopyRate empiricalIntraStreamCopyRate_live
  split <;> first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | rfl

/-- Live SBLGNT cross-stream 5-gram excess over Hellenistic Greek control (`~0.00218`). -/
def empiricalCrossStreamRate_5gramExcess_live := registeredPoint crossId "nt_cross_5gram_excess_mean"
/-- Live SBLGNT cross-stream 4-gram excess over Hellenistic Greek control (`~0.00697`, default in `LogicEngine`). -/
def empiricalCrossStreamRate_4gramExcess_live := registeredPoint crossId "nt_cross_4gram_excess_mean"
/-- Live SBLGNT raw cross-stream content-bigram mean (`~0.09277`, conservative high-overlap stress test). -/
def empiricalCrossStreamRate_content2gram_live := registeredPoint crossId "nt_cross_content_2gram_mean"

/-- O(1) materialized cross-stream 5-gram excess rate. -/
def empiricalCrossStreamRate_5gramExcess : Rat := 105111223935810847 / 48298764163098649200
/-- O(1) materialized cross-stream 4-gram excess rate (default cross-stream rate). -/
def empiricalCrossStreamRate_4gramExcess : Rat := 195246974651116547 / 28031885440462457400
/-- O(1) materialized raw cross-stream content-bigram overlap rate. -/
def empiricalCrossStreamRate_content2gram : Rat := 1373111472096251 / 14801876675100060

/-- Certifies all three O(1) cross-stream rates equal their live registry values. -/
theorem empiricalCrossStreamRates_eq_live :
    empiricalCrossStreamRate_5gramExcess = empiricalCrossStreamRate_5gramExcess_live ∧
    empiricalCrossStreamRate_4gramExcess = empiricalCrossStreamRate_4gramExcess_live ∧
    empiricalCrossStreamRate_content2gram = empiricalCrossStreamRate_content2gram_live := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The three measured SBLGNT cross-stream overlap rates ordered from tightest
(5-gram excess) to most conservative (raw content-bigram mean). -/
def measuredCrossStreamRates : List Rat :=
  [empiricalCrossStreamRate_5gramExcess, empiricalCrossStreamRate_4gramExcess,
   empiricalCrossStreamRate_content2gram]

/-- Exact rational readout of the three measured cross-stream overlap rates. -/
theorem measuredCrossStreamRates_exact :
    measuredCrossStreamRates =
      [105111223935810847/48298764163098649200, 195246974651116547/28031885440462457400,
       1373111472096251/14801876675100060] := rfl

/-- Intuitive human-readable brackets for the three cross-stream overlap rates:
5-gram excess `< 0.25%`, 4-gram excess in `(0.5%, 1%)`, and raw content-2gram
in `(9%, 10%)`. -/
def CrossStreamBrackets : Prop :=
  (0 < empiricalCrossStreamRate_5gramExcess ∧ empiricalCrossStreamRate_5gramExcess < 1/400) ∧
  (1/200 < empiricalCrossStreamRate_4gramExcess ∧ empiricalCrossStreamRate_4gramExcess < 1/100) ∧
  (9/100 < empiricalCrossStreamRate_content2gram ∧ empiricalCrossStreamRate_content2gram < 1/10)

/-- Certifies `CrossStreamBrackets`. -/
theorem crossStream_brackets : CrossStreamBrackets := by
  unfold CrossStreamBrackets
  decide +kernel

/-- Exact rational readout of the intra-stream copy rates across all 10 named
textual stream labels. -/
theorem intraStream_rates_exact :
    ["synoptic_parallel", "synoptic", "johannine", "pauline", "hebrews_catholic",
     "catholic_epistles", "revelation", "ot", "second_temple", "patristic"].map
      empiricalIntraStreamCopyRate =
    [376/863, 1542/4789, 147/686, 98/707, 116/1057, 116/1057, 116/1057,
     116/1057, 116/1057, 116/1057] := rfl

-- Historical empirical registry accessors for Hinges 2, 4, and 5 retained for
-- transparent audit against `DDF.Sources` (note: trauma trajectory shares, UK
-- conferencing ROI, Sampson-Laub offending shares, Lally habit days, Crook
-- squid survival, Silurian predation, and fossil pupae are retired from scored
-- Hinge 2/4/5 verdicts in `LogicEngine`).
private abbrev trajectoryId := "SRC.EMPH.GALATZER_LEVY.2018"
private abbrev arrestId := "SRC.EMPH.SAMPSON_LAUB.2003"
private abbrev habitId := "SRC.EMPH.LALLY.2010"

/-- Live Galatzer-Levy 2018 chronic + delayed trauma trajectory share (`39/200`). -/
def hinge2EmpiricalAdverseCostRatio_live :=
  registeredPoint trajectoryId "chronic" + registeredPoint trajectoryId "delayed"
/-- Live Strang 2013 UK restorative conferencing benefit-to-cost ratio (`59/10`). -/
def hinge2EmpiricalRestorativeFactor_live := registeredPoint "SRC.EMPH.STRANG.2013" "uk_benefit_to_cost"
/-- Live Galatzer-Levy 2018 recovery trajectory share (`208/1000`). -/
def hinge2EmpiricalUnresolvedFactor_live := registeredPoint trajectoryId "recovery"
/-- Live Galatzer-Levy 2018 resilience-to-chronic ratio (`657/106`). -/
def hinge2EmpiricalDiagnosticSightingRatio_live :=
  registeredPoint trajectoryId "resilience" / registeredPoint trajectoryId "chronic"

/-- O(1) materialized Hinge 2 reference ratio (`39/200`, retired from scored Hinge 2). -/
def hinge2EmpiricalAdverseCostRatio : Rat := 39 / 200
/-- O(1) materialized Hinge 2 reference ratio (`59/10`, retired from scored Hinge 2). -/
def hinge2EmpiricalRestorativeFactor : Rat := 59 / 10
/-- O(1) materialized Hinge 2 reference ratio (`208/1000`, retired from scored Hinge 2). -/
def hinge2EmpiricalUnresolvedFactor : Rat := 208 / 1000
/-- O(1) materialized Hinge 2 reference ratio (`657/106`, retired from scored Hinge 2). -/
def hinge2EmpiricalDiagnosticSightingRatio : Rat := 657 / 106

/-- Recover the common reporting denominator (`1000`) from all six Sampson-Laub
2003 offending-trajectory shares. The high-rate chronic share alone reduces to
`4/125`. -/
def hinge4EmpiricalDesistanceCapDen_live : Nat :=
  [registeredPoint arrestId "moderate_rate_desister", registeredPoint arrestId "low_rate_chronic_i",
   registeredPoint arrestId "classic_desister", registeredPoint arrestId "moderate_rate_chronic",
   registeredPoint arrestId "low_rate_chronic_ii", registeredPoint arrestId "high_rate_chronic"].foldl
    (fun d share => Nat.lcm d share.den) 1

/-- Live numerator (`32`) of the Sampson-Laub high-rate chronic share (`32/1000`). -/
def hinge4EmpiricalDesistanceCapNum_live : Nat :=
  (registeredPoint arrestId "high_rate_chronic" * (hinge4EmpiricalDesistanceCapDen_live : Rat)).num.toNat

/-- Live Lally 2010 median habit-formation time (`66` days). -/
def hinge4EmpiricalHabitMedianDays_live : Nat :=
  (registeredPoint habitId "time_to_threshold_days").num.toNat

/-- O(1) materialized Sampson-Laub denominator (`1000`, retired from scored Hinge 4). -/
def hinge4EmpiricalDesistanceCapDen : Nat := 1000
/-- O(1) materialized Sampson-Laub numerator (`32`, retired from scored Hinge 4). -/
def hinge4EmpiricalDesistanceCapNum : Nat := 32
/-- O(1) materialized Lally median days (`66`, retired from scored Hinge 4). -/
def hinge4EmpiricalHabitMedianDays : Nat := 66

/-- Live Crook 2014 squid survival difference (injured minus anesthetized-injured: `21/80`). -/
def hinge5EmpiricalReserveWeight_live :=
  registeredPoint squidId "survival_injured" - registeredPoint squidId "survival_injured_anesthesia"
/-- Live Huntley & Kowalewski 2007 complement of Paleozoic Silurian predation (`3/5`). -/
def hinge5EmpiricalSelectiveCap_live :=
  1 - registeredPoint "SRC.EMPH.HUNTLEY_KOWALEWSKI.2007" "paleozoic_silurian_max"

/-- Live van de Kamp 2018 fossil parasitized pupae count (`55`). The two fossil
fractions in the registry retain the event count in opposite numerator/denominator positions. -/
def hinge5EmpiricalEpisodeCount_live : Nat :=
  (registeredPoint fossilId "events_in_reported_eophora_group").num.toNat

/-- O(1) materialized Crook 2014 survival delta (`21/80`, retired from scored Hinge 5). -/
def hinge5EmpiricalReserveWeight : Rat := 21 / 80
/-- O(1) materialized Silurian predation complement (`3/5`, retired from scored Hinge 5). -/
def hinge5EmpiricalSelectiveCap : Rat := 3 / 5
/-- O(1) materialized fossil parasitoid episode count (`55`, retired from scored Hinge 5). -/
def hinge5EmpiricalEpisodeCount : Nat := 55

/-- Certifies all 10 O(1) historical Hinge 2/4/5 accessors match their live registry lookups. -/
theorem hinge245_accessors_eq_live :
    hinge2EmpiricalAdverseCostRatio = hinge2EmpiricalAdverseCostRatio_live ∧
    hinge2EmpiricalRestorativeFactor = hinge2EmpiricalRestorativeFactor_live ∧
    hinge2EmpiricalUnresolvedFactor = hinge2EmpiricalUnresolvedFactor_live ∧
    hinge2EmpiricalDiagnosticSightingRatio = hinge2EmpiricalDiagnosticSightingRatio_live ∧
    hinge4EmpiricalDesistanceCapNum = hinge4EmpiricalDesistanceCapNum_live ∧
    hinge4EmpiricalDesistanceCapDen = hinge4EmpiricalDesistanceCapDen_live ∧
    hinge4EmpiricalHabitMedianDays = hinge4EmpiricalHabitMedianDays_live ∧
    hinge5EmpiricalReserveWeight = hinge5EmpiricalReserveWeight_live ∧
    hinge5EmpiricalSelectiveCap = hinge5EmpiricalSelectiveCap_live ∧
    hinge5EmpiricalEpisodeCount = hinge5EmpiricalEpisodeCount_live := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- Exact values and threshold inequalities for the historical Hinge 2 reference ratios. -/
theorem hinge2_inputs_exact :
    hinge2EmpiricalAdverseCostRatio = 39/200 ∧ hinge2EmpiricalRestorativeFactor = 59/10 ∧
    hinge2EmpiricalUnresolvedFactor = 208/1000 ∧ hinge2EmpiricalDiagnosticSightingRatio = 657/106 ∧
    0 < hinge2EmpiricalAdverseCostRatio ∧ hinge2EmpiricalAdverseCostRatio < 1 ∧
    hinge2EmpiricalAdverseCostRatio * hinge2EmpiricalUnresolvedFactor < 1 ∧
    1 < hinge2EmpiricalAdverseCostRatio * hinge2EmpiricalRestorativeFactor ∧
    1 < hinge2EmpiricalDiagnosticSightingRatio := by decide +kernel

/-- Exact values and live-registry agreement for the historical Hinge 4 reference parameters. -/
theorem hinge4_inputs_exact :
    hinge4EmpiricalDesistanceCapNum = 32 ∧ hinge4EmpiricalDesistanceCapDen = 1000 ∧
    (hinge4EmpiricalDesistanceCapNum : Rat) / hinge4EmpiricalDesistanceCapDen =
      empPoint arrestId "high_rate_chronic" ∧ hinge4EmpiricalHabitMedianDays = 66 ∧
    (hinge4EmpiricalHabitMedianDays : Rat) = empPoint habitId "time_to_threshold_days" := by
  decide +kernel

/-- Exact values and interval bounds for the historical Hinge 5 reference parameters. -/
theorem hinge5_inputs_exact :
    hinge5EmpiricalReserveWeight = 21/80 ∧ hinge5EmpiricalSelectiveCap = 3/5 ∧
    0 < hinge5EmpiricalReserveWeight ∧ hinge5EmpiricalReserveWeight < 1 ∧
    0 < hinge5EmpiricalSelectiveCap ∧ hinge5EmpiricalSelectiveCap < 1 ∧
    hinge5EmpiricalEpisodeCount = 55 ∧
    hinge5EmpiricalEpisodeCount = (registeredPoint fossilId "events_recognized_by_adult_wasp").den := by
  decide +kernel

/-! ## Monotone copy-star aggregation and description-length thresholds -/

/-- Extract the unique maximum value from a non-empty list of rationals alongside
the remaining elements in O(n), providing an order-invariant root for the
monotone copy-star aggregator. -/
def extractMax : List Rat → Option (Rat × List Rat)
  | [] => none
  | x :: xs =>
    match extractMax xs with
    | none => some (x, [])
    | some (m, rest) =>
      if m ≤ x then some (x, m :: rest) else some (m, x :: rest)

/-- Same-side direct LR-level monotone copy-star mixture for a list `fs` of
strictly supporting likelihood ratios (`w > 1`) at parameter `c ∈ [0, 1]`.
Roots the star at the strongest witness `w_max` and multiplies each remaining
witness `w` by the linear LR-level mixture `(1 - c) * w + c * 1`:
- `[] => 1`,
- `[w] => w`,
- `fs` with `>= 2` elements: `w_max * (rest.map (fun w => (1 - c) * w + c)).prod`
  (for two equal witnesses `[w, w]`, this equals `c * w + (1 - c) * w^2`).

Note: this is a direct LR-level monotone copy-star mixture over witness
likelihood ratios, NOT the generative shared-voice marginal probability ratio
`sharedVoiceMarginalLR c p q n = (c * p + (1 - c) * p^n) / (c * q + (1 - c) * q^n)`.
See `copyStar_vs_sharedVoiceMarginal_crossover` for the exact quantitative
comparison between the two models. -/
def sameSideCopyStar (c : Rat) (fs : List Rat) : Rat :=
  match extractMax fs with
  | none => 1
  | some (wMax, rest) =>
    wMax * (rest.map (fun w => (1 - c) * w + c)).prod

/-- Axiomatically valid direct LR-level monotone copy-star mixture aggregator
at parameter `c ∈ [0, 1]`:
1. Strict zero-falsification respect: if any witness satisfies `w ≤ 0`, returns `0`.
2. Exact neutral-witness invariance: witnesses with `w = 1` are ignored identically.
3. Exact Creator/Agent symmetry: supporting witnesses (`w > 1`) and opposing
   witnesses (`0 < w < 1`, inverted via `1 / w`) are each aggregated by
   `sameSideCopyStar` and combined as their ratio. -/
def monotoneCopyStarLR (c : Rat) (ws : List Rat) : Rat :=
  if ws.any (fun w => decide (w ≤ 0)) then 0
  else
    let creatorFs := ws.filter (fun w => decide (1 < w))
    let agentFs := ws.filter (fun w => decide (0 < w ∧ w < 1))
    sameSideCopyStar c creatorFs / sameSideCopyStar c (agentFs.map (1 / ·))

/-- Joint Creator-vs-Agent likelihood ratio for a bundle of stream factors `ws`
under the direct LR-level monotone copy-star mixture (`monotoneCopyStarLR`) at
copy-discount parameter `c ∈ [0, 1]`. Recovers the exact product `ws.prod` at
`c = 0`, the maximum witness at `c = 1` on supporting evidence, and `0` whenever
any witness falsifies (`w ≤ 0`). Distinct from the generative shared-voice
marginal probability ratio `sharedVoiceMarginalLR`. -/
def empiricalJointLR (c : Rat) (ws : List Rat) : Rat :=
  monotoneCopyStarLR c ws

/-! ### Bayesian Axiom Proofs for `empiricalJointLR` (`monotoneCopyStarLR`) -/

private theorem extractMax_eq_none_iff {xs : List Rat} :
    extractMax xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [extractMax]
  | cons x tl =>
    simp only [extractMax, reduceCtorEq, iff_false]
    cases extractMax tl with
    | none => exact Option.some_ne_none _
    | some p =>
      rcases p with ⟨m, rest⟩
      by_cases h : m ≤ x <;> simp [h]

private theorem extractMax_spec {xs : List Rat} {m : Rat} {rest : List Rat}
    (h : extractMax xs = some (m, rest)) :
    (m :: rest).Perm xs ∧ m ∈ xs ∧ ∀ x ∈ xs, x ≤ m := by
  induction xs generalizing m rest with
  | nil => simp [extractMax] at h
  | cons a tl ih =>
    unfold extractMax at h
    cases htl : extractMax tl with
    | none =>
      rw [htl] at h
      have hNil : tl = [] := extractMax_eq_none_iff.mp htl
      subst hNil
      injection h with hPair
      cases hPair
      exact ⟨List.Perm.refl _, List.mem_cons_self, fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact le_rfl
        · cases hmem⟩
    | some p =>
      rcases p with ⟨m0, rest0⟩
      rw [htl] at h
      obtain ⟨hPerm0, hMem0, hMax0⟩ := ih htl
      by_cases hle : m0 ≤ a
      · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨hPerm0.cons a, List.mem_cons_self, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxtl
        · exact le_rfl
        · exact (hMax0 x hxtl).trans hle
      · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨(List.Perm.swap a m0 rest0).trans (hPerm0.cons a),
          List.mem_cons_of_mem a hMem0, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxtl
        · exact le_of_not_ge hle
        · exact hMax0 x hxtl

private theorem sameSideCopyStar_perm (c : Rat) {xs ys : List Rat} (h : xs.Perm ys) :
    sameSideCopyStar c xs = sameSideCopyStar c ys := by
  unfold sameSideCopyStar
  cases hx : extractMax xs with
  | none =>
    have hNil : xs = [] := extractMax_eq_none_iff.mp hx
    subst hNil
    have hyNil : ys = [] := h.nil_eq.symm
    subst hyNil
    simp [extractMax]
  | some px =>
    rcases px with ⟨mx, rx⟩
    cases hy : extractMax ys with
    | none =>
      have hyNil : ys = [] := extractMax_eq_none_iff.mp hy
      subst hyNil
      have hxNil : xs = [] := h.symm.nil_eq.symm
      subst hxNil
      simp [extractMax] at hx
    | some py =>
      rcases py with ⟨my, ry⟩
      obtain ⟨hPx, hMxMem, hMxMax⟩ := extractMax_spec hx
      obtain ⟨hPy, hMyMem, hMyMax⟩ := extractMax_spec hy
      have hEqM : mx = my :=
        le_antisymm (hMyMax mx (h.mem_iff.mp hMxMem)) (hMxMax my (h.mem_iff.mpr hMyMem))
      subst hEqM
      have hPermCons : (mx :: rx).Perm (mx :: ry) := (hPx.trans h).trans hPy.symm
      have hPermRest : rx.Perm ry := List.Perm.cons_inv hPermCons
      dsimp only
      rw [(hPermRest.map (fun w => (1 - c) * w + c)).prod_eq]

private theorem sameSideCopyStar_pos {c : Rat} (hc1 : c ≤ 1)
    {fs : List Rat} (hgt : ∀ x ∈ fs, 1 ≤ x) :
    0 < sameSideCopyStar c fs := by
  unfold sameSideCopyStar
  cases hx : extractMax fs with
  | none => norm_num
  | some p =>
    rcases p with ⟨m, rest⟩
    obtain ⟨hPerm, hMem, _⟩ := extractMax_spec hx
    have hmPos : 0 < m := lt_of_lt_of_le (by norm_num) (hgt m hMem)
    have hProdPos : 0 < (rest.map (fun w => (1 - c) * w + c)).prod := by
      have hMemPos : ∀ y ∈ rest.map (fun w => (1 - c) * w + c), 0 < y := by
        intro y hy
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
        have hw1 : 1 ≤ w := hgt w (hPerm.mem_iff.mp (List.mem_cons_of_mem m hw))
        have hGe1 : 1 ≤ (1 - c) * w + c := by nlinarith
        exact lt_of_lt_of_le (by norm_num) hGe1
      exact List.prod_pos hMemPos
    exact mul_pos hmPos hProdPos

private theorem sameSideCopyStar_cons_ge {c w : Rat} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hw : 1 ≤ w)
    {fs : List Rat} (hfs : ∀ x ∈ fs, 1 ≤ x) :
    sameSideCopyStar c fs ≤ sameSideCopyStar c (w :: fs) := by
  unfold sameSideCopyStar
  cases hx : extractMax fs with
  | none =>
    simp only [extractMax, hx, List.map_nil, List.prod_nil, mul_one]
    exact hw
  | some p =>
    rcases p with ⟨m, rest⟩
    obtain ⟨hPerm, hMem, _⟩ := extractMax_spec hx
    have hm1 : 1 ≤ m := hfs m hMem
    have hProdPos : 0 < (rest.map (fun x => (1 - c) * x + c)).prod := by
      apply List.prod_pos
      intro y hy
      obtain ⟨x, hxMem, rfl⟩ := List.mem_map.mp hy
      have hx1 : 1 ≤ x := hfs x (hPerm.mem_iff.mp (List.mem_cons_of_mem m hxMem))
      have : 1 ≤ (1 - c) * x + c := by nlinarith
      exact lt_of_lt_of_le (by norm_num) this
    simp only [extractMax, hx]
    by_cases hmw : m ≤ w
    · simp only [hmw, ↓reduceIte, List.map_cons, List.prod_cons]
      have hId : w * ((1 - c) * m + c) - m = (1 - c) * m * (w - 1) + c * (w - m) := by ring
      have h1 : 0 ≤ (1 - c) * m * (w - 1) :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hc1) (by linarith)) (sub_nonneg.mpr hw)
      have h2 : 0 ≤ c * (w - m) := mul_nonneg hc0 (sub_nonneg.mpr hmw)
      have hStep : m ≤ w * ((1 - c) * m + c) := by linarith
      calc m * (rest.map (fun x => (1 - c) * x + c)).prod
          ≤ (w * ((1 - c) * m + c)) * (rest.map (fun x => (1 - c) * x + c)).prod :=
            mul_le_mul_of_nonneg_right hStep hProdPos.le
        _ = w * (((1 - c) * m + c) * (rest.map (fun x => (1 - c) * x + c)).prod) := by ring
    · simp only [hmw, ↓reduceIte, List.map_cons, List.prod_cons]
      have hStep : 1 ≤ (1 - c) * w + c := by nlinarith
      have hOldPos : 0 < m * (rest.map (fun x => (1 - c) * x + c)).prod :=
        mul_pos (lt_of_lt_of_le (by norm_num) hm1) hProdPos
      calc m * (rest.map (fun x => (1 - c) * x + c)).prod
          = 1 * (m * (rest.map (fun x => (1 - c) * x + c)).prod) := by ring
        _ ≤ ((1 - c) * w + c) * (m * (rest.map (fun x => (1 - c) * x + c)).prod) :=
            mul_le_mul_of_nonneg_right hStep hOldPos.le
        _ = m * (((1 - c) * w + c) * (rest.map (fun x => (1 - c) * x + c)).prod) := by ring

private theorem sameSideCopyStar_cons_gt {c w : Rat} (hc0 : 0 ≤ c) (hc1 : c < 1) (hw : 1 < w)
    {fs : List Rat} (hfs : ∀ x ∈ fs, 1 ≤ x) :
    sameSideCopyStar c fs < sameSideCopyStar c (w :: fs) := by
  unfold sameSideCopyStar
  cases hx : extractMax fs with
  | none =>
    simp only [extractMax, hx, List.map_nil, List.prod_nil, mul_one]
    exact hw
  | some p =>
    rcases p with ⟨m, rest⟩
    obtain ⟨hPerm, hMem, _⟩ := extractMax_spec hx
    have hm1 : 1 ≤ m := hfs m hMem
    have hProdPos : 0 < (rest.map (fun x => (1 - c) * x + c)).prod := by
      apply List.prod_pos
      intro y hy
      obtain ⟨x, hxMem, rfl⟩ := List.mem_map.mp hy
      have hx1 : 1 ≤ x := hfs x (hPerm.mem_iff.mp (List.mem_cons_of_mem m hxMem))
      have : 1 ≤ (1 - c) * x + c := by nlinarith
      exact lt_of_lt_of_le (by norm_num) this
    simp only [extractMax, hx]
    by_cases hmw : m ≤ w
    · simp only [hmw, ↓reduceIte, List.map_cons, List.prod_cons]
      have hId : w * ((1 - c) * m + c) - m = (1 - c) * m * (w - 1) + c * (w - m) := by ring
      have h1 : 0 < (1 - c) * m * (w - 1) :=
        mul_pos (mul_pos (sub_pos.mpr hc1) (by linarith)) (sub_pos.mpr hw)
      have h2 : 0 ≤ c * (w - m) := mul_nonneg hc0 (sub_nonneg.mpr hmw)
      have hStep : m < w * ((1 - c) * m + c) := by linarith
      calc m * (rest.map (fun x => (1 - c) * x + c)).prod
          < (w * ((1 - c) * m + c)) * (rest.map (fun x => (1 - c) * x + c)).prod :=
            mul_lt_mul_of_pos_right hStep hProdPos
        _ = w * (((1 - c) * m + c) * (rest.map (fun x => (1 - c) * x + c)).prod) := by ring
    · simp only [hmw, ↓reduceIte, List.map_cons, List.prod_cons]
      have hStep : 1 < (1 - c) * w + c := by nlinarith
      have hOldPos : 0 < m * (rest.map (fun x => (1 - c) * x + c)).prod :=
        mul_pos (lt_of_lt_of_le (by norm_num) hm1) hProdPos
      calc m * (rest.map (fun x => (1 - c) * x + c)).prod
          = 1 * (m * (rest.map (fun x => (1 - c) * x + c)).prod) := by ring
        _ < ((1 - c) * w + c) * (m * (rest.map (fun x => (1 - c) * x + c)).prod) :=
            mul_lt_mul_of_pos_right hStep hOldPos
        _ = m * (((1 - c) * w + c) * (rest.map (fun x => (1 - c) * x + c)).prod) := by ring

private theorem map_const_one_prod (xs : List Rat) :
    (xs.map (fun w => (1 - (1 : Rat)) * w + 1)).prod = 1 := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons, ih, mul_one]
    norm_num

private theorem sameSideCopyStar_zero (fs : List Rat) :
    sameSideCopyStar 0 fs = fs.prod := by
  unfold sameSideCopyStar
  cases hx : extractMax fs with
  | none =>
    have hNil : fs = [] := extractMax_eq_none_iff.mp hx
    subst hNil
    simp
  | some p =>
    rcases p with ⟨m, rest⟩
    obtain ⟨hPerm, _, _⟩ := extractMax_spec hx
    dsimp only
    have hMap : rest.map (fun w => (1 - (0 : Rat)) * w + 0) = rest := by
      simp
    rw [hMap, ← List.prod_cons, hPerm.prod_eq]

private theorem list_prod_le_prod_of_le {xs : List Rat} {f g : Rat → Rat}
    (hNonneg : ∀ x ∈ xs, 0 ≤ f x) (hLe : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).prod ≤ (xs.map g).prod := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hfa : 0 ≤ f a := hNonneg a List.mem_cons_self
    have hfg : f a ≤ g a := hLe a List.mem_cons_self
    have htlF : 0 ≤ (tl.map f).prod := List.prod_nonneg (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact hNonneg x (List.mem_cons_of_mem a hx))
    have htlLe : (tl.map f).prod ≤ (tl.map g).prod :=
      ih (fun x hx => hNonneg x (List.mem_cons_of_mem a hx))
         (fun x hx => hLe x (List.mem_cons_of_mem a hx))
    exact mul_le_mul hfg htlLe htlF (hfa.trans hfg)

/-- Antitonicity in the common-source copying rate `c`: increasing copying `c₁ ≤ c₂`
never increases `sameSideCopyStar c fs` on supporting evidence (`∀ x ∈ fs, 1 ≤ x`). -/
theorem sameSideCopyStar_antitone_c {c₁ c₂ : Rat} (hLe : c₁ ≤ c₂) (hc₂ : c₂ ≤ 1)
    {fs : List Rat} (hfs : ∀ x ∈ fs, 1 ≤ x) :
    sameSideCopyStar c₂ fs ≤ sameSideCopyStar c₁ fs := by
  unfold sameSideCopyStar
  cases hx : extractMax fs with
  | none => exact le_rfl
  | some p =>
    rcases p with ⟨m, rest⟩
    obtain ⟨hPerm, hMem, _⟩ := extractMax_spec hx
    have hmPos : 0 ≤ m := (by norm_num : (0 : Rat) ≤ 1).trans (hfs m hMem)
    apply mul_le_mul_of_nonneg_left _ hmPos
    apply list_prod_le_prod_of_le
    · intro x hxMem
      have hx1 : 1 ≤ x := hfs x (hPerm.mem_iff.mp (List.mem_cons_of_mem m hxMem))
      nlinarith
    · intro x hxMem
      have hx1 : 1 ≤ x := hfs x (hPerm.mem_iff.mp (List.mem_cons_of_mem m hxMem))
      nlinarith

/-- Axiom 1 (Exact Permutation Invariance): reordering witness likelihood ratios
never alters `empiricalJointLR`. -/
theorem empiricalJointLR_perm (c : Rat) {ws ws' : List Rat} (h : ws.Perm ws') :
    empiricalJointLR c ws = empiricalJointLR c ws' := by
  unfold empiricalJointLR monotoneCopyStarLR
  have hAny : ws.any (fun w => decide (w ≤ 0)) = ws'.any (fun w => decide (w ≤ 0)) := by
    cases hx : ws.any (fun w => decide (w ≤ 0)) with
    | true =>
      obtain ⟨w, hw, hle⟩ := List.any_eq_true.mp hx
      exact (List.any_eq_true.mpr ⟨w, h.mem_iff.mp hw, hle⟩).symm
    | false =>
      cases hy : ws'.any (fun w => decide (w ≤ 0)) with
      | false => rfl
      | true =>
        obtain ⟨w, hw, hle⟩ := List.any_eq_true.mp hy
        have h1 : ws.any (fun w => decide (w ≤ 0)) = true :=
          List.any_eq_true.mpr ⟨w, h.mem_iff.mpr hw, hle⟩
        rw [hx] at h1
        exact nomatch h1
  rw [hAny]
  split
  · rfl
  · dsimp only
    rw [sameSideCopyStar_perm c (h.filter (fun w => decide (1 < w))),
        sameSideCopyStar_perm c ((h.filter (fun w => decide (0 < w ∧ w < 1))).map (1 / ·))]

/-- Axiom 2a (Monotonicity on Supporting Evidence): for any `c ∈ [0, 1]` and any
strictly positive witness bundle `ws` (including mixed Creator/Agent bundles),
appending a supporting or neutral witness `w ≥ 1` NEVER decreases `empiricalJointLR`. -/
theorem empiricalJointLR_monotone_support {c w : Rat} {ws : List Rat}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hw : 1 ≤ w) (hPos : ∀ x ∈ ws, 0 < x) :
    empiricalJointLR c ws ≤ empiricalJointLR c (w :: ws) := by
  have hAnyWs : ws.any (fun x => decide (x ≤ 0)) = false := by
    cases h : ws.any (fun x => decide (x ≤ 0)) with
    | false => rfl
    | true =>
      obtain ⟨x, hx, hle⟩ := List.any_eq_true.mp h
      exact False.elim ((not_le.mpr (hPos x hx)) (of_decide_eq_true hle))
  have hwPos : 0 < w := lt_of_lt_of_le (by norm_num) hw
  have hAnyCons : (w :: ws).any (fun x => decide (x ≤ 0)) = false := by
    simp [hAnyWs, not_le.mpr hwPos]
  unfold empiricalJointLR monotoneCopyStarLR
  simp only [hAnyWs, hAnyCons, Bool.false_eq_true, ↓reduceIte]
  have hNotAg : decide (0 < w ∧ w < 1) = false :=
    decide_eq_false (fun h => not_lt.mpr hw h.2)
  have hAgEq : (w :: ws).filter (fun x => decide (0 < x ∧ x < 1)) =
      ws.filter (fun x => decide (0 < x ∧ x < 1)) := by
    simp only [List.filter_cons, hNotAg, Bool.false_eq_true, ↓reduceIte]
  rw [hAgEq]
  have hDenPos : 0 < sameSideCopyStar c ((ws.filter (fun x => decide (0 < x ∧ x < 1))).map (1 / ·)) := by
    apply sameSideCopyStar_pos hc1
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hxSpec : 0 < x ∧ x < 1 := of_decide_eq_true (List.mem_filter.mp hx).2
    rw [le_div_iff₀ hxSpec.1, one_mul]
    exact hxSpec.2.le
  by_cases hGt : 1 < w
  · have hCrEq : (w :: ws).filter (fun x => decide (1 < x)) =
        w :: ws.filter (fun x => decide (1 < x)) := by
      simp only [List.filter_cons, decide_eq_true hGt, ↓reduceIte]
    rw [hCrEq]
    apply div_le_div_of_nonneg_right _ hDenPos.le
    exact sameSideCopyStar_cons_ge hc0 hc1 hw (fun x hx => (of_decide_eq_true (List.mem_filter.mp hx).2).le)
  · have hCrEq : (w :: ws).filter (fun x => decide (1 < x)) =
        ws.filter (fun x => decide (1 < x)) := by
      simp only [List.filter_cons, decide_eq_false hGt, Bool.false_eq_true, ↓reduceIte]
    rw [hCrEq]

/-- Axiom 2b (Strict Monotonicity on Strictly Corroborating Evidence): whenever
`0 ≤ c < 1` and `1 < w`, appending `w` to any strictly positive witness bundle
`ws` STRICTLY increases `empiricalJointLR` (directly ruling out verdict reversals
from corroborating evidence). -/
theorem empiricalJointLR_strictMono_support {c w : Rat} {ws : List Rat}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hw : 1 < w) (hPos : ∀ x ∈ ws, 0 < x) :
    empiricalJointLR c ws < empiricalJointLR c (w :: ws) := by
  have hAnyWs : ws.any (fun x => decide (x ≤ 0)) = false := by
    cases h : ws.any (fun x => decide (x ≤ 0)) with
    | false => rfl
    | true =>
      obtain ⟨x, hx, hle⟩ := List.any_eq_true.mp h
      exact False.elim ((not_le.mpr (hPos x hx)) (of_decide_eq_true hle))
  have hwPos : 0 < w := lt_trans (by norm_num) hw
  have hAnyCons : (w :: ws).any (fun x => decide (x ≤ 0)) = false := by
    simp [hAnyWs, not_le.mpr hwPos]
  unfold empiricalJointLR monotoneCopyStarLR
  simp only [hAnyWs, hAnyCons, Bool.false_eq_true, ↓reduceIte]
  have hNotAg : decide (0 < w ∧ w < 1) = false :=
    decide_eq_false (fun h => not_lt.mpr hw.le h.2)
  have hAgEq : (w :: ws).filter (fun x => decide (0 < x ∧ x < 1)) =
      ws.filter (fun x => decide (0 < x ∧ x < 1)) := by
    simp only [List.filter_cons, hNotAg, Bool.false_eq_true, ↓reduceIte]
  have hCrEq : (w :: ws).filter (fun x => decide (1 < x)) =
      w :: ws.filter (fun x => decide (1 < x)) := by
    simp only [List.filter_cons, decide_eq_true hw, ↓reduceIte]
  rw [hAgEq, hCrEq]
  have hDenPos : 0 < sameSideCopyStar c ((ws.filter (fun x => decide (0 < x ∧ x < 1))).map (1 / ·)) := by
    apply sameSideCopyStar_pos hc1.le
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hxSpec : 0 < x ∧ x < 1 := of_decide_eq_true (List.mem_filter.mp hx).2
    rw [le_div_iff₀ hxSpec.1, one_mul]
    exact hxSpec.2.le
  apply div_lt_div_of_pos_right _ hDenPos
  exact sameSideCopyStar_cons_gt hc0 hc1 hw (fun x hx => (of_decide_eq_true (List.mem_filter.mp hx).2).le)

/-- Axiom 3 (Exact Neutral-Witness Invariance): appending a completely uninformative
witness (`LR = 1`) leaves `empiricalJointLR` identically unchanged at every `c`. -/
theorem empiricalJointLR_neutral_invariance (c : Rat) (ws : List Rat) :
    empiricalJointLR c (1 :: ws) = empiricalJointLR c ws := by
  unfold empiricalJointLR monotoneCopyStarLR
  have h1 : decide ((1 : Rat) ≤ 0) = false := by decide
  have h2 : decide ((1 : Rat) < 1) = false := by decide
  have h3 : decide ((0 : Rat) < 1 ∧ (1 : Rat) < 1) = false := by decide
  simp only [List.any_cons, List.filter_cons, h1, h2, h3, Bool.false_or, Bool.false_eq_true, ↓reduceIte]

/-- Axiom 4a (Exact Falsification Respect): any witness with `w ≤ 0` (including
a literal `P(E | Creator) = 0` refutation) forces `empiricalJointLR c ws = 0`. -/
theorem empiricalJointLR_falsification_zero (c : Rat) {ws : List Rat}
    (hZero : ∃ w ∈ ws, w ≤ 0) :
    empiricalJointLR c ws = 0 := by
  unfold empiricalJointLR monotoneCopyStarLR
  obtain ⟨w, hw, hle⟩ := hZero
  have hAny : ws.any (fun x => decide (x ≤ 0)) = true :=
    List.any_eq_true.mpr ⟨w, hw, decide_eq_true hle⟩
  simp [hAny]

/-- Corollary: `0 ∈ ws` always yields `empiricalJointLR c ws = 0`. -/
theorem empiricalJointLR_mem_zero (c : Rat) {ws : List Rat} (h0 : (0 : Rat) ∈ ws) :
    empiricalJointLR c ws = 0 :=
  empiricalJointLR_falsification_zero c ⟨0, h0, le_rfl⟩

private theorem prod_split_pos {ws : List Rat} (hPos : ∀ x ∈ ws, 0 < x) :
    (ws.filter (fun x => decide (1 < x))).prod *
      (ws.filter (fun x => decide (0 < x ∧ x < 1))).prod = ws.prod := by
  induction ws with
  | nil => simp
  | cons a tl ih =>
    have ha : 0 < a := hPos a List.mem_cons_self
    have htl := ih (fun x hx => hPos x (List.mem_cons_of_mem a hx))
    rcases lt_trichotomy a 1 with hlt | heq | hgt
    · have h1 : decide (1 < a) = false := decide_eq_false (not_lt.mpr hlt.le)
      have h2 : decide (0 < a ∧ a < 1) = true := decide_eq_true ⟨ha, hlt⟩
      simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte, List.prod_cons]
      calc (tl.filter (fun x => decide (1 < x))).prod *
            (a * (tl.filter (fun x => decide (0 < x ∧ x < 1))).prod)
          = a * ((tl.filter (fun x => decide (1 < x))).prod *
            (tl.filter (fun x => decide (0 < x ∧ x < 1))).prod) := by ring
        _ = a * tl.prod := by rw [htl]
    · subst heq
      have h1 : decide ((1 : Rat) < 1) = false := by decide
      have h2 : decide ((0 : Rat) < 1 ∧ (1 : Rat) < 1) = false := by decide
      simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte, List.prod_cons, one_mul]
      exact htl
    · have h1 : decide (1 < a) = true := decide_eq_true hgt
      have h2 : decide (0 < a ∧ a < 1) = false := decide_eq_false (fun h => not_lt.mpr hgt.le h.2)
      simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte, List.prod_cons, mul_assoc, htl]

private theorem map_one_div_prod (xs : List Rat) :
    (xs.map (1 / ·)).prod = 1 / xs.prod := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    field_simp

/-- Axiom 4b (Exact Independence Boundary): at `c = 0`, `empiricalJointLR 0 ws`
recovers the exact product `ws.prod` for every strictly positive witness bundle `ws`. -/
theorem empiricalJointLR_zero_copy {ws : List Rat} (hPos : ∀ w ∈ ws, 0 < w) :
    empiricalJointLR 0 ws = ws.prod := by
  have hAny : ws.any (fun x => decide (x ≤ 0)) = false := by
    cases h : ws.any (fun x => decide (x ≤ 0)) with
    | false => rfl
    | true =>
      obtain ⟨x, hx, hle⟩ := List.any_eq_true.mp h
      exact False.elim ((not_le.mpr (hPos x hx)) (of_decide_eq_true hle))
  unfold empiricalJointLR monotoneCopyStarLR
  simp only [hAny, Bool.false_eq_true, ↓reduceIte, sameSideCopyStar_zero, map_one_div_prod]
  rw [one_div, div_inv_eq_mul]
  exact prod_split_pos hPos

/-- Axiom 4c (Exact Full-Copy Boundary): at `c = 1`, for any non-empty bundle of
supporting/neutral witnesses (`∀ w ∈ w0 :: ws, 1 ≤ w`), `empiricalJointLR 1`
equals the maximum witness in the bundle. -/
theorem empiricalJointLR_full_copy {w0 : Rat} {ws : List Rat}
    (hGe1 : ∀ w ∈ w0 :: ws, 1 ≤ w) :
    empiricalJointLR 1 (w0 :: ws) ∈ w0 :: ws ∧
    ∀ w ∈ w0 :: ws, w ≤ empiricalJointLR 1 (w0 :: ws) := by
  have hAny : (w0 :: ws).any (fun x => decide (x ≤ 0)) = false := by
    cases h : (w0 :: ws).any (fun x => decide (x ≤ 0)) with
    | false => rfl
    | true =>
      obtain ⟨x, hx, hle⟩ := List.any_eq_true.mp h
      have h1 : 1 ≤ x := hGe1 x hx
      have h0 : x ≤ 0 := of_decide_eq_true hle
      linarith
  have hAgNil : (w0 :: ws).filter (fun x => decide (0 < x ∧ x < 1)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    have h1 : 1 ≤ x := hGe1 x hx
    simp [not_lt.mpr h1]
  unfold empiricalJointLR monotoneCopyStarLR
  simp only [hAny, Bool.false_eq_true, ↓reduceIte, hAgNil, List.map_nil, sameSideCopyStar,
    extractMax, div_one]
  set cfs := (w0 :: ws).filter (fun x => decide (1 < x))
  cases hEx : extractMax cfs with
  | none =>
    have hCfsNil : cfs = [] := extractMax_eq_none_iff.mp hEx
    have hAllOne : ∀ x ∈ w0 :: ws, x = 1 := by
      intro x hx
      have h1 : 1 ≤ x := hGe1 x hx
      have hNotGt : ¬ (1 < x) := by
        intro hgt
        have hMem : x ∈ cfs := List.mem_filter.mpr ⟨hx, decide_eq_true hgt⟩
        rw [hCfsNil] at hMem
        cases hMem
      exact le_antisymm (le_of_not_gt hNotGt) h1
    refine ⟨?_, fun w hw => (hAllOne w hw).le⟩
    have hw0 : w0 = 1 := hAllOne w0 List.mem_cons_self
    rw [← hw0]
    exact List.mem_cons_self
  | some p =>
    rcases p with ⟨m, rest⟩
    obtain ⟨_, hMemCfs, hMaxCfs⟩ := extractMax_spec hEx
    dsimp only
    rw [map_const_one_prod rest, mul_one]
    have hMemOrig : m ∈ w0 :: ws := (List.mem_filter.mp hMemCfs).1
    have hmGt1 : 1 < m := of_decide_eq_true (List.mem_filter.mp hMemCfs).2
    refine ⟨hMemOrig, fun w hw => ?_⟩
    by_cases hgt : 1 < w
    · exact hMaxCfs w (List.mem_filter.mpr ⟨hw, decide_eq_true hgt⟩)
    · exact (le_of_not_gt hgt).trans hmGt1.le

private theorem filter_inv_gt_one {ws : List Rat} (hPos : ∀ w ∈ ws, 0 < w) :
    (ws.map (1 / ·)).filter (fun x => decide (1 < x)) =
    (ws.filter (fun w => decide (0 < w ∧ w < 1))).map (1 / ·) := by
  induction ws with
  | nil => simp
  | cons a tl ih =>
    have ha : 0 < a := hPos a List.mem_cons_self
    have htl := ih (fun x hx => hPos x (List.mem_cons_of_mem a hx))
    have hIff : (1 < 1 / a) ↔ (0 < a ∧ a < 1) := by
      rw [lt_div_iff₀ ha, one_mul]
      exact ⟨fun h => ⟨ha, h⟩, fun h => h.2⟩
    by_cases hlt : 1 < 1 / a
    · have h2 : 0 < a ∧ a < 1 := hIff.mp hlt
      simp only [List.map_cons, List.filter_cons, decide_eq_true hlt, decide_eq_true h2,
        ↓reduceIte, htl]
    · have h2 : ¬ (0 < a ∧ a < 1) := fun h => hlt (hIff.mpr h)
      simp only [List.map_cons, List.filter_cons, decide_eq_false hlt, decide_eq_false h2,
        Bool.false_eq_true, ↓reduceIte, htl]

private theorem map_inv_filter_unit {ws : List Rat} (hPos : ∀ w ∈ ws, 0 < w) :
    ((ws.map (1 / ·)).filter (fun x => decide (0 < x ∧ x < 1))).map (1 / ·) =
    ws.filter (fun w => decide (1 < w)) := by
  induction ws with
  | nil => simp
  | cons a tl ih =>
    have ha : 0 < a := hPos a List.mem_cons_self
    have htl := ih (fun x hx => hPos x (List.mem_cons_of_mem a hx))
    have hInvPos : 0 < 1 / a := one_div_pos.mpr ha
    have hIff : (0 < 1 / a ∧ 1 / a < 1) ↔ (1 < a) := by
      rw [div_lt_one ha]
      exact ⟨fun h => h.2, fun h => ⟨hInvPos, h⟩⟩
    by_cases hlt : 0 < 1 / a ∧ 1 / a < 1
    · have h2 : 1 < a := hIff.mp hlt
      simp only [List.map_cons, List.filter_cons, decide_eq_true hlt, decide_eq_true h2,
        ↓reduceIte, htl, one_div_one_div]
    · have h2 : ¬ (1 < a) := fun h => hlt (hIff.mpr h)
      simp only [List.map_cons, List.filter_cons, decide_eq_false hlt, decide_eq_false h2,
        Bool.false_eq_true, ↓reduceIte, htl]

/-- Axiom 5 (Exact Creator/Agent Reciprocal Symmetry): inverting every positive
witness `w ↦ 1 / w` inverts `empiricalJointLR c` identically at every `c`. -/
theorem empiricalJointLR_reciprocal_symmetry (c : Rat) {ws : List Rat}
    (hPos : ∀ w ∈ ws, 0 < w) :
    empiricalJointLR c (ws.map (1 / ·)) = 1 / empiricalJointLR c ws := by
  have hAnyWs : ws.any (fun x => decide (x ≤ 0)) = false := by
    cases h : ws.any (fun x => decide (x ≤ 0)) with
    | false => rfl
    | true =>
      obtain ⟨x, hx, hle⟩ := List.any_eq_true.mp h
      exact False.elim ((not_le.mpr (hPos x hx)) (of_decide_eq_true hle))
  have hAnyInv : (ws.map (1 / ·)).any (fun x => decide (x ≤ 0)) = false := by
    cases h : (ws.map (1 / ·)).any (fun x => decide (x ≤ 0)) with
    | false => rfl
    | true =>
      obtain ⟨y, hy, hle⟩ := List.any_eq_true.mp h
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have hInvPos : 0 < 1 / x := one_div_pos.mpr (hPos x hx)
      exact False.elim ((not_le.mpr hInvPos) (of_decide_eq_true hle))
  unfold empiricalJointLR monotoneCopyStarLR
  simp only [hAnyWs, hAnyInv, Bool.false_eq_true, ↓reduceIte,
    filter_inv_gt_one hPos, map_inv_filter_unit hPos, one_div_div]

private theorem extractMax_replicate (k : Nat) (w : Rat) :
    extractMax (List.replicate (k + 1) w) = some (w, List.replicate k w) := by
  induction k with
  | zero => simp [extractMax]
  | succ j ih =>
    rw [List.replicate_succ]
    unfold extractMax
    rw [ih]
    simp [List.replicate_succ]

/-- Closed-form power reduction for `empiricalJointLR` on `n > 0` identical
supporting witnesses `w > 1`: equals `w * ((1 - c) * w + c) ^ (n - 1)`. -/
theorem empiricalJointLR_replicate {c w : Rat} {n : Nat} (hw : 1 < w) (hn : 0 < n) :
    empiricalJointLR c (List.replicate n w) = w * ((1 - c) * w + c) ^ (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hwPos : 0 < w := lt_trans (by norm_num) hw
  have hAny : (List.replicate (k + 1) w).any (fun x => decide (x ≤ 0)) = false := by
    cases h : (List.replicate (k + 1) w).any (fun x => decide (x ≤ 0)) with
    | false => rfl
    | true =>
      obtain ⟨x, hx, hle⟩ := List.any_eq_true.mp h
      rw [List.eq_of_mem_replicate hx] at hle
      exact False.elim ((not_le.mpr hwPos) (of_decide_eq_true hle))
  have hCr : (List.replicate (k + 1) w).filter (fun x => decide (1 < x)) = List.replicate (k + 1) w := by
    apply List.filter_eq_self.mpr
    intro x hx
    rw [List.eq_of_mem_replicate hx]
    exact decide_eq_true hw
  have hAg : (List.replicate (k + 1) w).filter (fun x => decide (0 < x ∧ x < 1)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    rw [List.eq_of_mem_replicate hx]
    simp [not_lt.mpr hw.le]
  unfold empiricalJointLR monotoneCopyStarLR
  simp only [hAny, Bool.false_eq_true, ↓reduceIte, hCr, hAg, List.map_nil, sameSideCopyStar,
    extractMax_replicate, extractMax, div_one, List.map_replicate, List.prod_replicate,
    Nat.succ_sub_one]

/-- Antitonicity of `empiricalJointLR` in the common-source copying rate `c` on
supporting bundles (`∀ w ∈ ws, 1 ≤ w`): lower copying never yields a smaller LR. -/
theorem empiricalJointLR_antitone_c {c₁ c₂ : Rat} (hLe : c₁ ≤ c₂) (hc₂ : c₂ ≤ 1)
    {ws : List Rat} (hGe1 : ∀ w ∈ ws, 1 ≤ w) :
    empiricalJointLR c₂ ws ≤ empiricalJointLR c₁ ws := by
  have hAny : ws.any (fun x => decide (x ≤ 0)) = false := by
    cases h : ws.any (fun x => decide (x ≤ 0)) with
    | false => rfl
    | true =>
      obtain ⟨x, hx, hle⟩ := List.any_eq_true.mp h
      have h1 : 1 ≤ x := hGe1 x hx
      have h0 : x ≤ 0 := of_decide_eq_true hle
      linarith
  have hAg : ws.filter (fun x => decide (0 < x ∧ x < 1)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp [not_lt.mpr (hGe1 x hx)]
  unfold empiricalJointLR monotoneCopyStarLR
  simp only [hAny, Bool.false_eq_true, ↓reduceIte, hAg, List.map_nil, sameSideCopyStar,
    extractMax, div_one]
  exact sameSideCopyStar_antitone_c hLe hc₂
    (fun x hx => (of_decide_eq_true (List.mem_filter.mp hx).2).le)

/-- Bundle certifying all five Bayesian aggregation axioms for `empiricalJointLR`
(permutation invariance, monotonicity and strict monotonicity on corroborating
evidence, neutral-witness invariance, zero-falsification / `c = 0` / `c = 1`
boundary laws, and Creator/Agent reciprocal symmetry). -/
def BayesianAggregatorAxioms : Prop :=
  (∀ c ws ws', ws.Perm ws' → empiricalJointLR c ws = empiricalJointLR c ws') ∧
  (∀ c w ws, 0 ≤ c → c ≤ 1 → 1 ≤ w → (∀ x ∈ ws, 0 < x) →
    empiricalJointLR c ws ≤ empiricalJointLR c (w :: ws)) ∧
  (∀ c w ws, 0 ≤ c → c < 1 → 1 < w → (∀ x ∈ ws, 0 < x) →
    empiricalJointLR c ws < empiricalJointLR c (w :: ws)) ∧
  (∀ c ws, empiricalJointLR c (1 :: ws) = empiricalJointLR c ws) ∧
  (∀ c ws, (0 : Rat) ∈ ws → empiricalJointLR c ws = 0) ∧
  (∀ ws, (∀ w ∈ ws, 0 < w) → empiricalJointLR 0 ws = ws.prod) ∧
  (∀ w0 ws, (∀ w ∈ w0 :: ws, 1 ≤ w) →
    empiricalJointLR 1 (w0 :: ws) ∈ w0 :: ws ∧
    ∀ w ∈ w0 :: ws, w ≤ empiricalJointLR 1 (w0 :: ws)) ∧
  (∀ c ws, (∀ w ∈ ws, 0 < w) →
    empiricalJointLR c (ws.map (1 / ·)) = 1 / empiricalJointLR c ws)

/-- Machine-checked proof of all five Bayesian aggregation axioms. -/
theorem empiricalJointLR_satisfies_bayesian_axioms : BayesianAggregatorAxioms :=
  ⟨fun c _ _ h => empiricalJointLR_perm c h,
   fun _ _ _ hc0 hc1 hw hpos => empiricalJointLR_monotone_support hc0 hc1 hw hpos,
   fun _ _ _ hc0 hc1 hw hpos => empiricalJointLR_strictMono_support hc0 hc1 hw hpos,
   empiricalJointLR_neutral_invariance,
   fun c _ h0 => empiricalJointLR_mem_zero c h0,
   fun _ hpos => empiricalJointLR_zero_copy hpos,
   fun _ _ hge => empiricalJointLR_full_copy hge,
   fun c _ hpos => empiricalJointLR_reciprocal_symmetry c hpos⟩

/-- Three-stream sensitivity bounds under `classLRWithCreatorRate` at
`empiricalCrossStreamRate_4gramExcess` across `pCreator ∈ {3/4, 5/6, 13/14}`:
even when Creator prevalence drops from `13/14` (`~92.9%`) down to `3/4` (`75%`),
both three-stream sole-creator (`> 1100`) and three-stream instrumental (`> 42`)
bundles strictly clear `strictMDLThreshold = 8` and remain strictly monotone in
`pCreator`. -/
theorem classLRWithCreatorRate_threeStream_clearance :
    let c := empiricalCrossStreamRate_4gramExcess
    let sole3 (p : Rat) := empiricalJointLR c (List.replicate 3 (classLRWithCreatorRate p .soleCosmicCreator))
    let inst3 (p : Rat) := empiricalJointLR c (List.replicate 3 (classLRWithCreatorRate p .instrumentalCreationAgency))
    (1100 < sole3 (3 / 4) ∧ sole3 (3 / 4) < sole3 (5 / 6) ∧ sole3 (5 / 6) < sole3 (13 / 14)) ∧
    (42 < inst3 (3 / 4) ∧ inst3 (3 / 4) < inst3 (5 / 6) ∧ inst3 (5 / 6) < inst3 (13 / 14)) := by
  decide +kernel

/-- Evidence factor required to clear the strict 3-bit two-natures coding
premium (`2^3 = 8`, comparing `specCreatorTwoNatures` at 15 bits against
`specAgentStrictMonotheism` at 12 bits). -/
def strictMDLThreshold : Rat := 2 ^ mdlExtraBits_creatorTwoNatures_vs_agentStrict

/-- Evidence factor required at equal specification length (`2^0 = 1`, comparing
`specCreatorTwoNatures` at 15 bits against `specAgentCulticExceptionMinimal` at 15 bits). -/
def bridgeMDLThreshold : Rat := 2 ^ mdlExtraBits_creatorTwoNatures_vs_agentCulticExceptionMinimal

/-- Certifies `strictMDLThreshold = 8` and `bridgeMDLThreshold = 1`. -/
theorem mdl_thresholds_exact : strictMDLThreshold = 8 ∧ bridgeMDLThreshold = 1 := by decide +kernel

/-- Three-stream creation bundle (Colossians 1, John 1, Hebrews 1:10-12):
Colossians 1 and John 1 take `.soleCosmicCreator`, while Hebrews 1 can be coded
either as `.soleCosmicCreator` or as `.yhwhExclusiveTextTransfer` (Psalm 102
applied to the Son). -/
def threeStreamFactors (score : Hinge3EvidenceClass → Rat) (hebrews : Hinge3EvidenceClass) :
    List Rat := [score .soleCosmicCreator, score .soleCosmicCreator, score hebrews]

/-- Five-stream expanded bundle adding a shared-title Synoptic slot
(`.divineTitlePredication`) and a corporate worship slot (`.corporateCulticLatreia`)
around `threeStreamFactors`. -/
def fiveStreamFactors (score : Hinge3EvidenceClass → Rat) (hebrews : Hinge3EvidenceClass) :
    List Rat := [score .divineTitlePredication] ++ threeStreamFactors score hebrews ++
      [score .corporateCulticLatreia]

/-- The five sensitivity column bundles tested across all cross-stream overlap rates:
1. Three-stream sole creator (`[13, 13, 13]`),
2. Three-stream with broad Segal-Boyarin transfer (`[13, 13, 13/3]`),
3. Five-stream narrow (`[13/6, 13, 13, 13, 13]`),
4. Five-stream with broad Segal-Boyarin veneration (`[13/6, 13, 13, 13, 13/4]`),
5. Five-stream with both broad veneration and broad transfer (`[13/6, 13, 13, 13/3, 13/4]`). -/
def sensitivityBundles : List (List Rat) :=
  [threeStreamFactors empiricalClassLR .soleCosmicCreator,
   threeStreamFactors empiricalClassLR_segalBoyarin .yhwhExclusiveTextTransfer,
   fiveStreamFactors empiricalClassLR .soleCosmicCreator,
   fiveStreamFactors empiricalClassLR_segalBoyarin .soleCosmicCreator,
   fiveStreamFactors empiricalClassLR_segalBoyarin .yhwhExclusiveTextTransfer]

/-- Sanity check verifying exact bundle vectors under registered `11Q13` transfer (`13/2`). -/
theorem stream_codings_coincide :
    threeStreamFactors empiricalClassLR_segalBoyarin .soleCosmicCreator =
      threeStreamFactors empiricalClassLR .soleCosmicCreator ∧
    threeStreamFactors empiricalClassLR .yhwhExclusiveTextTransfer = [13, 13, 13 / 2] ∧
    fiveStreamFactors empiricalClassLR .yhwhExclusiveTextTransfer = [13 / 6, 13, 13, 13 / 2, 13] := by
  decide +kernel

/-- Exact rational entries of the 5 columns in `sensitivityBundles`. -/
theorem sensitivityBundles_exact :
    sensitivityBundles = [[13, 13, 13], [13, 13, 13/3], [13/6, 13, 13, 13, 13],
      [13/6, 13, 13, 13, 13/4], [13/6, 13, 13, 13/3, 13/4]] := by decide +kernel

/-- 3x5 sensitivity matrix evaluating `empiricalJointLR` at each of the 3
measured cross-stream overlap rates (`5-gram excess`, `4-gram excess`,
`content 2-gram`) across all 5 bundles in `sensitivityBundles`. -/
def sensitivityMatrix : List (List Rat) :=
  measuredCrossStreamRates.map fun c => sensitivityBundles.map (empiricalJointLR c)

/-- Exact closed-form rational values of the 15 cells in `sensitivityMatrix`
under the monotone copy-star aggregator. Rows follow the 5-gram excess, 4-gram
excess, and raw content-bigram means; columns follow `sensitivityBundles`.
Every row is strictly monotone when adding corroborating streams (Column 2 > Column 0). -/
def exactSensitivityMatrix : List (List Rat) :=
  [[2726776959168305762285353732485143357209/1246138151539862371506595604094370000,
    3273230102141504373116375618582854496189/4486097345543504537423744174739732000,
    37192246598695799290164684614586656194109345116146801313840783666608473637467/605363279462266204242387598471331154356499148904165669057960138400000000,
    148843851027455847751571593955844083335945331828254008442183866405422106821101/9685812471396259267878201575541298469703986382466650704927362214400000000,
    178672543078233684974450334893545932335772468485839608520566973827841466180321/34868924897026533364361525671948674490934350976879942537738503971840000000],
   [11835037966631504328920610519605617329517/5456851398244521523024822075325102500,
    14217362457693532602549513838107193717547/19644665033680277482889359471170369000,
    18520322919946634293653007466158440469158858513335853056364710437805372494815503/306280051020238521945373404028462001371497281509223932070205256822350000000,
    74201136623671499823468080553577578525358212761951454733326374706066398052215359/4900480816323816351125974464455392021943956504147582913123284109157600000000,
    89137395006755078091004403023828945551000496294333543545263906036993471892148169/17641730938765738864053508072039411278998243414931298487243822792967360000000],
   [214981719512923770917680595446596/117038222812431200419450326925,
    43667440917437841565457111831863/70222933687458720251670196155,
    1143346657199934883462833783442636251374670898855768800328907703/25439041826885683376492721841570965276146151121051705631875,
    9360920729392216112929716264107634083009986972850562189475943603/814049338460341868047767098930270888836676835873654580220000,
    68450602856599138996690779658001607777907983659955545961458014349/17583465710743384349831769336893851198872219654870938932752000]]

/-- Certifies that computing `sensitivityMatrix` live reproduces every single
numerator and denominator in `exactSensitivityMatrix`. -/
theorem sensitivityMatrix_exact : sensitivityMatrix = exactSensitivityMatrix := by
  simp only [sensitivityMatrix, measuredCrossStreamRates_exact, sensitivityBundles_exact,
    exactSensitivityMatrix, empiricalJointLR, monotoneCopyStarLR, sameSideCopyStar,
    List.map_cons, List.map_nil, List.any_cons, List.any_nil, List.filter_cons, List.filter_nil]
  norm_num
  simp only [extractMax]
  norm_num

/-- Specification stating that every one of the 15 measured sensitivity cells
strictly exceeds both `strictMDLThreshold` (`8`) and `bridgeMDLThreshold` (`1`). -/
def ClearsBothThresholds : Prop :=
  ∀ row ∈ sensitivityMatrix, ∀ lr ∈ row, strictMDLThreshold < lr ∧ bridgeMDLThreshold < lr

/-- Machine-checked proof that all 15 measured sensitivity cells clear both
checked MDL thresholds (`8` and `1`). -/
theorem measured_rows_clear_both : ClearsBothThresholds := by
  unfold ClearsBothThresholds
  rw [sensitivityMatrix_exact, mdl_thresholds_exact.1, mdl_thresholds_exact.2]
  have checks : (exactSensitivityMatrix.all fun row =>
      row.all fun lr => decide (8 < lr ∧ 1 < lr)) = true := by decide +kernel
  intro row hr lr hl
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checks row hr) lr hl)

/-- Continuous-range clearance specification: EVERY rational common-source rate
`c ∈ [0, 1/10]` clears both MDL thresholds across all 5 sensitivity bundles. -/
def ClearsOverlapRange : Prop :=
  ∀ c : Rat, 0 ≤ c → c ≤ 1/10 → ∀ ws ∈ sensitivityBundles,
    strictMDLThreshold < empiricalJointLR c ws ∧ bridgeMDLThreshold < empiricalJointLR c ws

/-- Continuous-interval clearance proof: because `empiricalJointLR c ws` is
antitone in `c ∈ [0, 1]` on supporting bundles (`empiricalJointLR_antitone_c`),
checking the worst-case upper endpoint `c = 1/10` certifies every rational rate
`c ∈ [0, 1/10]` simultaneously. -/
theorem clearance_throughout_overlap_range : ClearsOverlapRange := by
  have upperOk : (sensitivityBundles.all fun ws =>
      ws.all (fun w => decide (1 ≤ w)) && decide (8 < empiricalJointLR (1 / 10) ws)) = true := by
    rw [sensitivityBundles_exact]
    decide +kernel
  intro c _ hc' ws hws
  obtain ⟨hAllGe1, hAtUpper⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp upperOk ws hws)
  have hGe1 : ∀ w ∈ ws, 1 ≤ w := fun w hw => of_decide_eq_true (List.all_eq_true.mp hAllGe1 w hw)
  have hMono : empiricalJointLR (1 / 10) ws ≤ empiricalJointLR c ws :=
    empiricalJointLR_antitone_c hc' (by norm_num) hGe1
  have wins : 8 < empiricalJointLR c ws :=
    lt_of_lt_of_le (of_decide_eq_true hAtUpper) hMono
  rw [mdl_thresholds_exact.1, mdl_thresholds_exact.2]
  exact ⟨wins, lt_trans (by decide : (1 : Rat) < 8) wins⟩

/-- Three raw subordination/limitation factors (`[1/13, 1/13, 1/13]`) scoring
Mark 13:32, John 14:28, and Matthew 28:18 as direct ontological dependence
rather than kenotic limitation. -/
def subordinationFactors : List Rat := List.replicate 3 (empiricalClassLR .subordinationOrLimitation)

/-- Symmetric mixed vector pairing three `13` sole-creator readings against
three `1/13` raw subordination readings (`[13, 13, 13, 1/13, 1/13, 1/13]`). -/
def rawMixedFactors := threeStreamFactors empiricalClassLR .soleCosmicCreator ++ subordinationFactors

/-- Audit showing what happens if Creator pays the 3-bit penalty WITHOUT
applying a kenotic model to the three limitation sayings: the raw mixed evidence
cancels to exact `1` at every overlap rate, leaving the strict 3-bit posterior
at `1/8` in favor of the Agent. -/
def SubordinationAudit : Prop :=
  subordinationFactors = [1/13, 1/13, 1/13] ∧ rawMixedFactors.prod = 1 ∧
  empiricalJointLR 0 rawMixedFactors = 1 ∧
  measuredCrossStreamRates.map (fun c => empiricalJointLR c rawMixedFactors) = [1, 1, 1] ∧
  empiricalJointLR 0 rawMixedFactors / strictMDLThreshold = 1/8

/-- Machine-checked proof of `SubordinationAudit`. -/
theorem subordination_cancels : SubordinationAudit := by
  unfold SubordinationAudit
  rw [measuredCrossStreamRates_exact, mdl_thresholds_exact.1]
  decide +kernel

/-- Conversely, when the two-natures/kenotic clause renders the limitation
sayings equally likely under both hypotheses (`limitationLR = 1`), Creator still
pays the full 3-bit (`÷ 8`) coding penalty against strict Agent, yielding
`13^3 / 8 = 2197 / 8` at `c = 0`. -/
theorem neutral_limitations_with_paid_clause (limitationLR : Rat) (h : limitationLR = 1) :
    empiricalJointLR 0 (threeStreamFactors empiricalClassLR .soleCosmicCreator) *
      limitationLR / strictMDLThreshold = 2197/8 := by
  subst limitationLR
  decide +kernel

/-- Audit certifying the honest `11Q13` Melchizedek transfer tally (`1/12`):
lowers `.yhwhExclusiveTextTransfer` from `13` to `13/2` under Laplace (and
`25/3` under Jeffreys), while both registered-transfer bundles still clear both
MDL thresholds (`8` and `1`) across the entire overlap interval `[0, 1/10]`. -/
def RegisteredTransferTallyAudit : Prop :=
  registeredPoint mediatorId "f8_yhwh_text_transfer_count" = 1 ∧
  empiricalClassLR .yhwhExclusiveTextTransfer = 13 / 2 ∧
  empiricalClassLR_jeffreys .yhwhExclusiveTextTransfer = 25 / 3 ∧
  (∀ c : Rat, 0 ≤ c → c ≤ 1 / 10 →
    ∀ ws ∈ [threeStreamFactors empiricalClassLR .yhwhExclusiveTextTransfer,
            fiveStreamFactors empiricalClassLR .yhwhExclusiveTextTransfer],
      strictMDLThreshold < empiricalJointLR c ws ∧ bridgeMDLThreshold < empiricalJointLR c ws)

/-- Machine-checked proof of `RegisteredTransferTallyAudit` using antitonicity
in `c ∈ [0, 1/10]` at the upper endpoint `c = 1/10`. -/
theorem hinge3_transfer_tally_honest_11q13 : RegisteredTransferTallyAudit := by
  have hCount : registeredPoint mediatorId "f8_yhwh_text_transfer_count" = 1 := by decide +kernel
  have hLap : empiricalClassLR .yhwhExclusiveTextTransfer = 13 / 2 := rfl
  have hJef : empiricalClassLR_jeffreys .yhwhExclusiveTextTransfer = 25 / 3 := by decide +kernel
  let regBundles : List (List Rat) :=
    [threeStreamFactors empiricalClassLR .yhwhExclusiveTextTransfer,
     fiveStreamFactors empiricalClassLR .yhwhExclusiveTextTransfer]
  have hExact : regBundles = [[13, 13, 13 / 2], [13 / 6, 13, 13, 13 / 2, 13]] := by decide +kernel
  have upperOk : (regBundles.all fun ws =>
      ws.all (fun w => decide (1 ≤ w)) && decide (8 < empiricalJointLR (1 / 10) ws)) = true := by
    rw [hExact]
    decide +kernel
  refine ⟨hCount, hLap, hJef, ?_⟩
  intro c _ hc' ws hws
  obtain ⟨hAllGe1, hAtUpper⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp upperOk ws hws)
  have hGe1 : ∀ w ∈ ws, 1 ≤ w := fun w hw => of_decide_eq_true (List.all_eq_true.mp hAllGe1 w hw)
  have hMono : empiricalJointLR (1 / 10) ws ≤ empiricalJointLR c ws :=
    empiricalJointLR_antitone_c hc' (by norm_num) hGe1
  have wins : 8 < empiricalJointLR c ws :=
    lt_of_lt_of_le (of_decide_eq_true hAtUpper) hMono
  rw [mdl_thresholds_exact.1, mdl_thresholds_exact.2]
  exact ⟨wins, lt_trans (by decide : (1 : Rat) < 8) wins⟩

/-- Exact corpus-size threshold for single-reading clearance against the 3-bit
(`8`-token codebook) incarnation penalty under Laplace smoothing (`k = 0`):
- With `7` or fewer coded mediators, no single reading clears `strictMDLThreshold = 8`;
- With `12` coded mediators, one zero-mediator reading gives `13 / 8 > 1` (clears
  3 bits, falls short of 4 bits since `13 < 16`), whereas two independent
  zero-mediator streams give `169 / 8` and `169 / 16` (clearing both 3 and 4 bits). -/
def SingleReadingClearanceAudit : Prop :=
  (∀ m : Nat, m ≤ 7 → laplaceLR m m 0 m ≤ strictMDLThreshold) ∧
  (strictMDLThreshold < empiricalClassLR .soleCosmicCreator ∧
   empiricalClassLR .soleCosmicCreator < 16) ∧
  empiricalClassLR .soleCosmicCreator / strictMDLThreshold = 13 / 8 ∧
  16 < empiricalClassLR .soleCosmicCreator * empiricalClassLR .corporateCulticLatreia

/-- Machine-checked proof of `SingleReadingClearanceAudit`. -/
theorem hinge3_single_reading_clearance_threshold : SingleReadingClearanceAudit := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro m hm
  interval_cases m <;> decide +kernel

/-- Generative shared-voice marginal probability ratio for `n` homogeneous
witnesses with single-witness affirmation probabilities `(p, q)` (`p / q = w`)
under shared-voice probability `c ∈ [0, 1]`:
- For `n = 0` (empty evidence), returns `1` (neutral likelihood ratio).
- For `n ≥ 1`, computes
  `(c * p + (1 - c) * p ^ n) / (c * q + (1 - c) * q ^ n)`.
With probability `c` one shared voice governs all `n` witnesses jointly; with
probability `1 - c` all `n` witnesses affirm independently. Distinct from the
direct LR-level monotone copy-star mixture `empiricalJointLR`
(`sameSideCopyStar`), which mixes likelihood ratios directly.

Domain precondition: a non-degenerate likelihood ratio requires a strictly
positive denominator `0 < c * q + (1 - c) * q ^ n` (for instance `0 < q` with
`c ∈ [0, 1]`). When the denominator is `0` (such as `q = 0`), this total `Rat`
definition evaluates to `0` solely via Lean/Mathlib rational division-by-zero
totalization rather than representing an undefined `0 / 0` or `p / 0` odds. -/
def sharedVoiceMarginalLR (c p q : Rat) (n : Nat) : Rat :=
  if n == 0 then 1
  else (c * p + (1 - c) * p ^ n) / (c * q + (1 - c) * q ^ n)

/-- Empty evidence (`n = 0`) always has neutral likelihood ratio `1` under
`sharedVoiceMarginalLR`, regardless of `c`, `p`, or `q`. -/
theorem sharedVoiceMarginalLR_zero (c p q : Rat) :
    sharedVoiceMarginalLR c p q 0 = 1 := by
  simp [sharedVoiceMarginalLR]

/-- Exact rational four-bit (`16`) crossover threshold
`c* = 123759 / 162175 ≈ 0.7631` for five weight-13 Laplace witnesses
(`p = 13/14`, `q = 1/14`) under the generative shared-voice marginal
probability ratio `sharedVoiceMarginalLR`. -/
def sharedVoiceFiveStreamFourBitCrossover : Rat := 123759 / 162175

/-- Comparative crossover theorem contrasting the direct LR-level monotone
copy-star mixture (`empiricalJointLR`) against the generative shared-voice
marginal probability ratio (`sharedVoiceMarginalLR`):
1. For two weight-2 witnesses (`p = 2/3`, `q = 1/3`) at `c = 1/2`,
   `empiricalJointLR (1/2) [2, 2] = 3` whereas
   `sharedVoiceMarginalLR (1/2) (2/3) (1/3) 2 = 5/2`.
2. For five weight-13 Laplace witnesses (`p = 13/14`, `q = 1/14`):
   - The LR-level monotone copy-star mixture crosses `16` between
     `c = 199/200` (`> 16`) and `c = 249/250` (`< 16`).
   - The generative shared-voice marginal probability ratio crosses `16` at the
     exact rational threshold `c* = 123759 / 162175` (`≈ 0.7631`): strictly
     above `16` on `[0, 123759/162175)` (including `c = 3/4` and all measured
     empirical overlap rates `< 2/100`), equal to `16` at `c = 123759/162175`,
     and strictly below `16` on `(123759/162175, 1]` (including `c = 99/100`
     and `c = 199/200`).
   - Consequently, at `c = 199/200`, the two models sit on opposite sides of
     `16`: `sharedVoiceMarginalLR (199/200) (13/14) (1/14) 5 < 16 < empiricalJointLR (199/200) (List.replicate 5 13)`. -/
theorem copyStar_vs_sharedVoiceMarginal_crossover :
    empiricalJointLR (1 / 2) [2, 2] = 3 ∧
    sharedVoiceMarginalLR (1 / 2) (2 / 3) (1 / 3) 2 = 5 / 2 ∧
    16 < empiricalJointLR (199 / 200) (List.replicate 5 13) ∧
    empiricalJointLR (249 / 250) (List.replicate 5 13) < 16 ∧
    sharedVoiceMarginalLR sharedVoiceFiveStreamFourBitCrossover (13 / 14) (1 / 14) 5 = 16 ∧
    (∀ c : Rat, 0 ≤ c → c < sharedVoiceFiveStreamFourBitCrossover →
      16 < sharedVoiceMarginalLR c (13 / 14) (1 / 14) 5) ∧
    (∀ c : Rat, sharedVoiceFiveStreamFourBitCrossover < c → c ≤ 1 →
      sharedVoiceMarginalLR c (13 / 14) (1 / 14) 5 < 16) ∧
    sharedVoiceMarginalLR (99 / 100) (13 / 14) (1 / 14) 5 < 16 ∧
    sharedVoiceMarginalLR (199 / 200) (13 / 14) (1 / 14) 5 < 16 ∧
    16 < sharedVoiceMarginalLR (3 / 4) (13 / 14) (1 / 14) 5 := by
  have hClosed (c : Rat) :
      sharedVoiceMarginalLR c (13 / 14) (1 / 14) 5 =
        (371293 + 128115 * c) / (1 + 38415 * c) := by
    dsimp [sharedVoiceMarginalLR]
    have hDen : c * (1 / 14 : Rat) + (1 - c) * (1 / 14) ^ 5 = (1 + 38415 * c) / 537824 := by ring
    have hNum : c * (13 / 14 : Rat) + (1 - c) * (13 / 14) ^ 5 = (371293 + 128115 * c) / 537824 := by ring
    rw [hNum, hDen, div_div_div_cancel_right₀ (by norm_num : (537824 : Rat) ≠ 0)]
  have hBelow (c : Rat) (hc0 : 0 ≤ c) (hcLt : c < sharedVoiceFiveStreamFourBitCrossover) :
      16 < sharedVoiceMarginalLR c (13 / 14) (1 / 14) 5 := by
    rw [hClosed]
    have hPos : (0 : Rat) < 1 + 38415 * c := by linarith
    rw [lt_div_iff₀ hPos]
    unfold sharedVoiceFiveStreamFourBitCrossover at hcLt
    linarith
  have hAbove (c : Rat) (hcGt : sharedVoiceFiveStreamFourBitCrossover < c) (hc1 : c ≤ 1) :
      sharedVoiceMarginalLR c (13 / 14) (1 / 14) 5 < 16 := by
    rw [hClosed]
    have hPos : (0 : Rat) < 1 + 38415 * c := by
      unfold sharedVoiceFiveStreamFourBitCrossover at hcGt
      linarith
    rw [div_lt_iff₀ hPos]
    unfold sharedVoiceFiveStreamFourBitCrossover at hcGt
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, hBelow, hAbove, ?_, ?_, ?_⟩
  · decide +kernel
  · norm_num [sharedVoiceMarginalLR]
  · decide +kernel
  · decide +kernel
  · rw [hClosed]; norm_num [sharedVoiceFiveStreamFourBitCrossover]
  · exact hAbove (99 / 100) (by norm_num [sharedVoiceFiveStreamFourBitCrossover]) (by norm_num)
  · exact hAbove (199 / 200) (by norm_num [sharedVoiceFiveStreamFourBitCrossover]) (by norm_num)
  · exact hBelow (3 / 4) (by norm_num) (by norm_num [sharedVoiceFiveStreamFourBitCrossover])

/-- Master audit theorem combining every single registry, smoothing, codebook,
overlap-range, subordination, `11Q13` transfer, and corpus-size verification in
this file into one exported theorem for the runtime environment auditor. -/
theorem hinge3_empirical_calibration_master_audit :
    HingeQueriesResolve ∧
    (∀ cls, empiricalClassLR cls = empiricalClassLR_live cls) ∧
    (∀ s, empiricalIntraStreamCopyRate s = empiricalIntraStreamCopyRate_live s) ∧
    (empiricalCrossStreamRate_5gramExcess = empiricalCrossStreamRate_5gramExcess_live ∧
     empiricalCrossStreamRate_4gramExcess = empiricalCrossStreamRate_4gramExcess_live ∧
     empiricalCrossStreamRate_content2gram = empiricalCrossStreamRate_content2gram_live) ∧
    (hinge2EmpiricalAdverseCostRatio = hinge2EmpiricalAdverseCostRatio_live ∧
     hinge2EmpiricalRestorativeFactor = hinge2EmpiricalRestorativeFactor_live ∧
     hinge2EmpiricalUnresolvedFactor = hinge2EmpiricalUnresolvedFactor_live ∧
     hinge2EmpiricalDiagnosticSightingRatio = hinge2EmpiricalDiagnosticSightingRatio_live ∧
     hinge4EmpiricalDesistanceCapNum = hinge4EmpiricalDesistanceCapNum_live ∧
     hinge4EmpiricalDesistanceCapDen = hinge4EmpiricalDesistanceCapDen_live ∧
     hinge4EmpiricalHabitMedianDays = hinge4EmpiricalHabitMedianDays_live ∧
     hinge5EmpiricalReserveWeight = hinge5EmpiricalReserveWeight_live ∧
     hinge5EmpiricalSelectiveCap = hinge5EmpiricalSelectiveCap_live ∧
     hinge5EmpiricalEpisodeCount = hinge5EmpiricalEpisodeCount_live) ∧
    MDLCodebookAudit ∧ CrossStreamBrackets ∧
    sensitivityMatrix = exactSensitivityMatrix ∧ strictMDLThreshold = 8 ∧ bridgeMDLThreshold = 1 ∧
    ClearsBothThresholds ∧ ClearsOverlapRange ∧ SubordinationAudit ∧
    RegisteredTransferTallyAudit ∧ SingleReadingClearanceAudit ∧
    BayesianAggregatorAxioms := by
  exact ⟨hingeEmpirical_all_queries_resolve, empiricalClassLR_eq_live,
    empiricalIntraStreamCopyRate_eq_live, empiricalCrossStreamRates_eq_live,
    hinge245_accessors_eq_live, mdlCodebook_prefixFree_and_kraft_exact,
    crossStream_brackets, sensitivityMatrix_exact, mdl_thresholds_exact.1, mdl_thresholds_exact.2,
    measured_rows_clear_both, clearance_throughout_overlap_range, subordination_cancels,
    hinge3_transfer_tally_honest_11q13, hinge3_single_reading_clearance_threshold,
    empiricalJointLR_satisfies_bayesian_axioms⟩

end DDF.Kernel.Hinge3EmpiricalAndMDLCalibration
