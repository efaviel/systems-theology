import DDF.Sources
import DDF.Kernel.PhilologySchema
import DDF.Kernel.PhilologyLattice
import DDF.Kernel.LogicEngine
import DDF.Kernel.PhilologyChristologyAndGround
import DDF.Kernel.PhilologyFinalityAndSuffering
import DDF.Kernel.PhilologyPersonhoodLawAndWitness
import DDF.Kernel.PhilologySoteriologyAndCovenant
import DDF.Kernel.PhilologyEdenAndWilderness
import DDF.Philology.PhilologyAgencyAndGrace
import DDF.Kernel.PhilologyEcclesiologyCreationAndEthics
import DDF.Kernel.PhilologyHardTextsAndQumran

/-!
# DDF Kernel Philological Tightening Registry

Unifies all 178 original-language Hebrew, Aramaic, Koine Greek, Latin, Arabic,
and comparative primary-text philological dossiers across six thematic modules
and verifies their references against `DDF.Sources` via O(1) prefix-bucket
soundness lemmas. Proves exact corpus counts, verifies that zero Hinge premise
families are ruled out, verifies that 100% of bridged textual and historical
readings across all five Hinges (`ReadingBridge.primaryToPremiseBridge`) are
reviewed (`0` unreviewed), verifies that all seven standard profiles compile
cleanly under the full reviewed-and-admissible philology gate, and proves that
all 132 linguistically ruled-out verdicts resolve to registered `R.*` reading
targets (`0` unlinked) that `compileProfileFromReadings` actively blocks
(including `R.GA.LUKE17.3-4.UNCONDITIONAL_TRUST_RESTORATION_MISREADING` wired
into `ReadingBridge` and `ConclusionEntry.flipsUnderReadings`, plus `R.PHIL.*`
targets bound into conclusion `sourceBindings` / `flipsUnderReadings` and
standalone philology-gate rejection targets).
-/

namespace DDF.Kernel

open DDF.Sources
open DDF.Kernel.PhilologyLattice

/-- Master list of all 178 original-language philological tightening dossiers. -/
def allPhilologyDossiers : List PhilologicalDossier :=
  philologyChristologyGroundDossiers ++
  philologyFinalitySufferingDossiers ++
  philologyPersonhoodLawWitnessDossiers ++
  philologySoteriologyCovenantDossiers ++ edenDossiers ++ agencyDossiers ++
  philologyEcclesiologyCreationEthicsDossiers ++
  philologyHardTextsAndQumranDossiers

theorem dossier_registries_agree : allPhilologyDossiers = standardPhilologyDossiers := rfl

private def checkPhilologyDossiersFast (dossiers : List PhilologicalDossier) : Bool :=
  listNoDups (dossiers.map PhilologicalDossier.dossierId) &&
  dossiers.all fun d =>
    !d.dossierId.isEmpty &&
    !d.sourceIds.isEmpty &&
    !d.readingVerdicts.isEmpty &&
    d.sourceIds.all hasDeepSourceFast &&
    d.readingVerdicts.all fun v =>
      match v.readingId? with
      | none => true
      | some rid => hasReadingIdFast rid

private theorem philologyDossiersValid_of_fast (dossiers : List PhilologicalDossier)
    (h : checkPhilologyDossiersFast dossiers = true) :
    philologyDossiersValid allDeepSources allReadings dossiers = true := by
  unfold checkPhilologyDossiersFast at h
  unfold philologyDossiersValid
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  intro d hd
  obtain ⟨⟨⟨⟨hId, hSrcNe⟩, hVerNe⟩, hSrcs⟩, hRids⟩ := h.2 d hd
  refine ⟨⟨⟨⟨hId, hSrcNe⟩, hVerNe⟩, ?_⟩, ?_⟩
  · intro sid hsid
    exact hasDeepSourceFast_sound (hSrcs sid hsid)
  · intro v hv
    have hvFast := hRids v hv
    cases hrid : v.readingId? with
    | none => rfl
    | some rid =>
      rw [hrid] at hvFast
      exact hasReadingIdFast_sound hvFast

set_option maxRecDepth 65536 in
private theorem allPhilologyDossiers_fast_ok :
    checkPhilologyDossiersFast allPhilologyDossiers = true := by
  decide +kernel

/-- Kernel-checked referential integrity of all 178 dossiers against `DDF.Sources`. -/
theorem allPhilologyDossiers_valid :
    philologyDossiersValid allDeepSources allReadings allPhilologyDossiers = true :=
  philologyDossiersValid_of_fast allPhilologyDossiers allPhilologyDossiers_fast_ok

set_option maxRecDepth 32768 in
/-- Exact kernel-checked counts of dossiers and linguistic verdicts across all 178 dossiers. -/
theorem allPhilologyDossiers_exact_counts :
    allPhilologyDossiers.length = 178 ∧
    countPhilologyStatus allPhilologyDossiers .linguisticallyRuledOut = 132 ∧
    countPhilologyStatus allPhilologyDossiers .linguisticallyConstrained = 169 ∧
    countPhilologyStatus allPhilologyDossiers .linguisticallyAdmissible = 451 := by
  decide +kernel

set_option maxRecDepth 65536 in
/-- Complete Stage 1 coverage across all five Hinges: every non-premise,
non-empirical reading projected by `ReadingBridge.primaryToPremiseBridge`
is formally reviewed in `allPhilologyDossiers` (`0` unreviewed). -/
theorem all_readingBridge_textual_readings_reviewed :
    (DDF.Kernel.ReadingBridge.primaryToPremiseBridge.filter (fun p =>
      !(p.sourceReadingId.startsWith "R.PREM") &&
      !(p.sourceReadingId.startsWith "R.EMP"))).all (fun p =>
        isReviewedReading allPhilologyDossiers p.sourceReadingId) = true := by
  decide +kernel

/-- All and only the individual verdicts classified as linguistically ruled out. -/
def ruledOutPhilologyVerdicts : List PhilologicalReadingVerdict :=
  (allPhilologyDossiers.flatMap (·.readingVerdicts)).filter (fun v => v.status == .linguisticallyRuledOut)

set_option maxRecDepth 32768 in
/-- All 132 linguistically ruled-out verdicts resolve to registered reading IDs
(`0` unlinked), verified against `DDF.Sources.allReadings` by
`allPhilologyDossiers_valid`. -/
theorem philology_registered_vs_unlinked_counts :
    ruledOutPhilologyVerdicts.countP (fun v => v.readingId?.isSome) = 132 ∧
    ruledOutPhilologyVerdicts.countP (fun v => v.readingId?.isNone) = 0 := by
  decide +kernel

set_option maxRecDepth 65536 in
/-- No excluded reading belongs to any of the five Hinge premise ID families. -/
theorem philology_no_hinge_premise_ruled_out :
    (ruledOutPhilologyVerdicts.filterMap (·.readingId?)).countP (fun id =>
      ["R.PREM.H1.", "R.PREM.H2.", "R.PREM.H3.", "R.PREM.H4.", "R.PREM.H5."].any
        (fun pre => id.startsWith pre)) = 0 := by
  decide +kernel

private theorem mem_ruledOutReadingIds_of_mem_verdicts {rid : String}
    (h : rid ∈ ruledOutPhilologyVerdicts.filterMap (·.readingId?)) :
    rid ∈ ruledOutReadingIds allPhilologyDossiers := by
  rw [List.mem_filterMap] at h
  obtain ⟨v, hv, hrid⟩ := h
  unfold ruledOutPhilologyVerdicts at hv
  rw [List.mem_filter, List.mem_flatMap] at hv
  obtain ⟨⟨d, hd, hvMem⟩, hvStat⟩ := hv
  unfold ruledOutReadingIds
  rw [List.mem_flatMap]
  refine ⟨d, hd, List.mem_filterMap.mpr ⟨v, hvMem, ?_⟩⟩
  simp [hvStat, hrid]

private theorem compileProfile_rejects_ruledOut (rid : String)
    (h : rid ∈ ruledOutReadingIds allPhilologyDossiers) :
    (match compileProfileFromReadings "gate_test" "" [rid] allPhilologyDossiers with
      | .ok _ => false
      | .error _ => true) = true := by
  have hro : isRuledOutReading allPhilologyDossiers rid = true := by
    unfold isRuledOutReading
    exact List.contains_iff_mem.mpr h
  simp [compileProfileFromReadings, hro]

set_option maxRecDepth 65536 in
/-- Live operational test of the philology gate: activating any of the 132
registered linguistically ruled-out readings (including
`R.GA.LUKE17.3-4.UNCONDITIONAL_TRUST_RESTORATION_MISREADING` wired into
`ReadingBridge` and `ConclusionEntry.flipsUnderReadings`, plus all `R.PHIL.*`
conclusion-bound and standalone philology-gate rejection targets) is rejected
by `compileProfileFromReadings` under `allPhilologyDossiers`, while all seven
standard profile specifications compile cleanly under the same gate. -/
theorem philology_gate_blocks_ruled_out_reading :
    (ruledOutPhilologyVerdicts.filterMap (·.readingId?)).all (fun rid =>
      match compileProfileFromReadings "gate_test" "" [rid] allPhilologyDossiers with
      | .ok _ => false
      | .error _ => true) = true ∧
    (match compileProfileFromReadings "unreviewed_gate_test" ""
        ["R.UNREVIEWED.SYNTHETIC_TEXT_READING"] allPhilologyDossiers with
      | .ok _ => false
      | .error _ => true) = true ∧
    standardProfileSpecs.all (fun spec =>
      profileTextReadingsReviewedAndAdmissible allPhilologyDossiers
        (expandReadingsForCompilation spec.declaredReadings) &&
      match compileProfileFromReadings spec.profileId spec.profileLabel spec.declaredReadings
          allPhilologyDossiers neutralCalibrationBase with
      | .ok _ => true
      | .error _ => false) = true := by
  refine ⟨List.all_eq_true.mpr (fun rid hrid =>
    compileProfile_rejects_ruledOut rid (mem_ruledOutReadingIds_of_mem_verdicts hrid)),
    by decide +kernel, by decide +kernel⟩

end DDF.Kernel
