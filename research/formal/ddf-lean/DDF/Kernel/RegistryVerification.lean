import DDF.Sources
import DDF.Kernel.ConclusionSchema
import DDF.Kernel.EpistemicFoundations
import DDF.Kernel.LogicEngine
import DDF.Kernel.ConclusionsFoundationsAndScience
import DDF.Kernel.ConclusionsMindPersonAndInstitutions
import DDF.Kernel.ConclusionsHistoryChristologyAndFinality
import DDF.Kernel.ConclusionsHingesAndArena
import DDF.Kernel.ConclusionsEpistemicsAndEconomics
import DDF.Kernel.ConclusionsDeepFoundationsAndGroundings
import DDF.Kernel.ConclusionsExtensionsAndKernelFoundations
import DDF.Kernel.ConclusionsFrontierExpansion

/-!
# DDF Kernel Conclusion Registry and Compile-Time Verification

Assembles all standalone conclusions across all 13 reality domains into
`allConclusions` and proves kernel-checked structural invariants:
1. Exact registry size (`561`) and global uniqueness of all conclusion IDs.
2. Global uniqueness of all primary Lean theorem declarations (`leanDeclaration`).
3. Complete coverage of all 13 `RealityDomain` categories.
4. General display-order-independent mathematical DAG acyclicity certified by
   a strict topological rank witness (`dagRankBucket`, checked per catalog in
   O(E) kernel time) proving `∀ x, ¬ Relation.TransGen (DirectDep allConclusions) x x`.
5. Full referential integrity of every `sourceId`, every `(sourceId, readingId)`
   ownership pair, local source-binding ownership of every `flipsUnderReadings`
   entry on the same conclusion row, and full validity of every entry in
   `ReadingBridge.primaryToPremiseBridge`, proved cleanly via O(1) prefix-bucket
   dispatch (`deepSourceBucket` / `readingBucket`) into the 28 deep registries
   and 29 reading registries.
-/

namespace DDF.Kernel

open DDF.Sources
open DDF.Kernel.EpistemicFoundations

/-- Master list of all standalone kernel conclusions across all 13 reality domains. -/
def allConclusions : List ConclusionEntry :=
  foundationsAndScienceConclusions ++
  mindPersonInstitutionsConclusions ++
  historyChristologyFinalityConclusions ++
  hingesAndArenaConclusions ++
  epistemicsAndEconomicsConclusions ++
  deepFoundationsAndGroundingsConclusions ++
  extensionsAndKernelFoundationsConclusions ++
  frontierExpansionConclusions

/-- Verify that every `sourceId`, every `(sourceId, readingId)` pair, and every
`flipsUnderReadings` entry resolves against `DDF.Sources` AND that every flip
reading is locally bound under its registered owning source on the same entry. -/
def checkAllSourceAndReadingBindings (sources : List SourceRecord)
    (readings : List ReadingOption) (conclusions : List ConclusionEntry) : Bool :=
  let srcIds := sources.map SourceRecord.id
  let readPairs := readings.map fun r => (r.sourceId, r.readingId)
  conclusions.all fun c =>
    !c.sourceBindings.isEmpty &&
    c.sourceBindings.all (fun b =>
      srcIds.contains b.sourceId &&
      b.readingIds.all (fun rid => readPairs.contains (b.sourceId, rid))) &&
    c.flipsUnderReadings.all (fun rid =>
      c.sourceBindings.any fun b => b.readingIds.contains rid)

/-- Verify that every `(sourceReadingId, targetPremiseReadingId)` entry in
`ReadingBridge.primaryToPremiseBridge` resolves against `DDF.Sources.allReadings`,
that source reading IDs are globally unique, and that every target reading belongs
to an executable `R.PREM.*` premise family. -/
def checkPrimaryToPremiseBridge (readings : List ReadingOption)
    (bridge : List DDF.Kernel.ReadingBridge.PrimaryReadingProjection) : Bool :=
  let readIds := readings.map ReadingOption.readingId
  listNoDups (bridge.map DDF.Kernel.ReadingBridge.PrimaryReadingProjection.sourceReadingId) &&
  bridge.all fun p =>
    readIds.contains p.sourceReadingId &&
    readIds.contains p.targetPremiseReadingId &&
    p.targetPremiseReadingId.startsWith "R.PREM."

/-! ## Fast O(1)-Bucket Dispatch Kernel Soundness (from `DDF.Sources`) -/

private def checkCatalogBindingsFast (conclusions : List ConclusionEntry) : Bool :=
  conclusions.all fun c =>
    !c.sourceBindings.isEmpty &&
    c.sourceBindings.all (fun b =>
      hasDeepSourceFast b.sourceId &&
      b.readingIds.all (fun rid => hasReadingPairFast b.sourceId rid)) &&
    c.flipsUnderReadings.all (fun rid =>
      c.sourceBindings.any fun b => b.readingIds.contains rid)

private theorem checkBindings_of_fast (conclusions : List ConclusionEntry)
    (h : checkCatalogBindingsFast conclusions = true) :
    checkAllSourceAndReadingBindings allDeepSources allReadings conclusions = true := by
  unfold checkCatalogBindingsFast at h
  unfold checkAllSourceAndReadingBindings
  simp only [List.all_eq_true, Bool.and_eq_true] at h ⊢
  intro c hc
  obtain ⟨⟨hNonEmpty, hBinds⟩, hFlips⟩ := h c hc
  refine ⟨⟨hNonEmpty, ?_⟩, hFlips⟩
  intro b hb
  obtain ⟨hSrc, hRids⟩ := hBinds b hb
  exact ⟨hasDeepSourceFast_sound hSrc, fun rid hrid => hasReadingPairFast_sound (hRids rid hrid)⟩

private theorem checkBindings_append {xs ys : List ConclusionEntry}
    (hx : checkAllSourceAndReadingBindings allDeepSources allReadings xs = true)
    (hy : checkAllSourceAndReadingBindings allDeepSources allReadings ys = true) :
    checkAllSourceAndReadingBindings allDeepSources allReadings (xs ++ ys) = true := by
  unfold checkAllSourceAndReadingBindings at hx hy ⊢
  simp only [List.all_append, hx, hy, Bool.and_self]

private def checkPrimaryToPremiseBridgeEntriesFast
    (bridge : List DDF.Kernel.ReadingBridge.PrimaryReadingProjection) : Bool :=
  bridge.all fun p =>
    hasReadingIdFast p.sourceReadingId &&
    hasReadingIdFast p.targetPremiseReadingId &&
    p.targetPremiseReadingId.startsWith "R.PREM."

private theorem checkPrimaryToPremiseBridge_of_fast_split
    (bridge : List DDF.Kernel.ReadingBridge.PrimaryReadingProjection)
    (hNoDups : listNoDups (bridge.map DDF.Kernel.ReadingBridge.PrimaryReadingProjection.sourceReadingId) = true)
    (hEntries : checkPrimaryToPremiseBridgeEntriesFast bridge = true) :
    checkPrimaryToPremiseBridge allReadings bridge = true := by
  unfold checkPrimaryToPremiseBridgeEntriesFast at hEntries
  unfold checkPrimaryToPremiseBridge
  simp only [Bool.and_eq_true, List.all_eq_true] at hEntries ⊢
  refine ⟨hNoDups, ?_⟩
  intro p hp
  obtain ⟨⟨hSrc, hTgt⟩, hPfx⟩ := hEntries p hp
  exact ⟨⟨hasReadingIdFast_sound hSrc, hasReadingIdFast_sound hTgt⟩, hPfx⟩

set_option maxRecDepth 32768 in
/-- The registry contains exactly 594 standalone kernel conclusions. -/
theorem allConclusions_exact_count : allConclusions.length = 594 := by
  decide +kernel

private theorem listNoDups_iff_nodup {α : Type*} [BEq α] [LawfulBEq α] (xs : List α) :
    listNoDups xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [listNoDups]
  | cons x xs ih =>
    simp only [listNoDups, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, ih, List.nodup_cons]

/-- Filtering into the bucket of an element preserves its full multiplicity. -/
private theorem listNoDups_of_bucketed {α : Type*} [BEq α] [LawfulBEq α]
    (bucket : α → Fin 16) (xs : List α)
    (checked : ∀ k : Fin 16, listNoDups (xs.filter (fun x => bucket x == k)) = true) :
    listNoDups xs = true := by
  apply (listNoDups_iff_nodup xs).2
  apply List.nodup_iff_count.2
  intro x
  have inBucket := (listNoDups_iff_nodup _).1 (checked (bucket x))
  have countEq := List.count_filter (l := xs) (a := x)
    (p := fun y => bucket y == bucket x) (by simp)
  simpa only [countEq] using List.nodup_iff_count.1 inBucket x

/-- Mix bytes 2, 7, and 8. For conclusion IDs these are the domain initial
    and the last two digits. For theorem names the third byte helps separate
    names that coincide at both later positions. -/
private def conclusionStringBucket (s : String) : Fin 16 :=
  match s.toByteArray.data.toList.drop 2 with
  | third :: _ :: _ :: _ :: _ :: eighth :: ninth :: _ =>
    Fin.ofNat 16 (9 * third.toNat + 7 * eighth.toNat + ninth.toNat)
  | _ => 0

private def conclusionNameBucket : Lean.Name → Fin 16
  | .str _ last => conclusionStringBucket last
  | .num _ n => Fin.ofNat 16 n
  | .anonymous => 0

set_option maxRecDepth 32768 in
theorem allConclusions_ids_nodup :
    listNoDups (allConclusions.map ConclusionEntry.id) = true := by
  apply listNoDups_of_bucketed conclusionStringBucket
  decide +kernel

set_option maxRecDepth 32768 in
theorem allConclusions_decls_nodup :
    listNoDups (allConclusions.map ConclusionEntry.leanDeclaration) = true := by
  apply listNoDups_of_bucketed conclusionNameBucket
  decide +kernel

set_option maxRecDepth 32768 in
theorem allDomains_covered :
    allDomains.all (fun d => allConclusions.any fun c => c.domain == d) = true := by
  decide +kernel

private def dagRankBucket (k : Fin 16) : List (String × Nat) :=
  match k.val with
  | 0 => [("K.MND.061", 6), ("K.MND.058", 9), ("K.BIO.017", 1), ("K.BIO.020", 2), ("K.FIN.013", 1), ("K.HIS.011", 1), ("K.HIS.033", 11), ("K.HNG.033", 1), ("K.INS.043", 11), ("K.INS.065", 28), ("K.MAT.058", 10), ("K.MAT.061", 9), ("K.MAT.083", 1), ("K.MND.014", 1), ("K.MND.036", 3), ("K.ONT.034", 22), ("K.PER.044", 18), ("K.PHY.019", 1), ("K.PHY.044", 17)]
  | 1 => [("K.MND.062", 50), ("K.MND.059", 6), ("K.BIO.018", 1), ("K.BIO.021", 1), ("K.CHR.006", 1), ("K.FIN.014", 2), ("K.HIS.012", 1), ("K.HIS.034", 6), ("K.HNG.034", 1), ("K.INS.044", 10), ("K.INS.066", 29), ("K.MAT.059", 9), ("K.MAT.062", 9), ("K.MND.037", 10), ("K.MND.040", 4), ("K.ONT.035", 25), ("K.PER.001", 3), ("K.PER.045", 21), ("K.PHY.023", 1), ("K.PHY.045", 18)]
  | 2 => [("K.MND.063", 53), ("K.BIO.019", 3), ("K.BIO.022", 1), ("K.CHR.007", 1), ("K.FIN.015", 2), ("K.HNG.013", 1), ("K.HNG.035", 1), ("K.INS.045", 11), ("K.INS.067", 31), ("K.MAT.063", 9), ("K.MND.038", 3), ("K.MND.041", 2), ("K.ONT.036", 23), ("K.PER.002", 4), ("K.PER.046", 22), ("K.PHY.046", 19)]
  | 3 => [("K.MND.064", 54), ("K.BIO.023", 2), ("K.CHR.008", 1), ("K.FIN.016", 13), ("K.HIS.036", 6), ("K.HNG.014", 1), ("K.HNG.036", 3), ("K.INS.002", 1), ("K.INS.046", 7), ("K.INS.068", 32), ("K.MAT.064", 9), ("K.MND.039", 7), ("K.MND.042", 8), ("K.ONT.037", 24), ("K.ONT.040", 29), ("K.PER.003", 5), ("K.PER.047", 26), ("K.PER.050", 19), ("K.PHY.047", 20), ("K.PHY.050", 25)]
  | 4 => [("K.PER.051", 51), ("K.FIN.020", 7), ("K.BIO.024", 17), ("K.FIN.017", 25), ("K.HIS.037", 17), ("K.HIS.040", 23), ("K.HNG.015", 1), ("K.HNG.037", 4), ("K.HNG.040", 2), ("K.INS.047", 11), ("K.INS.050", 10), ("K.MAT.065", 9), ("K.MAT.087", 1), ("K.MAT.090", 15), ("K.MND.018", 1), ("K.MND.021", 2), ("K.MND.043", 7), ("K.ONT.038", 28), ("K.ONT.041", 30), ("K.PER.004", 6), ("K.PER.048", 26), ("K.PHY.048", 20), ("K.PHY.051", 26), ("K.SUF.009", 1), ("K.WVA.005", 1), ("K.WVA.027", 2)]
  | 5 => [("K.PER.052", 52), ("K.BIO.025", 21), ("K.FIN.018", 32), ("K.HIS.038", 21), ("K.HIS.041", 21), ("K.HNG.038", 2), ("K.HNG.041", 5), ("K.INS.004", 1), ("K.INS.048", 9), ("K.INS.051", 8), ("K.MAT.022", 1), ("K.MAT.044", 1), ("K.MAT.066", 10), ("K.MAT.088", 14), ("K.MAT.091", 16), ("K.MAT.100", 29), ("K.MND.019", 1), ("K.MND.022", 1), ("K.MND.044", 1), ("K.ONT.020", 7), ("K.ONT.039", 28), ("K.ONT.042", 31), ("K.PER.005", 6), ("K.PER.049", 27), ("K.PHY.027", 1), ("K.PHY.030", 1), ("K.PHY.049", 22), ("K.WVA.006", 2)]
  | 6 => [("K.PER.053", 58), ("K.FIN.019", 23), ("K.HIS.020", 5), ("K.HIS.039", 23), ("K.HIS.042", 22), ("K.HNG.039", 2), ("K.HNG.042", 5), ("K.INS.005", 1), ("K.INS.049", 6), ("K.INS.052", 11), ("K.MAT.045", 1), ("K.MAT.067", 10), ("K.MAT.070", 11), ("K.MAT.089", 34), ("K.MAT.092", 17), ("K.MAT.101", 28), ("K.MND.023", 1), ("K.MND.045", 3), ("K.ONT.021", 1), ("K.ONT.043", 32), ("K.PER.006", 3), ("K.PHY.028", 1), ("K.PHY.031", 2), ("K.WVA.007", 4)]
  | 7 => [("K.BIO.005", 1), ("K.CHR.015", 8), ("K.HIS.018", 2), ("K.HIS.043", 24), ("K.HNG.018", 1), ("K.HNG.043", 2), ("K.INS.006", 5), ("K.MAT.024", 1), ("K.MAT.068", 10), ("K.MAT.071", 12), ("K.MAT.093", 19), ("K.MAT.102", 30), ("K.MND.002", 1), ("K.MND.024", 5), ("K.MND.046", 4), ("K.ONT.019", 4), ("K.ONT.022", 11), ("K.ONT.044", 33), ("K.PER.007", 4), ("K.PER.010", 4), ("K.PHY.007", 1), ("K.PHY.029", 1), ("K.PHY.032", 2), ("K.SUF.015", 6)]
  | 8 => [("K.BIO.006", 1), ("K.HIS.019", 3), ("K.HIS.022", 6), ("K.HIS.044", 24), ("K.HNG.044", 3), ("K.INS.007", 6), ("K.INS.010", 9), ("K.INS.054", 13), ("K.MAT.047", 4), ("K.MAT.050", 3), ("K.MAT.069", 10), ("K.MAT.072", 5), ("K.MAT.094", 22), ("K.MAT.103", 33), ("K.MND.003", 1), ("K.MND.025", 1), ("K.MND.047", 5), ("K.MND.050", 17), ("K.PER.008", 4), ("K.PER.011", 5), ("K.PHY.033", 1), ("K.SUF.016", 17)]
  | 9 => [("K.CHR.017", 8), ("K.HIS.023", 4), ("K.HIS.045", 22), ("K.HNG.023", 1), ("K.HNG.045", 22), ("K.INS.008", 7), ("K.INS.011", 9), ("K.INS.055", 9), ("K.MAT.048", 2), ("K.MAT.051", 5), ("K.MAT.073", 10), ("K.MAT.095", 24), ("K.MAT.104", 18), ("K.MND.004", 2), ("K.MND.026", 2), ("K.MND.048", 15), ("K.MND.051", 18), ("K.ONT.002", 1), ("K.PER.009", 5), ("K.PER.012", 5), ("K.PHY.034", 2), ("K.SUF.017", 27)]
  | 10 => [("K.MAT.105", 7), ("K.CHR.018", 20), ("K.HIS.024", 10), ("K.HNG.046", 31), ("K.INS.009", 8), ("K.INS.056", 15), ("K.MAT.049", 1), ("K.MAT.052", 3), ("K.MAT.074", 4), ("K.MAT.096", 26), ("K.MND.027", 2), ("K.MND.030", 3), ("K.MND.049", 16), ("K.MND.052", 19), ("K.PER.013", 6), ("K.PER.035", 7), ("K.PHY.035", 2), ("K.SUF.018", 29)]
  | 11 => [("K.HNG.050", 55), ("K.BIO.009", 1), ("K.CHR.019", 22), ("K.HIS.003", 1), ("K.HIS.025", 5), ("K.HNG.047", 32), ("K.INS.013", 1), ("K.INS.057", 16), ("K.INS.060", 22), ("K.MAT.006", 1), ("K.MAT.028", 1), ("K.MAT.053", 5), ("K.MAT.075", 4), ("K.MAT.097", 27), ("K.MND.006", 1), ("K.MND.028", 2), ("K.MND.031", 3), ("K.MND.053", 23), ("K.PER.014", 6), ("K.PER.036", 12), ("K.PHY.036", 2), ("K.SUF.019", 2)]
  | 12 => [("K.HNG.051", 56), ("K.MAT.107", 1), ("K.BIO.013", 1), ("K.HIS.026", 6), ("K.HNG.026", 1), ("K.HNG.048", 33), ("K.INS.014", 6), ("K.INS.058", 18), ("K.INS.061", 23), ("K.MAT.054", 6), ("K.MAT.076", 7), ("K.MAT.098", 28), ("K.MND.007", 2), ("K.MND.032", 5), ("K.MND.054", 18), ("K.ONT.030", 8), ("K.PER.037", 4), ("K.PER.040", 11), ("K.PHY.040", 6)]
  | 13 => [("K.HNG.052", 57), ("K.BIO.014", 2), ("K.CHR.002", 1), ("K.HIS.027", 6), ("K.HIS.030", 6), ("K.HNG.030", 2), ("K.INS.015", 6), ("K.INS.037", 1), ("K.INS.059", 20), ("K.INS.062", 23), ("K.MAT.055", 7), ("K.MAT.077", 4), ("K.MAT.080", 7), ("K.MAT.099", 27), ("K.MND.008", 2), ("K.MND.011", 1), ("K.MND.033", 4), ("K.MND.055", 24), ("K.ONT.028", 4), ("K.ONT.031", 17), ("K.PER.038", 10), ("K.PHY.041", 10)]
  | 14 => [("K.MND.056", 8), ("K.BIO.015", 1), ("K.HIS.028", 7), ("K.HIS.031", 7), ("K.HNG.006", 1), ("K.HNG.031", 1), ("K.INS.016", 7), ("K.INS.038", 8), ("K.INS.063", 24), ("K.MAT.056", 8), ("K.MAT.078", 1), ("K.MND.009", 3), ("K.MND.012", 4), ("K.MND.034", 6), ("K.ONT.029", 7), ("K.ONT.032", 20), ("K.PER.039", 1), ("K.PER.042", 2), ("K.PHY.042", 7), ("K.WVA.043", 8)]
  | 15 => [("K.MND.060", 7), ("K.MND.057", 9), ("K.BIO.016", 2), ("K.HIS.029", 6), ("K.HIS.032", 10), ("K.HNG.010", 1), ("K.HNG.029", 1), ("K.HNG.032", 3), ("K.INS.017", 5), ("K.INS.039", 9), ("K.INS.042", 10), ("K.INS.064", 25), ("K.MAT.013", 1), ("K.MAT.057", 9), ("K.MAT.060", 8), ("K.MAT.079", 2), ("K.MAT.082", 10), ("K.MND.013", 2), ("K.MND.035", 10), ("K.ONT.033", 21), ("K.PER.043", 15), ("K.PHY.043", 16)]
  | _ => []

private def dagRank (id : String) : Nat :=
  match (dagRankBucket (conclusionStringBucket id)).find? (fun p => p.1 == id) with
  | some (_, r) => r
  | none => 0

private def checkCatalogRankStrict (xs : List ConclusionEntry) : Bool :=
  xs.all fun c => c.dependsOn.all fun d => decide (dagRank d < dagRank c.id)

private theorem acyclic_of_rank (entries : List ConclusionEntry) (rank : String → Nat)
    (hStrict : entries.all (fun c => c.dependsOn.all (fun d => decide (rank d < rank c.id))) = true) :
    ∀ x, ¬ Relation.TransGen (DirectDep entries) x x := by
  have hStep : ∀ a b, DirectDep entries a b → rank a < rank b := by
    intro a b ⟨c, hcMem, hcid, haDep⟩
    have hc := List.all_eq_true.mp hStrict c hcMem
    have hd := of_decide_eq_true (List.all_eq_true.mp hc a haDep)
    rwa [hcid] at hd
  have hTrans : ∀ a b, Relation.TransGen (DirectDep entries) a b → rank a < rank b := by
    intro a b h
    induction h with
    | single h1 => exact hStep _ _ h1
    | tail _ h2 ih => exact Nat.lt_trans ih (hStep _ _ h2)
  intro x hCycle
  exact Nat.lt_irrefl (rank x) (hTrans x x hCycle)

private theorem rank_cat1_ok : checkCatalogRankStrict foundationsAndScienceConclusions = true := by decide +kernel
private theorem rank_cat2_ok : checkCatalogRankStrict mindPersonInstitutionsConclusions = true := by decide +kernel
private theorem rank_cat3_ok : checkCatalogRankStrict historyChristologyFinalityConclusions = true := by decide +kernel
private theorem rank_cat4_ok : checkCatalogRankStrict hingesAndArenaConclusions = true := by decide +kernel
private theorem rank_cat5_ok : checkCatalogRankStrict epistemicsAndEconomicsConclusions = true := by decide +kernel
private theorem rank_cat6_ok : checkCatalogRankStrict deepFoundationsAndGroundingsConclusions = true := by decide +kernel
private theorem rank_cat7_ok : checkCatalogRankStrict extensionsAndKernelFoundationsConclusions = true := by decide +kernel
private theorem rank_cat8_ok : checkCatalogRankStrict frontierExpansionConclusions = true := by decide +kernel

/-- Kernel-proved mathematical DAG acyclicity: there exists ZERO directed cycle
in the transitive closure of `dependsOn` across `allConclusions` (certified by a
strict topological rank witness checked per catalog in O(E) kernel time). -/
theorem allConclusions_dag_acyclic :
    ∀ x, ¬ Relation.TransGen (DirectDep allConclusions) x x := by
  apply acyclic_of_rank allConclusions dagRank
  unfold allConclusions
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨rank_cat1_ok, rank_cat2_ok⟩, rank_cat3_ok⟩, rank_cat4_ok⟩,
    rank_cat5_ok⟩, rank_cat6_ok⟩, rank_cat7_ok⟩, rank_cat8_ok⟩

set_option maxRecDepth 32768 in
private theorem cat1_bindings_ok : checkCatalogBindingsFast foundationsAndScienceConclusions = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem cat2_bindings_ok : checkCatalogBindingsFast mindPersonInstitutionsConclusions = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem cat3_bindings_ok : checkCatalogBindingsFast historyChristologyFinalityConclusions = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem cat4_bindings_ok : checkCatalogBindingsFast hingesAndArenaConclusions = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem cat5_bindings_ok : checkCatalogBindingsFast epistemicsAndEconomicsConclusions = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem cat6_bindings_ok : checkCatalogBindingsFast deepFoundationsAndGroundingsConclusions = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem cat7a_bindings_ok :
    checkCatalogBindingsFast (extensionsAndKernelFoundationsConclusions.take 50) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem cat7b_bindings_ok :
    checkCatalogBindingsFast ((extensionsAndKernelFoundationsConclusions.drop 50).take 50) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem cat7c_bindings_ok :
    checkCatalogBindingsFast (extensionsAndKernelFoundationsConclusions.drop 100) = true := by
  decide +kernel

private theorem cat7_bindings_valid :
    checkAllSourceAndReadingBindings allDeepSources allReadings extensionsAndKernelFoundationsConclusions = true := by
  have hSplit1 : extensionsAndKernelFoundationsConclusions =
      extensionsAndKernelFoundationsConclusions.take 50 ++
      extensionsAndKernelFoundationsConclusions.drop 50 :=
    (List.take_append_drop 50 extensionsAndKernelFoundationsConclusions).symm
  have hSplit2 : extensionsAndKernelFoundationsConclusions.drop 50 =
      (extensionsAndKernelFoundationsConclusions.drop 50).take 50 ++
      extensionsAndKernelFoundationsConclusions.drop 100 := by
    have h := (List.take_append_drop 50 (extensionsAndKernelFoundationsConclusions.drop 50)).symm
    simpa [List.drop_drop] using h
  rw [hSplit1, hSplit2]
  exact checkBindings_append (checkBindings_of_fast _ cat7a_bindings_ok)
    (checkBindings_append (checkBindings_of_fast _ cat7b_bindings_ok)
      (checkBindings_of_fast _ cat7c_bindings_ok))

set_option maxRecDepth 32768 in
private theorem cat8a_bindings_ok :
    checkCatalogBindingsFast (frontierExpansionConclusions.take 50) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem cat8b_bindings_ok :
    checkCatalogBindingsFast ((frontierExpansionConclusions.drop 50).take 50) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem cat8c_bindings_ok :
    checkCatalogBindingsFast (frontierExpansionConclusions.drop 100) = true := by
  decide +kernel

private theorem cat8_bindings_valid :
    checkAllSourceAndReadingBindings allDeepSources allReadings frontierExpansionConclusions = true := by
  have hSplit1 : frontierExpansionConclusions =
      frontierExpansionConclusions.take 50 ++
      frontierExpansionConclusions.drop 50 :=
    (List.take_append_drop 50 frontierExpansionConclusions).symm
  have hSplit2 : frontierExpansionConclusions.drop 50 =
      (frontierExpansionConclusions.drop 50).take 50 ++
      frontierExpansionConclusions.drop 100 := by
    have h := (List.take_append_drop 50 (frontierExpansionConclusions.drop 50)).symm
    simpa [List.drop_drop] using h
  rw [hSplit1, hSplit2]
  exact checkBindings_append (checkBindings_of_fast _ cat8a_bindings_ok)
    (checkBindings_append (checkBindings_of_fast _ cat8b_bindings_ok)
      (checkBindings_of_fast _ cat8c_bindings_ok))

theorem allConclusions_bindings_valid :
    checkAllSourceAndReadingBindings allDeepSources allReadings allConclusions = true := by
  unfold allConclusions
  exact checkBindings_append
    (checkBindings_append
      (checkBindings_append
        (checkBindings_append
          (checkBindings_append
            (checkBindings_append
              (checkBindings_append
                (checkBindings_of_fast _ cat1_bindings_ok)
                (checkBindings_of_fast _ cat2_bindings_ok))
              (checkBindings_of_fast _ cat3_bindings_ok))
            (checkBindings_of_fast _ cat4_bindings_ok))
          (checkBindings_of_fast _ cat5_bindings_ok))
        (checkBindings_of_fast _ cat6_bindings_ok))
      cat7_bindings_valid)
    cat8_bindings_valid

set_option maxRecDepth 32768 in
private theorem primaryToPremiseBridge_nodup :
    listNoDups (DDF.Kernel.ReadingBridge.primaryToPremiseBridge.map
      DDF.Kernel.ReadingBridge.PrimaryReadingProjection.sourceReadingId) = true := by
  apply listNoDups_of_bucketed conclusionStringBucket
  decide +kernel

set_option maxRecDepth 32768 in
private theorem primaryToPremiseBridge_entries_a_ok :
    checkPrimaryToPremiseBridgeEntriesFast
      (DDF.Kernel.ReadingBridge.primaryToPremiseBridge.take 200) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem primaryToPremiseBridge_entries_b_ok :
    checkPrimaryToPremiseBridgeEntriesFast
      (DDF.Kernel.ReadingBridge.primaryToPremiseBridge.drop 200) = true := by
  decide +kernel

theorem primaryToPremiseBridge_valid :
    checkPrimaryToPremiseBridge allReadings DDF.Kernel.ReadingBridge.primaryToPremiseBridge = true := by
  refine checkPrimaryToPremiseBridge_of_fast_split _ primaryToPremiseBridge_nodup ?_
  have hSplit : DDF.Kernel.ReadingBridge.primaryToPremiseBridge =
      DDF.Kernel.ReadingBridge.primaryToPremiseBridge.take 200 ++
      DDF.Kernel.ReadingBridge.primaryToPremiseBridge.drop 200 :=
    (List.take_append_drop 200 DDF.Kernel.ReadingBridge.primaryToPremiseBridge).symm
  unfold checkPrimaryToPremiseBridgeEntriesFast
  rw [hSplit, List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨primaryToPremiseBridge_entries_a_ok, primaryToPremiseBridge_entries_b_ok⟩

end DDF.Kernel
