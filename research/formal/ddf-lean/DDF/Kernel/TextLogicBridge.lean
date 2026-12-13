import DDF.Kernel.TextLogic.Consequences
import DDF.Kernel.TextLogic.Corpus
import DDF.Kernel.TextLogic.Agency
import DDF.Kernel.RegistryVerification
import DDF.Kernel.PhilologicalTightening
import DDF.Kernel.ForwardPremiseCompiler
import DDF.Meta.TarjanAxiomAudit

/-! Source-indexed coupling. Each edge joins two independently checked
results and names the interpretation needed to use them together. -/
namespace DDF.Kernel.TextLogicBridge
open Lean DDF.Sources DDF.Kernel.ForwardPremiseCompiler
open DDF.FrontierDiscovery.EdenPlasticityRepairAndRecovery
open DDF.FrontierDiscovery.BrokenFormationPipelineAndSelfSealingAttractor
open DDF.FrontierDiscovery.CurriculumOrderingAndPrematureAutonomy

structure Link where
  claim : String
  dossier : String
  conclusion : String
  original : Name
  joint : Name
  interpretation : String
  deriving ToJson

def links : List Link :=
  [ ⟨garden_boundary.id,"PHIL.SC.033","K.MND.032",``capability_alignment_separation_family,
      ``formation_and_order,"Capability and permission measure different properties."⟩,
    ⟨divided_vocation.id,"PHIL.SC.034","K.MND.039",``canonical_corrupt_basin_and_recovery_witness,
      ``formation_and_order,"External support is a parameter of the formation model."⟩,
    ⟨garden_tasks.id,"PHIL.SC.033","K.MND.056",``constant_cue_phase_classification,
      ``formation_and_order,"Persistent instruction is modeled as a constant cue."⟩,
    ⟨divided_vocation.id,"PHIL.SC.034","K.MND.057",``canonical_zero_cue_without_shock_enters_corrupt_basin,
      ``formation_and_order,"Deprivation is a proposed model of lost access."⟩,
    ⟨serpent_question.id,"PHIL.SC.034","K.MND.058",``threshold_limit_need_not_be_fixed_point,
      ``formation_and_order,"A question leaves a response open. A limit alone does not establish fixity."⟩,
    ⟨garden_tasks.id,"PHIL.SC.033","K.MND.059",``unique_curriculum_extremizers,
      ``formation_and_order,"The order model requires strict retention."⟩,
    ⟨garden_tasks.id,"PHIL.SC.033","K.MND.060",``curriculum_l1_order_classification,
      ``formation_and_order,"The ranking depends on the chosen error criterion."⟩,
    ⟨restoration.id,"PHIL.SC.036","K.MND.061",``plasticity_decay_trap,
      ``formation_and_order,"A finite plasticity budget is an extra dynamical assumption."⟩,
    ⟨restoration.id,"PHIL.SC.036","K.FIN.004",
      ``DDF.Theology.NewCreationResurrectionAndContinuity.Witness.restored_victim_and_fresh_copy,
      ``continuity_and_observation,"The restored portrait models bearer continuity."⟩,
    ⟨restoration.id,"PHIL.SC.036","K.FIN.020",``same_bearer_renewal_converges,
      ``renewal_iff,"A positive bounded gain is required for this renewal process."⟩,
    ⟨restoration.id,"PHIL.SC.036","K.MAT.105",``preserving_repair_exists_iff_mem_image_kernel,
      ``repair_iff,"A protected coordinate and a target must be specified."⟩,
    ⟨recognition.id,"PHIL.SC.034","K.MAT.106",``selective_observation_sharp_identified_interval,
      ``continuity_and_observation,"The observation model assumes bounded hidden outcomes."⟩,
    ⟨recognition.id,"PHIL.SC.034","K.MAT.107",``minimax_absolute_error_eq_half_missing_mass,
      ``continuity_and_observation,"Absolute error is the specified loss."⟩,
    ⟨adam_christ.id,"PHIL.SC.035","K.HNG.049",``almost_sure_recovery_without_uniform_hazard,
      ``paul_no_uniform_rate,"Scope does not fix a uniform recovery hazard."⟩,
    ⟨fragment_pe.id,"PHIL.SC.034","K.HIS.046",``incomplete_witness_certain_vs_compatible,
      ``witness_boundary,"Competing completions distinguish compatibility from certainty."⟩,
    ⟨Corpus.faculty.id,"PHIL.SC.040","K.MND.062",``DDF.FrontierDiscovery.AgencyAuthorshipHardeningAndGrace.tracking_variance_frontier,
      ``tracking_variance_frontier_joint,"Tracking is a proposed analogue of a stable use of the will."⟩,
    ⟨Corpus.perfected.id,"PHIL.SC.040","K.PER.051",``DDF.FrontierDiscovery.AgencyAuthorshipHardeningAndGrace.intervention_separation,
      ``intervention_separation_joint,"A stable public response can arise from distinct internal and external mechanisms."⟩,
    ⟨Corpus.willing_gap.id,"PHIL.SC.038","K.PER.052",``DDF.FrontierDiscovery.AgencyAuthorshipHardeningAndGrace.willing_execution_separation,
      ``willing_execution_separation_joint,"The contrast motivates separating execution from willing. Capacity and assent are extra parameters."⟩,
    ⟨Corpus.material_response.id,"PHIL.SC.037","K.MND.063",``DDF.FrontierDiscovery.AgencyAuthorshipHardeningAndGrace.bifurcation,
      ``bifurcation_joint,"The sun is modeled by a common positive signal and the two materials by initial conditions."⟩,
    ⟨Corpus.prior_response.id,"PHIL.SC.037","K.MND.064",``DDF.FrontierDiscovery.AgencyAuthorshipHardeningAndGrace.origin_underdetermination,
      ``origin_underdetermination_joint,"The model begins after preparation of the dispositions."⟩,
    ⟨Corpus.conditional_return.id,"PHIL.SC.039","K.HNG.050",``DDF.FrontierDiscovery.AgencyAuthorshipHardeningAndGrace.single_order_transfer,
      ``single_order_transfer_joint,"The regrafting conditional leaves the survival law open. The envelope is a mathematical premise."⟩,
    ⟨Corpus.conditional_return.id,"PHIL.SC.039","K.HNG.051",``DDF.FrontierDiscovery.AgencyAuthorshipHardeningAndGrace.infinity_order_transfer,
      ``infinity_order_transfer_joint,"The comparison uses likelihood bounds with a fixed orientation of target and reference."⟩,
    ⟨Corpus.conditional_return.id,"PHIL.SC.039","K.HNG.052",``DDF.FrontierDiscovery.AgencyAuthorshipHardeningAndGrace.settlement_countermodels,
      ``settlement_countermodels_joint,"A conditional promise does not specify a uniform time of realization."⟩,
    ⟨Corpus.assisted_attention.id,"PHIL.SC.039","K.PER.053",``DDF.FrontierDiscovery.AgencyAuthorshipHardeningAndGrace.assent_countermodels,
      ``assent_countermodels_joint,"Enabled attention and coercion require separate intervention tests."⟩ ]

def dossiers : List (String × List Nat) :=
  [("PHIL.SC.033",[27,29]),("PHIL.SC.034",[27,28]),("PHIL.SC.035",[22,30,31,33,34]),
   ("PHIL.SC.036",[28,32])]

private def readingsFor (s : Study) (source : String) :=
  if s.passages.any (fun p => p.sourceIds.contains source) then
    (allReadings.filter fun r => r.sourceId == source).map (·.readingId)
  else []

/-- Distinguish a syntactic attachment in verse 12 from a choice of scope
in verse 18. A relative reading leaves the antecedent open. -/
def readingCandidates (id : String) : List String :=
  match id with
  | "RC" => ["R.ER.ROM5.CAUSAL_EPH_HO"]
  | "RK" => ["R.ER.ROM5.CONSECUTIVE_EPH_HO"]
  | "RR" => ["R.ER.ROM5.DEATH_ANTECEDENT_EPH_HO","R.ER.ROM5.DISTANT_ADAM_ANTECEDENT"]
  | _ => []

/-- Typed reading records for the imported default analyses. Their local
IDs are disjoint from DDF premise IDs and can never select a hinge branch. -/
def importedReadings (s : Study) : List ReadingOption :=
  s.passages.flatMap fun p => p.sourceIds.map fun sid =>
    { readingId := "R.TL." ++ p.id ++ "." ++ sid
      sourceId := sid
      label := p.verses ++ " default reading"
      originalBasis := "TextLogic " ++ rulesHash ++ " / " ++ p.reportHash
      formalParameterTag := "TextLogic.raw"
      isContested := true }

def romansSource := "SRC.NT.ROM.5.18-19"

/-- The choice belongs to the caller. No tag in this study supplies one. -/
def compilePassage (s : Study) (choice : Option Nat) : Except String InterpretationProfile := do
  unless s.passages.any (fun p => p.sourceIds.contains romansSource && p.verified && p.skipped == 0) do
    throw "Unverified comparison source"
  let branches := choice.toList.map (romansSource, ·)
  let p ← compileTextToLogicProfileChecked branches canonicalSemanticCorpus
  let ids := romansFiveProvenance branches canonicalSemanticCorpus
  unless ids.length == choice.toList.length && ids.all (fun rid =>
      p.activeReadings.contains rid && hasReadingPairFast romansSource rid) do
    throw "Unbound Romans provenance"
  if p.activeReadings.contains "R.PREM.H4.UNIFORM_CAP" then throw "Unlicensed rate premise"
  return p

/-- Run the passage compiler first. Carry only independently selected,
unambiguous lexical assignments through the certified reading gate.
Neither a lexical variant nor an echo chooses a terminal scope. -/
def compileOverlay (s : Study) (profile : TextLogic.Overlay.Profile) :
    Except String InterpretationProfile := do
  let audited ← s.b.profile profile.id
  unless toJson audited == toJson profile do throw "Unregistered profile revision"
  let baseline ← compilePassage s none
  let options := profile.selected.filterMap fun t =>
    match readingCandidates t with
    | [r] => some r
    | _ => none
  let p ← compileCertifiedProfileFromReadings ("TL." ++ profile.id) profile.description
    (baseline.activeReadings ++ options) allPhilologyDossiers
  unless options.all p.activeReadings.contains &&
      !(p.activeReadings.contains "R.PREM.H4.UNIFORM_CAP") &&
      !(p.activeReadings.contains "R.ER.ROM5.UNIVERSAL_SYMMETRY") &&
      !(p.activeReadings.contains "R.ER.ROM5.FAITH_RECEPTION") do
    throw "Unsupported lexical or scope projection"
  return p

def registerOK (s : Study) : Bool :=
  let imported := importedReadings s
  decide (imported.map (·.readingId)).Nodup &&
  imported.all (fun r => hasDeepSourceFast r.sourceId && !hasReadingIdFast r.readingId) &&
  s.b.profiles.all (fun p => (compileOverlay s p).isOk) &&
  s.passages.all (fun p => !p.sourceIds.isEmpty && p.sourceIds.all hasDeepSourceFast) &&
  allPhilologyDossiers.length == 178 &&
  dossiers.all (fun (id,ns) => edenDossiers.any fun d =>
    d.dossierId == id && ns.all fun n =>
      (s.passages[n-1]?).any fun p => p.sourceIds.any d.sourceIds.contains) &&
  links.length == 24 && decide (links.map (·.conclusion)).Nodup &&
  links.all (fun edge =>
    ((certified.any (·.id == edge.claim) && edenDossiers.any (·.dossierId == edge.dossier)) ||
      (Corpus.agencyCertified.any (·.id == edge.claim) && agencyDossiers.any (·.dossierId == edge.dossier))) &&
    allConclusions.any fun k => k.id == edge.conclusion && k.leanDeclaration == edge.original) &&
  ["RC","RK","RR"].all (fun id => (readingCandidates id).all fun rid =>
    hasReadingPairFast "SRC.NT.ROM.5.12-21" rid &&
    (readingsFor s "SRC.NT.ROM.5.12-21").contains rid) &&
  [none,some 0,some 1].all (fun i => (compilePassage s i).isOk) &&
  !(compilePassage s (some 2)).isOk

def bridgeJson (s : Study) : Json :=
  let refs := s.passages.map fun p =>
    Json.mkObj [("passage",toJson p.id),("sourceIds",toJson p.sourceIds),
      ("readingIds",toJson (p.sourceIds.flatMap (readingsFor s)))]
  let rawOptions := (importedReadings s).map fun r => Json.mkObj
    [("readingId",toJson r.readingId),("sourceId",toJson r.sourceId),("basis",toJson r.originalBasis),
     ("label",toJson r.label),("parameter",toJson r.formalParameterTag)]
  let senses := s.b.profiles.map fun p =>
    let candidates := p.selected.flatMap readingCandidates
    let chosen := match compileOverlay s p with
      | .ok compiled => candidates.filter compiled.activeReadings.contains
      | .error _ => []
    Json.mkObj [("profile",toJson p.id),("readingCandidates",toJson candidates),
      ("compiledReadingIds",toJson chosen)]
  let scenarios := [none,some 0,some 1].map fun i =>
    Json.mkObj [("sourceId",toJson romansSource),("branch",toJson i),
      ("readingIds",toJson (romansFiveProvenance (i.toList.map (romansSource, ·)) canonicalSemanticCorpus)),
      ("compiled",toJson (compilePassage s i).isOk)]
  let stage1 := dossiers.map fun (id,ns) => Json.mkObj [("dossierId",toJson id),
    ("passages",toJson (ns.filterMap fun n => (s.passages[n-1]?).map Passage.id))]
  let catalog := field ((Json.parse catalogText).toOption.getD .null) "catalog"
  let output := s.doc.setObjVal! "sourceCatalog" catalog
  output.setObjVal! "provenance" (Json.mkObj [("passageBindings",toJson refs),("rawReadings",toJson rawOptions),
    ("interpretationLinks",toJson links),("stage1",toJson stage1),
    ("lexicalAlternatives",toJson senses),("independentForwardExperiments",toJson scenarios),
    ("snapshotHash",toJson studyHash),("schema",toJson 1)])

/-- The document and its executable projections must still identify the
current Lean registry, including the exact admissibility decisions. -/
def boundRegistry (r : Corpus.Registry) : Bool := Id.run do
  let ss := allDeepSources.filter (fun s => s.kind == .scripture)
  let .ok js := r.doc.getObjValAs? (List Json) "sources" | return false
  unless ss.length == r.sources.length && allPhilologyDossiers.length == r.dossiers.length do
    return false
  for a in ss, s in r.sources, j in js do
    let .scripture ref := a.payload | return false
    unless a.id == s.id && a.title == s.sourceTitle && ref.passage == Corpus.textField j "passage" &&
        field j "readingIds" == toJson ((allReadings.filter (·.sourceId == a.id)).map (·.readingId)) &&
        field j "dossiers" == toJson ((allPhilologyDossiers.filter (fun d => d.sourceIds.contains a.id)).map
          (·.dossierId)) do
      return false
  for p in allPhilologyDossiers, j in r.dossiers do
    let binding := field (field (field j "bundle") "catalog") "binding"
    let doc := field binding "dossier"
    let .ok vs := doc.getObjValAs? (List Json) "readingVerdicts" | return false
    let .ok rs := binding.getObjValAs? (List Json) "readings" | return false
    unless p.dossierId == Corpus.textField j "id" && p.dossierId == Corpus.textField doc "dossierId" &&
        toJson p.sourceIds == field doc "sourceIds" && p.sourceIds.all hasDeepSourceFast &&
        p.originalPhrase == Corpus.textField doc "originalPhrase" &&
        p.morphologicalAndSyntacticAnalysis == Corpus.textField doc "morphologicalAndSyntacticAnalysis" &&
        p.secondTempleAndManuscriptEvidence == Corpus.textField doc "secondTempleAndManuscriptEvidence" &&
        p.readingVerdicts.length == vs.length &&
        (p.readingVerdicts.filterMap (·.readingId?)) == rs.map (Corpus.textField · "readingId") do
      return false
    for v in p.readingVerdicts, row in vs do
      unless toJson v.readingId? == field row "readingId" && v.readingLabel == Corpus.textField row "readingLabel" &&
          v.status.label == Corpus.textField row "status" && v.grammaticalReason == Corpus.textField row "grammaticalReason" do
        return false
    for a in rs do
      let id := Corpus.textField a "readingId"
      let sid := Corpus.textField a "sourceId"
      unless p.sourceIds.contains sid && hasReadingPairFast sid id &&
          allReadings.any (fun z => z.readingId == id && z.originalBasis == Corpus.textField a "originalBasis") do
        return false
  return true

def verify (env : Environment) : IO (Except String Json) := do
  let .ok s := study | return .error "Cannot decode the registered TextLogic experiment"
  let .ok full := Corpus.registry | return .error "Cannot decode full Scripture registry"
  unless boundRegistry full do return .error "TL001 unbound Scripture or Stage 1 reading"
  if let .error msg := Corpus.validate full (fun n => env.contains n.toName) then return .error msg
  IO.println s!"TextLogic corpus: {full.sources.length} sources, {full.windows.length} models, {full.dossiers.length} verified dossier overlays"
  let ax := DDF.Meta.TarjanAxiomAudit.auditEnvironmentTarjan env
    (fun m => m.getRoot == `TextLogic || (`DDF.Kernel.TextLogic).isPrefixOf m)
    (fun _ => "TextLogic") ["TextLogic"]
  let foundation := ax.totalTheorems > 0 && ax.customAxioms.isEmpty && ax.unexpectedAxioms.isEmpty &&
    ax.unresolvedNames.isEmpty && env.contains ``TextLogic.Overlay.raw_preserved &&
    env.contains ``TextLogic.DDFCertificates.P23.forced_2_meaning &&
    groundings.all (fun g => env.contains g.name) &&
    s.diffs.all (fun d => ((field d "theorem").getStr?).toOption.any fun n => env.contains n.toName)
  let outcomes := checks s (registerOK s) foundation
  let failed := (outcomes.filter (!·.2)).map Prod.fst
  unless (s.passages.all fun p => p.sourceIds.all hasDeepSourceFast) do
    return .error "Unregistered TextLogic source"
  for p in s.b.profiles do
    if let .error msg := compileOverlay s p then return .error (p.id ++ " " ++ msg)
  let mutations := stressCases s
  IO.println s!"TextLogic: {outcomes.length - failed.length}/{outcomes.length} TL001-TL020, {certified.length} claims, {s.b.profiles.length} profiles, {(mutations.filter Prod.snd).length}/{mutations.length} mutation checks, {ax.totalTheorems} audited theorems"
  unless failed.isEmpty && outcomes.length == 20 do
    return .error ("TextLogic failures " ++ ", ".intercalate failed)
  return .ok (((bridgeJson s).setObjVal! "corpus" full.doc).setObjVal! "audit" (Json.mkObj (outcomes.map fun (k,b) => (k,toJson b))))

end DDF.Kernel.TextLogicBridge
