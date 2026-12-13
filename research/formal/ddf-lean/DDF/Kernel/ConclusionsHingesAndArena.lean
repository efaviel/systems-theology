import DDF.Kernel.ConclusionSchema
import DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness
import DDF.Hinges.CreatorVsCommissionedAgentHinge
import DDF.Hinges.EvidentialHorrorAndHiddennessHinge
import DDF.Hinges.FreeRefusalVsRestorativeGraceHinge
import DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge
import DDF.Meta.CompleteDisputeDecisionCatalog
import DDF.Meta.ModalCollapseMasterTaxonomy
import DDF.Meta.WorldviewParetoFrontier
import DDF.Rivals.AugustinianReformedECT
import DDF.Rivals.AxiarchicImpersonalism
import DDF.Rivals.ClassicalThomisticSimplicity
import DDF.Rivals.CognitiveDebunkingOfReligion
import DDF.Rivals.ConditionalImmortalitySteelman
import DDF.Rivals.IslamicClassicalKalamAndTawhid
import DDF.Rivals.KantianDeontologyAndMoralPostulates
import DDF.Rivals.MolinismAndMiddleKnowledge
import DDF.Rivals.NaturalisticMoralRealism
import DDF.Rivals.NonDualismAndAnatta
import DDF.Rivals.OpenAndProcessTheism
import DDF.Rivals.RawlsianContractualismAndScanlon
import DDF.Rivals.ReductivePhysicalism
import DDF.Rivals.SimulationAndComputationalism
import DDF.Rivals.TheravadaKarmaAndRebirth
import DDF.Rivals.TotalUtilitarianismAndLongtermism
import DDF.Rivals.UniversalReconciliationSteelman
import DDF.UnifiedReality.DomainSynthesisBridges.MasterGrandSynthesisBridge
import DDF.UnifiedReality.CrossLayerSpine.GrandUnifiedRealityTheorem

namespace DDF.Kernel

/-- Include the names of the theorems that establish the accompanying boundary. -/
private def citedBoundary (note : String) (witnesses : List Lean.Name) : String :=
  note ++ " (" ++ String.intercalate ", " (witnesses.map toString) ++ ")."

/-- Source-bound conclusions for the five governing hinges and the comparative arena. -/
def hingesAndArenaConclusions : List ConclusionEntry :=
  [
    -- Personal fidelity and axiarchic selection
    { id := "K.HNG.001"
      domain := .governingHinges
      title := "Healing on an open menu and restoration on a shared menu"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge.Example.selection_before_and_after_death
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.H1.SOURCE_OWNERSHIP"
            readingIds := ["R.PREM.H1.PERSONAL_OWNER"]
            role := "In the personal reading the source makes and keeps the pledge."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.H1.LOCAL_RESTORER_RIVAL"
            readingIds := ["R.PREM.H1.LOCAL_RESTORER"]
            role := "In the impersonal reading a local speaker makes and keeps it."
            kind := .formalPremise } ]
      formalStatement :=
        "Healing scores strictly above replacement in the two-history example. With both histories " ++
        "available, healing is the unique selection. On the menu that fixes the victim's absence at time " ++
        "two, replacement is the unique selection."
      boundaryNote := citedBoundary
        ("On the shared return menu, axiarchic selection delivers to the original victim. The shared " ++
          "menu and archive leave the performer undetermined. Personal ownership assigns performance " ++
          "to the source. Local ownership assigns it to the local pledger")
        [ ``DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge.Example.FairMenu.fair_menu_axiarchy_vs_personal_fidelity ]
      flipsUnderReadings := ["R.PREM.H1.PERSONAL_OWNER", "R.PREM.H1.LOCAL_RESTORER"] },
    { id := "K.HNG.002"
      domain := .governingHinges
      title := "A kept restoration pledge reaches outside the mortality-closed menu"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge.ReturnPower.kept_return_outside_physical_menu
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.CROSS_DEATH_RESTORATION_POWER"
            readingIds := []
            role := "Supplies the return power and the closure condition on the physical menu."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.PERSONAL_IDENTITY_CONTINUITY"
            readingIds := ["R.PREM.ONT.NUMERICAL_CONTINUITY"]
            role := "Tracks whether the late recipient is the injured bearer."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.H1.IMPERSONAL_AXIARCHIC_SELECTOR"
            readingIds := ["R.PREM.H1.NO_RESTORER"]
            role :=
              "The agentless scenario withdraws the premise that some pledger can perform the promised " ++
              "return."
            kind := .formalPremise } ]
      formalStatement :=
        "Suppose the victim dies unhealed, the pledger can keep the promise at the return date, and every " ++
        "history on the physical menu ends in unhealed death for this loss. An authorized voice can enact " ++
        "a history outside that menu with an effective receipt for the victim."
      boundaryNote := citedBoundary
        ("In the example the victim is absent from time two up to time four. Restoration then yields " ++
          "a receipt, while the duplicate fails the receipt condition. A capable pledger with " ++
          "effective delivery is an explicit premise. The no-restorer scenario withdraws it")
        [``DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge.Example.cross_death_delivery_hinge]
      flipsUnderReadings := ["R.PREM.H1.NO_RESTORER"] },
    { id := "K.HNG.003"
      domain := .governingHinges
      title := "The archive cannot identify who made the pledge"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge.archive_never_identifies_source_pledge
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.H1.SOURCE_OWNERSHIP"
            readingIds := ["R.PREM.H1.PERSONAL_OWNER"]
            role := "Assigns the pledging voice to the source."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.H1.LOCAL_RESTORER_RIVAL"
            readingIds := ["R.PREM.H1.LOCAL_RESTORER"]
            role := "Supplies the competing local attribution for the same utterances."
            kind := .formalPremise } ]
      formalStatement :=
        "Given a source pledge, a bearer distinct from its recipient, and any fixed auxiliary " ++
        "observation, there is another dialogue with the same utterances. No test of that observation and " ++
        "archive correctly identifies a source pledge in both dialogues."
      boundaryNote := citedBoundary
        ("A dialogue can assign the pledge to the distinct local bearer or the source while " ++
          "preserving the utterances. The shared menu and archive leave the performer undetermined. " ++
          "Personal ownership assigns performance to the source. Local ownership assigns it to the " ++
          "local pledger")
        [ ``DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge.local_reading_of_source_pledge,
          ``DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge.source_reading_of_local_pledge ]
      flipsUnderReadings := ["R.PREM.H1.PERSONAL_OWNER", "R.PREM.H1.LOCAL_RESTORER"] },
    { id := "K.HNG.004"
      domain := .governingHinges
      title := "Agentless selection can realize the victim's recovery"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge.Example.Agentless.selector_alone_maximizes
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.H1.IMPERSONAL_AXIARCHIC_SELECTOR"
            readingIds := ["R.PREM.H1.NO_RESTORER"]
            role := "Keeps both continuations feasible while assigning restoration power to no voice."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.H1.LOCAL_RESTORER_RIVAL"
            readingIds := ["R.PREM.H1.LOCAL_RESTORER"]
            role := "Provides the comparison in which a local speaker can perform a pledge."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.H1.SOURCE_OWNERSHIP"
            readingIds := ["R.PREM.H1.PERSONAL_OWNER"]
            role := "In the personal-ownership model the source keeps the pledge to the recovered victim."
            kind := .formalPremise } ]
      formalStatement :=
        "With both late continuations available and the injured victim's recovery as the score, a " ++
        "continuation maximizes value if and only if it is the restored one."
      boundaryNote := citedBoundary
        ("In the agentless example the original victim receives the parcel, no voice performs the " ++
          "pledge, and the local debtor still owes it at every date. The alternative ownership models " ++
          "preserve recovery while changing who performs")
        [ ``DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge.Example.Agentless.delivery_without_performance ]
      flipsUnderReadings := ["R.PREM.H1.PERSONAL_OWNER", "R.PREM.H1.LOCAL_RESTORER", "R.PREM.H1.NO_RESTORER"] },
    { id := "K.HNG.005"
      domain := .governingHinges
      title := "Provenance odds factor into the record, traces, and code lengths"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge.sourceOdds_eq
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.H1.PROVENANCE_LIKELIHOOD"
            readingIds := ["R.PREM.H1.PROVENANCE_DISCRIMINATING", "R.PREM.H1.PROVENANCE_NEUTRAL"]
            role := "Supplies the hit and false-alarm rates for each tested trace."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.MDL.CODE_LENGTH"
            readingIds := []
            role := "Weights a proposed origin by its binary description length."
            kind := .formalPremise } ]
      formalStatement :=
        "The odds of source against local authorship equal the record likelihood ratio times the product " ++
        "of the tested trace ratios times 2^localBits / 2^sourceBits."
      boundaryNote := citedBoundary
        ("A report of local origin lowers the source odds exactly when its hit rate exceeds its " ++
          "false-alarm rate. Under that same inequality, a report against local origin raises the " ++
          "odds. Equal hit and false-alarm rates give each tested trace a factor of one. The odds then " ++
          "equal the record factor times the coding odds. Equal likelihood for the record leaves only " ++
          "the coding odds")
        [``DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge.TraceCalibration.factor_directions]
      flipsUnderReadings := ["R.PREM.H1.PROVENANCE_DISCRIMINATING", "R.PREM.H1.PROVENANCE_NEUTRAL"] },
    { id := "K.HNG.006"
      domain := .governingHinges
      title := "A shared record with no traces leaves only coding odds"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge.record_alone_leaves_coding_odds
      dependsOn := ["K.HNG.005"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.H1.PROVENANCE_LIKELIHOOD"
            readingIds := ["R.PREM.H1.PROVENANCE_NEUTRAL"]
            role := "Identifies the role of uninformative provenance. This result uses an empty set of tests."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.SIGNED_CODE_NEUTRALITY"
            readingIds := []
            role := "Allows either origin to have the shorter description."
            kind := .formalPremise } ]
      formalStatement :=
        "If both origins give the record equal likelihood and the trace dossier is empty, source odds " ++
        "equal 2^localBits / 2^sourceBits. The source leads exactly when its code is shorter, and the " ++
        "local origin leads exactly when its code is shorter."
      boundaryNote :=
        "Equal lengths give odds of one. The shared-record premise concerns the likelihood assigned by " ++
        "each origin."
      flipsUnderReadings := [] },

    -- Horror, hiddenness, and observed resolution
    { id := "K.HNG.007"
      domain := .governingHinges
      title := "A resolved history can still halve the prior odds"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Hinges.EvidentialHorrorAndHiddennessHinge.DelayInjuryForecast.resolved_history_evidential_penalty
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.H2.RESOLVED_HISTORY_PENALTY"
            readingIds := ["R.PREM.H2.ADVERSE_RESOLVED_COST"]
            role := "Assigns the delay-and-injury record its two forecast rates."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.H2.DELAYED_ENCOUNTER_POLICY"
            readingIds := ["R.PREM.H2.COMPLETE_DELAY_WARRANT"]
            role := "Accounts for the delayed encounter in the resolved example."
            kind := .formalPremise } ]
      formalStatement :=
        "The constructed episode satisfies the resolution account. Its joint record of delay three and " ++
        "injury has probability 1/4 under G and 1/2 under N. The resulting Bayes factor of 1/2 halves any " ++
        "positive prior odds."
      boundaryNote := citedBoundary
        ("The forecasts agree on each marginal rate. The measured event is the delay-and-injury " ++
          "record. A further observed resolution has a separate conditional likelihood ratio")
        [``DDF.Hinges.EvidentialHorrorAndHiddennessHinge.DelayInjuryForecast.marginal_rates_agree]
      flipsUnderReadings := [] },
    { id := "K.HNG.008"
      domain := .governingHinges
      title := "A neutral miss and a neutral sighting go together"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Hinges.EvidentialHorrorAndHiddennessHinge.DetectionForecast.free_miss_iff_worthless_sighting
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.H2.SIGHTING_MISS_BALANCE"
            readingIds := ["R.PREM.H2.SENSITIVE_NOSEEUM", "R.PREM.H2.SKEPTICAL_NEUTRAL_MISS"]
            role := "Changes the relative detection forecasts for the same search."
            kind := .formalPremise } ]
      formalStatement :=
        "If the sighting probability under N lies strictly between zero and one, the miss has Bayes " ++
        "factor one if and only if the sighting has Bayes factor one."
      boundaryNote := citedBoundary
        ("The N-probability-weighted mean of the two factors is one. A sighting favors G exactly " ++
          "when the miss costs G odds")
        [ ``DDF.Hinges.EvidentialHorrorAndHiddennessHinge.DetectionForecast.sighting_and_miss_balance,
          ``DDF.Hinges.EvidentialHorrorAndHiddennessHinge.DetectionForecast.miss_costs_iff_sighting_pays ]
      flipsUnderReadings := ["R.PREM.H2.SENSITIVE_NOSEEUM", "R.PREM.H2.SKEPTICAL_NEUTRAL_MISS"] },
    { id := "K.HNG.009"
      domain := .governingHinges
      title := "An observed resolution contributes its conditional likelihood ratio"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Hinges.EvidentialHorrorAndHiddennessHinge.observed_resolution_factor
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.H2.OBSERVED_RESOLUTION_GAIN"
            readingIds := ["R.PREM.H2.RESOLUTION_OFFSETS_COST"]
            role :=
              "Supplies a reading in which the conditional resolution factor is large enough to offset " ++
              "the cost."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.BAYES.CONDITIONAL"
            readingIds := ["R.PREM.EPIST.SHARP_BAYES"]
            role := "Uses two probability measures on the same observations."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.H2.RESOLVED_HISTORY_PENALTY"
            readingIds := ["R.PREM.H2.ADVERSE_RESOLVED_COST"]
            role :=
              "Supplies the adverse cost factor that persists when the conditional resolution factor " ++
              "is one."
            kind := .formalPremise } ]
      formalStatement :=
        "If N gives positive probability to observing both cost and resolution, the likelihood ratio for " ++
        "the joint event equals the cost likelihood ratio times the ratio of the conditional resolution " ++
        "probabilities under G and N."
      boundaryNote :=
        "Assume the cost likelihood ratio is positive. At resolution factor one the cost ratio is " ++
        "unchanged. A factor above one raises it. Reaching joint odds factor one also requires " ++
        "offsetting the full initial penalty."
      flipsUnderReadings := ["R.PREM.H2.ADVERSE_RESOLVED_COST", "R.PREM.H2.RESOLUTION_OFFSETS_COST"] },
    { id := "K.HNG.010"
      domain := .governingHinges
      title := "The exact threshold for resolution to offset a cost"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Hinges.EvidentialHorrorAndHiddennessHinge.resolution_offsets_cost_iff
      dependsOn := ["K.HNG.009"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.H2.RESOLVED_HISTORY_PENALTY"
            readingIds := ["R.PREM.H2.ADVERSE_RESOLVED_COST"]
            role := "Provides the adverse cost against which the resolution gain is measured."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.H2.OBSERVED_RESOLUTION_GAIN"
            readingIds := ["R.PREM.H2.RESOLUTION_OFFSETS_COST"]
            role := "Specifies the compensating conditional gain."
            kind := .formalPremise } ]
      formalStatement :=
        "Assume G assigns positive probability to the cost and N supports the joint observation of cost " ++
        "and resolution. The joint likelihood ratio is at least one exactly when the conditional " ++
        "resolution ratio is at least N(cost) / G(cost)."
      boundaryNote :=
        "At equality the joint factor is one and the prior odds are preserved. Below the threshold the " ++
        "joint observation remains adverse to G."
      flipsUnderReadings := ["R.PREM.H2.ADVERSE_RESOLVED_COST", "R.PREM.H2.RESOLUTION_OFFSETS_COST"] },
    { id := "K.HNG.011"
      domain := .governingHinges
      title := "Odds after a record, a missed sighting, and a resolution"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Hinges.EvidentialHorrorAndHiddennessHinge.record_miss_and_resolution_odds
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.H2.SIGHTING_MISS_BALANCE"
            readingIds := ["R.PREM.H2.SENSITIVE_NOSEEUM", "R.PREM.H2.SKEPTICAL_NEUTRAL_MISS"]
            role := "Sets the miss factor conditional on the record."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.H2.OBSERVED_RESOLUTION_GAIN"
            readingIds := ["R.PREM.H2.RESOLUTION_OFFSETS_COST"]
            role := "Sets the resolution factor conditional on the record and the miss."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.H2.RESOLVED_HISTORY_PENALTY"
            readingIds := ["R.PREM.H2.ADVERSE_RESOLVED_COST"]
            role := "Supplies the adverse record factor that enters before the miss and the observed resolution."
            kind := .formalPremise } ]
      formalStatement :=
        "When G supports the record and N supports the full joint observation, prior odds times the joint " ++
        "likelihood ratio equal prior odds multiplied by the record ratio, the induced miss factor, and " ++
        "the resolution ratio given the record and miss."
      boundaryNote :=
        "All three observations belong to the same probability space and each factor conditions on the " ++
        "preceding observations. A neutral supported miss contributes one. The conditional resolution " ++
        "factor offsets the preceding penalty exactly when the full product reaches or exceeds one."
      flipsUnderReadings :=
        [ "R.PREM.H2.ADVERSE_RESOLVED_COST"
        , "R.PREM.H2.RESOLUTION_OFFSETS_COST"
        , "R.PREM.H2.SENSITIVE_NOSEEUM"
        , "R.PREM.H2.SKEPTICAL_NEUTRAL_MISS" ] },

    -- Creator and commissioned agent
    { id := "K.HNG.012"
      domain := .governingHinges
      title := "Creator and commissioned-agent odds with either code shorter"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Hinges.CreatorVsCommissionedAgentHinge.signedOdds_eq
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.H3.SIGNED_COMPLEXITY_PENALTY"
            readingIds := ["R.PREM.H3.NEUTRAL_BITS", "R.PREM.H3.INCARNATION_PENALTY_BITS"]
            role := "Sets the creator and agent code lengths independently."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.SIGNED_CODE_NEUTRALITY"
            readingIds := ["R.PREM.H3.CREATOR_SHORTER_BITS"]
            role := "Includes a coding choice favorable to the creator."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.H3.INCARNATION_PREROGATIVE_BF"
            readingIds := ["R.PREM.H3.PREROGATIVE_CLEARS_PENALTY"]
            role := "A strong prerogative dossier can lift the full evidence product above the coding threshold."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.H3.COMMISSIONED_AGENT_RIVAL"
            readingIds := ["R.PREM.H3.COMMISSIONED_AGENT_SUFFICES"]
            role := "The agent leads when the full evidence product falls below the coding threshold."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.COPY_DEPENDENCE_TESTIMONY"
            readingIds := ["R.PREM.EPIST.LATENT_COPY_MIX"]
            role :=
              "With copying, the joint likelihood of the reports replaces the product of independent " ++
              "report likelihoods."
            kind := .formalPremise } ]
      formalStatement :=
        "Creator-to-agent odds equal the product of the cosmology, vindication, and prerogative-report " ++
        "Bayes factors multiplied by 2^agentBits / 2^creatorBits."
      boundaryNote :=
        "Equal code lengths leave the evidence product unchanged. A longer creator code discounts it " ++
        "and a shorter code increases the creator's odds. Treating the report factor as a product of " ++
        "individual report ratios requires independence under both hypotheses. With copying use the " ++
        "joint report ratio."
      flipsUnderReadings :=
        [ "R.PREM.H3.NEUTRAL_BITS"
        , "R.PREM.H3.INCARNATION_PENALTY_BITS"
        , "R.PREM.H3.CREATOR_SHORTER_BITS"
        , "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY"
        , "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES"
        , "R.PREM.EPIST.LATENT_COPY_MIX" ] },
    { id := "K.HNG.013"
      domain := .governingHinges
      title := "Equal code lengths leave the three evidence factors"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Hinges.CreatorVsCommissionedAgentHinge.equal_lengths_odds
      dependsOn := ["K.HNG.012"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.H3.SIGNED_COMPLEXITY_PENALTY"
            readingIds := ["R.PREM.H3.NEUTRAL_BITS", "R.PREM.H3.INCARNATION_PENALTY_BITS"]
            role := "Distinguishes equal code lengths from a positive creator bit premium."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.SIGNED_CODE_NEUTRALITY"
            readingIds := ["R.PREM.H3.CREATOR_SHORTER_BITS"]
            role := "Records the alternative ordering of the lengths."
            kind := .formalPremise } ]
      formalStatement :=
        "At equal creator and agent code lengths, the signed odds equal the cosmology factor times the " ++
        "vindication factor times the prerogative-report factor."
      boundaryNote :=
        "The coding multiplier is one. A tie therefore requires the evidence product to equal one."
      flipsUnderReadings := ["R.PREM.H3.INCARNATION_PENALTY_BITS", "R.PREM.H3.CREATOR_SHORTER_BITS"] },
    { id := "K.HNG.014"
      domain := .governingHinges
      title := "The full evidence threshold when vindication forecasts may differ"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Hinges.CreatorVsCommissionedAgentHinge.signed_discriminating_evidence
      dependsOn := ["K.HNG.012"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.H3.INCARNATION_PREROGATIVE_BF"
            readingIds := ["R.PREM.H3.PREROGATIVE_CLEARS_PENALTY"]
            role := "Supplies a dossier that can raise the evidence product."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.H3.COMMISSIONED_AGENT_RIVAL"
            readingIds := ["R.PREM.H3.COMMISSIONED_AGENT_SUFFICES"]
            role := "Supplies a rival reading with weak or copied prerogative reports."
            kind := .formalPremise },
          { sourceId := "SRC.OT.DAN.7.13-14"
            readingIds := ["R.OT.DAN.7.13-14.HEAVENLY_PREROGATIVE", "R.OT.DAN.7.13-14.COMMISSIONED_AGENT"]
            role :=
              "Illustrates the two readings of a prerogative report. Its likelihood remains a model " ++
              "input."
            kind := .textualWitness },
          { sourceId := "SRC.PREM.H3.SIGNED_COMPLEXITY_PENALTY"
            readingIds := ["R.PREM.H3.NEUTRAL_BITS", "R.PREM.H3.INCARNATION_PENALTY_BITS"]
            role :=
              "Allows equal lengths or extra creator bits, changing the prior odds at a fixed evidence " ++
              "product."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.SIGNED_CODE_NEUTRALITY"
            readingIds := ["R.PREM.H3.CREATOR_SHORTER_BITS"]
            role := "A shorter creator code favors the creator in the prior odds."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.COPY_DEPENDENCE_TESTIMONY"
            readingIds := ["R.PREM.EPIST.LATENT_COPY_MIX"]
            role :=
              "With copying, the joint likelihood of the reports replaces the product of independent " ++
              "report likelihoods."
            kind := .formalPremise },
          { sourceId := "SRC.HISX.1ENOCH"
            readingIds := ["R.HISX.1ENOCH.CHOSEN_JUDGE"]
            role := "Provides a Second-Temple Parables of Enoch comparator for a chosen eschatological Son of Man exercising judgment as a commissioned agent."
            kind := .textualWitness } ]
      formalStatement :=
        "The creator leads exactly when the product of the cosmology, vindication, and prerogative " ++
        "factors times 2^agentBits exceeds 2^creatorBits. The two hypotheses may assign different " ++
        "likelihoods to vindication."
      boundaryNote := citedBoundary
        ("The reverse strict inequality gives the agent the lead, and equality gives a tie. With a " ++
          "positive extra-bit premium the creator needs the full evidence product to exceed " ++
          "2^extraBits. Multiplying individual report ratios assumes independence under both " ++
          "hypotheses. With copying the prerogative factor is the joint report ratio")
        [ ``DDF.Hinges.CreatorVsCommissionedAgentHinge.signed_agent_leads_iff,
          ``DDF.Hinges.CreatorVsCommissionedAgentHinge.signed_tie_iff,
          ``DDF.Hinges.CreatorVsCommissionedAgentHinge.general_discriminating_evidence ]
      flipsUnderReadings :=
        [ "R.PREM.H3.NEUTRAL_BITS"
        , "R.PREM.H3.INCARNATION_PENALTY_BITS"
        , "R.PREM.H3.CREATOR_SHORTER_BITS"
        , "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY"
        , "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES"
        , "R.PREM.EPIST.LATENT_COPY_MIX" ] },
    { id := "K.HNG.015"
      domain := .governingHinges
      title := "A shared miracle with no prerogative reports leaves the coding order"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Hinges.CreatorVsCommissionedAgentHinge.signed_shared_miracle_alone
      dependsOn := ["K.HNG.012"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.H3.SIGNED_COMPLEXITY_PENALTY"
            readingIds := ["R.PREM.H3.NEUTRAL_BITS", "R.PREM.H3.INCARNATION_PENALTY_BITS"]
            role := "Includes equal lengths and a longer creator specification."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.SIGNED_CODE_NEUTRALITY"
            readingIds := ["R.PREM.H3.CREATOR_SHORTER_BITS"]
            role := "Includes a shorter creator specification."
            kind := .formalPremise } ]
      formalStatement :=
        "When both hypotheses agree on the cosmology and vindication forecasts and the test set is empty, " ++
        "odds equal 2^agentBits / 2^creatorBits. The shorter description leads, with a tie exactly at " ++
        "equal lengths."
      boundaryNote :=
        "Both background forecasts must agree. A differing forecast or an additional tested report enters " ++
        "through the full odds equation."
      flipsUnderReadings :=
        [ "R.PREM.H3.NEUTRAL_BITS",
          "R.PREM.H3.INCARNATION_PENALTY_BITS",
          "R.PREM.H3.CREATOR_SHORTER_BITS" ] },
    { id := "K.HNG.016"
      domain := .governingHinges
      title := "Copying can reverse which hypothesis two affirmative reports favor"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Hinges.CreatorVsCommissionedAgentHinge.copy_rate_threshold
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.COPY_DEPENDENCE_TESTIMONY"
            readingIds := ["R.PREM.EPIST.INDEPENDENT_WITNESSES", "R.PREM.EPIST.LATENT_COPY_MIX"]
            role := "Interpolates between two independent draws and a copied report."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.H3.SIGNED_COMPLEXITY_PENALTY"
            readingIds := ["R.PREM.H3.INCARNATION_PENALTY_BITS"]
            role := "Supplies the fixed extra-bit premium in the comparison."
            kind := .formalPremise } ]
      formalStatement :=
        "Let c and a be the creator and agent probabilities of one affirmation, and let P = 2^extraBits. " ++
        "If g = c^2 - P * a^2 and l = P * a - c are both positive, the copy-rate cutoff g / (g + l) lies " ++
        "strictly between zero and one. The creator leads below it, the readings tie at it, and the agent " ++
        "leads above it."
      boundaryNote := citedBoundary
        ("Independence sets the copying rate to zero. With copying, the joint ratio determines the " ++
          "winner. The worked trial ties at 5/9. Separately, under shared background forecasts a " ++
          "single affirmative test can attain any positive target odds for a given question and bit " ++
          "premium")
        [ ``DDF.Hinges.CreatorVsCommissionedAgentHinge.trial_provenance_threshold,
          ``DDF.Hinges.CreatorVsCommissionedAgentHinge.realize_target_odds ]
      flipsUnderReadings := ["R.PREM.EPIST.INDEPENDENT_WITNESSES", "R.PREM.EPIST.LATENT_COPY_MIX"] },

    -- Free refusal and restorative grace
    { id := "K.HNG.017"
      domain := .governingHinges
      title := "An oscillating life escapes both population verdicts"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.oscillating_countermodel
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.H4.UNBOUNDED_OSCILLATION_OPEN"
            readingIds := ["R.PREM.H4.OSCILLATION"]
            role := "Allows a life to keep deliberating under the shared core."
            kind := .formalPremise },
          { sourceId := "SRC.PREMX.RIVAL.UNIVERSAL_RECONCILIATION"
            readingIds := ["R.PREMX.RIVAL.UNIVERSAL_PERSUASIVE_VICTORY"]
            role := "Eventual free assent for every person excludes the oscillating witness."
            kind := .formalPremise } ]
      formalStatement :=
        "For every initial delay the oscillating world satisfies the shared core and has endless " ++
        "deliberation. Universal reconciliation fails there, and nobody ceases."
      boundaryNote := citedBoundary
        ("Other worlds satisfying the same core realize universal reconciliation or a divided " ++
          "population with one reconciled life and a binding refusal followed by cessation. Requiring " ++
          "eventual free assent for everyone excludes the endlessly deliberating life")
        [ ``DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.restorative_model,
          ``DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.divided_model ]
      flipsUnderReadings := ["R.PREMX.RIVAL.UNIVERSAL_PERSUASIVE_VICTORY"] },
    { id := "K.HNG.018"
      domain := .governingHinges
      title := "The shared core allows cessation after an involuntary seal"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.core_admits_involuntary_cessation
      dependsOn := ["K.HNG.019"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.H4.VOLUNTARY_SEAL_POLICY"
            readingIds := ["R.PREM.H4.UNRESTRICTED_SEAL", "R.PREM.H4.VOLUNTARY_ONLY"]
            role := "Distinguishes a transition permitted by the core from a seal that passes the assessment."
            kind := .formalPremise } ]
      formalStatement :=
        "There exists an assessed two-person world satisfying the shared core in which someone ceases, no " ++
        "one seals voluntarily, and the policy that honors only voluntary seals fails."
      boundaryNote := citedBoundary
        ("On the same modeled seal, passing the assessment requires freedom from coercion, " ++
          "competence, and understanding of irreversibility together. The witness exercises a " ++
          "permitted seal. If every invitation disables sealing, the cessation transition cannot occur " ++
          "even under an unrestricted assessment policy")
        [``DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.same_seal_different_assessments]
      flipsUnderReadings := ["R.PREM.H4.VOLUNTARY_ONLY"] },
    { id := "K.HNG.019"
      domain := .governingHinges
      title := "A voluntary-seal policy characterizes when someone ceases"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.cessation_iff_voluntary_seal
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.H4.VOLUNTARY_SEAL_POLICY"
            readingIds := ["R.PREM.H4.VOLUNTARY_ONLY", "R.PREM.H4.UNRESTRICTED_SEAL"]
            role := "Controls whether an effective seal must pass the voluntariness assessment."
            kind := .formalPremise } ]
      formalStatement :=
        "If the world honors only voluntary seals, someone ceases if and only if someone makes a " ++
        "permitted seal without coercion, competently and with understanding of its irreversibility."
      boundaryNote :=
        "The equivalence quantifies over people and dates. Both sides can be false when nobody seals."
      flipsUnderReadings := ["R.PREM.H4.UNRESTRICTED_SEAL"] },
    { id := "K.HNG.020"
      domain := .governingHinges
      title := "Hardening can bind a refusal without a seal"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.hardening_breaks_binding_iff_seal
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.H4.HARDENING_CLOSES_ASSENT"
            readingIds := ["R.PREM.H4.HARDENING"]
            role := "Restricts the available continuations after sufficiently many declines."
            kind := .formalPremise } ]
      formalStatement :=
        "For every limit, the steadily refusing life has lasting clarity and a binding refusal at that " ++
        "limit among continuations subject to hardening after limit + 1 declines. It remains unsettled, " ++
        "never seals, and has no binding refusal at any date among unrestricted continuations."
      boundaryNote := citedBoundary
        ("With unrestricted continuations and lasting clarity, a refusal binds at a date exactly " ++
          "when a free seal occurs there")
        [``DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.binding_iff_free_seal]
      flipsUnderReadings := ["R.PREM.H4.HARDENING"] },
    { id := "K.HNG.021"
      domain := .governingHinges
      title := "No finite prefix of replies decides every life's fate"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.no_finite_record_decides_fate
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.EXACT_HINGE_VARIATION"
            readingIds := []
            role := "Holds the invitation schedule and observed answers fixed while varying the future."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.H4.UNBOUNDED_OSCILLATION_OPEN"
            readingIds := ["R.PREM.H4.OSCILLATION"]
            role := "Supplies the continuation that remains open."
            kind := .formalPremise },
          { sourceId := "SRC.PREMX.RIVAL.UNIVERSAL_RECONCILIATION"
            readingIds := ["R.PREMX.RIVAL.UNIVERSAL_PERSUASIVE_VICTORY"]
            role :=
              "Requiring eventual free assent restricts which continuations of the common prefix are " ++
              "admissible."
            kind := .formalPremise } ]
      formalStatement :=
        "For every d, even access to the entire invitation schedule and the first d + 1 replies is " ++
        "insufficient to assign the realized fate correctly for all lives."
      boundaryNote := citedBoundary
        ("A common prefix has continuations with reconciliation, a binding seal, and permanent " ++
          "deliberation. Universal eventual free assent excludes the permanent-deliberation and " ++
          "binding-refusal continuations")
        [``DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.same_past_three_futures]
      flipsUnderReadings := ["R.PREMX.RIVAL.UNIVERSAL_PERSUASIVE_VICTORY"] },
    { id := "K.HNG.022"
      domain := .governingHinges
      title := "A uniform cap makes endless deliberation a null event"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.endless_deliberation_null
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.H4.FINITE_RESISTANCE_CAP"
            readingIds := ["R.PREM.H4.UNIFORM_CAP"]
            role := "Bounds every conditional chance of staying open by the same number below one."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.H4.UNBOUNDED_OSCILLATION_OPEN"
            readingIds := ["R.PREM.H4.OSCILLATION"]
            role := "Allows the contrasting uncapped process."
            kind := .formalPremise },
          { sourceId := "SRC.PREMX.MATH.MEASURE_ZERO_VS_IMPOSSIBILITY"
            readingIds := ["R.PREMX.MATH.MEASURE_ZERO_NONEMPTY_POSSIBILITY"]
            role :=
              "Separates a probability-zero statement from a statement about which individual lives " ++
              "exist."
            kind := .formalPremise } ]
      formalStatement :=
        "Under a probability measure with measurable open-life events, if every conditional stay " ++
        "probability is at most a fixed c < 1, the event of never settling has measure zero."
      boundaryNote := citedBoundary
        ("Under the same cap, almost every life reconciles or ceases. More generally, any lower " ++
          "bound on all finite products of stay chances is also a lower bound on the probability of " ++
          "endless deliberation")
        [ ``DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.almost_every_life_settles,
          ``DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.endless_deliberation_floor ]
      flipsUnderReadings := ["R.PREM.H4.OSCILLATION"] },
    { id := "K.HNG.023"
      domain := .governingHinges
      title := "Almost-sure reconciliation with a cap and no permitted seal"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.almost_sure_reconciliation_without_seal
      dependsOn := ["K.HNG.022"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.H4.FINITE_RESISTANCE_CAP"
            readingIds := ["R.PREM.H4.UNIFORM_CAP"]
            role := "Supplies the common subunit upper bound on the stay chance."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.H4.UNBOUNDED_OSCILLATION_OPEN"
            readingIds := ["R.PREM.H4.OSCILLATION"]
            role := "Allows a point mass on a life that keeps refusing."
            kind := .formalPremise } ]
      formalStatement :=
        "If the open-life events are measurable, all stay probabilities are bounded by a common c < 1, " ++
        "and no invitation ever permits a seal, the set of lives that fail to reconcile has probability " ++
        "zero."
      boundaryNote := citedBoundary
        ("Without the cap, a point mass on the steady refuser gives stay chance one at every date and " ++
          "probability one to endless deliberation. Enabling seals removes the no-seal premise. " ++
          "Probability one allows exceptional lives")
        [``DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.uncapped_deliberation_can_be_certain]
      flipsUnderReadings := ["R.PREM.H4.OSCILLATION"] },

    -- Prehuman pain and lifetime hiddenness
    { id := "K.HNG.024"
      domain := .governingHinges
      title := "Selective prevention can drive the pain-panel likelihood ratio to zero"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness.PainPanel.selective_prevention_tends_to_zero
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.H5.SELECTIVE_PREVENTION_CAP"
            readingIds := ["R.PREM.H5.ZERO_RESERVE"]
            role := "Caps each conditional design-to-biology episode ratio by a common c below one."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.H5.NONSELECTIVE_RESERVE_WEIGHT"
            readingIds := ["R.PREM.H5.POSITIVE_RESERVE"]
            role := "Identifies the mixture that can prevent collapse."
            kind := .formalPremise },
          { sourceId := "SRC.EMP.PALEOPATHOLOGY.PREDATION"
            readingIds := []
            role := "Motivates prehuman injury as an observation. The cap is a separate forecasting premise."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "If biology gives every prehuman pain prefix positive probability and every next-episode ratio on " ++
        "design-supported prefixes is at most a fixed 0 ≤ c < 1, the design-to-biology likelihood ratio " ++
        "tends to zero as the prefix grows."
      boundaryNote := citedBoundary
        ("At a finite prefix of length n the ratio is at most c^n. With positive reserve weight, " ++
          "the mixture cannot satisfy that uniform strict cap on all supported steps")
        [ ``DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness.PainPanel.selective_prevention_bound,
          ``DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness.PainPanel.reserve_refutes_uniform_cap ]
      flipsUnderReadings := ["R.PREM.H5.POSITIVE_RESERVE"] },
    { id := "K.HNG.025"
      domain := .governingHinges
      title := "A non-selective reserve sets a likelihood floor"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness.reserved_weight_floor
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.H5.NONSELECTIVE_RESERVE_WEIGHT"
            readingIds := ["R.PREM.H5.POSITIVE_RESERVE"]
            role := "Assigns weight w to a forecast that matches the reference law on every event."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.H5.SELECTIVE_PREVENTION_CAP"
            readingIds := ["R.PREM.H5.ZERO_RESERVE"]
            role := "Removes the reserve and supplies the uniform cap used in the contrasting result."
            kind := .formalPremise } ]
      formalStatement :=
        "For a mixture with weight w on the reference probability law and weight 1 - w on any other " ++
        "probability law, the likelihood ratio against the reference is at least w on every " ++
        "reference-supported event."
      boundaryNote := citedBoundary
        ("On a pain panel supported at every prefix, positive w rules out convergence to zero. When " ++
          "the other component obeys the uniform strict cap, the mixture ratio tends to w")
        [ ``DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness.PainPanel.reserve_blocks_collapse,
          ``DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness.PainPanel.reserved_weight_limit ]
      flipsUnderReadings := ["R.PREM.H5.ZERO_RESERVE"] },
    { id := "K.HNG.026"
      domain := .governingHinges
      title := "Completed lifetime hiddenness records retain the reserve-weight floor"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness.MortalStudy.reserve_floor
      dependsOn := ["K.HNG.025"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.H5.NONSELECTIVE_RESERVE_WEIGHT"
            readingIds := ["R.PREM.H5.POSITIVE_RESERVE"]
            role := "Retains a fraction of the reference law on every completed mortal record."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.H5.SELECTIVE_PREVENTION_CAP"
            readingIds := ["R.PREM.H5.ZERO_RESERVE"]
            role :=
              "Zero reserve leaves only the selective law. Decay on lifetime records needs its own " ++
              "hypotheses."
            kind := .formalPremise } ]
      formalStatement :=
        "For any selection rule and length n, if the reference law supports the completed lifetime " ++
        "record, the mixture-to-reference likelihood ratio for that record is at least its reserve weight " ++
        "w."
      boundaryNote := citedBoundary
        ("The completed record requires entry at the beginning, n qualifying live visits, and a " ++
          "qualifying death visit, all with willing nonbelief. If all lengths are supported and w is " ++
          "positive, the ratios cannot tend to zero. At zero reserve this lower bound is zero. Further " ++
          "assumptions on the selective component determine whether the lifetime likelihood ratios " ++
          "decay")
        [ ``DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness.MortalStudy.mem_completed,
          ``DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness.MortalStudy.reserve_blocks_collapse ]
      flipsUnderReadings := ["R.PREM.H5.POSITIVE_RESERVE", "R.PREM.H5.ZERO_RESERVE"] },
    { id := "K.HNG.027"
      domain := .governingHinges
      title := "Unobserved later restoration preserves animal and human record ratios"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness.later_restoration_preserves_pain_ratio
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.H5.POSTMORTEM_RATIO_INVARIANCE"
            readingIds := ["R.PREM.H5.POSTMORTEM_UNOBSERVED", "R.PREM.H5.POSTMORTEM_OBSERVED"]
            role := "Distinguishes an archived marginal from a joint observation including a later encounter."
            kind := .formalPremise },
          { sourceId := "SRC.PREMX.BIO.PREHUMAN_DEEP_TIME_SUFFERING"
            readingIds := ["R.PREMX.BIO.DEEP_TIME_REPAIR_EPISTEMICALLY_OPEN"]
            role := "Keeps the animal injury observation distinct from an unobserved restoration."
            kind := .formalPremise } ]
      formalStatement :=
        "Extend the design and biology laws by any respective Markov kernels. On the event determined " ++
        "solely by a supported animal pain prefix, the extended laws have exactly the original likelihood " ++
        "ratio."
      boundaryNote := citedBoundary
        ("The same holds for a supported completed human lifetime record under Boolean postmortem " ++
          "extensions. Counting a later encounter as observed multiplies the mortal event mass by q " ++
          "in the constant Bernoulli example")
        [ ``DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness.MortalStudy.postmortem_preserves_likelihood_ratio,
          ``DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness.MortalStudy.observed_postmortem_encounter ]
      flipsUnderReadings := ["R.PREM.H5.POSTMORTEM_OBSERVED"] },
    { id := "K.HNG.028"
      domain := .governingHinges
      title := "An episode alone cannot classify the sufferer's endorsement"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness.AppraisedHistory.no_episode_classifier_general
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.EXACT_HINGE_VARIATION"
            readingIds := []
            role := "Holds the episode fixed and varies the sufferer's testimony at review."
            kind := .formalPremise } ]
      formalStatement :=
        "Given any permissible, internally defeated episode, no predicate of the episode alone agrees " ++
        "with endorsed defeat on every permissible appraised history over those types."
      boundaryNote := citedBoundary
        ("At review the same internally defeated episode and personal good can receive endorsement " ++
          "or repudiation. The endorsement criterion reads the sufferer's reply")
        [ ``DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness.AppraisedHistory.verdict_at_review ]
      flipsUnderReadings := [] },

    -- Comparative verdicts and joint models
    { id := "K.WVA.003"
      domain := .mathematicsAndInformation
      title := "A dominated row cannot maximize with strictly positive weights"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Meta.WorldviewParetoFrontier.WorldviewEval.dominated_never_maximizes
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.AGGREGATE_UTILITARIAN_SUM"
            readingIds := ["R.PREM.ALLOC.AGGREGATE_SUM"]
            role :=
              "An additive score with unit weights is one instance when the coordinates are rational " ++
              "welfare values."
            kind := .formalPremise } ]
      formalStatement :=
        "On finitely many rational-valued criteria, suppose another row scores at least as highly " ++
        "everywhere and strictly higher somewhere. For every strictly positive weighting, the dominated " ++
        "row fails to maximize the sum."
      boundaryNote := citedBoundary
        ("With weights (1, 0) a strictly dominated row does maximize in a two-criterion example. " ++
          "Its sole strict disadvantage lies on the ignored coordinate")
        [``DDF.Meta.WorldviewParetoFrontier.Countermodels.zero_weight_allows_dominated_winner]
      flipsUnderReadings := [] },
    { id := "K.WVA.004"
      domain := .governingHinges
      title := "Exact hinges agree throughout the shared core"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Meta.CompleteDisputeDecisionCatalog.exactHinge_iff_agrees_with
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.EXACT_HINGE_VARIATION"
            readingIds := []
            role := "Defines an exact hinge relative to a fixed core and a disputed query."
            kind := .formalPremise } ]
      formalStatement :=
        "Given one exact hinge for a query, a second predicate is an exact hinge for the same query and " ++
        "core if and only if both predicates agree at every world satisfying the core."
      boundaryNote := citedBoundary
        ("After restricting the core, the original hinge stays exact precisely when both truth " ++
          "values of the query are still realized")
        [``DDF.Meta.CompleteDisputeDecisionCatalog.exactHinge_restrict_iff]
      flipsUnderReadings := [] },
    { id := "K.WVA.005"
      domain := .ontologyAndGround
      title := "The modal implication table depends on an inhabited actual creation"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Meta.ModalCollapseMasterTaxonomy.implication_iff
      dependsOn := ["K.ONT.005"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.MODAL_COLLAPSE_BARRIER"
            readingIds := ["R.PREM.ONT.CREATIVE_FREEDOM_L0", "R.PREM.ONT.GLOBAL_COLLAPSE_L4"]
            role := "Locates creative contingency and global collapse within the five-level taxonomy."
            kind := .formalPremise } ]
      formalStatement :=
        "At worlds with nonempty actual populations, global collapse implies fixed population. Global " ++
        "collapse, fixed population, and local necessity each imply necessary nonemptiness. Together with " ++
        "reflexivity these exhaust the universally valid implications among the five levels."
      boundaryNote := citedBoundary
        ("In the one-world empty-creation model, global collapse and fixed population both hold. " ++
          "Necessary nonemptiness and creative contingency both fail")
        [``DDF.Meta.ModalCollapseMasterTaxonomy.Countermodels.empty_creation_boundary]
      flipsUnderReadings := [] },
    { id := "K.WVA.006"
      domain := .ontologyAndGround
      title := "One model realizes all ten reality strata together"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.UnifiedReality.CrossLayerSpine.GrandUnifiedRealityTheorem.grand_unified_reality_jointly_consistent
      dependsOn :=
        [ "K.BIO.003"
        , "K.MAT.001"
        , "K.MAT.006"
        , "K.WVA.012"
        , "K.WVA.014"
        , "K.WVA.015"
        , "K.WVA.017"
        , "K.WVA.019"
        , "K.WVA.020"
        , "K.WVA.024" ]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.CONTINGENCY_GROUND"
            readingIds := ["R.PREM.ONT.WELLFOUNDED_GROUND"]
            role := "The ontology component includes an adequate well-founded grounding frame."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.STRENGTHENED_SAFEGUARDING"
            readingIds := ["R.PREM.SAFE.STATIC_TWELVE"]
            role :=
              "The safeguards component includes a capture-resistant charter and a protocol satisfying " ++
              "all twelve baseline conditions."
            kind := .formalPremise } ]
      formalStatement :=
        "There exists a model containing ontology, physics, life, mind, development, corruption, " ++
        "safeguards, historical evidence, comparative evaluation, and restoration together."
      boundaryNote :=
        "The conclusion gives a witness of joint consistency for the specified structures. The empirical " ++
        "forecasts in its comparative component are inputs."
      flipsUnderReadings := [] },
    { id := "K.WVA.007"
      domain := .governingHinges
      title := "One settlement set meets the shared architecture and its five hinge boundaries"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.UnifiedReality.DomainSynthesisBridges.MasterGrandSynthesisBridge.ddf_frontier_grand_unified_consistency
      dependsOn :=
        [ "K.CHR.013"
        , "K.HIS.008"
        , "K.HNG.017"
        , "K.HNG.027"
        , "K.INS.012"
        , "K.INS.013"
        , "K.MAT.001"
        , "K.MAT.004"
        , "K.MND.010"
        , "K.PER.006" ]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.BEARER_NONFUNGIBLE_FLOOR"
            readingIds := ["R.PREM.ALLOC.BEARER_FLOOR"]
            role := "Settlement is indexed by recipient in the delivery tests."
            kind := .formalPremise },
          { sourceId := "SRC.PREMX.GOV.OPTIMAL_TRANSPORT_BEARER_REDRESS"
            readingIds := ["R.PREMX.GOV.BEARER_PRESERVING_OT_DELAY"]
            role := "The transport component tests the least total delivery delay for the same recipient."
            kind := .formalPremise } ]
      formalStatement :=
        "Exactly one subset of the Boolean recipient type satisfies the shared architecture. Its " ++
        "conditions include agreement of the layer readings, allocation matching, receipt ledgers, least " ++
        "delivery delay, and all five hinge boundaries."
      boundaryNote := citedBoundary
        ("The five cases cover creator or agent, pledge ownership and delivery, horror and " ++
          "hiddenness, refusal or restoration, and conditional likelihood bounds for prehuman pain and " ++
          "lifetime nonbelief. The unique settlement set is {false} for this Boolean delivery " ++
          "construction. The five hinge boundary results hold independently of the chosen subset")
        [``DDF.UnifiedReality.DomainSynthesisBridges.MasterGrandSynthesisBridge.five_remaining_philosophical_hinges]
      flipsUnderReadings := [] },

    -- Rival accounts and their boundaries
    { id := "K.WVA.008"
      domain := .governingHinges
      title := "Axiarchic impersonalism permits local address, forgiveness, and covenant"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Rivals.AxiarchicImpersonalism.Agency.local_practices_in_impersonal_cosmos
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.H1.IMPERSONAL_AXIARCHIC_SELECTOR"
            readingIds := []
            role :=
              "Supplies the premise of an impersonal selector. The modeled agents perform their practices " ++
              "within the cosmos."
            kind := .formalPremise } ]
      formalStatement :=
        "For every size parameter there is a flourishing-maximizing impersonal cosmos in which someone " ++
        "performs each of address, forgiveness, and historical covenant. None of these acts has a " ++
        "source-level personal issuer."
      boundaryNote := citedBoundary
        ("Even the selected world and its archive together cannot decide source authorship for " ++
          "every interpretation of a given practice")
        [``DDF.Rivals.AxiarchicImpersonalism.Agency.source_attribution_not_readable]
      flipsUnderReadings := [] },
    { id := "K.WVA.009"
      domain := .ontologyAndGround
      title := "A primitive-kind prior can favor reductive physicalism"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Rivals.ReductivePhysicalism.economy_prior_advantage
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.RIVAL.REDUCTIVE_PHYSICALISM"
            readingIds := ["R.PREM.RIVAL.PHYSICALIST_CLOSURE"]
            role := "The physicalist comparator has a singleton inventory of primitive kinds."
            kind := .formalPremise } ]
      formalStatement :=
        "If a prior weight falls strictly as the number of primitive kinds increases, a singleton " ++
        "physical inventory receives greater weight than an inventory containing distinct physical and " ++
        "divine primitives."
      boundaryNote := citedBoundary
        ("The two-kind comparator is material to the result. A singleton divine inventory and a " ++
          "singleton physical inventory have the same cardinality in the explicit comparison")
        [``DDF.Rivals.ReductivePhysicalism.kind_count_comparators]
      flipsUnderReadings := [] },
    { id := "K.WVA.010"
      domain := .institutionsAndSafeguarding
      title := "Naturalistic moral realism can require independent review under pressure"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Rivals.NaturalisticMoralRealism.justice_under_pressure
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.RIVAL.NATURALISTIC_MORAL_REALISM"
            readingIds := ["R.PREM.RIVAL.SECULAR_MORAL_FLOOR"]
            role := "Supplies the model's bridge from features of a case to decisive reasons for action."
            kind := .formalPremise } ]
      formalStatement :=
        "In the realism model, an official who has the case and faces sponsor pressure must give a fair " ++
        "hearing and independent review. Every admissible response rules out a sponsor veto."
      boundaryNote := citedBoundary
        ("The same model requires equal standing and forbids inflicting abuse for every agent and " ++
          "bearer. A concrete grounding model also supplies an external basis for the fiduciary " ++
          "principle")
        [ ``DDF.Rivals.NaturalisticMoralRealism.dignity_floor,
          ``DDF.Rivals.NaturalisticMoralRealism.naturalistic_ground_for_principle ]
      flipsUnderReadings := [] },
    { id := "K.WVA.012"
      domain := .personhoodAndRedress
      title := "Kantian respect can exclude a sacrifice at any positive aggregate gain"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Rivals.KantianDeontologyAndMoralPostulates.strict_gain_still_rules_out_sacrifice
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.RIVAL.KANTIAN_POSTULATES"
            readingIds := ["R.PREM.RIVAL.KANTIAN_HIGHEST_GOOD"]
            role := "Supplies the humanity requirement against using an individual merely as a means."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.BEARER_NONFUNGIBLE_FLOOR"
            readingIds := ["R.PREM.ALLOC.BEARER_FLOOR"]
            role := "Requires provision to meet the floor for each protected person."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.AGGREGATE_UTILITARIAN_SUM"
            readingIds := ["R.PREM.ALLOC.AGGREGATE_SUM"]
            role := "Rewards a strict increase in the summed provision."
            kind := .formalPremise } ]
      formalStatement :=
        "On a finite roster of at least two with an innocent member and a safe baseline, for any positive " ++
        "depth and gain there are two acts. One respects humanity and the floor. The other puts an " ++
        "innocent member that depth below the floor as a mere means, raises the total by the chosen gain, " ++
        "and violates humanity."
      boundaryNote :=
        "The construction leaves everyone other than the designated member at least as well provided for. " ++
        "The gain and the victim's shortfall can both be specified in advance."
      flipsUnderReadings := ["R.PREM.ALLOC.AGGREGATE_SUM"] },
    { id := "K.WVA.013"
      domain := .personhoodAndRedress
      title := "Rawlsian leximin protects the minimum on a finite menu"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Rivals.RawlsianContractualismAndScanlon.leximin_maximizer_exists
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.RIVAL.RAWLSIAN_CONTRACTUALISM"
            readingIds := ["R.PREM.RIVAL.RAWLSIAN_LEXIMIN"]
            role := "Orders alternatives by their sorted primary-goods profiles."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.AGGREGATE_UTILITARIAN_SUM"
            readingIds := ["R.PREM.ALLOC.AGGREGATE_SUM"]
            role := "Ranks the same menu by total welfare and can select an allocation with a lower minimum."
            kind := .formalPremise } ]
      formalStatement :=
        "With finitely many people, at least one person, and a nonempty finite menu, there is an " ++
        "alternative that no other alternative beats in leximin order and whose worst-off provision is " ++
        "maximal."
      boundaryNote := citedBoundary
        ("Given a feasible equal-liberties scheme and a provision ledger, two forward-fair " ++
          "continuations share the same institution. One preserves every opening debt, and the other " ++
          "clears every debt by the next period. Changing the choice rule to total welfare can reduce " ++
          "the chosen minimum. On the menu {(2, 2), (1, 4)}, leximin selects the first allocation and " ++
          "total welfare selects the second")
        [``DDF.Rivals.RawlsianContractualismAndScanlon.fair_continuations_separate_redress]
      flipsUnderReadings := ["R.PREM.ALLOC.AGGREGATE_SUM"] },
    { id := "K.WVA.014"
      domain := .ontologyAndGround
      title := "Classical kalam realizes free creation by a unique sovereign"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Rivals.IslamicClassicalKalamAndTawhid.realized_free_tawhid
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.RIVAL.ISLAMIC_TAWHID_KALAM"
            readingIds := ["R.PREM.RIVAL.KALAM_FREE_TAWHID"]
            role := "Supplies the finite-past, free-creation model with a unique sovereign."
            kind := .formalPremise } ]
      formalStatement :=
        "In the example cosmos there is a first instant and exactly one being who satisfies tawhid and " ++
        "freely creates at that instant. Some proposition true at the actual world fails to be necessary " ++
        "there."
      boundaryNote := citedBoundary
        ("The general result assumes an exhaustive finite past through the present, laws of " ++
          "origination, effective independent sovereign wills, and a creative agency that can " ++
          "refrain")
        [``DDF.Rivals.IslamicClassicalKalamAndTawhid.finite_past_free_creation_tawhid]
      flipsUnderReadings := [] },
    { id := "K.WVA.015"
      domain := .ontologyAndGround
      title := "A simple intrinsic act can coexist with contingent creation"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Rivals.ClassicalThomisticSimplicity.Models.mixed_escapes_collapse
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.RIVAL.CLASSICAL_THOMISTIC_SIMPLICITY"
            readingIds := ["R.PREMX.RIVAL.THOMISTIC_PURE_ACT", "R.PREMX.RIVAL.THOMISTIC_COLLAPSE_RISK"]
            role := "Locates the dispute over whether the intrinsic act fixes its intended creature."
            kind := .formalPremise } ]
      formalStatement :=
        "In the mixed-agency example, creaturely creation escapes modal collapse. No relation on the " ++
        "intrinsic act and the creature alone recovers what is intended at every world."
      boundaryNote := citedBoundary
        ("The model satisfies divine simplicity and the creative laws. Its possible worlds include " ++
          "refraining and creating either of two particular creatures. Requiring all intended content " ++
          "to be determined by the intrinsic act excludes the mixed-agency witness")
        [ ``DDF.Rivals.ClassicalThomisticSimplicity.Models.mixed_simple,
          ``DDF.Rivals.ClassicalThomisticSimplicity.Models.mixed_creative_laws,
          ``DDF.Rivals.ClassicalThomisticSimplicity.Models.mixed_alternatives ]
      flipsUnderReadings := ["R.PREMX.RIVAL.THOMISTIC_COLLAPSE_RISK"] },
    { id := "K.WVA.016"
      domain := .ontologyAndGround
      title := "Molinist middle knowledge can change which outcome a decree secures"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Rivals.MolinismAndMiddleKnowledge.middle_knowledge_changes_what_can_be_secured
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.RIVAL.MOLINISM_MIDDLE_KNOWLEDGE"
            readingIds :=
              ["R.PREMX.RIVAL.MOLINIST_MIDDLE_KNOWLEDGE", "R.PREMX.RIVAL.MOLINIST_GROUNDING_OBJECTION"]
            role :=
              "Separates choosing with a counterfactual table from establishing what grounds that table."
            kind := .formalPremise } ]
      formalStatement :=
        "In the two assent tables, a choice of decree that depends on the table secures assent in every " ++
        "case. For every fixed decree there is a table on which it fails to secure assent."
      boundaryNote := citedBoundary
        ("There also exist middle-knowledge tables that fixed essence and the outcomes under every " ++
          "decree together cannot determine. The table-dependent strategy presupposes determinate " ++
          "pre-choice tables")
        [``DDF.Rivals.MolinismAndMiddleKnowledge.full_record_fails_to_ground]
      flipsUnderReadings := ["R.PREMX.RIVAL.MOLINIST_GROUNDING_OBJECTION"] },
    { id := "K.WVA.017"
      domain := .ontologyAndGround
      title := "Open and process theism preserves two live continuations at every date"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Rivals.OpenAndProcessTheism.open_at_every_date
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.RIVAL.OPEN_PROCESS_THEISM"
            readingIds := ["R.PREM.RIVAL.OPEN_FUTURE_PERSUASION"]
            role := "Models an appeal policy interacting with prospective choices."
            kind := .formalPremise } ]
      formalStatement :=
        "For any appeal policy, initial past, choice sequence, and date, either next Boolean outcome can " ++
        "extend the very same recorded past. The realizing sequence agrees with the original choices at " ++
        "every earlier date."
      boundaryNote := citedBoundary
        ("A purely persuasive response gives the proposer no unilateral control over either answer. " ++
          "In the responsive example the first welcome and the first refusal lead to different " ++
          "two-step histories")
        [ ``DDF.Rivals.OpenAndProcessTheism.persuasion_cannot_settle_the_answer,
          ``DDF.Rivals.OpenAndProcessTheism.responsive_interaction ]
      flipsUnderReadings := [] },
    { id := "K.WVA.018"
      domain := .sufferingAndHiddenness
      title := "A conventional non-dual account can distinguish injury from relief"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Rivals.NonDualismAndAnatta.Suffering.conventional_horror_survives
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.RIVAL.NONDUALISM_ANATTA"
            readingIds := ["R.PREM.RIVAL.NONDUAL_ONE_AWARENESS"]
            role :=
              "Distinguishes the one-point ultimate view from the conventional register of persons and " ++
              "injuries."
            kind := .formalPremise } ]
      formalStatement :=
        "There is a constant ultimate view with the modeled erasure property. At the conventional level, " ++
        "any amount of relief elsewhere leaves this victim's unit injury outstanding. A unit of relief to " ++
        "this victim clears the outstanding injury while the historical fact of suffering persists."
      boundaryNote := citedBoundary
        ("The accompanying process model has continuous, strictly increasing feeling along its " ++
          "exhibited trajectory and no bodily component present at every nonnegative time")
        [ ``DDF.Rivals.NonDualismAndAnatta.Process.flux_and_turnover,
          ``DDF.Rivals.NonDualismAndAnatta.Process.no_enduring_component ]
      flipsUnderReadings := [] },
    { id := "K.WVA.019"
      domain := .personhoodAndRedress
      title := "Theravada karmic settlement permits distinct outcomes for the injured person"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Rivals.TheravadaKarmaAndRebirth.settlement_and_personal_outcomes
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.RIVAL.THERAVADA_KARMA"
            readingIds := ["R.PREM.RIVAL.KARMA_EXACT_RIPENING"]
            role := "Assigns the painful fruit to the offender's stream at its due date."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.BEARER_NONFUNGIBLE_FLOOR"
            readingIds := ["R.PREM.ALLOC.BEARER_FLOOR"]
            role := "Tracks delivery to the injured person separately from the offender's karmic balance."
            kind := .formalPremise } ]
      formalStatement :=
        "In the injury example, the offender's painful fruit ripens in full at the due date and none " ++
        "remains pending one step later. None of this fruit falls on the victim. Each of the four " ++
        "combinations of direct payment and safe reconciliation can accompany that same settlement."
      boundaryNote := citedBoundary
        ("For any finite cohort under a ripening law, a deadline exists after which each kind of " ++
          "fruit has fully arrived and none remains pending")
        [``DDF.Rivals.TheravadaKarmaAndRebirth.RipeningLaw.eventual_settlement]
      flipsUnderReadings := [] },
    { id := "K.WVA.020"
      domain := .historyAndCanon
      title := "Learning the origin of an endorsement can erase its evidential gain"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Rivals.CognitiveDebunkingOfReligion.learning_origin_undercuts_witness
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.RIVAL.COGNITIVE_DEBUNKING"
            readingIds := ["R.PREM.RIVAL.DEBUNKING_ORIGIN_UNDERCUT"]
            role := "Treats learning the origin of an endorsement as an additional observation."
            kind := .formalPremise },
          { sourceId := "SRC.PREM.BAYES.CONDITIONAL"
            readingIds := ["R.PREM.EPIST.SHARP_BAYES"]
            role := "Prices endorsement and its origin under the same pair of laws."
            kind := .formalPremise } ]
      formalStatement :=
        "Two probability laws on four outcomes give an endorsement factor 4 and an origin event factor 1. " ++
        "The origin event entails endorsement. Learning the origin after endorsement contributes a " ++
        "conditional factor of 1/4, leaving the joint observation at factor 1."
      boundaryNote := citedBoundary
        ("In another four-outcome model the conditional factor is 1/2 and the joint factor is 2. " ++
          "The amount of undercutting depends on the joint laws")
        [``DDF.Rivals.CognitiveDebunkingOfReligion.learning_origin_partly_undercuts_witness]
      flipsUnderReadings := [] },
    { id := "K.WVA.021"
      domain := .mindLanguageAndAI
      title := "Simulation can realize suffering under a specified interpretation"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Rivals.SimulationAndComputationalism.realized_suffering_with_bridge
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.RIVAL.SIMULATIONISM"
            readingIds := ["R.PREM.RIVAL.SIMULATION_CONTINGENT_HOST"]
            role := "Provides a host implementation and a decoder for the simulated alarm."
            kind := .formalPremise },
          { sourceId := "SRC.PREMX.MIND.PHENOMENAL_VS_FUNCTIONAL"
            readingIds := ["R.PREMX.MIND.PHENOMENAL_UNDERDETERMINATION"]
            role := "Allows interpretations that agree on the neutral state and differ on the alarm."
            kind := .formalPremise } ]
      formalStatement :=
        "If a host implements the alarm machine and its interpretation agrees with the conscious-alarm " ++
        "interpretation on every decoded state, some neutral host state reaches a state with suffering " ++
        "and standing after a true input."
      boundaryNote := citedBoundary
        ("Both supplied interpretations grant standing in every state and agree on the neutral state. " ++
          "With only neutral calibration, experience at the alarm transition is undetermined between " ++
          "the two supplied interpretations")
        [``DDF.Rivals.SimulationAndComputationalism.neutral_calibration_leaves_pain_open]
      flipsUnderReadings := ["R.PREMX.MIND.PHENOMENAL_UNDERDETERMINATION"] },
    { id := "K.WVA.022"
      domain := .identityAndFinality
      title := "Conditional immortality has a model with proportionate sentences and victim repair"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Rivals.ConditionalImmortalitySteelman.inhabited_steelman
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.RIVAL.CONDITIONAL_IMMORTALITY"
            readingIds := ["R.PREMX.RIVAL.CONDITIONAL_PROPORTIONATE_CESSATION"]
            role := "Uses the terminal standard of culpable refusal in the divided population."
            kind := .formalPremise },
          { sourceId := "SRC.HIS.ARNOBIUS.ADVNAT"
            readingIds := ["R.HIS.ARNOBIUS.CONDITIONAL_CESSATION"]
            role :=
              "Records the historical conditional-cessation reading. The two-person docket supplies the " ++
              "formal witness."
            kind := .textualWitness },
          { sourceId := "SRC.PREMX.RIVAL.UNIVERSAL_RECONCILIATION"
            readingIds := ["R.PREMX.RIVAL.UNIVERSAL_PERSUASIVE_VICTORY"]
            role := "Eventual free assent for every person excludes the permanently lost member of this docket."
            kind := .formalPremise } ]
      formalStatement :=
        "The two-person model realizes the strengths of conditional immortality, including free " ++
        "alternatives, finite proportionate sentences, and victim repair. The injured person is made " ++
        "whole by time one and later lives in communion. The other person's sentence is longer and ends " ++
        "in permanent loss."
      boundaryNote := citedBoundary
        ("For a zero-desert refuser a different terminal standard allows cessation. The " ++
          "culpable-refusal standard withholds the terminal warrant in that case. Universal eventual " ++
          "free assent excludes the witness whose culpable refusal ends in permanent loss")
        [ ``DDF.Rivals.ConditionalImmortalitySteelman.zero_desert_refusal_distinguishes_terminal_standards ]
      flipsUnderReadings := ["R.PREMX.RIVAL.UNIVERSAL_PERSUASIVE_VICTORY"] },
    { id := "K.WVA.023"
      domain := .identityAndFinality
      title := "Augustinian eternal conscious punishment has an exact warrant condition"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Rivals.AugustinianReformedECT.ect_iff_desert_at_each_epoch
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.RIVAL.AUGUSTINIAN_REFORMED_ECT"
            readingIds := ["R.PREMX.RIVAL.ECT_INFINITE_DIGNITY_GRAVITY"]
            role := "Allows infinite original desert to sustain a warrant across all dates."
            kind := .formalPremise },
          { sourceId := "SRC.HIS.AUGUSTINE.DECD.21"
            readingIds := ["R.HIS.AUGUSTINE.SYMMETRIC_ENDLESS_PENALTY"]
            role :=
              "Records the historical endless-penalty reading. The formal criterion uses a timed account."
            kind := .textualWitness },
          { sourceId := "SRC.PREMX.RIVAL.CONDITIONAL_IMMORTALITY"
            readingIds := ["R.PREMX.RIVAL.CONDITIONAL_PROPORTIONATE_CESSATION"]
            role :=
              "A person whose sentence ends in permanent cessation cannot undergo conscious punishment " ++
              "at every date."
            kind := .formalPremise },
          { sourceId := "SRC.PREMX.RIVAL.UNIVERSAL_RECONCILIATION"
            readingIds := ["R.PREMX.RIVAL.UNIVERSAL_PERSUASIVE_VICTORY"]
            role := "Eventual reconciliation of every person excludes the witness with perpetual punishment."
            kind := .formalPremise } ]
      formalStatement :=
        "Under the justice and embodiment laws, a person is sustained, conscious, and punished at every " ++
        "date exactly when the account is unsatisfied, remission never occurs, and assessed desert at " ++
        "every date t exceeds t."
      boundaryNote := citedBoundary
        ("Both infinite original gravity and renewed rebellion have models with full collection, an " ++
          "uncovered person undergoing eternal punishment, and a satisfied beneficiary restored and " ++
          "free of punishment at every date. A terminal sentence ending in cessation or universal " ++
          "eventual reconciliation excludes the perpetual-punishment witness. Infinite original " ++
          "gravity alone leaves nonremission and the other warrant conditions open")
        [``DDF.Rivals.AugustinianReformedECT.both_grounds_have_models]
      flipsUnderReadings :=
        ["R.PREMX.RIVAL.CONDITIONAL_PROPORTIONATE_CESSATION", "R.PREMX.RIVAL.UNIVERSAL_PERSUASIVE_VICTORY"] },
    { id := "K.WVA.024"
      domain := .identityAndFinality
      title := "Universal reconciliation can be free under an explicit condition on refusal"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Rivals.UniversalReconciliationSteelman.universal_free_reconciliation
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.RIVAL.UNIVERSAL_RECONCILIATION"
            readingIds := ["R.PREMX.RIVAL.UNIVERSAL_PERSUASIVE_VICTORY"]
            role := "Supplies the reading on which a fully lucid will cannot withhold forever."
            kind := .formalPremise },
          { sourceId := "SRC.HIS.GREGORYNYSSA.DEANIMA"
            readingIds := ["R.HIS.GREGORYNYSSA.PRIVATION_RESTORATION"]
            role := "Provides historical context for the restorative reading."
            kind := .textualWitness },
          { sourceId := "SRC.PREM.H4.UNBOUNDED_OSCILLATION_OPEN"
            readingIds := ["R.PREM.H4.OSCILLATION"]
            role := "Allows the alternative of a life that keeps deliberating under full light."
            kind := .formalPremise },
          { sourceId := "SRC.HISX.CONSTANTINOPLE.553"
            readingIds := ["R.HISX.CONSTANTINOPLE.553.BINDING_CONDEMNATION",
           "R.HISX.CONSTANTINOPLE.553.BROADER_RECEPTION",
           "R.HISX.CONSTANTINOPLE.553.NON_ORIGENIST_HOPE"]
            role := "Records the sixth-century anti-Origenist conciliar reception and the contested boundary between condemned pre-existence Origenism and non-Origenist restorative hope."
            kind := .textualWitness },
          { sourceId := "SRC.HISX.GREGORYNAZ.OR"
            readingIds := ["R.HISX.GREGORYNAZ.OR.CORPORATE_HEALING",
           "R.HISX.GREGORYNAZ.OR.SCOPE_OF_ASSUMPTION"]
            role := "Frames the patristic debate over whether Christ's corporate assumption of human nature grounds universal healing or leaves individual personal assent distinct."
            kind := .textualWitness } ]
      formalStatement :=
        "Assume every creature pursues what appears ultimate and has unending truthful grace, restorative " ++
        "judgment, and fidelity of lucid assent. If none withholds forever in lasting lucidity and " ++
        "reception welcomes consent without coercion, each creature eventually remains in free communion."
      boundaryNote := citedBoundary
        ("In one family every life freely reconciles with no date common to all. A separate model " ++
          "has a perpetually lucid deliberator who keeps withholding, never binds future refusal, " ++
          "and fails to reconcile under any reception policy")
        [ ``DDF.Rivals.UniversalReconciliationSteelman.universal_without_uniform_deadline,
          ``DDF.Rivals.UniversalReconciliationSteelman.always_deliberating_countermodel ]
      flipsUnderReadings := ["R.PREM.H4.OSCILLATION"] }
  ]

theorem hingesAndArenaConclusions_ids_nodup :
    DDF.Sources.listNoDups (hingesAndArenaConclusions.map ConclusionEntry.id) = true := by decide

theorem hingesAndArenaConclusions_count : 48 ≤ hingesAndArenaConclusions.length := by decide

theorem hingesAndArenaConclusions_exact_counts :
    hingesAndArenaConclusions.length = 49 ∧
      hingesAndArenaConclusions.countP (fun e => e.domain == .governingHinges) = 31 := by decide

end DDF.Kernel
