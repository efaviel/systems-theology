import DDF.Kernel.ConclusionSchema
import DDF.Economics
import DDF.Epistemics
import DDF.CorruptionAndFormation

/-!
# Epistemics and economics

A reading listed under `flipsUnderReadings` changes a premise, excludes a
witness, or changes the criterion used to apply the result.
-/

namespace DDF.Kernel

def epistemicsAndEconomicsConclusions : List ConclusionEntry :=
  /- Institutions and safeguarding -/
  [ { id := "K.INS.018"
      domain := .institutionsAndSafeguarding
      title := "A pooled bid below the high reserve can leave only low quality trading"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Economics.AdverseSelectionSignalingAndTrustMarkets.Market.complete_market_unraveling
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.BAYES.CONDITIONAL"
            readingIds := ["R.PREM.EPIST.SHARP_BAYES"]
            role :=
              "The buyer's break-even bid uses the quality distribution conditional on acceptance at the offered price."
            kind := .formalPremise } ]
      formalStatement :=
        "In a two-quality market with higher buyer value for high quality, let q be the high-quality share, with 0 ≤ q < 1. Suppose the pooled value is below the high reserve, the low reserve is at most the low value, and the high reserve is strictly below the high value. The low value clears the market. Every clearing price equals it, with high supply zero and low supply one. Some price lies strictly between the high reserve and the high value."
      boundaryNote :=
        "The pooled value weights the two buyer values by q and 1 − q. A clearing bid breaks even on positive accepted volume, and every higher bid with positive volume yields buyer value at most the bid."
      flipsUnderReadings := [] }

  , { id := "K.INS.019"
      domain := .institutionsAndSafeguarding
      title := "When a costly certificate separates sellers who both want to trade"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Economics.AdverseSelectionSignalingAndTrustMarkets.Market.exists_voluntary_separation_iff
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.KELLY.SOSIS.PROSOCIALITY"
            readingIds := []
            role :=
              "The commune study examines costly public requirements as signals of commitment. Its observations leave the market's two effort rates and reservation values unspecified."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "In a two-quality market, suppose buyers value high quality more and its share lies strictly between zero and one. Let P be the high buyer value minus the low buyer value, S the high buyer value minus the high reserve, and L and H the positive unit effort costs of low and high sellers respectively. A voluntary separating standard exists exactly when the low reserve is below the low buyer value, H < L, and P/L < S/H."
      boundaryNote :=
        "Voluntary separation requires a positive standard, fair quotes for both outcomes, and strictly optimal efforts of zero for low quality and the standard for high quality. Both types must strictly prefer participating to their reserve."
      flipsUnderReadings := [] }

  , { id := "K.INS.020"
      domain := .institutionsAndSafeguarding
      title := "A harvester's payoff change exceeds the change in total payoff under shared depletion"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Economics.CommonsGovernanceAndPolycentricRules.Commons.shared_depletion_externality
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.OT.TH.GEN.2.15-25"
            readingIds := ["R.OTTH.GEN.2.15-25.GARDEN"]
            role :=
              "The garden commission pairs cultivation with keeping the resource, giving both uses a place in the comparison."
            kind := .thematicParallel }
        , { sourceId := "SRC.EMPX.ROCKSTROM.IPCC.IPBES"
            readingIds := ["R.EMPX.ROCKSTROM.BIOPHYSICAL_STEWARDSHIP_FLOOR"]
            role :=
              "The assessments trace harms from resource pressures across exposed populations. They supply an empirical setting for costs shared beyond the user."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.HISX.BENTHAM.MILL.UTIL"
            readingIds := ["R.HISX.BENTHAM.MILL.UTIL.AGGREGATE_INTEREST"]
            role :=
              "Bentham's account of community interest motivates counting the interests of everyone affected by the extra harvest."
            kind := .thematicParallel }
        , { sourceId := "SRC.OT.WP.JER.29.4-7"
            readingIds := ["R.OTWP.JER29.DIASPORA_COMMON_GOOD_SOLIDARITY"]
            role :=
              "The exiles are told that their welfare depends on the welfare of the city. This supplies a civic example of an interest shared with others."
            kind := .thematicParallel } ]
      formalStatement :=
        "In the commons model with at least two members, positive stock and positive depletion value, set every excess-harvest fine to zero. At any profile, if one member raises their action from a to b with 0 ≤ a < b ≤ 1, the change in total payoff is strictly smaller than the change in that member's payoff."
      boundaryNote :=
        "Each member bears an equal share of the depletion term. The group's payoff change is smaller even when the harvester's own change is negative."
      flipsUnderReadings := [] }

  , { id := "K.INS.021"
      domain := .institutionsAndSafeguarding
      title := "A fine above the private gain makes the quota strictly optimal"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Economics.CommonsGovernanceAndPolycentricRules.Commons.quota_dominates
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.OSTROM.POLYCENTRIC.2010"
            readingIds := ["R.EMPX.OSTROM.POLYCENTRIC_MONITORING"]
            role :=
              "Ostrom's common-pool studies supply cases of local monitoring and enforceable rules. The theorem states the fine needed in its payoff model."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.PREMX.GOV.SUBSIDIARITY_HOUSEHOLD_AUTONOMY"
            readingIds := ["R.PREMX.GOV.SUBSIDIARY_POLYCENTRIC_AUTONOMY"]
            role :=
              "The premise identifies local authority over a common resource as one setting in which members can set a quota."
            kind := .formalPremise } ]
      formalStatement :=
        "In a finite commons at positive stock, fix a member whose private marginal gain is positive and whose quota lies strictly between zero and one. If the fine per unit of excess harvest for that member exceeds this gain, choosing the quota yields strictly higher payoff than every other action in the unit interval, for every profile of the other members."
      boundaryNote :=
        "The private gain is the member's price minus their share of the depletion value. The fine applies only above the quota. Positive gain rewards increasing harvest up to it."
      flipsUnderReadings := [] }

  , { id := "K.INS.022"
      domain := .institutionsAndSafeguarding
      title := "Truthful bids implement a highest-value allocation with nonnegative surplus"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Economics.MechanismDesignAndIncentiveCompatibility.vickrey_implementation
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.GOV.ARROW_SEN_INTERPERSONAL_CHOICE"
            readingIds := []
            role :=
              "The strategyproofness premise asks whether profitable misreporting is possible under a given rule. Here the allocation and payment together determine that comparison."
            kind := .formalPremise }
        , { sourceId := "SRC.NT.EPH.4.15-25"
            readingIds := ["R.ER.EPH4.TRUTHFUL_SOLIDARITY"]
            role :=
              "The instruction to speak truth to one's neighbor supplies an ethical reason for an honest report. The auction gives a separate payoff reason for reporting one's value."
            kind := .thematicParallel } ]
      formalStatement :=
        "In a finite single-item auction with nonnegative real values and reports, fix any rule that selects a highest bidder. Under Vickrey payment, reporting one's value weakly dominates every other report against every rival profile. At every truthful profile the winner's value is at least each bidder's value, and each bidder's realized utility is nonnegative."
      boundaryNote :=
        "The winner pays the highest rival report, with zero for an empty rival set. Other bidders pay zero. Utility is the value of the allocation minus the payment, and the rule may resolve ties in any way. Bidder identities have decidable equality."
      flipsUnderReadings := [] }

  , { id := "K.INS.023"
      domain := .institutionsAndSafeguarding
      title := "A truthful first-price bid is weakly dominant exactly at value zero"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Economics.MechanismDesignAndIncentiveCompatibility.firstPrice_truthful_dominant_iff
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMP.GOODHART.1975"
            readingIds := ["R.EMP.GOODHART.PROXY_COLLAPSE"]
            role :=
              "Goodhart examines the effect of tying an incentive to a measured quantity. The bid here serves as a report of value and sets the winner's payment."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "In a finite single-item auction with decidable equality of bidders, nonnegative real values and bids, and any highest-bid rule, a bidder's truthful report under first-price payment is weakly dominant exactly when that bidder's value is zero."
      boundaryNote :=
        "The winner pays their report and other bidders pay zero. At a positive value, an intermediate bid above zero wins against zero rival bids and yields strictly more surplus than bidding the full value."
      flipsUnderReadings := [] }

  , { id := "K.INS.024"
      domain := .institutionsAndSafeguarding
      title := "A common monetary standard preserves the goods bought by any face amount"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Economics.MonetaryStabilityInflationAndCantillonEffects.Economy.honest_weights_invariance
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.OT.TH.LEV.19.33-36"
            readingIds := ["R.OTTH.LEV.19.33-36.HOLINESS"]
            role :=
              "The requirement of just weights and measures gives the historical meaning of keeping a stated unit consistent across exchanges."
            kind := .thematicParallel } ]
      formalStatement :=
        "Take two ledgers on the same finite account set over a field equipped with a linear order, each with nonnegative balances, positive supply and positive goods. If in each ledger goods equal supply times the same weight, the old goods per monetary unit minus the new is zero. Every face amount divided by the new price level equals that amount divided by the old price level."
      boundaryNote :=
        "The price level is supply divided by goods. The fixed standard specifies goods per monetary unit across ledgers and allows individual balances to change."
      flipsUnderReadings := [] }

  , { id := "K.INS.025"
      domain := .institutionsAndSafeguarding
      title := "Who gains purchasing power from a monetary issue"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Economics.MonetaryStabilityInflationAndCantillonEffects.Economy.gain_iff
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.HISX.RAWLS.TOJ"
            readingIds := ["R.HISX.RAWLS.TOJ.LEAST_ADVANTAGED"]
            role :=
              "Rawls asks how an arrangement affects the least advantaged. The account-level test can identify gains once the relevant accounts have been specified."
            kind := .thematicParallel }
        , { sourceId := "SRC.EMP.INEQUALITY.RAWLS.CAPABILITY"
            readingIds := []
            role :=
              "The capability and poverty measures motivate examining distribution beneath an aggregate. Here the account outcome is the quantity of one good its balance buys."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.OT.TH.1SAM.8.6-18"
            readingIds := ["R.OTTH.1SAM.8.6-18.LIMIT"]
            role :=
              "Samuel identifies the households from which property is taken and the officials who receive it. His account motivates tracing the incidence of a transfer to particular people."
            kind := .thematicParallel } ]
      formalStatement :=
        "On a finite ledger over a linearly ordered field, let balances be nonnegative, initial supply and goods positive, and credits nonnegative with positive total. With goods fixed, an account gains purchasing power after the issue exactly when total credit times its initial balance is less than initial supply times its own credit."
      boundaryNote :=
        "Since both totals are positive, the test compares the account's share of new credit with its share of old money. It also applies when the initial balance is zero."
      flipsUnderReadings := [] }

  , { id := "K.INS.026"
      domain := .institutionsAndSafeguarding
      title := "The cheapest high-effort contract can leave the agent indifferent"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Economics.PrincipalAgentMoralHazardAndMonitoring.Signal.exact_minimum_bonus_and_rent
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.NT.PAUL.1COR.4.1-5"
            readingIds := ["R.PAUL.1COR.4.1-5.STEWARD_FIDELITY"]
            role :=
              "The passage distinguishes a steward's fidelity from what observers can learn about motives. The contract pays on observable success while effort is hidden."
            kind := .thematicParallel }
        , { sourceId := "SRC.OT.TH.DEUT.24.14-22"
            readingIds := ["R.OTTH.DEUT.24.14-22.PROVISION"]
            role :=
              "The wage provision protects a worker dependent on payment. The contract's narrower protection is a nonnegative wage in each outcome."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.SYN.MATT.25.14-30"
            readingIds := ["R.SYN.MATT.25.14-30.TRUST"]
            role :=
              "The servants account for property entrusted to them in different amounts. The parable gives a case where judging a steward by an observed return requires attention to the assignment."
            kind := .thematicParallel } ]
      formalStatement :=
        "Let low and high effort have success probabilities l and h with 0 ≤ l < h ≤ 1, and let high effort cost c > 0. Paying zero on failure and c/(h − l) on success gives nonnegative wages and a wage spread of c/(h − l). High effort is a best response. Both efforts yield (l × c)/(h − l), the least high-effort utility among all nonnegative wage pairs that make high effort a best response."
      boundaryNote :=
        "The agent receives expected wages minus effort cost, with zero cost for low effort. At the minimum the two efforts tie, so an agent maximizing utility may choose either."
      flipsUnderReadings := [] }

  , { id := "K.INS.027"
      domain := .institutionsAndSafeguarding
      title := "An audit lowers minimum rent under every closure exactly when a route is protected"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Economics.PrincipalAgentMoralHazardAndMonitoring.robust_saving_iff_protected_route
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.GOV.INDEPENDENT_REVIEW_ROBUSTNESS"
            readingIds := ["R.PREMX.GOV.GATE_IMMUNE_INDEPENDENT_ROUTE"]
            role :=
              "The premise identifies a route beyond every discretionary gate as the means of preserving independent review."
            kind := .formalPremise }
        , { sourceId := "SRC.EMP.WHISTLEBLOWING.DYCK"
            readingIds := []
            role :=
              "The fraud-detection evidence identifies reporting channels outside management. It gives an institutional setting for asking which channels management can block."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.NT.SYN.LUKE.18.1-8"
            readingIds := ["R.SYN.LUKE.18.1-8.PERSISTENCE"]
            role :=
              "The widow must return to the same judge for a hearing. Her predicament illustrates dependence on a decision maker who controls the available route."
            kind := .thematicParallel } ]
      formalStatement :=
        "Take an informative output signal and an informative audit signal, each with low-effort success probability strictly below its high-effort probability. Assume positive effort cost and positive probability of output success at low effort. For any system of review routes, the available signal strictly lowers minimum rent relative to output alone for every set of closed gates exactly when an eligible route has empty gate exposure."
      boundaryNote :=
        "The signals have probabilities in the unit interval. When a route is available the contract can use joint confirmation, modeled as conditionally independent successes given effort. With no available route it uses output alone."
      flipsUnderReadings := [] }

  , { id := "K.INS.028"
      domain := .institutionsAndSafeguarding
      title := "A tighter filing screen can exclude the eligible person with the highest time cost"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Economics.PublicGoodsSubsidiesAndTakeUpFriction.FilingProfile.targeted_screen_countermodel
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMP.SNAP.FINKELSTEIN.2019"
            readingIds :=
              ["R.EMP.SNAP.AGGREGATE_ENROLLMENT",
               "R.EMP.SNAP.BEARER_TARGETED_NEED"]
            role :=
              "The take-up experiment distinguishes the number enrolled from the identity of eligible people who enroll. The roster records exclusions and ineligible filings separately."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.GILESCORTI.URBAN.HEALTH.2016"
            readingIds := []
            role :=
              "The accessibility analysis asks who can reach a service when travel burdens differ. Unit time costs give the filing example a comparable individual burden."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.NT.JA.ACTS.6.1-7"
            readingIds := ["R.JA.ACTS6.MINORITY_EMPOWERMENT_SAFEGUARDING"]
            role :=
              "The complaint over widows passed over in daily provision identifies the recipients missed by a distribution system."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.PAUL.1COR.11.17-34"
            readingIds := ["R.PAUL.1COR.11.17-34.TABLE_EQUITY"]
            role :=
              "At the common meal some participants go hungry. This gives a concrete example of exclusion that counting the people assembled would miss."
            kind := .thematicParallel } ]
      formalStatement :=
        "In the three-person roster, filing frictions zero and one yield the same empty set of eligible nonfilers. At friction two that set is exactly {0}. The ineligible filers are exactly {2} at friction one and form the empty set at friction two. Every other person's unit time cost is strictly below person 0's."
      boundaryNote :=
        "Persons 0 and 1 are eligible. Filing values in roster order are 4, 4 and 3, and unit time costs are 3, 1 and 2. A person files when the value covers the friction multiplied by their time cost."
      flipsUnderReadings := [] }

  , { id := "K.INS.029"
      domain := .institutionsAndSafeguarding
      title := "Accurate household reports can unanimously deny an entitled individual"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Economics.PublicGoodsSubsidiesAndTakeUpFriction.HouseholdRegister.corroborated_wrongful_denial
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.OT.WP.PROV.31.8-9"
            readingIds := ["R.OTWP.PROV31.PUBLIC_ADVOCACY_FOR_VOICELESS"]
            role :=
              "The charge to adjudicate for people unable to speak for themselves directs attention to the individual excluded by a rule."
            kind := .thematicParallel }
        , { sourceId := "SRC.OT.TH.DEUT.10.17-19"
            readingIds := ["R.OTTH.DEUT.10.17-19.IMITATION"]
            role :=
              "Impartial justice for the widow, orphan and resident foreigner supplies a reason to ask whose resources the decision actually measured."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.JAS.2.1-13"
            readingIds := ["R.ER.JAS2.ANTI_PLUTOCRATIC_EQUALITY"]
            role :=
              "The prohibition on judging people by visible wealth gives a further case in which the criterion used to judge a person matters."
            kind := .thematicParallel }
        , { sourceId := "SRC.OT.PS.82.1-8"
            readingIds := ["R.OT.PS.82.1-8.RESCUE"]
            role :=
              "The commands to give justice to the weak and deliver the needy place responsibility for the individual outcome on the adjudicator."
            kind := .thematicParallel } ]
      formalStatement :=
        "In a finite population with natural-number incomes and decidable equality for people and households, suppose there is at least one operative record or rule and every operative source reports the correct total for every household. If a person's income is at most a natural-number limit and the other residents' combined income exceeds the limit minus that person's income, the person is entitled and the household-income test reliably returns false."
      boundaryNote :=
        "Entitlement tests personal income. Reliable denial means that an operative source yields denial and every operative source agrees on replay. Their agreement concerns the household total."
      flipsUnderReadings := [] }

  , { id := "K.INS.030"
      domain := .institutionsAndSafeguarding
      title := "Omitting even one possible exhibit rules out universal file recovery"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.CorruptionAndFormation.InstitutionalSinAndStructuralCapture.oral_summary_loses_identifiability
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.NT.JA.ACTS.17.11"
            readingIds := ["R.JA.ACTS17.BEREAN_EVIDENTIARY_SCRUTINY"]
            role :=
              "The Bereans examine the underlying texts when assessing a report. This identifies the access to original material that filtering can defeat."
            kind := .thematicParallel }
        , { sourceId := "SRC.OT.TH.EXOD.23.1-9"
            readingIds := ["R.OTTH.EXOD.23.1-9.EVIDENCE"]
            role :=
              "The rules for reports and testimony in court give a judicial setting for preserving what a reviewer can check."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.JA.ACTS.4.19-20"
            readingIds := ["R.JA.ACTS4.UNSILENCEABLE_CONSCIENCE_WITNESS"]
            role :=
              "The witnesses insist on reporting what they saw and heard despite an order to stop. The case illustrates why control of the reporting channel matters."
            kind := .thematicParallel } ]
      formalStatement :=
        "Fix any nonempty finite set of exhibit numbers that an implicated office can omit. No function from delivered finite sets of numbers to finite sets recovers every primary file after that office removes the omitted numbers."
      boundaryNote :=
        "The empty primary file and a singleton containing an omitted number produce the same empty delivery. The obstruction holds even when the recovery rule is chosen for this fixed omission set."
      flipsUnderReadings := [] }

  , { id := "K.INS.031"
      domain := .institutionsAndSafeguarding
      title := "Four charter provisions characterize protection against capture in the intake model"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.CorruptionAndFormation.InstitutionalSinAndStructuralCapture.breaksCapture_iff_four_safeguards
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMP.SAFEGUARDING.IICSA"
            readingIds :=
              ["R.EMP.IICSA.EXTERNAL_MANDATORY_REPORTING",
               "R.EMP.IICSA.INTERNAL_REFORM_INSUFFICIENT"]
            role :=
              "The inquiry documents failures of internal handling and addresses external reporting. These bear on who may control a referral."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.NT.JA.ACTS.20.17-35"
            readingIds := ["R.JA.ACTS20.ANTI_PREDATION_SAFEGUARDING"]
            role :=
              "The warning that predation can arise among overseers identifies the conflict of interest addressed by independent control."
            kind := .textualWitness }
        , { sourceId := "SRC.OT.TH.DEUT.17.14-20"
            readingIds := ["R.OTTH.DEUT.17.14-20.LIMIT"]
            role :=
              "Written limits on the ruler supply a precedent for subjecting officeholders themselves to enforceable constraints."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.PAUL.1TIM.3.1-13"
            readingIds := ["R.PAUL.1TIM.3.1-13.ONGOING_FITNESS"]
            role :=
              "The reading on continuing fitness treats conduct and accountability as conditions of holding office."
            kind := .textualWitness } ]
      formalStatement :=
        "Fix a charter. Consider every notice, office move and optimal reporter response with positive effort cost, credit above that cost and nonnegative reprisal loss. The entire primary file is processed and civil notification is sent exactly when due in all such cases if and only if the charter requires zero extra corroborators, provides direct document access, gives independent control of both funds and authority, and mandates referral."
      boundaryNote :=
        "The guarantee ranges over all moves allowed to the implicated office, including withholding documents, freezing funds and staying action. The response condition includes ties between filing and withholding."
      flipsUnderReadings := [] }

  /- Personhood and redress -/
  , { id := "K.PER.015"
      domain := .personhoodAndRedress
      title := "Debt grows without bound when initial interest exceeds payment capacity"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Economics.DebtUsuryAndJubileeResetDynamics.debt_trap_escape_impossibility
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.OT.TH.LEV.25.8-55"
            readingIds := ["R.OTTH.LEV.25.8-55.RESTORATION"]
            role :=
              "Jubilee restores family holdings and limits Israelite debt service. It supplies a historical form of release outside the uninterrupted debt path."
            kind := .thematicParallel }
        , { sourceId := "SRC.OT.TH.NEH.5.1-13"
            readingIds := ["R.OTTH.NEH.5.1-13.RESTITUTION"]
            role :=
              "The outcry over pledged property and children in debt service leads to a public demand for restitution. It identifies concrete losses borne by indebted households."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.LUKE.4.18-19"
            readingIds := ["R.GA.LUKE4.18.MATERIAL_LIBERATION"]
            role :=
              "The material-liberation reading identifies release of the oppressed as a substantive change in their condition."
            kind := .thematicParallel }
        , { sourceId := "SRC.HISX.11QMELCH"
            readingIds := []
            role :=
              "The Qumran text reuses jubilee language for a year of favor and judgment. It documents a reception of release language distinct from the loan's ordinary payment schedule."
            kind := .thematicParallel } ]
      formalStatement :=
        "Fix a positive interest rate and a payment schedule whose payments are all between zero and a fixed capacity, inclusive. If capacity is strictly below the interest on the initial debt, the debt stays positive and its interest exceeds capacity at every date. The debt is strictly increasing and tends to positive infinity."
      boundaryNote :=
        "Each period adds interest at the fixed rate before subtracting that period's payment. A release that cancels principal changes this recurrence."
      flipsUnderReadings := [] }

  , { id := "K.PER.016"
      domain := .personhoodAndRedress
      title := "The exact debt threshold for finite payoff with a surplus every period"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Economics.DebtUsuryAndJubileeResetDynamics.finite_payoff_iff
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.OT.TH.DEUT.15.1-11"
            readingIds := ["R.OTTH.DEUT.15.1-11.RELEASE"]
            role :=
              "The release rule and the instruction to keep lending as release approaches distinguish creditor relief from a debtor's ability to pay out of ordinary capacity."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.PAUL.PHLM.8-21"
            readingIds := ["R.PAUL.PHLM.8-21.KINSHIP_WITHIN_STATUS"]
            role :=
              "The offer to put another person's debt on the writer's account gives a concrete way to change who must supply repayment."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.SYN.LUKE.6.27-38"
            readingIds := ["R.SYN.LUKE.6.27-38.ENEMIES"]
            role :=
              "Lending beyond the expectation of reciprocity raises a distinct question about what a creditor may demand when a borrower cannot repay."
            kind := .thematicParallel } ]
      formalStatement :=
        "For positive principal and positive interest rate r, a schedule of nonnegative payments bounded by capacity can keep debt nonnegative, leave strictly positive unused capacity at every date, and have both debt and payments permanently zero from some finite date exactly when principal is strictly less than capacity divided by r."
      boundaryNote :=
        "The unused capacity is capacity minus that period's payment. Equality at the threshold fails the test, which includes the requirement of surplus even in the payoff period."
      flipsUnderReadings := [] }

  , { id := "K.PER.017"
      domain := .personhoodAndRedress
      title := "A progressive transfer preserves total income and reduces variance"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Economics.InequalityGiniAtkinsonAndPovertyFloors.pigouDalton
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.NT.PAUL.2COR.8.1-15"
            readingIds := ["R.PAUL.2COR.8.1-15.RECIPROCAL_PROVISION"]
            role :=
              "The collection directs a present surplus toward another community's need. It provides a material instance of the direction of transfer."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.SYN.MATT.19.16-30"
            readingIds := ["R.SYN.MATT.19.16-30.WEALTH"]
            role :=
              "The instruction to give the proceeds of possessions to the poor identifies the giver and intended recipients of a transfer."
            kind := .thematicParallel }
        , { sourceId := "SRC.HISX.RAWLS.TOJ"
            readingIds := ["R.HISX.RAWLS.TOJ.LEAST_ADVANTAGED"]
            role :=
              "The difference principle asks how the least advantaged fare under an inequality. The variance calculation here tracks one transfer between named people."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.JA.ACTS.2.42-47"
            readingIds := ["R.JA.ACTS2.VOLUNTARY_MUTUAL_CARE"]
            role :=
              "The account describes sales and distributions in response to need. It identifies transfers whose effects could be assessed if the original incomes and amounts were known."
            kind := .thematicParallel } ]
      formalStatement :=
        "In a finite population with real incomes, transfer a positive amount from a higher income to a lower one, strictly less than half their initial gap. Total income is unchanged, the lower income remains strictly below the higher one, and both the sum of squared deviations from the respective population means and the population variance strictly decrease."
      boundaryNote :=
        "Household identities have decidable equality. Only the two named incomes change. The half-gap bound preserves their order relative to one another, and variance divides the squared-deviation sum by population size."
      flipsUnderReadings := [] }

  , { id := "K.PER.018"
      domain := .personhoodAndRedress
      title := "The least budget for protecting each household's floor equals the sum of shortfalls"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Economics.InequalityGiniAtkinsonAndPovertyFloors.floor_protection_budget_iff
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.FAO.WORLDBANK.POVERTY.2024"
            readingIds := []
            role :=
              "The poverty and food-security assessments supply examples of operational thresholds for material deprivation."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.DIAMOND.RENTCONTROL.2019"
            readingIds := ["R.EMPX.DIAMOND.INCUMBENT_VERSUS_SUPPLY_TRADEOFF"]
            role :=
              "The rent-control study distinguishes protected tenants from those facing reduced supply. Such differences motivate household-specific losses when costing compensation."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.NT.JA.ACTS.4.32-35"
            readingIds := ["R.JA.ACTS4.VOLUNTARY_STEWARDSHIP"]
            role :=
              "Distribution from pooled proceeds according to each person's need illustrates the recipient-specific target of the budget."
            kind := .thematicParallel }
        , { sourceId := "SRC.HISX.CHRYSOSTOM.HOM"
            readingIds := ["R.HISX.CHRYSOSTOM.HOM.NEIGHBOR_IN_NEED"]
            role :=
              "Chrysostom asks whether a person lacking clothing actually receives material care. This is the kind of individual shortfall a floor records."
            kind := .thematicParallel }
        , { sourceId := "SRC.PREM.BEARER_NONFUNGIBLE_FLOOR"
            readingIds := ["R.PREM.ALLOC.BEARER_FLOOR"]
            role :=
              "The premise requires each designated person to meet the floor. A surplus at another household cannot cover the deficit in this test."
            kind := .formalPremise } ]
      formalStatement :=
        "Fix a finite set of households, with a real floor, income and loss for each, and a real budget. There exist payments nonnegative on the set that bring each income after loss up to at least its own floor and sum there to at most the budget exactly when the sum of the positive parts of the individual shortfalls after loss is at most the budget."
      boundaryNote :=
        "Paying each household exactly the positive part of its floor minus its income after loss attains the bound. The constraints on payments and their total apply to the specified set."
      flipsUnderReadings := [] }

  , { id := "K.PER.019"
      domain := .personhoodAndRedress
      title := "Attributing refusal requires an exit that the person could take"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.CorruptionAndFormation.AddictionCompulsionAndAgencyErosion.culpable_refusal_iff
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.NT.PAUL.ROM.7.14-8.4"
            readingIds := ["R.PAUL.ROM.7.14-8.4.CAPTIVE_SPEAKER"]
            role :=
              "The captive speaker recognizes the good while describing an inability to carry it out. This distinguishes recognition from effective control."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.PAUL.1COR.6.12-20"
            readingIds := ["R.PAUL.1COR.6.12-20.LIBERTY_AND_MASTERY"]
            role :=
              "The warning against being mastered gives a reason to test whether an apparently available choice can be exercised."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.LUKE.12.47-48"
            readingIds := ["R.GA.LUKE12.48.GRADED_ACCOUNTABILITY"]
            role :=
              "The reading on graded accountability ties responsibility to what was known and entrusted, two facts that bare refusal cannot establish."
            kind := .textualWitness }
        , { sourceId := "SRC.HISX.1QS"
            readingIds := ["R.HISX.1QS.DIVIDED_HEART"]
            role :=
              "The two spirits contending within one heart give a historical account of divided agency. The model tests a particular alternative available to that agent."
            kind := .textualWitness }
        , { sourceId := "SRC.OT.TH.DEUT.30.11-20"
            readingIds := ["R.OTTH.DEUT.30.11-20.ALTERNATIVES"]
            role :=
              "The alternative-possibilities reading treats the summons to choose as addressing a genuinely available response. The formal history tests availability for the particular exit plan."
            kind := .textualWitness } ]
      formalStatement :=
        "For any action history, assignment of an exit plan to each event, and dynamics with positive gain and relief, fix an initial state with nonnegative craving and reserve. The refusal-adjusted history attributes culpability to a person for an event exactly when the original history attributes culpability to that person for that event and the assigned plan is a feasible unaided alternative from the initial state."
      boundaryNote :=
        "An exit plan specifies a number of further indulgences followed by resistance with a nonnegative delay burden. The adjusted history sets effective control to zero when that sequence is infeasible. Original culpability requires authorship, a wrongful act, understanding and positive effective control."
      flipsUnderReadings := [] }

  , { id := "K.PER.020"
      domain := .personhoodAndRedress
      title := "Personal culpability belongs to the actor of an understood, voluntary wrong"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.CorruptionAndFormation.GenerationalTraumaAndTransmission.Conduct.culpableFor_iff
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.OT.EZEK.18.4-20"
            readingIds := ["R.OT.EZEK.18.4-20.ACTOR_ACCOUNTABILITY"]
            role :=
              "The contrast between a father and son who act differently grounds an attribution to the person who acts."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.JA.JOHN.9.1-7"
            readingIds := ["R.JA.JOHN9.ANTI_RETRIBUTION_RESTORATIVE"]
            role :=
              "The response to the disciples rejects both proposed attributions of fault for this man's blindness. It illustrates the limits of inferring authorship from suffering."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.SYN.LUKE.13.1-5"
            readingIds := ["R.SYN.LUKE.13.1-5.VICTIMS"]
            role := "The question about those killed rejects severity of suffering as a ranking of personal guilt."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.PAUL.ROM.2.6-11"
            readingIds := ["R.PAUL.ROM.2.6-11.IMPARTIAL_REPAYMENT"]
            role := "Repayment according to each person's deeds supplies an individual referent for accountability."
            kind := .textualWitness }
        , { sourceId := "SRC.HISX.EPICTETUS.ENCHIR"
            readingIds := ["R.HISX.EPICTETUS.ENCHIR.RESPONSIBLE_JUDGMENT"]
            role :=
              "Epictetus distinguishes what depends on the agent from events beyond the agent's power. That distinction bears on the control condition for personal responsibility."
            kind := .textualWitness } ]
      formalStatement :=
        "In the conduct history, a generation index is culpable for an event exactly when it names that event's actor, the act was wrongful and understood, participation was voluntary, and control was strictly positive."
      boundaryNote :=
        "The conduct record assigns each event an actor and positive gravity. Its history sets effective control to zero when participation is involuntary. The test uses facts about that event."
      flipsUnderReadings := [] }

  , { id := "K.PER.021"
      domain := .personhoodAndRedress
      title := "More care at one visit raises the dose if no visit receives less"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.CorruptionAndFormation.HumanDevelopmentalStages.dose_lt_of_care_advantage
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.WHO.YOGMAN.NURTURING.PLAY"
            readingIds := ["R.EMPX.YOGMAN.UNSCRIPTED_PLAY_BUFFER"]
            role :=
              "The nurturing-care framework and pediatric play guidance identify responsive encounters that a care history might record."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.CDC.YRBS.PARENTS.2023"
            readingIds := []
            role :=
              "The surveillance and parent advisory identify family connectedness and caregiving stress as conditions relevant to opportunities for care."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.NT.SYN.MARK.10.13-16"
            readingIds := ["R.SYN.MARK.10.13-16.WELCOME"]
            role :=
              "Receiving children gives a concrete example of allowing a caring encounter that others would have prevented."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.EPH.5.21-6.9"
            readingIds := ["R.ER.EPH5.RECIPROCAL_SUBVERSION"]
            role :=
              "The injunction against provoking children specifies a responsibility of the adult providing care."
            kind := .thematicParallel } ]
      formalStatement :=
        "Take two nonnegative care histories and a sensitivity schedule with a positive cutoff and positive early and late weights, the early weight larger. If the second history supplies at least as much care at every encounter before t and strictly more at some encounter before t, its weighted cumulative dose at t is strictly larger."
      boundaryNote :=
        "The sum uses encounters strictly before t. Positivity turns the advantage at one encounter into a strict difference in dose. The computed quantity is an input to the developmental model."
      flipsUnderReadings := [] }

  , { id := "K.PER.022"
      domain := .personhoodAndRedress
      title := "An effective diversion presupposes working capacities and leaves a definite shortfall"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.CorruptionAndFormation.PrivationAndCorruptionMechanics.corruption_presupposes_good_order
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.HISX.MAXIMUS.AMBIGUA"
            readingIds := ["R.HISX.MAXIMUS.AMBIGUA.VOLUNTARY_MISUSE"]
            role :=
              "Maximus describes a unifying power that can be exercised toward division. This supplies an example of misuse that presupposes a power to exercise."
            kind := .textualWitness }
        , { sourceId := "SRC.OT.TH.GEN.1.31"
            readingIds := []
            role :=
              "The evaluation of the whole creation as good supplies a textual point of comparison for goodness of an order as a whole."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.PAUL.ROM.6.1-14"
            readingIds := ["R.PAUL.ROM.6.1-14.EMBODIED_ALLEGIANCE"]
            role :=
              "The appeal concerning bodily members describes the same faculties being put to different uses. The diversion likewise retains the underlying capacities."
            kind := .textualWitness } ]
      formalStatement :=
        "In a system with decidable equality of positions and nonnegative services bounded by their capacities, suppose a diversion changes the system. There is exactly one fully functioning system with the resulting capacities. The target had positive service before the diversion and falls short of what is due afterward. Every member of the required support had positive service before and retains positive capacity afterward, and at least one such supporting capacity exists."
      boundaryNote :=
        "Full functioning means service equals capacity at every position. The diversion preserves capacities, changes service at its target, and has a nonempty finite support. The fully functioning system is a reference fixed by those capacities."
      flipsUnderReadings := [] }

  , { id := "K.PER.023"
      domain := .personhoodAndRedress
      title := "Repair confined to selected dimensions succeeds exactly when it covers every positive shortfall"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.CorruptionAndFormation.SinAsRelationalAndEpistemicRupture.supported_repair_iff
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.OT.WP.PS.51.1-17"
            readingIds := ["R.OTWP.PS51.INWARD_RECREATION_OVER_RITUAL"]
            role :=
              "The request for a clean heart identifies an inward dimension of repair that an outward act can leave untouched."
            kind := .textualWitness }
        , { sourceId := "SRC.OT.AMOS.5.21-24"
            readingIds := ["R.OT.AMOS.5.21-24.PUBLIC_JUSTICE"]
            role :=
              "The demand for public justice identifies a social wrong that the performance of worship can leave in place."
            kind := .textualWitness }
        , { sourceId := "SRC.OT.WP.HOS.6.6"
            readingIds := ["R.OTWP.HOS6.COVENANT_LOYALTY_OVER_RITUAL"]
            role :=
              "The priority given to covenant loyalty and knowledge of God identifies relational obligations left open by ritual performance."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.PAUL.GAL.6.1-10"
            readingIds := ["R.PAUL.GAL.6.1-10.CARE_AND_RESPONSIBILITY"]
            role :=
              "Gentle restoration, bearing one another's burdens and attending to one's own conduct identify distinct tasks of repair."
            kind := .textualWitness } ]
      formalStatement :=
        "For any real shortfall profile on source trust, inner integrity, interpersonal fidelity and stewardship, and any selected set of these dimensions, there exists an effort profile zero outside the set that makes every residual zero exactly when every omitted shortfall is already nonpositive."
      boundaryNote :=
        "At each dimension the residual is the positive part of its shortfall minus effort there. The model permits real effort with no budget constraint. Matching the shortfall on the selected dimensions and assigning zero elsewhere gives a witness."
      flipsUnderReadings := [] }

  , { id := "K.PER.024"
      domain := .personhoodAndRedress
      title := "Safe reconciliation requires a witnessed change in conduct"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.CorruptionAndFormation.RedemptionHealingAndConsummation.reconciliation_requires_witnessed_change
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.NT.SYN.MATT.7.15-23"
            readingIds := ["R.SYN.MATT.7.15-23.FRUIT"]
            role :=
              "The instruction to examine fruits makes conduct relevant to evaluating a profession of authority."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.SYN.LUKE.19.1-10"
            readingIds :=
              ["R.SYN.LUKE.19.1-10.PLEDGE",
               "R.SYN.LUKE.19.1-10.PRACTICE"]
            role :=
              "The readings distinguish a pledge of restitution from an account of an existing practice. That distinction matters when dating evidence of changed conduct."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.CR.JAS.2.14-26"
            readingIds := ["R.CR.JAS2.DEMONSTRATIVE_FAITH_COMPLEMENT"]
            role :=
              "The evidential reading treats enacted works as evidence for a profession. Comparable observations of conduct supply such evidence in the model."
            kind := .textualWitness }
        , { sourceId := "SRC.HISX.ARISTOTLE.EN"
            readingIds := ["R.HISX.ARISTOTLE.EN.VIRTUOUS_ACTIVITY"]
            role :=
              "Aristotle locates virtue in its exercise over a life, giving a reason to attend to what a person does across occasions."
            kind := .textualWitness }
        , { sourceId := "SRC.EMPX.NGUYENFENG.SAMHSA.TIC.2025"
            readingIds := ["R.EMPX.NGUYENFENG.TIC_EVIDENCE_HUMILITY"]
            role :=
              "The evidence review distinguishes adopting a description of care from demonstrating outcomes. Here the outcome observed is breaches at equal exposure."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.KELLY.SOSIS.PROSOCIALITY"
            readingIds := ["R.EMPX.KELLY.SELF_REPORT_BEHAVIOR_GAP"]
            role :=
              "The meta-analysis distinguishes self-reported prosociality from observed conduct. This distinction matters when choosing evidence of changed behavior."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "For every state of a modeled crisis, safe reconciliation of its response implies witnessed change in its formation history. There are baseline, signing and later records, with baseline at or before signing and signing strictly before the later record. The signing record contains an accepted answer. For the same wrong and the same witness other than the offender, the later record counts fewer breaches over the same number of opportunities."
      boundaryNote :=
        "Acceptance requires the offender's dated answer at its own ledger position, a verdict truthfully condemning the wrong, disclosure of that material wrong, and free terms. Witnessed change is one necessary condition for safe reconciliation."
      flipsUnderReadings := [] }

  /- Mathematics and information -/
  , { id := "K.MAT.013"
      domain := .mathematicsAndInformation
      title := "A negative association can accompany a positive causal effect even with overlap"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Epistemics.CausalExplanationVsCorrelationAndPrediction.negative_covariance_positive_effect
      dependsOn := ["K.MAT.001"]
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.HOWDENCHAPMAN.HOUSING.2007"
            readingIds := ["R.EMPX.HOWDENCHAPMAN.MATERIAL_HOUSING_CAUSAL"]
            role :=
              "Random assignment of home insulation supplies an empirical example of estimating what changes under an intervention."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.HOLTLUNSTAD.WANG.ISOLATION"
            readingIds := ["R.EMPX.ISOLATION.EMBODIED_COMMUNION_MORTALITY"]
            role :=
              "The prospective cohorts relate social isolation to later health outcomes. They illustrate the observational question distinguished here from intervention risk."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.NOETEL.LABORDE.CLINICAL"
            readingIds := ["R.EMPX.NOETEL.LOW_BIAS_EVIDENCE_DISCIPLINE"]
            role :=
              "The exercise review records the risk of bias in trials estimating intervention effects. This supplies a concrete reason to inspect the evidence behind a causal comparison."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "In the Boolean Simpson model, treatment and outcome have covariance −1/32, which is negative. Setting treatment to true gives a strictly higher outcome risk than setting it to false, with a risk difference of 1/4. Both treatments occur in every baseline stratum of positive mass."
      boundaryNote :=
        "Covariance uses the observed joint distribution. The risk difference compares interventions that replace the treatment equation and retain the exogenous distribution. The two fractions describe this model."
      flipsUnderReadings := [] }

  , { id := "K.MAT.014"
      domain := .mathematicsAndInformation
      title := "A perfect observational predictor can be wrong after intervention on every case"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Epistemics.CausalExplanationVsCorrelationAndPrediction.perfect_prediction_zero_interventional_accuracy
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.GEIRHOS.SCHAEFFER.SHORTCUT"
            readingIds := ["R.EMPX.GEIRHOS.BENCHMARK_SHORTCUT_HAZARD"]
            role :=
              "The shortcut-learning studies examine predictors that exploit features reliable in one setting and unreliable in another."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.VOSOUGHI.GUESS.MISINFO"
            readingIds := ["R.EMPX.VOSOUGHI.AMPLIFICATION_BELIEF_SEPARATION"]
            role :=
              "Observational reshare cascades and interventions on resharing distinguish an association with exposure from the effect of changing it."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.SCHURGER.MAOZ.VOLITION"
            readingIds := ["R.EMPX.VOLITION.DELIBERATE_CHOICE_PRESERVED"]
            role :=
              "The comparison between arbitrary and deliberate choices tests whether a neural signal observed in one task carries over to another."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "There exists a three-site Boolean structural causal model with a pair of Boolean exogenous variables in which the first site's prevalence is 1/2 and remains 1/2 when the second site is set to true. Using the outcome site's value unchanged to predict the first site has accuracy one under observation and zero after that intervention."
      boundaryNote :=
        "The target is the first site and the predictor reads the outcome site. The intervention acts on the second site. The failure is a change in agreement with the target even though its prevalence stays fixed."
      flipsUnderReadings := [] }

  , { id := "K.MAT.015"
      domain := .mathematicsAndInformation
      title := "The break-even prize for a ticket includes the sure alternative and the fee"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Epistemics.DecisionTheoryExpectedUtilityAndPascalianBounds.ticket_beats_sure_iff
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.BAYES.CONDITIONAL"
            readingIds :=
              ["R.PREM.EPIST.SHARP_BAYES",
               "R.PREM.EPIST.IMPRECISE_CREDAL"]
            role :=
              "A sharp probability fixes a single break-even prize. Under the credal reading each candidate probability supplies its own threshold."
            kind := .formalPremise } ]
      formalStatement :=
        "Let a binary ticket pay a prize with probability p, where 0 < p ≤ 1, and charge a fee in both states. For arbitrary real prize, fee and guaranteed alternative g, the ticket has strictly greater expected utility than g exactly when its prize exceeds (g + fee)/p."
      boundaryNote :=
        "Payoffs are already in utility units. The ticket's expectation is p times the prize minus the fee, and a prize exactly at the threshold gives a tie."
      flipsUnderReadings := [] }

  , { id := "K.MAT.016"
      domain := .mathematicsAndInformation
      title := "A ticket with higher expected utility can fail a statewise floor"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Epistemics.DecisionTheoryExpectedUtilityAndPascalianBounds.floor_veto_witness
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.BEARER_NONFUNGIBLE_FLOOR"
            readingIds := ["R.PREM.ALLOC.BEARER_FLOOR"]
            role :=
              "Per-person floors illustrate a constraint on admissibility before maximizing utility. The ticket example indexes its constraint by states."
            kind := .formalPremise }
        , { sourceId := "SRC.NT.SYN.MARK.8.34-38"
            readingIds := ["R.SYN.MARK.8.34-38.CROSS"]
            role :=
              "The question about gaining the world at the cost of one's life gives a textual case for asking whether a loss may be traded for a prize."
            kind := .thematicParallel }
        , { sourceId := "SRC.OT.WP.SONG.8.6-7"
            readingIds := ["R.OTWP.SONG8.EMBODIED_COVENANT_LOVE"]
            role :=
              "The refusal to exchange love for all the wealth of a household supplies a textual example of treating a good as beyond monetary compensation."
            kind := .thematicParallel } ]
      formalStatement :=
        "For every success probability 0 < p ≤ 1 and real guaranteed payoff g and fee, give buying a standing of −1 in the losing state and zero otherwise, and give declining zero in both states. With a floor of zero in each state, declining is the only feasible act. There exists a prize for which buying has expected utility exactly one greater than taking g."
      boundaryNote :=
        "Standing and utility are distinct inputs. A prize of (g + fee + 1)/p gives the stated difference. The floor tests both states even at p = 1."
      flipsUnderReadings := [] }

  , { id := "K.MAT.017"
      domain := .mathematicsAndInformation
      title := "The same sensitivity and false-positive rate can yield opposite posterior majorities"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Epistemics.FormalFallaciesAndCognitiveBiases.base_rate_neglect_countermodel
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.REES.WIDOWHOOD.1971"
            readingIds := ["R.EMPX.REES.WIDOWHOOD_NONPATHOLOGICAL_BASELINE"]
            role :=
              "Rees measured the frequency of reported experiences in a widowhood cohort. Interpreting such reports requires specifying the comparison population."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMP.ELSAESSER.2021"
            readingIds := ["R.EMP.ELSAESSER.BEREAVEMENT_BASELINE"]
            role :=
              "The bereavement survey supplies a baseline for interpreting a reported experience. The diagnostic rates in the theorem come from the finite tables."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.HISX.HUME.ENQUIRY.10"
            readingIds :=
              ["R.HISX.HUME.ENQUIRY.10.PRIOR_SKEPTICISM",
               "R.HISX.HUME.ENQUIRY.10.CONDITIONAL_LIKELIHOOD"]
            role :=
              "Hume's discussion of extraordinary testimony supplies a historical reason to distinguish prior odds from the evidential force of a report."
            kind := .thematicParallel } ]
      formalStatement :=
        "In two count tables, sensitivity is 9/10 and the false-positive rate is 1/10 in both. In the first, prevalence is 1/100 and the fraction of positives who are cases is 1/12, below half. In the second, prevalence is 1/2 and the fraction of positives who are cases is 9/10, above half."
      boundaryNote :=
        "In the order hits, misses, false alarms and correct negatives, the counts are (9, 1, 99, 891) and (9, 1, 1, 9). The posterior denominator counts all positives in the corresponding table."
      flipsUnderReadings := [] }

  , { id := "K.MAT.018"
      domain := .mathematicsAndInformation
      title := "A rare match among innocent people can still leave innocence likely among matches"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Epistemics.FormalFallaciesAndCognitiveBiases.prosecutors_fallacy_countermodel
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.OT.TH.GEN.18.19-25"
            readingIds := ["R.OTTH.GEN.18.19-25.INTERCESSION"]
            role := "Abraham's appeal turns on distinguishing the innocent from the guilty when judging a population."
            kind := .thematicParallel }
        , { sourceId := "SRC.EMPX.DSA.OECD.WILLIAMS.LAW"
            readingIds := ["R.EMPX.WILLIAMS.IRREVERSIBLE_ERROR_CONSTRAINT"]
            role :=
              "The judicial vacatur in this source illustrates the stakes of an erroneous conviction. The numerical match table is a constructed example."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "In a table where 10 of 10,000 innocent people match the evidence and the one guilty person also matches, the probability of a match given innocence is 1/1,000. The probability of innocence given a match is 10/11. These conditional probabilities differ."
      boundaryNote :=
        "The first denominator counts innocent people and the second counts everyone with a match. The table supplies a finite witness to the error of exchanging the two conditions."
      flipsUnderReadings := [] }

  , { id := "K.MAT.019"
      domain := .mathematicsAndInformation
      title := "A positive affine change of units preserves comparisons of pair means"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Epistemics.MeasurementTheoryScalesAndInvariance.interval_mean_comparisons
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.GOV.ARROW_SEN_INTERPERSONAL_CHOICE"
            readingIds := ["R.PREMX.GOV.SINGLE_PEAKED_OR_INTERPERSONAL"]
            role :=
              "The comparability premise asks what numerical structure an aggregation rule may use. Here all four inputs share one interval scale."
            kind := .formalPremise } ]
      formalStatement :=
        "Let p be a permutation of the reals of the form p(x) = a x + b for all x, with a > 0. For any four values, the mean of the first pair after applying p is strictly below the mean of the second pair after applying p exactly when the same strict comparison held before conversion."
      boundaryNote :=
        "Both values in each pair use the same scale. Their arithmetic mean undergoes that same positive affine transformation."
      flipsUnderReadings := [] }

  , { id := "K.MAT.020"
      domain := .mathematicsAndInformation
      title := "Preserving every rank can still reverse comparisons of means and differences"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Epistemics.MeasurementTheoryScalesAndInvariance.ordinal_counterexample
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.GOV.ARROW_SEN_INTERPERSONAL_CHOICE"
            readingIds := ["R.PREMX.GOV.ORDINAL_ARROW_IMPOSSIBILITY"]
            role :=
              "An ordinal representation permits increasing recodings. An inference from ranks alone would have to survive this recoding as well."
            kind := .formalPremise }
        , { sourceId := "SRC.HISX.BENTHAM.MILL.UTIL"
            readingIds := ["R.HISX.BENTHAM.MILL.UTIL.QUALITATIVE_UTILITY"]
            role := "Mill's qualitative rankings raise the question of which numerical summaries a ranking supports."
            kind := .thematicParallel }
        , { sourceId := "SRC.EMP.INEQUALITY.RAWLS.CAPABILITY"
            readingIds := []
            role :=
              "The multidimensional poverty index specifies indicators and an aggregation rule. Such choices supply information beyond an ordering of households."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "There exists a strictly increasing bijection of the reals that fails to preserve all strict comparisons of arithmetic means of pairs and also fails to preserve all strict comparisons of signed differences."
      boundaryNote :=
        "The witness fixes nonpositive values and multiplies positive values by four. The means of (−4, 2) and (−1, 0) reverse order. So do the differences 2 minus 0 and −1 minus −4."
      flipsUnderReadings := [] }

  , { id := "K.MAT.021"
      domain := .mathematicsAndInformation
      title := "A failed joint prediction rules out the hypothesis and auxiliary holding together"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Epistemics.PopperFalsificationAndDuhemQuine.joint_refutation
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.OT.TH.DEUT.18.15-22"
            readingIds := ["R.OTTH.DEUT.18.15-22.PROPHET"]
            role :=
              "The test of a prophet turns on whether a predicted event occurs. It provides a textual example in which specifying the prediction matters."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.PAUL.1THESS.5.19-22"
            readingIds := ["R.PAUL.1THESS.5.19-22.TESTED_RECEPTION"]
            role :=
              "The instruction to test prophetic speech supplies a context for distinguishing a received utterance from a warranted verdict."
            kind := .thematicParallel }
        , { sourceId := "SRC.EMP.OSC.REPRODUCIBILITY.2015"
            readingIds := []
            role :=
              "The replication project distinguishes original results from outcomes on retest. Turning a discrepancy into a logical refutation requires an actual entailment of the tested observation."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.NT.1COR.15.12-28"
            readingIds := []
            role :=
              "Paul specifies what follows for preaching and faith if Christ has not been raised. The argument illustrates the importance of stating what an adverse premise would entail."
            kind := .thematicParallel } ]
      formalStatement :=
        "Let H be a hypothesis, A an auxiliary and O an observation. If H together with A implies O and O is false, then H and A cannot both hold. If A holds, H is false. If H holds, A is false."
      boundaryNote :=
        "Both the joint prediction and the failed observation are premises. Retaining either component licenses a conclusion about the other."
      flipsUnderReadings := [] }

  , { id := "K.MAT.022"
      domain := .mathematicsAndInformation
      title := "Three truth assignments characterize every consequence of a failed joint prediction"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Epistemics.PopperFalsificationAndDuhemQuine.failure_consequence_iff
      dependsOn := ["K.MAT.021"]
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.COGITATE.CONSCIOUSNESS.2025"
            readingIds := ["R.EMPX.COGITATE.NO_SINGLE_THEORY_VICTORY"]
            role :=
              "The preregistered comparison of consciousness theories tests explicit predictions using several measurement methods. It gives a setting in which the role of an auxiliary matters."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.DESI.BAO.2025"
            readingIds :=
              ["R.EMPX.DESI.DYNAMICAL_DARK_ENERGY_SIGNAL",
               "R.EMPX.DESI.SYSTEMATICS_CONSERVATIVE_HOLD"]
            role :=
              "The rival readings locate a possible source of tension in cosmological dynamics or in cross-probe calibration. The truth table alone leaves both kinds of attribution open."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "For any condition C on a hypothesis H and an auxiliary A, every failed joint test implies C(H,A) exactly when C holds in all three cases where only H is true, only A is true, or both are false. A failed test means that H and A together imply an observation which is false."
      boundaryNote :=
        "Each of the three cases is realized with the observation false. This gives a test for any proposed inference about H and A, including one that assigns failure to a particular component."
      flipsUnderReadings := [] }

  , { id := "K.MAT.023"
      domain := .mathematicsAndInformation
      title := "A bounded observation stays strictly on one side of a threshold exactly beyond the error margin"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Epistemics.ScientificModelsIdealizationAndApproximation.threshold_margin_iff
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.FAO.WORLDBANK.POVERTY.2024"
            readingIds := []
            role :=
              "The household poverty thresholds give an application where a measurement error interval may straddle a cutoff."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.HIS.P52"
            readingIds :=
              ["R.HIS.P52.EARLY_SECOND_CENTURY",
               "R.HIS.P52.WIDE_SECOND_CENTURY_WINDOW"]
            role :=
              "The proposed date windows for the papyrus illustrate why a chronological cutoff must be compared with a range of dates."
            kind := .thematicParallel } ]
      formalStatement :=
        "Let a be a real reading, θ a real threshold and ε a nonnegative error radius. The distance |a − θ| exceeds ε exactly when every real b with |a − b| ≤ ε lies strictly on the same side of θ as a."
      boundaryNote :=
        "At equality, b = θ belongs to the closed error interval and defeats strict classification. The same witness works whenever the threshold is closer still."
      flipsUnderReadings := [] }

  , { id := "K.MAT.024"
      domain := .mathematicsAndInformation
      title := "A margin covering propagated state error and calibration error protects a forecast verdict"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Epistemics.ScientificModelsIdealizationAndApproximation.forecast_threshold_verdict
      dependsOn := ["K.MAT.023"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.AUMANN_WASSERSTEIN_DISAGREEMENT"
            readingIds := ["R.PREM.EPIST.WASSERSTEIN_PRIOR_GAP"]
            role :=
              "The disagreement premise also uses a Lipschitz score and explicit report-error bounds. It illustrates the need to put the error and the score being compared in compatible units."
            kind := .formalPremise }
        , { sourceId := "SRC.NT.CR.JAS.4.13-17"
            readingIds := ["R.CR.JAS4.CONTINGENT_HUMILITY_AND_OMISSION"]
            role :=
              "The merchant's forecast illustrates the practical question of warrant for a future outcome. Applying the numerical test requires explicit error and calibration bounds."
            kind := .thematicParallel } ]
      formalStatement :=
        "On a pseudometric space take step maps f and g and real observables q and r. Suppose f is L-Lipschitz and q is K-Lipschitz, with L and K nonnegative. At every state z assume dist(f(z), g(z)) ≤ ε and |q(z) − r(z)| ≤ η. At step n from a common start x, put B = K × ε × (the sum of Lʲ over 0 ≤ j < n) + η. If |q(fⁿ(x)) − θ| > B, then q(fⁿ(x)) and r(gⁿ(x)) are both strictly below θ or both strictly above it."
      boundaryNote :=
        "The superscripts on the step maps denote repeated application. The sum is zero at n = 0. L propagates step defects, K converts state distance to observable units, and η bounds calibration error in those units."
      flipsUnderReadings := [] }

  /- History and canon -/
  , { id := "K.HIS.013"
      domain := .historyAndCanon
      title := "At equal fit the odds for a shared explanation depend exactly on the signed bit saving"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Epistemics.InferenceToBestExplanationAndConsilience.consilience_complexity_advantage
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.MDL.CODE_LENGTH"
            readingIds := []
            role :=
              "The coding premise supplies the dyadic weights and distinguishes the cost of specifying an explanation from its fit to observations."
            kind := .formalPremise }
        , { sourceId := "SRC.HISX.4Q521"
            readingIds :=
              ["R.HISX.4Q521.MESSIANIC_AGENT",
               "R.HISX.4Q521.DIVINE_SUBJECT"]
            role :=
              "Rival readings assign the healing and proclamation in the fragment to different agents. The fragment supplies an interpretive comparison whose fit and coding costs would need to be specified."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.SYN.LUKE.7.18-23"
            readingIds := ["R.SYN.LUKE.7.18-23.SIGNS"]
            role :=
              "The reply to John links several observed acts through a scriptural pattern. It gives an example of what one shared explanation is meant to cover."
            kind := .thematicParallel } ]
      formalStatement :=
        "For a finite set of evidence domains with natural-number bit costs for separate explanations and a natural-number length for a shared explanation, suppose the two fit scores are equal and positive. The comparison odds for the shared explanation equal two raised to the signed difference between the sum of the separate lengths and the shared length. The Bayes factor from fit alone equals one."
      boundaryNote :=
        "The comparison assigns a code of length n the weight 2⁻ⁿ. Summing separate lengths is an input to the calculation. The bit difference may be positive, zero or negative."
      flipsUnderReadings := [] }

  , { id := "K.HIS.014"
      domain := .historyAndCanon
      title := "Different reports give the same comparison odds when they identify exactly the same evidence"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Epistemics.InferenceToBestExplanationAndConsilience.non_double_counting_consilience
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.HISX.BEZAE"
            readingIds := ["R.HISX.BEZAE.BILINGUAL_VARIANT"]
            role :=
              "The facing Greek and Latin texts of the Sabbath saying belong to one bilingual manuscript. Counting manuscripts therefore gives both reports the same source key."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.JOHN.21.24"
            readingIds := ["R.GA.JOHN21.24.EDITORIAL_ENDORSEMENT"]
            role :=
              "The editorial reading distinguishes the disciple's testimony from the voice endorsing it. That distinction matters when assigning reports to underlying observations."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.JA.JOHN.19.30-35"
            readingIds := ["R.JA.JOHN19.EYEWITNESS_SOMATIC_DEATH"]
            role :=
              "The narrative explicitly identifies an observer as the source of its testimony. Retellings can be keyed to that observation."
            kind := .textualWitness }
        , { sourceId := "SRC.HIS.P46"
            readingIds := []
            role :=
              "The Dublin and Ann Arbor leaves are cataloged in two collections but belong to the same Pauline codex. An inventory keyed by manuscript counts that codex once."
            kind := .textualWitness } ]
      formalStatement :=
        "Take two measures on a common measurable space, an event and a natural-number bit cost for each domain with decidable equality, and a shared code length. For any two finite sets of reports, each with its own map to domains, if their images are the same set of domains then their reported comparison odds are equal."
      boundaryNote :=
        "The construction intersects the reported events and charges each distinct domain once. Equality holds for the defined real quotient even at zero rival mass. Interpreting the quotient as finite odds requires positive rival mass on the joint event."
      flipsUnderReadings := [] }

  , { id := "K.HIS.015"
      domain := .historyAndCanon
      title := "An independent odd majority improves accuracy exactly between one half and certainty"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Epistemics.TestimonyTrustAndSocialEpistemology.finite_condorcet
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.COPY_DEPENDENCE_TESTIMONY"
            readingIds :=
              ["R.PREM.EPIST.INDEPENDENT_WITNESSES",
               "R.PREM.EPIST.LATENT_COPY_MIX"]
            role :=
              "The independent-witness reading supplies the product law. A latent common source can invalidate that law even when marginal accuracies agree."
            kind := .formalPremise }
        , { sourceId := "SRC.NT.JA.JOHN.5.31-47"
            readingIds := ["R.JA.JOHN5.MULTI_WITNESS_CORROBORATION"]
            role :=
              "The appeal to testimony, works and Scripture identifies several grounds of corroboration. Their independence and competence would require separate evidence."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.PAUL.2COR.13.1-5"
            readingIds := ["R.PAUL.2COR.13.1-5.RECIPROCAL_SCRUTINY"]
            role :=
              "The cited witness rule supplies a historical use of multiple witnesses. It specifies a count without assigning an accuracy to each."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.ACTS.1.3"
            readingIds :=
              ["R.GA.ACTS1.3.REPEATED_ENCOUNTERS",
               "R.GA.ACTS1.3.NARRATOR_SUMMARY"]
            role :=
              "The prologue summarizes appearances over forty days. Distinguishing repeated encounters from one narrator's summary matters before assigning independent votes."
            kind := .textualWitness } ]
      formalStatement :=
        "Consider 2k + 1 votes with k a positive natural number. Under a common measure the votes are jointly independent, and each correctness indicator has the same Bernoulli law with success probability p in [0, 1]. Strict-majority accuracy exceeds p exactly when 1/2 < p < 1, falls below p exactly when 0 < p < 1/2, and equals p exactly at 0, 1/2 or 1."
      boundaryNote :=
        "The comparison uses the probability of a strict majority of correct votes. Joint independence and equal individual accuracy are premises when applying it to historical witnesses."
      flipsUnderReadings := ["R.PREM.EPIST.LATENT_COPY_MIX"] }

  , { id := "K.HIS.016"
      domain := .historyAndCanon
      title := "A panel that always copies one witness has that witness's accuracy"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Epistemics.TestimonyTrustAndSocialEpistemology.echo_chamber_collapse
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.VOSOUGHI.GUESS.MISINFO"
            readingIds := ["R.EMPX.VOSOUGHI.AMPLIFICATION_BELIEF_SEPARATION"]
            role :=
              "The cascade studies trace redistribution of a report across many accounts. Reshare counts are distinct from the number of independent observations."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.OT.TH.EXOD.23.1-9"
            readingIds := ["R.OTTH.EXOD.23.1-9.EVIDENCE"]
            role :=
              "The instruction on following a crowd in testimony gives a setting where agreement can reflect copying."
            kind := .thematicParallel }
        , { sourceId := "SRC.PREM.COPY_DEPENDENCE_TESTIMONY"
            readingIds := ["R.PREM.EPIST.INDEPENDENT_WITNESSES"]
            role :=
              "The independent-witness reading excludes identical nondegenerate votes from two or more panel members."
            kind := .formalPremise }
        , { sourceId := "SRC.HIS.1CLEMENT"
            readingIds := []
            role :=
              "Clement explicitly directs the Corinthians back to a letter from Paul. That reference identifies a traceable source of agreement between later and earlier testimony."
            kind := .textualWitness } ]
      formalStatement :=
        "On a measurable space with measure P, let the leader's correctness event have real-valued measure p. For every positive finite panel size, if every member copies the leader on every outcome, the real-valued measure of the event that a strict majority is correct is exactly p."
      boundaryNote :=
        "The majority succeeds on precisely the leader's success event, for even and odd panels alike. For at least two copies with accuracy strictly between zero and one under a probability law, treating the votes as independent changes the model."
      flipsUnderReadings := ["R.PREM.EPIST.INDEPENDENT_WITNESSES"] }

  /- Suffering and hiddenness -/
  , { id := "K.SUF.011"
      domain := .sufferingAndHiddenness
      title := "Risk under fixed intergenerational transmission converges to its equilibrium"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.CorruptionAndFormation.GenerationalTraumaAndTransmission.Environment.risk_tendsto_equilibrium
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.NOONAN.VANELDIK.CONFLICT.IPV"
            readingIds := ["R.EMPX.NOONAN.CONFLICT_HARMS_ATTACHMENT"]
            role :=
              "The meta-analyses relate exposure to household violence and interparental conflict to attachment and later difficulties in children."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.AUERSPERG.DIVORCE.2019"
            readingIds :=
              ["R.EMPX.AUERSPERG.DIVORCE_RISK_SIGNAL",
               "R.EMPX.AUERSPERG.CONFLICT_SAFETY_MODERATION"]
            role :=
              "The cohort syntheses report later mental-health risks and moderation by prior conflict. Variation across households matters when considering a fixed retention coefficient."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.OT.TH.EXOD.34.6-7"
            readingIds := ["R.OTTH.EXOD.34.6-7.MERCY"]
            role :=
              "The proclamation describes consequences reaching across generations. The recurrence addresses the transmission of a risk level."
            kind := .thematicParallel } ]
      formalStatement :=
        "Let retention r satisfy 0 < r < 1 and the baseline b be nonnegative. From every real starting level x, the risk sequence whose next value is r times the current value plus b converges, as the generation index tends to infinity, to b/(1 − r)."
      boundaryNote :=
        "The same retention and baseline govern every step. The limit is a level in the model. Estimating either parameter for a particular population is a separate empirical question."
      flipsUnderReadings := [] }

  , { id := "K.SUF.012"
      domain := .sufferingAndHiddenness
      title := "Protective distance excludes completed reconciliation in the contact model"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.CorruptionAndFormation.RedemptionHealingAndConsummation.protected_distance_excludes_reconciliation
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.NT.SYN.MATT.18.21-35"
            readingIds := ["R.SYN.MATT.18.21-35.PROTECTION"]
            role :=
              "The protective reading distinguishes forgiving a personal debt from granting renewed access to the person who caused harm."
            kind := .textualWitness }
        , { sourceId := "SRC.EMP.RESTORATIVE.SHERMAN"
            readingIds :=
              ["R.EMP.RESTORATIVE.CONSENSUAL_CONFERENCING_GAIN",
               "R.EMP.RESTORATIVE.ABUSE_MEDIATION_CONTRAINDICATION"]
            role :=
              "The conferencing trials used screening and consent. Their eligibility conditions matter when considering a meeting involving the person harmed."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.NGUYENFENG.SAMHSA.TIC.2025"
            readingIds := []
            role :=
              "Safety and choice in trauma-informed care give reasons a survivor may maintain protected distance."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.ROSE.GOLDSTEIN.TRAUMA.RCT"
            readingIds := ["R.EMPX.ROSE.COERCED_DEBRIEFING_CONTRAINDICATED"]
            role :=
              "The debriefing review examines compulsory early sessions after trauma. It bears on the cost of compelled participation, a distinct question from whether the parties to a wrong have met."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "For any state of a crisis, suppose the contact routes are disjoint from the hazardous routes, access is closed, and no meeting takes place. Then the response in that state does not satisfy safe reconciliation."
      boundaryNote :=
        "Safe reconciliation includes actual contact. Protected distance makes that condition false. The conclusion concerns the response at the specified state."
      flipsUnderReadings := [] }

  , { id := "K.SUF.013"
      domain := .sufferingAndHiddenness
      title := "A later surplus leaves the earlier wound recorded at its original size"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.CorruptionAndFormation.SufferingWoundAndNonFungibleRedress.later_flourishing_preserves_wound
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.NT.JA.JOHN.11.33-44"
            readingIds := ["R.JA.JOHN11.EMBODIED_OUTRAGE_AT_DEATH"]
            role :=
              "The narrative places grief at Lazarus's death before his raising. It supplies a history with a loss and a distinct later event."
            kind := .textualWitness }
        , { sourceId := "SRC.OT.TH.GEN.50.20"
            readingIds :=
              ["R.OTTH.GEN.50.20.REDIRECTION",
               "R.OTTH.GEN.50.20.ORDINATION"]
            role :=
              "Joseph identifies the brothers' earlier deed as evil while describing its later good outcome. Both readings retain the historical deed."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.2COR.1.3-11"
            readingIds := ["R.ER.2COR1.CANDID_DESPAIR_SOLIDARITY"]
            role :=
              "Paul recounts affliction beyond his strength even as he recalls deliverance. The testimony preserves the earlier occasion of distress."
            kind := .textualWitness }
        , { sourceId := "SRC.PREM.H2.RESOLVED_HISTORY_PENALTY"
            readingIds := ["R.PREM.H2.ADVERSE_RESOLVED_COST"]
            role :=
              "The premise gives resolved suffering a place in an evidential history. This theorem identifies the earlier loss retained in the record."
            kind := .formalPremise } ]
      formalStatement :=
        "Join a past and future life by retaining the past through the injury date and using the future afterward. Suppose the bearer received less of a good than was due at the injury date, receives strictly more than is due for the same good at a later review, and a finite set of dates includes the injury date. In the joined life the original wound equals its size in the past and is positive. The wound at review is zero, and total loss over the chosen dates for that bearer and good is at least the original wound."
      boundaryNote :=
        "The window sums the positive shortfall at each date for that bearer and that good. The review is strictly later than the injury and need not belong to the chosen window."
      flipsUnderReadings := [] }

  , { id := "K.SUF.014"
      domain := .sufferingAndHiddenness
      title := "A grant of any size to a bystander leaves the victim's outstanding debt intact"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.CorruptionAndFormation.SufferingWoundAndNonFungibleRedress.arbitrary_bystander_gain_preserves_debt
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.BEARER_NONFUNGIBLE_FLOOR"
            readingIds := ["R.PREM.ALLOC.BEARER_FLOOR"]
            role :=
              "Recipient-specific redress asks whether a payment reaches the injured person for the relevant loss."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.AGGREGATE_UTILITARIAN_SUM"
            readingIds := ["R.PREM.ALLOC.AGGREGATE_SUM"]
            role :=
              "Under an aggregate utility criterion, any positive grant raises the total by its amount even with the victim's account still open."
            kind := .formalPremise }
        , { sourceId := "SRC.NT.LUKE.10.25-37"
            readingIds :=
              ["R.GA.LUKE10.37.DUTY_OF_THE_PASSERBY",
               "R.GA.LUKE10.37.ORGANIZED_CONTINUING_CARE"]
            role := "The Samaritan directs immediate and continuing care to the particular injured traveler."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.CR.1JOHN.3.16-18"
            readingIds := ["R.CR.1JOHN3.MATERIAL_FALSIFIABILITY_OF_LOVE"]
            role := "The appeal to share material goods asks whether the sibling actually in need receives help."
            kind := .textualWitness }
        , { sourceId := "SRC.OT.TH.GEN.4.8-10"
            readingIds := ["R.OTTH.GEN.4.8-10.OUTCRY"]
            role :=
              "Abel's blood identifies the particular victim of the wrong. This gives a textual reason to retain the bearer's identity in an account of injury."
            kind := .textualWitness } ]
      formalStatement :=
        "Fix a life, nonnegative receipts by occasion, initial utilities and a finite population. Suppose the target occasion has a bearer different from the victim's, that target bearer belongs to the population, and the victim's debt is positive. For any nonnegative grant M earmarked for the target, total utility in the population rises by M and target receipts rise by M. The debt at the victim's occasion retains its original value and remains positive."
      boundaryNote :=
        "Bearers and goods have decidable equality. Credit follows the event, bearer and good named in the grant. A positive grant passes an aggregate-gain test while the victim's debt remains due, whether or not the victim belongs to the population."
      flipsUnderReadings := ["R.PREM.ALLOC.AGGREGATE_SUM"] }
  ]

theorem epistemicsAndEconomicsConclusions_ids_nodup :
    DDF.Sources.listNoDups (epistemicsAndEconomicsConclusions.map ConclusionEntry.id) = true := by decide

theorem epistemicsAndEconomicsConclusions_decls_nodup :
    DDF.Sources.listNoDups (epistemicsAndEconomicsConclusions.map ConclusionEntry.leanDeclaration) = true := by decide

theorem epistemicsAndEconomicsConclusions_count :
    44 ≤ epistemicsAndEconomicsConclusions.length := by decide

theorem epistemicsAndEconomicsConclusions_exact_counts :
    epistemicsAndEconomicsConclusions.length = 44 ∧
    epistemicsAndEconomicsConclusions.countP (fun e => e.domain == .institutionsAndSafeguarding) = 14 ∧
    epistemicsAndEconomicsConclusions.countP (fun e => e.domain == .personhoodAndRedress) = 10 ∧
    epistemicsAndEconomicsConclusions.countP (fun e => e.domain == .mathematicsAndInformation) = 12 ∧
    epistemicsAndEconomicsConclusions.countP (fun e => e.domain == .historyAndCanon) = 4 ∧
    epistemicsAndEconomicsConclusions.countP (fun e => e.domain == .sufferingAndHiddenness) = 4 := by decide

end DDF.Kernel
