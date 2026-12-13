# Twenty questions about one history, many witnesses and personal identity

[Research library](../../docs/research/README.md) · [Shared records](../../docs/research/physics/joint-records.md) · [Three mathematical problems](ThreeProblems/README.md) · [Production verification](../ddf-lean/README.md)

Independent Lean research for the Divine Design Framework in systems theology. The numbered links open the full studies. Each begins with the question, an answer, the strongest alternative the investigator found, the assumptions, and primary references. The proofs follow in the same file. Every numbered study can be checked or moved on its own.

[One history, many witnesses](witnesses.md) · [Six results connecting the studies](Bridges.lean) · [How to test an explanation](METHOD.md)

## What changed my mind

I would now split the original problem of one experienced history into three questions.

1. **What happened together?** The light reaching two observers can differ. Two people can learn different things from the same event. The disagreement that would defeat a shared history is a clash about the same fact under the same conditions. Even then, one must check whether the purported facts are records, interpretations or incompatible hypothetical measurements.
2. **Whose act was it?** A person can tell the whole truth about an earlier promise and still be mistaken about having made it. A duplicated memory gives both claimants the same evidence. If both are possible, a test for the original must draw on a fact that changes when their histories of origin are exchanged. An alleged credential needs its own account of transfer, forgery and timing.
3. **Why did this continuation occur?** A truthful warning can help cause the threatened event never to happen. A purpose can guarantee an outcome without selecting the entire route. Even an identifiable rightful decision maker can face alternatives that the available facts leave perfectly symmetric. None of the studies derives a universal selector of one actual history.

That last gap is a research target. Find an independently motivated relation between an earlier act and a later person that survives bodily change, resists duplication and matters to an actual decision. Then determine whether it changes the predictions of any experiment with independently specified inputs. Keep the physical event, the person, the information available to a witness and the witness's verdict separate throughout.

## A result connecting the studies

[SharedEvidence.lean](DDF/Explorations/SharedEvidence.lean) asks what it would take for imperfect witnesses to settle a question about the past by a finite deadline. The proposed explanations may disagree about which witnesses are reliable. The receiver never gets a list of the reliable ones.

* **What separates two accounts?** In `decodes_iff`, for every pair that demands a different answer there must be a reading reliable in both whose predictions differ by more than twice the tolerated error. At equality a shared midpoint still fits. A forged reading is unrestricted. All selected readings must be jointly obtainable.
* **Can an infinite archive become a finite test?** `timely_iff` assumes a compact space of candidate histories, continuous real readings, open reliability conditions and a known finite arrival bound per reading. Uniform recovery with a finite menu and some positive error tolerance is equivalent to exact recovery from the complete archive plus local stability of the answer. Local stability means every candidate has a neighborhood in which the answer stays the same. The theorem supplies no practical bound on the deadline.
* **How much of a life?** `finite_answers` and `arbitrary_resolution` give a sharp distinction. Under those compactness and continuity assumptions, one robust finite test can return only finitely many distinct exact answers. Yet a continuous real feature determined by the full archive can be narrowed to any prescribed positive resolution by a suitable finite test. The test and tolerance may change with the resolution. `exact_but_fragile` exhibits a yes-or-no question that fails at every positive tolerance.
* **How many witnesses?** With unit binary contrast and at most one wrong original, reliable readings within strictly less than half a unit let two distinct sources certify a particular agreement. If they disagree, even infinitely many copies can leave both answers possible. Three distinct originals suffice for every case. `panel_iff` allows correlated failures. What matters is whether two allowed failure groups can together cover the whole menu. The biblical witness rules require their own reading.

The central unanswered question is whether a proposed personal identity criterion is stable under independently justified physical or historical changes. Giving the candidate space the discrete topology solely to make identity stable would evade that question. Similarly, a system with unbounded delays can violate compactness or fail the continuity assumptions. Study 12 supplies a concrete warning.

## The questions and the strongest tests

### 01 to 05 | Presence, access and time

**[01. Where is Christ when two or three gather?](DDF/Explorations/Q01/Study.lean)**  
Matthew 18:2, 5, 15-20. Jesus puts a child in their midst, then describes Himself there with the same Greek phrase. One person can pray for another. Neither can pray with the other alone. A shared act can be a real place of encounter. One party can make restitution while the other remains free to decline contact. In the separate Bell-state model a fixed local operation has best worst-case success 1/2, while joint control of the source and one share can suffice. `third_register_boundary` shows why inspecting each individual separately can miss the obstacle to repair. Test recovery when the hidden correlation is small.

**[02. What language would a recording of Pentecost contain?](DDF/Explorations/Q02/Study.lean)**  
Acts 2:1-13 favors Spirit-enabled speech. I would expect a tongue near one speaker and a mixture in the crowd. Personalized reception could accompany both. In the two-source model infinitely many source pairs give the same central tape and reports. `array_threshold` shows which second microphone resolves them. `no_noise_margin` defeats exact identification under arbitrarily small positive tolerances for the modeled categories. Test externally calibrated speech categories with a genuine gap between them.

**[03. Could Balaam see the angel in the donkey's eye?](DDF/Explorations/Q03/Study.lean)**  
Numbers 22:21-35 and 2 Kings 6:8-23. The eye reflects incident light. What the animal is shown need not appear in the reflection. Its course already traces the obstacle as the path narrows. `recovery_iff` gives an exact test when instruments share a common unknown offset. A pair of individually unhelpful readings can succeed by contrast. To conceal an event even in retrospect, check stored records, later comparisons and bodily effects. Try correlated measurement errors next.

**[04. What if one disciple recognized Jesus five minutes earlier?](DDF/Explorations/Q04/Study.lean)**  
Luke 24:13-35 favors a shared visit that becomes testimony. John 21:7, 12-13 shows recognition followed by further hospitality. If both recognitions must physically reach a common source before it stops emitting, the earlier witness waits at least five minutes plus both light travel times in the stationary direct-path model. `no_trigger_readout` shows why timing alone cannot identify that cause. Test missed acknowledgments and delayed recognition from memory.

**[05. Could a lifetime fit between earthly heartbeats?](DDF/Explorations/Q05/Study.lean)**  
2 Corinthians 12:1-4 leaves duration open. Making a promise, keeping it years later, and returning would give the person a past that a supplied memory alone would not give. `reunion_iff` rules out extra proper time for a traveler leaving and returning to an inertial home clock in flat spacetime. Reversing the physical roles allows any ideal clock ratio. `cone_collapses` shows why identifying people by chains of causal contact alone identifies far too much. Seek a narrower continuity test with authenticated successive acts.

### 06 to 10 | Knowledge, alternatives and judgment

**[06. If God knows, why is there interference?](DDF/Explorations/Q06/Study.lean)**  
Psalm 139 allows God to know the whole act He sustains, including the phase relation. In a balanced coherent experiment with fixed finite pure tags, perfect physical readout of two distinct alternatives, even in private, requires zero unconditional visibility. `calibration_iff` makes the range of compatible visibility exact. `path_model_iff` quantifies what a definite-path model must change relative to the single-arm calibration. The psalm supplies no physical path register. Test mixed records and imperfect calibration.

**[07. Where is the David who was handed over at Keilah?](DDF/Explorations/Q07/Study.lean)**  
1 Samuel 23:7-13 and Matthew 11:20-24. There need be no second David. A truthful conditional can be one reason its antecedent never holds. Suppressing the reply and making David stay are different interventions, since he already knew Saul's plan. `no_literal_forecast_iff` identifies when a public forecast of its own outcome has no truthful answer. `council_without_named_delegate` allows a settled collective act with every individual's role unsettled. Test independently supported commitments among the decision makers.

**[08. Which version of me faces judgment?](DDF/Explorations/Q08/Study.lean)**  
Revelation 20:11-15. If two incompatible outcomes each settle one person's unqualified standing, they cannot both belong to that same individual. If every actual successor must continue one original and that person survives, exactly one of the pair can be actual. `either_original_fits` shows why this still fails to pick one. `fully_indexed_fits` gives the rival in which the standing itself varies by branch. Try exchanging the later moral outcomes while holding evidence of an earlier promise fixed.

**[09. Did Hezekiah's prayer change history?](DDF/Explorations/Q09/Study.lean)**  
2 Kings 20:1-11. A fixed providential policy can make the king's prayer genuinely consequential. The story singles out prayer and tears. It gives no silent comparison. In `sharp_years` different background policies yield identical observations and every mean prayer effect from zero to fifteen years, even when the grant adds fifteen. A reversed shadow reading also leaves causal order open. `perfect_recall_iff` quantifies what would have to survive a genuine reset. Test warning, promise and unconditional prediction separately.

**[10. Does the Lamb open the mechanism of actuality?](DDF/Explorations/Q10/Study.lean)**  
Revelation 5 and 6. The Lamb's victory already grounds His authority. The fifth seal discloses a past wrong, grants something now and defers settlement. A staged commission fits that order. `credential_iff` separates identifying the rightful actor from picking between symmetric outcomes. In one payment model retaining the opening ledger changes which order can be selected consistently, even though it records no future choice. Try simultaneous responses and independently binding past commitments.

### 11 to 15 | Messengers and continuity

**[11. How fast can an angel travel?](DDF/Explorations/Q11/Study.lean)**  
Luke 10:17-20 gives a comparison. Daniel 10:5-21 distinguishes first-day hearing from opposition, aid and delivery. Michael could make delivery possible while conflict continues. `help_can_be_hidden` shows how real assistance can leave the report time unchanged. Under matched trials `three_thresholds_identify_finish` isolates travel time for a final leg. A speed still needs independent distance and waiting information. Neither text gives the parameters. Test a second contested crossing.

**[12. Who does a guardian angel follow?](DDF/Explorations/Q12/Study.lean)**  
Matthew 18:10 and Acts 12:5-17. A continuing commission could concern the person through bodily change. The texts do not specify one angel per individual. At the gate the people propose an angel while the narrator identifies Peter. `trace_recognition_iff` distinguishes caring for a group from recognizing a particular returnee, including possible arrivals with no earlier counterpart. `whole_history_without_finite_deadline` shows that eventual evidence can arrive too late for every proposed uniform deadline. Ask which fact would arrive in time to act.

**[13. How many subjects can act through one body, or one through many?](DDF/Explorations/Q13/Study.lean)**  
Ezekiel 1 and 10, Mark 5:1-20. Mark describes plural spirits. The figure near two thousand counts pigs. The man remains when the spirits leave. The wheels' coordinated motion also leaves room for distinguishable local acts. `thousand_reversal` shows how pooling reports can erase the distinction between the two arrangements. Under fixed footprints and independent controls `wiring_iff` gives a minimum number of controllers. Identifying a controller with a conscious subject would require a further argument. Test inhibitory effects and incomplete interventions.

**[14. How did Saul know it was Samuel?](DDF/Explorations/Q14/Study.lean)**  
1 Samuel 28:3-20. The narrator names Samuel before Saul identifies him. Saul had supplied the name and bows before the figure speaks. The plain reading can be right even though the procedure leaves room for mimicry. `each_rival_testable_but_no_single_interview` proves that a separate test for each rival may fail to combine into one successful interview. `credential_iff_no_relay` asks whether someone else could supply an authentic answer. Even a quantum token can be moved. Test noisy challenges under a real deadline.

**[15. Could Moses, Elijah and Jesus have entered one conversation from three times?](DDF/Explorations/Q15/Study.lean)**  
Exodus 33, 1 Kings 19 and Luke 9. One ordered conversation with distinct personal approaches and returns is logically conceivable. Scripture does not identify those earlier entry points. `robust_iff_preservesPast` draws the line if consistency must survive every permitted forward response. A later variable word can change Moses' reply in the meeting, while what he carries back to an earlier time must be protected from that variation. A shared purpose supplied independently could remain. Restricted feedback can also have a unique solution. Test which memories can actually influence later choices.

### 16 to 20 | Knowledge, will and restoration

**[16. Could Jesus infer the hour of His return from His own actions?](DDF/Explorations/Q16/Study.lean)**  
Mark 13:32. On a reading of genuine human ignorance, He had not learned it when He spoke. `raw_state_decodes_every_date` identifies a modeling hazard. DDF's underlying state includes the whole world. Human access needs an explicit restriction. A calendar week can leave the day unresolved. An observed drop from `k` whole weeks remaining at hour `t` to a lower count at the next hour gives the exact hour `t + 168k` in the rolling model. Scripture supplies no such signal. Test every proposed boundary against repeated observations, including their timing.

**[17. Can the Spirit pray through me before I know what I want?](DDF/Explorations/Q17/Study.lean)**  
Romans 8:22-27. Intercession can precede my petition. A friend's need for company can already matter to me while I have yet to decide who should go. `faithful_amplification_iff` tests assistance under an affine model. `all_repeats_can_mislead` shows how a counterfeit can respect every observed refusal while reversing an untested concern. A nonlinear helper can also fail a fixed-gain test while preserving priorities. Test independent choices and the origin of the person's concern.

**[18. Could a perfect copy read the new name on my white stone?](DDF/Explorations/Q18/Study.lean)**  
Revelation 2:17. If the copied state contains everything needed to read the spelling, yes. A different person with the same memory does not thereby become the recipient. Even the original cannot establish their own status from the shared archive alone. `one_trace_beats_the_archive` exhibits a distinguishing fact of origin. `perfect_readout_repeats` shows why quantum no-cloning cannot by itself protect a definite readable answer. Test an encounter a copy cannot replay or relay.

**[19. Why keep the wounds if suffering is gone?](DDF/Explorations/Q19/Study.lean)**  
John 20, Isaiah 65 and Revelation 21. The marks identify the one who suffered and now offers peace. John leaves their painfulness and permanence open. `repair_by_changing_edges_iff` identifies when injury routes can be cut while every modeled event remains. `saturating_branch` separates a readable historical record from an alarm that need not grow with it. Justice can still require who suffered which loss. Test repeated recall, changing responses and claims with unequal costs.

**[20. Can seeing God give us the capacity to see God?](DDF/Explorations/Q20/Study.lean)**  
Exodus 33:11, 18-23, 2 Corinthians 3:18, 1 John 3:2 and 1 Corinthians 15:35-54. The covering hand is part of the answer to Moses' request. A protected encounter could make the next one bearable. `receive_iff` assumes finite prerequisites and compatible, persistent gifts. Every closed circle of needs touching the goal must have an entry point. `sudden_and_gradual` shows how one gift and a long sequence can yield the same capacities. No act can borrow its own effect as an indispensable prior condition. Test abilities that expire or are consumed.

## What to integrate first

1. **Access over time.** Use 03, 04, 06 and 16 together. Require any account of hidden information to survive a joint test of every accessible signal, including when something changed. Restrict observations to genuinely compatible procedures. In 16 the date is recoverable from the mathematical state. The missing premise is a justified map from that state to what a human subject can learn.
2. **Personal continuity.** Use 05, 08, 12, 14, 18 and 20. Hold all recorded memories fixed and exchange the candidate owners of an earlier promise. Find a fact that distinguishes the exchange. Then try to transfer it, duplicate its readable result, relay the challenge or delay delivery. Use `SharedEvidence.timely_iff` only after defending its compactness and reliability premises.
3. **A unique history.** Use 07, 09, 10, 15 and 17. Hold the promise fixed and let agents respond differently to hearing it. Separate guaranteed fulfillment, existence of a coherent continuation, uniqueness and evidence available to an embedded witness. A promising test is whether a prior, independently incurred obligation can break an outcome symmetry while remaining unchanged when the alternatives are relabeled.
4. **A partially healed world.** Use 01, 13 and 19. Allow people to share a history without sharing all channels of access. Try to preserve entitlement and truthful attribution while a person declines contact and harmful routes are removed. Look for a counterexample in which the only surviving evidence is itself an injury route.

## Verification on December 7, 2026

The 20 study files contain 407 explicit theorem or lemma declarations, including private helpers. All 20 passed with warnings treated as errors. They also imported together. The combined audit checked 1,618 declarations, including 834 theorem declarations when Lean's generated helpers are counted. Only the three standard axioms listed below appeared. These counts include helper proofs and do not measure scientific novelty.

The direct import scan found 27 DDF modules. Two sources were newer than their compiled objects. The second verification pass used fresh local objects for `CausalAccess`, `QuantumPersonalRecords`, `PersonalActuality` and `QuantumHistorySelection`. All 20 studies and the combined audit passed again. Hashes of the 27 direct sources were unchanged during that run. The 12 cross-study theorem and lemma declarations passed their own strict check and dependency audit. The calibration probe passed separately. The deeper production build was in progress and is outside this sign-off.

## Verify the studies

First [build the DDF library](../ddf-lean/README.md). Run these commands in native PowerShell 7 in `research/formal/ddf-explorations`. The runner reads the installed Lean version and reuses compiled libraries. It never invokes Lake. Each Lean process requests two threads. The shared queue permits at most four checks. Generated objects, import maps and hashes stay under the ignored `.build` directory here.

```powershell
& .\Check.ps1 -Question 16 -Strict
& .\Check.ps1 -Synthesis
& .\Verify.ps1 -Jobs 3
& .\Refresh.ps1 -Jobs 2
& .\Verify.ps1 -Current -Jobs 3
```

* The first two commands check a single study and the independent cross-study proof. The ordinary verification command checks all 20 strictly, imports the 20 together, audits their declarations and checks both the shared-evidence proof and the six results in `Bridges.lean`. The temporary package root `Explorations` keeps the existing DDF library visible. Source namespaces remain `DDF.Explorations`.
* `Refresh.ps1` scans direct DDF imports for the studies and the cross-study proof. It recompiles missing or newer sources and affected modules among those direct imports into this directory. `Verify.ps1 -Current` uses those objects and checks for source changes. Deeper libraries still come from the installed build. Run the pair again after an update. The scripts share generated files, so use one batch at a time.
* `Audit.lean` rejects new axioms, dependence on another study and axiom dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. Generated helpers contribute to its counts. It checks proof dependencies. Mathematical hypotheses and interpretive bridges still need review.
* For later integration take a chosen `DDF\Explorations\QNN\Study.lean` at the same path relative to the main Lean project. Its eventual import is `DDF.Explorations.QNN.Study`. The independent synthesis would be `DDF.Explorations.SharedEvidence`. Keep the scripts, audit harness, calibration check and build artifacts outside production. Check the production build's own registration and review requirements before adding imports.

## Separate compatibility finding

During verification a deeper rebuild reached changed calibration interfaces in `DDF.Kernel.LogicEngine`. The file was being edited concurrently. [CalibrationCheck.lean](CalibrationCheck.lean) is a separate call-site test. Run `& .\Check.ps1 -Calibration` to compile the calibration source into this folder and test the three wrapper bodies against it. At the time of inspection the monotonicity wrappers needed to convert `1 ≤ x` into `0 < x`, the strict theorem had dropped its nonempty-list argument, and the replicate theorem took `c` implicitly. Check the live caller before applying anything. This probe neither edits nor certifies the entire kernel.
