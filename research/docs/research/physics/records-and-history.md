# Quantum records, shared histories and outcome selection

[Physics collection](README.md) · [Simultaneous records and the noisy panel theorem](joint-records.md) · [Reproduction map](#5-reproduction-map)

**Primary question.** Which properties of a shared history follow from physically realizable measurements, and which require an additional dynamical law? Treat agreement between records, the probability of each record, and selection of a single realized record as three separate mathematical problems.

The first target is a four-rate experiment. Two binary pointers read the same downstream instrument. A sharp reference measurement and a coherent phase change give two distinct ways of probing it. Lean characterizes exactly which four rates can occur in the finite model. Every allowed combination has an explicit qubit realization. Test this result independently before extending it. Its priority in the physics literature is unresolved.

The longer target is a relativistically consistent account of stable records in which the admissible descriptions, their overlaps, and their effective classical behavior emerge from local interactions. Keep open the possibility of proving an obstruction to a proposed outcome law. An exact impossibility theorem with minimal hypotheses is a successful result.

## 1. First experiment to reproduce

Use one density matrix ρ, one binary projective observable P with projections P₀ and P₁, and one downstream device M. A fine result w carries two readable bits f(w) and g(w). The index may include information absent from either bit. No equality between the bits enters the definition.

Run three protocols on fresh preparations. Keep the downstream settings fixed and randomize the protocol assignment independently of source preparation.

| Protocol | Intervention before M | Measured rates |
| :-- | :-- | --- |
| Ordinary | None | d is the probability that f and g differ. |
| Reference | Measure P with the Lüders update. Save the result k. Feed the residual state into M without supplying k as a control. | a is the probability that f differs from k. b is the probability that g differs from k. Also save c, the disagreement between f and g on these trials. |
| Phase | Apply the unitary P₀ − P₁ coherently, with no reference readout. | r is the probability that f and g differ. |

These are unconditional rates within their respective protocols. Count every trial. A separate model for loss is necessary if trials can be discarded. A device that is told which trial was chosen, or that changes between trials, need not obey this analysis. Implement the sign gate coherently on the reference subspaces before detection.

### Exact predictions

For 0 ≤ d,r ≤ 1, the following two polynomial constraints characterize the four-rate region.

```text
(1 − a − b)² ≤ (1 − d)(1 − r)
      (b − a)² ≤ d r
```

Necessity holds for arbitrary finite complex Hilbert spaces, mixed inputs, finite Kraus instruments, and arbitrary binary readouts of one instrument. Sufficiency uses the same fixed plus-state qubit and Z reference for every admissible tuple. An eight-port real isometry varies with the tuple. No table of probabilities is assumed. This is an existence result over devices. A given laboratory device need not realize every point.

For 0 < d < 1 the first two protocols predict the exact interval

```text
(b − a)² / d  ≤  r  ≤  1 − (1 − a − b)² / (1 − d).
```

There is a separate control equation, **2c = d + r**. Derive the prediction for r before unblinding the phase arm. If c is available, use the control equation as a second test. Values at d = 0 or 1 require the polynomial form. At d = 0 the errors coincide. At d = 1 their sum is one.

Write e = a + b, the expected number of wrong indications per reference trial. The sharp upper bound is **d ≤ 2e − e²** for 0 ≤ e ≤ 2. A three-port qubit realization saturates it across the whole interval. At equality with d < 1, both errors must be equal and the phase trial has perfect agreement. At d = 1, a = b = 1/2, every r in [0,1] is possible. The exception matters.

| a | b | d | Allowed r | Purpose |
| --- | --- | --- | --- | --- |
| 1/4 | 1/4 | 3/4 | 0 only | Saturation predicts perfect phase agreement and c = 3/8. |
| 1/10 | 3/10 | 1/2 | 2/25 through 7/25 | Asymmetric errors test both ends of the interval. |
| 1/2 | 1/2 | 1 | 0 through 1 | Verify the singular endpoint. |
| 0 | 0 | Any positive value | None | Ideal agreement cannot fail. |

If P₀ρP₀ + P₁ρP₁ = ρ, then **d ≤ e**. The first example violates that stronger bound. Under the stated controls, such an excess witnesses coherence relative to P. It does not identify a collapse process. Changing the preparation or the device across arms can also produce an apparent excess. The inequality d ≤ 2e − e² survives coherent input. A significant violation of that inequality calls for testing the experimental model and the analysis pipeline first.

### Independent derivation to try

Stack the Kraus rows into an isometry V and use the Hilbert-Schmidt vectors U = V√ρ and T = V(P₀ − P₁)√ρ. Give each pointer its diagonal sign, +1 for zero and −1 for one. Split the output space into the subspaces where the signs agree and disagree. Their squared norms on U are 1 − d and d. On T they are 1 − r and r. The real inner products between the signed U and T on these two subspaces are 1 − a − b and b − a when the first sign is used. Apply Cauchy-Schwarz in each subspace. Check the signs and prove this route independently of the branchwise completion of squares in Lean.

For sufficiency build two real blocks, one for each subspace. In a block with squared norms p,q and real overlap k, choose x,y,z with x² = p, y² + z² = q, xy = k. At p = 0 the inequality forces k = 0. Otherwise take x = √p and y = k/x. Pair ports with opposite signs so the columns of the total isometry are orthonormal. The proof checks completeness and all four Born rates. The eight-port upper bound is constructive. Minimal port count remains open.

### Experimental discipline

Before collecting data, specify a source fidelity budget, gate calibration, treatment of missed detections, stability checks, and a simultaneous confidence procedure. The two error estimates on the same trials are correlated. Preserve joint counts by protocol, setting and block of time. For an initial conservative check, build a simultaneous confidence set for the measured rates and ask whether any point intersects the closed polynomial region and control equation. Near d = 1, do not divide noisy estimates by 1 − d. Keep a separate held-out run for the phase prediction. The Lean theorems concern population probabilities. No laboratory observations or sampling theorem are part of these proofs.

## 2. What determines a recorded history

The device consists of rectangular complex matrices Kᵥ indexed by a finite result v with Σ Kᵥ†Kᵥ = I. The probability of v is Tr(ρ Kᵥ†Kᵥ). Completeness implies normalization. A zero-weight result is characterized exactly by Kᵥρ = 0. Stacking the matrices gives an isometry. These are finite quantum measurement assumptions, including the Born rule. No derivation of that rule is claimed.

**Cross-observer agreement.** Test each pointer separately on every vector in the corresponding eigenspace, in the actual combined apparatus. A wrong answer must have zero total weight. Positivity separates the wrong amplitudes and completeness fixes the rest. For a calibrated pointer, KᵥPₐ is Kᵥ if it reads a and zero otherwise. Two readings of the same sharp question that disagree therefore force Kᵥ = 0. This proof replaces a premise of pairwise report agreement. It still requires a protocol in which the records can be compared, and an explicit identification of which physical observable each pointer is testing.

**Joint compatibility.** A finite family of sharp questions with the same finite nonempty answer alphabet admits a jointly calibrated instrument exactly when all the corresponding projections commute pairwise. Commutation follows from the individual calibration conditions. The converse constructs an instrument by sequential projective measurements. This criterion concerns the original sharp questions. Successive incompatible operations can be performed, with changed statistics.

**A reconstruction versus a prediction.** Given a positive-weight record and coverage of every modeled event by some accurate recipient, exactly one value assignment fits the reports. No individual needs to see everything. In the addressed 3+1 delivery model, unrestricted binary reconstruction is unique exactly when every event has at least one eligible recipient in its causal future. This models an ideal access policy. Light-cone membership alone is insufficient evidence of actual receipt. Correlations or other physical laws can determine additional unobserved coordinates when the admissible assignments are restricted.

**Which histories are possible.** For an assignment x, a record realizing x exists exactly when some operator X satisfies Xρ ≠ 0 and XPⱼ(xⱼ) = X for each coordinate j. This spectral test retains correlations that would be lost by multiplying separate marginal supports. Different calibrated apparatuses measuring the same covered sharp questions have the same joint law on those questions. They may differ in their residual states and fine records.

**When advance prediction is unique.** The entire covered profile is certain before reading precisely when there is an assignment x for which Pⱼ(xⱼ)ρ = ρ for every j. A degenerate common eigenspace suffices. Multiple internal outcomes can implement one profile. For a plus-state qubit measured twice in Z, the two equal records have probability 1/2 each, and each unequal pair has probability zero. Each possible record has one reconstruction. The two possible reconstructions remain distinct.

**What an individual may use.** If the available record only identifies a set T of fine results, the relevant state for a fixed subsequent device is the normalized sum Σᵥ∈T KᵥρKᵥ†. A future calibrated answer is certain exactly when that state is supported on its eigenspace. Giving someone the hidden fine index can turn an uncertain prediction into an apparently certain one. Conditioning on an existing classical record also differs from coherently reversing a measurement interaction.

**Time.** Composing a device with any outcome-controlled subsequent instrument preserves the earlier probability when the later result is summed out. A retained positive prefix has a supported continuation. A nonselective Lüders intervention sends an observable X to Σ PₐXPₐ, which equals X exactly when it commutes with every Pₐ. The regression suite computes that an intervening Z measurement changes the probability of a plus-X result on the plus state from 1 to 1/2. Removing an intervention from a protocol differs from ignoring the result of a performed intervention. When two sharp measurements commute, their two Lüders branch products coincide after swapping the outcome labels. This is a local step toward independence from time ordering.

**Why one context matters.** In each of three separate experiments, output a fair bit and its complement. Label the pairs AB, BC and CA. Every single label is fair wherever it appears. Yet no three binary values can disagree on all three edges. The fair-opposite circuit and the Boolean check below expose the mistake in pasting together separately generated records. They make no claim of a contextuality experiment with independently verified equivalent implementations.

## 3. Can the dynamics select one result?

A law for a distribution and a map returning one value in each run face different symmetry tests. Let a group act on experimental contexts and on outcome labels. Require the allowed outcomes to transform with the context. A deterministic, equivariant, supported selector exists exactly when each context has a supported outcome fixed by every transformation that leaves that context unchanged. This exact test is called the stabilizer criterion here. The unrestricted existence proof uses classical choice over orbits. It gives no general measurable or computable algorithm.

For a physical application, the Lean theorem requires unitary transformations of the input and branch operators together with consistent relabeling. It proves the probability transformation law. A balanced qubit with a Z readout then gives a concrete obstruction. Swapping the basis and the bit labels preserves the prepared density and the instrument. Each bit has probability 1/2 and neither bit is fixed. A universal deterministic selector whose only arguments are that density and that labeled instrument cannot obey the stipulated covariance.

The obstruction has a precise scope. Covariance of each selected result is an extra requirement. A fresh random variable, extra initial conditions, a distinguished physical reference frame or an explicitly asymmetric rule changes the problem. A constant program that returns the first label can choose a supported bit in this example. Its outputs break the symmetry and repeated use under identical inputs fails to reproduce the two Born weights. The result neither singles out an interpretation of quantum mechanics nor rules out deterministic completions with additional data.

Any proposed extra variable λ should come with its state space, preparation law, transformation law, location, admissible inputs, evolution, and operational readout. Prove the marginal Born statistics and the joint correlations under changes of settings. A variable defined as the selected answer simply restates the target. If two candidate mechanisms agree on every allowed intervention, formalize that equivalence and state what is unidentifiable.

## 4. Assumptions to attack first

| Assumption or boundary | Red-team test | Deliverable |
| --- | --- | --- |
| One jointly readable output space | Give separate, context-dependent devices the same single-pointer histograms. Attempt to combine them without a common experiment. | A counterexample or a compatibility theorem with the missing conditions. |
| Sharp reference and correct event identification | Replace one pointer's target by a rotated or unsharp observable, or compare two distinct trials carrying identical labels. | The weakest replacement for calibration that still controls disagreement. |
| All eigenspaces tested in the joint apparatus | Restrict calibration to one input, one basis in a degenerate subspace, or a device tested with the other pointer disconnected. | State exactly which restrictions suffice. A spanning set within each eigenspace should suffice by linearity. |
| Same preparation and device across arms | Allow bounded drift, protocol leakage, dark counts and selective loss separately. | A worst-case region in observable rates with a separate parameter for each deviation. |
| Classical records are retained | Erase a probe coherently, discard an unread record, and later read it. Keep the circuits distinct. | A theorem identifying the exact operation that invalidates reconstruction or changes a later statistic. |
| Coverage and information access | Hide an event from every reader, then entangle it with visible events or constrain it by a conservation law. | A necessary and sufficient separation condition on the spectral support. |
| Outcome labels equal physical facts | Refine one Kraus operator into multiple proportional rows, rotate an unread environment basis, or use a degenerate pointer. | A proof stating which conclusions survive equivalent representations of the same instrument. |
| Covariance of the selector | Adjoin an asymmetric preparation token and then a symmetric random seed. Compare the induced laws and individual outputs. | A minimal extra resource for selection, with an explicit impossibility theorem when it is absent. |

### Required regression behavior

1. Repeated Z on the plus state gives half the weight to each matching pair. Neither mismatched pair is supported. Fair but opposite pointers on the same input demonstrate why matching histograms alone fail.
2. Test both directions of the sharp joint-recordability criterion, including degenerate projections, zero projections, duplicate questions, an empty family, and residual spaces of different dimensions.
3. Retain a prefix and vary the next device adaptively. Trace out its result and recover the prefix law. Remove the intervention itself and exhibit an incompatible measurement for which a later law changes.
4. Give one recipient a single fine record and another the union of both possible records. The second Z result is predictable from the first fine record and unpredictable from the union.
5. Test both singular faces of the four-rate region, a strict interior point, a point that violates only one constraint, and both signs of b − a. Verify both the reconstructed isometry and the inequalities on its rates.
6. Break each proposed new premise individually. Preserve every counterexample as a named theorem. Check theorem dependencies after pruning and look for vacuous implications, empty domains, and equivalent assumptions hidden behind a definition.

## 5. Reproduction map

The original experiment is reproduced by the modules below. The [current audit](../../../formal/ddf-lean/README.md) supplies the inventory of the full production project. The [panel extension](joint-records.md) adds the calibration contrast, joint criterion and noisy counterexamples.

Run the commands in native PowerShell from the repository root. The last two commands perform the project-wide checks. They include other registered layers and take longer than the focused build.

```powershell
Set-Location -LiteralPath research/formal/ddf-lean
lake --no-cache build DDF.FormalTests.QuantumHistoryChecks DDF.UnifiedReality.QuantumAndRelativity.JointRecordCuts DDF.UnifiedReality.QuantumAndRelativity.SignedRecordCells
lake --no-cache env lean DDF/FormalTests/QuantumHistoryChecks.lean
lake --no-cache build DDF.Audit ddf_audit
lake --no-cache env .lake/build/bin/ddf_audit.exe
```

The focused suite imports all six research modules. Each new module rejects dependencies outside Lean's standard foundation of `propext`, `Classical.choice` and `Quot.sound`. Check the mathematical premises in the signatures and definitions separately. The axiom audit cannot decide whether an apparatus satisfies them.

| Lean source | Proofs to inspect first |
| --- | --- |
| [QuantumRecordAgreement](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/QuantumRecordAgreement.lean) | `Device.calibration_iff`, `Device.Calibrated.agreement`, `Device.recordable_iff`, `Device.same_history_law`, `Device.prefix_consistency` |
| [QuantumHistoryDynamics](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/QuantumHistoryDynamics.lean) | `one_reconstruction`, `history_support_iff`, `unique_prediction_iff`, `personal_completion_iff`, `personal_future_iff`, `pinch_fixed_iff` |
| [QuantumHistorySelection](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/QuantumHistorySelection.lean) | `selector_iff`, `physical_selector_iff`, `balanced_symmetry`, `no_natural_choice` |
| [QuantumRecordNoise](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/QuantumRecordNoise.lean) | `quadratic_bound`, `incoherent_bound`, `Tight.attainable` |
| [QuantumRecordRegion](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/QuantumRecordRegion.lean) | `necessary`, `Realization.factor`, `Realization.machine`, `realizable_iff`, `phase_control`, `extremal_prediction`, `phase_interval_iff` |
| [QuantumHistoryAtlas](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/QuantumHistoryAtlas.lean) | `addressed_iff`, `two_shared_answers`, `sharp_envelope`, `quantum_history_master` and eight named proof dependencies |
| [QuantumHistoryChecks](../../../formal/ddf-lean/DDF/FormalTests/QuantumHistoryChecks.lean) | `reconstruction_without_selection`, `fair_but_opposite`, `incompatible`, `access_changes_certainty`, `coherent_excess`, `phase_prediction`, `unit_disagreement_exception`, `four_rate_reduction` |

The [One Reality dependency check](../../../formal/ddf-lean/DDF/UnifiedReality/CrossLayerSpine/OneRealityIntersection.lean) covers the eight new transfers through the sharp two-rate envelope and the symmetry and reconstruction results. The four-rate refinement is exported by the UnifiedReality umbrella and checked by the formal tests. It has its own proofs and is outside that eight-transfer list.

Use the following after the focused build to check the signatures, logical dependencies and five additional examples. The last two isolate the difference between reordering commuting operations and trying to combine incompatible records from different experimental settings.

```powershell
$OutputEncoding = [Text.UTF8Encoding]::new()
@'
import DDF.FormalTests.QuantumHistoryChecks
import DDF.UnifiedReality.QuantumAndRelativity.SignedRecordCells
import DDF.UnifiedReality.QuantumAndRelativity.JointRecordCuts
#check DDF.UnifiedReality.QuantumAndRelativity.SignedRecordCells.signed_iff
#check DDF.UnifiedReality.QuantumAndRelativity.JointRecordCuts.panel_iff
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion
open DDF.UnifiedReality.QuantumAndRelativity.QuantumHistoryDynamics
example (r : ℝ) :
    Region (1/10) (3/10) (1/2) r ↔ 2/25 ≤ r ∧ r ≤ 7/25 := by
  rw [phase_interval_iff (by norm_num) (by norm_num)]
  norm_num

example (a b r : ℝ) (h : Region a b 0 r) : a = b := by
  have k := h.2.2.2
  nlinarith [sq_nonneg (b-a)]

example (d r : ℝ) (h : Region 0 0 d r) : d = 0 := by
  have k := h.2.2.1
  nlinarith [h.1.1, mul_nonneg (sub_nonneg.mpr h.1.2) h.2.1.1]
open DDF.Physics.QuantumCore
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement

example {S A B : Type} [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]
    (P : ProjectiveMeasurement S A) (Q : ProjectiveMeasurement S B)
    (c : ∀ a b, Commute (P.proj a) (Q.proj b)) (a : A) (b : B) :
    ((Device.measure P).follow (fun _ => Device.measure Q)).K (a,b) =
      ((Device.measure Q).follow (fun _ => Device.measure P)).K (b,a) :=
  (c a b).eq.symm

example : ¬ ∃ x y z : Bool, x ≠ y ∧ y ≠ z ∧ z ≠ x := by decide
#check necessary
#check realizable_iff
#check unique_prediction_iff
#check personal_future_iff
#print axioms realizable_iff
#print axioms DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection.no_natural_choice
#print axioms DDF.FormalTests.QuantumHistoryChecks.phase_prediction
'@ | lake --no-cache env lean --stdin
```

## 6. Research program

### Workstream A. Verify the four-rate theorem independently

Start from the three experimental protocols and derive the feasible region without using `Region` as an assumption. Use an operator proof and an independent optimization over positive effects. Compare the projection onto (a,b,d) with the Gram matrix of three unit vectors. Check whether known error-tradeoff or temporal-correlation results already imply the four-rate characterization, the fixed-source converse and the singular faces. A correspondence proof to an existing result is valuable. Do not claim priority from a keyword search.

[OneHistoryQuantumContinuity](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/OneHistoryQuantumContinuity.lean) now proves four real rows suffice for a pair, and four are necessary in the strict interior for the specified real rank-one model. Complex phase allows two at the center. Distinguish a classical label, a Kraus row and a residual dimension before comparing minima. For a larger panel, classify which signed cells can share a row and determine when the four-row construction per cell can be reduced.

### Workstream B. Turn the bounds into robust physical tests

Derive confidence regions for the multinomial counts and formalize a rejection rule with a stated false-positive rate. Then replace exact sameness of the device across arms with an independently bounded distance between quantum channels. Price preparation error, phase misalignment and outcome-dependent losses separately. Include classical models with an invasive reference operation and memory of the protocol. Establish which checks distinguish coherence from drift, ordinary disturbance or postselection. A violation of d ≤ a + b cannot by itself certify quantumness against arbitrary contextual classical devices.

The [joint panel study](joint-records.md) answers the simultaneous realization question. Three readers suffice for a failure of pairwise feasibility to imply joint feasibility. The general signed-cell theorem includes a common-instrument construction even with ordinary noise. Next, specify only some measured pairs. Compare the best implied bound for a missing edge against its eventual observation, with preparation and measurement uncertainty included.

### Workstream C. Derive stable records from local interactions

The present instrument model starts with a jointly readable classical outcome interface. Remove that interface from the input of the next theorem. Begin with a prepared state, local Hamiltonians, separated memory systems and specified readout operations. Derive when disjoint fragments carry redundant, stable information about the same sharp or approximately sharp variable. Obtain an explicit error bound from interaction strength, initial correlations, fragment separation and elapsed time. Determine whether redundant evidence picks a unique observable algebra up to coarse graining. Construct two inequivalent algebras whenever it fails to do so.

Use [QuantumCore](../../../formal/ddf-lean/DDF/Physics/QuantumCore.lean), [the measurement circuits](../../../formal/ddf-lean/DDF/Physics/QuantumDecoherenceAndMeasurement.lean), [the Physlib bridge](../../../formal/ddf-lean/DDF/Groundings/PhyslibQuantumMechanicsBridge.lean) and [the reversible record model](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/QuantumPersonalRecords.lean). Re-use the unitary orbit and basis-independence results. Separate inability to access a record from physical destruction of its coherence. Ask whether the phase test bounds the amount of distinguishing information outside coherent control. Require a countermodel with an inaccessible but reversible environment.

### Workstream D. Replace the global clock by a causal network

Use [CausalAccess](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/CausalAccess.lean) to specify where a record can be copied or compared. Assign local instruments to a finite causal partial order. Derive commutation of spacelike operations from their physical support in the model. Prove that any two linear extensions of the same causal network have identical observable laws by swapping adjacent incomparable operations. Establish compatibility of restrictions to every causally closed subnetwork. Show why discarding a performed measurement and deleting it from the network are different operations.

Then seek a countable extension theorem with explicit measurability and consistency hypotheses. A measure on paths does not identify its realized sample. Preserve contextuality by considering only interventions in the protocol. Test every extension against [the Bell module](../../../formal/ddf-lean/DDF/Physics/QuantumEntanglementAndBellInequality.lean) and [singlet side information](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/SingletSideInformation.lean). A construction that assigns local answers to all counterfactual settings and contradicts the proven singlet statistics fails even if all of its observed overlaps agree.

### Workstream E. Determine what individual records identify

Define an information set from the records physically accessible to a given recipient at a given event. Derive its conditional density and the strongest predictions that survive every refinement of unobserved data. Identify when pooling information determines an outcome that neither recipient could predict alone. Prove a common-record theorem for recipients with different private information. Allow different posterior probabilities before evidence exchange. Equality of the recorded value alone does not establish equality of the recipients' entire states of information.

Use [the support and coverage results](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PersonalActuality.lean) and [causal identification](../../../formal/ddf-lean/DDF/Interop/CausalDoCalculusAndIdentifiability.lean) to distinguish conditioning on a tag from intervening on it. A proposed predictive tag must beat a fully specified baseline out of sample, preserve the required marginals under setting changes, and have an admissible route to the data it uses. Prove an impossibility or a sharp gain bound for every excluded input. A tag that merely renames the observed answer provides no prior information.

### Workstream F. The long shot

**Derive a causal, representation-independent probability law on compatible local record histories from microscopic evolution, then determine whether anything beyond that law can select one history in an empirically identifiable way.**

The ambitious version would explain why stable records emerge, why different recipients can assemble one past where their evidence overlaps, which facts remain underdetermined at each location, and whether an additional law of individual outcomes has observable content. Split the target into four obligations.

1. **Emergence.** Construct the record algebra and its persistence timescale from dynamics. No primitive list of classical outcomes, globally preferred basis, distinguished decomposition of the environment, or universal time slicing may enter unnoticed.
2. **Consistency.** Obtain the accessible joint laws from the same local dynamics. Derive independence from the ordering of spacelike operations, stability under harmless record refinements and quantitative failure bounds for imperfect copies. Recover the finite four-rate theorem as a special case.
3. **Selection.** Classify deterministic and stochastic extensions under physical symmetries, measurable dependence, locality assumptions and the observed quantum correlations. First prove the weakest extra structure necessary to evade the qubit symmetry obstruction. Test whether it also suffices for sequential and entangled experiments.
4. **Identification.** Either give a controlled intervention with an observable distribution that differs from standard quantum predictions, or prove that all admissible extensions agree on the accessible experiment class. In the second case, report the equivalence class and its limits. A unique inferred record, a unique law and a unique actual sample remain logically distinct.

The strongest negative outcome would be a theorem showing that an entire class of extra mechanisms is invisible to every admissible observer, with an exact description of which added access would change that. The strongest positive outcome would be a reproducible quantitative departure with independent calibration, competing physical explanations bounded, and a mechanism already specified before the test.

## 7. Related primary work and review standard

Use these papers to test overlap and assumptions. None is asserted to establish the complete four-rate result in the form above.

- [Ozawa, Intersubjectivity and value reproducibility of outcomes of quantum measurements](https://arxiv.org/abs/1911.10893). Compare the measurement and agreement hypotheses to the separate calibration tests used here.
- [Heinosaari and Wolf, Non-disturbing quantum measurements](https://arxiv.org/abs/1005.5659). Check the exact role of sharpness before extending any commutation claim to general measurements.
- [Branciard, Deriving tight error-trade-off relations for approximate joint measurements of incompatible quantum observables](https://arxiv.org/abs/1312.1857). Translate the error definitions and equality cases explicitly before comparing curves.
- [Budroni, Moroder, Kleinmann and Gühne, Bounding temporal quantum correlations](https://arxiv.org/abs/1302.6223). Compare sequential measurement constraints, Gram representations and dimension requirements.
- [Riedel, Zurek and Zwolak, The Objective Past of a Quantum Universe](https://arxiv.org/abs/1312.0331). Compare redundancy of records with consistency of histories and with the stronger assumption of a readable joint output.
- [Bong and colleagues, A strong no-go theorem on the Wigner’s friend paradox](https://arxiv.org/abs/1907.05607). Audit exactly which locality, choice and observed-event assumptions a proposed global history would require.

**Return package.** For every major claim, return the Lean declaration, a short independent mathematical derivation, the operational meaning of each hypothesis, a realization at the boundary, and a counterexample after removing a load-bearing premise. Use a separate reviewer who starts from the protocols before reading the construction. Report any discrepancy between the independent derivation and the Lean statement. Separate proven results, numerical evidence, literature overlap, laboratory evidence and conjectures in the final assessment.
