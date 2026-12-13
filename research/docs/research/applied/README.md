# Applied research

What changes when someone uses a proposed tool? A team may write down the right reason for a correction, send it to the right office and still leave a learner unable to collect a certificate. Each step takes different evidence. The [three applied tracks](https://systemstheology.com/research/) share that question while keeping their own sources, comparisons and outcomes.

**Start with a study.** The [CRM pilot protocol](crm-empirical-pilot-protocol.md) specifies the proposed human comparisons. [When a rule travels](transfer.md) uses existing records to show how a pooled result can reverse and gives a test for new settings. [Reproduce the checks](#reproduce-the-checks) from the research directory.

## Healthy Churches & Historic Practice

When a congregation transfers a commitment, how would its members know whether the receiving office can honor it? Read DDF v3 Chapter 19 with the church field guide's source ledger. The ledger separates early witnesses to Christian practice from contemporary evidence about particular organizations. The Truthful Communion ledger records which applications still need testing.

| Evidence | What it contributes | What would test the next claim |
| :-- | :-- | :-- |
| Historical and practical | The church ledger describes a transfer in terms of the person owed, the obligation, explicit acceptance and usable capacity. | Compare what a sending church recorded with what a receiving office could actually do at the agreed date. |
| Formal counterexample | [Formation and CRM](../../../formal/ddf-lean/DDF/FormationAndCRM.lean), `approved_remedy_can_still_be_unreceived`, separates approval from receipt. | In fictional cases vary actual access while keeping the approval intact. Check that the proposed action changes only when the route fails. |
| Development cases | [M02 and M04](../../../studies/crm-pilot/matched-challenges.json) distinguish evidence of a diversion from an allegation, and silence from a functioning channel. | In new cases test both premature action and missed action. A decline in reports alone cannot establish improvement. |

**Proposed comparison.** Give two teams the same commitments and time. One must link each obligation to the office that accepted it and the resources it received. The other may link freely. Have independent reviewers verify whether the named office can act. A later delivery study would check fulfillment by the promised date, including uncompleted transfers. Historical fidelity and delivery are separate judgments.

## Mind, Conversion & Genuine Healing

The CRM source ledger and DDF v3 Chapter 11 distinguish nineteen published component estimates across six syntheses from the untested workflow. An independent reader might agree on what happened and still disagree about who should correct it.

| Evidence | What is available | What remains open |
| :-- | :-- | :-- |
| Construct development | [Twelve fictional cases](../../../studies/crm-pilot/development-cases.json) include an unverified alarm (DEV09) and a calm response to contradictory evidence (DEV12). | Study 1 asks whether independent readers distinguish expectation, meaning and evidence. The [manual comparison](crm-empirical-pilot-protocol.md#using-the-earlier-case-material) explains why old fields need fresh coding. |
| Formal and simulated | The [validation harness](../../../tools/crm_validation/README.md) tests matched controls, formation dynamics, selection effects and two-channel models. Its final section explores power. | The [five research proposals](../../../tools/crm_validation/preregistration_protocol.md) separate the two-channel and warmth/truth tests as P4 and P5. Their numbering differs from the harness sections and the three human studies. |
| Prospective comparison | [Two equally structured forms](../../../studies/crm-pilot/workflow-forms.md) allow linking (O) or require recording warranted dependencies (L). | Study 2 estimates the assigned L minus O difference in cases with any wrong-target intervention. Lower is better. All six protections must pass. Study 3 separately tests delivery and persistence. |

**Current status.** The public [packet](../../../studies/crm-pilot/README.md) has five matched families, two factual states and two fact orders per family. Its 20 renderings are teaching materials. The three response sheets contain zero observations. The 56-team illustration in §8.1 of the protocol concerns another endpoint and assumes a particular covariance structure. It cannot fill the open sample-size field for Study 2.

## Households, Science, Craft & Public Life

How can a teacher recognize a learner's own reasoning when a tool helps communicate it? The household ledger and DDF v3 Chapter 23 supply the educational question. An older inquiry chapter and its working forms preserve proposals for classroom transfer, engineering comparisons and household delivery.

| Evidence | What changes | What to measure |
| :-- | :-- | :-- |
| Fictional cases | In M03, the same answer can express the learner's reasoning or a tool's unexamined output. In M05, authority to correct a record moves between roles. | Ask for another accessible demonstration only when needed. Check attribution separately from the ability to issue the certificate. |
| Completed synthetic experiment | [Five training methods](../../../studies/model-repair/summary.csv) classify shapes while background associations vary. | [Matched pairs](transfer.md#synthetic-repair) show how often only one rendering is classified correctly. Foreground geometry stays fixed while pixel noise and background vary. |
| Retrospective observations | [Archived heart records](../../../tools/empirical_benchmarks/results_k_per_041_uci_heart.json) allow different rules to be scored against the same recorded labels. | [Site rotation](transfer.md#site-rotation) reveals how often a choice based on two sites fails at the third. The costs are assigned by the benchmark. |

**Proposed comparison.** Keep the communication aid available and vary who selected the reasoning. Include a new problem of comparable difficulty. Check independently whether the learner can explain the next step and whether the evaluator credits work accurately. Count both needless repetition and unearned credit. Neither classifier results nor hospital records establish an educational effect.

## Reproduce the checks

Use native PowerShell in `research`. These commands use the Python standard library and leave the original evidence in place.

```powershell
python -B studies/crm-pilot/audit_materials.py
python -B -m unittest tools.crm_validation.test_crm_validation.TestCRMValidationHarness.test_pillar1_five_axis_matched_challenge_rejects_sycophant_and_ood -v
python -B -m tools.research_applied.transfer
python -B -m unittest discover -s tools/research_applied -v
```

The first command checks the packet and 32 facts-only exports. The second exercises the original simulated contrast. The [analysis](../../../tools/research_applied/transfer.py) matches the simulation grid to the case IDs, reconstructs paired counts from the synthetic archive and replays three fixed heart rules from local rows. It checks the relevant archived hashes, permitting LF or CRLF text checkouts. It does not retrain models, download data or rewrite the original result files. The [tests](../../../tools/research_applied/test_transfer.py) include stable errors, ties and empty disagreement groups.

For earlier source contacts and the distinction between historical records and new proposals, consult the 43-chapter research index. The current v3 working forms govern the book's present use of these comparisons.
