# One history, many witnesses

[Twenty studies](README.md) · [Six proofs](Bridges.lean) · [Shared evidence](DDF/Explorations/SharedEvidence.lean)

## Start with a promise

Yesterday one person made a promise. Today two people remember making it.
Each remembers the room, the exact exchange, and the relief on the other
person's face. Each is sincerely prepared to honor it. Which one promised?

One tempting experiment is to ask more questions of the two claimants.
Suppose every additional answer can be copied too. Another is to examine
the lives of *other people*. Their evidence may place independent limits
on who could be whom. The first new result in this manuscript proves there
are cases where that works. In the worked example the uncertain person's
own list never changes, everyone on both sides has multiple candidates,
no complete assignment is unique, and yet a single link is forced.

Now let the candidate histories depend on a quantum record. Perhaps a
continuation can be excluded because accepting it would give two different
people the same sole successor. Does that explain a unique observed answer?
It depends where the exclusion falls. Discarding an entire outcome with
positive Born weight changes a testable prediction. Discarding some hidden
completions can leave every measured frequency intact. And a completion
chosen after seeing the answer can fail to exist as one assignment made
in advance. The final bridge proves all three distinctions.

**My recommendation.** Give DDF a stronger theory of information access,
then join it to personal continuity and quantum records. Make every proposed
account answer four questions separately.

1. Which physical records can actually be produced and read together?
2. Which differences can a particular participant learn, by which time,
   after which earlier interventions and through which intermediaries?
3. Which earlier acts belong to which later individuals across all
   admissible assignments, and what independent evidence licenses the links?
4. Which condition, if any, selects what actually happens? Check what that
   condition would do to the distribution of observable outcomes.

A proof of the first three can leave the fourth open. That is the present
state of this investigation. The strongest result here puts a measurable
price on one proposed kind of answer to the fourth.

## How to use this document

Each study gives its assumptions and objections. The [proofs connecting the studies](Bridges.lean) import three of them directly. Follow the [study map](#study-map) to read the other arguments in their own context.

* For the quickest scientific review, read the six results below and go
  directly to `HistoryCost.born_cost`, `HistoryCost.least_cost`,
  `HistoryCost.refinement_iff` and `HistoryCost.after_is_weaker_than_before`.
* For the access problem, read Q03, Q04, Q06, Q12, Q14, Q16 and Q18, then
  `SharedEvidence.timely_iff` and `DynamicAccess.reachable_iff`.
* For continuity and judgment, read Q05, Q08, Q12, Q18, Q19 and Q20, then
  `Continuity.required_iff_tight`. Try the five-person example by hand.
* For divine action, read Q01, Q07, Q09, Q10, Q11, Q15 and Q17. Compare the
  two conditions in `PublicChoice.common_action_iff` with the consistency
  test in `Exchange.unique_extension_iff`.
## Reading key and Rule 2

A **textual observation** concerns what a passage says, the order in which
events are narrated and the differences between narrators and participants.
A **reading** proposes how these details belong together. A **bridge premise**
relates the reading to a mathematical object or experiment. A **theorem**
establishes an implication inside the chosen model. A **physical hypothesis**
needs independently defensible conditions of application and a possible
observation that would count against it. The distinctions apply even when
the reading is spiritually compelling.

Rule 2 of systems theology, No Smuggled Premises, is especially important
at the transitions between those levels. A predicate named "original" can
be a legitimate unknown. Setting it to the preferred branch and calling the
subsequent proof a derivation of uniqueness would beg the question. Similarly,
a world index in a formal state does not itself supply a human observer with
a way to inspect the world. A statement about the same calibrated physical
instrument has no automatic application to a person's private experience.

For every proposed result, record which part is a definition, which part
comes from Scripture, which assumption came from physics, which auxiliary
condition was added for tractability, and which conclusion surprised the
investigator. Remove each contentious premise in turn. Seek an explicit
rival that preserves everything still observable. A well-constructed rival
is often the most informative result.

## Six additional results and the decisions they change

### I. Other lives can resolve a question about my identity

[Open the argument in Lean](Bridges.lean#L30)

Start with earlier individuals 0 through 4 and possible later claimants
0 through 5. Imagine that evidence rules certain continuations out. These
are candidate lists, never statements that someone really is the original.

Earlier person       Case A               Case B
0                    {0,1}                {0,2}
1                    {0,1}                {0,2}
2                    {1,2}                {1,2}
3 and 4, each         {1,2,3,4,5}          {1,2,3,4,5}

Assume each earlier individual survives in the later population and that the
listed individuals are numerically distinct at their respective times.
Identity is an equivalence relation. There is room for an additional arrival.
In A the first two people exhaust 0 and 1. Earlier person 2 must continue as
2. In B the first two exhaust 0 and 2. Earlier person 2 must continue as 1.
The first two people can still exchange places. Neither the third person's
own records nor a demand for a unique complete matching explains this result.

The proof uses DDF's existing Hall allocation theorem. Given at least one
account, a link is forced exactly when a finite group of earlier individuals
has just enough candidates and only that individual within the group has
access to that particular candidate. This supplies a short, independently
checkable reason for the link. First test existence. An impossible family
of demands would make a universal statement over accounts vacuous.

**What could defeat the application?** Survival could fail. A supposed
distinct person could be two descriptions of one person. An omitted claimant
could dissolve the bottleneck. A model of fission might treat psychological
descent as a relation different from numerical identity. The new mathematics
locates the burden of proof for each response. It does not resolve those
premises by counting.

### II. The exact access test uses reachable pasts

[Open the argument in Lean](Bridges.lean#L219)

In the Wave 5 witness used by Q16, a projection of the raw temporal state
recovers any date assigned to the world. That establishes mathematical
recoverability. To ask about human knowledge one needs the operations a
human can perform. Read the actual statement of `raw_state_decodes_every_date`
before concluding the main theory commits a contradiction.

Q16 gives a sufficient condition for a hidden distinction to stay hidden
during feedback. The new converse checks only the next observable reply
after histories reachable in one of the two candidate worlds. If all those
replies agree up to the budget, every adaptive policy has the same transcript.
If one fails, a policy can expose the difference. There is no requirement to
agree after an impossible past. Timing, omissions and the effects of previous
choices belong in the record whenever a participant can perceive them.

One test has differing rules after a prior true answer. A first true answer
is impossible there, so the difference remains invisible. In the other test
all isolated first answers agree and the second question reveals the bit.
Both counterexamples need just one available question. The key operation
is remembering what already happened.

### III. Acting safely from a partial record

[Open the argument in Lean](Bridges.lean#L357)

For each available report, intersect the actions permitted by every world
that can produce it. The same action must also be fixed by every relabeling
that leaves that report unchanged, if the rule is required to be equivariant.
These two conditions together are necessary and sufficient for such a
deterministic rule. Any pair of three worlds can share an answer while
their common intersection is empty. Naming a unique worthy actor adds no
discriminating information when that credential does not change the actions.

This is a worst-case guarantee for a rule using accessible evidence.
An actor with more information, an intention which changes what is admissible,
or a policy allowed to take a risk faces a different problem.

### IV. A global obstruction missed by every single comparison

[Open the argument in Lean](Bridges.lean#L423)

DDF already verifies an exchange symmetry of a balanced qubit instrument.
Consider a proposed additional record. Join two possible records when a
specified exchange of the two labels relates them. A deterministic selected
label must flip across each such edge if the rule respects that exchange.

Keeping an ordered pair of distinct elements of {0,1,2} allows a consistent
orientation by comparing the two entries. Now keep only the first entry.
Every paired record still changes under reversal. Yet the reduced graph
contains 0 to 1 to 2 to 0. Flipping three times would reverse the answer at
the original record. No consistent rule exists. Losing information can
create a contradiction even when it hides none of the direct differences.

In general a rule exists exactly when there is no odd closed walk. With
earlier binary commitments, every pair of commitments must additionally
agree along every connecting walk. A unique rule exists exactly when those
conditions hold and every connected component contains a commitment. See
`orientation_iff`, `forgetful_triangle`, `extend_iff` and
`unique_extension_iff`. This is graph two-coloring with prescribed values.
This result identifies what a historical commitment would need to supply. Installing a preferred answer at one
vertex per component without an independent cause would be circular.

### V. Partial private disclosure has a sharp physical limit

[Open the argument in Lean](Bridges.lean#L675)

Imagine a balanced two-path experiment with one physical reader. It can
say left, right or "I cannot tell." Let a be the fraction of trials with
an answer, e the fraction of ALL trials with a wrong answer, and V the
unconditional fringe visibility. The readout frequencies come from the two
single-arm calibrations with equal weights. The normalized tag states and
the readout device must be held fixed across the relevant comparisons.

0 ≤ e ≤ a ≤ 1
0 ≤ V ≤ 1 - a + 2 sqrt(a - e) sqrt(e)

This entire region is attainable as the preparations and residual tags
vary in this model. The upper bound also applies to arbitrary finite
readout instruments with those three outputs. When every actual answer
is right, V + a ≤ 1. Perfect reports on ten percent of trials are possible
with visibility 0.90. At 0.91 the same claim fails. A legible name common
to both alternatives can coexist with full visibility.

This addresses a serious loophole in the claim that a private observer
might know the path only sometimes. A private *physical* record still faces
a quantitative bound. A theory of divine knowledge that never creates such
a path tag does not satisfy the input assumptions. The same goes for a
private name whose content has no independently calibrated relation to the
path. Related work on state discrimination is cited in Bridge V. No claim
of priority for the physical frontier is made.

### VI. The probability cost of selecting by identity

[Open the argument in Lean](Bridges.lean#L866)

Consider a recorded outcome w with Born law p. For each such outcome ask
whether there is at least one admissible account of who continues. Let L be
the total probability of the outcomes that admit none. The minimum total
variation distance from p to a law supported entirely on admissible records
is exactly L if an admissible record exists. The optimizing law is a
mathematical redistribution. An actual instrument may satisfy tighter
constraints. When no record is admissible there is no such law.

Now allow each earlier person a separately calibrated report of the same
sharp observable on one device. The reports are not assumed to agree.
DDF's calibration theorem makes disagreement have zero Born weight. Give
each earlier person a candidate list determined by their report. The loss
is precisely the Born weight of the values for which some finite group has
too few possible successors. Internal refinements of that instrument's
pointer make no difference to this calculation. `imperfect` gives a separate
error bound for two imperfect binary readers.

In the smallest example the balanced output is a fair bit. One outcome
leaves each of two earlier people a nonempty list containing only the same
one possible successor. The other gives both people two slots. If distinct
identity and survival are maintained, only the second outcome admits a joint
account. The price of making it the only observed outcome is exactly 1/2 in
total variation. A locally plausible account has just made a testable error.

There is a more promising possibility. Remove hidden refinements while
leaving an admissible one above every positive record. A joint probability
table preserving the visible law exists exactly then, for finite hidden
spaces. `refinement_iff` proves it. It can still depend on knowing the later
record. `after_is_weaker_than_before` uses the five-person example to show
that both positive outcomes can have accounts while no single earlier
assignment fits both. A construction by conditioning on a later answer
does not explain which answer occurred.

**The research choice.** Pursue the origin of admissible relations and the
time at which a decision may depend on them. Require a comparison with the
original probability law before treating a reduction in possible histories
as progress toward a physical theory.

## Study map

Each question links to the Lean source. Start with the named declarations, then vary the weakest premise or try the suggested counterexample.

### Encounter and personal access

**[Q01](DDF/Explorations/Q01/Study.lean)** Matthew 18. Can something real belong to the gathering?
Start with `third_register_boundary` and `restitution_without_access`.
Replace an unreachable Bell-state correlation with a controllable small
discrepancy. Bound recovery without contacting the other participant.
Keep the physical recovery problem and the consent problem distinct.

**[Q02](DDF/Explorations/Q02/Study.lean)** Acts 2. What could a microphone have preserved?
`array_threshold` identifies an extra pickup that can separate two
sources. `no_noise_margin` punishes arbitrary closeness to a vocabulary
boundary. Fix the speech categories from independent samples, swap seats,
replay a recording to a new listener and determine what survives.

**[Q03](DDF/Explorations/Q03/Study.lean)** Numbers 22 and 2 Kings 6. Can a reflection bypass selective sight?
`recovery_iff` handles a common offset. Replace independent error boxes
with one correlated error set. Preserve an inaccessible direct view while
making a later, previously unconsidered comparison identify the cause.

**[Q04](DDF/Explorations/Q04/Study.lean)** Luke 24. What if one traveler recognized Jesus five minutes earlier?
`joint_delay_iff` and `no_trigger_readout` separate a causal trigger from
a scheduled ending. Add uncertainty in seat position and a missed public
acknowledgment. Test two people knowing separately against each knowing
that both know. Compare John 21 before making recognition a universal cause.

**[Q05](DDF/Explorations/Q05/Study.lean)** 2 Corinthians 12. Can there be a lifetime between heartbeats?
`cone_collapses` rules out treating unrestricted chains of causal contact
as personal identity. `travelling_clock_bound` requires a physical clock.
Model a sequence of fresh tasks with authenticated order. Compare genuine
duration, a compressed process and a single supplied memory. Identify
which observation would distinguish them without assuming a heavenly clock.

### Knowledge, providence and alternatives

**[Q06](DDF/Explorations/Q06/Study.lean)** Psalm 139. What does knowing a path require physically?
`physical_encoding_iff`, `calibration_iff` and Bridge V. Extend first to
unequal arm priors, then to a mixed environment. Averages conditioned
on receiving an answer should be reported alongside their coverage.
Specify which interference experiment remains possible after the readout.

**[Q07](DDF/Explorations/Q07/Study.lean)** 1 Samuel 23. What happened to the threatened betrayal at Keilah?
`no_literal_forecast_iff` exhibits feedback. Allow the warning to change
the citizens' choices too. Compare remaining, departing and suppressing
the message as three interventions. Keep independently supported shared
commitments when checking whether an apparent counterexample is possible.

**[Q08](DDF/Explorations/Q08/Study.lean)** Revelation 20. Who answers for a life if successors diverge?
`one_fork_compared` preserves the branch-indexed rival. Add earlier
promises one at a time. Use Bridge I to find a minimal group forcing a
link. Swap the moral outcomes while holding origin evidence fixed.
A rule that follows the preferred verdict has used the wrong evidence.

**[Q09](DDF/Explorations/Q09/Study.lean)** 2 Kings 20. Could prayer change the continuation?
`sharp_years` concerns a model's mean effect. Derive a narrower interval
from an independent restriction on prior authorization. Keep the causal
effect, the content of the divine reply and confidence in the report
distinct. Audit what would carry a memory across the proposed reset.

**[Q10](DDF/Explorations/Q10/Study.lean)** Revelation 5 and 6. Does opening the scroll select a history?
`credential_iff` and `memory_permits_larger_first` show two different
roles of past information. Try a prior obligation incurred before a
symmetric choice. Prove whether it supplies an orientation in Bridge IV.
Exchange names and roles. Allow simultaneous replies. Keep the Lamb's
already accomplished victory in view when specifying temporal order.

### Messengers, personal recognition and causal order

**[Q11](DDF/Explorations/Q11/Study.lean)** Luke 10 and Daniel 10. How fast could a messenger travel?
`help_can_be_hidden` and `three_thresholds_identify_finish`. Add a
second contested crossing. Ask when relief itself communicates a new
bit. Separate hearing, authorization, route availability, arrival and
report. No speed follows from the comparison with lightning alone.

**[Q12](DDF/Explorations/Q12/Study.lean)** Matthew 18 and Acts 12. Whom would an enduring commission follow?
`trace_recognition_iff` and `whole_history_without_finite_deadline`.
Identify why a uniform deadline fails in the delayed example. Specify
the topology independently before invoking `SharedEvidence.timely_iff`.
Distinguish membership in a protected group from naming the person.

**[Q13](DDF/Explorations/Q13/Study.lean)** Ezekiel 1 and Mark 5. How many agents are behind the behavior?
`wiring_iff` depends on fixed footprints and union of effects. Allow
one control to inhibit another. Give the sharp lower bound compatible
with incomplete probes. A controller count still needs a bridge to the
number of conscious subjects. The count of pigs is not that bridge.

**[Q14](DDF/Explorations/Q14/Study.lean)** 1 Samuel 28. What could establish that the speaker was Samuel?
`each_rival_testable_but_no_single_interview` and `credential_iff_no_relay`.
Give the questioner one interview and a deadline. Let the rival relay
a question or transfer an original credential. Model distinct access for
the narrator, the woman and Saul. Truthful recognition may outrun a
repeatable procedure for excluding every rival.

**[Q15](DDF/Explorations/Q15/Study.lean)** Exodus 33, 1 Kings 19 and Luke 9. Could one meeting span three times?
`robust_iff_preservesPast` quantifies over a broad class of forward laws.
Narrow it to independently reachable interactions. Can Moses remember a
later reply without any available action bringing that information back
to the choice that produced it? Compare fixed, multiple and absent
solutions. Internal consistency supplies no transport mechanism.

### Embodiment, freedom and restoration

**[Q16](DDF/Explorations/Q16/Study.lean)** Mark 13:32. Could visible guidance disclose the very hour?
`rolling_change_decodes_hour` and `DynamicAccess.first_leak`. Add real
observation windows and uncertainty about the calendar. Compare knowledge
at the time of speaking with later knowledge. Treat the reading of the
Son's human ignorance explicitly. Do not encode the conclusion by
deleting the date from the observer's type and ignoring other channels.

**[Q17](DDF/Explorations/Q17/Study.lean)** Romans 8. Can the Spirit express a concern before a chosen remedy?
`all_repeats_can_mislead` and `withdrawal_window`. Test a freely held
concern against a helper that learns the visible tests. Include a new
option, a real veto and a later change of mind. Repeated agreement cannot
alone establish authorship. Preserve the reading in which intercession
is the Spirit's own act for someone unable to form a petition.

**[Q18](DDF/Explorations/Q18/Study.lean)** Revelation 2:17. Can another know my new name?
`one_trace_beats_the_archive` and `perfect_readout_repeats`. Give both
candidates the same legible inscription. Ask separately who can repeat
it, who was addressed and who can tell that it was they. Try transferring
the one credential the model treats as decisive. Apply Bridge V only if
the content discriminates the physical alternatives being tested.

**[Q19](DDF/Explorations/Q19/Study.lean)** John 20, Isaiah 65 and Revelation 21. Why preserve the wounds?
`repair_by_changing_edges_iff` and `quiet_redress_iff`. Introduce a
harmful route that shares an indispensable edge with the only evidence
of a claim. Characterize when a protected channel can preserve the
attribution without renewing the alarm. Preserve distinct recipients
and test unequal losses. A survivor need not relive an injury to be owed redress.

**[Q20](DDF/Explorations/Q20/Study.lean)** Exodus 33 and 1 John 3. Could sight itself teach us to see?
`receive_iff` and `circular_offer`. Allow an encounter to consume a
prerequisite, and two gifts to interfere. Test which closure implications
survive. Distinguish one indivisible act from several dependent changes
in one moment. Preserve the difference between attaining every finite
demand and exhausting an infinite object in a single stage.

**[Synthesis](DDF/Explorations/SharedEvidence.lean)** Shared evidence across the studies
`panel_iff`, `two_agree` and `three_against_two`. Give a hundred witnesses
two common sources. Replace one shared origin with an independently
calibrated source. Determine which judgments change. The distinction
between certifying a particular agreement and resolving all possible
disagreements matters for any claim that a number of people suffices.
Statistical independence is not the premise here. Specify exactly
which groups can fail together.

## Open questions

### Access and intervention

Use `UnifiedReality.QuantumAndRelativity.CausalAccess` for possible physical influence,
`UnifiedReality.QuantumAndRelativity.PersonalActuality` for coverage and shared histories,
and the Q16 feedback model for available experiments. Put an explicit
interface between latent state, physically produced traces, withheld or
released parts, remembered experience, testimony and later comparison.

Require a time-indexed set of allowed actions and an update rule. Specify
the identity of the participant at the time of access. Include side
information already available. A missing reply counts as data only if the
recipient knows when to expect one. On a choice of experiments, evolve
the state actually produced by that choice. Do not pool hypothetical
records of incompatible instruments as though they had all been collected.

The first implementation target is to characterize the coarsest observation equivalence
preserved by all reachable future experiments. When sensors are exact,
start with `reachable_iff`. Then allow nondeterministic or probabilistic
answers. Compare equality of possible replies, equality of their laws,
and worst-case confidential information. A policy that keeps the probability
of each individual observation fixed can still change joint correlations.

Acceptance test. An irrelevant change after an impossible prefix must not
trigger a leak. A calendar transition or a missed reply that reveals a
secret after repeated queries must trigger one. A model with one hidden
bit recorded only in a pairwise correlation must pass the single-channel
test and fail the combined test. Register which operations would make the
pair jointly available.

### Evidence for personal continuity

Connect `Reality.TimeCausationAndPersistence` and
`Theology.NewCreationResurrectionAndContinuity` to a procedure that
constructs candidate links from independently specified evidence. Start
by distinguishing causal ancestry, evidence of remembering, rightful
ownership, and numerical identity. A witness may have access to only one.

Run three versions. In one, every earlier person continues. In another,
survival is uncertain and some are absent. In the third, two legitimate
successors can inherit memories or obligations without both being identical
to the earlier individual. Derive which conclusions actually depend on
survival and which depend on the stronger ownership rule. Compare against
the branch-indexed rival in Q08.

Acceptance test. An algorithm claiming a necessary link must return a
feasible account and a checkable finite certificate, or explain which
assumption of `required_iff_tight` is unavailable. An ambiguity claim must
return two accounts with the same allowed evidence and different links.
Change the candidate population after the fact and test stability. Search
for necessary links that survive all independently permitted additions.

### Authority, prophecy and one history

Start with Q07 and Q09. Describe the available choices before the speaker
speaks. Write down how the hearer may respond to hearing a message. Solve
for a history in which the message, the response and the actual result
all make sense together. Compare a conditional warning, a declaration
of intention, a request and a prediction of the eventual facts. Distinguish
what would have happened under enforced inaction from what would have
happened if the hearer had never been warned.

Use Q10 to separate governing toward a purpose from selecting every step.
Try to construct, from prior commitments alone, the record-exchange graph
and binary constraints of Bridge IV. Prove the constraints transform with
the histories under renaming. Identify where the information that fixes
the orientation comes from and when it first becomes available. A record
of a past commitment that already encodes the later answer requires an
independent mechanism for doing so.

Acceptance test. Run a choice problem with an empty common action set, a
symmetric one with no fixed action, a triangle with no self-loop, an
unanchored connected component and inconsistent anchors. Demonstrate at
least one positive case in which a real earlier asymmetry eliminates an
ambiguity. Test the same case with that asymmetry removed.

### Quantum records and empirical risk

Reuse `UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement`,
`QuantumHistoryDynamics`, `QuantumHistorySelection`, `QuantumRecordNoise`
and `FormalTests.QuantumHistoryChecks`. The existing repeated-measurement
example `repeated_law` is a useful control. Its two reported values agree
and either common value can occur. The exact classification of possible
records is already meaningful before any additional metaphysics.

Compute the observable probability law first. Add the proposed identity
criterion afterward. Use `born_cost` on the *same* sample space whenever
its premises hold. If something is excluded at positive mass, specify
the predicted change, how it compares to calibration uncertainty and what
observation could refute the model. `imperfect` bounds the change between
a two-reader acceptance test and its comparison with the first reader
duplicated. It does not absorb arbitrary laboratory error.

When no mass is excluded, use `refinement_iff`. Next demand that a
preparation-time account can be chosen without using later settings or
records. Require consistency across coarse grainings and causal order.
Check the existing locality and predictability obstructions in
`PersonalActuality.no_separate_local_selection` and `no_personal_bias`
with their exact assumptions before introducing information that could
predict a spin outcome. A mathematical dependence can violate the proposed
access constraints even if the resulting marginal distribution looks right.

Acceptance test. Recover the one-half exclusion cost, the silent-reader
bound, a perfectly legible arm-independent name and an unchanged law with
nonunique hidden completions. Add explicit measurement disturbance. Test
whether the proposed selector is invariant under physically irrelevant
renaming. For continuous families also establish measurability. The
classical choice in an existence proof gives no sampling algorithm.

### Encounter, freedom and repair

Connect Q01, Q17, Q19 and Q20. Model a person with a real concern, a set of
actions they can accept or refuse, a harmful memory route and a claim to
redress. Let an encounter change the available actions. Test whether the
subject can later refuse further help without forfeiting truthful attribution
or the restoration already accomplished. Allow another person to make
restitution without receiving renewed access to the injured person.

Acceptance test. Construct a case where the subject gains capacity before
forming a petition, and a rival where a helper can counterfeit every current
sign of assent. Then add a genuinely new independent choice. Demonstrate
which model fails. Keep clinical and pastoral claims outside the scope of
an abstract finite state model.

## What would explain a single actual history?

Could single authorship, once properly grounded, provide a cross-history
constraint that quantum mechanics alone leaves unspecified? Suppose an
earlier person freely incurs an obligation. A proposed continuation must
make sense of the particular promiser, the person owed, the time of the
act and the causal routes by which the promise can be known. Other lives
could jointly determine a link even when my own memory cannot. The
combination might eliminate some assignments without eliminating any
observable record.

What would make that genuinely interesting is a derivation of the permitted
links from something prior and independently meaningful. The best candidate
to test first is an act that creates a directed obligation witnessed by
different people at different times. Treat the right of the recipient to
refuse contact as genuine. A model that needs the recipient to provide a
perfect authentication oracle in order to preserve their own claim has
probably located a defect in the model.

The hard target is a family of models in which continuity, access and
interaction generate compatible lived histories, remain consistent under
later comparison, preserve tested quantum statistics where required and
explain any new predictions. Require a reason why one history is actual,
including the case in which two alternatives are genuinely symmetric.
A unique reconstruction from records, an admissible assignment in each
branch, and an orientation of labels all fall short of that target.

A decisive negative result would also count. Prove that every candidate
in a well-motivated class either changes a measured distribution, relies
on information unavailable at the proposed time, or leaves multiple
continuations. State the class precisely. It remains possible that the
mathematics constrains personal attribution while leaving actuality as a
separate ontological question.
