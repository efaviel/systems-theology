# Divine knowledge and human freedom

[Systems theology](README.md) · [The source of reality](divinity.md) · [Aseity and the attributes](aseity-connections.md) · [Eight routes into metaphysics](metaphysics.md) · [Historical comparisons](../review/metaphysical-precedents.md) · [Lean proof](../../../tools/research/DivineKnowledge.lean)

**Does God know what a person freely chooses simply because he sustains the act?** Aseity alone does not establish that conclusion. The aseity equation helps explain how God can give an act its existence while the person decides what to do.

Consider the difference between praying and rehearsing the words of a prayer. God could sustain the speaker, the ability to speak and the words in both cases. What changes is whether the speaker intends to address God. Knowing everything the two cases have in common still leaves that question open.

We examine two ways God could know the difference.

1. **Knowledge of support.** Suppose prayer requires something that rehearsal does not. If God provides it only when needed, he can identify the prayer by knowing what he provides.
2. **Direct awareness.** If the speaker’s intention itself is present to God, he can know it even when the support is identical. We show when responding to a choice requires this kind of awareness.

**The hardest case is a private intention to help someone else.** Suppose forming it changes no outward sign, requires no different support and calls for no reply. Does sustaining a person’s power to choose give God direct access to every use of that power?

| Question | Where to start |
| :-- | :-- |
| How can an act depend on God and still be a person’s own choice? | [Two origins](#how-the-same-equation-locates-two-origins) · [Meaning](#who-gives-the-act-its-meaning) · [Freedom](#does-the-person-remain-free) |
| What can God know from what he provides? | [Support](#what-support-can-reveal) · [Keeping options open](#what-if-unused-alternatives-are-valuable) |
| When must the choice itself be present to God? | [Reasons for a response](#the-argument-from-explanatory-priority) · [Private intentions](#the-private-act) · [Uses of one power](#from-one-exercise-to-another) · [Selective access](#could-a-source-receive-only-what-is-addressed-to-it) |
| How can the two kinds of evidence work together? | [Eight possible choices](#what-the-two-kinds-of-evidence-settle) · [Exact conditions](#the-exact-comparison) |
| How do Scripture and earlier thinkers approach the question? | [Prayer and the heart](#prayer-and-the-heart) · [Hebrew and Greek](#what-the-words-distinguish) · [What a reply reveals](#can-knowing-the-reply-reveal-who-asked) · [Keilah](#the-warning-at-keilah) · [Knowledge through causes](#what-makes-the-act-intelligible) |
| What remains open for systems theology? | [Knowing a private intention](#where-the-explanation-stands) |
| How can researchers check or reuse a result? | [Mathematics and experiments](#research-sections) · [Proofs and instructions](#checking-the-proofs) |

## How the same equation locates two origins

**What gives an act existence? What makes one choice differ from another?** We can ask both questions using the same equation. What changes is the set of facts we ask about.

*Aseity* means depending on nothing else for existence. We call the independent being in this model the *source*. A *ground* is something on which another thing depends for its existence. A *history* describes what exists and happens in one possible case.

Compare two histories, $u$ and $v$. Write $E_w$ for the facts present in a history $w$. These can include a speaker, a decision and an utterance. Keep the possible facts and their direct relations of dependence fixed. Write $y\prec^+x$ when a chain of one or more steps of dependence leads from $y$ to $x$. Here “first” refers to the order of dependence. The events can be simultaneous.

Choose a set $D$ of facts to examine. The [aseity equation](../../../formal/ddf-lean/DDF/Reality/AseityCoverage.lean#L27) marks a fact $x$ with $T$ exactly when $x$ belongs to $D$ and none of its prior grounds is marked.

$$
T(x)\quad\longleftrightarrow\quad x\in D\ \land\ \forall y\, (y\prec^+x\Rightarrow\neg T(y)).
$$

**First application. What gives the act existence?** Take all the facts in one history, $D=E_u$. Assume the equation has a solution, each existing dependent has its grounds, and the same unique ungrounded source exists in both histories. If an act occurs in $u$ and is absent in $v$, [a chain of dependence leads from the source to that act](../../../tools/research/MeaningAndFreedom.lean#L50). This holds even in an infinite universe.

**Second application. Where does the difference begin?** Keep only the facts present in $u$ and absent in $v$, so $D=E_u\setminus E_v$. Assume that the equation has a solution for this smaller set too. Outside the points where agents choose, require identical direct inputs to produce identical results.

The [two origins theorem](../../../tools/research/MeaningAndFreedom.lean#L282) traces each such difference back to a choice $c$. The difference may be the choice itself or one of its consequences. Every prior ground of $c$ that is present in $u$ is also present in $v$. The person can therefore introduce a difference even though the choice itself depends on the source.

In the [prayer example](../../../tools/research/MeaningAndFreedom.lean#L557), both histories contain the same speaker and words. Only one contains the decision to address God. That decision is the first difference. The invocation depends on it.

Why solve the equation twice? A solution for all existing things need not give a solution for the differences between histories. [Well-founded dependence](../../../tools/research/MeaningAndFreedom.lean#L276), which rules out an endless chain of prior grounds, suffices for the second solution. The [infinite example](#a-single-unexplained-bit) shows what can go wrong without it.

**The choice can be the first difference between two histories without being the source of its own existence.**

## Who gives the act its meaning?

The equation traces the dependence of whatever the model includes. If we include only sounds and movements, the proof will tell us only about sounds and movements. What warrants including a person’s intended meaning?

A forecast and a promise can use identical words and describe the same future action. A valid promise gives the hearer a claim against the speaker. A forecast leaves that relationship unchanged.

In the Divine Design Framework (DDF), a [valid promise](../../../formal/ddf-lean/DDF/MindAndLanguage/PragmaticsSpeechActsAndCovenant.lean#L81) requires mutual recognition, voluntary assent, competence and ability. The model keeps a [record of the resulting claims](../../../formal/ddf-lean/DDF/MindAndLanguage/PragmaticsSpeechActsAndCovenant.lean#L112). A second valid promise adds another entry even if it repeats the first word for word. Other speech acts have their own conditions for success. See [speech-act theory](https://plato.stanford.edu/entries/speech-acts/).

If the same facts always produce the same record, a change in the record requires some difference in the facts. [The first proof](../../../tools/research/MeaningAndFreedom.lean#L617) traces that difference to the source. So far, the extra fact could be on either side of the comparison.

Now assume that adding facts cannot cancel a claim already issued. [The second proof](../../../tools/research/MeaningAndFreedom.lean#L638) shows that every sufficient account of the increase must include something present in the promise and absent from the forecast.

That extra fact could be a convention or the hearer’s recognition of a commitment. A change in the public record alone cannot identify the speaker’s inward intention. Silent prayer poses the harder question because it may leave no public record at all.

In the prayer model we take the act of directing a thought toward someone to be real. A person can have the power to do this without using it. The distinction is a premise of the model.

The [four readings of one sentence](../../../tools/research/MeaningAndFreedom.lean#L678) show why the premise matters. Even if we know everything that sustains the written sentence, the same marks can convey [literal, ironic, metaphorical or coded content](../../../formal/ddf-lean/DDF/MindAndLanguage/SemanticsReferenceAndTruth.lean#L579). To recover the meaning we also need to know how the speaker uses those marks.

### Who is addressed?

Suppose a person intends to address whoever ultimately sustains that person’s existence. Can this description identify a particular being without using a name?

1. An **ultimate ground** of the speaker is an existing being that depends on nothing else and stands at the start of a chain of dependence reaching the speaker.
2. If the speaker depends on something else, the aseity equation has a solution and all required grounds are present, [the speaker has at least one ultimate ground](../../../tools/research/MeaningAndFreedom.lean#L874). If only one being is ungrounded, [the description identifies that being](../../../tools/research/MeaningAndFreedom.lean#L884).
3. An actual address depends on the speaker. Every chain of dependence reaching the speaker therefore extends to the address. **The very being addressed helps account for the existence of the prayer.** [This step](../../../tools/research/MeaningAndFreedom.lean#L897) holds even if several beings qualify as ultimate grounds.
4. The same being grounds the speaker in both prayer and rehearsal. [Only one history contains the address](../../../tools/research/MeaningAndFreedom.lean#L908). Identifying the referent therefore leaves open whether the speaker actually addresses that being.

| Relation | Direction | What it accounts for |
| :-- | :-- | :-- |
| Sustaining dependence | Source → speaker → act | Why the act exists |
| Intentional reference | Act → addressee | Whom the speaker addresses |
| Authorship | Speaker’s decision → use of the words | What makes this use of the words a prayer |

The arrows point in different directions because they describe different relations. A prayer depends on God and refers to God. Referring to God contributes nothing to God’s existence, so there is no circle of dependence.

The conclusion depends on what the speaker means by the description. It leaves separate questions about the source’s personhood, the Trinity, any divine response and the intentions of historical worshippers.

The [counterexample about immediate dependents](../../../tools/research/MeaningAndFreedom.lean#L589) holds everything directly grounded by the source fixed while the speaker’s choice varies. Knowledge of those immediate dependents alone cannot settle whether the speaker prayed. With reference fixed, [knowing the actual exercises under the relevant descriptions](../../../tools/research/MeaningAndFreedom.lean#L377) would suffice. When an interpretation could be mistaken, we can [test whether it preserves the speaker’s intended direction](#how-to-test-direction-without-assuming-it).

## Does the person remain free?

Freedom raises two questions. Could the person have chosen otherwise? Whose reasons explain the choice?

**Alternatives.** Hold the past and permission to act fixed. Specify in advance which audiences the speaker can choose. Without support, no address occurs. Under full support and the [conditions for preserving the speaker’s intention](#how-to-test-direction-without-assuming-it), the [menu theorem](../../../tools/research/MeaningAndFreedom.lean#L409) says that the possible audiences are exactly those the speaker could choose. At a [fixed past](../../../tools/research/MeaningAndFreedom.lean#L417), two different audiences remain possible precisely when the person had two different options to begin with.

**Authorship.** The [DDF intervention test](../../../formal/ddf-lean/DDF/FrontierDiscovery/AgencyAuthorshipHardeningAndGrace.lean#L79) compares three possible explanations for the same decision. The speaker might follow a personal reason, an outside controller or a proxy acting on the speaker’s behalf. When all three agree, the outcome cannot tell us which explanation is right.

Hold the controller and proxy fixed. Vary only the speaker’s reason. In the [prayer model](../../../tools/research/MeaningAndFreedom.lean#L954), the address changes only under the explanation that gives the speaker’s reason control. This test leaves open whether the person is ultimately responsible for having those reasons. See the [debate about freedom and sourcehood](https://plato.stanford.edu/entries/freewill/).

The two tests hold different things fixed. The first preserves the past to ask what was possible. The second changes one input to ask whose reasons made the difference.

Together the results explain how God could sustain the particular act a person freely chooses. We can now ask what God could know about the choice through that sustaining activity.

## What support can reveal

Suppose both prayer and rehearsal would cease if God withdrew all support. That tells us why the speaker needs God in either case. It gives us no way to tell which act occurred.

Now suppose prayer requires a form of support that rehearsal can do without. If God provides it only when prayer occurs, he can tell whether the speaker prayed by knowing what he provided. Two questions matter here. Can he provide that support separately? Could he have a reason to provide it even when the person never uses it?

### An intelligent source that gets the act wrong

Intelligence alone leaves both questions open. In the [DDF model of ten attributes](../../../formal/ddf-lean/DDF/UnifiedReality/MetaphysicsAndTheology/SingleCarrierAttributeLadderAndHingeExtensions.lean#L930), the source chooses which creatures to bring into existence in light of a goal and the available evidence. In the example, [only one policy is optimal given that evidence](../../../formal/ddf-lean/DDF/UnifiedReality/JusticeAndInstitutions/RootedDecisionAndIntrinsicGain.lean#L204).

In the [extended model](../../../tools/research/ParticularUnderstanding.lean#L458), one creature exists under every possible decision by the source. Give that creature two possible responses. Only the source can enable them. With no support, neither occurs. With full support, the creature determines which one occurs.

All ten conditions of the original model still hold. The source can know every fact about the original decision while remaining unable to tell which response the creature chose.

The source [deliberately helps the right recipient](../../../tools/research/ParticularUnderstanding.lean#L423). It recognizes a real need and would fail to meet it if it judged that no help was needed. Yet the very same help enables either response. **Knowing that someone needs support and giving it successfully can leave the person’s choice unknown.**

The [proof about correcting a fallible judgment](#how-a-fallible-judgment-can-be-corrected) examines the opposite case. If the source can withdraw support for each act separately and provides only what the actual acts require, its support can reveal exactly which acts occurred. The qualification about what is required matters for freedom.

## What if unused alternatives are valuable?

**Keeping an option open can itself be a good.** A giver may have reason to protect two opportunities even if a person uses only one. In that case the support needed to preserve freedom can exceed what the chosen act alone requires.

Let $S$ be the acts that occur. For each purpose $q$, let $R_q$ be the options the source keeps available whether or not anyone uses them. The plan must now be minimal for $S\cup R_q$.

Compare plans for different purposes while holding the person’s acts fixed. Such comparisons might concern different purposes of the same act or different possible circumstances. The argument requires a reason to believe the comparisons are available and that the choice stays fixed.

The [exact result](../../../tools/research/ParticularUnderstanding.lean#L499) is simple when support for each option can be withdrawn separately. The plans reveal every choice except those protected for every purpose. Call the set of those protected options $H$. A proposed account $T$ fits the plans precisely when it agrees with $S$ outside $H$.

$$
H=\bigcap_q R_q,\qquad
T\text{ fits the same plans as }S
\quad\Longleftrightarrow\quad T\setminus H=S\setminus H.
$$

If every combination of acts is possible, [any selection within $H$ fits](../../../tools/research/ParticularUnderstanding.lean#L519). With $k$ protected options, that gives $2^k$ possible accounts of what occurred. If two options are mutually exclusive, discard accounts that include both.

For example, suppose A and B can occur independently. One plan must keep A available. The other must keep B available. Both must also support whatever the person actually chooses.

| What happens | Support when A must remain possible | Support when B must remain possible |
| :-- | :-- | :-- |
| Neither | A | B |
| A only | A | A and B |
| B only | A and B | B |
| Both | A and B | A and B |

The first support column tells us whether B occurred. The second tells us whether A occurred. Each column leaves one question open. Together they answer both.

In the [proof for a reasoning subject](../../../tools/research/ParticularUnderstanding.lean#L572), the source’s judgment and its account of how support works are both open to question. Under the [conditions for checking them](#how-a-fallible-judgment-can-be-corrected), the proof establishes that both are correct. In [one explicit model](../../../tools/research/ParticularUnderstanding.lean#L743) the source knows every truth about the two acts while a further fact remains unknown. This shows why the argument need not assume omniscience.

Two changes would defeat this inference.

* **Protect both options in every comparison.** Then [every history requires the same support](../../../tools/research/ParticularUnderstanding.lean#L681). Perfect control of the options still leaves their use undecided.
* **Let the choice change with the plan.** Suppose the person always chooses only the protected option. The two plans then look exactly as they would if the person chose neither. [This example](../../../tools/research/ParticularUnderstanding.lean#L729) shows why we held the person’s acts fixed.

The proof also distinguishes what a researcher can infer from what the source knows. A researcher may have a complete record of the plans. The [proof about the source’s own knowledge](../../../tools/research/ParticularUnderstanding.lean#L296) requires the source itself to be able to tell those plans apart.

The [variation theorem](../../../tools/research/ParticularUnderstanding.lean#L310) states the necessary condition. If God knows whether someone prayed solely from knowing what he provides, he must provide something different in the two histories. Permission to pray may stay fixed. A difference in support by itself tells us neither who chose the outcome nor which event came first in time.

[Infinite families of choices](#why-unlimited-scope-raises-a-further-question) raise a further difficulty. For now, consider the simpler problem of two choices with exactly the same support. How could the source know which occurred?

## What counts as immediate?

A perfectly reliable report could tell God what someone decided. Would knowing the decision through that report amount to knowing it directly? To answer, distinguish three claims.

| Claim | What would establish it? |
| :-- | :-- |
| The decision depends on God. | A chain of dependence connects God to the decision. |
| God knows which decision occurred. | Every alternative God leaves open agrees on what the person decided. |
| God is directly aware of the decision. | The decision itself, under the relevant description, is among the things directly present to God. |

Here *immediate* describes how the knower has access to the decision. Even a signal that arrives at the very instant of choice can be an intermediary. Philosophers discuss related distinctions in work on [acquaintance and noninferential knowledge](https://plato.stanford.edu/entries/knowledge-acquaindescrip/) and on [what a belief is based on](https://plato.stanford.edu/entries/basing-epistemic/).

In one model, the knower receives labels. A label can identify a decision without telling us whether the knower encountered the decision, a report or a sign.

In the [model of direct awareness](../../../tools/research/MeaningAndFreedom.lean#L1255), the knower has access to concrete events. An event is directly present if it occurs and the knower has direct access to that kind of event. An outward sign, a written record or a later reflection counts as a separate event.

The argument for direct awareness uses the second model. It assumes we have included everything that could change the knower’s reasons for a response. An unrecorded source of information could defeat the argument.

### A counterexample even with perfect information

In the [prayer and rehearsal model](../../../tools/research/MeaningAndFreedom.lean#L557), each decision to address someone has exactly one corresponding invocation, and each invocation reveals that decision. Suppose the observer sees only the invocations.

The observer can [know every truth about the histories in the model](../../../tools/research/MeaningAndFreedom.lean#L1507). Yet the observer encounters the outward expressions alone. We could give a second observer direct access to the decisions and get precisely the same answers to every question about what happened.

Even if we assumed [knowledge of every truth](../../../formal/ddf-lean/DDF/Theology/ClassicalAttributesCoherence.lean#L63) from the start, we would still have to explain how God knows a free choice. To argue for direct awareness, we need a case where a reliable sign cannot do the work.

## The argument from explanatory priority

**When must a response depend on the choice itself?** Consider two histories. In one a person freely consents. In the other the person gives no answer. Assume that everything present in the second history is also present in the first, and that consent $c$ is the only difference with no earlier difference among its grounds. An explicit refusal would introduce another event and could invalidate this comparison.

Apply the [aseity equation twice](#how-the-same-equation-locates-two-origins). The source comes first in the order of existence. Consent comes first among the differences. Two conclusions follow.

1. [All the prior grounds of consent](../../../tools/research/MeaningAndFreedom.lean#L1091) are present in both histories. A rule using those grounds alone must give the same answer in both.
2. If the equation for differences has a solution, every other event that distinguishes these histories depends on the consent. Such an event may be simultaneous with the consent.

Now ask what could count as a reason for the source’s response $R$. Write $x\triangleleft R$ when $x$ helps explain $R$, and $R\triangleleft x$ when $x$ requires that response in order to occur. This order of explanation rules out circles. It can differ from the order of dependence we used to trace the existence of the act.

Suppose the source responds differently to consent and silence. Its reasons must differ in some respect. [The proof leaves two possibilities](../../../tools/research/MeaningAndFreedom.lean#L1602). The source has access to consent itself, or it has access to some consequence of consent that is available independently of the response.

Suppose every distinguishing consequence $x$ requires the response. Using one of those consequences to justify the response would yield a circle.

$$
R\triangleleft x\triangleleft R.
$$

**In that case the source must have direct access to consent.** We can reach this conclusion while keeping both histories intact. We need only ask which events could explain the response.

The qualification matters. If a person can express consent independently of the response, the expression could supply all the evidence needed. To apply the argument to prayer, we must show why no such independent sign is available.

### Where freedom enters

God could give a person the power to choose and also respond to the particular choice. These two relations have different places in the explanation.

$$
\text{standing support}\ \longrightarrow\
\text{the person's consent}\ \longrightarrow\
\text{a response to that consent}\ \longrightarrow\
\text{its outward effect}.
$$

If consent supplies a reason for the response, [that same response cannot be what first makes the consent possible](../../../tools/research/MeaningAndFreedom.lean#L1652). Otherwise the response would help explain its own reason. God can still sustain the person’s capacity to choose throughout.

A sign may depend on **God’s sustaining activity** while being independent of **God’s particular reply**. The distinction determines whether that sign can serve as evidence. [The two models](../../../tools/research/MeaningAndFreedom.lean#L1695) keep the person’s choices and outward expressions fixed. They differ only in which events can count as reasons for the reply.

## Can a practical good require direct access?

So far we have assumed that the response must differ between the two cases. What could justify that assumption?

Consider [a gift that can be shared or imposed](../../../formal/ddf-lean/DDF/Theology/PrayerPetitionAndProvidentialInteraction.lean#L55). The material benefit is the same in either case. Suppose sharing the gift when freely invited is better than withholding it, and withholding it is better than imposing it without an invitation. Assume no one has authorized the gift in advance. The [best reply](../../../formal/ddf-lean/DDF/Theology/PrayerPetitionAndProvidentialInteraction.lean#L116) then depends on whether the person freely consents.

The outcome alone cannot show who recognized the invitation. The giver might delegate the decision to [another person or process](../../../tools/research/MeaningAndFreedom.lean#L1452). The argument requires the giver to decide on the evidence available to the giver. Even then, [prior authorization or a different ranking of outcomes](../../../tools/research/MeaningAndFreedom.lean#L1208) could make the same reply appropriate in both cases. The example explains a condition on a decision. It gives no general rule for interpreting unanswered prayers.

### How imperfect could the decision be?

The giver need not answer perfectly. We can calculate how well a giver could do without telling the two cases apart.

Let $a>0$ be the loss from imposing an uninvited gift and $b>0$ the loss from refusing an invited one. A giver who cannot distinguish the cases must use the same probability $p$ of granting in both. The expected loss is $ap$ without an invitation and $b(1-p)$ with one. The worse of the two is

$$
\max\{ap,\ b(1-p)\}.
$$

As $p$ rises, the first loss increases and the second falls. The best compromise makes them equal. It grants with probability $b/(a+b)$ and limits the larger expected loss to $ab/(a+b)$.

For example, let imposing the gift cost 3 units and refusing an invitation cost 2. Granting 40 percent of the time gives an expected loss of 1.2 units in each case. No strategy that treats both cases alike can bring the larger expected loss below 1.2.

The [bound is exact](../../../tools/research/MeaningAndFreedom.lean#L1385). If two indistinguishable histories require opposite replies, the bound is unavoidable. If no such pair exists, a policy can attain zero loss. This calculation randomizes the decision. Noisy evidence would require a different model.

**Any improvement on the bound requires evidence that distinguishes the cases.** If consent is the sole first difference and every other sign requires the response, [even a small improvement requires direct access to consent](../../../tools/research/MeaningAndFreedom.lean#L1632). The [prayer example](../../../tools/research/MeaningAndFreedom.lean#L1728) verifies this result without assuming that the giver is infallible.

One [shared gift can require the consent of many people](#one-question-about-many-people). A different challenge arises when a person’s choice calls for no reply at all.

## The private act

**Could the source know every other fact in a model and still miss a private intention?** Yes. The key is whether forming that intention changes any of the facts the source knows.

Start with any family of histories that meets the grounding conditions and includes the same person throughout. Make two versions of each history. In one the person silently resolves to help someone. In the other the person leaves the matter undecided. The intention depends on the person. Leave all original facts and all relations among them unchanged.

Both versions [retain the same unique source and satisfy the aseity equation](../../../tools/research/MeaningAndFreedom.lean#L1777). If identical inputs determined every event outside the original choices, [the rule still holds](../../../tools/research/MeaningAndFreedom.lean#L1828) when we count the private intention among the choices.

The intention is the only difference. It depends on the source through the person. Yet [even complete knowledge of the original facts cannot reveal it](../../../tools/research/MeaningAndFreedom.lean#L1860).

The result extends to [every decision whose success depends only on the original history](../../../tools/research/MeaningAndFreedom.lean#L1892). A rule that worked before still works in both versions. Conversely, any rule that works in both versions works when we restrict it to the original cases. Even a long series of successes on those tasks could leave the private intention undiscovered.

This construction shows what the grounding assumptions permit. It leaves open whether a real intention could be so isolated and whether the person is its author. To rule out this possibility, we need a reason why God’s relation to an actual intention must differ from his relation to the unused power to intend.

## From one exercise to another

A person can use the same power of intention to accept an invitation or to resolve privately to help someone. If the first act must be directly present to God, what would extend that result to the second?

One hypothesis is that **God’s access to a choice depends on how he sustains the power to choose**. On this account, the person determines what to do. Changing the purpose changes what God encounters while leaving his access to it intact.

To test this hypothesis, group acts by a feature chosen independently of the conclusion. For example, group them by their immediate grounds, or distinguish the different powers of one person. Assume [uniform access](../../../tools/research/MeaningAndFreedom.lean#L1971) within each group. Either the source has direct access to every act in the group when it occurs or it has access to none. All groups could be closed under this rule. Access also leaves the source free to respond differently to different acts.

Now test the source with a set of [invitations](../../../tools/research/MeaningAndFreedom.lean#L1923). In each test, consent is the only first difference from silence. It can serve as a reason for the reply. Every other distinguishing sign requires that reply. To pass, the source must do better on its own evidence than the best strategy that treats invitation and silence alike.

The [coverage theorem](../../../tools/research/MeaningAndFreedom.lean#L1979) states exactly how far these tests reach. **Under uniform access, passing every test guarantees direct access to an act precisely when at least one test concerns an act in its group.**

* Each successful test [requires access to the consent](../../../tools/research/MeaningAndFreedom.lean#L1947) it concerns. Uniformity extends that access to the rest of the group.
* To see the limit, give the source access to just the groups that contain a tested act. It can answer every invitation perfectly. Every act in the other groups can remain hidden.

[Without uniformity](../../../tools/research/MeaningAndFreedom.lean#L2000) the guarantee extends only to the individual acts tested. Consider [two observers of the same histories](../../../tools/research/MeaningAndFreedom.lean#L2074). One knows all the original facts but misses the new private intention. The other knows the inward acts directly without observing their outward expressions. Both can pass the invitation test.

If we group all these acts by their immediate ground, the speaker, and assume uniformity, [one invitation test covers the whole group](../../../tools/research/MeaningAndFreedom.lean#L2061). That includes private intentions in histories where nobody asks for anything. The crucial question is whether shared dependence on the speaker justifies shared access.

### Could a source receive only what is addressed to it?

A rival rule gives each recipient access only to the speaker’s decision to address that recipient. In the [three-recipient model](../../../tools/research/MeaningAndFreedom.lean#L465) this rule [passes the test for each recipient’s own invitation](../../../tools/research/MeaningAndFreedom.lean#L2020). Yet [two cases look identical to the recipient](../../../tools/research/MeaningAndFreedom.lean#L2107). In one the speaker addresses someone else and forms a private intention. In the other the speaker does neither. A rule fixed in advance can still make access depend on whom the speaker addresses.

Choosing to ignore an intention raises a different issue. If the source decides to ignore it only when it occurs, the [argument from explanatory priority](#the-argument-from-explanatory-priority) applies to that decision too. With no independent sign, the source already needs access to the intention. A standing limit on what the source can receive requires no such decision.

For systems theology the question is whether God knows a person’s inward acts through sustaining the power to act, even when the person is thinking entirely about someone else. The grounding equation is compatible with both accounts of access.

There is still a way to know that an act occurred without having direct access to it. The [two kinds of evidence](#the-exact-comparison) can complement each other. The hardest case is one in which the source keeps both alternatives open and no independent test establishes direct awareness.

## What the two kinds of evidence settle

**Knowledge of support can reveal some choices. Direct awareness can reveal others.** To know exactly what a person did, the source must be able to rule out both missing acts and extra acts. The distinction matters when an opportunity stays open even if nobody uses it.

### Three possible addressees

A speaker can address any combination of three recipients, A, B and C, including none of them. That gives eight possible selections. Let $S$ be the set the speaker actually selects.

* **What support reveals.** The source keeps the option of addressing A open in every case. It supports addressing B or C only when the speaker selects that recipient. The supported set is $S\cup\{A\}$. It tells us exactly whether the speaker selected B and whether the speaker selected C.
* **What direct awareness reveals.** Suppose addressing A constitutes an invitation. Under the [conditions for a personal reply](#the-argument-from-explanatory-priority), the source must be aware of each actual invitation to A. We assume no comparable test for B or C.

| Recipients selected | Options supported | Invitation to A present |
| :-- | :-- | :--: |
| None | A | No |
| A | A | Yes |
| B | A and B | No |
| A and B | A and B | Yes |
| C | A and C | No |
| A and C | A and C | Yes |
| B and C | A, B and C | No |
| A, B and C | A, B and C | Yes |

The middle column narrows eight possibilities to four pairs. Within each pair only the invitation to A varies. If the source knows whether that invitation occurred, the two columns together identify the exact selection.

[Lean checks this example](../../../tools/research/DivineKnowledge.lean#L260) with a separate group for each recipient. A test for A therefore gives no guarantee of direct access to B or C. The support column describes what the source sustains once we specify the choice. It places no prior constraint on whom the speaker can select.

**Knowing every invitation when it occurs still leaves a question about silence.** A “No” in the table tells the reader that the speaker omitted A. What entitles the source to the same conclusion?

Compare the first two rows. The support is the same. If the speaker chooses A, direct awareness rules out the first row. If the speaker chooses nobody, the requirement to notice every actual invitation allows the second row to remain possible.

A **return path** closes that gap. Require that every step from one possible history to another allows a finite chain of steps back. A move from the first row to the second would add the invitation. Every later step would have to preserve it, making a return impossible. The requirement therefore rules out that move.

| Evidence required | Pairs still possible |
| :-- | --: |
| Start with eight actual selections and eight alternatives for each | 64 |
| Both selections have the same support | 16 |
| Every actual invitation to A must remain present | 12 |
| Every step between alternatives must admit a return path | 8 |

The last eight pairs each match a selection with itself. The source can now tell exactly whom the speaker addressed. That still leaves two questions. Did the source encounter every choice directly? Does it understand why the speaker made it? The [general proof](#the-exact-comparison) shows precisely which conclusions the evidence supports.

## Prayer and the heart

The biblical texts help identify what an account of divine knowledge must explain. Read each passage with two questions in mind. What does it say God knows? How much does it say about how he knows it?

In [1 Samuel 1:13](../text-to-logic/PASSAGES.md#word-090010130012) Hannah prays inwardly. Her lips move, but Eli hears no words and takes her for drunk. The narrator tells us what Hannah is doing. Eli has access to some outward signs and misreads them. The [Hebrew verbs](#what-the-words-distinguish) distinguish Hannah’s activity from Eli’s judgment.

[Psalm 94:7–11](https://bible.usccb.org/bible/psalms/94) challenges the idea that the maker of the ear and eye could fail to hear or see. [Solomon’s prayer in 1 Kings 8:37–40](https://bible.usccb.org/bible/1kings/8) goes further in specifying what God knows. It attributes knowledge of each person’s heart to God.

[Psalm 139:1–12](https://bible.usccb.org/bible/psalms/139) links God’s knowledge of an unspoken word with his presence wherever the speaker goes. [Hebrews 4:12–13](https://bible.usccb.org/bible/hebrews/4) moves from [discerning thoughts and intentions](../text-to-logic/PASSAGES.md#word-58004012027) to [every creature lying exposed](../text-to-logic/PASSAGES.md#word-58004013010). Together these passages give systems theology a reason to seek an account that reaches inward acts. The proofs above leave these claims out of their premises so that we can test the proposed explanation.

### Reference and intention

How fully must a person know the one addressed? In [Acts 17:22–28](https://bible.usccb.org/bible/acts/17) Paul begins with an inscription [Ἀγνώστῳ θεῷ](../text-to-logic/PASSAGES.md#word-44017023014), “to an unknown god.” The next clause uses [ὃ and τοῦτο](../text-to-logic/PASSAGES.md#word-44017023016), a neuter relative pronoun and a demonstrative. Paul goes on to speak of the giver of [life and breath](../text-to-logic/PASSAGES.md#word-44017025009) in whom we [live, move and exist](../text-to-logic/PASSAGES.md#word-44017028004).

The passage raises the question of reference under partial knowledge. Describing the addressee as the ultimate ground of one’s existence, as we did above, is more specific than the inscription.

[Genesis 50:20](https://bible.usccb.org/bible/genesis/50) shows why the question of intention must be asked separately for each agent. Joseph uses the same Hebrew root, חשב, for [what his brothers intended](../text-to-logic/PASSAGES.md#word-010500200021) and [what God intended](../text-to-logic/PASSAGES.md#word-010500200061). The brothers intended harm. God intended good. Their participation in one event leaves room for opposed purposes.

### What the words distinguish

The same Hebrew root can also describe a judgment. In 1 Samuel 1:13, חשב concerns what Eli took Hannah to be. In Genesis 50:20 it concerns what two parties meant to bring about. Translating every occurrence into a logical claim about purpose would misrepresent Eli’s assessment.

| Passage | Word forms and token IDs | What to check before drawing an inference |
| :-- | :-- | :-- |
| 1 Samuel 1:13 | [נָּע֔וֹת](../text-to-logic/PASSAGES.md#word-090010130081) `090010130081` and [לֹ֣א יִשָּׁמֵ֑עַ](../text-to-logic/PASSAGES.md#word-090010130101) `090010130101`, `090010130111` | Her lips move. Her voice is unheard. These descriptions leave her purpose open to the observer. |
| 1 Samuel 1:13 | [יַּחְשְׁבֶ֥](../text-to-logic/PASSAGES.md#word-090010130122) `090010130122` | The verb belongs to Eli's assessment of Hannah. The narrator gives us access to her activity separately. |
| Genesis 50:20 | [חֲשַׁבְתֶּ֥ם](../text-to-logic/PASSAGES.md#word-010500200021) `010500200021` and [חֲשָׁבָ֣](../text-to-logic/PASSAGES.md#word-010500200061) `010500200061` | The first verb addresses the brothers in the plural. The second has God as subject. Compare the ends attributed to each. |
| Acts 17:23 | [ὃ](../text-to-logic/PASSAGES.md#word-44017023016) `44017023016` and [τοῦτο](../text-to-logic/PASSAGES.md#word-44017023020) `44017023020` | The relative and demonstrative link the object of worship to the subject of proclamation. How much the worshippers understand remains a further question. |
| Hebrews 4:12–13 | [κριτικὸς](../text-to-logic/PASSAGES.md#word-58004012027) `58004012027` and [γυμνὰ](../text-to-logic/PASSAGES.md#word-58004013010) `58004013010` | The language moves from the capacity to discern to the condition of being exposed. Distinguish the two claims when asking what it means to know a heart. |

The [TextLogic corpus](../text-to-logic/README.md) preserves Clear Bible’s MACULA Hebrew and Greek annotations. Some Hebrew entries cover only part of a word. The IDs identify the exact units. The final column gives our reading of the text. The [speaker audit](../history/speakers.md#davids-questions-at-keilah) at Keilah shows where a stored annotation differs from the reading suggested by the dialogue.

### Can knowing the reply reveal who asked?

Could God identify a request simply by knowing his reply? In [DDF’s petition example](../../../formal/ddf-lean/DDF/Theology/PrayerPetitionAndProvidentialInteraction.lean#L112) a free invitation calls for a grant and silence calls for withholding. Add a third case, a spoken request without free assent. Keep the same ranking of outcomes and assume no prior authorization.

| What happened | Did anyone ask? | Was the gift granted? |
| :-- | :--: | :--: |
| Silence | No | No |
| Request made without free assent | Yes | No |
| Free request | Yes | Yes |

A grant identifies a free request. Withholding leaves two possibilities. The [model](../../../tools/research/AseityInformation.lean#L2599) has one independent source satisfying DDF’s conditions for noncomposition and pure act. Its intrinsic act stays fixed, and it creates the same person in every case. [The person can respond differently under full support](../../../tools/research/AseityInformation.lean#L2631).

Each time the source withholds, the record leaves open silence and a request without free assent. If all combinations are possible, $k$ withholdings leave [exactly $2^k$ possible histories](../../../tools/research/AseityInformation.lean#L1809). Knowing whether anyone asked on each of those occasions [identifies the entire history](../../../tools/research/AseityInformation.lean#L1829), even over an infinite sequence.

For a single episode, [neither column alone suffices](../../../tools/research/AseityInformation.lean#L2710). Knowing every actual request and grant [suffices if alternatives admit return paths](../../../tools/research/AseityInformation.lean#L2689). Without returns, a free request may remain possible even when nobody spoke. This can happen [even if the relation is reflexive and transitive](../../../tools/research/AseityInformation.lean#L2695), meaning that each history remains possible from itself and successive steps can be combined.

This result addresses the knowledge component of [DDF’s account of presence](../../../tools/research/AseityInformation.lean#L2728). Power and sustenance remain separate premises.

So far we have considered what a reply reveals about an earlier choice. What happens when hearing the reply changes the choice itself?

## The warning at Keilah

### What the passage says

In [1 Samuel 23:9–13](https://bible.usccb.org/bible/1samuel/23) David asks whether Saul will come down to Keilah and whether the citizens will hand him over. After the LORD answers, David leaves. Saul learns of the departure and abandons the expedition. Because the questions and replies repeat the same verbs, identifying the speaker changes how we read each line.

| Hebrew location | Token in the [preserved corpus](../text-to-logic/PASSAGES.md) | Stored speaker | Reading from the dialogue |
| :-- | :-- | :-- | :-- |
| 23:11, first question | [090230110012](../text-to-logic/PASSAGES.md#word-090230110012) | God | David asks about surrender |
| 23:11, second question | [090230110052](../text-to-logic/PASSAGES.md#word-090230110052) | God | David asks about Saul coming down |
| 23:11, יֵרֵד | [090230110181](../text-to-logic/PASSAGES.md#word-090230110181) | Unassigned | The LORD answers about Saul |
| 23:12, יַסְגִּירוּ | [090230120131](../text-to-logic/PASSAGES.md#word-090230120131) | David | The LORD answers about surrender |

In 23:11 [יְהוָ֖ה](../text-to-logic/PASSAGES.md#word-090230110171) `090230110171` is the named speaker immediately before the reply. In 23:12 [דָּוִ֔ד](../text-to-logic/PASSAGES.md#word-090230120021) `090230120021` is named before the question and [יְהוָ֖ה](../text-to-logic/PASSAGES.md#word-090230120121) `090230120121` before the reply. Those introductions are the basis for the final column. The source annotations are preserved.

Both short replies use *yiqtol* verb forms. Neither explicitly says *if David stays*. We infer that condition from David’s situation and the account of what happens when he leaves. [Jeremiah 18:7–11](https://bible.usccb.org/bible/jeremiah/18) gives a comparison in which the conditions for a change of course are explicit. In Samuel the conditional reading remains an interpretation.

### What would follow on that reading?

A warning can be true and prevent the event it describes. If David would have been surrendered had he stayed, his departure leaves that conditional claim intact.

A public forecast of what will actually happen after the warning faces a different test. Let $m$ be the message. The hearer receives $h(m)$ and responds with action $f(h(m))$. Let $q(a)$ be the accurate report of action $a$. The forecast must match the report of the action it helps produce.

$$
m=q(f(h(m))).
$$

If a hearer always chooses the opposite of an announced binary choice, neither forecast works. A private verdict avoids this feedback. [Lean checks both cases and the conditional warning](../../../tools/research/AseityInformation.lean#L1938).

For the [general result](../../../tools/research/AseityInformation.lean#L1893), assume at least one permitted reaction to each signal and allow reactions to be chosen independently. Every admissible policy permits some accurate announcement exactly when there is a signal that every permitted reaction to it reproduces through the accurate report. With unrestricted reactions this requires all correct reports to produce the same signal for the hearer. The claim concerns all policies. A particular prophecy may face no contrary response. See [Simon on the effects of public predictions](https://doi.org/10.1086/266513).

**What does the escape itself establish?** Compare [two accounts of how people would respond](../../../formal/ddf-lean/DDF/Rivals/MolinismAndMiddleKnowledge.lean#L31). In both, David leaves in the one circumstance the model makes available. The accounts disagree about what the citizens would do if he stayed. The source can either bring about that circumstance or refrain. Under either decision, [every fact about the realized history agrees](../../../tools/research/AseityInformation.lean#L1970).

David’s escape alone cannot decide between these accounts. Accepting the oracle as testimony introduces further evidence. Explaining what makes all such claims about unchosen alternatives true remains a separate problem.

**What belongs to the fixed past?** When [an infallible verdict tracks an act](../../../tools/research/AseityInformation.lean#L1987), two worlds differ in the act exactly when they differ in the verdict. If the verdict is among the facts we hold fixed, the act cannot vary. Whether the verdict belongs among those facts is disputed in the [debate over foreknowledge](https://plato.stanford.edu/entries/free-will-foreknowledge/). Aquinas distinguishes [what is merely possible from what is actual at some time](https://www.newadvent.org/summa/1014.htm#article9) and discusses [contingent events from an eternal perspective](https://www.newadvent.org/summa/1014.htm#article13). The comparison here leaves the nature of eternity open.

## What makes the act intelligible?

The earlier arguments separate dependence, knowledge and authorship. [Aquinas, I.8.3](https://www.newadvent.org/summa/1008.htm#article3) distinguishes God’s power over things, his knowledge of them and his giving them existence. [John of Damascus, II.30](https://www.newadvent.org/fathers/33042.htm) distinguishes foreknowing choices in our power from predetermining them.

Can knowing a cause give knowledge of a particular effect? In the [debate over Avicenna’s eclipse example](https://www.tandfonline.com/doi/full/10.1080/09608788.2022.2088469), knowledge of celestial motions makes prediction possible. The harder question is what lets a knower identify this particular event or person. [Aquinas, I.14.11](https://www.newadvent.org/summa/1014.htm#article11) argues that a collection of general truths about Socrates still leaves the question of knowing *this man*. Applying those truths to him already requires a way to identify him.

In [I.14.5](https://www.newadvent.org/summa/1014.htm#article5) and [I.14.8](https://www.newadvent.org/summa/1014.htm#article8), Aquinas connects perfect self-knowledge with knowledge of one’s power and explains how a maker’s understanding guides what the maker wills to produce. In I.14.11 he extends the argument to individuals because God causes even the matter that makes a material being this particular being. The argument begins by attributing intellect to God. Aseity alone does not supply that premise.

[Aquinas, I.14.7](https://www.newadvent.org/summa/1014.htm#article7) calls divine knowledge nondiscursive. God grasps effects in knowing their cause. Our model raises a specific question for that view. If all the prior grounds of a choice can remain the same while the choice varies, what else does knowing the cause include?

[Suhrawardi’s account of divine knowledge](https://plato.stanford.edu/entries/suhrawardi/) offers one possibility. Knowledge by presence relates the knower directly to particulars while allowing the knower’s intrinsic nature to remain unchanged. We would still need to explain why that relation extends to every particular. [Fagin and Halpern’s work on awareness](https://www.cs.cornell.edu/home/halpern/papers/awareness.pdf) offers a parallel distinction in logic between what can be inferred and what is explicitly available. Their formal operator addresses a different question from personal acquaintance.

### What the maker intends

1. A maker may know exactly what an act accomplishes under one description and still be unaware of another feature of the same act.
2. Suppose God intentionally sustains a prayer **as an address to him**. If he knows his own activity perfectly under that description, he knows who is addressing him.
3. For the speaker to retain a choice, the person must be able to direct the act differently under the same permission. The correspondence between God’s knowledge and the choice alone cannot tell us who settles it.

The second step carries the main burden. [Anscombe’s work on intentional action](https://plato.stanford.edu/entries/anscombe/) helps us state it precisely. Why must God sustain the act under the very description the speaker intends? [Testing what changes when the intention changes](https://plato.stanford.edu/entries/understanding/) can help distinguish explanations. A test may still leave aspects of meaning, motive or experience unresolved.

For [Aquinas](https://www.newadvent.org/summa/2018.htm#article2), what an act is directed toward helps determine what kind of act it is. He also allows [one action to proceed from primary and secondary causes](https://www.newadvent.org/summa/1105.htm#article5). In his [discussion of a defective act](https://www.newadvent.org/summa/2079.htm#article2), he distinguishes the reality of the act from its defect. This gives a way to ask how God can sustain an act whose human purpose is wrong.

In [Molina’s account of general concurrence](https://freddoso.com/translat/molina26.htm) the particular cause gives a shared action its specific character. The two applications of the aseity equation test one aspect of that proposal. They leave open the competing accounts of divine motion and do not require Molina’s theory of middle knowledge.

[Grant’s account of dual sources](https://www.bloomsbury.com/us/free-will-and-gods-universal-causality-9781350082908/) offers a modern defense of creaturely freedom under divine causality. These comparisons identify points of contact with the model. Each author has a distinct account of how God and creatures act.

### Simplicity and the objects of knowledge

The [DDF model of agency](../../../formal/ddf-lean/DDF/Rivals/ClassicalThomisticSimplicity.lean#L178) treats God’s intrinsic intellect as identical with the same divine essence in every world. It also ties effective intentions exactly to the things God creates.

Now add a premise about knowledge. Suppose God considers a world possible precisely when his intrinsic intellect there is the same. Under this premise, [knowing each effective intention whenever he has it](../../../tools/research/AseityInformation.lean#L2090) is equivalent to creating the same things in every world. This fixes the list of creatures even without assuming omniscience. Other facts can still vary.

To see why, take any creature God intends to create in one world. He knows this intention there. Because his intrinsic intellect is the same in every world, the added premise leaves every world possible. The intention must therefore hold in all of them, and so must the creation of that creature. Conversely, a fixed list of creatures fixes the corresponding effective intentions.

If God could freely refrain from creating, the added premise needs scrutiny. One alternative allows the objects of a single act of knowing to vary. [Grant](https://place.asburyseminary.edu/faithandphilosophy/vol29/iss3/2/) develops such extrinsic accounts. A world without creatures poses a particular challenge. Compare [the aloneness objection](https://www.cambridge.org/core/journals/religious-studies/article/abs/aloneness-argument-against-classical-theism/95B23D5B5648C5798632351FCB2C5438) with [a published reply](https://www.cambridge.org/core/journals/religious-studies/article/abs/aloneness-argument-fails/D07FC36BF50F8308335192D738D11706). The equivalence identifies which premise creates the difficulty. It leaves that debate open.

## Where the explanation stands

**The two origins explain how a person’s choice can depend on God and still be the person’s own.** The next step is to explain what makes the choice known to God. Three claims require separate arguments.

1. **Can God tell which act occurred?** The [combined proof](#the-exact-comparison) gives an exact test. Compare any two histories in which the choices differ. Does the evidence from support and direct awareness rule out confusing those histories? If even one such pair survives, the proof gives a model in which the source can miss that difference.

2. **Is the act itself present to God?** A reliable sign can reveal a choice indirectly. In the invitation test, suppose every such sign requires the reply. The giver can then outperform the best uninformed strategy only with direct access to consent. Extending this result to other acts requires a reason why they share the same conditions for access.

3. **Does God understand what the person means?** A correct response could depend on an interpreter who supplies the meaning. One way to locate that understanding is to vary the convention and ask who can still identify the intended meaning. The [test of independent reference](#how-much-independent-reference-is-enough) gives an exact answer for reversible codes.

**Consider a silent intention to help someone else.** Compare forming it with leaving the matter undecided. Keep the person’s abilities, opportunities and outward behavior fixed. Suppose God has reason to keep both options open.

If God has direct access only to acts addressed to him, the intention can escape his notice in this model. If sustaining a power gives him direct access to every use of it, the intention is present to him. Both accounts fit the same relations of dependence.

The open question for systems theology is **why sustaining this person’s act would give God direct knowledge of what the person means by it**.

## Research sections

Each result below states its own assumptions. Pay particular attention to where a new choice can enter a history. Some proofs allow only the source to introduce a difference. Others also allow a person to choose between alternatives with exactly the same prior grounds.

| Problem | Argument or example |
| :-- | :-- |
| Determine what a source can know about a choice | [Combined test](#the-exact-comparison) · [Omissions](#when-every-exercise-can-be-omitted) · [Correcting a judgment](#how-a-fallible-judgment-can-be-corrected) |
| Trace a difference on a possibly infinite order | [First difference](#the-first-difference) · [Attenuation](#how-much-variation-can-survive) · [Support at a limit](#why-unlimited-scope-raises-a-further-question) |
| Follow a record into an intelligent act | [Carriers](#from-carriers-to-information) · [Action](#from-information-to-action) · [Reasons](#from-action-to-reasons) · [Interactive example](#check-the-example) |
| Check the meaning of a signal or an address | [Changing interpreters](#can-the-source-use-what-it-carries) · [Calibration](#how-much-independent-reference-is-enough) · [Direction of an act](#how-to-test-direction-without-assuming-it) |
| Connect self-knowledge to particular effects | [What the source knows](#self-knowledge-creative-power-and-actual-knowledge) · [The particular person](#the-particular-person) · [Absence](#what-an-absence-requires) |
| Extend the argument to many choices | [Whole histories](#from-one-source-to-a-whole-history) · [A collective decision](#one-question-about-many-people) · [Permissible comparisons](#how-far-does-the-aseity-equation-take-us) |
| Determine how much evidence is needed to recognize an absence | [Bounds on positive evidence](#mathematical-appendix-on-positive-evidence) |

## The exact comparison

The [three-recipient example](#three-possible-addressees) used two records. Here is the general test. Choose the histories to compare. Let $S_u$ be the acts that occur in history $u$. Keep the meaning of “act” fixed. A spoken word and the intention to speak it are two different acts.

For each purpose $q$, let $R_q$ contain the choices that the source protects even when unused. Write $H=\bigcap_q R_q$ for the choices protected in every comparison. Group the acts by an independent criterion. Let $K$ be the union of groups that contain at least one act tested by the [invitation argument](#from-one-exercise-to-another).

| Assumption | What it gives us | How it can fail |
| :-- | :-- | :-- |
| The source knows each plan. Each plan is minimal for $S_u\cup R_q$. Plans allow joint restrictions and individual withdrawals. | The plans identify exactly what occurs outside $H$. | One switch controls several acts, or a comparison changes the person’s choice. |
| The source passes each invitation test on its own evidence, with uniform access within each group. | Every act in $K$ is directly available when it occurs. | An independent sign or a delegated answer bypasses the test. Access could also vary within a group. |
| The source knows each directly available act when it occurs. The actual history always remains among the alternatives. | An alternative must retain every such act. | A researcher might be able to recover a fact that the source itself cannot recognize. |

Write $P_u$ for the acts that the plans reveal and $V_u$ for the acts that the tests require the source to see directly.

$$
P_u=S_u\setminus H,\qquad V_u=S_u\cap K.
$$

Read $u\leadsto v$ as “some source satisfying the assumptions could still consider $v$ possible when $u$ is actual.” The [combined theorem](../../../tools/research/DivineKnowledge.lean#L117) says that the plans must agree and the alternative must retain all the acts directly witnessed in $u$. These two requirements suffice.

$$
u\leadsto v \quad\Longleftrightarrow\quad
P_u=P_v\quad\land\quad V_u\subseteq V_v.
$$

The inclusion allows $v$ to add acts to $V_u$. If every step admits a finite path back, replace inclusion by equality. Each step can only add acts, so a return rules out every strict increase. Two histories that look identical because they produce the same record already allow a return in one step.

**Why the test is exact.** Two histories have [identical plans](../../../tools/research/DivineKnowledge.lean#L70) exactly when their $P$ records agree. Each invitation test forces direct access to one act. Uniformity extends that access to the whole group. Knowing each such act when it occurs [excludes every pair that fails the rule](../../../tools/research/DivineKnowledge.lean#L105).

For the converse, give a source direct access to exactly the tested groups. Let it consider every pair satisfying the rule possible. [This source meets all the assumptions](../../../tools/research/DivineKnowledge.lean#L93) and can pass each invitation test. A particular source may know more, but the assumptions alone cannot force a finer distinction.

The tests ask what reply the source could give on the available evidence. They do not assume it knows every reply it could give. Knowing a reply may supply [additional evidence](#can-knowing-the-reply-reveal-who-asked). If knowing a plan already provides an independent reason for the reply, that reason belongs in the [argument about direct access](#the-argument-from-explanatory-priority).

To test a particular question, check whether the answer is the same on every remaining pair. This respects dependencies among choices. If exactly one of A and B can be chosen, a plan revealing B also settles A. The speaker’s motive may still vary.

### When every exercise can be omitted

Suppose that for each act we can find two histories differing on that act alone among the acts under study. Their other consequences may differ. This [omission condition](../../../tools/research/DivineKnowledge.lean#L145) does not require every combination to be possible.

* **With returns**, [the exact condition for identifying every act](../../../tools/research/DivineKnowledge.lean#L171) is that each permanently protected act belongs to a tested group. Support reveals the rest. If a protected act falls outside the tested groups, adding it changes neither record.
* **Without a return requirement**, [identifying every act is guaranteed](../../../tools/research/DivineKnowledge.lean#L185) only when no act is permanently protected, and that condition suffices. Adding a protected act leaves $P$ unchanged and can only enlarge $V$. Even [awareness of every act when it occurs](../../../tools/research/DivineKnowledge.lean#L126) can leave an omission undetected.

These conditions tell us when the source must know which acts occurred. To show that it knows every act **directly**, we would also need a reason for direct access to the acts it can identify through support alone.

## How a fallible judgment can be corrected

The argument has two steps. First ask whether the source understands what each plan makes possible. Then ask whether the plan it actually uses reveals what the person chose.

**Step 1. Check the source’s account of its own power.** A plan $p$ specifies the support the source provides. Write $C(p)$ for the acts it really enables and $B(p)$ for the acts the source believes it enables. We allow these sets to differ. A person still has to choose which enabled acts to perform.

A smaller plan $q<p$ withdraws some support. The comparison concerns alternative ways of acting, so it assumes no division of the divine essence. A plan $p$ is [minimally sufficient](../../../tools/research/ParticularUnderstanding.lean#L25) for a set of acts $S$ if it enables them all and every smaller plan loses at least one.

$$
S\subseteq C(p)\quad\text{and}\quad
\forall q<p,\ S\nsubseteq C(q).
$$

One switch might enable two acts together. Switching it on is then minimal for either act alone and for both together. Minimality asks whether a reduction would defeat a purpose. It places no limit on God’s power.

Consider a single task $e$. We can ask which plans would enable it without assuming that anyone chooses it.

For each task, assume the source can pick a plan that is minimal both in fact and by its own reckoning. Also assume the following rule holds in both accounts. Combining two restrictions preserves exactly the possibilities each restriction allows on its own. This rule can fail if two plans enable the same task by entirely different means.

Let $r$ be the plan chosen for $e$. If another plan $q$ enables $e$, combining the restrictions of $r$ and $q$ still enables it. Minimality rules out a result smaller than $r$, so $r\leq q$. Conversely, any plan at least as generous as $r$ enables $e$. The same reasoning works in both accounts.

$$
e\in C(q)\quad\Longleftrightarrow\quad r\leq q
\quad\Longleftrightarrow\quad e\in B(q).
$$

The [calibration proof](../../../tools/research/ParticularUnderstanding.lean#L150) therefore gives $B=C$ for every plan. The argument assumes that both accounts refer to the same tasks and that the source can carry out each task as specified. [Swapping the meanings of two controls](../../../tools/research/ParticularUnderstanding.lean#L692) shows why confidence in one’s ability alone is insufficient. Even complete mastery of the controls leaves open which opportunities a person uses.

**Step 2. Check the judgment about the actual acts.** Let $S$ be the acts that occur and $T$ the acts the source thinks occur. Suppose the source chooses $p$ as minimal for $T$ and that $p$ is in fact minimal for $S$. Take any act $e\in C(p)$.

Suppose the source can withdraw support for $e$ alone. Then $e$ must occur. If it did not, the smaller plan would still enable every actual act, contradicting minimality. The same argument puts $e$ in the source’s judgment because the two accounts of the controls agree. If every enabled act can be isolated this way, $T=S$.

[The converse](../../../tools/research/ParticularUnderstanding.lean#L92) holds if the plan is minimal for at least one set and every combination of acts is possible. Suppose support for one act cannot be withdrawn separately. Compare a history containing every enabled act with [one containing all the others](../../../tools/research/ParticularUnderstanding.lean#L79). The plan is minimal for both, so it cannot tell them apart. Restrictions on which acts can occur together can remove this ambiguity.

**Finite sets.** The [finite calibration theorem](../../../tools/research/ParticularUnderstanding.lean#L215) replaces individual withdrawal with a test on pairs. For any two distinct options the source must be able to enable either while excluding the other. It must also be able to withdraw everything, combine plans by union and restrict them by intersection.

To exclude one option from a finite set, keep each of the others in turn while excluding that option. Combine these plans and restrict the original plan accordingly. This gives the required individual withdrawal. Under the calibration assumptions the source then knows which acts occur, how its support works and how to withdraw support for each act.

DDF’s [definition of knowingly giving](../../../formal/ddf-lean/DDF/Metaphysics.lean#L802) includes correctly identifying the recipient’s need. The [application to productive agency](../../../tools/research/ParticularUnderstanding.lean#L253) derives that condition when the need consists of the acts requiring support. The giver must intend to help this recipient, reliably deliver the support, follow the selection rule above and face at least one rival assessment. Any different assessment would fail to meet the need minimally. This is a result about practical judgment. It leaves the recipient’s ultimate reasons and the nature of conscious experience open.

## The first difference

When does knowing the state of the source determine everything else? Start with a model in which the source is the only place allowed to introduce a new input. Later we [allow other agents to choose](#from-one-source-to-a-whole-history).

Keep the same positions and the same dependence relation in every case. The source $r$ is present, ungrounded and a ground of every other position. Let $s_x(u)$ denote the state at position $x$ in situation $u$. Write $y\prec x$ if $x$ depends directly on $y$. Require equal inputs to give equal results at every position except $r$.

$$
x\ne r,\quad (\forall y\prec x,\ s_y(u)=s_y(v))
\quad\Longrightarrow\quad s_x(u)=s_x(v).
$$

This rule is called **local determination**. Dependence alone is weaker. A person could depend on the same grounds in two situations and still choose differently. An omitted input or a change in the local rule could also break the implication.

Mark every position whose state differs between two situations. Apply the [aseity equation](aseity-coverage.md) to this set, keeping the full dependence relation when tracing paths. Here a change in either direction counts. The [prayer comparison](#how-the-same-equation-locates-two-origins) counted only occurrences present in one history and absent in the other.

The [difference theorem](../../../tools/research/AseityInformation.lean#L60) says the equation has a unique solution **exactly when agreement at the source implies agreement everywhere for this pair**. There are three cases.

* If the source states differ, the source is the first difference for every position that changes.
* If nothing changes, the solution is empty.
* If the source states agree but some other states differ, any first difference would have identical inputs and unequal outputs. Local determination rules this out, so the equation has no solution.

**Application to creation.** One source may sustain two histories. Does its state differ between them? The [optional gift model](../../../tools/research/AseityInformation.lean#L228) keeps the giver’s intrinsic character fixed and represents giving or refraining in a separate record. If the outcomes differ, either that record distinguishes the source states, another input varies, or the test for a first difference fails.

The example uses [DDF’s model of agency](../../../formal/ddf-lean/DDF/Reality/GroundAndContingency.lean#L618). Recording whether a gift was made identifies a choice. Explaining why it was made and whether it was free are further tasks.

### A single unexplained bit

An infinite chain shows why local determination needs a separate test. Number the positions starting at zero. Zero directly grounds every positive position. Each larger positive number also grounds every smaller positive one. There is one root and a unique solution to the ordinary aseity equation.

Give each position a value of 0 or 1. Fix the root at 0. At each positive position take the exclusive-or of the root value and the next position’s value. This rule depends on both inputs. With the root fixed at 0, each positive position copies the next. [Two histories obey the rule](../../../tools/research/AseityInformation.lean#L210). All the positive positions can be 0, or all can be 1.

Now select only the positions that differ. This excludes the root. For each positive $n$, the equation says that $n$ is marked exactly when no larger position is marked. If any position is marked, all larger positions are unmarked, which forces the very next one to be marked. If none is marked, every position must be marked. Both possibilities contradict the rule.

This is the structure of [Yablo’s paradox](https://www.mit.edu/~yablo/pwsr.pdf). The histories differ by one bit, yet there is no first position where that difference enters.

The [uniform theorem](../../../tools/research/AseityInformation.lean#L109) asks for the test to succeed for **every** locally determined assignment. Even with only two situations and two possible values, this is equivalent to well-foundedness and to validity of Löb’s formula on the associated frame. An infinite regress allows a hidden bit to pass along it. Particular histories can still pass the test on such a frame.

### How much variation can survive?

Can a difference persist if it shrinks as it passes from one position to the next? Give each position a difference $d_x$ between 0 and 1, with zero difference at the source. For each $d_x>0$, assume some immediate ground $y$ satisfies $d_x\le c_{yx}d_y$ for a nonnegative rate $c_{yx}$. This single-ground bound needs separate justification when several inputs act together.

For an acyclic order and $t>0$, the [path criterion](../../../tools/research/AseityInformation.lean#L324) is exact. A difference of at least $t$ can persist at $x$ precisely when some infinite path back through its grounds satisfies one condition. **Multiply the rates along any finite initial part of the path. The product must stay at least $t$.**

To see why, keep choosing a ground that satisfies the bound. Every difference is at most 1, so a product below $t$ could never transmit a difference as large as $t$. Conversely, assign $t$ at $x$ and divide it by the successive products along the path. Assign zero elsewhere. The absence of cycles keeps the assignments consistent.

If all rates are bounded by a common $c<1$, the products tend to zero. The difference disappears. But a loss at every step need not be enough. Set $c_{yx}=1-1/(x+1)^2$ along successive levels. The differences $d_x=x/(x+1)$ meet the bounds with equality. Half a unit survives at level one.

[Both results](../../../tools/research/AseityInformation.lean#L360) depend on the stated transmission rule. A comparison with [physical probes](../physics/record-dynamics.md) would have to account for their own dynamics.

## Why unlimited scope raises a further question

The finite argument combined many small restrictions to withdraw support for just one act. What happens if the source can separate any pair of events but can combine only finitely many restrictions at once?

Index the possible events by real numbers. Allow a set of events to receive support together only if it is closed, meaning it contains the limits of its convergent sequences. Every singleton and every finite union of closed sets qualifies. The [smallest possible plan](../../../tools/research/ParticularUnderstanding.lean#L597) for the events that occur is their [closure](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Sets/Closeds.html#TopologicalSpace.Closeds.gc), the smallest closed set containing them.

Compare a history in which every event occurs with a history missing only the event at zero. Both require [the same support](../../../tools/research/ParticularUnderstanding.lean#L619) because the nonzero numbers approach zero arbitrarily closely. A plan can support zero alone. No plan can support every other point and exclude zero.

Restricting the candidate histories themselves to [closed sets](../../../tools/research/ParticularUnderstanding.lean#L612) restores identification in this example.

**What if the source also keeps unused options open?** The [combined theorem](../../../tools/research/ParticularUnderstanding.lean#L776) compares the closures of possible histories outside $\bigcap_q\overline{R_q}$. Suppose one purpose protects all negative numbers and another protects all positive numbers. The protected sets share no point. Yet zero belongs to both closures, so both plans must include it.

[Exactly two histories fit these plans](../../../tools/research/ParticularUnderstanding.lean#L800). Either no event occurs or only the event at zero occurs. Both histories are closed. The ambiguity arises because a point can lie in every closure even when it belongs to none of the original sets.

The example shows a limit of the finite argument. An application to theology or physics would need a reason why the available forms of support must include their limit points.

## From a mark to a reason

A coded mark identifies a trail only relative to a convention. Copying the mark preserves the same ambiguity. An independent key can resolve it. A map covering both trails can meet the request even if the giver never identifies the requested trail.

The model separates three questions. Which information identifies the request? Which actions can succeed with the information available? What role does the recipient’s benefit play in the giver’s decision?

### From carriers to information

A *carrier* is something that holds a record, such as a mark or a copy. Start with [the model of local determination](#the-first-difference). Which records must be recoverable from the source state?

A position is **well founded below** if there is no infinite chain of progressively deeper grounds starting there. Lean expresses this with the predicate `Acc`. Each record is a function of the local state. Compare the records at all positions that are well founded below.

* If one of those records differs, the source states must differ. Induction carries equality of source states forward to each such position.
* If those records all agree, there is a model in which the source states agree too. At each position well founded below, store just the records from that part of the order. At the remaining positions store all records. Each of these remaining positions has a predecessor in the same region, so it can receive the full set of records without violating local determination. This construction allows arbitrarily large states.

Together these arguments identify [exactly what the source must know](../../../tools/research/AseityInformation.lean#L167) in the sense of [DDF’s partition model](../../../formal/ddf-lean/DDF/FrontierDiscovery/EpistemicLogicCommonKnowledgeAumannAgreement.lean#L52). An event is known when it occurs in every case that has the same available records. The rule also tells us [when the source can identify the actual case](../../../tools/research/AseityInformation.lean#L182). This is a claim about available information. Conscious awareness, reference and understanding require further arguments.

Which groups of carriers can jointly reveal an answer? Suppose a group that suffices still suffices when we add more carriers. [Any such rule for a binary answer](../../../tools/research/AseityInformation.lean#L654) can be represented with binary marks.

Start with a case in which all marks are zero. For each group $T$ that should fail, add a case with ones exactly outside $T$. The members of $T$ see the same zeros in both cases. Every group that should succeed includes a carrier outside $T$, so it sees the difference. This tests exact recovery. A failing group might still have statistical clues.

The same trial admits [independent choices about whose benefit matters](../../../tools/research/AseityInformation.lean#L677). Knowing which carriers reveal an answer cannot by itself identify the giver’s motive.

### From information to action

A decision rule must give the same answer in situations it cannot distinguish. The [general test](../../../tools/research/AseityInformation.lean#L620) follows. **A successful plan exists precisely when each group of indistinguishable situations has at least one action that succeeds in all of them.** Equivalently, if a group has no common solution, some available record must distinguish at least two of its members.

Checking cases two at a time can miss a failure. Suppose there are three circumstances and three actions, each action failing in a different circumstance. Every pair has a common solution. The whole group has none. A single bit separating the first circumstance from the other two suffices to choose correctly, even though the last two remain indistinguishable.

When does success require identifying the need? Assume each case has a remedy. [Every successful policy must distinguish different needs](../../../tools/research/AseityInformation.lean#L449), whatever signal it receives, exactly when no remedy works for two different needs. Otherwise one could give the same signal for a pair with a shared remedy and distinguish all other cases separately.

### From action to reasons

Consider two beneficiaries, A and B. In the [DDF trial](../../../tools/research/AseityInformation.lean#L544), the giver approves a grant that helps both and gives the giver control. The giver rejects a proposal that helps neither and offers no advantage to the giver.

Four possible reasons fit both decisions. The table shows how each reason would apply to two further proposals. A “Yes” means the giver would approve.

| Sufficient reason | Only B benefits, giver retains control | Only A benefits, giver has no control |
| :-- | :-- | :-- |
| A benefits | No | Yes |
| Either benefits | Yes | Yes |
| The giver gains control | Yes | No |
| A benefits and the giver gains control | No | No |

Each possible reason gives a different pair of answers. Two yes-or-no questions are therefore necessary and sufficient among these four candidates, provided both comparisons are available. The test asks whether A’s benefit is decisive here. A giver who loves both people might willingly help either one alone.

The [beneficiary test](../../../tools/research/AseityInformation.lean#L492) extends beyond these four reasons. Suppose an explanation considers only the giver’s advantage and the benefits to people on a specified list. Assume that increasing those benefits or the giver’s advantage can never turn approval into refusal. This makes the rule *monotone*.

Compare each grant with each refusal at least as favorable to the giver. The grant must help someone on the list whom the refusal would leave unaided. That condition also suffices for such a rule to exist. If the rule considers only the number helped, the grant must help more people in every such comparison.

### One theorem for the whole chain

The theorem [`record_to_reason_iff`](../../../tools/research/AseityInformation.lean#L764) combines the test for information, the test for action and the [bounds on what the giver’s decisions can establish](../../../formal/ddf-lean/DDF/Reality/FullnessAndGift.lean#L176). Assume a coherent record of grants and refusals under the stated conditions on perfection and creative freedom. Pick one benefit to test. Call an action *supported* when it meets three conditions.

1. The action succeeds at the task specified before the decision.
2. The giver has accepted a proposal no more favorable than this one. Every compatible monotone rule therefore permits this proposal.
3. Remove just the chosen benefit. The giver has rejected a proposal at least as favorable as what remains. Every compatible monotone rule must therefore reject the proposal without that benefit.

**When must a suitable plan exist?** Group the situations that have identical records at every position well founded below. Each group must have at least one supported action that works for every member. This condition is also sufficient. It guarantees a plan based on the source state in every compatible model.

If even one situation lacks a supported action, more observations of the need cannot supply the missing evidence about reasons. Each model may use its own way of interpreting the records. The theorem establishes what plans are available. It leaves open which plan the giver uses and why.

### Check the example

The [interactive study](../../../explorer/metaphysics.html) uses the rule proved in [`trail_test`](../../../tools/research/AseityInformation.lean#L962). Represent north and south by 0 and 1. A plain request identifies the trail directly. A coded request combines the trail bit with a key bit using exclusive-or (XOR). Copying the mark preserves its ambiguity.

Three conditions must hold together.

1. **The giver can supply a useful map.** Either a combined map covers both trails or the giver can identify the requested trail. A plain request identifies the trail. With a coded request the giver needs both a mark (or its copy) and an available key whose grounds are well founded. A key passed along an infinite chain need not be recoverable from the source.
2. **The record includes a grant without control.** A grant that benefits the recipient and gives the giver control leaves open which consideration was decisive. The test needs a grant that provides the benefit without that advantage.
3. **The record rules out the proposal without the benefit.** The independent veto does this. If the veto is missing, the reason for the grant remains open.

Any application must establish what counts as a benefit, how the marks are interpreted and what evidence the giver has before deciding. The source of a physical record in this example is a mathematical input. Identifying it with the Creator would require a separate argument.

## Can the source use what it carries?

Perfect transmission can conceal who understands the message. Compare two claims.

1. In each model, someone can find an interpretation that gives the right answers.
2. The same interpretation gives the right answers in every model.

The first claim can hold while the second fails. Suppose red means north in one code and south in another. A receiver who changes codes whenever the sender does will always give the right directions. Successful deliveries alone cannot tell us whether the sender, the receiver or both supply the interpretation.

### What can a fixed answer rule rely on?

Begin with the part of the source state whose interpretation we can establish independently across models. Call this the *anchor*. Keep the observations, dependence relations and local laws fixed. Let the remaining labels vary.

[One plan works across all models](../../../tools/research/AseityInformation.lean#L1042) precisely when some plan using only the anchor works. This requires at least one compatible model, at least one available action and a class of models that permits every relabeling that preserves the anchor.

To see why, take two situations with the same anchor. Exchange their raw source labels throughout a compatible model. Leave the dependent states unchanged. Equality between source states is preserved. A corresponding change in how an uncalibrated label is read preserves the observations too.

A plan that works before and after the exchange must give an answer at the first label that works in both situations. Repeat this argument for every situation with the same anchor. The plan must supply an answer they can all share. A [version that tests the reason for a grant](../../../tools/research/AseityInformation.lean#L1071) also requires that the chosen benefit be decisive.

Relabeling can describe the same system in different coordinates. The result limits what an outside reader can infer from the records. A system that adjusts its interpretation along with its code might still understand the meaning. How could a test locate that ability?

### Cross the interpreters

Test a sender in one context with a receiver from another. Let $e_i$ be the reversible code from meanings to marks in context $i$. A receiver from context $j$ decodes with $e_j^{-1}$. Every matched test succeeds because $e_i^{-1}e_i$ is the identity. A test across contexts establishes agreement only if $e_j^{-1}e_i$ returns **every meaning** unchanged. One successful message leaves room for the two codes to disagree elsewhere.

Connect two contexts whenever they pass that test. With at least two meanings, the [exchange criterion](../../../tools/research/AseityInformation.lean#L1141) says the tests force a single code within a system exactly when any two contexts are connected by a chain of successful exchanges. Links can be followed in either direction.

If the network has disconnected regions, we can change the code in one region alone. Even a connected network allows us to change all the labels together. A [known reference code](../../../tools/research/AseityInformation.lean#L1166) fixes the interpretation throughout its connected region.

For tasks with several acceptable answers, [a weaker test suffices](../../../tools/research/AseityInformation.lean#L1120). Choose one meaning per connected region. Every such selection must admit a common successful action. To see necessity, give the selected meanings the same mark in their respective regions. For sufficiency, take the meanings that a given mark actually has across the regions and use an action they share.

### How much independent reference is enough?

An independent check of one meaning fixes its mark throughout a connected region. Assume the checks agree with a single intended dictionary. Label each mark by its meaning in that dictionary. Let $U_C$ contain the meanings left unchecked in region $C$.

When the receiver sees a mark $z$ but cannot identify the region, [the possible meanings](../../../tools/research/AseityInformation.lean#L1194) are $z$ itself and every unchecked meaning from a region where $z$ is also unchecked.

$$
P(z)=\{z\}\ \cup\!\!\bigcup_{C:\ z\in U_C}\!\! U_C.
$$

An established meaning must keep its own mark. Any two unchecked meanings in the same region can exchange marks throughout that region. This proves both directions and gives a concrete rival interpretation for each remaining ambiguity.

* **To identify the exact meaning**, leave at most one meaning unchecked per region. The last assignment then follows by elimination. Compare the [reference result for a complete first-order theory](../../../formal/ddf-lean/DDF/UnifiedReality/MindBioAndFormation/MindSemanticsAndContextuality.lean#L230).
* **To answer a question about meaning**, the answer $q(y)$ [must be constant on each $U_C$, and that suffices](../../../tools/research/AseityInformation.lean#L1238). For a vocabulary of $n$ meanings, let $m$ be the largest number that share an answer. If each individual meaning can be checked at unit cost in any context, exactly $n-m$ checks are needed per region. Leave the largest group with a common answer unchecked and verify all other meanings. Leaving any more unchecked would mix answers.

  This count follows on paper from the Lean criterion. Exact identification costs $n-1$ checks. A question splitting eight meanings into two groups of four costs four checks per region.
* **To act for a specified benefit**, find one action supported for every $y\in P(z)$ for each mark $z$. The [calibrated reason theorem](../../../tools/research/AseityInformation.lean#L1263) applies to the entire union of possible meanings because the receiver cannot see the context.

### An example where each local decision is possible and the shared one fails

A delivery route can visit two of three places, labeled 0, 1 and 2. Name each route by the place it omits. In one community the mark 2 has a fixed meaning. In the other the mark 1 has a fixed meaning. All other reversible assignments are possible.

| A request marked 0 | Possible destinations | A route guaranteed to work |
| :-- | :-- | :-- |
| First community known | 0 or 1 | Omit 2 |
| Second community known | 0 or 2 | Omit 1 |
| Community unknown | 0, 1 or 2 | None |

When the community is known, a route works for every possible request mark. When the community is unknown, no route covers every interpretation of 0. A successful exchange of the two full dictionaries connects the communities. Both 1 and 2 are then fixed, so 0 is fixed by elimination. [Lean checks all three claims](../../../tools/research/AseityInformation.lean#L1282). A full exchange may require many individual observations.

Aligning different codes in this way has a precedent in [group synchronization](https://openaccess.thecvf.com/content/ICCV2021/papers/Dal_Cin_Synchronization_of_Group-Labelled_Multi-Graphs_ICCV_2021_paper.pdf). The question of interpretation is related to [Harnad’s symbol grounding problem](https://www.southampton.ac.uk/~harnad/Papers/Harnad/harnad90.sgproblem.html) and to [interchange interventions in causal abstraction](https://arxiv.org/abs/2106.02997). The mathematical setting is much narrower. Reversible codes, common vocabularies, independently fixed meanings and unaltered behavior under exchange all require argument. A translator with a different vocabulary or an agent who changes course upon being tested need not satisfy them.

## How to test direction without assuming it

The [prayer argument](#who-is-addressed) identifies the intended recipient by a description. For ordinary communication, we can ask how to verify that the act really addresses the intended audience. Defining the two audiences to be identical would assume what we want to prove.

Let $S$ be the audience the speaker selects. Let $f(S)$ be the parties the act actually addresses. Whether those parties receive, accept or act on the message is a further question. Assume two rules.

1. Adding a party to the selection retains everyone already addressed and strictly expands the actual audience.
2. The act treats all unselected parties alike. It could mistakenly address every outsider, but it cannot address only some of them.

With at least three available parties, [these rules force $f(S)=S$](../../../tools/research/MeaningAndFreedom.lean#L178), even in an infinite population. Start by selecting a single person. The actual audience must contain someone because it strictly expands on the audience for the empty selection.

If it contains any outsider, it contains them all. That leaves room for only one further expansion. Yet we can select two more parties in succession, which requires two expansions. So a single selection reaches exactly its intended party. Larger selections retain all selected parties. Including any outsider would include every outsider and leave no room for further expansion.

With only two parties, [a complete swap passes both tests](../../../tools/research/MeaningAndFreedom.lean#L212). [Adding a third possible party](../../../tools/research/MeaningAndFreedom.lean#L228) helps only if doing so preserves the results for the original pair.

### A distinguished recipient

When the intended recipient has a distinctive role, we can use a different test. Assume $f$ preserves and reflects inclusion. In symbols, $S\subseteq T$ exactly when $f(S)\subseteq f(T)$. Assume it is possible to address nobody and possible to address just the distinguished party. We leave open which selections produce these results. The assumptions still allow a systematic swap of names.

Under these assumptions, [one particular input determines whether the act addresses the distinguished recipient](../../../tools/research/MeaningAndFreedom.lean#L755). Which input is it? For [a decisive test](../../../tools/research/MeaningAndFreedom.lean#L782), compare the distinguished recipient with each other party. At least one independently interpreted example must include one member of that pair and exclude the other. Otherwise exchanging their names would leave the examples unchanged.

[Examples excluding the distinguished recipient](../../../tools/research/MeaningAndFreedom.lean#L825) suffice if they collectively cover everyone else and the exclusion is independently established. A lack of response from God cannot by itself establish that nobody addressed him.

In the [model of reference through roles](../../../tools/research/MeaningAndFreedom.lean#L331), a speaker can address the same person under several roles. Hold the reference of each role fixed. The [combined proof](../../../tools/research/MeaningAndFreedom.lean#L838) identifies a particular act that must be absent whenever the speaker omits that recipient. It traces the act’s existence to the common source and its first difference to a choice. If the convention or the recipient changes across histories, the model must represent that change too.

### When meaning needs several constituents

A meaning can depend on several facts together. A [positive basis](../../../tools/research/MeaningAndFreedom.lean#L65) is a set of present facts that settles the answer in every history retaining them. [Such a basis exists](../../../tools/research/MeaningAndFreedom.lean#L84) exactly when no history can retain all the present facts and change the answer. Under the grounding assumptions, [facts common to every history can be removed](../../../tools/research/MeaningAndFreedom.lean#L75). The remaining facts depend on the source. This does not require treating the meaning itself as an additional object.

Some answers depend on absences. The [omission example](../../../tools/research/MeaningAndFreedom.lean#L691) shows why a full record that distinguishes histories can still fail to give a positive basis for a negative claim. In other cases, taking the [common remainder](../../../tools/research/MeaningAndFreedom.lean#L120) of two histories removes the distinguishing activity. It preserves all prior requirements of what remains. Realizing that remainder as another history is a separate question. The worked prayer model realizes it.

## Self-knowledge, creative power and actual knowledge

Suppose God knows his own activity. Under what conditions would that knowledge extend to everything the activity brings about? Start with the special case where the source is the only independent input. We return to creaturely choices below.

Group together situations the subject cannot distinguish. The resulting groups form an information partition $I$. A proposition counts as known in a group when it is true in every situation in that group. Specify the partition independently of the desired conclusion.

Assume that every position depends ultimately on the same ungrounded source, and that equal direct inputs determine equal states everywhere else. Allow every predicate of the represented history to count as a proposition. [Knowing every truth about that history requires exactly two conditions](../../../tools/research/AseityInformation.lean#L1380).

1. Within each group, the source state is the same in every situation.
2. For every pair in a group, the equation for differences has a solution.

The first condition means that the source knows its own state. The second prevents a hidden difference from persisting elsewhere in the history. To see why the conditions suffice, apply the difference theorem. Every history in the group must agree, so every proposition about it agrees too. For necessity, ask for the value at each position in turn.

**What does self-knowledge include?** In the optional gift example, the giver can know both that giving is possible and that refraining is possible. The giver can also know the state the model assigns to the source. Neither fact specifies what that state records.

In this example, [knowledge of what actually happens](../../../tools/research/AseityInformation.lean#L1394) requires the source record to distinguish giving from refraining. Otherwise an infinite chain can carry the difference while the record stays fixed. The example exposes a limit of the record. It leaves open whether a real giver could be unaware of giving.

How many distinctions must the record support? Under DDF’s assumptions about creative freedom, [each possible answer requires a distinguishable information state](../../../tools/research/AseityInformation.lean#L1423). Choose one fitting world for each answer. If two such worlds produce the same signal, the signal cannot settle which answer is right. Under the additional assumption of perfection in all accessible worlds, [an intention that tracks the answer](../../../tools/research/AseityInformation.lean#L1445) attains the bound.

For a single optional gift, giving and refraining require two distinguishable states. For ten possible gifts, choosing one or refraining requires eleven. These counts concern what can differ across possible situations. They say nothing about parts of God, changes over time or the number of divine persons.

## The particular person

Knowing that one sustains speech is a general description. Knowing that one sustains a particular person’s address to a particular recipient is much more specific. When can the former kind of self-knowledge supply the latter?

Let $s$ be the set of events in a history. For this test, every subset of possible events is allowed. Let $A(s)$ list the true descriptions of the subject’s activity, such as *sustaining speech*, *receiving an address* or *giving a particular reply*. A single act may have many descriptions. We need an independent reason for treating each one as known to the subject.

Write $uIv$ if the subject considers $v$ possible when $u$ is actual. A proposition is known at $u$ when it is true in every such alternative. Require $uIu$ so that what the subject knows is true. Assume [positive awareness](../../../tools/research/AseityInformation.lean#L2016) in every history. Whenever a listed description applies, the subject knows it. Hence every alternative retains each true description.

$$
uIv \quad\Longrightarrow\quad A(u)\subseteq A(v).
$$

An alternative can still add descriptions. Suppose also that adding events can only add descriptions. Under these assumptions, [the particularity theorem](../../../tools/research/AseityInformation.lean#L2853) gives a test for knowledge of any single event $e$.

> For positive self-knowledge alone to guarantee that the subject knows of $e$ whenever it occurs, at least one description must apply exactly when $e$ occurs. One such description also suffices.

**Proof.** Compare the history containing $e$ alone with the history containing everything except $e$.

* Suppose every description true in the first history is true in the second. Let the subject consider every history possible that retains all the current descriptions. This satisfies positive awareness, yet the subject can miss $e$.
* Otherwise some description holds in the first history and fails in the second. Adding events preserves it, so it holds whenever $e$ occurs. It fails everywhere else because even the largest history without $e$ lacks it. Knowing that description settles the question.

Calling a relation *knowledge that the person prayed* would assume the conclusion. The argument must first identify the relation independently and then explain why the subject knows it through self-knowledge. **Being the intended recipient of an act is insufficient.** A person can be the intended recipient of an unopened letter.

### Can one act have enough descriptions?

Suppose that when several effects occur together, their descriptions are exactly the union of the descriptions each contributes alone. When indistinguishable histories form groups (an information partition), [full knowledge follows exactly when](../../../tools/research/AseityInformation.lean#L2916) each effect contributes a description no other effect supplies. Otherwise, removing that effect from the complete set leaves every description unchanged.

This is related to [cover-free families in group testing](https://pmc.ncbi.nlm.nih.gov/articles/PMC13265591/). The argument counts distinctions among objects of knowledge. It gives no reason to divide the knower into parts.

A description that applies only to a combination of effects can change the result. Consider two possible events, A and B.

| Actual occurrences | A occurs | At least one occurs | Both occur |
| :-- | :--: | :--: | :--: |
| Neither | No | No | No |
| A alone | Yes | Yes | No |
| B alone | No | Yes | No |
| A and B | Yes | Yes | Yes |

No single column tells us whether B occurs. If A occurs, the last column settles B. If A is absent, the middle column settles B. [Lean verifies](../../../tools/research/AseityInformation.lean#L2931) that these descriptions suffice with return paths and that positive awareness alone can leave B unresolved without them. The column *Both occur* shows why combining descriptions by union would miss this case.

### What an absence requires

Return paths explain when knowing every actual occurrence also reveals an absence. If $uIv$, a *return path* is a finite sequence of information steps from $v$ back to $u$. Histories indistinguishable by the same record allow a return in one step. The steps compare possible histories and have no temporal meaning.

The [return path theorem](../../../tools/research/AseityInformation.lean#L2035) gives a precise equivalence. Every information step admits a return exactly when the following inference works for every proposition.

> If the subject knows the proposition wherever it is true, the subject also knows its negation wherever it is false.

In one direction, a known positive fact must persist at every step. If a proposition known wherever true first became true along a path, it would have to remain true all the way back. That would contradict its initial absence.

In the other direction, suppose $uIv$ but there is no path back. Consider the proposition *this history is reachable from $v$*. It stays true after every step from a history where it holds. It is false at $u$, yet $v$ itself remains possible there. So the subject cannot know its negation at $u$.

To distinguish histories [with returns](../../../tools/research/AseityInformation.lean#L2069), it suffices for their lists of known descriptions to differ. Without a return requirement, no list may be contained in the list for any other history. Mathematicians call a collection of mutually incomparable sets an *antichain*. Both results require knowledge wherever the description holds. A single failure to notice something cannot establish its absence.

## From one source to a whole history

The [self-knowledge theorem](../../../tools/research/AseityInformation.lean#L1380) treats the source as the only possible origin of a new difference. Applying it unchanged to human freedom would settle the question by assumption. A person might depend on God for existence and still be able to make a different choice with the same direct inputs.

Allow a choice at every position in a set $U$, including the source. At all other positions require [local determination](../../../tools/research/AseityInformation.lean#L1503). Let $D$ contain the positions where the subject knows each true description of the local state whenever it holds. Assume at least one position in $U$ and at least two possible local states.

**Which truths can the model represent?** DDF’s [definition of omniscience](../../../formal/ddf-lean/DDF/Theology/ClassicalAttributesCoherence.lean#L63) covers every predicate of the modeled worlds. Complete knowledge of a history guarantees that level of knowledge [for every information partition](../../../tools/research/AseityInformation.lean#L1488) only if distinct worlds have distinct histories. A history recording sounds alone cannot distinguish prayer from rehearsal when the words sound alike.

The definition also treats all logical consequences of the available information as known. It leaves open how a conscious subject grasps those consequences.

When histories distinguish worlds, the [main theorem](../../../tools/research/AseityInformation.lean#L2176) gives three conditions. Together they are necessary and sufficient for positive knowledge to guarantee every truth across **all** compatible histories and all information relations that keep the actual world possible.

1. **Cover every independent choice.** Require $U\subseteq D$. This includes the source’s own free acts.
2. **Exclude hidden cycles and infinite chains.** Remove every direct dependency touching a position in $D$. The remaining relation must be well founded. Otherwise a difference can persist indefinitely outside the known positions.
3. **Distinguish the local states.** With return paths, different states need different lists of true descriptions. Without returns, the lists must also be incomparable by inclusion.

To prove sufficiency, compare two histories the subject cannot distinguish. The third condition makes them agree at every covered position. If they differ elsewhere, the second condition gives a first disagreement. The first condition places it outside the points of free choice. Its inputs agree, so local determination rules it out.

For necessity, a missing choice can vary alone, a hidden chain can pass along one bit, and inadequate descriptions can hide a change at a choice point. [Two histories with two possible values](../../../tools/research/AseityInformation.lean#L1599) suffice to exhibit either of the first two failures.

A particular law may reveal choices indirectly. When the model and partition are fixed, the [test for that model](../../../tools/research/AseityInformation.lean#L1512) examines only pairs of histories the subject might confuse. The subject must know the source state and distinguish creaturely choices whenever their direct inputs agree. For each pair the [difference equation](#how-the-same-equation-locates-two-origins) must have a unique solution on the positions that change in either direction.

A first difference is a changed position with no changed prior ground. A solution exists precisely when every difference is first or has a first difference among its grounds. To obtain the [result for all possible laws](../../../tools/research/AseityInformation.lean#L1605), first remove the dependencies touching known positions. Then test the aseity equation for every possible selection of the remaining positions.

### Same aseity equation, different knowledge

Number the positions from zero. Only the source at zero can vary independently. Every positive position depends directly on zero. In the first system, position $n>0$ has one additional input, $n+1$. In the second, every larger position is a direct input. The systems have [the same strict ancestors and the same aseity equations for every selection of positions](../../../tools/research/AseityInformation.lean#L1663). Yet they require different observations.

| Additional direct inputs | Positions the subject must know to cover every locally determined law |
| :-- | :-- |
| [Next position only](../../../tools/research/AseityInformation.lean#L1669) | Know zero and positions arbitrarily far out. |
| [Every larger position](../../../tools/research/AseityInformation.lean#L1698) | Know zero and all but finitely many positions. |

[Knowing every even position](../../../tools/research/AseityInformation.lean#L1722) suffices in the first system. In the second, each odd position can copy the next odd position, bypassing all the known evens. **Knowing which positions ultimately depend on which others can hide a crucial detail about their direct inputs.** For a finite comparison see [Gadouleau, Richard and Riis on Boolean networks](https://arxiv.org/abs/1409.6144).

## One question about many people

Suppose a partnership requires everyone’s free consent. The source has to decide only whether to grant it. Must the source be able to distinguish each person’s assent to answer this one yes-or-no question?

Assume each person’s assent contributes some evidence. When several people assent, the source receives the union of their contributions along with the same background information. This *pooling* rule concerns the evidence available before reasoning begins. The source may reason with it in any way.

Compare unanimous consent with a case missing only the assent of participant $i$. To give different answers, the source needs some evidence present in the first case and absent in the second. By pooling, this evidence must come from $i$ alone. Nobody else supplies it, even when all the others agree.

That evidence identifies the assent of $i$ in every group. Repeat the comparison for each participant.

[The result](../../../tools/research/MeaningAndFreedom.lean#L1164) holds even for infinitely many participants. It requires [only unanimity and each single omission](../../../tools/research/MeaningAndFreedom.lean#L1222). One yes-or-no decision can therefore require evidence specific to every individual, even though the final answer alone never lists those individuals.

Two counterexamples mark the boundary.

* Without pooling, a [single collective signal](../../../tools/research/MeaningAndFreedom.lean#L1433) can record unanimity. It arises only when everyone agrees and identifies no individual assent.
* If everyone always agrees or everyone always declines, [a signal that somebody agreed](../../../tools/research/MeaningAndFreedom.lean#L1463) settles the question. This case lacks the individual omissions needed for the proof.

The conclusion so far is about information. A label could distinguish one person’s assent. The [model of direct awareness](../../../tools/research/MeaningAndFreedom.lean#L1276) goes further when every other concrete event stays fixed. Then only the act itself can supply the required distinction.

## How far does the aseity equation take us?

The argument for individual consent compares different combinations of choices. Which of those combinations are possible? The aseity equation tests their dependence on prior grounds. Other laws may still exclude them.

Let $B$ contain the facts common to histories $u$ and $v$. Let $D$ contain the first positive differences in $u$, the facts found only in $u$ that have no prior ground found only in $u$. Choose any set $S$. Keep the common facts and just the members of $D$ selected by $S$.

$$
B\cup(D\cap S).
$$

Each first difference depends only on facts in $B$. None depends on another first difference. We can therefore [retain any selection of them without changing the source or violating the aseity equation](../../../tools/research/MeaningAndFreedom.lean#L1048).

Even keeping all of $D$ may leave out later effects. If the equation for differences has a solution, [each omitted fact from $u$](../../../tools/research/MeaningAndFreedom.lean#L1079) in that case depends on at least one member of $D$.

Why can’t we use every such selection to test the source? In the [prayer model](../../../tools/research/MeaningAndFreedom.lean#L1556), removing the invocation but keeping the decision still satisfies the grounding conditions. Yet the model requires every decision to address someone to have its corresponding expression. No original history contains just the decision.

There are two ways to justify a test. Show that the comparison is genuinely possible while the conditions of access stay fixed. Or leave the histories intact and show, by explanatory priority, that the outward sign cannot be a reason for the reply.

### Testing every choice individually

In this model, [the ability to decide correctly in every such comparison](../../../tools/research/MeaningAndFreedom.lean#L1302) is equivalent to direct access to every positive first difference. The [two origins theorem](../../../tools/research/MeaningAndFreedom.lean#L1312) then traces each positive difference back to a choice the source can encounter directly. Later consequences may still go unobserved.

Assuming that the source can make every such decision would move the original problem into a premise. For each free act, we need to establish three things.

1. The choice is a first difference in a comparison we can justify.
2. Some good requires the source itself to respond differently in the two cases.
3. No independent sign or collective signal can supply the needed information.

Consider two choices that are equally fitting under the same permission. The power to sustain either one gives no reason by itself to respond differently to them.

## Mathematical appendix on positive evidence

Without return paths, an alternative can add an act while retaining every fact already known. How many additional yes-or-no descriptions would rule out those alternatives? The numbers below count distinctions in a model. They measure no divine memory capacity or sequence of computations.

**Choosing all the descriptions freely.** With $m$ yes-or-no questions, return paths let us distinguish $2^m$ states. Without returns, positive evidence alone requires a family of lists in which no list contains another. By [Sperner’s theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SetFamily/LYM.html#IsAntichain.sperner) the maximum is $\binom{m}{\lfloor m/2\rfloor}$. Taking every list of size $\lfloor m/2\rfloor$ attains it.

[Lean verifies both bounds](../../../tools/research/AseityInformation.lean#L2792). For eight states, three questions suffice with returns. Without returns, four questions allow only six incomparable lists, while five allow ten. So five questions are necessary and sufficient.

**Keeping the existing descriptions.** Suppose different histories already have different lists. An added description that stays true whenever the list grows [cannot prevent one list from containing another](../../../tools/research/AseityInformation.lean#L2248). A known decision to refrain, true only for the empty list, [suffices exactly when](../../../tools/research/AseityInformation.lean#L2358) no nonempty list is contained in another distinct list. Giving an absence a name still leaves us to explain how the subject knows it.

How far can $k$ additional questions take us if we can choose them freely? The [exact test](../../../tools/research/AseityInformation.lean#L2315) is whether we can give the original lists ranks from $0$ to $2^k-1$ so that every strict inclusion increases the rank.

* **Why a rank is necessary.** Rank each list by the number of distinct extra answer patterns used by its strict subsets in the family. Its own pattern must differ from all of theirs. This keeps the rank below $2^k$ and makes it increase strictly whenever the list grows.
* **Why a rank suffices.** Write each rank in binary with $k$ bits and reverse every bit. Whenever the rank increases, at least one previously positive answer becomes negative. The new list therefore cannot contain the old one.

This proof also covers infinitely many histories. In a finite nonempty family, rank each list by the length of the longest chain ending there, minus one. If the longest chain has $H$ lists, exactly the condition $H\le 2^k$ is needed.

For $n$ independently optional gifts, the longest chain begins with no gifts and adds one at a time. There are $n+1$ lists, so $k$ additional questions suffice exactly when $n+1\le 2^k$. The [bound and construction](../../../tools/research/AseityInformation.lean#L2331) recover a classical result on systematic unidirectional error detection. See [Freiman on the Berger, Smith and Freiman sum code](https://research.ibm.com/publications/optimal-error-detection-codes-for-completely-asymmetric-binary-channels).

**When must the extra questions encode the number of gifts?** Suppose $n+1=2^k$. Then [every sufficient choice of $k$ questions](../../../tools/research/AseityInformation.lean#L2525) gives two lists the same extra answers exactly when they contain the same number of gifts.

Every chain adding one gift at a time uses every available pattern. Swap the order of two consecutive additions. Only one intermediate list changes, and only one pattern remains available for it. Repeated swaps connect any two lists of the same size. Different sizes require different patterns because a single chain visits them all. No symmetry assumption is needed.

For three gifts, one assignment for counts zero through three is `11, 10, 01, 00`. Of the $4^8=65{,}536$ assignments, exactly two work. The second swaps the middle patterns.

For two gifts, eight of $4^4=256$ assignments work. Six group lists by size. Another solution records the absence of each gift separately, so it distinguishes the two one-gift lists. Here $3<4$ and the equality assumption no longer holds.

To repeat the check, encode subsets as bit masks. Reject an assignment if a proper subset’s extra positive bits all occur in the pattern for its superset.

These bounds show how descriptions of one activity can distinguish many effects. We leave the question of priority for the combinatorial results open. Even a complete set of answers can come from [reliable outward expressions](#a-counterexample-even-with-perfect-information). The remaining question concerns [direct knowledge of the act and its meaning](#where-the-explanation-stands).

## Checking the proofs

| File | What to inspect |
| :-- | :-- |
| [AseityInformation.lean](../../../tools/research/AseityInformation.lean) | Grounding, records, action and the [transition to a subject's knowledge](../../../tools/research/AseityInformation.lean#L1472). |
| [ParticularUnderstanding.lean](../../../tools/research/ParticularUnderstanding.lean) | Minimal plans, causal competence, protected choices and limits. |
| [MeaningAndFreedom.lean](../../../tools/research/MeaningAndFreedom.lean) | Authorship, the [first differences](../../../tools/research/MeaningAndFreedom.lean#L993), roles, assent and access. |
| [DivineKnowledge.lean](../../../tools/research/DivineKnowledge.lean) | Imports all three. Inspect [the common data](../../../tools/research/DivineKnowledge.lean#L31), [epistemic premises](../../../tools/research/DivineKnowledge.lean#L58), [exact criterion](../../../tools/research/DivineKnowledge.lean#L117) and [worked model](../../../tools/research/DivineKnowledge.lean#L212). |

The first three files can be checked independently. The fourth uses their compiled modules. With the [DDF Lean project](../../../formal/ddf-lean/README.md) built, run this in PowerShell from the research directory. Generated modules stay in `build/research/divine-knowledge`.

```powershell
$previousPath = $env:LEAN_PATH
$previousTemp = $env:TEMP
$previousTmp = $env:TMP
$out = [IO.Directory]::CreateDirectory((Join-Path $PWD 'build/research/divine-knowledge')).FullName
Push-Location -LiteralPath formal/ddf-lean
try {
    $env:TMP = $env:TEMP = $out
    $env:LEAN_PATH = "$out;$previousPath"
    foreach ($name in 'AseityInformation','ParticularUnderstanding','MeaningAndFreedom','DivineKnowledge') {
        lake --no-cache env lean -DwarningAsError=true -R ../../tools/research -o "$out/$name.olean" "../../tools/research/$name.lean"
        if ($LASTEXITCODE -ne 0) { throw "Lean failed on $name" }
    }
} finally {
    $env:LEAN_PATH = $previousPath
    $env:TEMP = $previousTemp
    $env:TMP = $previousTmp
    Pop-Location
}
```

From the research directory with the [library server](../../../tools/research/README.md) running, use `node explorer/test-aseity.mjs` with its port number to compare every setting against the exact rule.

[Main result](#what-the-two-kinds-of-evidence-settle) · [Open questions](#where-the-explanation-stands) · [Research sections](#research-sections) · [Systems theology](README.md)
