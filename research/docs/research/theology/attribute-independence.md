# What can change while every grounding fact stays fixed?

[Try the test](../../../explorer/aseity.html) · [Study map](divinity.md) · [Lean experiment](../../../tools/research/AseityIndependence.lean) · [Causal adequacy](../../../formal/ddf-lean/DDF/UnifiedReality/MetaphysicsAndTheology/GroundingUnityNecessityAndCausalAdequacy.lean#L715) · [Intrinsic gain](../../../formal/ddf-lean/DDF/UnifiedReality/JusticeAndInstitutions/RootedDecisionAndIntrinsicGain.lean#L374)

Suppose we know every grounding fact in two possible worlds. In both, the very same being is the unique ungrounded source. It directly grounds the sole creature present. The creature in one world is absent from the other. We even grant the existing model’s structural conclusions of noncomposition and pure act, together with grounding reach over both worlds.

**All eight combinations of formal intelligence, intention and moral goodness remain possible in this model**, even when we fix the source’s causal capacity and require every pure perfection of either creature to pass the transfer test. The result turns on what it means to account for a creature’s qualities.

## One scale shared by two tests

On each axis, let $f$ be what the source possesses formally and $K\ge f$ its causal capacity. These are nonnegative integers. The actual creature has level one on each axis, the alternative creature level two. A formal attribute holds at level one or higher. DDF counts a demand $d$ as met when

$$
d\le f\quad\text{or}\quad d<K.
$$

A strict margin allows the source to meet a demand without possessing the quality in the same form. Mere equality of capacity to demand gives no such margin. [The transfer proof](../../../tools/research/AseityIndependence.lean#L93) uses DDF’s equivalence between meeting these coordinate demands and transferring every pure perfection realized by the relevant creatures.

We add a substantive hypothesis. Each axis uses the **same** $f$ and $K$ as its realized intrinsic stock and ceiling. The actual dependent creature offers a unit transfer. The possible gain from amount $t$ is $\min(K-f,t)$. No gain from the available unit on every axis therefore means saturation on every axis. This identification of two scales goes beyond aseity.

## Exactly half of the six-answer patterns occur

Record the three formal qualities and three more answers. Does the source meet actual demand? Does it meet demand in both worlds? Is possible gain zero on every axis? [The classification](../../../tools/research/AseityIndependence.lean#L209) proves three conditions are together necessary and sufficient.

1. Meeting demand in both worlds implies meeting actual demand.
2. Possessing all three formal qualities implies meeting actual demand.
3. **Meeting actual demand together with zero possible gain implies all three formal qualities.** Saturation closes the strict capacity route, so each unit demand must be met formally.

There are 32 realizable patterns among 64. Necessity holds for arbitrary natural levels and capacities in the experiment. Sufficiency constructs a valuation for each permitted pattern. The count assigns no probabilities.

## What would distinguish the eight alternatives?

Fix every capacity at three and allow every formal level to be either zero or one. All eight assignments cover both creatures by strict margins. Every one also yields a gain of one from the same available unit. In fact, all three responses coincide across assignments for every amount from zero through two. If the menu were enlarged to permit a test above two, each response would distinguish formal level zero from one. [The exact threshold](../../../tools/research/AseityIndependence.lean#L234) follows from the two gaps of three and two.

These are counterfactual valuations of the DDF quality coordinates. Whether a causal capacity can genuinely account for intelligence without formal intelligence is a philosophical premise to examine. The experiment also distinguishes possible gain from any decision to take it. Establishing a motive for creating a beneficiary requires [evidence about what the giver would choose or refuse](fullness-and-gift.md).

## What happens if producing and receiving come apart?

An artist can produce a blue surface without being blue. That example warns us that producing and possessing a quality are different. It leaves a deeper question. If the artist lacks blue coloration, why would the surface have to be capable of supplying it? Color is an illustration of the inference form. Whether intellect or goodness behaves like it is the point in dispute.

The distinction has a theological precedent. Aquinas distinguishes the form of a perfection from the higher mode in which a cause can possess it in [*Summa Theologiae* I.4.2](https://www.newadvent.org/summa/1004.htm#article2). In [I.25.1](https://www.newadvent.org/summa/1025.htm#article1) he distinguishes acting on another from being receptive to change. He also grounds active power in actuality. The numerical alternatives below isolate one issue in that argument. They do not encode his full account of actuality, perfection or analogical predication.

Keep the source, both creatures, every dependency and the same formal levels $f_i$. Allow two ceilings, $K_i$ for producing and $H_i$ for receiving. The equations become

$
(d\le f_i\ \lor\ d<K_i), \qquad G_i(t)=\min(H_i-f_i,t).
$

[The second classification](../../../tools/research/AseityIndependence.lean#L430) gives **46 possible patterns**. Only the first two implications survive. The 14 additional patterns are exactly the seven incomplete triples of formal qualities, each with actual adequacy and zero possible gain, counted once with and once without adequacy in the other world.

Take $K_i=3$ throughout and $H_i=f_i$. Every assignment $f_i\in\{0,1\}$ covers demand in both worlds, and every nonnegative offer has possible gain zero. This time **even arbitrarily large offers cannot distinguish the eight alternatives**. Compare the threshold above two when there was just one ceiling. The observation that looked decisive was relying on the identification of the ceilings. In the [interactive test](../../../explorer/aseity.html#cube), leave the qualities unchecked, select both worlds and zero gain, then change only the rule relating the ceilings.

## How much of a connection would suffice?

Allow separate intrinsic stock and ceiling with gap $g\ge0$. Suppose a particular offer $t$ has possible gain at most $b\ge0$. A one-sided hypothesis links causal margin to that gap,

$
K-f\le a g+\delta,\qquad \min(g,t)\le b,\qquad a>0,\quad\delta\ge0.
$

Here $a$ converts units and $\delta$ allows for unexplained margin. Fix a target level $0<q\le d$. Under what conditions does every adequate source reach $q$? The [whole-step theorem](../../../tools/research/AseityIndependence.lean#L333) and [continuous theorem](../../../tools/research/AseityIndependence.lean#L363) each prove both directions.

| Scale for formal level, capacity, demand and target | Exact condition forcing $f\ge q$ |
| :-- | :-- |
| Whole numbers | $b<t$ and $ab+\delta < d+2-q$ |
| Nonnegative real numbers | $b<t$ and $ab+\delta \le d-q$ |

If $t\le b$, the offer itself caps every response. Otherwise $g\le b$. A rival on whole steps has $f\le q-1$ and needs $K\ge d+1$. Hence the two-unit difference. A continuous rival can use $f=q-\varepsilon$ and $K=d+\varepsilon$ for any sufficiently small positive $\varepsilon$. That rival approaches the boundary without attaining it. Only the continuous result is independent of a choice of indivisible step.

**Example.** Set $q=d=t=a=1$, $\delta=0$, $b=0.1$. The whole-step test forces formal possession. A continuous rival takes $f=0.95$, $K=1.05$ and $g=0.1$. Raising the demand to two while keeping the target at one restores the implication on both scales. The second creature contributes a genuine margin only if there is an independent reason to trust the scale and the stronger demand.

If conversion is unknown and $\delta=0$, [the continuous result across all positive rates](../../../tools/research/AseityIndependence.lean#L389) holds precisely for zero possible gain on a positive offer. A different assumption with a similar name changes everything. **No conversion premise at all** permits $g=0$ alongside arbitrary causal margin. This is the two-ceiling example.

## Which argument should we pursue?

We need a reason to relate active power to formal possession. Imagine a report whose answer tracks the truth when the facts change. A source that understands the question and a source that merely relays an informed answer can agree on every report. Intervene on the relay while preserving the question. Can the same source correct a new error, distinguish the reason for the correction, and answer a new question? Access to another informed source must be accounted for. This would test a proposed account of understanding. A capacity to receive something from the questioner has no obvious role in it.

Treat intelligence, intention and moral goodness separately. For intention, vary the route to an end while keeping the end feasible. For goodness, [hold benefit fixed while varying control](fullness-and-gift.md). For personal identity, [change who bears the relevant relation](aseity-connections.md). A finite record can support several policies. State which alternatives each test actually excludes. A history in which the relevant contrast never arises leaves that issue open.

From the research directory with the imported DDF modules built, run

~~~powershell
Set-Location -LiteralPath .\formal\ddf-lean
lake --no-cache env lean -DwarningAsError=true ../../tools/research/AseityIndependence.lean
~~~
