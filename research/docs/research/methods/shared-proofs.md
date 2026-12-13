# Which proofs actually connect the twelve areas?

[Findings](../findings.md) · [Source graph](../../../tools/research/README.md) · [Calculate the covers](../../../tools/research/reuse.py) · [All reference paths](../library/reuse.json)

The most widely shared theorem in this search validates a catalog. If the goal is to find mathematics that different researchers can reuse, the reason a theorem appears matters as much as the number of times it appears.

## A reproducible comparison

Start at each of the 594 registered conclusions. Follow one or two direct references from theorem terms to other theorems. Stop before any other registered conclusion. Keep an endpoint with a source range, a name outside the private namespace and at least two different primary areas among its users. Generated intermediate proof terms may occur. Count a conclusion once per endpoint and keep one shortest route. Read areas from the registry, since a historical ID prefix can differ from the assigned area.

This produces **676 shared theorems and 1,796 routes**. Call a set a cover when every area has at least one registered conclusion with a route to a member. It need not reach every conclusion within that area.

| Candidate pool | Smallest cover | Number of smallest covers | In every smallest cover |
| :-- | --: | --: | :-- |
| All 676 | 3 | 34 | [ConstraintTransfer.catalogOk_of_bool](../../../formal/ddf-lean/DDF/Reality/TypedBridgeConstitution.lean#L169) |
| Exclude just that check | 4 | 17,847 | None |

The named check converts a successful Boolean test on a list of transfers into the corresponding proposition. Its ubiquity records a property of the formal architecture. It gives little guidance about the substantive questions in each field. Excluding it tests how much the three-theorem result depends on that convention. Other formal infrastructure remains eligible.

## One four-theorem reading route

| Lemma | Areas reached within two steps | A comparison to try |
| :-- | :-- | :-- |
| [Protection removes the specified routes](../../../formal/ddf-lean/DDF/CorruptionAndFormation/RedemptionHealingAndConsummation.lean#L53) | CHR, FIN | Compare `K.CHR.009` with `K.FIN.012`. What can change about access while consent stays fixed? |
| [Sustained average expansion bounds past extent](../../../formal/ddf-lean/DDF/DeepReality/BGVGeodesicIncompleteness.lean#L257) | MAT, ONT, PHY | Trace `K.PHY.003` and `K.ONT.029`. A bound on past extent still leaves the question of a first instant. |
| [A geometric envelope eventually falls below any positive threshold](../../../formal/ddf-lean/DDF/Foundations/DiscreteAffineDynamics.lean#L191) | BIO, MND | Compare the contraction in `K.BIO.021` with `K.MND.035` and `K.MND.037`. Locate the step that supplies a ratio strictly below one in each model. |
| [A split observation fiber defeats a readout](../../../formal/ddf-lean/DDF/Foundations/ModalAndOntology.lean#L679) | HIS, HNG, INS, MAT, ONT, PER, SUF | `K.HIS.044` concerns what testimony can settle. `K.INS.065` concerns a common decision. In both, find states giving the same record and a different target. |

The final row suggests a reusable design. Record two conflicting states and the observation on which they coincide. Search for one additional measurement that separates this pair. Then check every remaining pair that needs a different answer. [The contrast sweep](contrasts.md) does this under a common offset and failures. [TextLogic interviews](../text-to-logic/REUSE.md) do it for finite named profiles. Their admissible observations and error assumptions differ.

## Check the count twice

The first calculation visits each candidate once. For every subset of the twelve areas it stores the minimum number of selected lemmas, the count of ways to attain it and the intersection of those selections. For a tie, add the counts and intersect the compulsory members. A lemma is either included or omitted, so no ordering of the same set gets counted twice.

For an independent calculation let $n(S)$ count candidates whose entire area set lies inside $S$. Inclusion-exclusion gives the number of covers of size $k$ as

$$
\sum_{S\subseteq U}(-1)^{|U|-|S|}\binom{n(S)}{k}.
$$

Each selected set contributes one if its union is $U$ and zero otherwise. The counts for sizes zero through three are 0, 0, 0, 34. With the catalog check removed, counts through four are 0, 0, 0, 0, 17,847. Both calculations use the same extracted graph. This is a finite repository result, sensitive to the two-step cutoff, bundling, primary areas and reference extraction. It does not establish that every use is logically indispensable.

From the research directory in PowerShell run

```powershell
python -B tools/research/proofs.py build
python -B tools/research/reuse.py --check
python -B tools/research/library.py show K.HIS.044
Import-Csv build/research/reuse.csv | Where-Object lemma -Like '*.no_readout_of_fiber_split'
```

The CSV preserves the intermediate theorem when there is one. In the explorer choose the **shared theorem** relation. Each path records references from the compiled expressions before pruning. For the kernel's verified dependency relation choose **proof**.
