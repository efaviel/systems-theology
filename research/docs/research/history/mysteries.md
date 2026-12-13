# What can we learn now from an older record?

[Explore the timeline](../../../explorer/history.html) · [Read the 30 case records](mysteries.json) · [Replay two calculations](#two-calculations) · [Choose an investigation](#where-to-look-next) · [Return to Scripture](#what-this-changes-for-biblical-history)

A wave reached Japan in January 1700. People who recorded it had felt no local earthquake. Across the Pacific, Indigenous communities preserved accounts of shaking and inundation. Coastal forests sank. Could one rupture send a wave to Japan at the recorded time while also producing the land movements and sand deposits found in North America?

[Japanese records and North American geology](https://pubs.usgs.gov/publication/pp1707) connect the two coasts. [Indigenous accounts](https://pubs.usgs.gov/publication/fs20253050/full) also preserve histories of more than one earthquake in the region. In a [comparison of 37,500 simulated ruptures](https://www.usgs.gov/publications/combining-multisite-tsunami-and-deformation-modeling-constrain-slip-distributions-1700), seven ruptures spanning the margin fit all three kinds of observations. Some sequences of three or four ruptures could also fit. A single great earthquake fits the evidence best. Its precise pattern of movement remains open. [Inspect the Cascadia case](../../../explorer/history.html#puzzle-cascadia).

For systems theology, the distinction between an observation and its explanation matters. A witness can be right about an event while later interpreters are wrong about its cause. A community can also possess a skill for centuries before an outside researcher finds a way to measure its results. The DDF discussion of public memory gives the key question. How did each record come into contact with the event?

These cases are a selection from public work by communities, curators and researchers. They range from questions largely settled to proposals still missing a decisive observation. Dates refer to the phenomenon, object or study named on the card. The era headings locate cases on a shared timeline. Local histories keep their own periods and names. The tests suggest further work unless a cited study or the replay below explicitly reports the result.

## What changed recently?

The date of a study tells us when researchers made a particular comparison. A technique may have existed for years before the right material became available.

* **2016.** A [comparison of cuneiform fragments](https://pubmed.ncbi.nlm.nih.gov/26823423/) recovered an ancient strategy for following a planet. That same year a [digital reconstruction of the En-Gedi roll](https://pmc.ncbi.nlm.nih.gov/articles/PMC5031465/) gave scholars access to writing that opening the roll could destroy.
* **2021.** Measurements of [individual growth rings from Newfoundland](https://pmc.ncbi.nlm.nih.gov/articles/PMC8770119/) let researchers count from a sharply dated atmospheric event to the year the trees were cut.
* **2024.** In Peru, [a model proposed places to search](https://pmc.ncbi.nlm.nih.gov/articles/PMC11459208/). Researchers checked the terrain and reported 303 additional figures. The question of why people made them still depends on archaeology.
* **2025.** A [seasonal rainfall reconstruction in Yucatán](https://www.repository.cam.ac.uk/items/b3c1147a-22c8-4f70-bd24-bcbc817685d0) let researchers compare particular droughts with activity in different cities. How closely the two histories align depends on the uncertainty in both clocks.

## Two calculations

### Did a royal scholar see the solar storm?

Three reports to Assyrian rulers describe unusual redness in the sky. Hayakawa and colleagues use the writers’ careers to estimate [a date range for each report in table 1](https://iopscience.iop.org/article/10.3847/2041-8213/ab42e4). A [2024 study of larch rings](https://www.nature.com/articles/s43247-024-01618-x) places an extreme particle event in 664 to 663 BCE. Intersect those intervals before interpreting the color of the sky. [Inspect the sky reports](../../../explorer/history.html#puzzle-assyrian-sky).

| Tablet | Estimated years BCE | Years shared with the particle event |
| :-- | :-- | :-- |
| Rm211 | 679 to 655 | 664 and 663 |
| K748 | 677 to 666 | None |
| 80-7-19,19 | 679 to 670 | None |

If we extend each career window by two years at both ends, K748 enters the comparison. At six years all three qualify. Those extensions are sensitivity tests. The published dates stay as given. Even for Rm211 we would need to distinguish a report of an observation from a quoted omen, test aurora against twilight and explain why that particular particle event should have produced a visible glow there.

### Two ways to reach the same place in the sky

[A Babylonian calculation](../../../explorer/history.html#puzzle-babylon-jupiter) uses Jupiter’s apparent daily displacement. [Ossendrijver’s comparison of five tablets](https://www.math.drexel.edu/~tolya/Ossendrijver%20%5B%20Time-velocity%20graph%20%5D.pdf) connects numerical instructions with trapezoid procedures. In modern units the initial rate is 12/60 degrees per day. After sixty days it is 9/60 + 30/3600. Averaging the two rates and multiplying by sixty gives **10¾ degrees**.

Would recovering that total alone disclose the method? Compare a rate declining linearly with a constant rate equal to the same average. The constant model is a comparison constructed here. The figures below are predictions from the two rules.

| Day | Declining rate, displacement in degrees | Constant rate, displacement in degrees |
| :-- | --: | --: |
| 0 | 0 | 0 |
| 30 | 91/16 | 43/8 |
| 60 | 43/4 | 43/4 |

The midpoint separates the rules by **5/16 degree**. Suppose each rule can fit its own unknown starting longitude, constant across all three readings. Each reading is allowed the same absolute error under each rule. Shifting one curve by 5/32 degree halves the largest difference. Splitting that residual between the two accounts means a common record becomes possible at **5/64 degree** of error per reading. With exact endpoints alone, even perfect precision cannot distinguish the two.

The [replay](../../../tools/research/mystery_audit.py) uses the repository’s [exact arithmetic](../../../tools/research/contrasts.py) and the [shared-offset criterion](../../../formal/ddf-lean/DDF/UnifiedReality/HingesAndCalibration/RelativeEvidence.lean) with no discarded readings. That threshold belongs to this hypothetical measurement design. Ancient observational precision and the scribes’ intentions require their own evidence.

Run both calculations from the checkout root in PowerShell.

~~~powershell
python -B tools/research/mystery_audit.py
python -B -m unittest tools.research.test_contrasts
~~~

## Where to look next

The first column opens each case on the map. The second column points to the relevant study or collection. The last column describes the result that would matter.

### What exactly have we dated?

| Case | What became measurable | Remaining distinction |
| :-- | :-- | :-- |
| [Australian shorelines](../../../explorer/history.html#puzzle-drowned-coasts) | [Past sea levels at 21 locations](https://rune.une.edu.au/entities/publication/f30d339b-0b7a-4860-a5ee-cf1a7ad32440) | Separate the last possible crossing from the age of a transmitted account. Check whether equally good routes can be inferred from today’s terrain. |
| [Aotearoa New Zealand](../../../explorer/history.html#puzzle-aotearoa) | [Dates on seed cases gnawed by kiore](https://pmc.ncbi.nlm.nih.gov/articles/PMC2409139/) | Kiore can leave traces long after people introduce them. A voyage without kiore would leave none of those traces. Look for earlier occupation independently. |
| [Norse work in Newfoundland](../../../explorer/history.html#puzzle-newfoundland-rings) | [A radiocarbon spike in the 993 growth ring](https://pmc.ncbi.nlm.nih.gov/articles/PMC8770119/) | Counting to the bark gives 1021 for the sampled timber. Other cutting years would extend the known history of activity. |
| [Rongorongo on Rapa Nui](../../../explorer/history.html#puzzle-rongorongo) | [A much older wood sample from one tablet](https://www.nature.com/articles/s41598-024-53063-7) | A dated context containing signs would constrain the carving date more directly than the age of the tree. |
| [Northwest Yucatán](../../../explorer/history.html#puzzle-maya-rain) | [Rainfall by season, with about six years of dating uncertainty](https://www.repository.cam.ac.uk/items/b3c1147a-22c8-4f70-bd24-bcbc817685d0) | Shift the entire cave chronology through its plausible range. A reversal of which change came first would weaken a causal claim. |
| [Indian Ocean families](../../../explorer/history.html#puzzle-swahili-coast) | [Ancestry patterns in a sample weighted toward elite burials](https://www.nature.com/articles/s41586-023-05754-w) | Compare with settlement and trade evidence from smaller ports. Ancestry alone cannot verify a named genealogy or define Swahili identity. |

### What did a sign mean to its maker?

| Case | What became legible | Remaining distinction |
| :-- | :-- | :-- |
| [Indus seals](../../../explorer/history.html#puzzle-indus-signs) | [Sign predictability](https://pubmed.ncbi.nlm.nih.gov/19389998/) can be tested against [ordered symbols without speech](https://www.cambridge.org/core/journals/language/article/abs/statistical-comparison-of-written-language-and-nonlinguistic-symbol-systems/9D2C4213767B8A8DEBEC765AB6517955). | Require a proposed reading to predict signs in an unseen place and independently explain their reference. |
| [Persepolis administration](../../../explorer/history.html#puzzle-persepolis-seals) | [Digital imaging](https://chronicle.uchicago.edu/090430/persian.shtml) relates fragmentary impressions to a single seal. | Repeated use can indicate an office shared by several people. Check names and dates before counting officials. |
| [En-Gedi scroll](../../../explorer/history.html#puzzle-en-gedi) | [Virtual unrolling recovered Hebrew in a charred scroll](https://pmc.ncbi.nlm.nih.gov/articles/PMC5031465/). | Preserve readings made before consulting other copies of Leviticus. A supplied letter and one visible in the scan carry different weight. |
| [Santa Valley khipus](../../../explorer/history.html#puzzle-santa-khipus) | [Six sets of cords can be compared with a colonial count](https://doi.org/10.1215/00141801-4260638). | Matching totals allow many assignments. Test whether cord features predict withheld groups before proposing personal names. |
| [Timbuktu astronomy](../../../explorer/history.html#puzzle-timbuktu) | [The Mamma Haidara manuscript and diagram](https://www.loc.gov/exhibits/mali/mali-exhibit.html) are available for comparison. | Calculate what changes with latitude. If every proposed location gives the same result, the text cannot tell us where the observations began. |
| [Antikythera mechanism](../../../explorer/history.html#puzzle-antikythera) | [Tomography reveals marks](https://www.nature.com/articles/nature07130) on an eclipse dial. | Hide intact cells to evaluate [competing reconstructions](https://www.nature.com/articles/s41599-018-0210-9) before filling in broken ones. |

### Which skills changed a landscape?

| Case | What came into view | Remaining distinction |
| :-- | :-- | :-- |
| [Gunditjmara aquaculture](../../../explorer/history.html#puzzle-budj-bim) | [Knowledge of kooyang](https://www.gunditjmirring.com/_files/ugd/b5965f_8a06e3ae24bf450083a830ad7cc56f2b.pdf) and [excavation at Lake Condah](https://www.sciencedirect.com/science/article/abs/pii/S0305440311003256) illuminate successive designs. | Reconstruct how an early channel worked before later walls changed the flow. |
| [Egyptian waterways](../../../explorer/history.html#puzzle-nile-harbours) | [Merer’s transport record and local pollen](https://pmc.ncbi.nlm.nih.gov/articles/PMC9477388/) complement [buried river segments](https://www.nature.com/articles/s43247-024-01379-7). | A boat route to one site leaves open the seasonal depth at another harbour centuries later. |
| [Nok pottery](../../../explorer/history.html#puzzle-nok-pots) | [Organic residues](https://pmc.ncbi.nlm.nih.gov/articles/PMC8047003/) reveal the use of bee products. | Establish whether processing wax, storing honeycomb and coating a vessel leave separable traces. |
| [Olmec and Maya horizons](../../../explorer/history.html#puzzle-mesoamerican-calendar) | [Laser mapping](https://pmc.ncbi.nlm.nih.gov/articles/PMC9821873/) makes many building orientations comparable. | Include all sunrise and sunset matches available to each axis. Compare with sites constrained by drainage. |
| [Nazca paths](../../../explorer/history.html#puzzle-nazca-paths) | [Image recognition followed by walking the ground](https://pmc.ncbi.nlm.nih.gov/articles/PMC11459208/) added hundreds of small figures. | Survey a random sample of places the model skipped. A search biased toward paths can mimic a preference for passers-by. |
| [Upper Xingu gardens](../../../explorer/history.html#puzzle-xingu-soils) | [Kuikuro accounts and soil sampling](https://pmc.ncbi.nlm.nih.gov/articles/PMC11320335/) reveal deliberate enrichment today. | Compare ancient garden patterns with those produced by ordinary refuse disposal before attributing intention. |
| [Great Zimbabwe](../../../explorer/history.html#puzzle-great-zimbabwe) | [Mapping of water catchments and dhaka pits](https://www.sciencedirect.com/science/article/pii/S2213305422000388) suggests storage. | Look for maintenance after clay removal. Both uses could have occurred in sequence. |
| [Angkor canals](../../../explorer/history.html#puzzle-angkor) | [Network simulations](https://pmc.ncbi.nlm.nih.gov/articles/PMC6192684/) show how a failure could spread across connected channels. | Date damage and repairs to see whether heavy rains preceded or followed reduced maintenance. |
| [Martu burning](../../../explorer/history.html#puzzle-martu) | [Field observations and satellite records](https://pmc.ncbi.nlm.nih.gov/articles/PMC3387077/) connect small fires with landscape patterns. | Check which differences persist where rainfall and vegetation are comparable. |
| [Inuit sea-ice maps](../../../explorer/history.html#puzzle-inuit-ice) | [Community-led interpretation](https://smartice.org/ice-safety-other-projects/) joins vocabulary and direct observation to satellite readings. | Test what spatial averaging loses using observations partners choose to share. A missing category can be a limitation of the map. |

### Which explanation accounts for several records at once?

| Case | New connection | Remaining distinction |
| :-- | :-- | :-- |
| [The guest star of 1181](../../../explorer/history.html#puzzle-guest-star) | Chinese and Japanese reports meet [three-dimensional spectroscopy of Pa 30](https://www.ipac.caltech.edu/news/dandelion-supernova-revealed-in-3-d). | Changing filament speeds would affect a date calculated by assuming free expansion. |
| [Samalas in 1257](../../../explorer/history.html#puzzle-samalas) | [The Babad Lombok and volcanic glass in polar ice](https://pmc.ncbi.nlm.nih.gov/articles/PMC3801080/) connect an island history to a global deposit. | The source is well supported. Individual episodes in the account still need their own chronology. |
| [The blue Sun of 1831](../../../explorer/history.html#puzzle-blue-sun) | [Ash chemistry](https://pmc.ncbi.nlm.nih.gov/articles/PMC11725861/) points to Zavaritskii for the large sulfur deposit. | The short run of unusual colors may reflect a separate Sicilian eruption. Test the two transport histories. |
| [Africatown and the Clotilda](../../../explorer/history.html#puzzle-africatown) | [Descendants kept the voyage in memory](https://www.smithsonianmag.com/smithsonian-institution/Descendant-documentary-clotilda-africatown-last-slave-ship-180980978/). [Marine archaeology](https://ahc.alabama.gov/press/final_1ba704%20report_search_redacted.pdf) addresses the identity of a particular wreck. | A hull can check construction details. The experiences of the people carried on board require their own testimony. |
| [Leavitt’s stars](../../../explorer/history.html#puzzle-leavitt) | [Periods and brightness](https://articles.adsabs.harvard.edu/pdf/1912HarCi.173....1L) can now be compared with [geometric distances](https://www.aanda.org/articles/aa/pdf/2019/05/aa34506-18.pdf). | Test whether a calibration changes with stellar composition or a common shift in measured parallax. |

## What this changes for biblical history

Consider [the man lowered through the roof in Mark 2](../../../explorer/history.html#gospel-roof). The narrative joins the man’s visible movement to Jesus’ authority to forgive. A reader can ask which wording the witnesses preserve, how the report reached us, what happened to the man and why the narrator connects those acts. Each question draws on a different part of the same account. DDF chapter 21, section on healings examines that connection alongside Jewish language of release and restoration.

The source policy and DDF chapter 2 keep those judgments answerable to their evidence. A method that dates a Norse settlement could also date a biblical site if a suitable tree, a known radiocarbon spike and the archaeological context all survive.

Two comparisons make the boundary clearer.

* **Water and memory.** Compare [Noah’s flood](../../../explorer/history.html#ot-flood) with the Australian shoreline accounts. Decide what each source says about the reach and duration of the water. A shared motif gives no common date. For [the sea crossing](../../../explorer/history.html#ot-sea-crossing), a model of wind and water still needs defensible geography before it can say anything about a particular route.
* **Signs in the sky.** Compare [the testimony from Fátima](../../../explorer/history.html#record-fatima) with reports of the blue Sun in 1831. Place each observer, time and direction of view on a map before interpreting agreement. Similar descriptions more than eighty years apart leave the cause of each display open.

### Gaps in our own research

1. **Track dependence.** The cards link publications. We still need a record of which publications reuse one tablet, witness, laboratory series or interpretation. Begin with the three Assyrian reports. Keep quoted omens distinct from firsthand observations. Use the [TextLogic witness and reading audit](../text-to-logic/REUSE.md) as a guide where language matters.
2. **Measure what the search misses.** Nazca provides a practical test of image recognition. Record the places examined, the places skipped and the rate of discoveries in a blind sample of each. DDF chapter 11 explains why a score can reward the wrong skill.
3. **Specify a finding that would change the answer.** For a proposed source, list what two rival accounts predict. If every accessible observation is shared, identify a new observation or report the limit. The [DDF source discrimination module](../../../formal/ddf-lean/DDF/Reality/SourceDiscrimination.lean) proves this limitation within its defined model. Applying it here requires specifying each new model and its observations.
4. **Widen the archive.** This selection favors work available in English and projects with strong digital collections. It scarcely covers inland Central Asia, the Caribbean or local manuscript traditions in the Horn of Africa. A fuller map needs regional scholars, sources in their own languages and permission for any material beyond what custodians have made public.

Keep unsuccessful tests in the record. The sixty-day total for Jupiter failed to tell two rules apart. That failure tells a future reader exactly why a dated intermediate position would matter. DDF chapter 43 explains how to keep that record useful after a correction.
