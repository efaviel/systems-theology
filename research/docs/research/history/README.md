# One history, many witnesses

[Explore the timeline](../../../explorer/history.html) · [Cross-cultural investigations](mysteries.md) · [The shape of divinity](../theology/divinity.md) · [Research library](../README.md)

What can a record of the sky, a line in a Gospel or a layer of sediment tell us about the same reality? A useful comparison begins by asking **how each witness came into contact with what it describes**. A comet leaves no ink on a tapestry. Someone saw a light, a community interpreted it, and others preserved an image. Each step can add or lose information.

## Five paths through the map

| Start here | Follow the evidence | What the comparison tests |
| :-- | :-- | :-- |
| [Early expansion](../../../explorer/history.html#nature-hot-universe) | [Genesis](../../../explorer/history.html#ot-creation-week) and [John](../../../explorer/history.html#gospel-word) | Which claims concern the evolution of matter, and which concern why anything depends on a source? |
| [A flooded coast](../../../explorer/history.html#puzzle-drowned-coasts) | [Flood narratives](../../../explorer/history.html#ot-flood), [Cascadia](../../../explorer/history.html#puzzle-cascadia) and [the sea crossing](../../../explorer/history.html#ot-sea-crossing) | Separate geographical scale, memory, physical mechanism and a claim of divine action. A similar mechanism elsewhere is a hypothesis generator. |
| [Elisha shares loaves](../../../explorer/history.html#ot-elisha-loaves) | [The five thousand](../../../explorer/history.html#gospel-five-thousand) and [the bread discourse](../../../explorer/history.html#gospel-bread-life) | Distinguish literary reuse, material sufficiency and the identity inferred from a sign. |
| [The tomb](../../../explorer/history.html#gospel-empty-tomb) | [The Corinthian witness list](../../../explorer/history.html#church-corinth-witnesses) and [Mark’s ending](../../../explorer/history.html#gospel-mark-ending) | What is the earliest recoverable claim? Did two reports come from different paths? What does each say about bodily identity? |
| [Reports at Hippo](../../../explorer/history.html#church-hippo) | [Lourdes](../../../explorer/history.html#record-lourdes) and [a later discernment process](../../../explorer/history.html#record-discernment) | Which cases reached the archive? What is the denominator? What would count as evidence of intention? |

## Read time carefully

The nineteen periods give a reading order. A period's width has no duration meaning. The cosmic sequence uses time since the early universe and dates before the present. The biblical spine follows successive narrative settings. It leaves chronology open where the witnesses do. Neither the opening chapters of Genesis nor visions of the New Jerusalem receive inferred physical dates. Some periods and records overlap. Cross-cultural records sit in broad time bands. Their placement next to a biblical narrative implies no common origin, equivalence of traditions or shared calendar. Within a period there can be several source sequences.

For each case read the date label with the claim. A dating claim may concern a reported occurrence, a manuscript, an observation, publication or recovery. For example the Great Isaiah Scroll appears [as a manuscript](../../../explorer/history.html#record-isaiah) and [as a modern discovery](../../../explorer/history.html#record-qumran). The same object must only count once in any independence calculation. A retrospective historian can be independent of one document and dependent on another. The map leaves that question to source analysis.

## Where the work is missing

The [word and speaker audit](speakers.md) checks 497 distinct citations against local original-language data, independently of the primary registry. Use the grammar conflict, edition gap and section-only filters. When changing citations, rebuild the [word ledger and readings](speakers.md#reproduce) before rebuilding the map.

Open the [gap register](../../../explorer/history.html#register). These are repeatable checks on a selected collection. Counts refer to cases and reference occurrences. Group reports, parallels, episodes and interpretations make the number of cases different from a count of distinct happenings.

| Check | What to do next |
| :-- | :-- |
| A reference has no overlapping primary record | Check the [archive](../sources/README.md), chapter numbering, canon and language. A reference to Maccabees can have a historical source outside the primary Scripture registry. |
| An overlap has no linked language dossier | Establish the witness, the exact wording and competing readings before selecting an application. |
| A case has a source but no attached conclusion | Identify a real question a model could answer. A passage can be historically important without a theorem. |
| A source is already connected | Inspect the specific role in the argument. A binding to one part of a chapter is weak evidence for a different verse in the same chapter. |
| No registry source is expected | Start with the external source and the case’s test. A local absence does not measure credibility. |

The [builder](../../../tools/research/chronology.py) matches inclusive book, chapter and verse intervals on the main citation in each primary Scripture record. It handles noncontiguous verses separately, folds verse suffixes to whole verses, and leaves parenthetical comparisons out. Different numbering traditions can create apparent misses. Separate anchor IDs are curated context, including inscriptions and empirical datasets. A dossier or result is attached through a source ID. Thematic suggestions and cross-case comparisons are separate edge types. Each of these is a route for inspection, never a new proof of the reported event.

## Extend or reproduce

Edit one of the six case files. [Physical history](nature.json), [Hebrew Bible](old-testament.json), [Gospels](gospels.json), [apostolic and early Christian history](early-church.json), [textual and scientific history](continuity.json) and [historical puzzles](mysteries.json) have one common format. Keep IDs stable. Give every case a claim, date or narrative setting, historical record, physical scope, proposed test, open question and source links. A community's own record is often the best source for what it reported. Check other sources before using it to establish a cause. Where possible involve knowledgeable custodians in interpreting terms and deciding what may be shared.

From the research directory run these commands.

```powershell
python -B tools/research/chronology.py
python -B tools/research/mystery_audit.py
python -B tools/research/library.py index
python -B tools/research/library.py serve
```

The map provides the complete CSV, JSON, filtered selections and a permanent case link. The graph also supports `python -B tools/research/library.py show event:gospel-empty-tomb`. Use the [source chronology](../sources/source-chronology.md) to date testimony independently.

The collection is selective. Gaps remain in ordinary social history, wisdom traditions, the history of interpretation outside Europe, the later churches of Africa and Asia and modern testimony. Map negative and disconfirming evidence alongside the next batch of positive reports. Keep a record of unsuccessful searches, especially for cases known only through retellings.
