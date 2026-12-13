# TextLogic reading data

These UTF-8 tables cover 39 Hebrew Bible books and 27 Greek New Testament books. Open a file with a text editor or read it as tab-separated text. Use a fixed-width font with Hebrew and Greek support. To find Hannah praying, open `hbo/09-1Sa.tlr` and search for `id=090010130012`. Look for `ref=1SA 1:13!1` on that line.

## Read the fields

The first three columns are nesting depth, node type and text. Sentences use `s`, groups use `g`, and words or morphemes use `w`. The remaining columns are named fields. An identifier such as `id=090010130012` is a string. Keep its leading zero. A reference ending in `!1` denotes the first word of the verse.

`qd` is the projected quotation depth. `qs` records a proposed speaker when the alignment supports one. A missing speaker label leaves the attribution open. Compare 1 Samuel 23:11 and 23:12 before accepting a label as the speaker.

[Run the Lean reader](https://github.com/efaviel/systems-theology/blob/main/research/docs/research/text-to-logic/START.md) · [Check specific words](https://github.com/efaviel/systems-theology/blob/main/research/docs/research/text-to-logic/PASSAGES.md) · [Report a discrepancy](https://github.com/efaviel/systems-theology/issues/new)

## Attribution and reuse

Elijah Faviel, Systems Theology, prepared these reading tables. TextLogic converts syntax trees to rows, normalizes identifiers and whitespace, expands links between words and projects speaker annotations onto the rows. The accompanying attribution notices apply to the underlying materials. This distribution omits the United Bible Societies dictionary fields, the optional SIL gloss field and the translation-note layer. It supports reading and source inspection. The full research replay requires additional upstream inputs.

The conversion and the following datasets are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Cite the original contributors and this adaptation, link the license and identify changes. The source organizations do not endorse the interpretations.

* MACULA Hebrew Linguistic Datasets, available at https://github.com/Clear-Bible/macula-hebrew/. © 2022-2024 Biblica, Inc.
* MACULA Greek Linguistic Datasets, available at https://github.com/Clear-Bible/macula-greek/. © 2022-2024 Biblica, Inc.
* MACULA Quotation and Speaker Data, © 2023 by Clear Bible, Inc, available at https://github.com/Clear-Bible/speaker-quotations/.
* [The Greek New Testament, SBL Edition](https://github.com/Faithlife/SBLGNT), edited by Michael W. Holmes. Copyright 2010 by the Society of Biblical Literature and Logos Bible Software.
* [Westminster Hebrew Syntax without Morphology](https://github.com/Clear-Bible/macula-hebrew/tree/main/sources/GrovesCenter), © 1991-2018 The J. Alan Groves Center for Advanced Biblical Research. [Open Scriptures Hebrew Bible](https://github.com/openscriptures/morphhb) morphology, Open Scriptures contributors.
* Cherith Glosses for the Hebrew Old Testament, Andi Wu, © 2022 Cherith Analytics.

The Hebrew text follows the [Westminster Leningrad Codex](https://www.tanach.us/License.html). The Greek English gloss field is from the [Berean Interlinear Bible](https://interlinearbible.com/), released into the public domain. The quotation data incorporate [Glyssen](https://github.com/sillsdev/Glyssen) under the MIT license. Its permission notice is included in the download. Source details are listed in [the upstream notices](https://github.com/efaviel/systems-theology/blob/main/research/docs/research/text-to-logic/README.md#data-and-licences).
