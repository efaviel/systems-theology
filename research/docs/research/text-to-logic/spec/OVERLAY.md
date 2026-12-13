# Test a reading and see what depends on it

Start with a question you can change one decision at a time. In Genesis
3:1, would you still read the serpent's speech as a question if you left
out the Qumran fragment? The supplied catalog finds a second route in the
dialogue itself. You can inspect the evidence, substitute another profile
or write your own catalog.

## Try the small example

Use the Lean toolchain pinned in `lean/lean-toolchain`. From the
`text-to-logic` directory in PowerShell, build the standalone library and
executable. The overlay command needs only that executable and a JSON file.
It works without Python, a corpus checkout, Mathlib or DDF.

```powershell
Set-Location lean
& ..\pipeline\lake-capped.ps1 build -j 4 TextLogic textlogic
Set-Location ..
$tl = "lean\.lake\build\bin\textlogic.exe"
& $tl overlay overlays\example_scope.json --out out\overlay\example --workers 2
Set-Location lean
& ..\pipeline\lake-capped.ps1 env -j 2 lean ..\out\overlay\example\OverlayCertificates.lean
Set-Location ..
```

On other platforms, use the corresponding paths and executable name.
[example_scope.json](../overlays/example_scope.json) has two anchors,
one licensed choice, two rival answers and three profiles. `Raw` leaves
the scope open. `Every` selects distributive prohibition. `Partial`
selects negation of the universal. Each answer refutes the *selection*
of its rival in this experiment.

With the [row corpus](../README.md) available, compare the live passage
with a selected profile.

```powershell
& $tl reason corpus\hbo\01-Gen.tlr "GEN 3:1-7" --overlay overlays\example_scope.json --profile Partial --out out\overlay\partial --workers 2
```

Inspect `overlay_comparison.json` for `raw`, `curated`, the complete
profile, its provenance and the actions applied here. `raw_report.json`
and `raw_report.txt` preserve the baseline. The usual `report.json`,
`report.txt`, prover inputs and passage certificates describe the curated
run. Use a distinct output directory for each comparison. Omitting
`--profile` chooses `Raw`. Manual picks, trust, generic rules and a global
literal override cannot be mixed into the comparison.

## Write a catalog

Copy the small example to your own file. Keep UTF-8, use stable IDs and
give changes to an action a new revision. The schema 1 envelope has three
keys, `schema`, `catalog` and `profiles`. A catalog holds `catalogId`,
`grammarHash`, `witnesses`, `licenses`, `tags` and `claims`. Profiles live
outside the catalog so that changing a selection leaves the evidence fixed.

1. **Anchor each observation.** Give each witness record an `id` alias,
   `anchor`, `text`, `status` and `editionRef`. An anchor contains
   `editionId`, `witnessId`, `passageId`, `startToken`, `endToken` and
   `sourceHash`. All six are strings. Keep leading zeroes. Hash the exact
   UTF-8 span text with SHA-256, lowercase hexadecimal, without an added
   newline. Record the edition and its licence. A live TLR anchor uses
   the header's third field, one verse, inclusive token IDs in lexical
   order and the corresponding lemmas joined with single spaces. Use
   `textlogic read` to find the grammar's actual choice keys and IDs.
2. **Preserve the witness layer.** Use `extant`, `uncertain`,
   `reconstructed` or `lacuna`. A lacuna has empty text and supports only
   an observation of absence in that witness. A doubtful reading must
   retain its witness decision. A supplied reading must retain its
   completion on every route. Give a first hand, correction and
   inventory record distinct identities. Coverage metadata in the
   reference catalog describes a manuscript's extent. It supplies no
   wording for the missing verse.
3. **Register alternatives.** A license lists `site`, `choiceKey` and
   `options`. A tag has `id`, exactly one `action`, `interventionKind`,
   `requires`, `conflictsWith`, `justification`, `citation` and a positive
   integer `revision`. Use witness aliases for sites and endpoints. The
   following complete tag uses the license in the small example.

```json
{
  "id": "N2",
  "action": {"selectReading": {
    "site": "negation", "choiceKey": "scope", "option": "negated_universal"
  }},
  "interventionKind": "genuineAmbiguity",
  "requires": [],
  "conflictsWith": [],
  "justification": "Test denial of universal permission.",
  "citation": "Genesis 3:1 MT, compared with the reply in Genesis 3:2-3.",
  "revision": 1
}
```

4. **Define what counts as support.** A claim has `id`, `label`,
   `evidence`, `routes` and `controls`. Each observation names a site,
   its status and the list of exact substrings it must contain. Use
   `contains: []` only for a lacuna. All observations must match.
   Each inner list of tag IDs is a conjunction. The outer list offers
   alternatives. Dependencies expand transitively. Thus
   `[["S1"], ["S2"]]` offers two routes and `[["V1","V2"]]` requires
   both tags. Reserve `[[]]` for an observation already supplied by the
   evidence. Controls are other claim IDs to compare, never extra premises.
5. **Name the profiles.** Each profile has `id`, `description`, `selected`,
   `grammarHash` and `catalogHash`. Include exactly one empty `Raw`.
   List prerequisites explicitly. Selecting `S1` alone is a conflict if
   it requires `W1` and `W2`. The analyzer reports the conflict and the
   passage reader refuses to execute it.
6. **Recompute identities.** Run the following command on the edited file.
   Put the reported grammar hash in the catalog, review all live licenses
   against that grammar, and run it again. Copy both resulting hashes to
   each profile. Run the analysis and check its Lean file as above.

```powershell
& $tl overlay-hash overlays\example_scope.json --workers 2
```

The catalog digest hashes Lean's compact JSON encoding of the original
catalog object, including aliases, before expansion. The grammar digest
matches the eight raw reading modules in `pipeline/validate.py`. The run
digest also covers profile order, selections and descriptions. A hash
detects changes. It cannot authenticate an edition or a scholarly argument.

## What the actions do

| Constructor | Fields | Effect |
| --- | --- | --- |
| `selectReading` | site, choiceKey, option | Re-read with `choiceKey@startToken=option`. Verify the live option and the answer actually taken. |
| `interpretFigure` | site, mode | Change the targeted figure partition for reasoning. Preserve the logical form. |
| `selectSense` | site, lemmaName, senseId | Activate a documented lexical hypothesis in the experiment. Use your own openly licensed labels. |
| `resolveReferent` | site, referent | Register the referent link as an assumption. |
| `selectWitness` | site, witnessId | Admit the specified witness reading with its recorded status. |
| `admitReconstruction` | site, completionId | Admit the specified editorial completion, retaining its dependency. |
| `connect` | source, target, kind | Enable a quotation, lexicalParallel, allusion, typology or thematicParallel route. |

Only the first two modify the live reasoning input. The others are
executable switches in the sensitivity model. They cannot rewrite the TLR
text, silently merge referents or assert an arbitrary proposition.
Nonlocal actions remain visible in provenance. The grammar checks the live
edition, token interval, ordered lemmas and choice site when a passage is
read. A portable catalog alone can check licenses only against its own
registry.

The `literal` mode clears targeted quoted marks. `metaphorical`,
`metonymic`, `symbolic` and `layered` route the selected image through
the reader's existing nonliteral partition. Its internal mark is
`metaphor`. The exact mode remains in provenance. Layered reading can
preserve a separately stated recognition alongside the image. The program
does not invent a second proposition for the image. Because the current
grounder uses sentence-local lemmas, ambiguous repeated targets and
overlapping spans are rejected.

Allowed intervention kinds are `genuineAmbiguity`, `witnessDifference`,
`editorialReconstruction`, `discourseInterpretation`,
`lexicalInterpretation` and `intertextualHypothesis`. Reserve
`grammarDefect` and `missingGrammarRule` for regression obligations.
They cannot be selected or used in a support. After repairing the grammar,
compare reproduced actions using `retirableInterventions` and review the
underlying test before removing a tag.

## Read a result

A world lists enabled switches. A route activates only if its whole
dependency closure is enabled. Unlisted switches in that claim's
`tagOrder` are off. A deletion experiment can leave a switch on with
a missing prerequisite. That switch is then ineffective. These counterfactual
states are excluded from saved profiles. Opposing answers
cannot be on together. Each profile fixes positive assumptions and asks
what holds across all compatible extensions.

| Result | Meaning in this finite experiment |
| --- | --- |
| `rawEntailed` | Holds in every admissible world with no assumptions required. |
| `minimalSupport` | The projected assumptions entail it and each deletion has a counterexample. |
| `conditionallyEntailed` | Entailed with redundant or alternative support in this projection. |
| `globallyNecessary` | A tag belongs to every minimal support. Reported separately from profile verdicts. |
| `underdetermined` | Both a confirming world and a counterexample exist. |
| `refuted` | Every compatible world denies it. |
| `conflict` | No compatible world exists. The environment entails nothing. |
| `unknown` | The experiment exceeds seven relevant switches, including incompatible alternatives. |

The analyzer projects to the tags in the routes, their prerequisites and
directly blocking alternatives. Before allocating bits it removes redundant
stronger routes with two opposite passes of `prune`. The theorem
`prune_preserves` proves each pass preserves whether some route is
satisfied under any assignment. Within the projection the analyzer
enumerates the complete powerset. This study examines 130 local
assignments across its 34 claims. The seven-switch limit applies after
slicing. The whole catalog need not fit into seven switches. An invalid profile is represented by an unavailable
switch in the numerical problem. Each removal set intersects every
minimal support. The report gives both the global sets and removals for
supports present in each profile. An empty support `{}` needs no tag and
cannot be broken by deleting tags. A missing world is printed as
`none` and encoded as JSON `null`. The world `{}` is a real observation
with every switch off.

The `invariants` list and each `profileInvariant` flag quantify over
consistent registered profiles. At least one must be consistent. A
contradictory-only register cannot establish an invariant. When `Raw`
is among those profiles, an invariant must also hold under the empty
selection. This is relative to the fixed observations and the declared
route model. `findProfileInvariantClaims_iff` and
`findProfileInvariantClaims_sound` connect discovery to the semantics.
For each experiment, theorem `invariantN` checks its flag alongside
`verifiedN`, which checks supports, classifications and worlds.

The text and JSON reports include the full support frontier, checked
one-deletion worlds, profile verdicts and controls. An independent control
has its own evidence and an empty route. The JSON also includes derivations,
numeric problems, tag order and profile projections. In
`OverlayCertificates.lean`, theorem `verifiedN` recomputes the entire
result of claim N, indexed from zero, by kernel reduction. The namespace
contains the run digest. The proof covers the encoded experiment. Matching
the named spans to an edition, justifying the routes and assessing the
claim labels remain scholarly tasks. An interpretation can have a short
support and still be historically wrong.

## Chapter 4 study

```powershell
$catalog = "overlays\chapter4_eden_to_emmaus.json"
& $tl overlay $catalog --out out\overlay\ch4 --workers 2
& $tl reason corpus\hbo\01-Gen.tlr "GEN 3:1-7" --overlay $catalog --profile QumranConservative --out out\overlay\qumran --workers 2
& $tl reason corpus\hbo\01-Gen.tlr "GEN 3:1-7" --overlay $catalog --profile MTContextual --out out\overlay\mt --workers 2
Set-Location lean
& ..\pipeline\lake-capped.ps1 env -j 2 lean ..\out\overlay\ch4\OverlayCertificates.lean
Set-Location ..
```

| Profile | What to compare |
| --- | --- |
| Raw | Fixed textual observations. Default grammar answers remain open as research decisions. |
| MTContextual | Dialogue-based question, distributive scope and literal opening. |
| QumranConservative | Initial he, provisional pe and question without editorial supply. |
| QumranReconstructed | Adds only the bracketed continuation. |
| Intertextual | Alternate scope, dispersed vocation, citations, literary echo and consecutive reading. |
| DDFCurated | Both question routes, layered opening, citations, typologies and causal reading. |
| TheophilusIrenaeus | Formation and recapitulation without a Qumran switch. |
| AthanasiusRestoration | A modern application of the portrait analogy to the Emmaus reading. |
| HistoricalCritical | Explicit citations, shorter text and lexical comparison with literary intention open. |

The last three profiles are reproducible research scenarios. They do
not assign modern textual judgments to ancient authors or purport to
represent every historical critic. Compare [Theophilus II.25-26](https://www.newadvent.org/fathers/02042.htm),
[Irenaeus IV.38](https://www.newadvent.org/fathers/0103438.htm) and
[Athanasius, On the Incarnation 6-7 and 13-14](https://www.newadvent.org/fathers/2802.htm).
The reference study now has nine profiles, 306 verdicts and 12 claims
that hold across every consistent registered profile.

The [4Q10 transcription](https://forum.qumran-digital.org/transcriptions/4Q10/2025-03-11/index.html)
distinguishes the initial letter, uncertain pe and editorial continuation.
The question has supports `{S2}` and `{W1,W2,S1}`. The minimum ways to
break both are `{S2,W1}`, `{S2,W2}` and `{S2,S1}`. No one tag is
globally necessary. The continuation `W3` is absent from both routes.

The [Greek Genesis wording](https://www.septuagint.bible/-/genesis-3)
and Luke 24:31 share an expression. Registering the parallel, adopting
[Ortlund's literary proposal](https://etsjets.org/wp-content/uploads/2011/01/files_JETS-PDFs_53_53-4_JETS_53-4_717-728_Ortlund.pdf)
and interpreting restoration require successively more assumptions.
Genesis 21:19 and 2 Kings 6:17 are independent controls. The wilderness
typology draws on [Irenaeus, Against Heresies V.21](https://www.newadvent.org/fathers/0103521.htm).
Paul's explicit Adam and Christ comparison needs none of these switches.

For a distribution check with the local corpus, run
`python -I pipeline/check_overlay.py`. It matches the MACULA lemma spans,
reproduces all three artifacts byte for byte, checks the kernel module
and publishes `overlay_manifest.json`. Other editions and manuscript
inventory records retain their citations for independent review.
`python -I pipeline/test_overlay.py` exercises both positive and rejected
inputs. For integration after the passage checks, use
`python -I pipeline/export_ddf_bridge.py --overlay`. The passage manifest
then points to the verified overlay manifest and module. The two proof
modules remain separate.

## Reproduce an individual dossier

Every file in `overlays/dossiers/PHIL.*.json` uses the standalone reader.
For example, run the creation dossier from the package directory.

```powershell
$tl = "lean\.lake\build\bin\textlogic.exe"
& $tl overlay overlays/dossiers/PHIL.CG.001.json --out out/overlay/creation --workers 2
Set-Location lean
& ..\pipeline\lake-capped.ps1 env -j 2 lean ..\out\overlay\creation\OverlayCertificates.lean
```

The generator reads the compiler's registered sources, readings, seven
comparison profiles and Stage 1 decisions. The binding stores the manuscript
assessment, source identity and variant notes, plus historical matrix entries
that actually share a source. A shared citation alone supplies no tradition's
vote. A dossier with only historical or other non-Scripture evidence uses
document anchors. It cannot acquire Scripture by association.

The first lemma of each available Scripture block locates its stream.
The full block and edition gaps are separately indexed in the corpus registry.
A document marked extant attests the text of the cited review. Its discussion
of a fragment does not make missing manuscript letters extant.

* `Raw` uses no switches. It checks documentary observations only.
* `ReviewN` tests one numbered decision. An admissible reading uses a
  sense selection R. A constrained reading needs both R and the explicit
  qualification Q. A ruled-out reading has only an exclusion V. Selecting V
  invokes the recorded objection. It cannot assert the rejected meaning.
* The other seven profiles project actual active reading IDs and retain
  exclusions. No local decision without a registered reading ID silently
  enters a DDF profile. A projection with no applicable selection is valid.

There are 752 verdicts, including 87 without a global reading ID. The
executable questions ask whether a documented decision applies under the
selected assumptions. The solver does not derive a grammatical judgment
from the fact that somebody recorded it. The 930 invariant claims describe
the 178 records and 752 documented verdicts. The other 752 claims test
application. There are 921 minimal removal sets and checked deletion worlds.
All 1,682 questions fit the exact bound after projection. All 21,848
profile-claim pairs are represented. These totals exclude the separately
authored Chapter 4 and Chapter 5 studies.

Run `python -I pipeline/build_dossier_overlays.py --workers 2 --check`
to recompute the catalogs and run every executable overlay against the
manifest. The DDF synchronizer also compares the actual Lean proof inputs
and the profile outputs. In a fork, replace the documentary selections with
a licensed live grammar choice only at an actual choice site.
