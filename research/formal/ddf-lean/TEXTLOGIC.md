# Replaying the TextLogic bridge

To explore a passage on its own, use the [reading tables and quick start](../../docs/research/text-to-logic/START.md). For the full `ddf_textlogic` replay, [prepare the local research corpus](../../docs/research/text-to-logic/README.md#running-it) first. The portable reader omits additional lexical and translation-note fields that this check compares.

TextLogic is a separate [Lean package](../../docs/research/text-to-logic/README.md).
The local path requirement points from DDF to that package. Its reader,
reasoner, profile engine and proof checker have no DDF or Mathlib imports.

## What a successful audit establishes

1. `DDF/Kernel/TextLogic/Passages.lean` contains 34 proofs that a valuation
   satisfies all grounded premises of a default reading. These cover 10,126
   grounded premises. Four forced findings have a decision and a
   semantic theorem each. The 67 first-order Z3 comparisons are a separate
   external check. Only the Lean proofs are kernel results.
2. `Profiles.lean` checks 34 finite experiments and 34 invariance decisions.
   `Speech.lean` checks seven differences over interned node addresses.
   `Snapshot.lean` associates the proof terms with typed inputs.
   `study.json` carries the text projections, speech tables, corpus
   measurements and profile results needed by Explorer.
3. `Validation.lean` recompiles the catalog routes and checks the report
   against the certified answers. With the local TLR corpus it replays
   whole books, including earlier speakers, and compares each selected
   reading and each grounded formula to the stored result. It also
   rebuilds the seven speech tables. Without that corpus the general audit
   explicitly reports the reduced fixture check. `lake exe ddf_textlogic`
   always requires the corpus.
4. `PhilologyEdenAndWilderness.lean` imports only the Stage 1 schema.
   PHIL.SC.033 through PHIL.SC.036 identify the linguistic judgments and
   name formal witnesses. The registry resolves these downstream.
5. `Consequences.lean` defines `Joint` over a nonempty set of fitting
   worlds. `transport` proves both directions for a separately proved
   proposition and preserves deletion counterexamples. `repair_iff`
   retains the exact image-of-kernel condition. `paul_no_uniform_rate`
   exhibits a survival sequence with no positive uniform hazard bound.
   The 15 links in `TextLogicBridge.lean` record the model interpretation
   separately from each original theorem and its joint result.
6. `ddf_compile` emits `textlogic_bridge` in `kernel/conclusions.json`.
   Join `passages[].id` to `provenance.passageBindings[].passage`, then
   follow `sourceIds` into the DDF source registry. Passage 33 spans two
   source records. The 35 imported `R.TL.*` records keep their own IDs.
   Use `provenance.stage1` for dossier links and
   `provenance.interpretationLinks` for conclusion IDs. The catalog,
   selected profiles, necessary assumptions, counterexamples and
   comparison tables travel with the export.

A zero-switch result is relative to fixed observations, witness statuses
and the registered claim specification. Invariance quantifies over the
consistent profiles in this run. An interpretation of a Gospel echo or
of a mathematical model still needs independent justification.
A causal or consecutive Romans 5:12 selection can activate a registered
lexical reading. A relative attachment leaves the antecedent open. None
of these selects a Romans 5:18 scope branch or a recovery-rate assumption.

## The full registry

The additional `textlogic_bridge.corpus` object retains the 34-passage
reference study as a separate regression. Its 861 sources resolve to 910
windows across 66 books. Of these records 815 have one block, 43 have two
and three have three. The seven `variantOmitted` flags describe MorphGNT.
The seven missing verse positions in MACULA are explicit. MACULA also
contains a separately identified John 7:53 to 8:11 block. No missing verse
is treated as a negation or supplied by a reconstruction.

`sync_corpus.py` verifies the source inventory, file fingerprints, solver
queries, every input catalog and every dossier manifest entry. It produces
24 shards in four build chains. The tiny `Schema.lean` decoder recovers
the formula tree from natural numbers. The kernel checks each valuation
against every decoded premise. Ordinary implications use the verified
decision procedure. A 167-atom problem uses implication and conjunction
elimination and the completeness theorem instead of enumerating a truth
table. Every implication records its actual premise indices.

`Corpus.lean` replays all book windows, matches the decoded trees and
rendered goals and checks the 20 obligations on each scoped experiment.
`Trials.lean` shares identical numerical problems and answers across
dossiers. It never deduplicates the bound records themselves. There are
178 independent dossier catalogs, 752 reading decisions, 1,682 questions
and 21,848 profile rows. All Stage 1 declarations remain independent of
downstream imports. The consumer checks the reading IDs, status, grammatical
reason, expression and manuscript assessment against the Lean records.
The Chapter 5 catalog has its own entry in `textlogic_bridge.corpus.agency`.
It uses the same finite problems, raw witness checks, alignment checks and
negative controls. Its 37 claims across 18 profiles are counted separately.
The `allusion` field contains the reproducible opening-verb control.
Four new raw witnesses and nine coupled proofs are in `TextLogic/Agency.lean`.
The stress gate deliberately breaks the model, solver, tag, profile and
claim bindings. The full compiler export is refused on a failed check.

`ddf_textlogic` needs local corpus data. `ddf_audit` also replays it when
available. A downstream build from the generated modules can verify the
proofs without reacquiring restricted working data. Reproduction of the
linguistic pipeline needs its documented inputs. The finite results concern
specific readings and documentary judgments. The kernel does not infer
that every person, event, temporal scope or quotation has been identified
correctly.

## Refreshing the reference study

From the standalone package, follow its
[verification commands](../../docs/research/text-to-logic/README.md)
for the passages, Z3, overlay, speech comparisons and concordance, ending
with `python -I pipeline/export_ddf_bridge.py --overlay`. Run the full
source and dossier replication commands in the same guide. Keep local corpus
inputs and full working reports in their original locations.

Then run the following from `formal/ddf-lean`. Stop on a failed command.

```powershell
$env:LAKE_JOBS = "2"
$env:LEAN_NUM_THREADS = "2"
$env:RAYON_NUM_THREADS = "2"
$env:OMP_NUM_THREADS = "1"
$env:OPENBLAS_NUM_THREADS = "1"
$cap = "../../docs/research/text-to-logic/pipeline/lake-capped.ps1"
python -I sync_corpus.py --workers 2
python -I sync_textlogic.py --workers 2
& $cap build -j 2
& $cap exe -j 2 ddf_textlogic
& $cap exe -j 2 ddf_audit
& $cap exe -j 2 ddf_stress
& $cap exe -j 2 ddf_compile
& $cap exe -j 2 ddf_compile --check
python -I sync_textlogic.py --check-export --workers 2
```

Review changed observations, support sets, generated proof inputs and
source bindings together. The synchronizer verifies digests before
materializing the portable projections. It never edits the standalone
study or the downstream kernel export. The compiler compares all six
regenerated artifacts to disk. The final Python check reads the exported
graph as a consumer and resolves each source, reading, dossier and theorem.
