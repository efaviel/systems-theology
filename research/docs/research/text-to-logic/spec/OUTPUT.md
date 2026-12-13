# Output formats

Everything the system writes is plain text: tab-separated rows, JSON, SMT-LIB,
TPTP and Lean. Nothing needs this project's code to be read.

## 1. Corpus rows (`corpus/<lang>/<book>.tlr`)

Written by `pipeline/ingest_macula.py` from the MACULA treebanks, and extended
by `pipeline/attach_quotes.py` and `pipeline/attach_figures.py`. One row per
sentence, phrase or word, in document order. The first line names the format, the language, the treebank
commit and the book:

    #tlr 1	hbo	macula-hebrew@47db250b...	01-Gen

Every other line is tab-separated:

| column | meaning |
| --- | --- |
| 1 | depth in the tree (0 for a sentence) |
| 2 | `s` sentence, `g` phrase or clause, `w` word |
| 3 | the word as written (empty for `s` and `g`) |
| 4... | `key=value` attributes, as the treebank gives them |

Attributes the rules use: `id`, `ref`, `class`, `type`, `lemma`, `role`,
`rule`, `case`, `number`, `person`, `mood`, `tense`, `voice`, `stem`, `lang`,
`after` (what follows the word: punctuation, paragraph marks), the verb frame
(`A0=`, `A1=`, ... naming word ids), `referent`, and two that come
from the Clear quotation data: `qd` (level of quotation, 1 for the narrator)
and `qs` (the speaker's name in that data). `english`, `gloss` and `greek`
(the Septuagint word aligned to a Hebrew word) are carried along and are used
only for scoring, never by a rule.

Three attributes come from the unfoldingWord translators' notes and name the
kinds of figure of speech a word stands in, joined by `+` (`metaphor`,
`exmetaphor`, `personification`, `hyperbole`, `irony`, `idiom`, `euphemism`,
`metonymy`, `synecdoche`, `litotes`, `apostrophe`):

| attribute | how the word was found |
| --- | --- |
| `fig` | the note quotes the original words and they were found in the sentence |
| `figg` | the note quotes only English; the words were found through the English glosses of the original words (right about three times in four) |
| `figv` | the note's words were not found; the mark stands on the first word of the verse in each sentence and means "somewhere in this verse" |

No rule of reading looks at them. The reasoning step uses `fig` to keep
statements apart and reports the other two.

With `--with-ubs-senses` the word rows also carry the meaning codes the
treebanks hold: `ln` and `domain` (Greek, Louw and Nida), `sdbh`,
`lexdomain` and `coredomain` (Hebrew, Semantic Dictionary of Biblical
Hebrew). These are used with permission of the United Bible Societies by the
treebanks and must stay in git-ignored files.

## 2. Readings (`out/<lang>/<book>.jsonl`)

Written by `textlogic corpus`. One JSON object per sentence, in corpus order.

| field | meaning |
| --- | --- |
| `refs` | verses the sentence covers |
| `words` | number of words |
| `conn` | connectives that tie the sentence to what came before |
| `text` | the logical form, written out for reading |
| `form` | the logical form as a tree (below) |
| `background`, `background_text` | what the sentence takes for granted or adds in passing, as trees and as text |
| `rules` | every rule that fired, outermost first |
| `choices` | open questions, with the answer taken (below) |
| `skipped` | ids of words no rule read |
| `drops` | where words were left unread, with counts |
| `setting`, `oracle` | the setting the sentence stands in and whether it is an oracle or vision |
| `speech_path` | continued holders from outermost to innermost. Names from Clear alone have an `@` prefix. A missing level stays `?`. Inline speech remains in the form tree |
| `speaker` | the saying this sentence continues, when it stands inside a quotation opened earlier: `{event, holder}`, or `null` |
| `quote_level`, `quote_speaker` | level and speaker from the quotation data (0 and empty when the data has nothing) |
| `named` | names the quotation data gives a speaker, matched to the grammar's name for the same speaker |
| `free_vars` | variables left unbound (a defect when not empty) |
| `figures` | figures of speech the notes mark on content words: `{kind, lemma, found}` with `found` one of `quote`, `gloss`, `verse` (as `fig`, `figg`, `figv` above; `lemma` is empty for `verse`) |
| `figure_words` | `{kind, id}` for every word the notes quote in the original as part of a figure, whatever its word class; a word read as a variable is found by its id |
| `senses` | empty list in the distributed sentence format. Local dictionary fields are excluded |
| `unread` | number of words inside `unread` nodes |

### The logical form

Every node has an `op`.

| `op` | other fields | meaning |
| --- | --- | --- |
| `atom` | `atom: {pred, time, args: [{role, term}]}` | a predicate with its participants |
| `true`, `false` | | |
| `not` | `arg` | |
| `and`, `or` | `left`, `right` | |
| `if` | `kind`, `antecedent`, `consequent` | `IF` (taken as open), `WHENEVER` (general), `IF-CONTRARY` (contrary to fact), `EVEN-IF` |
| `all`, `some`, `generic` | `var`, `restr`, `body` | every, some, characteristically |
| `eq` | `left`, `right` | two names for one thing |
| `modal` | `kind`, `arg` | `MUST`, `MAY`, `CAN`, `NECESSARY`, `POSSIBLE`, `WISH`, `AIM` |
| `attitude` | `class`, `event`, `holder`, `content` | someone says, knows, thinks, wants or swears something: `SAY`, `KNOW`, `THINK`, `WANT`, `SWEAR`, and `REL` for any other verb that takes a clause |
| `ask` | `var`, `arg` | a question; `var` is empty for a yes or no question |
| `link` | `kind`, `dep`, `main`, `dep_asserted` | two statements tied by `BECAUSE`, `WITH-RESULT`, `IN-ORDER-THAT`, `WHEN`, `BEFORE`, `AFTER`, `UNTIL`, `AS`, `IN-RESPECT-OF` |
| `unread` | `note`, `words` | words no rule could read, with the reason |

A term is `{"ent": [...]}` (a thing named by its key words, head first) or
`{"var": "..."}`. `time` is `past`, `pres`, `fut`, `perf` (a present state from
a past event), `gnomic` (no particular time) or `-` (the form gives none).

Two predicates are reserved: `mention(of=X)` for a bare phrase that is all a
speaker says, and `address(to=X)` for a call to someone.

### Choices

    {"kind": "time", "anchor": "230090010061", "taken": "past",
     "options": [{"label": "past", "rule": "R-HB-QATAL"},
                 {"label": "future", "rule": "R-HB-QATAL-PROPHETIC"}],
     "evidence": ["E-SETTING:F-ORACLE-BOOK"]}

A choice is a place where the grammar licenses more than one reading. `kind`
is `time`, `force`, `question`, `scope`, `control`, `oath`, `describe` or `link`. `anchor` is the
id of the word it hangs on. `taken` records the selected answer, normally the default. Other options are licensed
readings, each with the rule that gives it. To take another one, pass
`<kind>@<anchor>=<label>` to `textlogic read` or `textlogic reason`.

| Kind | Selected labels and meaning |
| --- | --- |
| `force` | `statement` keeps the proposition, `command` wraps it in `MUST`, and a licensed `permission` wraps it in `MAY`. A prohibition has the negation inside `MUST`. |
| `question` | A focused Hebrew speech question offers `question` and `assertion`. Other constructions retain their existing question options. |
| `scope` | `universal_negation` gives `ALL x [R] NOT P`. The alternative `negated_universal` gives `NOT ALL x [R] P`. |
| `control` | `observer` or the source `subject` supplies the agent of the infinitive under perception and desirability. |
| `link` | `respect` states the comparison's dimension. `purpose` keeps the infinitive in the aim account. Other links have their own options. |
| `time` | Eligible verbless predications in narrative allow `past` alongside the default `present`. |

A guarded universal carries its exception in `restr` as a conjunction with
`not(eq(var, ent))`. Day constructions use `if` with kind `WHENEVER` for
prospective events and `link` with kind `WHEN` for narrated events. A causal
link may therefore have a conditional as its entire dependent.

## 3. Reasoning (`textlogic reason ... --out <dir>`)

| file | content |
| --- | --- |
| `report.txt` | the report for reading |
| `report.json` | the same as data: `sentences` (with the `figures` of each), `premises` (label, kind, note, sentence), `accounts`, `literal`, `kept_apart`, `consistent`, `model_checked`, `conflict`, `derived`, `steps`, `ties` |
| `premises.smt2`, `premises.p` | can the premises hold together? SMT-LIB 2 and TPTP |
| `step_<n>.smt2`, `.p` | each step the text marks, as a problem |
| `forced_<n>.smt2`, `.p` | each conclusion, as a problem |
| `exports.json` | the problems, each with what the Lean side expects (`sat`, `unsat`, `not-unsat`) |
| `model.json` | Numerical premises and decimal bit mask for a checked valuation, or JSON null if none was found. Bit i is the truth value of atom i. |
| `Certificates.lean` | each eligible finding has a `by decide` theorem and a companion `_meaning` theorem over all valuations. The certificate limit is ten atoms. |
| `z3.json` | written by `pipeline/check_smt.py`: Z3's verdict on each problem and the premises it used |

Each sentence in `report.json` has `label`, `refs`, `conn`, `text`, `account`,
`form`, `background`, `choices`, `rules`, `skipped`, `free_vars` and `figures`.
The account list contains resolved outer tags, in order. For example,
`["say:אִשָּׁה"]` plus a speech form whose holder is God keeps the inner
words inside the woman's report. Read the account and the form together.
The human report wraps continuations in the outer tags. Multiple particles
marking one relation to one sentence yield one step with a joined connective.

A finding (`conflict`, an entry of `derived`, the `finding` of a step) has
`statement`, `holds`, `support` (the premises it rests on, by label),
`confirmed` (the small problem was decided again by the verified procedure),
`atoms`, and:

| field | meaning |
| --- | --- |
| `sentences` | the sentences it rests on, by position in the passage |
| `figure_notes` | figures of speech the notes mark on words it rests on, where the statement was used as read |
| `choices_checked` | whether the other readings were tried (`false` with `--no-choices`, and for steps) |
| `choices` | one entry for each other answer to each reading choice in those sentences: `sentence`, `kind`, `anchor`, `taken`, `other`, `rule`, and `stands` (the same statement is still forced under that answer) |

`kept_apart` lists the statements kept apart as not meant literally, as the
sentence words them: `{label, statement}`, the statement ending in the kind
of figure in braces. `literal` is `true` when `--literal` was given. A
statement that carries the mark is written with `{not literal}` after it.

A step has `label`, `connective`, `kind` (`therefore` or `for`), `target`,
`target_sentence`, `finding`, and `gaps`: what was found for a step that
does not go through, each `{kind, text}`.

| gap `kind` | meaning |
| --- | --- |
| `outside` | the step is a "therefore" on the first sentence of the passage |
| `unread` | the sentence to be shown has words no rule could read |
| `empty` | it would follow only because what it rests on rules its condition out |
| `case` | it holds in a case an earlier sentence states |
| `later` | it follows once statements made later are taken in |
| `assumption` | it follows with a switch the caller can turn on; the text names the switch |
| `link` | it follows if two statements, named in the text, are taken as one |
| `new` | the sentence speaks of something nothing it could rest on mentions |
| `none` | none of the above |

Premise labels: `S3 1CO 15:13` is the third sentence of the passage;
`S3 ... .2` its second top-level part; `S3 ... +1` something it says in
passing; `B-ARG-DROP`, `B-SAME`, `B-TRUST` and `B-TIME` are bridges.

`pipeline/run_passages.py` gathers these into `summary.json` for a list of
passages: for each one the seconds it took, `kept_apart`, `step_gaps` and
`forced_detail`.

The first-order encoding of the exported problems is described at the top of
`lean/TextLogic/Reason/Export.lean`.

## 4. Scores

| file | written by | content |
| --- | --- | --- |
| `out/coverage.json` | `textlogic corpus` and `rule_report.py` | language counts include `words_not_read`, `sentences_fully_read` and `sentences_with_free_variable`. Local comparison or `--stamp` adds top-level `rules_sha256` using the validator's eight reading sources. |
| `out/retention.json` | `pipeline/audit_retention.py` | content words that leave no trace in the reading, by word class |
| `out/validation.json` | `pipeline/validate.py` | hash of the rule sources, and the scores against the translators' notes and the Septuagint, development and held-out parts apart |

## 5. DDF bridge

All paths here are relative to `out/reason/ddf/`. The exporter reads the
indexed passages in TSV order. The summary binds the executable and input
book to each report, certificate source and list of prover questions with
SHA-256. Each `z3.json` record includes the solver version, `method`, `direct`
verdict and the digest of its SMT input. The bridge requires a direct answer.
For an exploratory run with wildcard trust only, a direct unknown can be
followed by a search for a model that also equates each speech account
with its parent. An `identity-witness` result establishes satisfiability
because every original assertion remains present. Failure of this stronger
test leaves the original verdict open. Any missing verse or result, unknown verdict, disagreement, changed
input, unbound variable, nondefault trust or literal switch, or unchecked
model prevents publication of a new bridge. A previous manifest can still
exist after a failed run. Check the exit status and hashes before consumption.

| File | Contract |
| --- | --- |
| `ddf_bridge_manifest.json` | Schema 1. Contains `rules_sha256`, executable, coverage, list, summary and module digests, `kernel_checked`, `namespace`, `totals` and `passages`. |
| `DDFTextLogicCertificates.lean` | Imports only `TextLogic.Reason.Prop`. Each passage has a namespace `TextLogic.DDFCertificates.PNN`. Only the numerical propositions and their proofs enter this module. |

Each passage records `number`, `id`, `verses`, `label`, `file`, `dir`,
`rules_sha256`, `corpus_sha256`, `sentences`, `skipped_words`, `accounts`,
`open_choices`, `figures_kept_apart`, `consistent`, `model_checked`,
`steps_marked`, `steps_that_go_through`, `forced_conclusions`, `z3`,
`kernel_theorems`, `theorem_declarations`, `model_theorem`, `theorems` and input hashes.
The account count excludes the narrator. Open choices are individual sites.
A conclusion records its support labels, figure notes, one-at-a-time
alternatives and a theorem name when eligible. The original certificate
comments in the passage directory map proposition numbers to claims.
No lexical sense fields or gap explanations enter the bridge.

`kernel_theorems` counts certified findings. `theorem_declarations` counts
two declarations per finding plus one `has_model` theorem per passage.
Each `grounding` contains the full list of numerical propositional premises.
Its witness is checked by kernel reduction using `Nat.testBit`. The list
is split into blocks to keep elaboration depth bounded. The valuation is
shared across all blocks. The current totals are 34 `model_theorems` and
eight finding declarations. The independent first-order Z3 checks have
a different semantics and are counted separately.
For example, `TextLogic.DDFCertificates.P23.forced_1_meaning` transfers
a premise list to a conclusion for every valuation of its indexed atoms.
The manifest identifies the reading behind that proposition. The consumer
must justify any mapping to a DDF premise. The Lean check covers the
bundled propositions and proofs. It does not certify that mapping.

## 6. Speech comparisons

`textlogic diff fileA.tlr "BOOK 1:1-2" fileB.tlr "BOOK 2:1" --out dir`
compares the whole sentences that intersect each verse selection. Both
books are read with their earlier discourse context and grammar defaults.
The default directory is `out/diff`.

- `diff.txt` prints removed and added nodes with their structural address,
  inherited accounts and operators. The two signs refer to the direction
  of comparison. Moving an expression changes its address.
- `diff.json` records the ordered reference lists, grammar hash, an
  interned `nodes` table and four zero-based vectors. `before` and `after`
  enumerate nodes in traversal order. `removed` and `added` are their
  directed differences. A node has `kind`, `value`, `scope` and `path`.
  The sentence ordinal, main or background branch, and branch positions
  distinguish repeated phrases. Predicates have a second node for the
  rendered clause and its participants. Negated equality in a restriction
  is marked as an exclusion.
- `DiffCertificates.lean` proves the numerical difference by `decide`.
  `only_iff`, `added_iff`, `removed_iff` and `reverse_delta` specify
  membership and comparison direction. `negation_visible` covers an
  atomic denial. `pipeline/check_diff.py` tests addresses, computes
  differences independently, checks the attribution examples and runs
  Lean on each certificate.

An address change can produce two entries for the same words. These are
structural comparisons. They do not establish intent, historical
misquotation, or equivalence between translations.

## 7. Allusion and control measurements

`python -I pipeline/allusion_score.py` writes `out/allusion.json`.
The input query records the claim IDs that use this comparison, sample
references, permitted lemmas at each ordered slot, matching morphology
codes and a contiguous surface sequence for each language. The Greek
query is shared by Rahlfs and MACULA Greek. The Hebrew analogue has
independent slots. All counts use verse units and include the targets.
The scorer sorts TLR words by source token ID, retaining segmented
morphemes, and reads the dense Rahlfs Text-Fabric word features in their
original order. It checks the LXX word count against `otype.tf`.

Each verse contributes at most once per test. The `pair` field counts the
first two ordered slots and `ordered` counts all slots. Intervening words
are allowed. `morph_ordered` also requires the specified inflections,
including voice, number and case. This captures an ordered grammatical
pattern without claiming a dependency parse of Rahlfs. `contiguous`
requires adjacent surface forms. Matching uses case-folded Unicode
letters after canonical decomposition, ignoring accents, punctuation and
vowel points. Greek morphology disregards punctuation and treats a second
aorist as an aorist. The query declares all lexical alternatives explicitly.

| Corpus | Verse units | Tokens | Pair | Ordered triple | With morphology | Adjacent phrase |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Rahlfs 1935 | 30,371 | 623,693 | 6 | 2 | 1 | 1 |
| MACULA Greek | 7,939 | 137,741 | 1 | 1 | 1 | 1 |
| MACULA Hebrew | 23,213 | 475,911 | 14 | 2 | 1 | 2 |

The three denominators belong to different editions and tokenizations.
`matches` retains all hits. `samples` includes failed controls too.
`information_bits` is log base two of the number of verse units divided
by the hit count, or null for no hits. These descriptive frequencies
depend on the query and supply no probability of authorial intention.
`normalized_sha256` fingerprints the stream of references, normalized
lemmas, normalized forms and inflection codes. The query and the
reference controls are checked by `python -I pipeline/test_allusion.py`.

## 8. Overlay and consuming applications

See [the overlay guide](OVERLAY.md) for the schema, profile checks and
support semantics. The standalone output contains an `invariants` array,
a `profileInvariant` Boolean per claim and two theorems per experiment.
An incomplete search must be interpreted through its `complete` flag.
The verified distribution manifest also fingerprints the catalog, run,
input corpora and generated artifacts.

The consumer in `formal/ddf-lean` runs `python -I sync_textlogic.py` after
the passage, overlay, comparison and corpus checks. Its `--check` mode
detects drift without writing files. The consumer imports the synchronized
Lean modules, rechecks their numerical certificates, verifies the graph
and renders `textlogic_bridge` alongside the existing Explorer fields.
The section contains immutable raw sentence records, accounts, source
links, independent forward experiments, the profile matrix, speech diffs,
corpus measurements, Stage 1 links and the audit results. Imported
`R.TL.*` identifiers belong to the bridge. Only registered DDF choices
can become inputs to the forward premise compiler. The Romans 5:12
attachment options and the Romans 5:18 scope experiments are distinct.
No consumer package is required to build or execute TextLogic.

## 9. The full Scripture and dossier registry

`pipeline/all_ddf_scripture_sources.tsv` preserves the source order and
the original passage labels. Semicolons separate independently reasoned
blocks. Commas within a block join chapter ranges in one reading window.
English verse subdivisions use the enclosing treebank verse. ACT 19:41 is
the closing phrase of 19:40 in the two Greek streams used here. The two gap
columns distinguish absence in MorphGNT from absence in MACULA. Consult the
[Cambridge textual note on Mark 7:16](https://www.bibliaplus.org/en/commentaries/236/cambridge-greek-testament-for-schools-and-colleges-commentary/mark/7/16)
for the local evidence in Sinaiticus and Vaticanus.

`out/reason/full/summary.json` lists sources and runs. Each run fingerprints
the executable, grammar, corpus file and generated artifacts. Resume checks
all these inputs. Timeouts are explicit. An incomplete block, solver
disagreement, stale model or unproved target prevents verified export.
The default pool has four workers and rejects larger values. A solver timeout
applies per query and a separate 180-second default deadline covers each block.
An unknown result cannot be counted as agreement.

`model.json` stores the selected valuation as a decimal bit mask. Each forced
goal has the original pre-renumbering propositional expression and zero-based
premise positions. The first-order export may lack a reusable atom for an
entire discourse relation. In that case the checker adds an explicitly
grounded query for the retained support and the negated goal. This is a
separate kind of agreement from proving the quantified first-order target.

`textlogic_bridge.corpus` adds the following to the existing Explorer fields.

* `sources` contains the 861 register entries, block keys and comparison
  witness status. An omission has its own provenance. The John variant
  block is separately readable in MACULA.
* `blocks` contains 910 grounded windows. It carries raw sentence and
  speaker projections, rule IDs, residual skipped IDs, model and implication
  theorem names, sensitivity observations and Z3 query digests.
* `dossiers` supplies the 178 full input bundles and their profile verdicts,
  supports, minimum-by-inclusion deletion sets, counterexamples and
  invariance decisions. The `proof` index points to a shared exact finite
  problem in `Corpus/Trials.lean`. The claim ID, tag order and projected
  selections are revalidated at each use.
* `agency` holds the Chapter 5 portable bundle, answers, proof indices and
  the opening-verb lexical control. The 18 profiles and 37 claims in this
  experiment are separate from the 178 dossier bundles.
* `sourceTotals`, `overlayTotals`, `registrySha256` and `grammarHash`
  allow clients to detect different inventories and versions.

The separate citation control uses Genesis 15:6 and Galatians 3:6.
Ordered belief, reckoning and righteousness with the specified morphology
occur together once in the Hebrew and once in the LXX. The three Greek NT
matches are Romans 4:3, Galatians 3:6 and James 2:23. This is a positive
control for a known citation pattern. Rarity cannot establish authorial intent.
