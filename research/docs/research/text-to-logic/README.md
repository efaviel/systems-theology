# TextLogic

**[Start with a word](START.md)** · [Download all 66 books as reading tables](https://systemstheology.com/downloads/research/textlogic.zip) · [Data credits](READING-DATA.md)

[Research library](../README.md) · [Trace a verdict or design an interview](REUSE.md) · [Combined passage and scope test](../findings.md#when-a-passage-is-missing-and-a-reading-narrows) · [Consumer checks](../../../formal/ddf-lean/TEXTLOGIC.md)

## Try a reading

From the repository root, run the portable checks with Python 3.10 or newer.

~~~powershell
cd research/docs/research/text-to-logic
python -B tools/trace.py audit
python -B -m unittest discover -s tools
~~~

The [reuse guide](REUSE.md) shows how to inspect a claim and compare its readings. The [standalone Lean package](lean/) checks the logical rules. To reconstruct the full corpus, follow the source and license instructions below.

Use the [completion study](COMPLETION.md) to test an implication on every legal selection. [Compare two Luke and Acts claims](http://localhost:8765/explorer/library.html#compare?from=tl:ch5:opening_arc&to=tl:ch5:assisted_attention&via=readings) and swap their order. The [fault study](../methods/robust-interviews.md) checks whether an interpretation can still be identified after a wrong answer, both with the original profiles and after adding alternatives.

[Coordinate 178 dossier tests](ALIGNMENT.md) in thirteen rounds. Use the [reading ID comparison](http://localhost:8765/explorer/library.html#compare?from=tl:PHIL.FS.005:apply1&to=K.FIN.011&via=bindings) to trace where a decision enters a source binding.

[Test joint adoption](COMPILATION.md) before transferring a documentary selection into an interpretation profile. In the [Colossians comparison](http://localhost:8765/explorer/library.html#compare?from=tl:PHIL.CG.009:apply1&to=tl:PHIL.CG.009:apply2&via=compilation) both applications are available for review, but the two readings cannot be active together.

From the Hebrew and Greek text of Scripture to logical form, and from logical
form to checked conclusions, with every step named and every score compared
against judgments made by other people.

The chain has five steps. Each one hands the next a file you can open.

| step | what it does | where |
| --- | --- | --- |
| 1. Text rows | every word of the text with its id, form and place | `corpus/` (from the MACULA treebanks) |
| 2. Judgments from outside | syntax trees, verb frames, referents, quotation levels, figures of speech, all marked by other people | the same rows |
| 3. Grammar to logic | fixed, named rules turn each sentence into a logical form | `lean/TextLogic/Interp.lean`, `Read.lean`, `Context.lean`, `Lexicon.lean` |
| 4. Reasoning | what a passage commits to, what it forces, whether its marked steps go through | `lean/TextLogic/Reason/` |
| 5. The record | Lean theorems for confirmed conclusions, problems for outside provers, scores | `out/` |

Lean 4 implements the reader, search, export of proof statements and the
verified propositional procedure. The Lean package has no external
dependencies. Python prepares annotations, compares readings, calls Z3
and assembles the checked bundle.

## Compare interpretations with a standalone overlay

The [agency and hardening study](spec/CHAPTER5-REPORT.md) illustrates how an overlay narrows a claim.

Try the [two-reading example](overlays/example_scope.json) or the
[Chapter 4 study](overlays/chapter4_eden_to_emmaus.json). A profile names
the decisions to test. The analyzer finds every minimal support and every
minimal set of removals, and supplies a counterexample for each necessary
step in a support. The overlay command runs with just the executable and
the catalog. Live comparisons also need the relevant row file.

```powershell
$env:LAKE_JOBS = "2"
$env:LEAN_NUM_THREADS = "2"
$env:RAYON_NUM_THREADS = "2"
$env:OMP_NUM_THREADS = "1"
$env:OPENBLAS_NUM_THREADS = "1"
Set-Location lean
& ..\pipeline\lake-capped.ps1 build -j 2 TextLogic textlogic
Set-Location ..
$tl = "lean\.lake\build\bin\textlogic.exe"
$catalog = "overlays\chapter4_eden_to_emmaus.json"
& $tl overlay $catalog --out out\overlay\ch4 --workers 2
& $tl reason corpus\hbo\01-Gen.tlr "GEN 3:1-7" --overlay $catalog --profile MTContextual --out out\overlay\mt --workers 2
Set-Location lean
& ..\pipeline\lake-capped.ps1 env -j 2 lean ..\out\overlay\ch4\OverlayCertificates.lean
Set-Location ..
```

The [overlay guide](spec/OVERLAY.md) explains how to write your own
catalog, check source identities and read a counterexample. The reference
study has 43 spans, 26 tags, nine profiles and 34 claims. Its 306 verdicts
include 108 raw entailments, 57 minimal supports, one conditional
entailment, 128 underdetermined cases and 12 refutations. Lean checks
32 dependency counterexamples and 12 cross-profile invariants. The
grammar and its validation scores stay separate from these profile results.

## Compare two reports of speech

Run the following from this directory after building the executable.

```powershell
$tl = "lean\.lake\build\bin\textlogic.exe"
$g = "corpus\hbo\01-Gen.tlr"
& $tl diff $g "GEN 2:16-17" $g "GEN 3:2-3" --out out\diff\woman --workers 2
Set-Location lean
& ..\pipeline\lake-capped.ps1 env -j 2 lean ..\out\diff\woman\DiffCertificates.lean
Set-Location ..
python -I pipeline\check_diff.py --workers 2
```

The result locates the touching prohibition inside the woman's report
of divine speech. Each row records the logical operator, position and
speaker path. Use any two TLR files. The comparison preserves each
language's own terms. A cross-language comparison therefore needs lexical
review before you interpret a difference as an omission.

## Measure a possible echo

```powershell
python -I pipeline\allusion_score.py --lxx ..\..\..\.treebank_cache\lxx_rahlfs\LXX-main\tf\1935 --workers 2
python -I pipeline\test_allusion.py --workers 2
python -I pipeline\test_overlay.py --workers 2
```

This optional Python tool uses only the standard library. Supply the
[CenterBLC Rahlfs Text-Fabric features](https://github.com/CenterBLC/LXX)
in the 1935 format and the two local MACULA directories. Edit a copy of
[the query](overlays/eyes_opened_query.json) and pass it with `--query`
to investigate another construction. The [output reference](spec/OUTPUT.md)
explains the denominators, normalization and assumptions.

The Greek three-lemma sequence occurs in Genesis 3:5 and 3:7 in Rahlfs.
Only 3:7 matches the selected inflections. The New Testament match is
Luke 24:31. This observation motivates a comparison. The allusion and
restoration hypotheses remain separate decisions.

## What makes a result count

Three habits run through all of it.

1. **Keep source annotations traceable.** MACULA supplies syntax, verb
   frames and referents. Clear supplies quotation levels and speakers.
   The unfoldingWord notes supply figure marks. When an interpretation
   competes with a supplied participant, retain the alternative explicitly.
2. **The rules are fixed and named.** A reading lists every rule that fired.
   Where the grammar licenses more than one reading (a past form in an
   oracle, a question that may be rhetorical, a "you shall" that may be a
   command), the output holds the default and the alternatives, and a reader
   can take another one on the command line. Nothing is settled silently.
3. **Compare with external judgments.** The deterministic held-out split
   uses a verse hash. The audit records marked hits, rates on unmarked
   verses and the textbook comparison. Regression examples belong to
   tests. Reading rules use grammar and discourse evidence.

## Layout

    lean/                  the Lean package (library TextLogic, program textlogic)
      TextLogic/LF.lean        the logical form language
      TextLogic/Word.lean      words and verb forms
      TextLogic/Source.lean    rows and trees
      TextLogic/Lexicon.lean   closed word lists, Greek and Hebrew
      TextLogic/Context.lean   settings: narrative, speech, oracle, law, wisdom
      TextLogic/Interp.lean    the rules for clauses and phrases
      TextLogic/Read.lean      what runs across sentences: quotations, cases
      TextLogic/Json.lean      JSON output
      TextLogic/Reason/Prop.lean     a decision procedure, proved correct
      TextLogic/Reason/Ground.lean   from readings to premises; accounts; bridges
      TextLogic/Reason/Search.lean   search, and the check that makes its answers count
      TextLogic/Reason/Export.lean   SMT-LIB and TPTP
      TextLogic/Reason/Report.lean   the report and the Lean theorem file
      TextLogic/Reason/Tests.lean    tests that run at every build
      TextLogic/Evidence.lean        witness spans and status
      TextLogic/Diff.lean            addressed logical-form comparisons
      TextLogic/Overlay.lean         finite experiments and result checking
      TextLogic/Overlay/             semantics, catalogs, live comparison and export
      TextLogic/OverlayTests.lean    kernel tests including all 32 switch settings
    overlays/              portable experiments and profiles
    pipeline/              file conversion and scoring (Python)
    spec/RULES.md          every rule, with counts
    spec/OUTPUT.md         every file format
    spec/AUDIT.md          evaluation and DDF results
    spec/OVERLAY.md        creating and checking a portable research catalog
    corpus/  out/  .venv/  generated, not in git

## Running it

For reading and source inspection, follow the [quick start](START.md). To reproduce the original research inputs, use the steps here. These are separate from the reading tables. They add optional lexical codes, a Hebrew gloss and translation-note marks. Check the [source permissions](#data-and-licences) before using these additional inputs. Keep the resulting files local.


All commands from this directory, in PowerShell. Python that reads downloaded
data is run with `-I`.

Build (a few minutes the first time; the reasoning tests run as part of it):

    cd lean; & ..\pipeline\lake-capped.ps1 build -j 2 TextLogic textlogic; cd ..

For the full research replay, the following commands reproduce the inputs from the three upstream datasets. The source downloader reuses an existing `build/sources` directory prepared by the quick start. Use an empty `corpus` directory to preserve any local work.

    python -I pipeline/fetch_sources.py
    python -I pipeline/ingest_macula.py corpus --cache build/sources --out corpus --with-sil-gloss --with-ubs-senses
    python -I pipeline/attach_quotes.py --corpus corpus --quotes build/sources/speaker-quotations
    python -I pipeline/attach_figures.py --corpus corpus --cache build/sources

Read one or more verses, with the rules and the open choices:

    lean\.lake\build\bin\textlogic.exe read corpus\grc\07-1corinthians.tlr "1CO 15:13" --workers 2

Take another licensed reading (`<kind>@<word id>=<answer>`):

    lean\.lake\build\bin\textlogic.exe read corpus\hbo\23-Isa.tlr "ISA 9:1" time@230090010041=future --workers 2

Read the corpus:

    lean\.lake\build\bin\textlogic.exe corpus corpus out --workers 2

Reason about a passage:

    lean\.lake\build\bin\textlogic.exe reason corpus\grc\07-1corinthians.tlr "1CO 15:12-20" --out out\reason\1co15 --workers 2

Switches of `reason`: `--trust say:<holder>` counts a speaker as reliable
(`--trust "*"` for every speaker), `--generics` reads what is said to be
characteristically so as a rule, `--literal` reads every statement as it
stands whatever the notes mark, and `--no-choices` skips the check of
conclusions against the other readings. A reading choice is given as
`<kind>@<word id>=<answer>`, as for `read`.

Have Z3 answer the same questions, and the Lean kernel check the theorems:

    .venv\Scripts\python.exe -I pipeline\check_smt.py out\reason\1co15 --workers 2
    cd lean; & ..\pipeline\lake-capped.ps1 env -j 2 lean ..\out\reason\1co15\Certificates.lean; cd ..

For the independent scoring step, also supply the [Rahlfs inputs](#data-and-licences) under `build/sources/lxx_rahlfs/LXX-main/tf/1935`. This optional score requires its own upstream files.

    python -I pipeline\validate.py --out out --corpus corpus --lean lean --cache build/sources --json out\validation.json --workers 2

To measure the effect of a rule change, compare a baseline with the regenerated corpus.

    New-Item -ItemType Directory -Path out.prev -Force
    Get-ChildItem -LiteralPath out -Force | Copy-Item -Destination out.prev -Recurse -Force
    lean\.lake\build\bin\textlogic.exe corpus corpus out --workers 2
    python -I pipeline\rule_report.py --out out --before out.prev --show 25 --workers 2
    python -I pipeline\audit_retention.py --out out --corpus corpus --lexicon lean\TextLogic\Lexicon.lean --json out\retention.json --workers 2

Z3 lives in `.venv` (`python -m venv .venv`, then
`.venv\Scripts\pip install z3-solver==5.5.0.0`).

## Reasoning: what is claimed and what is not

`textlogic reason` answers four questions about a passage and says, for each
answer, what it rests on.

1. Can everything the passage says hold together? If not, the smallest set
   of statements that cannot.
2. What does the passage force that none of its sentences states?
3. Where the text itself marks a step ("therefore", "for"), does the step go
   through on what the passage states?
4. Which statements does the text tie together inside a sentence?

**Accounts.** Every statement belongs to an account: the text's own, or what
someone in it says, knows, thinks, wants or swears, or what is commanded or
wished. What the serpent says is not charged to the narrator, and "you must
go" does not conflict with "he did not go". Inside one account the usual
logic holds, so a speaker who contradicts himself is reported. Counting a
speaker as reliable is a declared assumption (`--trust say:<holder>`), and
every conclusion that uses it lists it.

**Checks.** A successful model is checked against every grounded premise.
For an entailment, search reduces the support to an inclusion-minimal set.
The verified decision procedure rechecks supports of up to 16 atoms.
The kernel certificate generator accepts confirmed findings with up to
10 atoms. Z3 separately receives first-order problems with quantifiers.

**What a theorem says.** A certificate says that the listed premises force
the conclusion. The premises are what the rules read from the text. The
theorem says nothing about whether the rules read the text rightly; that is
what the scores below are for.

**Statements not meant literally.** The unfoldingWord translators' notes
mark figures of speech verse by verse and quote the words. A statement built
on words the notes quote as a metaphor, an extended metaphor, a
personification, a hyperbole or irony is kept apart: it stays a premise, but
it is not the same statement as the one made with the same words where no
figure is marked. "I am the door" does not meet "the door was shut", and an
identification marked as a figure ("Christ, the firstfruits") does not let
one name stand in for the other. Two statements that are both marked still
meet, so an argument that runs inside a figure still runs.

A statement is built on a marked word when the word is its verb (a bare "to
be" or "to become" does not count) or the head word of one of its
participants. Where the marked word is read as a variable ("all",
"anything", "whoever"), every statement about that variable is built on it.
The other kinds the notes mark (idiom, euphemism, metonymy, synecdoche,
litotes, apostrophe) change nothing in the reasoning; a conclusion that rests
on such words says so. The marks never change a reading: the logical form of
a sentence is the same with and without them, and `--literal` switches the
keeping apart off.

**Time.** A statement in the perfect (it has happened and stands) entails
the same statement in the past (it happened). Nothing runs the other way,
and no other two times are tied.

**When a step does not go through.** Where the text marks a step and the
passage's own statements do not carry it, the report says what would. Two
cases cannot be tested and are named as such: a "therefore" on the first
sentence of the passage, which points to what stands before it, and a
sentence with words no rule could read. Otherwise five things are tried, in
this order:

1. a case an earlier sentence states ("it holds in the case that S2 states");
2. statements made later in the passage;
3. an assumption the caller can switch on: counting the speakers as
   reliable, reading general statements as rules, reading figures literally;
4. taking two statements as one, on strong grounds only: they turn on the
   same word (not a bare "to be") at another time or with other
   participants, or on two words with one entry in the dictionaries of
   meaning the treebanks carry;
5. if none of these, what the sentence speaks of that nothing it could rest
   on mentions, with the nearest statement that is there. Here weaker
   likeness counts too: a shared domain of meaning, shared participants.

A suggestion under 1 to 4 is listed only when the step does follow with it,
when it does not give the conclusion by itself, and when it can hold
together with what the step rests on. A conditional does not count as
following where what it rests on rules its condition out. The list is what
was tried, not everything that could close the step.

**Reading choices.** For every conclusion the passage forces, each other
answer to each open reading choice in the sentences it rests on is tried,
one at a time, by reading the book again with that answer. The report says
that the conclusion stands under all of them, or names the answers under
which it does not.

Example, 1 Corinthians 15:12-20. From 15:13 ("if there is no resurrection of
the dead, Christ has not been raised") and 15:20 ("Christ has been raised
from the dead") the passage forces "there is a resurrection of the dead",
which no sentence in it states. The search, the verified procedure, the Lean
kernel and Z3 agree, and Z3 names the same two sentences.

## Results

[The earlier audit](spec/AUDIT.md) gives the original before and after counts, every
held-out comparison, all 34 passage results and the eight Chapter 4
readings. The current reading hash starts with `def7e881`.

| Corpus | Words read | Fully read sentences | Sentences with free variables | Audited words without a lexical trace |
| --- | ---: | ---: | ---: | ---: |
| Greek | 135,050 / 137,741 | 7,253 / 8,010 | 0 | 680 / 80,995 |
| Hebrew | 469,955 / 475,911 | 21,449 / 23,213 | 0 | 3,205 / 308,704 |

The [Chapter 5 comparison](spec/CHAPTER5-DELTA.json) covers all 31,223 sentences.
It records 41 newly complete readings and no lost complete readings. The grammar
leaves 8,647 words unread. The lexical audit covers eight more Greek and 58
more Hebrew words. It flags seven fewer missing Greek traces and the same number of missing Hebrew traces. Six speeches still have wholly
unread content. Coverage alone cannot establish semantic retention.

All marked held-out hit counts were stable. The unmarked Greek double
negative rate moved from 10.53% to 10.40%. Of 92 held-out qatal forms
rendered as future in the Septuagint, the reader takes 38 as future, offers
39 more and misses 15.

The default DDF run checked models for all 34 passages. Across 272 sentence
occurrences it records 338 reading choices, 79 skipped words and 111
statements kept apart by figure marks. Z3 agreed on all 67 queries. The
four certified findings consist of two sensitive to reading choices in
Ezekiel 34 and two in 1 Corinthians 15. None of the 29 marked argumentative
steps followed from the tested premises alone. A failed step can signal
an unstated assumption or an incomplete reading.

### Inspect the readings

    lean\.lake\build\bin\textlogic.exe read corpus\hbo\01-Gen.tlr "GEN 2:15-17" --workers 2
    lean\.lake\build\bin\textlogic.exe read corpus\hbo\01-Gen.tlr "GEN 3:1" question@010030010161=assertion scope@010030010191=negated_universal --workers 2
    lean\.lake\build\bin\textlogic.exe reason corpus\hbo\01-Gen.tlr "GEN 2:16" "GEN 3:4" --out out\reason\gen2-3 --workers 2

The grant in Genesis 2:16 is a permission with an explicit exception.
The boundary and the conditional warning remain in the divine speech.
Genesis 3:1 offers both the question and the scope of the denial as
choices. In 3:3 the woman's account contains the reported prohibition
of touching. Luke 4:10 and 4:11 form one coordinated written quotation.
Romans 5:18 keeps the two means and results in parallel with no tense
assigned to the implicit predicate.

The build evaluates source regressions from syntax-only fixtures in
`lean/TextLogic/Data/*.rows`. Recreate them after changes to source
annotations with `python -I pipeline/regression_rows.py`. The search tests
also compare 600 generated problems with exhaustive valuation and check
support reduction on 600 more.

## Known limits

- **Source judgments.** A checked model can still have inaccurate roles,
  pronoun links or time. Review unresolved names beginning with `@` and
  implicit participants shown as `_`. A missing quotation level can remain
  unknown. Wording fallback fired in 399 Hebrew sentences. Its accuracy
  with the external labels withheld has not been measured.
- **Questions and negation.** Focused speech questions cover a particular
  Hebrew construction. Other unmarked questions remain difficult. The
  negative test still hits 14 of 32 Greek and 12 of 28 Hebrew marked
  verses. Concord and emphatic denial can express one semantic denial.
- **Time.** Greek future alternatives outside oracle settings showed
  insufficient evidence in a trial. The present default for eligible
  verbless narrative clauses has an explicit past alternative. Hebrew
  yiqtol still often receives future time where the translation has another
  tense. Some implicit conditions and cases spanning sentences are missed.
- **Scope.** A neighboring Hebrew prohibition must match the earlier
  universal by form and participants to restrict it. More distant exceptions
  need review. Some Greek exceptions with embedded or modal predicates
  remain unread. Bare universals exclude reporting-only referents and event
  pointers. No general ontology determines who can fill every role.
- **Modality.** Permission is an opaque modal proposition. Obligation has
  its own account. The engine has no general deontic consistency calculus.
  Plural participants remain joint. A denial of a joint action says
  nothing about each participant separately.
- **Steps the text marks** are tested on what the passage states. A step
  that rests on something the reader is expected to supply is reported as
  not going through, with what was found that would close it. Only the five
  kinds of thing listed above are tried, and only a limited number of each.
- **Figures of speech: a stretch of words, not a word.** A note quotes a
  stretch of words, and every statement built on a word of the stretch is
  treated alike. In John 10:8 the hyperbole is "all", and "came before me"
  is kept apart with it. Words are matched by dictionary form inside the
  sentence, so a word that stands in a sentence twice, once in the figure
  and once outside it, is marked both times.
- **Figures of speech: only what the notes mark.** A figure the notes pass
  over is read as it stands. The notes were written for translators; they
  tend to mark a common figure where it first comes up and not at every
  later place, and they are one team's judgment.
- **Figures of speech in the Old Testament are mostly placed through
  English.** Of 14,358 notes of the kinds used, 2,297 quote the Hebrew and
  are placed by it. 9,115 quote only English and are placed by matching
  that against the English glosses of the Hebrew words, which puts the mark
  on the right words about three times in four (76.3% on the development
  part and 74.4% on the held-out part, measured on the notes that have both
  quotes; the held-out figure was looked at once before the last change to
  this step, so it is not a clean one). Marks placed this way are reported
  as "probably" and never keep a statement apart. 2,946 notes could not be
  placed in a sentence and are reported for the verse. In the New Testament
  6,320 of 6,389 notes are placed by their Greek quote.
- **Errors in the outside data pass through.** In Isaiah 9:1 the treebank's
  verb frame names a word of 8:1 as the subject of "walking", so the reading
  says in passing that the LORD walks in darkness, where the text says the
  people do. The rules follow the data; they do not second-guess it.
- **Speed.** Search has no clause learning. The Emmaus passage took about
  eleven seconds on the audit run. Larger contexts can cost much more.
- **The same figure marked at one verse and not at the next.** Two
  statements made with the same words meet only if both are marked or
  neither is. Where the notes mark a figure at one verse and pass over it at
  another, the two no longer meet, and a conclusion that runs through both is
  lost. `--literal` shows what is drawn without the marks.
- **"All" marked by itself.** Where "all" stands with a noun, the variable
  is named by the noun. A note that quotes "all" alone as an overstatement
  is then not found; one that quotes the phrase is.

## Design positions to review

These are choices of substance that someone else might make differently.

1. Quotation: the outside data decides where it has an answer; wording is the
   fallback. Reported speech counts as content of the saying, not as the
   narrator's statement.
2. A lone case sentence followed by a sentence: the next sentence is the
   consequence by default, with "continues the case" and "stands apart" as
   alternatives.
3. Two reserved predicates, `mention` and `address`.
4. Reasoning: each speaker's or command's account is read as how things
   stand according to it, with ordinary logic inside. Trusting a speaker
   makes his account and the reporting account agree both ways.
5. Bridges (`B-ARG-DROP`, `B-SAME`, `B-TRUST`, `B-TIME`) are assumptions
   with labels, not rules of the text.
6. A Hebrew perfect with "and" joined to it, inside speech, defaults to the
   future.
7. Five kinds of figure keep a statement apart (metaphor, extended metaphor,
   personification, hyperbole, irony) and six only raise a note on the
   conclusion (idiom, euphemism, metonymy, synecdoche, litotes, apostrophe).
   The line is drawn where the words, taken as they stand, say something the
   writer does not assert. Someone could draw it elsewhere: an idiom such as
   "fell asleep" for "died" is used as read here. The five share one mark,
   because the notes call the same figure by different names from verse to
   verse.
8. A statement is marked when its verb or the head word of any participant
   is marked. A narrower rule (the verb, or what is said of the subject) was
   tried first; it split John 3:20 from 3:21, where the notes quote "the
   light" in one verse and "comes to the light" in the other. The wider rule
   marks more: "the sheep hear his voice" is kept apart from a sentence that
   means sheep.
9. The perfect entails the past and nothing else about time is assumed. A
   present does not entail a future, and a past does not entail a perfect.
10. Words that share a domain of meaning are used only to point at the
    nearest statement. They never make a bridge and never make two
    statements offered as one, because one domain holds opposites: in
    1 Corinthians 15 "raise" and "fall asleep" stand in the same one.
11. A conditional whose condition is ruled out by what it rests on is not
    counted as following from it.

## Full source and dossier replication

Start with the corpus and reading commands above and the chapter study below.
The 34-passage experiment is still a separate regression test. The full
registry runs each contiguous block in book context. Disjoint blocks keep
separate discourse and speaker scopes. The compiled source lists every block
in order. A source's combined result is the collection of those results.
There are no cross-block inferences.

Use the SIL [English versification table](https://raw.githubusercontent.com/sillsdev/libpalaso/master/SIL.Scripture/Resources/eng.vrs.txt)
at `out/eng.vrs` and the local MorphGNT SBLGNT checkout for the first command.
The script checks the table digest, all 19 Lean source inventories and the
compiler projection. Subsequent commands can use the checked-in TSV directly.
The Python solvers and all DDF tooling are optional for standalone Lean users.

```powershell
$env:LAKE_JOBS = "2"
$env:LEAN_NUM_THREADS = "2"
$env:RAYON_NUM_THREADS = "2"
$env:OMP_NUM_THREADS = "1"
$env:OPENBLAS_NUM_THREADS = "1"
$tl = "lean\.lake\build\bin\textlogic.exe"
python -I pipeline/source_registry.py --check --workers 2
python -I pipeline/run_passages.py --list pipeline/all_ddf_scripture_sources.tsv --corpus corpus --exe $tl --out out/reason/full --workers 2 --timeout 400 --resume
.venv\Scripts\python.exe -I pipeline/check_smt.py out/reason/full --workers 2 --timeout 15
python -I pipeline/build_dossier_overlays.py --workers 2
python -I pipeline/check_diff.py --workers 2
python -I pipeline/allusion_score.py --query overlays/faith_query.json --out out/faith.json --workers 2
```

The full run has 861 source records, 910 modeled blocks, 7,570 sentence
occurrences, 50 forced results and four positive discourse steps. Z3 checks
1,760 first-order problems and one grounded temporal link. Of the 861
records, 449 have zero skipped words. The other 412 have 2,115 skipped
occurrences in aggregate. Thirty forced results fail a tested alternative.
Do not read these conclusions as profile-invariant findings.

[Every finding and coverage gap](spec/CORPUS-REVIEW.md) is indexed by source,
block and sentence. Preserve a prior sweep separately to reproduce the
historical comparison with `pipeline/review_sources.py --before <directory>`.
[The overlay guide](spec/OVERLAY.md) explains what the 178 catalogs measure.
The [Chapter 5 experiment](overlays/chapter5_agency_hardening_and_grace.json)
is separate. Its 37 claims compare 18 profiles. Reproduce it from the same
Bible run and local Rahlfs stream after applying the environment
settings above.

```powershell
python -I pipeline/build_agency_overlay.py --workers 2
& $tl overlay overlays/chapter5_agency_hardening_and_grace.json --out out/overlay/ch5 --workers 2
python -I pipeline/check_overlay.py --catalog overlays/chapter5_agency_hardening_and_grace.json --out out/overlay/ch5 --workers 2
python -I pipeline/allusion_score.py --query overlays/dianoigo_query.json --out out/dianoigo.json --workers 2
python -I pipeline/test_agency.py --workers 2
```

[Consumer verification](../../../formal/ddf-lean/TEXTLOGIC.md) includes the
Lean shard build, live book replay and all six kernel outputs.

## Connecting to DDF

The TSV preserves the 26 forward compiler entries and adds eight Chapter 4
passages. After a fresh local corpus run and comparison, run the following
from this directory. Stop if any command fails. If no earlier corpus exists,
`python -I pipeline/rule_report.py --out out --stamp` supplies the reading hash.

    python -I pipeline\run_passages.py --list pipeline\ddf_passages.tsv --corpus corpus --exe lean\.lake\build\bin\textlogic.exe --out out\reason\ddf --workers 2
    .venv\Scripts\python.exe -I pipeline\check_smt.py (Get-ChildItem out\reason\ddf -Directory | ForEach-Object { $_.FullName }) --workers 2
    python -I pipeline\export_ddf_bridge.py --workers 2
    Push-Location lean
    & ..\pipeline\lake-capped.ps1 env -j 2 lean ..\out\reason\ddf\DDFTextLogicCertificates.lean
    Pop-Location

The [output contract](spec/OUTPUT.md) describes the manifest and theorem
names. `out/reason/ddf/ddf_bridge_manifest.json` associates each source ID
with its readings, choices, hashes, proof names and Z3 checks. The adjacent
`DDFTextLogicCertificates.lean` has one import, `TextLogic.Reason.Prop`.
The exporter checks a staged module with Lean before publishing the pair.
A consumer should verify the manifest digest of the module and make the
module and the local TextLogic package available on its Lean import path.
The consumer can then import `DDFTextLogicCertificates` and use, for
example, `TextLogic.DDFCertificates.P23.forced_1_meaning`. That theorem
requires premises on indexed atoms. A separate interpretation in systems
theology must justify the correspondence to a DDF proposition.

After the overlay run above, `python -I pipeline/export_ddf_bridge.py --overlay`
also verifies the Chapter 4 export and records a reference to its own
manifest and certificate module. The passage module still imports only
`TextLogic.Reason.Prop`. The overlay module imports `TextLogic.Overlay`
and `TextLogic.Reason.Prop`. Both build without Mathlib or DDF.

The exporter also packs a concrete valuation for each entire grounded
premise set. The theorem `TextLogic.DDFCertificates.P32.has_model`
covers all 5,473 premises for Luke 24:13-35. The 34 such theorems and
four pairs of entailment theorems give 42 passage declarations in total.
The separate [DDF integration](../../../formal/ddf-lean/TEXTLOGIC.md)
replays these groundings against the local corpus. Standalone verification
writes only under ignored `out/` and requires no consumer project.

## Data and licences

- **MACULA Greek** (SBLGNT lowfat trees, commit `8423afe4`) and **MACULA
  Hebrew** (WLC lowfat trees, commit `47db250b`), Clear Bible, CC BY 4.0.
  https://github.com/Clear-Bible/macula-greek and
  https://github.com/Clear-Bible/macula-hebrew
- MACULA Quotation and Speaker Data, © 2023 by Clear Bible, Inc, available at
  https://github.com/Clear-Bible/speaker-quotations/ (commit `b09e308a`, CC BY 4.0).
- **unfoldingWord Translation Notes** (figures of speech), as shipped in the
  MACULA repositories under `sources/door43`, CC BY-SA 4.0. Six kinds of
  note are used for scoring only and are never shown to the rules or the
  reasoning (rhetorical question, past for future, hypothetical, double
  negative, imperative, quotation inside a quotation). Eleven other kinds
  are attached to the rows as marks (`pipeline/attach_figures.py`). Only the
  kind of a note and the place of its words are used; no note text is
  copied.
- **Word meanings.** The treebanks carry codes from the dictionaries of the
  United Bible Societies (Louw and Nida numbers and domains for Greek, the
  Semantic Dictionary of Biblical Hebrew for Hebrew), which the MACULA
  licence files list as used with permission. `--with-ubs-senses` copies the
  codes into the ignored local row files for internal suggestion ranking.
  The JSON sentence writer leaves the sense list empty. Keep the row data
  out of distributed artifacts.
- **Septuagint**, Rahlfs 1935 with CCAT morphology, as Text-Fabric files
  (converted by Adrian Negrea and Oliver Glanz; source
  https://github.com/eliranwong/LXX-Rahlfs-1935). It was already in the cache
  before this project; see the licence file beside it and the CCAT terms.
  Used for scoring only.
- **Z3** 5.5.0 (MIT licence), from PyPI.

None of this data is copied into the repository. It stays in the git-ignored
`.treebank_cache`, and `corpus/` and `out/` are regenerated from it.
