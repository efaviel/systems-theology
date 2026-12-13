# Scripture to Lean verification report

The 34-passage bridge is ready for review and import. Its proofs establish
entailments of the displayed propositional premises. The principal remaining
work for integration is to justify which readings, speakers and bridges
a DDF premise may rely on. In particular, two Ezekiel results change under
other licensed readings. None of the eight Chapter 4 passages supplied an
additional forced proposition.

## Architecture and changes

Fable's original separation of source rows, interpretation, grounding,
search and propositional verification is worth keeping. Stable word IDs
support repeatable choices. The small verified calculus makes a useful
independent check on a fast search. The separate first-order translation
catches some errors in grounding. Both routes depend on the same upstream
reading. Agreement between them cannot correct a missing quotation,
a missing predicate or an incorrect semantic role.

The audit covered the Lean library, executable, input and evaluation
scripts, rules, formats, and passage runner. The changes follow the data
through those layers.

1. **Input and speakers.** Reject missing headers, invalid row kinds and
   empty inputs. Both CLI modes accept ranges. Clear levels on bound
   endings follow the same orthographic stem. A continued utterance carries
   the available chain of reporting events and holders. A compatible named
   speaker lets that chain continue across sentence boundaries. The text
   report shows the enclosing accounts and JSON retains the path plus the
   inner form. Genesis 2:17 already had a divine account in the old
   grounding, which the report obscured. Genesis 3:3 had a real level error.
2. **Interpretation.** Separate a grant, prohibition, exception and
   conditional consequence. Recover negated infinitives, coordinated
   purposes and nominalized actions, construct participle objects,
   predicates expressed by adverbs and standalone verb clauses. Preserve
   repeated complementizers as parallel content. Offer choices for focused
   questions, quantifier scope, time, force, control and comparison.
   Keep unresolved fragments visible and keep embedded assumptions local.
3. **Binding and inference.** Check attitude holders, bind interrogatives,
   and order dependent quantifiers by the variables in their restrictions.
   Give bare universals the same reporting exclusions in finite grounding
   and first-order export. Use the passage context for account resolution
   even when testing a subset of premises. Count coordinated markers of
   the same inference once. Simplify constants before search, prioritize
   false assignments, and test the all-false residual only in decision
   mode. Candidate argument drops require a smaller argument list.
4. **Evidence.** Add syntax-only source fixtures and regression checks to
   the existing generated search tests. Check both the selected reading and
   the alternatives. Compare sentence identity, empty speech and unread
   speech. Bind the default reports to hashes, index all 34 passages, reject
   missing reports and indirect or unconfirmed solver verdicts in the
   bridge, and recheck the bundled Lean module before publication.

No verse identifier selects a new grammatical rule. The small examples
are regression inputs. The question reading is licensed by the supplied
Hebrew syntax. No manuscript variant was substituted in the source rows.
The local treebank cache was read only. The regression fixture format
whitelists grammatical and quotation data. Sense codes stay out of the
fixtures, manifest and certificate module.

## Corpus comparison

Baseline reading SHA-256 is `43425a654ce814b68bcc9e6b5e64a41af13513fa873de09fadeb9f8ab640eb71`.
Current reading SHA-256 is `0908d33cc182e670f95683ef9788657ee6714505b71e1750acbdc76ba2f8bd93`.

The comparison includes the repaired quotation projection. The hash covers
the eight reading modules. The manifest also binds individual corpus files
and the executable. It checks the requested verse coverage of each report.

| Measure | Greek before | Greek after | Hebrew before | Hebrew after |
| --- | ---: | ---: | ---: | ---: |
| Sentences | 8,010 | 8,010 | 23,213 | 23,213 |
| Words | 137,741 | 137,741 | 475,911 | 475,911 |
| Skipped words | 3,565 | 3,187 | 7,714 | 6,263 |
| Unread words in forms | 658 | 576 | 4,183 | 3,117 |
| Fully read sentences | 7,006 | 7,219 | 20,938 | 21,377 |
| Sentences with a free variable | 15 | 0 | 17 | 0 |
| Open choices | 4,184 | 4,237 | 28,877 | 32,082 |
| Word coverage | 97.4118% | 97.6862% | 98.3791% | 98.6840% |
| Full sentence rate | 87.4657% | 90.1248% | 90.1995% | 92.0906% |
| Audited words with no trace | 656 / 80,369 | 678 / 80,675 | 3,798 / 307,332 | 3,205 / 308,446 |
| Lexical retention | 99.1838% | 99.1596% | 98.7642% | 98.9609% |
| Empty speech | 3 | 0 | 22 | 0 |
| Wholly unread speech | 2 | 0 | 35 | 6 |

The previous README estimated 30 empty sayings. A recursive count of
speech attitudes with literal true content in both main and background
forms found 25. Counting all attitude classes gave 34. Both counts are
now zero. A different count, speech whose entire content is an unread
node, fell from 37 to six. The remaining cases are Genesis 10:9 and 32:29,
Deuteronomy 31:10, Judges 10:11, Nehemiah 4:6 and Jeremiah 7:32.

Across 613,652 words, coverage rose from 98.1620% to 98.4600%.
Full readings rose from 27,944 to 28,596 of 31,223 sentences.
The comparison found 695 changed Greek forms and 973 changed Hebrew forms.
Greek gained 215 full readings and lost two. Hebrew gained 442 and lost
three. Romans 13:8 and 1 Corinthians 12:3 now show an unresolved exception
instead of asserting the unrestricted host. Deuteronomy 11:2 and Nehemiah
4:6 previously used true content. Psalm 115:1 now exposes a fragment for
which no predicate was recovered.

The retention audit counts eligible, unskipped tokens whose lemma is
absent from the rendered reading and declared lexical lists. It can miss
semantic losses or flag successful reference resolution. Greek losses rose
by 22. For example, the locative ἐκεῖ can become its referent in a
predicate, leaving no surface lemma. Hebrew losses fell by 593.
The combined lexical loss rate improved, but the Greek change deserves
review. Counts measure different things. A zero skip count can coexist
with a poor reading.

## Held-out translator comparisons

The one-in-five split, scorer and reference notes stayed fixed. Rates are
from the validation JSON at its recorded precision. The baseline is the
rate on unmarked verses. Unmarked verses can contain the construction.
The notes do not supply a complete negative class. The question and
command tests also recognize certain offered alternatives. The nested
test includes attitude depth. These measures do not assess exact speaker
identity, force, or compositional scope.

| Language | Test | Marked hits before | Marked hits after | Unmarked n | Baseline before | Baseline after |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| grc | read as a question | 98/109 (89.91%) | 99/109 (90.83%) | 1442 | 8.60% | 8.74% |
| grc | a rhetorical reading is offered | 80/109 (73.39%) | 80/109 (73.39%) | 1442 | 7.49% | 7.49% |
| grc | a future reading of a past or present form is offered | 0/29 (0.00%) | 0/29 (0.00%) | 1522 | 4.20% | 4.20% |
| grc | the future reading is the one taken | 0/29 (0.00%) | 0/29 (0.00%) | 1522 | 0.00% | 0.00% |
| grc | read with a condition | 14/25 (56.00%) | 14/25 (56.00%) | 1526 | 11.73% | 11.99% |
| grc | two negatives are kept | 14/32 (43.75%) | 14/32 (43.75%) | 1519 | 10.34% | 10.47% |
| grc | read as a command or wish | 20/21 (95.24%) | 20/21 (95.24%) | 1530 | 20.92% | 21.11% |
| grc | a saying inside a saying | 32/39 (82.05%) | 34/39 (87.18%) | 1512 | 16.80% | 17.72% |
| hbo | read as a question | 203/243 (83.54%) | 203/243 (83.54%) | 4495 | 8.28% | 8.39% |
| hbo | a rhetorical reading is offered | 170/243 (69.96%) | 170/243 (69.96%) | 4495 | 6.99% | 6.99% |
| hbo | a future reading of a past or present form is offered | 4/6 (66.67%) | 4/6 (66.67%) | 4732 | 41.76% | 41.86% |
| hbo | the future reading is the one taken | 2/6 (33.33%) | 2/6 (33.33%) | 4732 | 6.66% | 6.66% |
| hbo | read with a condition | 6/14 (42.86%) | 6/14 (42.86%) | 4724 | 5.78% | 6.01% |
| hbo | two negatives are kept | 12/28 (42.86%) | 12/28 (42.86%) | 4710 | 10.96% | 11.21% |
| hbo | read as a command or wish | 4/6 (66.67%) | 4/6 (66.67%) | 4732 | 36.69% | 36.69% |
| hbo | a saying inside a saying | 13/13 (100.00%) | 13/13 (100.00%) | 4725 | 17.78% | 17.84% |

A trial extended Greek future alternatives to prospective wording across
a sentence. On development data it found 2 of 130 marked cases and raised
the unmarked rate from 4.83% to 6.39%. On the held-out split the trial
moved 0/29 to 1/29 and 4.20% to 6.04%. The broad trigger was removed.
Both trial and final aggregates were inspected. Treat these as regression
comparisons on a reused split. No rule was fitted to an individual
validation verse. Double negatives remain difficult. A negative pronoun
and simple negator can express concord. Emphasis can strengthen a single
denial.

### Septuagint future agreement

Counts show agreements out of alignable verbs. The final two columns
show the textbook baseline. Denominators change with recoverable verbs.

| Form | Before | After | Default before | Default after |
| --- | ---: | ---: | ---: | ---: |
| qatal | 1953/2047 (95.41%) | 1960/2054 (95.42%) | 95.51% | 95.52% |
| wayyiqtol | 1738/1767 (98.36%) | 1738/1767 (98.36%) | 98.75% | 98.75% |
| yiqtol | 1113/1393 (79.90%) | 1115/1395 (79.93%) | 79.97% | 80.00% |
| weqatal | 591/634 (93.22%) | 591/634 (93.22%) | 93.22% | 93.22% |

Both runs found the same 92 held-out qatal forms rendered as future.
Both selected future for 38, offered it for 39 more and missed 15.

## Passage and prover results

The 26 baseline entries had 58 statements kept apart, 15 marked steps
and four findings. The current list includes the original 26 and eight
additional passages. Each row below has a checked model. The counts
include overlapping passage occurrences. Accounts exclude the narrator.
Steps count distinct argumentative relations, including the one marked
by two particles. None was entailed by its tested context. The 67 direct
Z3 5.5.0 agreements cover 34 consistency checks, 29 steps and four
forced conclusions. Each of the four kernel results has both a decision
theorem and a theorem for all valuations, giving eight declarations.

| No. | Passage | Sentences | Accounts | Choices | Skipped words | Kept apart | Steps | Forced | Kernel | Z3 |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | GEN 1:1-3 | 3 | 1 | 2 | 0 | 0 | 0 | 0 | 0 | 1/1 |
| 2 | GEN 1:26-28 | 3 | 3 | 1 | 0 | 0 | 0 | 0 | 0 | 1/1 |
| 3 | GEN 9:5-6 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 1/1 |
| 4 | GEN 9:20-27 | 8 | 3 | 2 | 0 | 0 | 0 | 0 | 0 | 1/1 |
| 5 | EXO 3:14 | 1 | 3 | 5 | 1 | 0 | 0 | 0 | 0 | 1/1 |
| 6 | EXO 23:1-9 | 9 | 6 | 31 | 0 | 6 | 0 | 0 | 0 | 1/1 |
| 7 | LEV 25:35-46 | 12 | 3 | 33 | 0 | 0 | 1 | 0 | 0 | 2/2 |
| 8 | DEU 23:16-17 | 2 | 2 | 7 | 0 | 0 | 0 | 0 | 0 | 1/1 |
| 9 | DEU 32:8-9 | 2 | 0 | 3 | 0 | 0 | 1 | 0 | 0 | 2/2 |
| 10 | JOB 4:7-9 | 3 | 3 | 5 | 1 | 0 | 0 | 0 | 0 | 1/1 |
| 11 | JOB 42:7-17 | 11 | 3 | 31 | 3 | 0 | 0 | 0 | 0 | 1/1 |
| 12 | ECC 9:11-12 | 2 | 1 | 3 | 17 | 0 | 0 | 0 | 0 | 1/1 |
| 13 | PSA 137:1-9 | 9 | 30 | 13 | 1 | 0 | 1 | 0 | 0 | 2/2 |
| 14 | EZK 34:1-16 | 16 | 13 | 49 | 13 | 0 | 1 | 2 | 2 | 4/4 |
| 15 | DAN 12:2-3 | 2 | 1 | 3 | 0 | 0 | 0 | 0 | 0 | 1/1 |
| 16 | MIC 6:8 | 1 | 1 | 4 | 0 | 0 | 0 | 0 | 0 | 1/1 |
| 17 | MAT 10:28 | 2 | 2 | 2 | 0 | 1 | 0 | 0 | 0 | 1/1 |
| 18 | MAT 22:34-40 | 6 | 3 | 4 | 3 | 0 | 0 | 0 | 0 | 1/1 |
| 19 | MAT 25:41-46 | 5 | 8 | 4 | 13 | 0 | 1 | 0 | 0 | 2/2 |
| 20 | JHN 1:1-18 | 17 | 2 | 7 | 13 | 11 | 0 | 0 | 0 | 1/1 |
| 21 | JHN 9:1-7 | 8 | 6 | 1 | 4 | 4 | 1 | 0 | 0 | 2/2 |
| 22 | ROM 5:18-19 | 2 | 0 | 0 | 0 | 0 | 2 | 0 | 0 | 3/3 |
| 23 | 1CO 15:12-28 | 18 | 5 | 7 | 6 | 10 | 6 | 2 | 2 | 9/9 |
| 24 | COL 1:15-20 | 3 | 5 | 1 | 3 | 22 | 0 | 0 | 0 | 1/1 |
| 25 | 1TI 1:8-11 | 1 | 22 | 0 | 18 | 0 | 0 | 0 | 0 | 1/1 |
| 26 | REV 20:10-15 | 9 | 30 | 15 | 0 | 4 | 0 | 0 | 0 | 1/1 |
| 27 | GEN 2:9-17 | 9 | 3 | 19 | 0 | 0 | 0 | 0 | 0 | 1/1 |
| 28 | GEN 3:1-24 | 24 | 13 | 34 | 0 | 0 | 1 | 0 | 0 | 2/2 |
| 29 | 1KI 3:5-14 | 10 | 6 | 8 | 0 | 0 | 0 | 0 | 0 | 1/1 |
| 30 | MAT 4:1-11 | 11 | 11 | 11 | 0 | 3 | 2 | 0 | 0 | 3/3 |
| 31 | LUK 4:1-13 | 12 | 8 | 6 | 0 | 0 | 2 | 0 | 0 | 3/3 |
| 32 | LUK 24:13-35 | 23 | 12 | 15 | 0 | 9 | 0 | 0 | 0 | 1/1 |
| 33 | ROM 5:10-21 | 13 | 1 | 6 | 0 | 17 | 5 | 0 | 0 | 6/6 |
| 34 | ROM 7:7-13 | 13 | 3 | 3 | 0 | 20 | 5 | 0 | 0 | 6/6 |
|  | Total | 272 |  | 336 | 96 | 107 | 29 | 4 | 4 | 67/67 |

### Certified findings and sensitivity

Each short name below is relative to `TextLogic.DDFCertificates`. The
alternative checks vary one choice at a time in supporting sentences.
The Ezekiel formulas are account-specific and sensitive to the reading.
The repeated participant in the second one merits explicit source review.
Both Corinthian results use argument reduction. Their supporting sentences
had no alternate choices to test.

- `P14.forced_1` establishes `NOT חָזַק[past](A0=רָעָה/יִשְׂרָאֵל, A1=חָלָה)  in say:דָּבָר/יהוה > say:בֵּן/אָדָם` from `S4 EZK 34:4.12`, `S4 EZK 34:4 +1`.
  Of 12 alternatives, these break the entailment under the selected premises. `scope@260340040041=negated_universal`, `time@260340040041=future`, `describe@260340040062=whoever`.
- `P14.forced_2` establishes `NOT רָעָה[fut](A0=אֲדֹנָי/בֵּן/אָדָם, A1=אֲדֹנָי/בֵּן/אָדָם, adv=עוֹד)  in say:דָּבָר/יהוה > say:בֵּן/אָדָם > say:אֲדֹנָי/בֵּן/אָדָם` from `S10 EZK 34:10.2`, `S10 EZK 34:10.11`.
  Of 4 alternatives, these break the entailment under the selected premises. `scope@260340100161=negated_universal`, `describe@260340100182=individual`, `time@260340100161=timeless`.
- `P23.forced_1` establishes `εἰμί[pres](A0=ἀνάστασις/νεκρός)` from `S2 1CO 15:13`, `S8 1CO 15:20`, `B-ARG-DROP`.
- `P23.forced_2` establishes `ἐγείρω[pres](A1=νεκρός)` from `S4 1CO 15:16`, `S8 1CO 15:20`, `B-ARG-DROP`.

## Chapter 4 findings

All 115 sentence forms matched between the separate `read` and `reason`
outputs. These eight passages cover 2,196 source words with no skipped
tokens, 102 open choices, 49 statements kept apart, and 23 direct Z3
agreements. Each has a checked model. None of the 15 marked argumentative
steps followed from the passage premises alone. The results below describe
selected readings, not additional theorems.

1. **Genesis 2:9-17.** The growth statement includes the life tree and
   the knowledge tree. Both עָבַד and שָׁמַר in 2:15 take Adam as agent
   and the garden of Eden as object under the same purpose. The grant
   selects `force@010020160111=permission`, with command and statement
   available. The restriction is garden tree and inequality to the
   knowledge tree. The prohibition selects `force@010020170061=command`.
   The reason for that boundary contains the whole conditional
   `WHENEVER(eat, die)`. Both clauses stay with `say:יהוה`. Neither the
   default nor the two-statement reading with wildcard trust derives
   nonmembership, actual eating or an unconditional death from the warning.
2. **Genesis 3:1-24.** The serpent asks whether God said the embedded
   prohibition. `question@010030010161` offers question or assertion.
   `scope@010030010191` offers universal negation or negated universal,
   in that order. The default denies eating for every tree. The other
   denies that eating applies to every tree. The woman's account in 3:3
   contains `say:אִשָּׁה > say:אֱלֹהִים > must` for eating and touching.
   The serpent's 3:5 claim has a day condition, opening eyes and knowing
   good and evil. Six skipped tokens became zero. In 3:6 the observer
   supplies the agent of שָׂכַל by default. The source subject remains
   selectable. In 3:7 the narrator describes opened eyes and recognition
   of nakedness. In 3:13 the woman attributes deception to the serpent.
   In 3:21 God makes garments and clothes the pair. In 3:22 the infinitive
   specifies the respect of the likeness, with purpose available. The
   final purpose in 3:24 guards the way to the tree of life.
3. **1 Kings 3:5-14.** Solomon's account retains going out and coming
   in under negated knowledge in 3:7. In 3:9 the heart is the subject of
   hearing in the background. Judging the people and discerning between
   good and evil appear as purposes. The giving verb defaults to a future
   statement, so the pragmatic request still needs interpretation.
   In 3:12 God's reply describes a wise and discerning heart.
4. **Matthew 4:1-11.** The temple scene precedes the kingdoms. The reply
   in 4:7 retains the written prohibition under Jesus' speech. In 4:10
   the rebuke and the citation are separate sentences. The citation
   gives worship and exclusive service command force.
5. **Luke 4:1-13.** The kingdoms precede the temple. In 4:2 the negative
   expression denies eating and the following hunger survives. In 4:8
   worship and exclusive service are commands. In 4:10-11 the devil's
   appeal to the written text contains both the charge to the angels
   and bearing up on hands. The second ὅτι adds coordinated content.
   In 4:12 Jesus cites `MUST(NOT ἐκπειράζω)`. The departure is narrated
   in 4:13. Unexpressed second-person participants can still appear as
   `_` and an unexpressed reporting holder as `say:_`.
6. **Luke 24:13-35.** Both conversation verbs survive in 24:15.
   In 24:31 the first sentence reads διανοίγω with eyes as patient
   and ἐπιγινώσκω with the two as agents and Jesus as object. A second
   sentence describes his disappearance. A connection with Genesis 3
   would require a separately justified comparison.
7. **Romans 5:10-21.** Reconciliation through death forms the antecedent
   of future salvation in life in 5:10. The two verbless sides in 5:18
   formerly left 10 and eight words unread. All 22 now participate in a
   comparison with two restricted human universals. One trespass leads
   toward condemnation and one righteous act toward justification of life.
   Each side uses an untensed copula. The combined ἄρα οὖν marks one
   inference. Verse 19 compares past disobedience and future righteous
   standing through obedience. These results do not settle the extensions
   of the two human domains or establish universal salvation.
8. **Romans 7:7-13.** The question whether the law is sin and its optative
   rejection remain distinct. The exception makes knowledge of sin
   conditional on the law as means. The cited law says
   `MUST(NOT ἐπιθυμέω)`. Sin is the agent of deception through the
   commandment in 7:11. In 7:12 the law is holy and the commandment holy,
   just and good. Both purpose clauses in the final fragment are kept.

### Additional checks

The continuous Genesis 2:16 through 3:4 default report has 14 sentences,
no forced additions and two direct Z3 agreements. The separate two-verse
statement stress test also has direct agreement. In the longer optional
wildcard-trust run Z3 returned unknown on the premises at 90 seconds.
A second search kept every assertion and required each speech account to
equal its parent. Z3 found a model. The checker records this restricted
witness separately and only uses it to establish satisfiability. None of
the 67 default DDF queries used that fallback.

The bundled module passed both the exporter's staged kernel check and
`lake env lean ..\out\reason\ddf\DDFTextLogicCertificates.lean`. Separate
negative tests rejected an unchecked proof, a stale SMT digest and a
mismatched rule hash. Only indexed prover problems count. Superseded
files from earlier runs were archived outside the active passage
directories under `out/superseded/`.

The next integration step should bind each selected DDF premise to the
source ID, reading hash, speech account, relevant choices and required
bridges. The manifest makes these reviewable. The current work leaves
`formal/ddf-lean` untouched.
