# The rules

Every decision the interpreter makes carries a name. The name is written into
the `rules` list of the sentence, so a reading can always be traced to the
rules that produced it, and a rule can always be found in every sentence it
touched:

    python -I pipeline/rule_report.py --out out --rule R-KI-CONDITION --show 20

The rules live in `lean/TextLogic/Interp.lean` (clauses and phrases),
`lean/TextLogic/Read.lean` (what runs across sentences),
`lean/TextLogic/Context.lean` (settings) and `lean/TextLogic/Lexicon.lean`
(the closed word lists the rules consult). Search the source for the quoted
name to find a rule's code and the example it was written for.

The two numbers after a name are the Greek and the Hebrew sentences in which
the rule fired, in the run recorded in `out/validation.json`
(rules hash `def7e881...`).

Where the grammar licenses more than one reading, the rule that is taken by
default is listed with the alternatives a reader can switch to. The default
is a default and nothing more: both readings are in the output.

## Clause core

| rule | Greek | Hebrew | what it reads |
| --- | ---: | ---: | --- |
| R-PREDICATIVE-CLAUSE | 55 | 39 | A clause identifying a copular subject supplies embedded content, including a time specified by an infinitive. |
| R-CITED-PARTICLES | 1 | 0 | Subject and predicate particles in a nominal clause are mentioned expressions. |
| R-COORDINATE-SCOPE | 9 | 4 | Restore contrasted domains, event phases, question objects and parallel negation across constituents. |
| R-PARALLEL-RELATIVES | 1 | 0 | Parallel universal descriptions retain separate restrictive clauses. |
| R-KI-ANTECEDENT | 0 | 1 | Dislocation and paired ki with an emphatic future can signal a conditional followed by an explanation. |
| R-NOMINAL-EXCEPT | 0 | 1 | Exclude the retained nominal from a negated existential range. |
| R-ELLIPTIC-INFINITIVE | 1 | 0 | Supply the second articular infinitive in a gapped predication. |
| R-NEGATED-MANNER | 1 | 0 | Negation with a manner adverb qualifies how an action occurs. |
| R-CONTRAST-PURPOSE | 1 | 0 | Contrasting object remnants under motion plus infinitive qualify the purpose. |
| R-PREDICATION | 7900 | 22749 | a verb with the participants its frame names |
| R-VERBLESS-CLAUSE | 121 | 119 | subject and predicate with no verb |
| R-VERBLESS-PRESENT | 746 | 8268 | present by default. R-VERBLESS-PAST is available for eligible narrative clauses |
| R-PREDICATE-DESCRIPTION | 62 | 370 | a predicate that is itself a description ("he is the one who ...") |
| R-VERB-COORD | 51 | 0 | two verbs joined by "and" or "or" that share their participants |
| R-VERB-SERIES | 234 | 0 | verb forms beside the main verb that add what they say in passing ("answering, he said") |
| R-PRESENTATIVE | 0 | 218 | "behold": presents what follows without adding content |
| R-EXCLAMATION | 27 | 183 | an outcry |
| R-VOCATIVE | 583 | 1376 | a call to someone, kept as `address(to=X)` |
| R-BARE-PHRASE | 41 | 161 | a phrase that stands alone, kept as `mention(of=X)` |
| R-HEADING | 15 | 45 | a sentence that is only a noun phrase (a title, the head of a list): read as "this is X" |
| R-PARTICLE-NO-CONTENT | 532 | 1193 | a particle that shapes the sentence and adds no content of its own |

## Time

A verb form gives a default time and, in some settings, licensed
alternatives. The setting comes from `Context.lean`: narrative, speech inside
narrative, oracle or vision, law, wisdom and poetry.

| rule | Greek | Hebrew | what it reads |
| --- | ---: | ---: | --- |
| R-GK-AORIST | 3721 | 0 | past. Alternatives: R-GK-AORIST-PROLEPTIC (future, in an oracle), R-GK-AORIST-GNOMIC (no particular time, in general statements) |
| R-GK-PRESENT | 3490 | 0 | present. Alternative: R-GK-PRESENT-FUTURISTIC (future, in an oracle) |
| R-GK-PRESENT-HISTORICAL | 291 | 0 | a present of a verb of saying in third-person narrative, read as past |
| R-GK-IMPERFECT | 1287 | 0 | past |
| R-GK-FUTURE | 1109 | 0 | future |
| R-GK-PERFECT | 547 | 0 | a present state from a past event |
| R-GK-PERFECT-STATIVE | 225 | 0 | perfects that are simply present ("I know") |
| R-GK-PLUPERFECT | 123 | 0 | past |
| R-HB-QATAL | 0 | 9136 | past. Alternatives: R-HB-QATAL-PROPHETIC (future, in an oracle), R-HB-QATAL-PERFORMATIVE (present, first person of a verb of saying or swearing) |
| R-HB-QATAL-STATIVE | 0 | 826 | perfects of state verbs, read as present |
| R-HB-AND-QATAL-SEQUENCE | 0 | 465 | a perfect with "and" written onto it, inside speech, that the treebank types as a plain perfect: read as future, with past as the alternative. Outside speech the default and the alternative swap |
| R-HB-WAYYIQTOL | 0 | 7980 | past. Alternative: R-HB-WAYYIQTOL-PROPHETIC (future, in an oracle) |
| R-HB-YIQTOL | 0 | 8656 | future. Alternatives: R-HB-YIQTOL-HABITUAL (past, in narrative), R-HB-YIQTOL-GENERAL (no particular time, in general statements) |
| R-HB-WEQATAL | 0 | 3378 | future. Alternative: R-HB-WEQATAL-HABITUAL (past, in narrative) |
| R-HB-PARTICIPLE | 0 | 3838 | present. Alternative: R-HB-PARTICIPLE-IMMINENT (future) |
| R-INFINITIVE-ABSOLUTE | 0 | 455 | an infinitive absolute beside its own verb presses the verb and adds no content |
| R-TIME-NONE | 5180 | 7280 | forms that give no time of their own (infinitives, most participles, commands) |

## Commands, wishes and what must be

| rule | Greek | Hebrew | what it reads |
| --- | ---: | ---: | --- |
| R-IMPERATIVE | 1201 | 2670 | an imperative: `MUST(...)` |
| R-PROHIBITION | 61 | 424 | a negative command: `MUST(NOT ...)` |
| R-HORTATORY | 82 | 0 | "let us ..." |
| R-VOLITIVE | 0 | 911 | jussive and cohortative: `WISH(...)`. A negated second person is R-PROHIBITION |
| R-OPTATIVE-WISH | 54 | 0 | a wish in the optative |
| R-FUTURE-COMMAND | 5 | 799 | "you shall ...": a second-person future in a law setting or directive series, read as a command. The plain future is the alternative |
| R-CASE-RULING | 0 | 176 | in a case of law, what is to be done ("the ox shall be stoned") |
| R-COMMAND-CHAIN | 0 | 624 | forms that carry on a command after an imperative, in any book |
| R-ELIDED-COMMAND | 25 | 85 | a clause with its verb left out, after a command, is a command too |
| R-MODAL-VERB | 221 | 19 | "can", "must", "it is permitted" with an infinitive |
| R-SUBJ-MAIN | 304 | 0 | a subjunctive in a main clause with no force of its own: kept as it stands |
| R-SUBJ-EMPHATIC-DENIAL | 58 | 0 | the double negative with a subjunctive: "will certainly not" |

## Negation, "only" and "except"

| rule | Greek | Hebrew | what it reads |
| --- | ---: | ---: | --- |
| R-CONTRAST-LIMBS | 40 | 0 | Split coordinated contrasts at the adversative. Apply each negative to its own limb. |
| R-ADDITIVE-FOCUS | 24 | 0 | A negative before restrictive μόνον in a correlative limits focus. Both coordinated alternatives stand. |
| R-CORRECTIVE-SUBJECT | 1 | 0 | In a postposed subject correction, distinguish positive performance from the correction of attribution. |
| R-ELLIPTIC-PROHIBITION | 1 | 0 | A verbless μή prohibition preserves its argument and preposition with an unnamed predicate under MUST and NOT. |
| R-PARTICIPIAL-PREDICATE | 0 | 45 | Recover the participial complement of a Hebrew predicate slot while keeping the polarity and dependents. |
| R-ALTERNATIVE-OBJECTS | 0 | 1 | Two conditional markers can introduce alternative objects. Preserve both choices and their modifiers under WHETHER. |
| R-NEG | 1572 | 4987 | a negative over its clause. In front of a command it gives `MUST(NOT ...)`, never `NOT MUST(...)` |
| R-NEG-COMPOUND | 179 | 0 | a compound negative ("no one", "never", "nor") denies its clause; with a simple negative beside it the two make one denial |
| R-NEG-EMPHATIC | 87 | 4 | two different negatives on one verb: one pressed denial, not a denial of a denial |
| R-NEG-PARTICLE | 399 | 104 | a negative word in a question that is not worded to expect an answer: the question is about the negative statement |
| R-NEG-OVER-ALL | 8 | 7 | "not all ...": the denial is over the whole statement |
| R-NEG-OVER-COMPARISON | 18 | 18 | "not even Solomon was clothed like one of these": the likeness is denied, the thing compared with stays granted |
| R-NEG-ALONE | 0 | 1 | "No, my lord: hear me": a negative that answers and does not belong to the command after it |
| R-IF-NOT | 0 | 2 | "and if not, tell me" |
| R-ONLY | 7 | 0 | "only" |
| R-EXCEPTIVE | 19 | 0 | "no one ... except X" |
| R-EXCEPTIVE-UNRESTRICTED | 9 | 0 | "except" where the general statement has no restriction of its own |

## Quantity, description and naming

| rule | Greek | Hebrew | what it reads |
| --- | ---: | ---: | --- |
| R-QUANT-ALL | 1931 | 3955 | "every", "all", "whoever" |
| R-QUANT-SOME | 423 | 0 | "some", "a certain" |
| R-QUANT-NONE | 285 | 0 | "no one", "nothing" |
| R-QUANT-DOMAIN | 100 | 14 | "some among you", "which of the two": the group the quantity is drawn from |
| R-QUANT-OVER-COORD | 45 | 76 | "every city or house": anything that is one of them |
| R-QUANT-SCOPE-COORD | 89 | 105 | one quantity word over several joined clauses |
| R-RELATIVE-COORDINATION | 1 | 0 | Retain both predicates, their arguments and the shared subject under a relative pronoun. |
| R-RELATIVE-CLAUSE | 945 | 4030 | a relative clause as part of a description |
| R-DESCRIBED-GAP | 154 | 2418 | the place inside a describing clause that the described thing fills |
| R-DESCRIBED-PRESUPPOSED | 197 | 461 | what a definite description takes for granted goes to the background. The alternative (kind `describe`) asserts it |
| R-ATTRIBUTIVE | 524 | 1430 | an adjective or participle that says what kind of thing is meant |
| R-NOUN-PROPERTY | 639 | 2266 | a noun as what a quantity ranges over ("every man") |
| R-PARTICIPLE-NOUN | 2 | 1872 | a participle used as a noun ("the one who ...") |
| R-APPOSITION | 798 | 5046 | two phrases for one thing: an identity said in passing |
| R-APPOSITION-PHRASE | 2 | 0 | apposition to a whole phrase |
| R-APPOSITION-PROPERTY | 35 | 42 | apposition that restricts a quantity |
| R-ARTICLE-PHRASE | 291 | 1 | an article that turns a phrase into a description ("the things of Caesar") |
| R-FOCUS-ADVERB | 739 | 261 | "also", "even" |
| R-COORD-OR | 71 | 47 | "or" between phrases |
| R-CORRELATIVE | 20 | 0 | paired connectives ("both ... and", "neither ... nor") |

## Clauses that hang on other clauses

| rule | Greek | Hebrew | what it reads |
| --- | ---: | ---: | --- |
| R-COND | 709 | 508 | "if": open, general or contrary to fact by its connective and moods |
| R-COND-NO-CONSEQUENCE | 20 | 231 | a condition whose consequence is not in the sentence |
| R-KI-CONDITION | 0 | 123 | Hebrew כִּי opening a case ("when a man ..."). Alternative: R-KI-REASON |
| R-CASE-OPEN | 0 | 4 | a sentence that only states a case; what holds in the case comes in a later sentence |
| R-COND-ACROSS-SENTENCES | 0 | 4 | the sentence after an open case, read as what holds in it. Alternatives (kind `link`): `continues`, `apart` |
| R-CASE-CONTINUES | 0 | 1 | the sentence after an open case that goes on stating the case |
| R-CASE-TRAILING | 0 | 1 | a case stated at the end of a paragraph, with nothing after it |
| R-CAUSE | 795 | 2553 | "because", "for" inside a sentence |
| R-PURPOSE | 579 | 2930 | "in order that", "to" |
| R-PURPOSE-NEGATIVE | 18 | 122 | "lest" |
| R-RESULT | 57 | 89 | "so that" of result |
| R-TEMPORAL | 230 | 1064 | "when", "before", "after", "until" |
| R-COMPARISON | 433 | 449 | "as", "like" |
| R-CIRCUMSTANCE | 2174 | 125 | a clause that gives the circumstances of the main one, said in passing |
| R-PARTICIPLE-CIRCUMSTANCE | 682 | 0 | the same for a Greek participle with its own participants |
| R-DEPENDENT-CHAIN | 0 | 20 | Hebrew forms that carry on a purpose or "lest" clause |
| R-TURN | 0 | 66 | "and now": the speaker turns from what was said, so the clause does not hang on the one before |
| R-SUBORDINATOR-UNCLASSIFIED | 62 | 619 | a connective the word lists do not classify: the clause is kept and marked |

## Saying, knowing, asking, swearing

| rule | Greek | Hebrew | what it reads |
| --- | ---: | ---: | --- |
| R-CONTENT-CLAUSE | 3236 | 1156 | what someone says, knows, thinks or wants, kept as theirs |
| R-DIRECT-SPEECH | 1571 | 249 | quoted words as the content of the saying |
| R-QUOTATIVE | 0 | 786 | Hebrew לֵאמֹר: opens a quotation and adds no content |
| R-SPEECH-SEQUENCE | 0 | 3683 | sentences that carry on a quotation opened earlier |
| R-QUOTE-BY-DATA | 0 | 3447 | where such a quotation ends, taken from the Clear quotation data |
| R-QUOTE-BY-WORDING | 0 | 399 | the same, from the wording, where the data has nothing |
| R-SAID-BY-DATA | 59 | 0 | a clause the data puts deeper than its verb of saying is what is said, even where the tree hangs it on the verb as a circumstance |
| R-SAID-FRAGMENT | 42 | 21 | a bare phrase that is all someone says ("They said: Caesar's") |
| R-INDIRECT-QUESTION | 17 | 6 | "he asked whether ..." |
| R-QUESTION | 321 | 347 | a yes or no question: commits to nothing |
| R-QUESTION-WH | 739 | 1194 | "who", "what", "why". Alternative: R-QUESTION-RHETORICAL-NONE ("no one", "nothing") |
| R-QUESTION-EXPECTS-YES | 105 | 270 | a question worded to expect "yes": read as the statement. The open question is the alternative |
| R-QUESTION-EXPECTS-NO | 34 | 0 | the same for "no" |
| R-OATH-IF | 2 | 1 | "I swear: if they enter ..." is a sworn denial |
| R-OATH-SOLEMN-IF | 1 | 0 | the same after a solemn formula |

## Words left out and words set in front

| rule | Greek | Hebrew | what it reads |
| --- | ---: | ---: | --- |
| R-ELIDED | 417 | 1398 | a clause whose verb is left out takes it from the clause it leans on |
| R-ELIDED-FROM-SENTENCE-BEFORE | 60 | 545 | the same across a sentence break |
| R-ELIDED-NO-HOST | 104 | 322 | nothing to take it from: kept and marked, not guessed |
| R-DISLOCATION | 173 | 894 | a phrase set in front and taken up again by a pronoun |
| R-TOPIC-UNRESUMED | 8 | 173 | a phrase set in front and not taken up again |

## Scope across clauses and sentences

Clear levels begin at one for narration. A bound ending on the same
orthographic word inherits its stem's quotation data. The reader disregards
such endings when computing minimum depth. A reporting clause may open a
sequence or govern a content object. On a deeper following sentence the
reader carries the rightmost chain of speech events, in order. It closes
levels on return or an incompatible known speaker. A missing level remains
explicit. Where levels are absent, the wording rules use narrative
resumption, quotation cues and changes in the persons mentioned. Nested
assumptions remain inside their account.

Second-person future morphology alone leaves a statement reading open.
A governing command, law as speaker, a quoted legal series or a passive
perfect citation supplies directive evidence for a prohibition. Emphatic
denial stays distinct. In a quoted series a neighboring imperative or an
exclusive citation can also support positive commands. A demonstrative
agreeing with ἐντολή may explicitly identify an earlier utterance through
its referent. The command and statement choices remain inspectable.

In Hebrew, a positive second-person yiqtol with a universal partitive may
offer permission when a cognate infinitive absolute reinforces it or a
matching prohibition follows. A directive context or contrast selects
permission. The infinitive absolute alone supplies emphasis. The contrast
requires fronted waw plus min, negation, a matching noun, verb, person,
number and agent, compatible quotation level and speaker. The named
exception restricts the universal even under a statement reading.
In Greek the remnant's grammatical role selects the argument to exclude.
A route expressed by a preposition can instead be necessary for the action.

For a bare universal the grounder and first-order exporter exclude
event pointers and names appearing solely in the reporting apparatus.
A speaker who also participates in the content remains eligible. A
restricted universal keeps its stated domain. Explicit inequality guards
avoid treating distinct names as inherently unequal. A permission stays a
single modal proposition. An obligation opens a separate account.

Binders are ordered so dependencies in restrictions fall within scope.
Question words and reported holders participate in scope checks. An
unresolved fragment stays visible as unread. A self-contained spoken
noun phrase can be a mention. Coordinated verb clauses and infinitival
objects preserve their own arguments. A predicate adverb can supply the
complement of a copula. An article and an overt nominative head followed
by purpose clauses keep the head and each purpose.

### Additional reading rules

| rule | Greek | Hebrew | what it reads |
| --- | ---: | ---: | --- |
| R-ALL-OVER-NEG | 0 | 373 | Each member is denied the predicate. R-NEG-OVER-ALL instead denies universality. |
| R-CITED-PROHIBITION | 6 | 33 | A second-person directive under negation gives MUST of the denial. |
| R-NAMED-COMMAND | 2 | 0 | A demonstrative explicitly identifies the command in the next sentence. |
| R-PERMISSION | 0 | 1 | A universal partitive license gives MAY. Command and statement remain available. |
| R-PARTITIVE-EXCEPTION | 0 | 1 | Exclude the contrasting partitive's object from the universal restriction. |
| R-EXCEPTIVE-CONDITION | 14 | 0 | Recover a conditional from a negative elliptical dependent and its host. |
| R-EXCEPTIVE-QUESTION | 5 | 0 | Restrict the variable asked about. |
| R-EXCEPTIVE-ROUTE | 10 | 0 | A negated action with an excepted route implies the action requires that route. |
| R-EXCEPTIVE-UNRESOLVED | 2 | 0 | Withhold an unsafe unrestricted reading when the remnant cannot be scoped. |
| R-DAY-CONDITION | 0 | 26 | A day phrase containing an infinitive gives the antecedent of a prospective general conditional. |
| R-DAY-TIME | 0 | 38 | The same construction locates an event in narrated time. |
| R-QUESTION-FOCUS | 0 | 4 | Clause-initial אַף כִּי with a speech verb opens a polar question. R-FOCUS-ASSERTION allows assertion. |
| R-COORD-CONTENT | 11 | 21 | Repeated parallel complementizers in a coordinated object keep both contents together. |
| R-COORD-INFINITIVES | 0 | 205 | Parallel infinitives with the same introductory preposition share the outer link. |
| R-DESIRE-OBSERVER | 0 | 1 | Under perception, passive desirability can license the observer as agent of the infinitive. R-FRAME-CONTROL restores the source subject. |
| R-INFINITIVE-RESPECT | 0 | 11 | Following a copular comparison, a lamed infinitive can specify the respect in which the likeness holds. R-PURPOSE remains available. |
| R-PARTICIPLE-OBJECT | 0 | 35 | A predicative active construct participle with an explicit agent can take its nominal complement as object. |
| R-ELLIPTICAL-RESULT | 1 | 0 | Greek means and goal phrases with διά and εἰς retain quantified complements under an untensed copula. |

## Settings

A sentence's setting is recorded in its `setting` field (`F-BOOK`,
`F-ORACLE-BOOK` and others) and, where a setting is the reason a reading is
offered, in the `evidence` of the choice (`E-SETTING:...`). The settings and
the cues that open and close them (oracle formulas, vision reports, speech
inside narrative) are in `lean/TextLogic/Context.lean`.

## Bridges used in reasoning

These are not rules of reading. They are premises the reasoning step adds
under a label, and every conclusion that uses one lists it.

| bridge | what it assumes |
| --- | --- |
| B-ARG-DROP | a statement that names more participants entails the same statement with fewer ("raised from the dead" entails "raised") |
| B-SAME | what is said of one name holds of another name the passage identifies with it |
| B-TRUST | only when the caller asks: a speaker's account and the account that reports him agree |
| B-TIME | a statement in the perfect entails the same statement in the past, also with fewer participants; nothing runs the other way |

## Marks used in reasoning

A statement built on words that the translators' notes quote as a metaphor,
an extended metaphor, a personification, a hyperbole or irony carries one
mark, shown as `{not literal}`. A marked statement and an unmarked one are
never the same statement, and no bridge joins them; two marked statements
with the same words are the same statement. An identification with a marked
side is kept as a statement and gives no `B-SAME` bridge. The rule for
"built on" is in `lean/TextLogic/Reason/Ground.lean` (`figKindOf`). The
marks are no rule of reading: they change no logical form and no count in
this file.
