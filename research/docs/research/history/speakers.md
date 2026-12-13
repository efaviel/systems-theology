# Checking the words, speakers and inferences on the map

[Map](../../../explorer/history.html) · [The mountain voices](mountain.md) · [Word ledger](verses.json) · [Reading ledger](replay.json) · [Replay program](../../../tools/research/history_text.py)

A passage can be present in the local Greek or Hebrew corpus even when no primary research record cites it. An overlap with a primary source in turn does not guarantee a correct reading. We tested these stages separately.

## David’s questions at Keilah

In [1 Samuel 23:9–13](https://bible.usccb.org/bible/1samuel/23), David asks and the LORD answers. At [23:11](../text-to-logic/PASSAGES.md#word-090230110012) the Hebrew annotation assigns the two question verbs to God. It leaves the [first reply](../text-to-logic/PASSAGES.md#word-090230110181) without a speaker and assigns the [second reply](../text-to-logic/PASSAGES.md#word-090230120131) to David despite the intervening divine speech formula. For this study use the explicit speech introductions. The [reading and token IDs](../theology/divine-knowledge.md#the-warning-at-keilah) record the correction separately from the preserved annotation. Inferring a condition on remaining in the city is a further interpretive step.

## A shift in the Greek quotations

The [speaker projection](../text-to-logic/pipeline/attach_quotes.py) converts identifiers at the ends of a speech into positions. Among the unaligned Greek entries, two placeholders (`n` and `nNOCLEARID`) recurred. The old position table kept assigning positions to those repeated keys. Replacing a dictionary entry does not lengthen the dictionary. The resulting gaps could shift a quotation by up to two words.

The corrected projection skips unresolved IDs, rejects duplicate real IDs and checks that the position map is a bijection before projecting a span. [Regression cases](../text-to-logic/tools/test_speaker.py) place nested quotations across artificial gaps. This is an alignment fix. A label from the underlying annotation still needs source criticism.

Comparing the local pre-fix snapshot to the rebuilt corpus found **3,462 changed word-level speaker labels in 1,229 verses**. Of these, 2,127 switched between nonempty labels, 1,183 lost a label and 152 gained one. The word text and quotation depths stayed the same. These counts describe differences between versions. They do not count independently adjudicated errors.

* At all seven openings in the baptism and mountain comparison, the rebuilt speaker field now points to God. At Matthew 17:5 words 16 and 17 the old label pointed to Peter, at Mark 9:7 words 12 and 13 to Jesus, and at 2 Peter 1:17 words 18 and 19 to Moses. See the [Greek and narrative comparison](mountain.md). A theological interpretation still needs to distinguish the source named by the narrator, a quoted voice and a later identification.
* In [Mark 16](https://bible.usccb.org/bible/mark/16) the account at verses 6 and 7 now labels the young man rather than introducing two angels. In [Acts 19](https://bible.usccb.org/bible/acts/19) the label at verse 27 still points to Paul within Demetrius’s speech. A person discussed can be mistaken for the speaker. This case remains open for annotation review.

Among 910 production blocks, 23 reports changed. Account lists changed in 22. Premise arrays changed in Acts 15:1–29, 19:23–40, 22:1–29 and Mark 16:1–8. One of the 34 reference reports changed an account name. The 50 forced conclusions and four positive steps were unchanged, as were the registered conclusion verdicts. The local before-snapshot supplies the comparison. The current ledgers and synthetic tests can be replayed without it.

## New diagnostic readings

The ledger covers 497 distinct references in the 66-book corpus. The map also contains repeated references and two citations from Maccabees outside that corpus. There are 495 whole-window results. Ezra 7 and Mark 13:1–37 exceeded both the 100-second and 400-second per-window budgets here. Four and five shorter windows respectively cover their available verses. No cross-section inference was tested for those two chapters. In six citations the edition has no word rows at the requested number, specifically Mark 15:28, Luke 23:17, John 5:4 and Acts 8:37, 15:34 and 28:29. The word ledger marks those gaps explicitly.

There were **1,019 solver queries** in the selected results. Three passages exposed conflicts under the current grammar. The following are diagnoses to test against alternatives.

| Passage | Where to inspect the representation |
| :-- | :-- |
| [Joshua 24](https://bible.usccb.org/bible/joshua/24) | Compare the initial rejection in verse 21 with the positive commitment in verse 24. Test whether לֹא כִּי rejects the preceding proposal while affirming what follows. |
| [2 Kings 3](https://bible.usccb.org/bible/2kings/3) | Compare the king’s explanation in verse 10 and his reply at verse 13. Test the scope of אַל כִּי before treating the repeated explanation as negated. |
| [2 Corinthians 12:1–10](https://bible.usccb.org/bible/2corinthians/12) | Preserve the different objects of knowing. Knowing of a person and lacking knowledge of how the experience occurred are compatible. |

All six stronger solver answers arose under conflicting premises. They provide no positive support for the conclusions. Skipped counts refer to items inside sentences. A successful reading can still omit semantic material. The diagnostics are distinct from the registered TextLogic results.

## Reproduce

Prepare the local [TextLogic build and corpora](../text-to-logic/README.md). From the project root the following uses those tools, with generated work in the checkout. The independent shorter-window run includes Numbers 13–14 as a control. Whole readings take precedence if both succeed.

~~~powershell
python -B tools/research/history_text.py
Push-Location docs/research/text-to-logic
$tl = "lean\.lake\build\bin\textlogic.exe"
python -I -B pipeline/run_passages.py --list ../../../build/research/history-passages.tsv --corpus corpus --exe $tl --out out/reason/history --workers 2 --timeout 400 --resume
python -I -B pipeline/run_passages.py --list ../../../build/research/history-sections.tsv --corpus corpus --exe $tl --out out/reason/history-sections --workers 2 --timeout 90 --resume
.venv\Scripts\python.exe -I -B pipeline/check_smt.py out/reason/history out/reason/history-sections --workers 2 --timeout 100
Pop-Location
python -B tools/research/history_text.py --check --reports
~~~

A different budget or faster machine can change which scope finishes. Review such a difference before deliberately refreshing the tracked ledgers with `--reports`. Run the [library index](../../../tools/research/README.md) after changing the case set.
