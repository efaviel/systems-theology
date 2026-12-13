# Agency, freedom and the interpretation of biblical texts

The [TextLogic study](../README.md) compares the reading of a passage, the interpretation a reader adds and the consequences of a formal model. These three tests can give different answers.

* **Text.** Romans 9:16 leaves mercy positive. Romans 9:23 retains the purpose of making known. Galatians 5:13 preserves a prohibition without supplying its missing verb. Hebrew predicate and alternative constructions recover the targeted material in Deuteronomy 30:11 and Joshua 24:15.
* **Interpretation.** The contrast between willing and performing survives all six speaker and ending assignments. Only two license the stronger personal testimony reading defined in the catalog. The exact opening verb links Luke 24:45 and Acts 16:14. Deliberate literary design remains an interpretive choice.
* **Mathematics.** The binary model separates tracking from randomness, while intervention separates agents with identical public behavior. A single Rényi order transfers the vanishing tail under the stated density assumptions. Even zero divergence permits an unsettled event with positive probability at every finite time.
* **Limits.** Of 50 forced conclusions, 30 fail at least one tested alternative. The agency study retains 68 skipped token occurrences across 22 sentence rows. Clean proof checks establish the recorded implications at their stated premises.

[Corpus results](#bible-comparison) · [Comparative profiles](#comparative-overlay) · [Primary sources](#source-register-and-stage-1) · [Lean results](#mathematical-conclusions) · [Verification and hashes](#final-verification)

The reading experiment, patristic comparisons and mathematical results answer different questions. A positive reading is a claim about this analysis of a particular text. An interpretive route states what a reader contributes. A theorem specifies the consequences of its mathematical premises.

## Bible comparison

The baseline grammar was `7221f7737f9769a42c7a11e8e9c5aab4fba6304c30cd94fe242bb30bc287773e`. The refreshed grammar is `def7e881fffa97cdfa6c839d430c62e3616c0171d1da6098559d7557c055b8dc`. The [sentence ledger](CHAPTER5-DELTA.json) indexes the before and after trees, changed backgrounds, rule traces, lexical forms and recovered token IDs by stream and line. Its registry section lists every block with changed skips or forced results and every added block. It excludes dictionary data.

| Stream | Sentences | Main forms changed | Recovered IDs | Fully read | Skipped tokens | Lexically audited | Missing traces |
| :-- | :-- | :-- | :-- | :-- | :-- | :-- | :-- |
| grc | 8010 | 52 | 10 | 7,250 to 7,253 | 2,701 to 2,691 | 80,987 to 80,995 | 687 to 680 |
| hbo | 23213 | 46 | 68 | 21,411 to 21,449 | 6,024 to 5,956 | 308,646 to 308,704 | 3,205 to 3,205 |

98 main readings changed. 16 further rows changed only outside the main printed reading. The comparator checks all 31,223 rows for matching references and token counts, no newly skipped token and no free variable. A full reading can still have an uncertain interpretation or a missing lexical trace. Six Hebrew speeches retain unread content.

### What changed

1. Greek negative coordination separates the denied descriptions from the affirmative correction. At Romans 9:16 the two negative copulas have predicates willing and running. The positive copula has the mercy predicate. In 1 Corinthians 15:10 the assertion of labor survives the shift in attribution.
2. A focus restriction before an additive alternative does not negate the governing event. At Romans 9:22-24 making known remains the purpose. Both Jewish and gentile origins stay in view. The same analysis removes a spurious negative carried forward into Romans 8:23 and the denial of the vessels in 2 Timothy 2:20.
3. The eight Greek tokens in Galatians 5:13 yield a prohibition with an unspecified verb, an object and a prepositional phrase. The service command stays separate. No verb of giving or exploiting is supplied.
4. Hebrew predicate position recovers the Niphal participle נִפְלֵאת in Deuteronomy 30:11 under the first negative. The second negation still modifies distance. The two alternative objects of choosing at Joshua 24:15 retain their own relative descriptions under WHETHER. The 21 recovered tokens belong to the alternatives. The final finite declaration already had Joshua and his household as subjects of service to YHWH.

The wider audit separated the denied willing manner in Romans 8:20 from the positive subjection clause. The focus adjective in Philippians 2:27 agrees with a pronoun. God has mercy on Epaphroditus and Paul, and the negative stays in the purpose clause. Luke 24:32 has a late question mark. Its expected answer affirms burning hearts and the open question remains selectable. In 1 Corinthians 10:13 both relative predicates share God as subject, with the denial confined to permitting temptation beyond capacity. The ledger gives the actual output of each rule. These are linguistic constructions, with the reference labels confined to tests and study inputs.

### Reading examples in the changed windows

| Window | Before | After | Recovered IDs |
| :-- | :-- | :-- | :-- |
| LUK 24:32 | `SAY:λέγω[past](A0=δύο/ἐκ/λοιπός, πρός=δύο/ἐκ/λοιπός){((NOT καίω[past](A0=καρδία/δύο/ἐκ/λοιπός, ἐν=δύο/ἐκ/λοιπός) AND (TRUE AS διανοίγω[past](A0=Ἰησοῦς, A1=γραφή, A2=δύο/ἐκ/λοιπός))) AND λαλέω[past](A0=Ἰησοῦς, A2=δύο/ἐκ/λοιπός, ἐν=ὁδός))}` | `SAY:λέγω[past](A0=δύο/ἐκ/λοιπός, πρός=δύο/ἐκ/λοιπός){((καίω[past](A0=καρδία/δύο/ἐκ/λοιπός, ἐν=δύο/ἐκ/λοιπός) AND (TRUE AS διανοίγω[past](A0=Ἰησοῦς, A1=γραφή, A2=δύο/ἐκ/λοιπός))) AND λαλέω[past](A0=Ἰησοῦς, A2=δύο/ἐκ/λοιπός, ἐν=ὁδός))}` | 0 |
| ROM 8:3, ROM 8:4 | `(κατακρίνω[past](A0=θεός, A1=ἁμαρτία, ἐν=σάρξ) IN-ORDER-THAT πληρόω[-](A1=δικαίωμα/νόμος, ἐν=Παῦλος/+/ἀδελφός/Παῦλος/+/ὁ/ἐν/Χριστός))`<br>`πέμπω[-](A0=θεός, A1=υἱός/θεός, adv=ἐν/ὁμοίωμα/σάρξ/ἁμαρτία/+/περί/ἁμαρτία)`<br>`NOT περιπατέω[-](A0=Παῦλος, A0=ἀδελφός/Παῦλος, A0=ὁ/ἐν/Χριστός, κατά=σάρξ/+/πνεῦμα)`<br>`ἀσθενέω[past](A0=νόμος, ἐν=ἀδύνατος/νόμος, διά=σάρξ)` | `(κατακρίνω[past](A0=θεός, A1=ἁμαρτία, ἐν=σάρξ) IN-ORDER-THAT πληρόω[-](A1=δικαίωμα/νόμος, ἐν=Παῦλος/+/ἀδελφός/Παῦλος/+/ὁ/ἐν/Χριστός))`<br>`πέμπω[-](A0=θεός, A1=υἱός/θεός, adv=ἐν/ὁμοίωμα/σάρξ/ἁμαρτία/+/περί/ἁμαρτία)`<br>`(NOT περιπατέω[-](A0=Παῦλος, A0=ἀδελφός/Παῦλος, A0=ὁ/ἐν/Χριστός, κατά=σάρξ) AND περιπατέω[-](A0=Παῦλος, A0=ἀδελφός/Παῦλος, A0=ὁ/ἐν/Χριστός, κατά=πνεῦμα))`<br>`ἀσθενέω[past](A0=νόμος, ἐν=ἀδύνατος/νόμος, διά=σάρξ)` | 0 |
| ROM 8:20, ROM 8:21 | `(NOT ὑποτάσσω[past](A1=κτίσις, A2=ματαιότης, adv=ἑκών/+/διά/ὁ/ὑποτάσσω/ἐπί/ἐλπίς) BECAUSE ἐλευθερόω[fut](A1=κτίσις, ἀπό=δουλεία/φθορά, εἰς=ἐλευθερία/δόξα/τέκνον/θεός))` | `((NOT ὑποτάσσω[past](A1=κτίσις, A2=ματαιότης, adv=ἑκών) BECAUSE ἐλευθερόω[fut](A1=κτίσις, ἀπό=δουλεία/φθορά, εἰς=ἐλευθερία/δόξα/τέκνον/θεός)) AND (ὑποτάσσω[past](A1=κτίσις, A2=ματαιότης, adv=διά/ὁ/ὑποτάσσω/ἐπί/ἐλπίς) BECAUSE ἐλευθερόω[fut](A1=κτίσις, ἀπό=δουλεία/φθορά, εἰς=ἐλευθερία/δόξα/τέκνον/θεός)))` | 0 |
| ROM 8:23 | `(NOT ὑποτάσσω[past](A1=κτίσις, A2=ματαιότης, adv=μόνος) AND στενάζω[pres](A0=Παῦλος/+/ἀδελφός/+/ὁ/περιπατέω/μή/κατά/σάρξ/κατά/πνεῦμα, ἐν=Παῦλος/+/ἀδελφός/+/ὁ/περιπατέω/μή/κατά/σάρξ/κατά/πνεῦμα))` | `στενάζω[pres](A0=Παῦλος/+/ἀδελφός/+/ὁ/περιπατέω/μή/κατά/σάρξ/κατά/πνεῦμα, ἐν=Παῦλος/+/ἀδελφός/+/ὁ/περιπατέω/μή/κατά/σάρξ/κατά/πνεῦμα)` | 0 |
| ROM 9:16 | `NOT εἰμί[pres](p=ὁ/θέλω/+/ὁ/τρέχω/+/θεός/ἐλεάω)` | `((NOT εἰμί[pres](p=ὁ/θέλω) AND NOT εἰμί[pres](p=ὁ/τρέχω)) AND εἰμί[pres](p=θεός/ἐλεάω))` | 0 |
| ROM 9:22, ROM 9:23, ROM 9:24 | `(φέρω[past](A0=θεός, A1=σκεῦος/ὀργή, ἐν=μακροθυμία/πολύς) IN-ORDER-THAT NOT γνωρίζω[-](A0=θεός, A1=πλοῦτος/δόξα/θεός, ἐπί=σκεῦος/ἔλεος, adv=μόνος/ἐκ/Ἰουδαῖος/+/ἐκ/ἔθνος))` | `(φέρω[past](A0=θεός, A1=σκεῦος/ὀργή, ἐν=μακροθυμία/πολύς) IN-ORDER-THAT γνωρίζω[-](A0=θεός, A1=πλοῦτος/δόξα/θεός, ἐπί=σκεῦος/ἔλεος, adv=ἐκ/Ἰουδαῖος/+/ἐκ/ἔθνος))` | 0 |
| 1CO 10:13 | `εἰμί[pres](s=θεός, p=πιστός)`<br>`ἐάω[fut](A0=_, s=θεός)` | `εἰμί[pres](s=θεός, p=πιστός)`<br>`(NOT REL:ἐάω[fut](A0=θεός){ALL ?46010013019 [δύναμαι[pres](A0=ἀδελφός, A1=?46010013019)] πειράζω[-](A1=ἀδελφός, ὑπέρ=?46010013019)} AND ποιέω[fut](A0=θεός, A1=ἔκβασις, σύν=πειρασμός))`<br>`δύναμαι[-](A0=ἀδελφός, A1=@46010013030)`<br>`ὑποφέρω[-](A0=ἀδελφός)` | 0 |
| 1CO 15:10 | `((εἰμί[pres](s=Παῦλος, adv=χάρις/θεός) AND NOT γίνομαι[past](s=χάρις/θεός, p=κενός)) AND ALL ?46015010019 [@46015009007[gnomic](is=?46015010019)] κοπιάω[past](A0=Παῦλος, adv=?46015010019, adv=περισσότερος))`<br>`εἰμί[pres](s=χάρις/θεός, εἰς=Παῦλος)`<br>`εἰμί[pres](s=χάρις/θεός, σύν=Παῦλος)` | `((εἰμί[pres](s=Παῦλος, adv=χάρις/θεός) AND NOT γίνομαι[past](s=χάρις/θεός, p=κενός)) AND (ALL ?46015010019 [@46015009007[gnomic](is=?46015010019)] κοπιάω[past](A0=Παῦλος, adv=?46015010019, adv=περισσότερος) AND (NOT attribution[-](s=Παῦλος) AND attribution[-](s=χάρις/θεός/σύν/Παῦλος))))`<br>`εἰμί[pres](s=χάρις/θεός, εἰς=Παῦλος)` | 0 |
| GAL 5:13 | `(UNREAD<clause without a predicate:6> AND MUST(δουλεύω[-](A0=ἀδελφός, A1=ἀδελφός, διά=ἀγάπη)))` | `(MUST(NOT …[-](o=ἐλευθερία, εἰς=ἀφορμή/σάρξ)) AND MUST(δουλεύω[-](A0=ἀδελφός, A1=ἀδελφός, διά=ἀγάπη)))` | 8 |
| PHP 2:27 | `(NOT ἐλεάω[past](A0=θεός, A1=Ἐπαφρόδιτος, A1=@50002027011, A1=Ἐπαφρόδιτος, A1=Παῦλος) IN-ORDER-THAT NOT ἔχω[-](A0=Παῦλος, A1=λύπη, ἐπί=λύπη))` | `(ἐλεάω[past](A0=θεός, A1=Ἐπαφρόδιτος, A1=Παῦλος) IN-ORDER-THAT NOT ἔχω[-](A0=Παῦλος, A1=λύπη, ἐπί=λύπη))` | 0 |
| 2TI 2:20 | `(NOT εἰμί[pres](s=σκεῦος/χρύσεος/+/ἀργυροῦς/μόνος/+/ξύλινος/+/ὀστράκινος, ἐν=οἰκία/μέγας) AND (εἰμί[pres](s=ὅς, εἰς=τιμή) AND εἰμί[pres](s=ὅς, εἰς=ἀτιμία)))` | `(εἰμί[pres](s=σκεῦος/χρύσεος/+/ἀργυροῦς/+/ξύλινος/+/ὀστράκινος, ἐν=οἰκία/μέγας) AND (εἰμί[pres](s=ὅς, εἰς=τιμή) AND εἰμί[pres](s=ὅς, εἰς=ἀτιμία)))` | 0 |
| DEU 30:11 | `(NOT הָיָה[pres](s=מִצְוָה/זֹאת, מִן=יִשְׂרָאֵל) AND NOT הָיָה[pres](s=מִצְוָה/זֹאת, p=רָחֹוק))` | `(NOT הָיָה[pres](s=מִצְוָה/זֹאת, p=פָּלָא, מִן=יִשְׂרָאֵל) AND NOT הָיָה[pres](s=מִצְוָה/זֹאת, p=רָחֹוק))` | 1 |
| JOS 24:15 | `(IF((הָיָה[pres](p=רעע/בְּ/עַיִן/יִשְׂרָאֵל) IN-ORDER-THAT עָבַד[-](A0=יִשְׂרָאֵל, A1=יהוה)) ; WHICH ?060240150111 MUST(בָּחַר[-](A0=יִשְׂרָאֵל, A1=?060240150111, לְ=יִשְׂרָאֵל, adv=יוֹם))) AND עָבַד[fut](A0=יְהֹושֻׁעַ, A0=בַּיִת/יְהֹושֻׁעַ, A1=יהוה))`<br>`עָבַד[fut](A0=יִשְׂרָאֵל, A1=מִי)`<br>`IF(UNREAD<clause without a predicate:11> ; UNREAD<condition without a consequence:0>)`<br>`IF(UNREAD<clause without a predicate:10> ; UNREAD<condition without a consequence:0>)` | `((IF((הָיָה[pres](p=רעע/בְּ/עַיִן/יִשְׂרָאֵל) IN-ORDER-THAT עָבַד[-](A0=יִשְׂרָאֵל, A1=יהוה)) ; WHICH ?060240150111 MUST(בָּחַר[-](A0=יִשְׂרָאֵל, A1=?060240150111, לְ=יִשְׂרָאֵל, adv=יוֹם))) AND WHETHER ((mention[-](o=אֱלֹהִים) AND (עָבַד[past](A0=אָב/יִשְׂרָאֵל, A1=אֱלֹהִים) AND הָיָה[pres](s=אֱלֹהִים, מִן=עֵבֶר/נָהָר))) OR (mention[-](o=אֱלֹהִים/אֱמֹרִי) AND יָשַׁב[pres](A0=יִשְׂרָאֵל, בְּ=אֶרֶץ/אֱמֹרִי)))) AND עָבַד[fut](A0=יְהֹושֻׁעַ, A0=בַּיִת/יְהֹושֻׁעַ, A1=יהוה))`<br>`עָבַד[fut](A0=יִשְׂרָאֵל, A1=מִי)` | 21 |

### Chapter windows

The review covers 443 sentence rows. It includes all of Exodus 7 through 14 and extends some windows to include the requested source context. 22 rows retain 68 skipped token occurrences. The [ledger](CHAPTER5-DELTA.json) includes the full list of selected intervals, the actual sentence boundaries, the main readings and all skipped IDs.

| Book | Included chapters or verses | Rows | Rows containing NOT | Residual token occurrences |
| :-- | :-- | :-- | :-- | :-- |
| EXO | 4:10-21 7 8 9 10 11 12 13 14 | 247 | 72 | 18 |
| DEU | 30:1-20 | 20 | 5 | 0 |
| JOS | 24:14-19 | 6 | 1 | 2 |
| EZK | 18:31 36:25-27 | 4 | 0 | 12 |
| JER | 17:9-10 18:1-10 | 12 | 2 | 0 |
| JHN | 5:39-40 6:44 6:65 8:31-36 | 10 | 5 | 0 |
| LUK | 24:31-45 | 16 | 1 | 2 |
| ACT | 16:14-15 | 3 | 0 | 4 |
| ROM | 6:12-23 7:14-25 8:1-4 8:18-25 9:14-24 11:23-36 | 70 | 23 | 21 |
| GAL | 5:13-25 | 12 | 6 | 9 |
| PHP | 2:12-16 2:25-30 | 8 | 2 | 0 |
| HEB | 3:7-19 12:1-11 | 22 | 13 | 0 |
| JAS | 1:13-17 | 6 | 3 | 0 |
| 1CO | 10:13 15:9-11 | 5 | 2 | 0 |
| 2TI | 2:20-21 | 2 | 0 | 0 |

Remaining gaps by sentence start include LUK 24:41 (2), ACT 16:15 (4), ROM 6:22 (5), ROM 7:17 (1), ROM 8:22 (1), ROM 9:20 (1), ROM 9:21 (6), ROM 11:33 (7), GAL 5:14 (8), GAL 5:15 (1), EXO 8:5 (2), EXO 8:25 (1), EXO 9:14 (2), EXO 9:20 (4), EXO 10:3 (2), EXO 10:7 (2), EXO 12:30 (1), EXO 13:8 (2), EXO 13:18 (1), EXO 14:11 (1), JOS 24:16 (2), EZK 36:27 (12). These should be inspected alongside context. At John 6:44 the necessity of drawing is represented, but the following resurrection promise still needs referent review. At Romans 7:18 the default discourse label Paul is a feature of the raw reader. It cannot settle speaker identity. Hebrews 3:16-18 contains rhetorical questions, so negative-looking outputs alone are unsafe evidence for an answer.

### Registered Scripture and controls

Compared with 847 Scripture records and 890 blocks, the run has 861 records, 910 blocks and 7,570 sentence occurrences. The original windows recovered 42 token occurrences. The added windows contain 11 skipped occurrences. Total skipped occurrences moved from 2,146 to 2,115. Overlapping windows count repeatedly. Seven edition omissions remain explicitly labeled.

The [source review](CORPUS-REVIEW.md) gives all 50 forced statements with their supports and tested alternatives, plus all 4 positive discourse steps. All 50 statements recur verbatim and 30 fail a tested alternative. Z3 checked 1,761 queries directly. The separate 34-window reference suite checked 67. See the held-out tables in the source review for the marked and unmarked observations and the four Hebrew verbal forms.

The 34-window reference run has 272 sentence occurrences, 338 open choices and 79 skipped occurrences. Four findings are certified there. None of its 29 candidate discourse steps followed from the premises alone. The four positive steps above belong to the full registered run.

| General rule | Greek sentences | Hebrew sentences |
| :-- | :-- | :-- |
| R-CONTRAST-LIMBS | 40 | 0 |
| R-ADDITIVE-FOCUS | 24 | 0 |
| R-ELLIPTIC-PROHIBITION | 1 | 0 |
| R-CORRECTIVE-SUBJECT | 1 | 0 |
| R-RELATIVE-COORDINATION | 1 | 0 |
| R-PARTICIPIAL-PREDICATE | 0 | 45 |
| R-ALTERNATIVE-OBJECTS | 0 | 1 |

The marked Greek double-negative control stayed at 14/32. The corresponding unmarked rate moved from 10.53% to 10.40%. All marked held-out counts stayed fixed. These are reproducible regression checks, with no claim of infallible interpretation for all sentences.

## Comparative overlay

The [portable input](../overlays/chapter5_agency_hardening_and_grace.json) contains 83 anchored records. The run `c40f6ce35c71caac89038dc430534b41ebd5743f643077fe0dfe2699011784fd` has 18 profiles, 37 claims and 74 standalone Lean theorems. Results across all profile and claim pairs are 46 minimalSupport, 342 rawEntailed, 58 refuted, 220 underdetermined. Each of the 31 support deletions has a checked falsifying world. The solver verifies the declared evidence and inference routes. It cannot authenticate an edition, translate an ancient expression or select a theology.

### Exodus

The alignment uses Hebrew numbering. MT 8:11, 8:15 and 8:28 correspond to English 8:15, 8:19 and 8:32. MT word segments can separate the conjunction or pronominal suffix. The catalog carries MACULA token IDs and Rahlfs 1935 word offsets. The Greek column reports matched inflected forms. A passive alone leaves its agent open.

| Exodus | Hebrew segments | Greek | Function |
| :-- | :-- | :-- | :-- |
| 4:21 | אֲחַזֵּ֣ק | σκληρυνῶ | forecast |
| 7:3 | אַקְשֶׁ֖ה | σκληρυνῶ | forecast |
| 7:13 | יֶּחֱזַק֙ | κατίσχυσεν | state or adjective |
| 7:14 | כָּבֵ֖ד | βεβάρηται | state or adjective |
| 7:22 | יֶּחֱזַ֤ק | ἐσκληρύνθη | state or adjective |
| 8:11 | הַכְבֵּד֙ | ἐβαρύνθη | Pharaoh, causative |
| 8:15 | יֶּחֱזַ֤ק | ἐσκληρύνθη | state or adjective |
| 8:28 | יַּכְבֵּ֤ד | ἐβάρυνεν | Pharaoh, causative |
| 9:7 | יִּכְבַּד֙ | ἐβαρύνθη | state or adjective |
| 9:12 | יְחַזֵּ֤ק | ἐσκλήρυνεν | divine action |
| 9:16 | הֶעֱמַדְתִּ֔י | διετηρήθης | preservation comparison |
| 9:34 | יַּכְבֵּ֥ד | ἐβάρυνεν | Pharaoh, causative |
| 9:35 | יֶּחֱזַק֙ | ἐσκληρύνθη | state or adjective |
| 10:1 | הִכְבַּ֤דְתִּי | ἐσκλήρυνα | divine action |
| 10:20 | יְחַזֵּ֥ק | ἐσκλήρυνεν | divine action |
| 10:27 | יְחַזֵּ֥ק | ἐσκλήρυνεν | divine action |
| 11:10 | יְחַזֵּ֤ק | ἐσκλήρυνεν | divine action |
| 13:15 | הִקְשָׁ֣ה | ἐσκλήρυνεν | retrospective resistance |
| 14:4 | חִזַּקְתִּ֣י אִכָּבְדָ֤ה | σκληρυνῶ ἐνδοξασθήσομαι | divine action |
| 14:8 | יְחַזֵּ֣ק | ἐσκλήρυνεν | divine action |
| 14:17 | מְחַזֵּק֙ אִכָּבְדָ֤ה | σκληρυνῶ ἐνδοξασθήσομαι | divine action |
| 14:18 | הִכָּבְדִ֣ | ἐνδοξαζομένου | glory reprise |

The first hardening predictions precede the reports of a firm or heavy heart. The Hiphil infinitive absolute at MT 8:11 continues the action of Pharaoh. The LXX gives a passive ἐβαρύνθη there and an active ἐβάρυνεν at MT 8:28. Exodus 9:34 includes the servants. The divine actions of 14:17 concern the Egyptians. The glory statements at 14:4 and 14:17 reuse כבד in a different stem. The echo is visible in Hebrew even where the Greek uses different lexical families. At 9:16 the forms הֶעֱמַדְתִּיךָ, διετηρήθης and Paul's ἐξήγειρά σε in Romans 9:17 distinguish making stand, being preserved and raising up. The wording alone does not specify a causal mechanism.

### Profiles and supports

An empty support means the observation holds in Raw. A hitting set is a minimal collection of decisions meeting every support. A deletion witness lists the choices left true in a world where the conclusion fails after the indicated removal. Braces denote a set, and a slash separates alternatives. The classification counts reflect this profile menu only.

| Claim | Minimal supports | Minimal hitting sets | Invariant |
| :-- | :-- | :-- | :-- |
| hardening_sequence | {} | none | yes |
| predictions | {} | none | yes |
| heart_state | {} | none | yes |
| pharaoh_active | {} | none | yes |
| divine_active | {} | none | yes |
| passive_shift | {} | none | yes |
| retrospective | {} | none | yes |
| kbd | {} | none | yes |
| quotation | {} | none | yes |
| mercy_scope | {} | none | yes |
| willing_gap | {} | none | yes |
| papyrus_gap | {} | none | yes |
| paired_agency | {} | none | yes |
| command_promise | {} | none | yes |
| choice_challenge | {} | none | yes |
| openings | {} | none | yes |
| son_frees | {} | none | yes |
| response | {} | none | yes |
| conditional_return | {} | none | yes |
| prior_response | {Judgment} / {Patience} / {Wax} | {Wax, Patience, Judgment} | no |
| material_response | {Wax} | {Wax} | no |
| judicial | {Judgment} | {Judgment} | no |
| literary_layers | {Layers} | {Layers} | no |
| vessel_revision | {Permission, Vessel} / {Patience, Vessel} | {Vessel} / {Patience, Permission} | no |
| intentional_echo | {Echo} | {Echo} | no |
| elliptic | {Short} | {Short} | no |
| finding | {Long} | {Long} | no |
| under_law | {Law} | {Law} | no |
| present_struggle | {Struggle} | {Struggle} | no |
| represented_voice | {Voice} | {Voice} | no |
| explicit_testimony | {Long, Struggle} / {Long, Law} | {Law, Struggle} / {Long} | no |
| coagency | {Initiation} / {Synergy} | {Synergy, Initiation} | no |
| opening_arc | {Arc} | {Arc} | no |
| assisted_attention | {Initiation, Arc} / {Synergy, Arc} | {Arc} / {Synergy, Initiation} | no |
| perfected | {Fixed} / {Mode} | {Mode, Fixed} | no |
| faculty | {Mode} | {Mode} | no |
| finality | {Fixed} | {Fixed} | no |

By profile, the next table lists the switches, conditional successes and refutations. Every invariant above is a raw success in every profile. The remaining unlisted claims are underdetermined.

| Profile | Selected | Conditional | Refuted |
| :-- | :-- | :-- | :-- |
| Raw | {} | none | none |
| OrigenWaxClay | {Wax} | prior_response, material_response | judicial, literary_layers, vessel_revision |
| ChrysostomPatience | {Patience, Synergy} | prior_response, coagency | material_response, judicial, literary_layers |
| AugustineJudicial | {Judgment, Initiation, Fixed} | prior_response, judicial, coagency, perfected, finality | material_response, literary_layers, vessel_revision, faculty |
| Damascus2Tim2 | {Permission, Vessel, Synergy} | vessel_revision, coagency | prior_response, material_response, judicial, literary_layers |
| HistoricalCritical | {Layers, Distinct, Polysemy, Lexical} | literary_layers | prior_response, material_response, judicial, vessel_revision, intentional_echo, opening_arc, assisted_attention |
| DDFCurated | {Wax, Echo, Vessel, Synergy, Arc, Mode, Short} | prior_response, material_response, intentional_echo, elliptic, coagency, opening_arc, assisted_attention, perfected, faculty | judicial, literary_layers, vessel_revision, finding, explicit_testimony, finality |
| Maximus | {Mode, Synergy} | coagency, perfected, faculty | finality |
| LateAugustine | {Fixed, Initiation, Arc} | coagency, opening_arc, assisted_attention, perfected, finality | faculty |
| EarlyAugustineUnderLaw | {Law} | under_law | present_struggle, represented_voice |
| EarlyAugustineUnderLawShort | {Law, Short} | elliptic, under_law | finding, present_struggle, represented_voice, explicit_testimony |
| EarlyAugustineUnderLawLong | {Law, Long} | finding, under_law, explicit_testimony | elliptic, present_struggle, represented_voice |
| MatureAugustineChristianStruggle | {Struggle} | present_struggle | under_law, represented_voice |
| MatureAugustineChristianStruggleShort | {Struggle, Short} | elliptic, present_struggle | finding, under_law, represented_voice, explicit_testimony |
| MatureAugustineChristianStruggleLong | {Struggle, Long} | finding, present_struggle, explicit_testimony | elliptic, under_law, represented_voice |
| ProsopopoeiaRhetorical | {Voice} | represented_voice | under_law, present_struggle, explicit_testimony |
| ProsopopoeiaRhetoricalShort | {Voice, Short} | elliptic, represented_voice | finding, under_law, present_struggle, explicit_testimony |
| ProsopopoeiaRhetoricalLong | {Voice, Long} | finding, represented_voice | elliptic, under_law, present_struggle, explicit_testimony |

| Claim | Support | Removed | Falsifying world |
| :-- | :-- | :-- | :-- |
| prior_response | {Judgment} | Judgment | {} |
| prior_response | {Patience} | Patience | {} |
| prior_response | {Wax} | Wax | {} |
| material_response | {Wax} | Wax | {} |
| judicial | {Judgment} | Judgment | {} |
| literary_layers | {Layers} | Layers | {} |
| vessel_revision | {Permission, Vessel} | Permission | {Vessel} |
| vessel_revision | {Permission, Vessel} | Vessel | {Permission} |
| vessel_revision | {Patience, Vessel} | Patience | {Vessel} |
| vessel_revision | {Patience, Vessel} | Vessel | {Patience} |
| intentional_echo | {Echo} | Echo | {} |
| elliptic | {Short} | Short | {} |
| finding | {Long} | Long | {} |
| under_law | {Law} | Law | {} |
| present_struggle | {Struggle} | Struggle | {} |
| represented_voice | {Voice} | Voice | {} |
| explicit_testimony | {Long, Struggle} | Long | {Struggle} |
| explicit_testimony | {Long, Struggle} | Struggle | {Long} |
| explicit_testimony | {Long, Law} | Long | {Law} |
| explicit_testimony | {Long, Law} | Law | {Long} |
| coagency | {Initiation} | Initiation | {} |
| coagency | {Synergy} | Synergy | {} |
| opening_arc | {Arc} | Arc | {} |
| assisted_attention | {Initiation, Arc} | Initiation | {Arc} |
| assisted_attention | {Initiation, Arc} | Arc | {Initiation} |
| assisted_attention | {Synergy, Arc} | Synergy | {Arc} |
| assisted_attention | {Synergy, Arc} | Arc | {Synergy} |
| perfected | {Fixed} | Fixed | {} |
| perfected | {Mode} | Mode | {} |
| faculty | {Mode} | Mode | {} |
| finality | {Fixed} | Fixed | {} |

The same response model can be motivated by more than one reception history. The weaker prior-response claim has three singleton routes. Origen's material analogy requires Wax specifically. In the vessel experiment, withdrawing Vessel blocks both authorized routes. The conditional comparison with 2 Timothy 2 contributes a premise beyond the syntax of Romans 9.

### Romans 7 and the six joint assignments

The [variant apparatus](https://www.stepbible.org/?q=version%3DVarApp%40reference%3DRom.7) and [parallel editions](https://biblehub.com/texts/romans/7-18.htm) distinguish the short οὔ (א A B C, SBLGNT and NA28) from οὐχ εὑρίσκω (including D, Ψ and the Byzantine tradition). The [P46 inventory](https://www.skypoint.com/members/waltzmn/ManuscriptsPapyri.html) leaves a lacuna at this verse. A missing leaf is no vote for either ending. The short reading invites recovery of παράκειται. The longer supplies a verb of finding. Neither erases the contrast between θέλω and κατεργάζομαι. The early under-Law reading, later Christian struggle and rhetorical voice cross independently with the two endings. Only two cells license explicit personal testimony as defined here. The rhetorical cell with the long reading still contains a first-person verb.

### Paired agency and perfected freedom

Philippians 2:12-13 places willing and working within divine operation while retaining the imperative. Labor and its attribution are distinguishable in 1 Corinthians 15:10. The new heart is commanded in Ezekiel 18 and promised in Ezekiel 36. Joshua 24 puts a demand to choose beside a challenge to capability. These relations motivate coagency, with separate Synergy and Initiation routes. The two routes make different claims about the beginning of a good will. John 8 uses the verb of liberating and the adjective free. The abstract noun is a thematic label. Slavery to sin and liberation by the Son do not decide a full theory of perfected volition.

In the [Disputation with Pyrrhus](https://www.migne.app/pg/91/disputatio/), Maximus distinguishes natural willing from a mode of use in a Christological argument. The phrase τρόπος οὖσα χρήσεως concerns γνώμη. Equating human freedom with deliberative uncertainty would miss the distinction. Chrysostom discusses exhortation and divine action, while [John of Damascus IV.19](https://www.newadvent.org/fathers/33044.htm) interprets permission with reference to vessels. Augustine's operation and cooperation in De gratia et libero arbitrio XVII.33 and the final inability to sin in De correptione XII.33 answer different questions. The matching outcome of two routes to perfected freedom does not identify their accounts of grace.

### Opening in Luke and Acts

The [registered query](../overlays/dianoigo_query.json) counts verse hits within each stream. The order test uses a single lemma. The morph test requires third-person singular aorist active indicative and the phrase test requires the normalized word διήνοιξεν. Counts do not establish intentional literary dependence.

| Stream | Verses | Words | διανοίγω | Morphology | Same form |
| :-- | :-- | :-- | :-- | :-- | :-- |
| lxx | 30371 | 623693 | 34 | 6 | 6 |
| grc | 7939 | 137741 | 8 | 2 | 2 |

lxx matches in stream order include Gen 3:5, Gen 3:7, Exod 13:2, Exod 13:12, Exod 13:13, Exod 13:15, Exod 34:19, Num 3:12, Num 8:16, Num 18:15, 1Kgs 2:46, 2Kgs 6:17, 2Kgs 6:20, 2Mac 1:4, Od 4:14, Prov 20:13, Prov 31:20, Prov 31:25, Job 27:19, Job 29:19, Job 38:32, Hos 2:17, Nah 2:7, Hab 3:14, Zech 11:1, Zech 12:4, Zech 13:1, Isa 5:14, Lam 2:16, Lam 3:46, Ezek 3:2, Ezek 20:26, Ezek 21:27, Ezek 24:27. The exact form occurs in 2Kgs 6:17, 2Kgs 6:20, Prov 31:20, Prov 31:25, Job 27:19, Isa 5:14. The normalized stream digest is `f33f8e5b59a10c7f3b15f0889bdd4f4b8b519bb3d87aa6f981e11122b8376973`.

grc matches in stream order include MRK 7:34, LUK 2:23, LUK 24:31, LUK 24:32, LUK 24:45, ACT 7:56, ACT 16:14, ACT 17:3. The exact form occurs in LUK 24:45, ACT 16:14. The normalized stream digest is `7c4338327871b2277d412586df79f71c2125c92805ad194f17b97a423fa69260`.

Mark 7:34 is an exact hit. [Mark 7:35](https://biblehub.com/texts/mark/7-35.htm) has ἠνοίγησαν, lemmatized as ἀνοίγω in MACULA. Luke 2:23 concerns the womb. Luke 24 moves from eyes (31) and Scripture (32) to understanding (45). Acts 7:56 concerns the heavens, 16:14 Lydia's heart and 17:3 exposition. Luke 24:45 and Acts 16:14 form the only exact verbal pair in the NT stream. The sequence supports a lexical comparison. Arc remains a distinct literary assumption. Removing Arc defeats both routes to assisted attention, even with full lexical evidence.

## Source register and Stage 1

Fourteen biblical, sixteen historical and twelve empirical records enter the deep register. Parallel archive entries for Pech and Irenaeus stay identifiable. The earlier inventories already covered the other requested ranges, including Jeremiah 18:1-10 within 18:1-12. Exodus 13:15 and the glory reprise at 14:18 are extra bilingual catalog controls. A catalog anchor need not be a separate deep source.

### ScriptureAgency.lean

| ID | Work or passage | Locus or source note |
| :-- | :-- | :-- |
| SRC.SE8.AG.EXOD.7 | Exodus 7:1-14, 22 | Exodus 7:1-14, 22 |
| SRC.SE8.AG.EXOD.8 | Exodus 8:15, 19, 32 | Exodus 8:15, 19, 32 |
| SRC.SE8.AG.EXOD.9 | Exodus 9:7, 34-35 | Exodus 9:7, 34-35 |
| SRC.SE8.AG.EXOD.10 | Exodus 10:1-27 | Exodus 10:1-27 |
| SRC.SE8.AG.EXOD.11 | Exodus 11:10 | Exodus 11:10 |
| SRC.SE8.AG.EXOD.14 | Exodus 14:4, 8, 17 | Exodus 14:4, 8, 17 |
| SRC.SE8.AG.EZEK.18 | Ezekiel 18:30-32 | Ezekiel 18:30-32 |
| SRC.SE8.AG.JOSH.24 | Joshua 24:16-19 | Joshua 24:16-19 |
| SRC.SE8.AG.LUKE.24 | Luke 24:44-45 | Luke 24:44-45 |
| SRC.SE8.AG.ROM.6 | Romans 6:15-22 | Romans 6:15-22 |
| SRC.SE8.AG.ROM.11 | Romans 11:23-24 | Romans 11:23-24 |
| SRC.SE8.AG.1COR.15 | 1 Corinthians 15:9-11 | 1 Corinthians 15:9-11 |
| SRC.SE8.AG.2TIM.2 | 2 Timothy 2:20-21 | 2 Timothy 2:20-21 |
| SRC.SE8.AG.PHIL.2 | Philippians 2:25-30 | Philippians 2:25-30 |

### HistoricalAgency.lean

| ID | Work or passage | Locus or source note |
| :-- | :-- | :-- |
| SRC.HIS.AG.JUSTIN43 | Justin Martyr, First Apology 43.2-3 | Minns and Parvis, OECT, 2009, 43. Compare https://ancientlibrary.net/justin-martyr-first-apology/ . The dative places the noun first here. Responsibility is argued against fate. |
| SRC.HIS.AG.IRENAEUS37 | Irenaeus, Against Heresies IV.37.1 | Rousseau et al., SC 100, IV.37.1. Latin transmission of a Greek work. Voluntary obedience in the appeal to Jerusalem. Compare https://www.newadvent.org/fathers/0103437.htm |
| SRC.HIS.AG.ORIGEN31 | Origen, On First Principles III.1.10-11 | Koetschau, GCS 22, III.1 and Philocalia 21. Greek lexical lemmata, including the section heading. Compare the Rufinus tradition at https://www.newadvent.org/fathers/04123.htm . One sun acts on different materials. The prior difference needs an account. |
| SRC.HIS.AG.NYSSAMOSES | Gregory of Nyssa, Life of Moses II.73-76 | Daniélou, SC 1 bis, second part, 73-76. Lexical heads. Compare Malherbe and Ferguson, Paulist 1978. The discussion of hardening asks what the subject contributed. |
| SRC.HIS.AG.NYSSACAT | Gregory of Nyssa, Great Catechism 5 | Mühlenberg, GNO III.4, Oratio catechetica 5. Freedom and the image. Compare https://www.newadvent.org/fathers/2908.htm |
| SRC.HIS.AG.AUGLIB | Augustine, De libero arbitrio II.19.52 | The will as an intermediate good can adhere to the highest good. https://www.augustinus.it/latino/libero_arbitrio/libero_arbitrio_2_libro.htm |
| SRC.HIS.AG.AUGCONF8 | Augustine, Confessions VIII.5.10-11 | Habit and a divided subject. Lexical sequence, with inflections normalized. https://www.augustinus.it/latino/confessioni/conf_08_libro.htm |
| SRC.HIS.AG.AUGGRACE | Augustine, De gratia et libero arbitrio XVII.33 and XXIII.45 | Distinguish initiating and cooperating action at 33 from the discussion of judgments at 45. https://www.augustinus.it/latino/grazia_libero_arbitrio/grazia_libero_arbitrio_libro.htm |
| SRC.HIS.AG.AUGROMEARLY | Augustine, Expositio quarundam propositionum ex epistula ad Romanos 44-46 | An earlier stage in the interpretation of Romans 7. https://www.augustinus.it/latino/esposizione_romani/esposizione_romani_libro.htm |
| SRC.HIS.AG.AUGPEL | Augustine, Against Two Letters of the Pelagians I.17-22 | Pauline lemmata in the discussion culminating at I.22. Compare the earlier exposition before treating the present speaker as a person under grace. https://www.augustinus.it/latino/contro_lettere_pelagiani/contro_pelagiani_1_libro.htm |
| SRC.HIS.AG.AUGCORR | Augustine, De correptione et gratia XII.33 | The final freedom comparison requires this separate locus. https://www.newadvent.org/fathers/1513.htm |
| SRC.HIS.AG.CHRPHIL8 | John Chrysostom, Homily 8 on Philippians | PG 62, In epistulam ad Philippenses 8, biblical lemmata. Exhortation and divine help. https://www.newadvent.org/fathers/230208.htm |
| SRC.HIS.AG.CHRROM16 | John Chrysostom, Homily 16 on Romans | PG 60, In epistulam ad Romanos 16, lemma of Romans 9:22. Patience and the vessel of wrath. https://www.newadvent.org/fathers/210216.htm |
| SRC.HIS.AG.MAXPYR | Maximus the Confessor, Disputation with Pyrrhus | PG 91, 288-353, especially 292-293 and 308-313. Distinguish a capacity of nature and a mode of use in the Christological exchange. The author discusses several meanings of γνώμη. https://www.migne.app/pg/91/disputatio/ |
| SRC.HIS.AG.DAMII | John of Damascus, Exposition of the Orthodox Faith II.22-30 | Kotter II, Expositio fidei 36-44. Lexical heads on will, choice, providence and foreknowledge. https://www.newadvent.org/fathers/33042.htm |
| SRC.HIS.AG.DAMIV | John of Damascus, Exposition of the Orthodox Faith IV.19 | Kotter II, Expositio fidei 92. The lemma from 2 Timothy 2:21 informs the reading of the vessels in Romans 9 and the distinction between permission and agency. https://www.newadvent.org/fathers/33044.htm |

### EmpiricalAgency.lean

| ID | Work or passage | Locus or source note |
| :-- | :-- | :-- |
| SRC.EMP.AG.BANKS09 | Banks and Isham (2009), We infer rather than perceive the moment we decided to act, Psychological Science | [DOI:10.1111/j.1467-9280.2008.02254.x](https://doi.org/10.1111/j.1467-9280.2008.02254.x) |
| SRC.EMP.AG.BOGLER23 | Bogler, Grujičić and Haynes (2023), Clarifying the nature of stochastic fluctuations and accumulation processes in spontaneous movements, Frontiers in Psychology | [DOI:10.3389/fpsyg.2023.1271180](https://doi.org/10.3389/fpsyg.2023.1271180) |
| SRC.EMP.AG.PECH25 | Pech et al. (2025), A multi-measurement study of the relation between deliberation and volition, Neuroscience of Consciousness | [DOI:10.1093/nc/niaf023](https://doi.org/10.1093/nc/niaf023) |
| SRC.EMP.AG.MOHEBI19 | Mohebi et al. (2019), Dissociable dopamine dynamics for learning and motivation, Nature 570, 65-70 | [DOI:10.1038/s41586-019-1235-y](https://doi.org/10.1038/s41586-019-1235-y) |
| SRC.EMP.AG.DEWIT18 | de Wit et al. (2018), Shifting the balance between goals and habits, Journal of Experimental Psychology General | [DOI:10.1037/xge0000402](https://doi.org/10.1037/xge0000402) |
| SRC.EMP.AG.HARDWICK19 | Hardwick et al. (2019), Time-dependent competition between goal-directed and habitual response preparation, Nature Human Behaviour 3, 1252-1262 | [DOI:10.1038/s41562-019-0725-0](https://doi.org/10.1038/s41562-019-0725-0) |
| SRC.EMP.AG.RIMSKY24 | Rimsky et al. (2024), Steering Llama 2 via Contrastive Activation Addition, ACL | [DOI:10.18653/v1/2024.acl-long.828](https://doi.org/10.18653/v1/2024.acl-long.828) |
| SRC.EMP.AG.DPO23 | Rafailov et al. (2023), Direct Preference Optimization, NeurIPS 36 | [DOI:10.52202/075280-2338](https://doi.org/10.52202/075280-2338) |
| SRC.EMP.AG.KIM21 | Kim et al. (2021), Reward Identification in Inverse Reinforcement Learning, ICML | PMLR:v139/kim21c |
| SRC.EMP.AG.GAO23 | Gao, Schulman and Hilton (2023), Scaling Laws for Reward Model Overoptimization, ICML, preprint 2022 | PMLR:v202/gao23h |
| SRC.EMP.AG.LANGOSCO22 | Langosco et al. (2022), Goal Misgeneralization in Deep Reinforcement Learning, ICML | PMLR:v162/langosco22a |
| SRC.EMP.AG.SHAH22 | Shah et al. (2022), Goal Misgeneralization: Why Correct Specifications Are Not Enough For Correct Goals | arXiv:2210.01790 |

Kim et al. is interpreted as the [ICML reward identification paper](https://proceedings.mlr.press/v139/kim21c.html). [Bogler, Grujičić and Haynes](https://doi.org/10.3389/fpsyg.2023.1271180) analyze model components and the evidential limits of stochastic interpretations. [Shah et al.](https://arxiv.org/abs/2210.01790) is registered as a research preprint. No behavioral experiment supplies a numerical premise to the proofs.

PhilologyAgencyAndGrace.lean imports the Stage 1 schema. Its formal witness fields contain declaration names. The downstream TextLogic checker resolves those names. Neither profile selections nor mathematical conclusions are premises in the dossiers.

| ID | Study | Downstream raw witness |
| :-- | :-- | :-- |
| PHIL.SC.037 | Whose heart becomes heavy? Exodus 4 to 14 and Romans 9:17 | DDF.Kernel.TextLogicBridge.hardening_sequence_raw |
| PHIL.SC.038 | Willing and doing from Romans 7:14 to 8:4 | DDF.Kernel.TextLogicBridge.willing_gap_raw |
| PHIL.SC.039 | Commands, gifts and openings in Paul, Ezekiel and Luke-Acts | DDF.Kernel.TextLogicBridge.paired_agency_raw |
| PHIL.SC.040 | John 8:31-36 and the freedom of a perfected will | DDF.Kernel.TextLogicBridge.son_frees_raw |

The dossier suite covers 178 catalogs, 752 decisions, 1682 claims, 21,848 profile comparisons, 930 invariants and 921 deletion counterexamples with 0 unknowns. Chapter 5 is a separate comparative experiment in textlogic_bridge.corpus.agency. Its profiles do not inflate the dossier count.

## Mathematical conclusions

All nine registered declarations are in DDF.FrontierDiscovery.AgencyAuthorshipHardeningAndGrace. Each row also has a theorem of the same name followed by `_joint` in DDF.Kernel.TextLogicBridge, defined in DDF/Kernel/TextLogic/Agency.lean. A joint theorem pairs the mathematical proof with a conditional textual interpretation. It does not infer a mathematical assumption from a grammatical category.

| Conclusion | Lean declaration | Interpretive link | Statement | Boundary |
| :-- | :-- | :-- | :-- | :-- |
| K.MND.062 | `tracking_variance_frontier` | faculty | A balanced binary channel attains conditional variance one quarter only at tracking one half. Perfect tracking forces zero conditional variance. | The channel has two equally weighted reasons. Conditional variance measures output noise. The model supplies no criterion of moral worth. |
| K.PER.051 | `intervention_separation` | perfected | Three point-mass policies agree on every matched input. Two interventions give an injective code. No estimator on the matched distributions detects authorship. | Authorship here means changing the action with the reason while holding the proxy and clamp fixed. It is a structural test on three mechanisms. |
| K.PER.052 | `willing_execution_separation` | willing_gap | A willing agent can fail despite an available action or fail from incapacity. Targeted assistance enables an assenting agent while preserving the will function, all other abilities and a refusal option. | Possibility varies assent at fixed capacity. The lemma makes no claim about how willing itself begins. |
| K.MND.063 | `bifurcation` | material_response | Positive input drives states on opposite sides of a fixed threshold strictly toward distinct attractors while the threshold stays fixed. | The two basins are stipulated in the update. The model describes a response conditional on the starting state. |
| K.MND.064 | `origin_underdetermination` | prior_response | Unequal starts with equal increments and a common start with unequal increments give equal paired future paths. The two outputs already differ at time zero. | The equivalence concerns additive preparation followed by a state-dependent update. Observed prehistories could separate the accounts. |
| K.HNG.050 | `single_order_transfer` | conditional_return | For a density in Lα and one conjugate pair with α greater than one, a divergence cap and the reciprocal survival envelope give a vanishing target tail and a null intersection. | The density identity on every measurable event excludes singular mass. The conclusion supplies no finite deadline or account of assent. |
| K.HNG.051 | `infinity_order_transfer` | conditional_return | An almost everywhere density bound by exp K gives the same linear domination for each event, hence a null intersection when reference masses vanish. | An order infinity bound is stronger than the single finite moment needed for harmonic transfer. No conclusion about a logically possible null path follows. |
| K.HNG.052 | `settlement_countermodels` | conditional_return | Nested intervals have mass one over n plus one and contain zero forever. A constant singleton has a probability deadline but retains that path. The empty process leaves no such path. | The reference law is uniform on the unit interval. A zero mass assertion alone cannot remove a point from the modeled space. |
| K.PER.053 | `assent_countermodels` | assisted_attention | Two agents act on every goal with a probability deadline. Only one stops acting under a refusal intervention. | The binary clamp is an explicit causal parameter. Successful execution cannot identify its value. |

### Model choices and proof strength

The first model uses conditional Bernoulli variance, with the two reasons equiprobable. The proof bounds variance plus the square of the deviation of tracking from one half by one quarter. A fair coin and a perfect follower attain opposite extremes. Their marginal action distributions coincide. In the intervention model, two probes distinguish all three mechanisms. Authorship means sensitivity to the reason while steering and the proxy are held fixed. This is a particular operational definition.

In the execution model, impossibility quantifies over both assent settings with capacity held fixed. One willing failure can be reversed by assent, another needs a change in capability. Assistance changes capacity for one goal. The theorem preserves the will function and the absence of a clamp. Withdrawing assent still defeats execution.

For signal u positive, the persistence coefficient is 1/(1+u). On each open side of the threshold the distance to the corresponding endpoint is multiplied by this coefficient. Strict monotonicity and convergence hold within those open intervals. The threshold itself is fixed. Two distinct starting states with zero increments and one common start with two distinct increments can yield exactly the same future paths. Nothing in that result determines which preparation occurred.

### Hinge 4 audit

| Existing ID | Declaration | Scope |
| :-- | :-- | :-- |
| K.HNG.022 | endless_deliberation_null | A uniform upper bound strictly below one on conditional staying gives a null unsettled event. |
| K.HNG.023 | almost_sure_reconciliation_without_seal | A separate no-seal condition links the tail result to reconciliation. |
| K.HNG.043 | endless_deliberation_pos_iff_summable_hazard | With positive staying probabilities, positive eventual unsettled mass is equivalent to summability of hazards. |
| K.HNG.044 | same_prefix_opposite_tail_twins | Matching a finite prefix does not determine the infinite tail. |
| K.HNG.049 | almost_sure_recovery_without_uniform_hazard | The telescoping example has survival 1/(n+1) without a uniform positive one-step recovery hazard. |
| K.MND.052 | wave7_shifted_pacbayes_clinical_renyi_master | The reserved-forecast result supplies a simultaneous panel of bounds. The collision test uses a positive-mass event at its own prefix. |
| K.ONT.033 | wave8_four_pillars_and_shared_budget_master | The shared-budget result uses the stronger panel. The single-event transfer leaves those simultaneous guarantees intact. |

The first four declarations are in DDF.Hinges.FreeRefusalVsRestorativeGraceHinge. K.HNG.049 is in DDF.FrontierDiscovery.EdenPlasticityRepairAndRecovery. The other two declarations are in DDF.UnifiedReality.MindBioAndFormation.ShiftedPacBayesGoodhartAndClinicalShift and DDF.UnifiedReality.MetaphysicsAndTheology.FourPillarsAndSharedBudgetCoupling.

The older harmonic_reserve_collision bounds a crossing of likelihoods on a positive event. It does not assert that the event has vanished. For the new single_order_bound, P has a nonnegative density f against Q on all measurable events, f belongs to Lα(Q), and log of the α moment divided by α−1 is bounded by K. For Hölder conjugates α and β, P(S) ≤ exp(K(α−1))^(1/α) Q(S)^(1/β). The single_order_transfer theorem applies this to Q(Sₙ) ≤ 1/(n+1). The separate infinity_order_transfer assumes the essential density bound and yields P(Sₙ) ≤ exp(K) Q(Sₙ) for any vanishing reference tail. null_intersection converts the limit to zero intersection mass.

In order_two_without_deadline, P and Q coincide on the unit interval and f is one. At order two the divergence is zero. The closed intervals [0,1/(n+1)] have positive mass at every finite n and contain zero forever. The constant singleton {0} has an immediate probability deadline and still contains that possible path. Empty events exclude every path. In assent_countermodels two agents execute every observed goal with an immediate probability deadline, yet only one can prevent execution by withholding assent.

The downstream theorems willing_across_voices, explicit_testimony_frontier and assisted_attention_frontier expose the invariant and two complete support, hitting set and deletion calculations in Lean.

## Reproduction

Use the two-core instructions in the [TextLogic guide](../README.md) and [consumer guide](../../../../formal/ddf-lean/TEXTLOGIC.md). A baseline directory for review_agency.py contains the two earlier language directories, coverage.json and the earlier corpus projection as before-full.json. Use the canonical compiled inventory for final export comparison. The agency overlay can be regenerated from the pinned rows with build_agency_overlay.py and checked independently with check_overlay.py. The final run reads the installed local Rahlfs stream.
