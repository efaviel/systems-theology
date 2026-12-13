# Full source review

The registry contains 910 grounded blocks. All have a model. No final block has a conflict.
The 50 forced results include 30 that fail at least one tested switch.
The comparison baseline contains 0 recorded conflicts. 50 conclusions recur verbatim, 0 are new and 0 disappear.
Labels identify the actual premise positions. The last column lists individual alternatives that break the result. Survival does not imply invariance under joint changes.

## All forced results

| Source | Block and result | Statement | Support | Alternatives |
| :-- | :-- | :-- | :-- | :-- |
| SRC.OT.JOB.38.1-42.6 | 0028-1.1 retained | NOT נָשַׂג[-](A0=לִוְיָתָן, AA=חֶרֶב, s=חֲנִית)  in say:יהוה | S121 JOB 41:18.239, S121 JOB 41:18.282 | scope@180410180041=negated_universal, describe@180410180011=individual |
| SRC.OT.JOB.38.1-42.6 | 0028-1.2 retained | NOT נָשַׂג[-](A0=לִוְיָתָן, AA=חֶרֶב, s=מַסָּע)  in say:יהוה | S121 JOB 41:18.240, S121 JOB 41:18.283 | scope@180410180041=negated_universal, describe@180410180011=individual |
| SRC.OT.JOB.38.1-42.6 | 0028-1.3 retained | NOT נָשַׂג[-](A0=לִוְיָתָן, AA=חֶרֶב, s=שִׁרְיָה)  in say:יהוה | S121 JOB 41:18.241, S121 JOB 41:18.284 | scope@180410180041=negated_universal, describe@180410180011=individual |
| SRC.OT.PS.88.1-18 | 0031-1.1 retained | רָחַק[past](A0=מַחְשָׁךְ, AA=יהוה, מִן=בֵּן/קֹרַח/+/הֵימָן) | S8 PSA 88:9.45, S18 PSA 88:19.2 | describe@190880090021=individual |
| SRC.OT.ISA.65.17-25 | 0038-1.1 retained | NOT יָשַׁב[fut](A0=אַחֵר#230650220032)  in say:אֲדֹנָי/יְשַׁעְיָהוּ | S5 ISA 65:21.1, S6 ISA 65:22.1 | none tested |
| SRC.OT.ISA.65.17-25 | 0038-1.2 retained | NOT אָכַל[fut](A0=אַחֵר#230650220072, A1=פְּרִי/כֶּרֶם)  in say:אֲדֹנָי/יְשַׁעְיָהוּ | S5 ISA 65:21.3, S6 ISA 65:22.2 | none tested |
| SRC.OT.TH.GEN.15.1-6 | 0050-1.1 retained | NOT יָצָא[fut](s=בֵּן/בַּיִת/אַבְרָם, מִן=מֵעִים/אַבְרָם)  in aim > say:דָּבָר/יהוה | S4 GEN 15:4.3, S4 GEN 15:4.19 | describe@010150040121=individual, time@010150040121=timeless |
| SRC.OT.TH.DEUT.5.12-15 | 0069-1.1 retained | NOT מְלָאכָה[gnomic](is=כֹּל/מְלֶאכֶת/יִשְׂרָאֵל)  in say:@Moses | S2 DEU 5:13.2, S3 DEU 5:14.7 | force@050050130042=statement, scope@050050140071=negated_universal, time@050050140071=timeless, force@050050140071=statement |
| SRC.OT.WP.ECCL.3.1-15 | 0110-1.1 retained | מָצָא[fut](A0=אָדָם, A1=מַעֲשֶׂה, rel=עֵת) | S8 ECC 3:8.3, S11 ECC 3:11.36 | scope@210030110112=negated_universal, describe@210030110141=individual, time@210030110141=timeless |
| SRC.OT.WP.EZEK.34.1-16 | 0126-1.1 retained | NOT חָזַק[past](A0=רָעָה/יִשְׂרָאֵל, A1=חָלָה)  in say:דָּבָר/יהוה > say:בֵּן/אָדָם | S4 EZK 34:4.12, S4 EZK 34:4 +1 | scope@260340040041=negated_universal, time@260340040041=future, describe@260340040062=whoever |
| SRC.OT.WP.EZEK.34.1-16 | 0126-1.2 retained | NOT רָעָה[fut](A0=אֲדֹנָי/בֵּן/אָדָם, A1=אֲדֹנָי/בֵּן/אָדָם, adv=עוֹד)  in say:דָּבָר/יהוה > say:בֵּן/אָדָם > say:אֲדֹנָי/בֵּן/אָדָם | S10 EZK 34:10.2, S10 EZK 34:10.11 | scope@260340100161=negated_universal, describe@260340100182=individual, time@260340100161=timeless |
| SRC.NT.JOHN.3.16-21 | 0169-1.1 retained | NOT ποιέω[-](A0=ὁ/φαῦλος/πράσσω, A1=ἀλήθεια)  in say:Ἰησοῦς | S6 JHN 3:20.29, S7 JHN 3:21.21 | describe@43003021003=individual |
| SRC.NT.JA.JOHN.5.31-47 | 0222-1.1 retained | NOT πιστεύω[pres](A0=Ἰουδαῖος, A1=Ἰησοῦς)  in say:Ἰησοῦς | S6 JHN 5:36.2, S8 JHN 5:37 JHN 5:38.4, B-TIME | none tested |
| SRC.NT.JA.JOHN.16.7-15 | 0235-1.1 retained | ἀναγγέλλω[fut](A0=πνεῦμα/ἀλήθεια, A1=παράκλητος, A2=μαθητής/Ἰησοῦς/+/Πέτρος/+/Θωμᾶς/+/Φίλιππος/+/Ἰούδας)  in say:Ἰησοῦς | S2 JHN 16:8 +1, S5 JHN 16:13.39, S5 JHN 16:13 +1, B-SAME, B-SAME, B-SAME | describe@43016013026=individual |
| SRC.NT.JA.JOHN.16.7-15 | 0235-1.2 retained | ἀναγγέλλω[fut](A0=πνεῦμα/ἀλήθεια, A1=πνεῦμα/ἀλήθεια, A2=μαθητής/Ἰησοῦς/+/Πέτρος/+/Θωμᾶς/+/Φίλιππος/+/Ἰούδας)  in say:Ἰησοῦς | S2 JHN 16:8 +1, S5 JHN 16:13.39, S5 JHN 16:13 +1, B-SAME | describe@43016013026=individual |
| SRC.NT.JA.JOHN.16.7-15 | 0235-1.3 retained | ἔρχομαι[-](A0=πνεῦμα/ἀλήθεια)  in say:Ἰησοῦς | S2 JHN 16:8 +1, S5 JHN 16:13 +1, B-SAME | survived tested switches |
| SRC.NT.JA.JOHN.17.1-26 | 0237-1.1 retained | εἰμί[pres](s=ἔργον, παρά=πατήρ)  in say:Ἰησοῦς | S3 JHN 17:3 +1, S4 JHN 17:4 +2.1, S8 JHN 17:7 JHN 17:8.79, B-SAME | none tested |
| SRC.NT.JA.JOHN.17.1-26 | 0237-1.2 retained | δίδωμι[perf](A0=πατήρ, A1=ἔργον, A2=Ἰησοῦς)  in say:Ἰησοῦς | S3 JHN 17:3 +1, S4 JHN 17:4 +2.1, B-SAME | none tested |
| SRC.NT.JA.JOHN.17.1-26 | 0237-1.3 retained | εἰμί[pres](s=δόξα, παρά=πατήρ)  in say:Ἰησοῦς | S8 JHN 17:7 JHN 17:8.80, S23 JHN 17:22 JHN 17:23 +1 | none tested |
| SRC.NT.JA.JOHN.17.1-26 | 0237-1.4 retained | NOT δίδωμι[perf](A0=πατήρ, A1=κόσμος, A2=Ἰησοῦς)  in say:Ἰησοῦς | S10 JHN 17:9 JHN 17:10.1, S10 JHN 17:9 JHN 17:10.21 | describe@43017009013=individual |
| SRC.NT.JA.JOHN.17.1-26 | 0237-1.5 retained | εἰμί[pres](s=δόξα/ἐμός, παρά=πατήρ)  in say:Ἰησοῦς | S8 JHN 17:7 JHN 17:8.111, S24 JHN 17:24 +2 | none tested |
| SRC.NT.JA.JOHN.17.1-26 | 0237-1.6 retained | εἰμί[pres](s=ὅς, παρά=πατήρ)  in say:Ἰησοῦς | S8 JHN 17:7 JHN 17:8.112, S24 JHN 17:24 +1 | none tested |
| SRC.NT.JA.JOHN.17.1-26 | 0237-1.7 retained | ἐρωτάω[pres](A0=Ἰησοῦς, περί=ἔργον)  in say:Ἰησοῦς | S3 JHN 17:3 +1, S4 JHN 17:4 +2.1, S10 JHN 17:9 JHN 17:10.18, B-SAME | describe@43017009013=individual |
| SRC.NT.JA.JOHN.17.1-26 | 0237-1.8 retained | ἐρωτάω[pres](A0=Ἰησοῦς, περί=δόξα)  in say:Ἰησοῦς | S10 JHN 17:9 JHN 17:10.19, S23 JHN 17:22 JHN 17:23 +1 | describe@43017009013=individual |
| SRC.NT.JA.JOHN.17.1-26 | 0237-1.9 retained | ἐρωτάω[pres](A0=Ἰησοῦς, περί=δόξα/ἐμός)  in say:Ἰησοῦς | S10 JHN 17:9 JHN 17:10.50, S24 JHN 17:24 +2 | describe@43017009013=individual |
| SRC.NT.JA.JOHN.17.1-26 | 0237-1.10 retained | ἐρωτάω[pres](A0=Ἰησοῦς, περί=ὅς)  in say:Ἰησοῦς | S10 JHN 17:9 JHN 17:10.51, S24 JHN 17:24 +1 | describe@43017009013=individual |
| SRC.NT.JA.JOHN.17.1-26 | 0237-1.11 retained | NOT πιστεύω[-](A0=ὅς/δίδωμι/Ἰησοῦς, διά=λόγος/ὅς/δίδωμι/Ἰησοῦς, εἰς=Ἰησοῦς)  in say:Ἰησοῦς | S22 JHN 17:20 JHN 17:21.1, S22 JHN 17:20 JHN 17:21.27 | describe@43017020011=individual |
| SRC.NT.1COR.15.12-28 | 0273-1.1 retained | εἰμί[pres](A0=ἀνάστασις/νεκρός) | S2 1CO 15:13, S8 1CO 15:20, B-ARG-DROP | none tested |
| SRC.NT.1COR.15.12-28 | 0273-1.2 retained | ἐγείρω[pres](A1=νεκρός) | S4 1CO 15:16, S8 1CO 15:20, B-ARG-DROP | none tested |
| SRC.NT.PAUL.ROM.7.14-8.4 | 0318-1.1 retained | NOT κατεργάζομαι[-](A0=Παῦλος, A1=καλός)  in hold:_ | S8 ROM 7:18.1, S8 ROM 7:18.3 | none tested |
| SRC.NT.PAUL.GAL.6.1-10 | 0342-1.1 retained | ἔχω[fut](A0=ἀδελφός, A1=καύχημα, adv=μόνος, adv=τότε, εἰς=πνευματικός) | S1 GAL 6:1 +1, S4 GAL 6:4.11, B-SAME | none tested |
| SRC.NT.PAUL.GAL.6.1-10 | 0342-1.2 retained | ἔχω[fut](A0=πνευματικός, A1=καύχημα, adv=μόνος, adv=τότε, εἰς=ἀδελφός) | S1 GAL 6:1 +1, S4 GAL 6:4.11, B-SAME | none tested |
| SRC.NT.PAUL.COL.3.1-17 | 0352-1.1 retained | NOT εἰμί[pres](s=ἄνω, ἐπί=γῆ)  in must | S2 COL 3:2.1, S2 COL 3:2.4 | describe@51003002005=individual |
| SRC.SE1.GEN.19.1-14 | 0430-1.1 retained | סָבַב[past](A0=אִישׁ/סְדֹם, adv=מִן/נַעַר/+/עַד/זָקֵן, עַל=בַּיִת) | S4 GEN 19:4.2, S4 GEN 19:4 +1, B-SAME | survived tested switches |
| SRC.SE1.NUM.35.9-34 | 0466-1.1 retained | [UNTIL] NOT מוּת[fut](A0=נֶפֶשׁ)  //  עָמַד[-](A0=נֶפֶשׁ, לְ=פָּנֶה/עֵדָה, לְ=מִשְׁפָּט)  in say:יהוה > say:מֹשֶׁה | S4 NUM 35:12.9, S23 NUM 35:31 +1.1 | scope@040350120071=negated_universal, describe@040350120082=individual, time@040350120071=timeless |
| SRC.SE1.NUM.35.9-34 | 0466-1.2 retained | NOT מוּת[fut](A0=נֶפֶשׁ)  in say:יהוה > say:מֹשֶׁה | S4 NUM 35:12.9, S23 NUM 35:31 +1.1 | scope@040350120071=negated_universal, describe@040350120082=individual, time@040350120071=timeless |
| SRC.SE1.NUM.35.9-34 | 0466-1.3 retained | מוּת[fut](A1=נֶפֶשׁ)  in say:יהוה > say:מֹשֶׁה | S10 NUM 35:18.11, S23 NUM 35:31 +1.1 | survived tested switches |
| SRC.SE1.NUM.35.9-34 | 0466-1.4 retained | נָצַל[fut](A0=נֶפֶשׁ, AA=עֵדָה, מִן=יָד/גָּאַל/דָּם)  in say:יהוה > say:מֹשֶׁה | S17 NUM 35:25.8, S23 NUM 35:31 +1.1 | describe@040350250042=individual |
| SRC.SE1.NUM.35.9-34 | 0466-1.5 retained | נוּס[fut](A0=נֶפֶשׁ, adv=שָׁם ה, o=עִיר/מִקְלָט/רָצַח)  in say:יהוה > say:מֹשֶׁה | S18 NUM 35:26.8, S23 NUM 35:31 +1.1 | describe@040350260042=individual, time@040350260101=timeless |
| SRC.SE1.NUM.35.9-34 | 0466-1.6 retained | יָצָא[fut](A0=נֶפֶשׁ, adv=גְּבוּל/עִיר/מִקְלָט/רָצַח)  in say:יהוה > say:מֹשֶׁה | S18 NUM 35:26.8, S23 NUM 35:31 +1.1 | describe@040350260042=individual, time@040350260031=timeless |
| SRC.SE1.NUM.35.9-34 | 0466-1.7 retained | שׁוּב[fut](A0=נֶפֶשׁ, אֶל=אֶרֶץ/אֲחֻזָּה/רָצַח, אַחַר=מָוֶת/כֹּהֵן/גָּדוֹל)  in say:יהוה > say:מֹשֶׁה > must | S17 NUM 35:25.85, S20 NUM 35:28, S23 NUM 35:31 +1.1 | time@040350250172=past, link@040350280041=for, time@040350280041=timeless, describe@040350280142=individual, time@040350280131=timeless, force@040350280131=statement |
| SRC.SE2.JUDG.2.10-19 | 0481-1.1 retained | NOT שָׁמַע[past](A0=יִשְׂרָאֵל, אֶל=שָׁפַט) | S8 JDG 2:17.34, S10 JDG 2:19 +1 | scope@070020170051=negated_universal, describe@070020170031=individual |
| SRC.SE2.RUTH.2.1-16 | 0486-1.1 retained | אָמַר[past](A0=בֹּעַז, לְ=מוֹאָבִי) | S2 RUT 2:2 +1, S11 RUT 2:11.2, B-SAME | survived tested switches |
| SRC.SE2.RUTH.3.8-13 | 0487-1.1 retained | הָיָה[pres](p=טוֹב)  in say:אִישׁ | S6 RUT 3:13.3, S6 RUT 3:13.4 | none tested |
| SRC.SE4.ISA.44.9-20 | 0593-1.1 retained | NOT הָיָה[pres](s=שֶׁקֶר, בְּ=יָמִין/חָרָשׁ/עֵץ)  in say:חָרָשׁ/עֵץ | S9 ISA 44:17.6, S12 ISA 44:20.5 | question@=open |
| SRC.SE5.ZECH.3.1-10 | 0680-1.1 retained | אָמַר[past](A0=מַלְאָךְ, אֶל=כֹּהֵן/גָּדוֹל) | S1 ZEC 3:1 +2, S4 ZEC 3:4.48, B-SAME | time@380030040112=future |
| SRC.SE6.MATT.6.1-8.19-34 | 0692-1.1 retained | NOT εἰμί[fut](p=ὑποκριτής, s=μαθητής/Ἰησοῦς)  in say:@Jesus | S7 MAT 6:5.1, S11 MAT 6:7 +1 | force@40006005005=command |
| SRC.SE6.MATT.6.1-8.19-34 | 0692-1.2 retained | εἰσέρχομαι[-](A0=μαθητής/Ἰησοῦς, εἰς=ταμεῖον/μαθητής/Ἰησοῦς)  in say:@Jesus > must | S9 MAT 6:6.1, S11 MAT 6:7 +1 | none tested |
| SRC.SE6.MATT.13.1-23 | 0698-1.1 retained | ἐξέρχομαι[past](A0=ὁ/σπείρω)  in say:Ἰησοῦς | S3 MAT 13:3 +1.12, S4 MAT 13:4 MAT 13:5 MAT 13:6 MAT 13:7 MAT 13:8.19 | time@40013003009=timeless |
| SRC.SE6.LUKE.4.22-30 | 0726-1.1 retained | καθαρίζω[past](A1=Σύρος)  in say:Ἰησοῦς | S5 LUK 4:27.47, S5 LUK 4:27 +2, B-SAME | survived tested switches |

## Interpretation review

* 0028 The list distributes negative predication within the description of Leviathan. Check the scope alternative and the roles of the listed implements.
* 0031 Darkness is treated as a participant by a shared predicate. This depends on how the closing nominal phrase is supplied.
* 0038 The separate clauses about building and planting combine with negative coordination to exclude another beneficiary in the speaker's account.
* 0050 The contrast excludes a household heir under the default referent assignment. The specific identity comes from that assignment.
* 0069 The universal term can itself be treated as work. The resulting class exclusion is a grounding artifact, unsuitable as a lexical claim.
* 0110 An abstract time is treated as a concrete participant. Do not infer a new event from this identification.
* 0126 The scope of the shepherds' omissions and the later self-directed feeding depend on the selected participants.
* 0169 Opposed movements toward the light give an exclusion within the reported account. It depends on holding the actors and predicates fixed.
* 0222 A negative belief conclusion within a reported exchange depends on identifying the addressees across sentences.
* 0235 Coming and announcing are related within the discourse. Check whether the reported object is the announced content or a co-referential person.
* 0237 The range of what is given is broader than the intended group of persons on some readings. Results about praying for work, glory or a relative pronoun are domain warnings.
* 0273 The denial conditional and the assertion of raising force the two resurrection predicates under the selected time and argument rules.
* 0318 The opposed infinitives distinguish willing and accomplishing. The result stays inside the embedded account.
* 0342 Contrasting comparison with another person yields instances under the selected referents. The precise comparison partners are uncertain.
* 0352 Location contrast within obligation is not a geographical finding.
* 0430 An instance of the surrounding group is extracted from the coordinated description.
* 0466 Shared homicide terms connect protections, sanctions and return rules. Legal cases and times can differ. Distinct subject and patient roles do not establish simultaneous opposed outcomes for one person.
* 0481 The repeated cycle supports a negative hearing predicate with collective identity held fixed.
* 0486 Speech to a named participant is recovered through a designation. This depends on co-reference.
* 0487 The positive predication depends on whether the expression names a person or evaluates an action.
* 0593 Interrogative and negative scope in reported speech make the polarity a poor independent factual inference.
* 0680 A speaking participant and addressee are linked through designations in the vision.
* 0692 Keep the speaker and modal scopes. The advice does not predict the future conduct of the hearers.
* 0698 The event belongs to the comparison in the speaker's account.
* 0726 The named exception yields an instance of cleansing within the reported discourse.

## Held-out observations

The rate beside each hit count is the share of unmarked verses that pass the same test.

| Language | Test | Previous | Current |
| :-- | :-- | :-- | :-- |
| grc | read as a question | 101/109 (8.74%) | 101/109 (8.74%) |
| grc | a rhetorical reading is offered | 81/109 (7.49%) | 81/109 (7.49%) |
| grc | a future reading of a past or present form is offered | 0/29 (4.20%) | 0/29 (4.20%) |
| grc | the future reading is the one taken | 0/29 (0.00%) | 0/29 (0.00%) |
| grc | read with a condition | 14/25 (11.99%) | 14/25 (11.99%) |
| grc | two negatives are kept | 14/32 (10.53%) | 14/32 (10.40%) |
| grc | read as a command or wish | 20/21 (21.11%) | 20/21 (21.11%) |
| grc | a saying inside a saying | 34/39 (18.32%) | 34/39 (18.32%) |
| hbo | read as a question | 203/243 (8.39%) | 203/243 (8.39%) |
| hbo | a rhetorical reading is offered | 170/243 (6.99%) | 170/243 (6.99%) |
| hbo | a future reading of a past or present form is offered | 4/6 (41.91%) | 4/6 (41.91%) |
| hbo | the future reading is the one taken | 2/6 (6.70%) | 2/6 (6.70%) |
| hbo | read with a condition | 6/14 (6.03%) | 6/14 (6.03%) |
| hbo | two negatives are kept | 12/28 (11.25%) | 12/28 (11.25%) |
| hbo | read as a command or wish | 4/6 (36.71%) | 4/6 (36.71%) |
| hbo | a saying inside a saying | 13/13 (17.93%) | 13/13 (17.93%) |

### Septuagint agreement

* qatal moved from 95.43% of 2055 to 95.43% of 2055
* wayyiqtol moved from 98.36% of 1767 to 98.36% of 1767
* yiqtol moved from 79.93% of 1395 to 79.93% of 1395
* weqatal moved from 93.22% of 634 to 93.22% of 634

## Positive discourse steps

* SRC.NT.SYN.MATT.7.15-23 0178-1 step 1, therefore S7 MAT 7:20
* SRC.SE5.AMOS.3.1-8 0648-1 step 1, for S6 AMO 3:6
* SRC.SE6.LUKE.22.35-38 0738-1 step 1, for S3 LUK 22:36
* SRC.SE8.2COR.2.5-11 0805-1 step 3, for S5 2CO 2:10

## Conflicting initial groundings

None.

| Source | Initial conflicting support | Diagnosis |
| :-- | :-- | :-- |

## Withdrawn initial results

None.


## All residual coverage gaps

2115 token occurrences across 688 sentence occurrences, 2088 distinct token IDs. A repeated source or overlapping block can count a sentence twice. Nested drop counts can also overlap. The kernel checks only the retained grounding. Blank predicates and unsupported groups require linguistic review.

| Source | Sentence | Tokens | Reported construction | Token IDs |
| :-- | :-- | :-- | :-- | :-- |
| SRC.CC.1TIM.1.8-11 | S1 1TI 1:8 1TI 1:9 1TI 1:10 1TI 1:11 | 18 | note clause without a predicate (18) | 54001009008, 54001009010, 54001009011, 54001009012, 54001009013, 54001009014, 54001009015, 54001009016, 54001009017, 54001009018, 54001009019, 54001009020, 54001009021, 54001010001, 54001010002, 54001010003, 54001010004, 54001010005 |
| SRC.CC.2KGS.22.8-13 | S6 2KI 22:13 | 1 | group cl:ppCL < w:prep/ (1) | 120220130241 |
| SRC.CC.ECCL.9.11-12 | S2 ECC 9:12 | 17 | note clause without a predicate (17) | 210090120081, 210090120081ה, 210090120082, 210090120091, 210090120092, 210090120101, 210090120102, 210090120111, 210090120121, 210090120122, 210090120122ה, 210090120123, 210090120131, 210090120132, 210090120141, 210090120141ה, 210090120142 |
| SRC.CC.OBAD.1.10-15 | S2 OBA 1:11 | 2 | clause cl:V-S-PP < pp:PpPp/pp (2) | 310010110031, 310010110032 |
| SRC.CC.PS.73.1-17 | S11 PSA 73:11 | 1 | clause cl:ADV-V-S < w:ij.interrogative/adv (1) | 190730110021 |
| SRC.CC.PS.73.1-17 | S15 PSA 73:15 | 1 | clause cl:V-PP < w:prep/pp (1) | 190730150041 |
| SRC.CC.PS.73.1-17 | S17 PSA 73:17 | 1 | group cl:ppCL < w:prep/ (1) | 190730170011 |
| SRC.CC.ROM.13.1-7 | S13 ROM 13:7 | 20 | note clause without a predicate (5), note clause without a predicate (5), note clause without a predicate (5), note clause without a predicate (5) | 45013007005, 45013007006, 45013007007, 45013007008, 45013007009, 45013007010, 45013007011, 45013007012, 45013007013, 45013007014, 45013007015, 45013007016, 45013007017, 45013007018, 45013007019, 45013007020, 45013007021, 45013007022, 45013007023, 45013007024 |
| SRC.NT.1COR.15.12-28 | S17 1CO 15:27 | 6 | note clause without a predicate (6) | 46015027016, 46015027017, 46015027018, 46015027019, 46015027020, 46015027021 |
| SRC.NT.1COR.15.35-54 | S3 1CO 15:37 | 5 | group cl:ClCl2 < w:noun.common/ (1), group cl:ClCl2 < :/ (4) | 46015037015, 46015037016, 46015037017, 46015037018, 46015037019 |
| SRC.NT.1JOHN.4.1-6 | S1 1JN 4:1 | 1 | group cl:PtclCL < w:ptcl/ (1) | 62004001010 |
| SRC.NT.1JOHN.4.1-6 | S5 1JN 4:4 | 5 | group cl:CLaCL < :/ (5) | 62004004016, 62004004017, 62004004018, 62004004019, 62004004020 |
| SRC.NT.1PET.4.12-19 | S3 1PE 4:15 1PE 4:16 1PE 4:17 | 2 | note clause without a predicate (2) | 60004016003, 60004016004 |
| SRC.NT.1TIM.4.10 | S1 1TI 4:10 | 1 | phrase : < w:verb/ (1) | 54004010006 |
| SRC.NT.1TIM.5.19-21 | S1 1TI 5:19 | 6 | group cl:AdvpCL < w:adv/ (1), note clause without a predicate (5) | 54005019006, 54005019009, 54005019010, 54005019011, 54005019012, 54005019013 |
| SRC.NT.2COR.1.3-11 | S2 2CO 1:6 | 6 | group cl:ClCl2 < w:prep/ (1), group cl:ClCl2 < np:DetNP/ (5) | 47001006004, 47001006005, 47001006006, 47001006007, 47001006008, 47001006009 |
| SRC.NT.2COR.1.3-11 | S3 2CO 1:6 | 15 | group cl:ClCl2 < w:prep/ (1), group cl:ClCl2 < np:Np-Appos/ (14) | 47001006012, 47001006013, 47001006014, 47001006015, 47001006016, 47001006017, 47001006018, 47001006019, 47001006020, 47001006021, 47001006022, 47001006023, 47001006024, 47001006025, 47001006026 |
| SRC.NT.2COR.1.3-11 | S4 2CO 1:7 | 3 | note clause without a predicate (3) | 47001007016, 47001007017, 47001007018 |
| SRC.NT.2COR.1.3-11 | S5 2CO 1:8 | 3 | clause cl:V-S-ADV < np:AdvpNp/adv (3) | 47001008025, 47001008026, 47001008027 |
| SRC.NT.2COR.12.7-10 | S2 2CO 12:7 | 1 | group cl:ClCl < w:noun.proper/ (1) | 47012007016 |
| SRC.NT.2COR.5.1-10 | S3 2CO 5:4 | 2 | phrase :notVPbutVP < w:verb/ (1), phrase :notVPbutVP < w:verb/ (1) | 47005004014, 47005004016 |
| SRC.NT.2COR.5.1-10 | S6 2CO 5:9 | 4 | clause cl:ADV-V-ADV-O < vp:EitherOrVp/adv (4) | 47005009004, 47005009005, 47005009006, 47005009007 |
| SRC.NT.2COR.5.1-10 | S7 2CO 5:10 | 4 | clause cl:ClCl < cl:aCLaCL/ (4) | 47005010022, 47005010023, 47005010024, 47005010025 |
| SRC.NT.ACTS.1.3 | S1 ACT 1:1 ACT 1:2 ACT 1:3 | 2 | phrase : < w:verb/ (1), phrase : < w:verb/ (1) | 44001001014, 44001001017 |
| SRC.NT.ACTS.15.1-29 | S14 ACT 15:15 ACT 15:16 ACT 15:17 ACT 15:18 | 12 | clause cl:ClCl < np:AdvpNp/ (12) | 44015017010, 44015017011, 44015017012, 44015017013, 44015017014, 44015017015, 44015017016, 44015017017, 44015017018, 44015017019, 44015017020, 44015017021 |
| SRC.NT.ACTS.17.22-31 | S5 ACT 17:26 ACT 17:27 | 2 | group cl:PtclCL < w:ptcl/ (1), group cl:PtclCL < w:ptcl/ (1) | 44017027005, 44017027004 |
| SRC.NT.ACTS.17.22-31 | S6 ACT 17:28 | 2 | phrase : < w:verb/ (1), phrase : < w:verb/ (1) | 44017028006, 44017028008 |
| SRC.NT.ACTS.17.22-31 | S8 ACT 17:30 ACT 17:31 | 2 | clause cl:ClCl < w:det/adv (2) | 44017030010, 44017030011 |
| SRC.NT.ACTS.2.22-36 | S6 ACT 2:29 | 2 | phrase : < w:verb/ (1), phrase : < w:verb/ (1) | 44002029015, 44002029017 |
| SRC.NT.ACTS.2.22-36 | S9 ACT 2:33 | 1 | phrase : < w:verb/ (1) | 44002033024 |
| SRC.NT.ACTS.3.21 | S1 ACT 3:19 ACT 3:20 ACT 3:21 | 1 | phrase : < w:verb/ (1) | 44003019004 |
| SRC.NT.CR.1JOHN.1.1-9 | S3 1JN 1:3 | 1 | phrase : < w:verb/ (1) | 62001003004 |
| SRC.NT.CR.1JOHN.2.2 | S1 1JN 2:2 | 12 | group cl:CLaCL < :/ (12) | 62002002013, 62002002009, 62002002010, 62002002011, 62002002012, 62002002014, 62002002015, 62002002016, 62002002017, 62002002018, 62002002019, 62002002020 |
| SRC.NT.CR.1JOHN.4.7-21 | S11 1JN 4:16 | 1 | phrase : < w:verb/ (1) | 62004016005 |
| SRC.NT.CR.1JOHN.4.7-21 | S9 1JN 4:14 | 1 | phrase : < w:verb/ (1) | 62004014005 |
| SRC.NT.CR.1PET.1.18-21 | S1 1PE 1:17 1PE 1:18 1PE 1:19 1PE 1:20 1PE 1:21 | 2 | group cl:ClCl < w:adj/ (1), group cl:ClCl < w:noun.common/ (1) | 60001019002, 60001019003 |
| SRC.NT.CR.1PET.3.18-22 | S1 1PE 3:17 1PE 3:18 | 2 | group cl:ClCl < :/ (2) | 60003017011, 60003017012 |
| SRC.NT.CR.HEB.13.1-8 | S9 HEB 13:8 | 4 | group cl:CLaCL < :/ (4) | 58013008008, 58013008009, 58013008010, 58013008011 |
| SRC.NT.CR.HEB.2.9-18 | S5 HEB 2:13 | 1 | group :ClCl < w:adv/adv (1) | 58002013002 |
| SRC.NT.CR.HEB.2.9-18 | S8 HEB 2:16 | 1 | group cl:PtclCL < w:ptcl/ (1) | 58002016003 |
| SRC.NT.CR.HEB.6.4-8 | S1 HEB 6:4 HEB 6:5 HEB 6:6 | 4 | group cl:Conj5CL < :/ (2), group cl:CLaCL < :/ (2) | 58006006001, 58006006002, 58006006013, 58006006014 |
| SRC.NT.CR.HEB.6.4-8 | S2 HEB 6:7 HEB 6:8 | 3 | group cl:ClCl < :/ (3) | 58006008007, 58006008008, 58006008009 |
| SRC.NT.CR.HEB.7.23-28 | S3 HEB 7:26 HEB 7:27 | 3 | group :AdjpAdjpAdjpAdjp < w:adj/ (1), group :AdjpAdjpAdjpAdjp < w:adj/ (1), group :AdjpAdjpAdjpAdjp < w:adj/ (1) | 58007026007, 58007026008, 58007026009 |
| SRC.NT.CR.JAS.3.1-18 | S13 JAS 3:11 | 1 | group cl:PtclCL < w:ptcl/ (1) | 59003011001 |
| SRC.NT.CR.JAS.3.1-18 | S20 JAS 3:16 | 1 | clause cl:P-S < w:conj/p (1) | 59003016001 |
| SRC.NT.CR.JAS.3.1-18 | S21 JAS 3:17 | 1 | clause cl:S-ADV-ADV-P-VC < w:conj/adv (1) | 59003017006 |
| SRC.NT.CR.JAS.3.1-18 | S3 JAS 3:2 | 1 | group cl:AdjpCL < w:adj/ (1) | 59003002014 |
| SRC.NT.CR.JAS.3.1-18 | S5 JAS 3:4 | 1 | clause cl:ADV-S-V < w:conj/adv (1) | 59003004016 |
| SRC.NT.CR.JAS.3.1-18 | S9 JAS 3:7 JAS 3:8 | 1 | phrase : < w:verb/ (1) | 59003007014 |
| SRC.NT.CR.JUDE.22-23 | S1 JUD 1:22 JUD 1:23 | 19 | group cl:aCLaCLaCL < :/ (6), group cl:aCLaCLaCL < :/ (13) | 65001023002, 65001023001, 65001023003, 65001023004, 65001023005, 65001023006, 65001023008, 65001023007, 65001023009, 65001023010, 65001023011, 65001023012, 65001023013, 65001023014, 65001023015, 65001023016, 65001023017, 65001023018, 65001023019 |
| SRC.NT.CR.REV.13.1-18 | S19 REV 13:15 | 1 | clause cl:ADV-V-S < w:conj/adv (1) | 66013015011 |
| SRC.NT.CR.REV.18.1-24 | S11 REV 18:15 REV 18:16 REV 18:17 | 4 | clause cl:CLaCL < :/ (2), group cl:ClCl < w:ptcl/aux (1), group cl:ClCl < w:intj/aux (1) | 66018015018, 66018015019, 66018016002, 66018016003 |
| SRC.NT.CR.REV.18.1-24 | S13 REV 18:19 | 4 | clause cl:CLaCL < :/ (2), group cl:ClCl < w:ptcl/aux (1), group cl:ClCl < w:intj/aux (1) | 66018019011, 66018019012, 66018019014, 66018019015 |
| SRC.NT.CR.REV.18.1-24 | S8 REV 18:9 REV 18:10 | 3 | phrase : < w:verb/ (1), group cl:ClCl < w:ptcl/aux (1), group cl:ClCl < w:intj/aux (1) | 66018009004, 66018010011, 66018010012 |
| SRC.NT.CR.REV.18.1-24 | S9 REV 18:11 REV 18:12 REV 18:13 | 1 | phrase : < w:verb/ (1) | 66018011008 |
| SRC.NT.CR.REV.19.11-16 | S1 REV 19:11 | 1 | phrase : < w:verb/ (1) | 66019011024 |
| SRC.NT.CR.REV.3.19-20 | S1 REV 3:19 | 1 | phrase : < w:verb/ (1) | 66003019007 |
| SRC.NT.CR.REV.4.8-11 | S3 REV 4:9 REV 4:10 REV 4:11 | 1 | phrase : < w:verb/ (1) | 66004011030 |
| SRC.NT.EPH.5.21-6.9 | S13 EPH 6:5 EPH 6:6 EPH 6:7 EPH 6:8 | 17 | group cl:ClCl < w:prep/ (1), group cl:ClCl < w:noun.common/ (1), group cl:ClCl2 < np:CL-NP/aux (5), group cl:ClCl2 < cl:aCLaCL/ (4), note clause without a predicate (1), note clause without a predicate (2), note clause without a predicate (2), note clause without a predicate (1) | 49006006002, 49006006003, 49006008005, 49006008004, 49006008003, 49006008006, 49006008007, 49006008012, 49006008013, 49006008014, 49006008015, 49006006005, 49006006008, 49006006009, 49006007005, 49006007006, 49006007009 |
| SRC.NT.EPH.5.21-6.9 | S2 EPH 5:22 EPH 5:23 | 5 | group cl:ClCl < w:det/ (1), group cl:ClCl < np:AdjpNp/ (2), note clause without a predicate (2) | 49005022003, 49005022004, 49005022005, 49005022007, 49005022008 |
| SRC.NT.EPH.5.21-6.9 | S6 EPH 5:28 EPH 5:29 EPH 5:30 | 1 | phrase : < w:verb/ (1) | 49005029011 |
| SRC.NT.EPH.5.21-6.9 | S9 EPH 5:33 | 7 | article-clause cl:ClCl < w:noun.common/ (1), group cl:CLaCL < :/ (7) | 49005033016, 49005033015, 49005033017, 49005033018, 49005033019, 49005033020, 49005033021 |
| SRC.NT.HEB.10.26-31 | S1 HEB 10:26 HEB 10:27 | 12 | group cl:ClCl2 < :/ (12) | 58010027002, 58010027001, 58010027003, 58010027004, 58010027005, 58010027006, 58010027008, 58010027007, 58010027010, 58010027009, 58010027011, 58010027012 |
| SRC.NT.HEB.10.26-31 | S4 HEB 10:30 | 1 | group :ClCl < w:adv/adv (1) | 58010030010 |
| SRC.NT.JA.ACTS.10.34-43 | S2 ACT 10:36 ACT 10:37 ACT 10:38 | 47 | group cl:ClCl < np:DetNP/ (17), group cl:ClCl < np:NP-CL/ (30) | 44010037003, 44010037005, 44010037004, 44010037006, 44010037007, 44010037008, 44010037009, 44010037010, 44010037011, 44010037012, 44010037013, 44010037014, 44010037015, 44010037016, 44010037017, 44010037018, 44010037019, 44010038001, 44010038002, 44010038003, 44010038004, 44010038005, 44010038006, 44010038007, 44010038008, 44010038009, 44010038010, 44010038011, 44010038012, 44010038013, 44010038014, 44010038015, 44010038016, 44010038017, 44010038018, 44010038019, 44010038020, 44010038021, 44010038022, 44010038023, 44010038024, 44010038025, 44010038026, 44010038027, 44010038028, 44010038029, 44010038030 |
| SRC.NT.JA.ACTS.10.34-43 | S4 ACT 10:40 ACT 10:41 | 1 | phrase : < w:verb/ (1) | 44010041016 |
| SRC.NT.JA.ACTS.11.17-18 | S1 ACT 11:17 | 1 | group cl:AdjpCL < w:adj/ (1) | 44011017022 |
| SRC.NT.JA.ACTS.14.15-17 | S3 ACT 14:17 | 4 | group cl:CLaCL < :/ (3), group :ClClCl < w:verb/v (1) | 44014017011, 44014017012, 44014017013, 44014017006 |
| SRC.NT.JA.ACTS.16.14-15 | S2 ACT 16:15 | 4 | clause cl:CLaCL < :/ (4) | 44016015004, 44016015005, 44016015006, 44016015007 |
| SRC.NT.JA.ACTS.17.11 | S1 ACT 17:11 | 1 | group cl:PtclCL < w:ptcl/ (1) | 44017011021 |
| SRC.NT.JA.ACTS.17.26-27 | S1 ACT 17:26 ACT 17:27 | 2 | group cl:PtclCL < w:ptcl/ (1), group cl:PtclCL < w:ptcl/ (1) | 44017027005, 44017027004 |
| SRC.NT.JA.ACTS.18.24-28 | S2 ACT 18:25 | 1 | phrase : < w:verb/ (1) | 44018025014 |
| SRC.NT.JA.ACTS.20.17-35 | S11 ACT 20:32 | 2 | clause cl:ADV-V-O-IO < w:det/adv (2) | 44020032002, 44020032003 |
| SRC.NT.JA.ACTS.20.17-35 | S4 ACT 20:22 ACT 20:23 | 1 | group :ClCl2 < w:adv/adv (1) | 44020022002 |
| SRC.NT.JA.ACTS.20.17-35 | S6 ACT 20:25 | 1 | group :ClCl2 < w:adv/adv (1) | 44020025002 |
| SRC.NT.JA.ACTS.4.19-20 | S1 ACT 4:19 ACT 4:20 | 4 | group cl:CLaCL < :/ (3), phrase : < w:verb/ (1) | 44004019019, 44004019020, 44004019021, 44004020008 |
| SRC.NT.JA.ACTS.5.29 | S1 ACT 5:29 | 2 | group cl:CLaCL < :/ (2) | 44005029012, 44005029013 |
| SRC.NT.JA.ACTS.9.1-19 | S9 ACT 9:9 | 1 | phrase : < w:verb/ (1) | 44009009011 |
| SRC.NT.JA.JOHN.13.1-17 | S9 JHN 13:9 | 4 | note clause without a predicate (4) | 43013009007, 43013009008, 43013009009, 43013009010 |
| SRC.NT.JA.JOHN.14.15-28 | S12 JHN 14:24 | 5 | group cl:CLaCL < :/ (5) | 43014024018, 43014024019, 43014024020, 43014024021, 43014024022 |
| SRC.NT.JA.JOHN.16.7-15 | S3 JHN 16:9 JHN 16:10 JHN 16:11 | 6 | group cl:ClCl < w:prep/ (1), group cl:ClCl < w:noun.common/ (1), group cl:ClCl < w:prep/ (1), group cl:ClCl < w:noun.common/ (1), group cl:ClCl < w:prep/ (1), group cl:ClCl < w:noun.common/ (1) | 43016009001, 43016009002, 43016010001, 43016010002, 43016011001, 43016011003 |
| SRC.NT.JA.JOHN.17.1-26 | S24 JHN 17:24 | 1 | clause cl:P-VC-S < w:conj/p (1) | 43017024007 |
| SRC.NT.JA.JOHN.2.1-11 | S11 JHN 2:9 JHN 2:10 | 2 | group cl:ClCl2 < w:det/ (1), group cl:ClCl2 < w:adj/ (1) | 43002010014, 43002010015 |
| SRC.NT.JA.JOHN.21.15-19 | S11 JHN 21:18 | 2 | clause cl:ADV-V < w:conj/adv (1), clause cl:ADV-ADV-V < w:conj/adv (1) | 43021018012, 43021018027 |
| SRC.NT.JA.JOHN.21.15-19 | S2 JHN 21:15 | 1 | clause cl:ClCl2 < w:ptcl/aux (1) | 43021015018 |
| SRC.NT.JA.JOHN.21.15-19 | S5 JHN 21:16 | 1 | clause cl:ClCl2 < w:ptcl/aux (1) | 43021016011 |
| SRC.NT.JA.JOHN.3.3-8 | S6 JHN 3:8 | 1 | clause cl:ADV-V < w:conj/adv (1) | 43003008003 |
| SRC.NT.JA.JOHN.5.31-47 | S5 JHN 5:35 | 2 | clause cl:CLaCL < :/ (2) | 43005035007, 43005035008 |
| SRC.NT.JA.JOHN.9.1-7 | S3 JHN 9:3 | 4 | group cl:aCLaCL < :/ (4) | 43009003006, 43009003007, 43009003008, 43009003009 |
| SRC.NT.JAS.5.1-6 | S8 JAS 5:6 | 2 | phrase :VpVp < w:verb/ (1), phrase :VpVp < w:verb/ (1) | 59005006001, 59005006002 |
| SRC.NT.JOHN.10.28-38 | S6 JHN 10:33 | 3 | group cl:CLaCL < :/ (3) | 43010033011, 43010033012, 43010033013 |
| SRC.NT.JOHN.20.1-31 | S22 JHN 20:19 | 1 | clause cl:P-VC-S < w:conj/p (1) | 43020019014 |
| SRC.NT.JOHN.20.1-31 | S34 JHN 20:29 | 2 | group cl:CLaCL < :/ (2) | 43020029013, 43020029014 |
| SRC.NT.JOHN.3.16-21 | S5 JHN 3:19 | 3 | group cl:ClCl < :/ (3) | 43003019020, 43003019021, 43003019022 |
| SRC.NT.LUKE.10.25-37 | S3 LUK 10:27 | 6 | article-clause cl:ClCl < np:NPofNP/ (2), group cl:CLaCL < :/ (6) | 42010027033, 42010027034, 42010027035, 42010027036, 42010027037, 42010027038 |
| SRC.NT.LUKE.10.25-37 | S8 LUK 10:32 | 2 | group cl:CLaCL < :/ (2) | 42010032009, 42010032010 |
| SRC.NT.LUKE.16.19-31 | S13 LUK 16:30 | 1 | group :ClCl2 < w:adv/adv (1) | 42016030004 |
| SRC.NT.LUKE.16.19-31 | S6 LUK 16:23 | 6 | group cl:CLaCL < :/ (6) | 42016023016, 42016023017, 42016023018, 42016023019, 42016023020, 42016023021 |
| SRC.NT.LUKE.17.1-4 | S1 LUK 17:1 | 3 | clause cl:S-IO < cl:ADV-V/io (3) | 42017001016, 42017001017, 42017001018 |
| SRC.NT.LUKE.24.36-43 | S7 LUK 24:41 | 2 | group cl:CLaCL < :/ (2) | 42024041008, 42024041009 |
| SRC.NT.MATT.25.31-40 | S5 MAT 25:37 MAT 25:38 MAT 25:39 | 6 | group cl:AdvpCL < w:adv/ (1), group cl:AdvpCL < w:adv/ (1), clause cl:Conj2P < :/ (3), group cl:AdvpCL < w:adv/ (1) | 40025037008, 40025038001, 40025039006, 40025039007, 40025039008, 40025039001 |
| SRC.NT.MATT.25.41-46 | S3 MAT 25:44 | 12 | clause cl:Conj6P < :/ (2), clause cl:Conj6P < :/ (2), clause cl:Conj6P < :/ (2), clause cl:Conj6P < :/ (2), clause cl:Conj6P < :/ (3), group cl:ClCl2 < w:adv/ (1) | 40025044011, 40025044012, 40025044013, 40025044014, 40025044015, 40025044016, 40025044017, 40025044018, 40025044019, 40025044020, 40025044021, 40025044007 |
| SRC.NT.MATT.5.3-48 | S27 MAT 5:23 MAT 5:24 | 1 | clause cl:ClCl < w:conj/adv (1) | 40005023010 |
| SRC.NT.MATT.5.3-48 | S40 MAT 5:34 MAT 5:35 MAT 5:36 | 3 | group cl:ClCl < w:prep/ (1), group cl:ClCl < w:prep/ (1), group cl:ClCl < w:prep/ (1) | 40005034009, 40005035002, 40005035012 |
| SRC.NT.MATT.5.3-48 | S43 MAT 5:38 | 6 | note clause without a predicate (3), note clause without a predicate (3) | 40005038004, 40005038005, 40005038006, 40005038008, 40005038009, 40005038010 |
| SRC.NT.PAUL.1COR.1.18-31 | S8 1CO 1:23 1CO 1:24 1CO 1:25 | 17 | note clause without a predicate (2), note clause without a predicate (2), note clause without a predicate (13) | 46001023006, 46001023008, 46001023009, 46001023011, 46001024001, 46001024003, 46001024004, 46001024006, 46001024005, 46001024007, 46001024008, 46001024009, 46001024010, 46001024011, 46001024012, 46001024013, 46001024014 |
| SRC.NT.PAUL.1COR.11.17-34 | S11 1CO 11:25 | 1 | group cl:AdvpCL < w:adv/ (1) | 46011025001 |
| SRC.NT.PAUL.1COR.11.17-34 | S15 1CO 11:29 | 1 | phrase : < w:verb/ (1) | 46011029010 |
| SRC.NT.PAUL.1COR.11.17-34 | S2 1CO 11:18 | 1 | group cl:AdvpCL < w:adj/ (1) | 46011018001 |
| SRC.NT.PAUL.1COR.11.17-34 | S4 1CO 11:20 1CO 11:21 | 7 | group cl:CLaCL < :/ (7) | 46011021010, 46011021012, 46011021011, 46011021013, 46011021015, 46011021014, 46011021016 |
| SRC.NT.PAUL.1COR.11.17-34 | S5 1CO 11:22 | 1 | phrase : < w:verb/ (1) | 46011022010 |
| SRC.NT.PAUL.1COR.13.1-11 | S7 1CO 13:8 | 3 | note clause without a predicate (1), note clause without a predicate (1), note clause without a predicate (1) | 46013008007, 46013008010, 46013008013 |
| SRC.NT.PAUL.1COR.14.26-40 | S4 1CO 14:27 | 9 | note clause without a predicate (9) | 46014027005, 46014027006, 46014027007, 46014027008, 46014027009, 46014027010, 46014027011, 46014027012, 46014027013 |
| SRC.NT.PAUL.1COR.4.1-5 | S1 1CO 4:1 | 6 | note clause without a predicate (6) | 46004001006, 46004001007, 46004001008, 46004001009, 46004001010, 46004001011 |
| SRC.NT.PAUL.1COR.8.1-5.7-13 | S5 1CO 8:9 | 1 | group cl:PtclCL < w:adv/ (1) | 46008009004 |
| SRC.NT.PAUL.1THESS.4.13-18 | S2 1TH 4:14 | 1 | phrase : < w:verb/ (1) | 52004014008 |
| SRC.NT.PAUL.1TIM.3.1-13 | S7 1TI 3:8 1TI 3:9 | 5 | group :AdjpAdjpAdjpAdjpAdjp < w:adj/ (1), group :AdjpAdjpAdjpAdjpAdjp < adjp:AdvpAdjp/ (2), group :AdjpAdjpAdjpAdjpAdjp < adjp:AdvpAdjp/ (2) | 54003008003, 54003008004, 54003008005, 54003008010, 54003008011 |
| SRC.NT.PAUL.2COR.11.23-33 | S3 2CO 11:23 | 8 | note clause without a predicate (2), note clause without a predicate (2), note clause without a predicate (2), note clause without a predicate (2) | 47011023008, 47011023009, 47011023011, 47011023012, 47011023014, 47011023015, 47011023017, 47011023018 |
| SRC.NT.PAUL.2COR.11.23-33 | S5 2CO 11:26 2CO 11:27 | 7 | note clause without a predicate (2), note clause without a predicate (2), note clause without a predicate (3) | 47011026003, 47011026004, 47011026005, 47011026006, 47011027001, 47011027002, 47011027003 |
| SRC.NT.PAUL.2COR.13.1-5 | S3 2CO 13:2 2CO 13:3 | 4 | phrase : < w:verb/ (1), clause cl:V-ADV < pp:PrepNp/adv (3) | 47013002003, 47013002020, 47013002021, 47013002022 |
| SRC.NT.PAUL.2COR.13.1-5 | S6 2CO 13:5 | 3 | group cl:PtclCL < w:ptcl/ (1), clause cl:ClCl < cl:O-V/err__subordinated simple cl., parent rule: ClCl head rule: ClCl subord. rule: O-V id: parent has projecting verb: false470130050010090 (2) | 47013005003, 47013005008, 47013005009 |
| SRC.NT.PAUL.2COR.13.1-5 | S8 2CO 13:5 | 1 | group cl:PtclCL < w:ptcl/ (1) | 47013005020 |
| SRC.NT.PAUL.2COR.3.17-18.4.4-18 | S2 2CO 4:5 2CO 4:6 | 8 | note clause without a predicate (3), note clause without a predicate (5) | 47004005006, 47004005007, 47004005008, 47004005009, 47004005011, 47004005012, 47004005013, 47004005014 |
| SRC.NT.PAUL.2COR.8.1-15 | S10 2CO 8:13 2CO 8:14 | 2 | note clause without a predicate (2) | 47008013009, 47008013010 |
| SRC.NT.PAUL.2COR.8.1-15 | S11 2CO 8:15 | 6 | fragment cl:DetCL < w:det/ (1), fragment cl:DetCL < w:det/ (1), note clause without a predicate (2), note clause without a predicate (2) | 47008015003, 47008015009, 47008015004, 47008015005, 47008015010, 47008015011 |
| SRC.NT.PAUL.2COR.8.1-15 | S2 2CO 8:3 2CO 8:4 2CO 8:5 2CO 8:6 | 7 | group cl:ClCl < w:adv/adv (1), note clause without a predicate (6) | 47008005002, 47008003002, 47008003003, 47008003005, 47008003006, 47008003007, 47008003008 |
| SRC.NT.PAUL.2COR.8.1-15 | S7 2CO 8:10 | 3 | phrase :notNPbutNP < np:AdvpNp/ (3) | 47008010016, 47008010017, 47008010018 |
| SRC.NT.PAUL.2COR.8.1-15 | S8 2CO 8:11 | 10 | group cl:ClCl2 < w:adv/adv (1), group cl:ClCl2 < np:AdvpNp/s (6), clause cl:ClCl < np:AdvpNp/o (3) | 47008011013, 47008011014, 47008011015, 47008011016, 47008011017, 47008011018, 47008011019, 47008011003, 47008011004, 47008011005 |
| SRC.NT.PAUL.2COR.8.1-15 | S9 2CO 8:12 | 1 | group cl:ClCl < w:adv/adv (1) | 47008012010 |
| SRC.NT.PAUL.2TIM.3.14-17 | S1 2TI 3:14 2TI 3:15 | 1 | phrase : < w:verb/ (1) | 55003014008 |
| SRC.NT.PAUL.COL.3.1-17 | S10 COL 3:14 | 10 | note clause without a predicate (10) | 51003014001, 51003014002, 51003014004, 51003014005, 51003014006, 51003014007, 51003014008, 51003014009, 51003014010, 51003014011 |
| SRC.NT.PAUL.COL.3.1-17 | S14 COL 3:17 | 5 | note clause without a predicate (5) | 51003017012, 51003017013, 51003017014, 51003017015, 51003017016 |
| SRC.NT.PAUL.EPH.2.1-22 | S8 EPH 2:11 EPH 2:12 | 15 | note clause without a predicate (15) | 49002011005, 49002011006, 49002011007, 49002011008, 49002011009, 49002011010, 49002011011, 49002011012, 49002011013, 49002011014, 49002011015, 49002011016, 49002011017, 49002011018, 49002011019 |
| SRC.NT.PAUL.EPH.3.14-21 | S2 EPH 3:20 EPH 3:21 | 1 | phrase : < w:verb/ (1) | 49003020011 |
| SRC.NT.PAUL.EPH.4.1-14 | S2 EPH 4:4 | 5 | group cl:ClCl < np:AdjpNp/ (2), group cl:ClCl < :/ (3) | 49004004001, 49004004002, 49004004003, 49004004004, 49004004005 |
| SRC.NT.PAUL.EPH.5.1-14 | S2 EPH 5:3 EPH 5:4 | 9 | group cl:CLaCL < :/ (9) | 49005004001, 49005004002, 49005004003, 49005004004, 49005004005, 49005004006, 49005004007, 49005004008, 49005004009 |
| SRC.NT.PAUL.GAL.1.18-24 | S3 GAL 1:20 | 3 | note clause without a predicate (3) | 48001020006, 48001020007, 48001020008 |
| SRC.NT.PAUL.GAL.2.11-21 | S14 GAL 2:21 | 1 | clause cl:ClCl2 < w:conj/adv (1) | 48002021012 |
| SRC.NT.PAUL.GAL.2.11-21 | S5 GAL 2:15 GAL 2:16 | 4 | note clause without a predicate (4) | 48002016012, 48002016013, 48002016014, 48002016015 |
| SRC.NT.PAUL.GAL.5.1-25 | S16 GAL 5:12 | 1 | group cl:PtclCL < w:ptcl/ (1) | 48005012001 |
| SRC.NT.PAUL.GAL.5.1-25 | S19 GAL 5:14 | 8 | phrase pp:PrepNp < np:NP-CL/ (7), phrase :2Pp < pp:PrepNp/ (8) | 48005014009, 48005014010, 48005014011, 48005014012, 48005014013, 48005014014, 48005014015, 48005014016 |
| SRC.NT.PAUL.GAL.5.1-25 | S20 GAL 5:15 | 1 | phrase : < w:verb/ (1) | 48005015006 |
| SRC.NT.PAUL.PHIL.3.7-21 | S2 PHP 3:8 PHP 3:9 PHP 3:10 PHP 3:11 | 3 | group cl:PtclCL < w:adv/ (1), group cl:PtclCL < w:ptcl/ (1), group cl:PtclCL < w:ptcl/ (1) | 50003011002, 50003011001, 50003008002 |
| SRC.NT.PAUL.PHIL.3.7-21 | S3 PHP 3:12 | 1 | group cl:PtclCL < w:ptcl/ (1) | 50003012010 |
| SRC.NT.PAUL.PHIL.3.7-21 | S5 PHP 3:13 PHP 3:14 | 1 | note clause without a predicate (1) | 50003013007 |
| SRC.NT.PAUL.PHIL.4.4-9 | S7 PHP 4:8 | 2 | group cl:ClCl2 < np:DetAdj/ (2) | 50004008001, 50004008002 |
| SRC.NT.PAUL.PHIL.4.4-9 | S8 PHP 4:9 | 4 | phrase : < w:verb/ (1), phrase : < w:verb/ (1), phrase : < w:verb/ (1), phrase : < w:verb/ (1) | 50004009003, 50004009005, 50004009007, 50004009009 |
| SRC.NT.PAUL.PHLM.8-21 | S2 PHM 1:10 PHM 1:11 PHM 1:12 PHM 1:13 | 1 | phrase adjp:AdvpAdjp < w:ptcl/ (1) | 57001011002 |
| SRC.NT.PAUL.PHLM.8-21 | S4 PHM 1:15 PHM 1:16 | 1 | note clause without a predicate (1) | 57001016010 |
| SRC.NT.PAUL.PHLM.8-21 | S8 PHM 1:20 | 1 | clause cl:ClCl2 < w:ptcl/aux (1) | 57001020001 |
| SRC.NT.PAUL.ROM.12.1-21 | S5 ROM 12:6 ROM 12:7 ROM 12:8 | 10 | group cl:ClCl2 < w:prep/ (1), group cl:ClCl2 < np:DetNP/ (4), group cl:ClCl2 < w:prep/ (1), group cl:ClCl2 < np:DetNP/ (2), note clause without a predicate (1), note clause without a predicate (1) | 45012006013, 45012006014, 45012006015, 45012006016, 45012006017, 45012007003, 45012007004, 45012007005, 45012007002, 45012006012 |
| SRC.NT.PAUL.ROM.3.21-26 | S4 ROM 3:25 ROM 3:26 | 32 | group :PpPpPpPp < :PpPpPpPpPp/ (22), group :PpPpPpPp < pp:PrepNp/ (6), group :PpPpPpPp < pp:PrepNp/ (4) | 45003025006, 45003025007, 45003025008, 45003025009, 45003025010, 45003025011, 45003025012, 45003025013, 45003025014, 45003025015, 45003025016, 45003025017, 45003025018, 45003025019, 45003025020, 45003025021, 45003025022, 45003026001, 45003026002, 45003026003, 45003026004, 45003026005, 45003026006, 45003026007, 45003026008, 45003026009, 45003026010, 45003026011, 45003026012, 45003026013, 45003026014, 45003026015 |
| SRC.NT.PAUL.ROM.4.17 | S1 ROM 4:16 ROM 4:17 | 6 | note clause without a predicate (2), note clause without a predicate (4) | 45004016006, 45004016007, 45004016001, 45004016002, 45004016003, 45004016004 |
| SRC.NT.PAUL.ROM.5.1-11 | S4 ROM 5:6 | 1 | group cl:AdvpCL < w:adv/ (1) | 45005006001 |
| SRC.NT.PAUL.ROM.7.14-8.4 | S6 ROM 7:17 | 1 | group cl:AdvpCL < w:adv/ (1) | 45007017001 |
| SRC.NT.PAUL.ROM.8.28-39 | S9 ROM 8:35 ROM 8:36 | 13 | group cl:ClCl < w:noun.common/ (1), group cl:ClCl < :/ (2), group cl:ClCl < :/ (2), group cl:ClCl < :/ (2), group cl:ClCl < :/ (2), group cl:ClCl < :/ (2), group cl:ClCl < :/ (2) | 45008035009, 45008035010, 45008035011, 45008035012, 45008035013, 45008035014, 45008035015, 45008035016, 45008035017, 45008035018, 45008035019, 45008035020, 45008035021 |
| SRC.NT.PAUL.ROM.9.14-24 | S11 ROM 9:21 | 6 | note clause without a predicate (3), note clause without a predicate (3) | 45009021014, 45009021016, 45009021017, 45009021019, 45009021021, 45009021022 |
| SRC.NT.PAUL.ROM.9.14-24 | S9 ROM 9:20 | 1 | group cl:ClCl2 < w:ptcl/ (1) | 45009020003 |
| SRC.NT.REV.1.8-18 | S6 REV 1:14 REV 1:15 REV 1:16 | 20 | article-clause cl:ClCl < np:NPofNP/ (2), article-clause cl:ClCl < np:NPofNP/ (2), group cl:Conj7CL < :/ (8), group cl:Conj7CL < :/ (12) | 66001015011, 66001015012, 66001015013, 66001015014, 66001015015, 66001015016, 66001015017, 66001015018, 66001016019, 66001016020, 66001016021, 66001016022, 66001016023, 66001016024, 66001016025, 66001016026, 66001016027, 66001016028, 66001016029, 66001016030 |
| SRC.NT.ROM.1.18-25 | S4 ROM 1:21 | 1 | phrase : < w:verb/ (1) | 45001021010 |
| SRC.NT.ROM.1.18-25 | S6 ROM 1:24 ROM 1:25 | 1 | phrase : < w:verb/ (1) | 45001025013 |
| SRC.NT.ROM.11.25-36 | S8 ROM 11:33 | 7 | group cl:ClCl < np:NPofNP/aux (7) | 45011033002, 45011033003, 45011033004, 45011033005, 45011033006, 45011033007, 45011033008 |
| SRC.NT.ROM.13.1-7 | S13 ROM 13:7 | 20 | note clause without a predicate (5), note clause without a predicate (5), note clause without a predicate (5), note clause without a predicate (5) | 45013007005, 45013007006, 45013007007, 45013007008, 45013007009, 45013007010, 45013007011, 45013007012, 45013007013, 45013007014, 45013007015, 45013007016, 45013007017, 45013007018, 45013007019, 45013007020, 45013007021, 45013007022, 45013007023, 45013007024 |
| SRC.NT.ROM.14.1-23 | S15 ROM 14:9 | 1 | phrase : < w:verb/ (1) | 45014009007 |
| SRC.NT.ROM.14.1-23 | S2 ROM 14:2 | 5 | group cl:aCLaCL < :/ (5) | 45014002002, 45014002001, 45014002003, 45014002004, 45014002005 |
| SRC.NT.ROM.14.1-23 | S22 ROM 14:13 | 8 | clause cl:ClCl < cl:DetCL/aux (8) | 45014013009, 45014013010, 45014013011, 45014013013, 45014013014, 45014013012, 45014013015, 45014013016 |
| SRC.NT.ROM.14.1-23 | S23 ROM 14:14 | 1 | phrase : < w:verb/ (1) | 45014014003 |
| SRC.NT.ROM.14.1-23 | S5 ROM 14:4 | 1 | phrase : < w:verb/ (1) | 45014004013 |
| SRC.NT.ROM.8.18-25 | S4 ROM 8:22 | 1 | phrase : < w:verb/ (1) | 45008022009 |
| SRC.NT.SYN.LUKE.12.4-5 | S4 LUK 12:5 | 1 | clause cl:ClCl2 < w:ptcl/aux (1) | 42012005017 |
| SRC.NT.SYN.LUKE.13.1-5 | S3 LUK 13:3 | 1 | group :ClCl2 < w:adv/adv (1) | 42013003001 |
| SRC.NT.SYN.LUKE.13.1-5 | S5 LUK 13:5 | 1 | group :ClCl2 < w:adv/adv (1) | 42013005001 |
| SRC.NT.SYN.LUKE.15.1-32 | S5 LUK 15:7 | 10 | group cl:CLaCL < :/ (10) | 42015007014, 42015007015, 42015007016, 42015007017, 42015007018, 42015007019, 42015007020, 42015007021, 42015007023, 42015007022 |
| SRC.NT.SYN.LUKE.15.1-32 | S8 LUK 15:10 | 1 | group :ClCl2 < w:adv/adv (1) | 42015010001 |
| SRC.NT.SYN.LUKE.19.1-10 | S10 LUK 19:10 | 1 | phrase : < w:verb/ (1) | 42019010009 |
| SRC.NT.SYN.LUKE.22.24-30 | S7 LUK 22:29 LUK 22:30 | 1 | phrase : < w:verb/ (1) | 42022030004 |
| SRC.NT.SYN.LUKE.6.27-38 | S6 LUK 6:33 | 6 | clause cl:ClCl < cl:S-O-V/err__subordinated simple cl., parent rule: ClCl head rule: ClCl2 subord. rule: S-O-V id: parent has projecting verb: false420060330020160 (6) | 42006033011, 42006033012, 42006033013, 42006033014, 42006033015, 42006033016 |
| SRC.NT.SYN.LUKE.7.18-23 | S5 LUK 7:22 | 1 | phrase : < w:verb/ (1) | 42007022011 |
| SRC.NT.SYN.MARK.12.24-27 | S1 MRK 12:24 | 5 | group cl:CLaCL < :/ (5) | 41012024013, 41012024014, 41012024015, 41012024016, 41012024017 |
| SRC.NT.SYN.MARK.12.24-27 | S4 MRK 12:27 | 1 | group :notCLbutCL2CL < w:verb/p (1) | 41012027006 |
| SRC.NT.SYN.MARK.4.26-32 | S1 MRK 4:26 MRK 4:27 | 2 | phrase : < w:verb/ (1), phrase : < w:verb/ (1) | 41004027004, 41004027013 |
| SRC.NT.SYN.MARK.4.26-32 | S2 MRK 4:28 | 7 | note clause without a predicate (2), note clause without a predicate (5) | 41004028005, 41004028006, 41004028010, 41004028011, 41004028012, 41004028013, 41004028014 |
| SRC.NT.SYN.MARK.7.1-23 | S12 MRK 7:18 MRK 7:19 | 3 | note clause without a predicate (3) | 41007019009, 41007019010, 41007019011 |
| SRC.NT.SYN.MATT.13.24-30.36-43 | S8 MAT 13:29 | 1 | group cl:ClCl < w:ptcl/adv (1) | 40013029004 |
| SRC.NT.SYN.MATT.16.13-20 | S5 MAT 16:17 | 8 | group cl:CLaCL < :/ (8) | 40016017018, 40016017019, 40016017020, 40016017021, 40016017022, 40016017023, 40016017024, 40016017025 |
| SRC.NT.SYN.MATT.19.16-30 | S6 MAT 19:21 | 1 | group :ClCl2 < w:adv/v (1) | 40019021023 |
| SRC.NT.SYN.MATT.19.3-9 | S1 MAT 19:3 | 1 | group cl:PtclCL < w:ptcl/ (1) | 40019003009 |
| SRC.NT.SYN.MATT.22.34-40 | S6 MAT 22:40 | 3 | group cl:CLaCL < :/ (3) | 40022040010, 40022040011, 40022040012 |
| SRC.NT.SYN.MATT.23.1-12 | S2 MAT 23:3 | 1 | phrase : < w:verb/ (1) | 40023003009 |
| SRC.NT.SYN.MATT.25.14-30 | S1 MAT 25:14 MAT 25:15 | 14 | group cl:aCLaCLaCL < :/ (5), note clause without a predicate (2), note clause without a predicate (2), note clause without a predicate (5) | 40025015003, 40025015002, 40025015004, 40025015005, 40025015006, 40025015007, 40025015009, 40025015010, 40025015012, 40025015013, 40025015014, 40025015015, 40025015016, 40025015017 |
| SRC.NT.SYN.MATT.25.14-30 | S10 MAT 25:24 MAT 25:25 | 2 | clause cl:ADV-ADV-V < w:conj/adv (1), clause cl:ADV-ADV-V < w:conj/adv (1) | 40025024018, 40025024023 |
| SRC.NT.SYN.MATT.25.14-30 | S11 MAT 25:26 MAT 25:27 | 2 | clause cl:ADV-ADV-V < w:conj/adv (1), clause cl:ADV-ADV-V < w:conj/adv (1) | 40025026015, 40025026020 |
| SRC.NT.SYN.MATT.25.14-30 | S3 MAT 25:17 | 3 | fragment cl:DetCL < w:det/ (1), note clause without a predicate (2) | 40025017002, 40025017003, 40025017004 |
| SRC.NT.SYN.MATT.25.14-30 | S8 MAT 25:22 | 5 | fragment cl:DetCL < w:det/ (1), clause cl:ClCl < np:AdvpNp/s (5) | 40025022003, 40025022004, 40025022005, 40025022006, 40025022007 |
| SRC.NT.SYN.MATT.26.26-29 | S1 MAT 26:26 | 2 | group cl:CLaCL < :/ (2) | 40026026008, 40026026009 |
| SRC.NT.SYN.MATT.26.26-29 | S2 MAT 26:27 MAT 26:28 | 2 | group cl:CLaCL < :/ (2) | 40026027004, 40026027005 |
| SRC.NT.SYN.MATT.26.36-46 | S4 MAT 26:39 | 3 | group cl:ClCl < w:verb/ (1), group cl:ClCl < :/ (2) | 40026039008, 40026039009, 40026039010 |
| SRC.NT.SYN.MATT.7.15-23 | S3 MAT 7:16 | 1 | group cl:PtclCL < w:ptcl/ (1) | 40007016007 |
| SRC.OT.DAN.7.13-14 | S1 DAN 7:13 | 2 | phrase : < w:verb.qatal/ (1), phrase : < w:verb.qatal/ (1) | 270070130021, 270070130121 |
| SRC.OT.DEUT.19.15-21 | S7 DEU 19:21 | 15 | note clause without a predicate (3), note clause without a predicate (3), note clause without a predicate (3), note clause without a predicate (3), note clause without a predicate (3) | 050190210041, 050190210051, 050190210052, 050190210061, 050190210071, 050190210072, 050190210081, 050190210091, 050190210092, 050190210101, 050190210111, 050190210112, 050190210121, 050190210131, 050190210132 |
| SRC.OT.EXOD.3.14 | S1 EXO 3:14 | 1 | clause cl:S-V-O-PP < w:verb.yiqtol/s (1) | 020030140131 |
| SRC.OT.EZEK.18.4-20 | S7 EZK 18:10 | 1 | phrase np:NpPp < w:ij.interjection/ (1) | 260180100071 |
| SRC.OT.ISA.1.16-17 | S1 ISA 1:16 | 1 | clause cl:V-O < w:verb.infinitive absolute/o (1) | 230010160091 |
| SRC.OT.ISA.1.16-17 | S2 ISA 1:17 | 1 | clause cl:V-O < w:verb.infinitive absolute/o (1) | 230010170021 |
| SRC.OT.ISA.45.5-7 | S1 ISA 45:5 | 1 | clause cl:P-S < w:adv/s (1) | 230450050041 |
| SRC.OT.ISA.45.5-7 | S2 ISA 45:6 | 1 | clause cl:P-S < w:adv/s (1) | 230450060121 |
| SRC.OT.ISA.53.3-12 | S10 ISA 53:12 | 1 | group cl:ppCL < w:prep/ (1) | 230530120091 |
| SRC.OT.ISA.53.3-12 | S7 ISA 53:9 | 1 | group cl:ppCL < w:prep/ (1) | 230530090081 |
| SRC.OT.ISA.58.6-10 | S1 ISA 58:6 | 1 | clause cl:V-O-O2 < w:verb.participle passive/o (1) | 230580060121 |
| SRC.OT.JOB.38.1-42.6 | S100 JOB 40:29 | 1 | group cl:PtclCL < w:ptcl.interrogative/ (1) | 180400290011 |
| SRC.OT.JOB.38.1-42.6 | S102 JOB 40:31 | 1 | group cl:PtclCL < w:ptcl.interrogative/ (1) | 180400310011 |
| SRC.OT.JOB.38.1-42.6 | S26 JOB 38:26 | 1 | note clause without a predicate (1) | 180380260051 |
| SRC.OT.JOB.38.1-42.6 | S35 JOB 38:35 | 1 | group cl:PtclCL < w:ptcl.interrogative/ (1) | 180380350011 |
| SRC.OT.JOB.38.1-42.6 | S4 JOB 38:4 | 1 | clause cl:ADV-V-PP < w:ptcl.interrogative/adv (1) | 180380040011 |
| SRC.OT.JOB.38.1-42.6 | S61 JOB 39:20 | 1 | group cl:PtclCL < w:ptcl.interrogative/ (1) | 180390200011 |
| SRC.OT.JOB.38.1-42.6 | S66 JOB 39:25 | 1 | clause cl:PP-V-O < w:ij.interjection/o (1) | 180390250041 |
| SRC.OT.JOB.38.1-42.6 | S71 JOB 39:30 | 1 | note clause without a predicate (1) | 180390300061 |
| SRC.OT.PROV.8.22-31 | S5 PRO 8:26 | 1 | group cl:ppCL < w:prep/ (1) | 200080260011 |
| SRC.OT.PS.22.1-2 | S2 PSA 22:3 | 1 | note clause without a predicate (1) | 190220030062 |
| SRC.OT.PS.82.1-8 | S2 PSA 82:2 | 2 | phrase pp:PrepNp < w:ptcl.interrogative/ (1), clause cl:PP-V-O < pp:PrepNp/pp (2) | 190820020011, 190820020021 |
| SRC.OT.PS.88.1-18 | S11 PSA 88:12 | 1 | group cl:PtclCL < w:ptcl.interrogative/ (1) | 190880120011 |
| SRC.OT.TH.1KGS.8.27-30 | S3 1KI 8:29 | 1 | clause cl:V-S-O-PP-ADV-PP < w:verb.participle passive/o (1) | 110080290031 |
| SRC.OT.TH.2SAM.12.1-14 | S6 2SA 12:6 | 1 | group cl:ppCL < w:prep/ (1) | 100120060112 |
| SRC.OT.TH.2SAM.7.8-16 | S4 2SA 7:11 | 1 | clause cl:V-O-PP < w:verb.participle active/o (1) | 100070110051 |
| SRC.OT.TH.2SAM.7.8-16 | S9 2SA 7:16 | 1 | clause cl:S-V-O-PP < w:verb.participle active/o (1) | 100070160091 |
| SRC.OT.TH.DEUT.18.15-22 | S7 DEU 18:21 | 1 | clause cl:ADV-V-O < w:ij.interrogative/adv (1) | 050180210041 |
| SRC.OT.TH.DEUT.32.4-39 | S1 DEU 32:39 | 1 | clause cl:P-PP-S < w:verb.participle active/s (1) | 050320390181 |
| SRC.OT.TH.DEUT.4.35-39 | S1 DEU 4:35 | 1 | clause cl:P-S-PP < w:adv/s (1) | 050040350091 |
| SRC.OT.TH.DEUT.4.35-39 | S3 DEU 4:37 | 1 | group cl:ppCL < w:prep/ (1) | 050040370012 |
| SRC.OT.TH.DEUT.4.35-39 | S5 DEU 4:39 | 3 | phrase np:NpPp < pp:PpPp/ (2), clause cl:P-S < w:adv/s (1) | 050040390141, 050040390142, 050040390161 |
| SRC.OT.TH.DEUT.7.6-9 | S2 DEU 7:7 | 1 | group cl:ADV-PP < w:adv.negative/adv (1) | 050070070011 |
| SRC.OT.TH.GEN.18.19-25 | S3 GEN 18:21 | 2 | group cl:ClCl2 < cl:cjpCLx/ (2) | 010180210092, 010180210101 |
| SRC.OT.TH.GEN.18.19-25 | S6 GEN 18:24 | 1 | group cl:PtclCL < w:adv/ (1) | 010180240011 |
| SRC.OT.TH.GEN.18.19-25 | S7 GEN 18:25 | 4 | phrase ijp:IjpX < w:ij.interjection/ (1), clause cl:P-PP-PP < ijp:IjpX/p (2), phrase ijp:IjpX < w:ij.interjection/ (1), clause cl:P-PP < ijp:IjpX/p (2) | 010180250011, 010180250012, 010180250131, 010180250132 |
| SRC.OT.TH.GEN.22.1-14 | S12 GEN 22:12 | 2 | clause cl:P-S < np:CL2NP/p (2) | 010220120151, 010220120161 |
| SRC.OT.TH.GEN.22.1-14 | S4 GEN 22:4 | 5 | note clause without a predicate (5) | 010220040011, 010220040011ה, 010220040012, 010220040021, 010220040022 |
| SRC.OT.TH.LEV.16.1-34 | S3 LEV 16:3 | 9 | note clause without a predicate (6), note clause without a predicate (3) | 030160030061, 030160030062, 030160030071, 030160030081, 030160030091, 030160030092, 030160030102, 030160030111, 030160030112 |
| SRC.OT.TH.LEV.25.8-55 | S19 LEV 25:26 | 1 | clause cl:ADV-V-PP-S < w:verb.participle active/s (1) | 030250260061 |
| SRC.OT.TH.LEV.25.8-55 | S41 LEV 25:48 | 1 | group cl:ppCL < w:prep/ (1) | 030250480011 |
| SRC.OT.TH.NEH.5.1-13 | S5 NEH 5:5 | 1 | clause cl:P-PP-S < w:verb.participle passive/s (1) | 160050050171 |
| SRC.OT.TH.NUM.11.24-29 | S6 NUM 11:29 | 1 | group cl:PtclCL < w:ptcl.interrogative/ (1) | 040110290041 |
| SRC.OT.WP.DAN.7.9-10 | S1 DAN 7:9 | 2 | phrase : < w:verb.qatal/ (1), group cl:ppCL < w:prep/ (1) | 270070090021, 270070090031 |
| SRC.OT.WP.ECCL.1.2-11 | S10 ECC 1:11 | 5 | note clause without a predicate (5) | 210010110051, 210010110051ה, 210010110052, 210010110061, 210010110062 |
| SRC.OT.WP.ECCL.1.2-11 | S5 ECC 1:6 | 2 | clause cl:ADV-ADV-V-S < w:verb.participle active/adv (1), clause cl:ADV-ADV-V-S < w:verb.participle active/adv (1) | 210010060071, 210010060081 |
| SRC.OT.WP.ECCL.12.7-14 | S4 ECC 12:10 | 1 | clause cl:S-P < w:verb.participle passive/s (1) | 210120100062 |
| SRC.OT.WP.ECCL.3.1-15 | S2 ECC 3:2 | 1 | clause cl:V-O < w:verb.participle passive/o (1) | 210030020091 |
| SRC.OT.WP.ECCL.3.1-15 | S4 ECC 3:4 | 2 | clause cl:S-P < w:verb.infinitive construct/p (1), clause cl:S-P < w:verb.infinitive construct/p (1) | 210030040061, 210030040081 |
| SRC.OT.WP.EZEK.34.1-16 | S12 EZK 34:12 | 2 | clause cl:V-S-O-PP < w:verb.participle active/s (1), group cl:ppCL < w:prep/ (1) | 260340120021, 260340120011 |
| SRC.OT.WP.EZEK.34.1-16 | S2 EZK 34:2 | 7 | group cl:ClCl < cl:Np2CL/ (7) | 260340020161, 260340020171, 260340020181, 260340020191, 260340020201, 260340020211, 260340020212 |
| SRC.OT.WP.EZEK.34.1-16 | S5 EZK 34:5 | 1 | clause cl:P-S < w:verb.participle active/s (1) | 260340050031 |
| SRC.OT.WP.EZEK.34.1-16 | S6 EZK 34:6 | 2 | clause cl:P-S < w:verb.participle active/s (1), clause cl:P-S < w:verb.participle active/s (1) | 260340060161, 260340060181 |
| SRC.OT.WP.EZEK.34.1-16 | S8 EZK 34:8 | 1 | clause cl:P-S < w:verb.participle active/s (1) | 260340080191 |
| SRC.OT.WP.EZEK.36.25-27 | S3 EZK 36:27 | 12 | group cl:ClCl < cl:Np2CL/ (12) | 260360270061, 260360270071, 260360270081, 260360270082, 260360270083, 260360270091, 260360270101, 260360270102, 260360270103, 260360270111, 260360270121, 260360270122 |
| SRC.OT.WP.HOS.11.8-9 | S1 HOS 11:8 | 2 | clause cl:ADV-V-O < w:ij.interrogative/adv (1), clause cl:ADV-V-O-PP < w:ij.interrogative/adv (1) | 280110080011, 280110080061 |
| SRC.OT.WP.ISA.11.1-9 | S8 ISA 11:8 | 1 | clause cl:PP-S-O-V < w:verb.participle passive/s (1) | 230110080091 |
| SRC.OT.WP.ISA.11.1-9 | S9 ISA 11:9 | 3 | clause cl:V-S-ADV-PP < np:CL2NP/adv (3) | 230110090111, 230110090121, 230110090131 |
| SRC.OT.WP.ISA.2.2-4 | S1 ISA 2:2 | 1 | clause cl:O-V-S-PP < w:verb.participle active/o (1) | 230020020041 |
| SRC.OT.WP.ISA.42.1-9 | S4 ISA 42:4 | 1 | group cl:ppCL < w:prep/ (1) | 230420040051 |
| SRC.OT.WP.ISA.6.1-8 | S1 ISA 6:1 | 6 | note clause without a predicate (6) | 230060010011, 230060010012, 230060010021, 230060010031, 230060010032, 230060010041 |
| SRC.OT.WP.JER.7.1-11 | S11 JER 7:11 | 1 | group cl:PtclCL < w:ptcl.interrogative/ (1) | 240070110011 |
| SRC.OT.WP.JOB.1.6-12 | S3 JOB 1:8 | 2 | phrase adjp:ADJPaADJPADJPaADJP < adjp:CL2Adjp/ (2) | 180010080171, 180010080181 |
| SRC.OT.WP.JOB.1.6-12 | S4 JOB 1:9 | 1 | group cl:PtclCL < w:ptcl.interrogative/ (1) | 180010090061 |
| SRC.OT.WP.JOB.19.25-27 | S2 JOB 19:26 | 1 | group cl:ppCL < w:prep/ (1) | 180190260012 |
| SRC.OT.WP.JOB.31.1-40 | S19 JOB 31:19 | 5 | phrase np:NpaNp < np:CL2NP/ (5) | 180310190062, 180310190071, 180310190081, 180310190081ה, 180310190082 |
| SRC.OT.WP.LAM.3.21-33 | S9 LAM 3:29 | 1 | group cl:PtclCL < w:adv/ (1) | 250030290041 |
| SRC.OT.WP.PROV.31.8-9 | S1 PRO 31:8 | 1 | phrase np:NPofNP < w:verb.common/ (1) | 200310080081 |
| SRC.OT.WP.PS.110.1-4 | S1 PSA 110:1 | 1 | group cl:ppCL < w:prep/ (1) | 191100010081 |
| SRC.OT.WP.PS.139.1-18 | S10 PSA 139:10 | 2 | clause cl:ADV-S-V-O < w:cj.affirmation/adv (2) | 191390100011, 191390100021 |
| SRC.OT.WP.PS.139.1-18 | S14 PSA 139:14 | 2 | clause cl:ADV-V < w:verb.participle active/adv (1), group cl:ppCL < w:prep/ (1) | 191390140041, 191390140021 |
| SRC.OT.WP.PS.51.1-17 | S13 PSA 51:15 | 1 | clause cl:V-O-O2 < w:verb.participle active/o (1) | 190510150021 |
| SRC.OT.WP.PS.51.1-17 | S2 PSA 51:4 | 1 | clause cl:ADV-V-O-PP < w:verb.imperative/adv (1) | 190510040021 |
| SRC.OT.WP.PS.73.1-28 | S11 PSA 73:11 | 1 | clause cl:ADV-V-S < w:ij.interrogative/adv (1) | 190730110021 |
| SRC.OT.WP.PS.73.1-28 | S15 PSA 73:15 | 1 | clause cl:V-PP < w:prep/pp (1) | 190730150041 |
| SRC.OT.WP.PS.73.1-28 | S17 PSA 73:17 | 1 | group cl:ppCL < w:prep/ (1) | 190730170011 |
| SRC.OT.WP.PS.73.1-28 | S19 PSA 73:19 | 1 | clause cl:ADV-V-PP-PP < w:ij.interrogative/adv (1) | 190730190011 |
| SRC.OT.WP.PS.90.1-12 | S10 PSA 90:10 | 2 | note clause without a predicate (2) | 190900100081, 190900100091 |
| SRC.SE1.DEUT.21.10-17 | S5 DEU 21:14 | 1 | group cl:ppCL < w:prep/ (1) | 050210140151 |
| SRC.SE1.DEUT.22.23-29 | S2 DEU 22:24 | 22 | note clause without a predicate (11), note clause without a predicate (11) | 050220240121, 050220240141, 050220240142, 050220240151, 050220240161, 050220240171, 050220240181, 050220240191, 050220240201, 050220240201ה, 050220240202, 050220240212, 050220240221, 050220240222, 050220240231, 050220240241, 050220240251, 050220240261, 050220240271, 050220240281, 050220240291, 050220240292 |
| SRC.SE1.DEUT.22.23-29 | S7 DEU 22:29 | 1 | group cl:ppCL < w:prep/ (1) | 050220290131 |
| SRC.SE1.DEUT.25.1-3 | S2 DEU 25:2 | 1 | phrase np:NPofNP < w:verb.infinitive construct/ (1) | 050250020041 |
| SRC.SE1.EXOD.15.1-18 | S16 EXO 15:16 | 2 | group cl:ppCL < w:prep/ (1), group cl:ppCL < w:prep/ (1) | 020150160091, 020150160131 |
| SRC.SE1.EXOD.18.13-27 | S11 EXO 18:23 | 1 | clause cl:V-O < w:verb.infinitive construct/o (1) | 020180230091 |
| SRC.SE1.EXOD.9.12-16 | S3 EXO 9:14 | 2 | group cl:ppCL < pp:PrepNp/ (2) | 020090140131, 020090140132 |
| SRC.SE1.GEN.16.1-14 | S13 GEN 16:13 | 2 | clause cl:ADV-V-O < w:cj/adv (2) | 010160130112, 010160130121 |
| SRC.SE1.GEN.16.1-14 | S2 GEN 16:2 | 1 | group cl:PtclCL < w:adv/ (1) | 010160020141 |
| SRC.SE1.GEN.16.1-14 | S8 GEN 16:8 | 1 | group cl:PtclCL < w:ptcl.interrogative/ (1) | 010160080051 |
| SRC.SE1.GEN.19.1-14 | S2 GEN 19:2 | 1 | group cl:ClCl < cl:ADV2CL/ (1) | 010190020171 |
| SRC.SE1.GEN.21.8-21 | S9 GEN 21:16 | 4 | clause cl:V-PP-PP-ADV < pp:PpPp/pp (2), clause cl:V-PP < pp:PpPp/pp (2) | 010210160041, 010210160042, 010210160151, 010210160152 |
| SRC.SE1.GEN.28.10-22 | S6 GEN 28:15 | 1 | group cl:ppCL < w:prep/ (1) | 010280150151 |
| SRC.SE1.GEN.32.22-32 | S7 GEN 32:29 | 1 | note clause without a predicate (1) | 010320290091 |
| SRC.SE1.GEN.34.1-31 | S25 GEN 34:25 | 1 | clause cl:V-S-O < w:verb.participle active/o (1) | 010340250051 |
| SRC.SE1.GEN.34.1-31 | S31 GEN 34:31 | 1 | group cl:PtclCL < w:ptcl.interrogative/ (1) | 010340310021 |
| SRC.SE1.GEN.38.1-26 | S11 GEN 38:11 | 1 | group cl:ppCL < w:prep/ (1) | 010380110091 |
| SRC.SE1.GEN.6.1-4 | S3 GEN 6:3 | 1 | group cl:ppCL < w:prep/ (1) | 010060030081 |
| SRC.SE1.LEV.24.17-22 | S4 LEV 24:20 | 9 | note clause without a predicate (3), note clause without a predicate (3), note clause without a predicate (3) | 030240200011, 030240200021, 030240200031, 030240200041, 030240200051, 030240200061, 030240200071, 030240200081, 030240200091 |
| SRC.SE1.NUM.12.1-15 | S8 NUM 12:8 | 2 | note clause without a predicate (2) | 040120080081, 040120080082 |
| SRC.SE1.NUM.16.1-35 | S13 NUM 16:13 | 3 | group cl:PtclCL < w:ptcl.interrogative/ (1), clause cl:V-PP-ADV < w:cj.affirmation/adv (2) | 040160130011, 040160130131, 040160130141 |
| SRC.SE1.NUM.16.1-35 | S22 NUM 16:22 | 1 | group cl:PtclCL < w:ptcl.definite article/ (1) | 040160220101 |
| SRC.SE1.NUM.16.1-35 | S9 NUM 16:9 | 1 | group cl:PtclCL < w:ptcl.interrogative/ (1) | 040160090011 |
| SRC.SE1.NUM.23.19-20 | S1 NUM 23:19 | 1 | group cl:PtclCL < w:ptcl.definite article/ (1) | 040230190081 |
| SRC.SE1.NUM.25.1-13 | S13 NUM 25:13 | 1 | group cl:ppCL < w:prep/ (1) | 040250130081 |
| SRC.SE1.NUM.31.7-18 | S9 NUM 31:15 | 1 | group cl:PtclCL < w:ptcl.interrogative/ (1) | 040310150041 |
| SRC.SE1.NUM.5.11-31 | S11 NUM 5:21 | 1 | clause cl:V-S-O-O2 < w:verb.participle active/o2 (1) | 040050210211 |
| SRC.SE2.1CHR.17.1-15 | S10 1CH 17:10 | 1 | clause cl:V-O-PP < w:verb.participle active/o (1) | 130170100041 |
| SRC.SE2.1CHR.17.1-15 | S14 1CH 17:14 | 1 | clause cl:S-V-O-PP < w:verb.participle active/o (1) | 130170140081 |
| SRC.SE2.1CHR.21.1-17 | S12 1CH 21:12 | 33 | note clause without a predicate (3), note clause without a predicate (13), note clause without a predicate (17) | 130210120021, 130210120031, 130210120041, 130210120061, 130210120071, 130210120081, 130210120091, 130210120092, 130210120101, 130210120102, 130210120111, 130210120112, 130210120121, 130210120122, 130210120131, 130210120132, 130210120151, 130210120161, 130210120171, 130210120181, 130210120191, 130210120192, 130210120201, 130210120201ה, 130210120202, 130210120211, 130210120212, 130210120221, 130210120231, 130210120241, 130210120242, 130210120251, 130210120261 |
| SRC.SE2.1KGS.12.1-19 | S6 1KI 12:6 | 1 | clause cl:ADV-S-V-PP < w:ij.interrogative/adv (1) | 110120060161 |
| SRC.SE2.1KGS.17.8-24 | S10 1KI 17:17 | 1 | group cl:ppCL < w:prep/ (1) | 110170170141 |
| SRC.SE2.1KGS.21.1-24 | S20 1KI 21:20 | 1 | group cl:PtclCL < w:ptcl.interrogative/ (1) | 110210200051 |
| SRC.SE2.1KGS.21.1-24 | S3 1KI 21:3 | 2 | phrase ijp:IjpX < w:ij.interjection/ (1), clause cl:P-PP-PP-PP < ijp:IjpX/p (2) | 110210030051, 110210030052 |
| SRC.SE2.1KGS.22.5-28 | S13 1KI 22:17 | 1 | clause cl:P-PP-S < w:verb.participle active/s (1) | 110220170131 |
| SRC.SE2.1SAM.1.9-20 | S6 1SA 1:14 | 2 | phrase pp:PrepNp < w:ptcl.interrogative/ (1), clause cl:PP-V < pp:PrepNp/pp (2) | 090010140041, 090010140051 |
| SRC.SE2.1SAM.15.1-23 | S22 1SA 15:22 | 2 | group cl:PtclCL < w:ptcl.interrogative/ (1), clause cl:S-PP-P < w:verb.infinitive construct/s (1) | 090150220031, 090150220111 |
| SRC.SE2.1SAM.15.1-23 | S23 1SA 15:23 | 1 | clause cl:P-S < w:verb.infinitive absolute/s (1) | 090150230071 |
| SRC.SE2.1SAM.2.1-10 | S4 1SA 2:4 | 1 | clause cl:S-V-O < w:verb.participle active/s (1) | 090020040042 |
| SRC.SE2.1SAM.2.1-10 | S5 1SA 2:5 | 1 | group cl:ppCL < w:prep/ (1) | 090020050061 |
| SRC.SE2.1SAM.2.12-17.22-25 | S5 1SA 2:16 | 3 | group cl:ClCl2 < cl:cjpCLx/ (2), group : < cl:ADV2CL/ (1) | 090020160192, 090020160201, 090020160151 |
| SRC.SE2.2CHR.19.5-11 | S1 2CH 19:5 | 1 | clause cl:V-O-PP-PP-PP < w:verb.participle active/o (1) | 140190050021 |
| SRC.SE2.2CHR.36.14-23 | S2 2CH 36:15 | 3 | clause cl:V-S-PP-PP-ADV < w:verb.infinitive absolute/adv (3) | 140360150081, 140360150091, 140360150092 |
| SRC.SE2.2CHR.36.14-23 | S8 2CH 36:21 | 1 | group cl:ppCL < w:prep/ (1) | 140360210061 |
| SRC.SE2.2KGS.17.7-23 | S14 2KI 17:20 | 1 | group cl:ppCL < w:prep/ (1) | 120170200101 |
| SRC.SE2.2KGS.17.7-23 | S17 2KI 17:23 | 1 | group cl:ppCL < w:prep/ (1) | 120170230011 |
| SRC.SE2.2KGS.2.23-25 | S1 2KI 2:23 | 1 | group cl:ClCl < cl:Np2CL/ (1) | 120020230201 |
| SRC.SE2.2KGS.22.8-20 | S10 2KI 22:17 | 1 | group cl:ppCL < w:prep/ (1) | 120220170011 |
| SRC.SE2.2KGS.22.8-20 | S6 2KI 22:13 | 1 | group cl:ppCL < w:prep/ (1) | 120220130241 |
| SRC.SE2.2KGS.4.1-7 | S1 2KI 4:1 | 3 | clause cl:S-V-O < adjp:CL2Adjp/o (3) | 120040010181, 120040010191, 120040010201 |
| SRC.SE2.2KGS.6.15-23 | S1 2KI 6:15 | 1 | clause cl:ADV-V < w:ij.interrogative/adv (1) | 120060150191 |
| SRC.SE2.2SAM.13.1-22 | S12 2SA 13:12 | 1 | group cl:ClCl < cl:ADV2CL/ (1) | 100130120031 |
| SRC.SE2.2SAM.13.1-22 | S16 2SA 13:16 | 13 | note clause without a predicate (13) | 100130160041, 100130160051, 100130160052, 100130160061, 100130160062, 100130160071, 100130160072, 100130160081, 100130160082, 100130160091, 100130160101, 100130160111, 100130160112 |
| SRC.SE2.2SAM.21.1-14 | S1 2SA 21:1 | 1 | group cl:ppCL < w:prep/ (1) | 100210010221 |
| SRC.SE2.2SAM.21.1-14 | S10 2SA 21:10 | 1 | group cl:ppCL < w:prep/ (1) | 100210100131 |
| SRC.SE2.2SAM.21.1-14 | S5 2SA 21:5 | 17 | group : < cl:Np2CL/ (17) | 100210050041, 100210050042, 100210050051, 100210050061, 100210050062, 100210050071, 100210050072, 100210050081, 100210050091, 100210050092, 100210050101, 100210050111, 100210050112, 100210050121, 100210050122, 100210050131, 100210050141 |
| SRC.SE2.2SAM.6.6-11 | S3 2SA 6:8 | 1 | group cl:ppCL < w:prep/ (1) | 100060080031 |
| SRC.SE2.2SAM.6.6-11 | S4 2SA 6:9 | 1 | clause cl:ADV-V-PP-S < w:ij.interrogative/adv (1) | 100060090081 |
| SRC.SE2.ESTH.1.10-22 | S6 EST 1:15 | 1 | group cl:ppCL < w:prep/ (1) | 170010150061 |
| SRC.SE2.ESTH.8.7-17.9.1-16 | S1 EST 8:7 | 1 | group cl:ppCL < w:prep/ (1) | 170080070171 |
| SRC.SE2.ESTH.8.7-17.9.1-16 | S1 EST 9:1 | 35 | note clause without a predicate (35) | 170090010012, 170090010013, 170090010021, 170090010031, 170090010041, 170090010051, 170090010061, 170090010071, 170090010072, 170090010081, 170090010091, 170090010101, 170090010102, 170090010111, 170090010121, 170090010131, 170090010141, 170090010142, 170090010151, 170090010152, 170090010153, 170090010161, 170090010162, 170090010171, 170090010171ה, 170090010172, 170090010181, 170090010191, 170090010201, 170090010211, 170090010212, 170090010221, 170090010222, 170090010231, 170090010232 |
| SRC.SE2.ESTH.8.7-17.9.1-16 | S13 EST 9:13 | 2 | clause cl:V-ADV-PP-PP < w:cj.affirmation/adv (2) | 170090130081, 170090130091 |
| SRC.SE2.EZRA.3.10-13 | S2 EZR 3:11 | 1 | group cl:ppCL < w:prep/ (1) | 150030110191 |
| SRC.SE2.JOSH.2.1-21 | S11 JOS 2:11 | 2 | phrase np:NpPp < pp:PpPp/ (2) | 060020110191, 060020110192 |
| SRC.SE2.JOSH.22.10-34 | S10 JOS 22:19 | 1 | clause cl:O-PP-V-PP < w:prep/pp (1) | 060220190231 |
| SRC.SE2.JOSH.22.10-34 | S13 JOS 22:22 | 6 | note clause without a predicate (2), note clause without a predicate (4) | 060220220131, 060220220132, 060220220151, 060220220152, 060220220161, 060220220162 |
| SRC.SE2.JOSH.22.10-34 | S17 JOS 22:26 | 4 | note clause without a predicate (2), note clause without a predicate (2) | 060220260091, 060220260092, 060220260111, 060220260112 |
| SRC.SE2.JOSH.22.10-34 | S19 JOS 22:28 | 4 | note clause without a predicate (2), note clause without a predicate (2) | 060220280191, 060220280192, 060220280211, 060220280212 |
| SRC.SE2.JOSH.22.10-34 | S20 JOS 22:29 | 2 | phrase ijp:IjpX < w:ij.interjection/ (1), clause cl:P-PP-PP-PP < ijp:IjpX/p (2) | 060220290011, 060220290012 |
| SRC.SE2.JOSH.22.10-34 | S8 JOS 22:17 | 1 | group cl:PtclCL < w:ptcl.interrogative/ (1) | 060220170011 |
| SRC.SE2.JOSH.5.13-15 | S2 JOS 5:14 | 1 | group : < cl:ADV2CL/ (1) | 060050140021 |
| SRC.SE2.JUDG.19.22-30 | S2 JDG 19:23 | 1 | group cl:ClCl < cl:ADV2CL/ (1) | 070190230081 |
| SRC.SE2.JUDG.19.22-30 | S7 JDG 19:28 | 1 | clause cl:P-S < w:verb.participle active/s (1) | 070190280061 |
| SRC.SE2.JUDG.2.10-19 | S7 JDG 2:16 | 1 | clause cl:V-S-O < w:verb.participle active/o (1) | 070020160031 |
| SRC.SE2.JUDG.2.10-19 | S9 JDG 2:18 | 1 | clause cl:V-S-PP-O < w:verb.participle active/o (1) | 070020180051 |
| SRC.SE2.JUDG.6.11-24 | S14 JDG 6:24 | 2 | clause cl:V-PP-O < np:CL2NP/o (2) | 070060240081, 070060240091 |
| SRC.SE2.NEH.8.1-12 | S10 NEH 8:10 | 5 | clause cl:P-S-PP < w:verb.participle active/s (1), phrase pp:PrepNp < np:CL2NP/ (4), clause cl:V-O-PP < pp:PrepNp/pp (5) | 160080100101, 160080100102, 160080100111, 160080100121, 160080100122 |
| SRC.SE2.NEH.8.1-12 | S8 NEH 8:8 | 1 | clause cl:V-PP-ADV < w:verb.participle passive/adv (1) | 160080080051 |
| SRC.SE2.RUTH.4.1-17 | S14 RUT 4:14 | 1 | clause cl:ADV-V-PP-O-ADV < w:verb.participle active/o (1) | 080040140111 |
| SRC.SE3.ECCL.4.1-3 | S1 ECC 4:1 | 2 | clause cl:P-PP-S < w:verb.participle active/s (1), clause cl:P-PP-S < w:verb.participle active/s (1) | 210040010161, 210040010221 |
| SRC.SE3.ECCL.5.1-7 | S7 ECC 5:6 | 3 | note clause without a predicate (3) | 210050060021, 210050060022, 210050060031 |
| SRC.SE3.ECCL.5.8-12 | S5 ECC 5:11 | 1 | note clause without a predicate (1) | 210050110051 |
| SRC.SE3.ECCL.8.11-14 | S2 ECC 8:12 | 1 | clause cl:S-V-O-ADV < w:verb.participle active/s (1) | 210080120021 |
| SRC.SE3.JOB.24.1-14 | S14 JOB 24:14 | 1 | clause cl:PP-V-S < w:verb.participle active/s (1) | 180240140031 |
| SRC.SE3.JOB.29.11-17 | S2 JOB 29:12 | 1 | clause cl:ADV-S-P < w:verb.participle active/s (1) | 180290120071 |
| SRC.SE3.JOB.38.4-5 | S1 JOB 38:4 | 1 | clause cl:ADV-V-PP < w:ptcl.interrogative/adv (1) | 180380040011 |
| SRC.SE3.JOB.4.7-9 | S1 JOB 4:7 | 1 | clause cl:ADV-S-V < w:ptcl.interrogative/adv (1) | 180040070072 |
| SRC.SE3.JOB.42.7-17 | S1 JOB 42:7 | 2 | group cl:ppCL < w:prep/ (1), clause cl:ADV-V-PP-O-PP < w:verb.participle active/o (1) | 180420070021, 180420070241 |
| SRC.SE3.JOB.42.7-17 | S2 JOB 42:8 | 1 | clause cl:ADV-V-PP-O-PP < w:verb.participle active/o (1) | 180420080311 |
| SRC.SE3.JOB.9.22-24 | S3 JOB 9:24 | 3 | clause cl:ADV-P-S < w:cj/adv (1), group cl:ClCl2 < cl:cjpCLx/ (2) | 180090240101, 180090240081, 180090240091 |
| SRC.SE3.PROV.1.1-6 | S3 PRO 1:3 | 1 | phrase np:NPofNP < w:verb.infinitive absolute/ (1) | 200010030031 |
| SRC.SE3.PROV.1.1-6 | S5 PRO 1:5 | 1 | clause cl:S-O-V < w:verb.participle active/s (1) | 200010050052 |
| SRC.SE3.PS.10.1-18 | S14 PSA 10:14 | 1 | clause cl:ADV-S-V-O < w:verb.participle active/o (1) | 190100140151 |
| SRC.SE3.PS.10.1-18 | S3 PSA 10:3 | 1 | clause cl:S-V < w:verb.participle active/s (1) | 190100030072 |
| SRC.SE3.PS.109.6-15 | S6 PSA 109:11 | 1 | clause cl:V-S-PP < w:verb.participle active/s (1) | 191090110021 |
| SRC.SE3.PS.115.1-8 | S1 PSA 115:1 | 2 | note clause without a predicate (2) | 191150010051, 191150010052 |
| SRC.SE3.PS.137.1-9 | S4 PSA 137:4 | 1 | clause cl:ADV-V-O-PP < w:ij.interrogative/adv (1) | 191370040011 |
| SRC.SE3.PS.146.3-9 | S5 PSA 146:7 | 1 | clause cl:S-V-O < w:verb.participle passive/o (1) | 191460070091 |
| SRC.SE3.PS.146.3-9 | S6 PSA 146:8 | 1 | clause cl:S-V-O < w:verb.participle passive/o (1) | 191460080061 |
| SRC.SE3.PS.15.1-5 | S4 PSA 15:4 | 1 | clause cl:V-PP-S < w:verb.participle active/s (1) | 190150040031 |
| SRC.SE3.PS.2.1-12 | S2 PSA 2:2 | 1 | clause cl:S-V-ADV-PP < w:verb.participle active/s (1) | 190020020042 |
| SRC.SE3.PS.37.1-11 | S9 PSA 37:9 | 1 | clause cl:S-V < w:verb.participle active/s (1) | 190370090021 |
| SRC.SE3.PS.49.5-20 | S16 PSA 49:21 | 2 | note clause without a predicate (2) | 190490210021, 190490210022 |
| SRC.SE3.PS.72.1-14 | S12 PSA 72:12 | 4 | clause cl:P-S-PP < w:verb.participle active/s (1), phrase np:Conj3Np < np:CL2NP/ (4) | 190720120062, 190720120071, 190720120081, 190720120082 |
| SRC.SE3.PS.72.1-14 | S4 PSA 72:4 | 1 | clause cl:V-O < w:verb.participle active/o (1) | 190720040081 |
| SRC.SE3.PS.94.1-23 | S10 PSA 94:10 | 1 | phrase cl:PtclCL < w:ptcl.interrogative/ (1) | 190940100011 |
| SRC.SE3.PS.94.1-23 | S13 PSA 94:13 | 1 | group cl:ppCL < w:prep/ (1) | 190940130051 |
| SRC.SE3.PS.94.1-23 | S20 PSA 94:20 | 1 | group cl:PtclCL < w:ptcl.interrogative/ (1) | 190940200011 |
| SRC.SE3.PS.94.1-23 | S3 PSA 94:3 | 4 | phrase pp:PrepNp < w:ptcl.interrogative/ (1), fragment cl:PP-S < pp:PrepNp/pp (2), phrase pp:PrepNp < w:ptcl.interrogative/ (1), clause cl:PP-S-V < pp:PrepNp/pp (2) | 190940030011, 190940030021, 190940030051, 190940030061 |
| SRC.SE3.PS.94.1-23 | S8 PSA 94:8 | 1 | clause cl:ADV-V < w:ptcl.interrogative/adv (1) | 190940080051 |
| SRC.SE3.PS.94.1-23 | S9 PSA 94:9 | 1 | phrase cl:PtclCL < w:ptcl.interrogative/ (1) | 190940090011 |
| SRC.SE3.SONG.1.5-6 | S1 SNG 1:5 | 2 | group cl:ClCl < cl:Np2CL/ (2) | 220010050041, 220010050051 |
| SRC.SE3.SONG.2.7 | S1 SNG 2:7 | 1 | group cl:ppCL < w:prep/ (1) | 220020070151 |
| SRC.SE3.SONG.4.1-7 | S6 SNG 4:6 | 1 | group cl:ppCL < w:prep/ (1) | 220040060011 |
| SRC.SE3.SONG.5.2-8 | S2 SNG 5:3 | 2 | clause cl:ADV-V-O < w:ij.interrogative/adv (1), clause cl:ADV-V-O < w:ij.interrogative/adv (1) | 220050030041, 220050030091 |
| SRC.SE4.DAN.2.31-45 | S1 DAN 2:31 | 1 | phrase : < w:verb.qatal/ (1) | 270020310041 |
| SRC.SE4.DAN.2.31-45 | S11 DAN 2:41 | 1 | phrase : < w:verb.yiqtol/ (1) | 270020410151 |
| SRC.SE4.DAN.2.31-45 | S12 DAN 2:42 | 1 | clause cl:S-V-O < w:verb.participle passive/o (1) | 270020420161 |
| SRC.SE4.DAN.2.31-45 | S13 DAN 2:43 | 2 | phrase : < w:verb.yiqtol/ (1), phrase : < w:verb.yiqtol/ (1) | 270020430091, 270020430131 |
| SRC.SE4.DAN.2.31-45 | S4 DAN 2:34 | 2 | phrase : < w:verb.qatal/ (1), group cl:ppCL < w:prep/ (1) | 270020340021, 270020340031 |
| SRC.SE4.DAN.3.16-18 | S3 DAN 3:18 | 1 | phrase : < w:verb.yiqtol/ (1) | 270030180041 |
| SRC.SE4.DAN.4.24-34 | S10 DAN 4:30 | 1 | group cl:ppCL < w:prep/ (1) | 270040300171 |
| SRC.SE4.DAN.4.24-34 | S2 DAN 4:22 | 1 | group cl:ppCL < w:prep/ (1) | 270040220221 |
| SRC.SE4.DAN.4.24-34 | S3 DAN 4:23 | 1 | group cl:ppCL < w:prep/ (1) | 270040230111 |
| SRC.SE4.DAN.4.24-34 | S6 DAN 4:26 | 1 | phrase : < w:verb.qatal/ (1) | 270040260111 |
| SRC.SE4.DAN.4.24-34 | S9 DAN 4:29 | 1 | group cl:ppCL < w:prep/ (1) | 270040290181 |
| SRC.SE4.DAN.6.10-23 | S1 DAN 6:11 | 2 | group cl:ppCL < w:prep/ (1), phrase : < w:verb.qatal/ (1) | 270060110021, 270060110291 |
| SRC.SE4.DAN.6.10-23 | S11 DAN 6:21 | 1 | group cl:PtclCL < w:ptcl.interrogative/ (1) | 270060210221 |
| SRC.SE4.DAN.6.10-23 | S12 DAN 6:22 | 1 | group : < w:adv/ (1) | 270060220011 |
| SRC.SE4.DAN.6.10-23 | S2 DAN 6:12 | 1 | group : < w:adv/ (1) | 270060120011 |
| SRC.SE4.DAN.6.10-23 | S5 DAN 6:15 | 3 | group cl:ppCL < w:prep/ (1), phrase : < w:verb.qatal/ (1), group : < w:adv/ (1) | 270060150031, 270060150171, 270060150011 |
| SRC.SE4.DAN.6.10-23 | S6 DAN 6:16 | 1 | group cl:ADV-PP < w:adv.negative/adv (1) | 270060160221 |
| SRC.SE4.DAN.6.10-23 | S9 DAN 6:19 | 1 | group : < w:adv/ (1) | 270060190011 |
| SRC.SE4.DAN.9.24-27 | S3 DAN 9:26 | 1 | clause cl:V-S < w:verb.participle active/s (1) | 270090260211 |
| SRC.SE4.DAN.9.24-27 | S4 DAN 9:27 | 2 | clause cl:P-S < w:verb.participle active/s (1), group cl:ppCL < w:prep/ (1) | 270090270141, 270090270152 |
| SRC.SE4.EZEK.1.4-28 | S13 EZK 1:16 | 9 | clause cl:S-P < pp:PpRelp/p (9) | 260010160111, 260010160112, 260010160121, 260010160131, 260010160132, 260010160141, 260010160142, 260010160151, 260010160152 |
| SRC.SE4.EZEK.13.1-16 | S3 EZK 13:3 | 2 | clause cl:ADV-V < w:prep.negative/adv (1), group cl:ppCL < w:prep/ (1) | 260130030133, 260130030132 |
| SRC.SE4.EZEK.16.48-50 | S2 EZK 16:49 | 1 | phrase np:NPofNP < w:verb.infinitive absolute/ (1) | 260160490111 |
| SRC.SE4.EZEK.28.11-19 | S5 EZK 28:15 | 1 | group cl:ppCL < w:prep/ (1) | 260280150061 |
| SRC.SE4.EZEK.3.16-21 | S2 EZK 3:17 | 1 | clause cl:O2-V-O-PP < w:verb.participle active/o2 (1) | 260030170031 |
| SRC.SE4.EZEK.3.16-21 | S3 EZK 3:18 | 1 | group cl:ppCL < w:prep/ (1) | 260030180011 |
| SRC.SE4.EZEK.33.10-20 | S1 EZK 33:10 | 1 | clause cl:ADV-V < w:ij.interrogative/adv (1) | 260330100182 |
| SRC.SE4.EZEK.47.1-12.22-23 | S1 EZK 47:1 | 2 | clause cl:S-V-PP-PP < pp:PpPp/pp (2) | 260470010181, 260470010182 |
| SRC.SE4.EZEK.8.5-18 | S12 EZK 8:16 | 2 | clause cl:S-P < w:adv.common/p (2) | 260080160241, 260080160242 |
| SRC.SE4.ISA.10.1-4 | S1 ISA 10:1 | 8 | group cl:ClCl < cl:Np2CL/ (8) | 230100010021, 230100010022, 230100010031, 230100010041, 230100010051, 230100010052, 230100010061, 230100010071 |
| SRC.SE4.ISA.10.1-4 | S4 ISA 10:4 | 1 | clause cl:ADV-V-PP < w:prep/adv (1) | 230100040011 |
| SRC.SE4.ISA.13.9-16 | S6 ISA 13:14 | 2 | clause cl:P-S < w:verb.participle active/s (1), phrase np:NpaNp < np:CL2NP/ (2) | 230130140052, 230130140061 |
| SRC.SE4.ISA.14.12-15 | S1 ISA 14:12 | 1 | clause cl:ADV-V-PP < w:ij.interrogative/adv (1) | 230140120011 |
| SRC.SE4.ISA.29.13-16 | S2 ISA 29:14 | 1 | phrase advp:AdvpandAdvp < w:verb.infinitive absolute/ (1) | 230290140081 |
| SRC.SE4.ISA.29.13-16 | S3 ISA 29:15 | 7 | group cl:ClCl < cl:Np2CL/ (7) | 230290150021, 230290150022, 230290150031, 230290150032, 230290150041, 230290150042, 230290150051 |
| SRC.SE4.ISA.35.1-10 | S2 ISA 35:2 | 1 | phrase np:NpaNp < w:verb.infinitive construct/ (1) | 230350020062 |
| SRC.SE4.ISA.35.1-10 | S9 ISA 35:9 | 1 | clause cl:V-S < w:verb.participle passive/s (1) | 230350090131 |
| SRC.SE4.ISA.40.1-11 | S11 ISA 40:11 | 1 | clause cl:O-V < w:verb.participle active/o (1) | 230400110091 |
| SRC.SE4.ISA.43.1-7 | S4 ISA 43:4 | 1 | group cl:ppCL < w:prep/ (1) | 230430040011 |
| SRC.SE4.ISA.43.10-13 | S4 ISA 43:13 | 1 | clause cl:P-PP-S < w:verb.participle active/s (1) | 230430130071 |
| SRC.SE4.ISA.44.9-20 | S2 ISA 44:10 | 1 | group cl:ppCL < w:prep/ (1) | 230440100061 |
| SRC.SE4.ISA.45.18-23 | S1 ISA 45:18 | 1 | clause cl:P-S < w:adv/s (1) | 230450180221 |
| SRC.SE4.ISA.45.18-23 | S5 ISA 45:22 | 1 | clause cl:P-S < w:adv/s (1) | 230450220111 |
| SRC.SE4.ISA.5.8-23 | S10 ISA 5:17 | 1 | clause cl:ADV-S-V < w:verb.participle active/s (1) | 230050170061 |
| SRC.SE4.ISA.5.8-23 | S13 ISA 5:20 | 27 | group cl:ClCl < cl:Np2CL/ (27) | 230050200021, 230050200022, 230050200031, 230050200031ה, 230050200032, 230050200041, 230050200051, 230050200052, 230050200052ה, 230050200053, 230050200061, 230050200071, 230050200081, 230050200091, 230050200092, 230050200101, 230050200102, 230050200111, 230050200112, 230050200121, 230050200131, 230050200141, 230050200142, 230050200151, 230050200152, 230050200161, 230050200162 |
| SRC.SE4.ISA.5.8-23 | S15 ISA 5:22 | 10 | group cl:ClCl < cl:Np2CL/ (10) | 230050220021, 230050220031, 230050220032, 230050220041, 230050220051, 230050220052, 230050220061, 230050220071, 230050220072, 230050220081 |
| SRC.SE4.ISA.5.8-23 | S2 ISA 5:9 | 1 | clause cl:P-S < w:verb.participle active/s (1) | 230050090131 |
| SRC.SE4.ISA.52.13-53.2 | S5 ISA 53:2 | 1 | note clause without a predicate (1) | 230530020141 |
| SRC.SE4.JER.1.4-10 | S3 JER 1:6 | 1 | clause cl:ADV-V-O < w:verb.infinitive construct/o (1) | 240010060081 |
| SRC.SE4.JER.12.1-4 | S4 JER 12:4 | 2 | phrase pp:PrepNp < w:ptcl.interrogative/ (1), clause cl:PP-V-S < pp:PrepNp/pp (2) | 240120040011, 240120040021 |
| SRC.SE4.JER.20.7-18 | S3 JER 20:9 | 1 | clause cl:V-O < w:verb.infinitive construct/o (1) | 240200090151 |
| SRC.SE4.JER.20.7-18 | S4 JER 20:10 | 1 | group cl:PtclCL < w:adv/ (1) | 240200100141 |
| SRC.SE4.JER.20.7-18 | S8 JER 20:14 | 1 | clause cl:S-ADV-V-O < w:verb.participle passive/o (1) | 240200140121 |
| SRC.SE4.JER.22.13-17 | S4 JER 22:16 | 4 | phrase np:DetNP < np:CL2NP/ (3), clause cl:ADV-S-P < np:DetNP/p (4) | 240220160091, 240220160092, 240220160101, 240220160102 |
| SRC.SE4.JER.23.16-32 | S11 JER 23:26 | 2 | phrase pp:PrepNp < w:ptcl.interrogative/ (1), phrase cl:PP2CL < pp:PrepNp/pp (2), group cl:CLaCL < cl:PP2CL/ (2) | 240230260011, 240230260021 |
| SRC.SE4.JER.26.1-19 | S19 JER 26:19 | 1 | group cl:PtclCL < w:ptcl.interrogative/ (1) | 240260190011 |
| SRC.SE4.JER.26.1-19 | S3 JER 26:3 | 1 | group cl:PtclCL < w:adv/ (1) | 240260030011 |
| SRC.SE4.JER.26.1-19 | S9 JER 26:9 | 1 | clause cl:P-S < w:verb.participle active/s (1) | 240260090141 |
| SRC.SE4.JER.31.35-36 | S1 JER 31:35 | 12 | phrase np:Np-Appos < np:CL2NP/ (12) | 240310350041, 240310350051, 240310350061, 240310350062, 240310350071, 240310350081, 240310350091, 240310350101, 240310350102, 240310350111, 240310350112, 240310350121 |
| SRC.SE4.JER.5.22 | S1 JER 5:22 | 2 | note clause without a predicate (2) | 240050220151, 240050220161 |
| SRC.SE4.JER.6.13-15 | S3 JER 6:15 | 1 | clause cl:O-ADV-V < w:verb.infinitive construct/o (1) | 240060150101 |
| SRC.SE4.JER.8.8-9 | S1 JER 8:8 | 1 | clause cl:ADV-V-O < w:ij.interrogative/adv (1) | 240080080011 |
| SRC.SE4.LAM.1.1-12 | S1 LAM 1:1 | 1 | clause cl:ADV-V-ADV-S < w:ij.interrogative/adv (1) | 250010010011 |
| SRC.SE4.LAM.1.1-12 | S11 LAM 1:11 | 1 | clause cl:V-O < w:verb.participle active/o (1) | 250010110171 |
| SRC.SE4.LAM.1.1-12 | S2 LAM 1:2 | 1 | clause cl:P-PP-S-PP < w:verb.participle active/s (1) | 250010020091 |
| SRC.SE4.LAM.1.1-12 | S7 LAM 1:7 | 1 | clause cl:P-S-PP < w:verb.participle active/s (1) | 250010070171 |
| SRC.SE4.LAM.1.1-12 | S9 LAM 1:9 | 1 | clause cl:P-S-PP < w:verb.participle active/s (1) | 250010090091 |
| SRC.SE4.LAM.4.1-13 | S1 LAM 4:1 | 1 | clause cl:ADV-V-S < w:ij.interrogative/adv (1) | 250040010011 |
| SRC.SE4.LAM.4.1-13 | S13 LAM 4:13 | 14 | note clause without a predicate (14) | 250040130011, 250040130012, 250040130021, 250040130022, 250040130031, 250040130041, 250040130042, 250040130051, 250040130052, 250040130061, 250040130062, 250040130063, 250040130071, 250040130081 |
| SRC.SE4.LAM.4.1-13 | S2 LAM 4:2 | 1 | clause cl:ADV-V-PP < w:ij.interrogative/adv (1) | 250040020061 |
| SRC.SE4.LAM.4.1-13 | S4 LAM 4:4 | 1 | clause cl:S-P-PP < w:verb.participle active/s (1) | 250040040101 |
| SRC.SE5.AMOS.1.3-2.8 | S16 AMO 2:3 | 1 | clause cl:V-O-PP < w:verb.participle active/o (1) | 300020030021 |
| SRC.SE5.AMOS.3.1-8 | S3 AMO 3:3 | 1 | group cl:ppCL < w:prep/ (1) | 300030030041 |
| SRC.SE5.AMOS.3.1-8 | S4 AMO 3:4 | 1 | group cl:ppCL < w:prep/ (1) | 300030040111 |
| SRC.SE5.AMOS.8.4-12 | S2 AMO 8:5 | 3 | clause cl:ADV-V-S < w:ptcl.interrogative/adv (1), note clause without a predicate (2) | 300080050021, 300080050072, 300080050073 |
| SRC.SE5.AMOS.8.4-12 | S8 AMO 8:11 | 8 | note clause without a predicate (4), note clause without a predicate (4) | 300080110111, 300080110121, 300080110121ה, 300080110122, 300080110141, 300080110151, 300080110151ה, 300080110152 |
| SRC.SE5.AMOS.9.7-15 | S7 AMO 9:13 | 1 | clause cl:V-S-PP < w:verb.participle active/s (1) | 300090130071 |
| SRC.SE5.HAB.1.12-17 | S2 HAB 1:13 | 1 | clause cl:PP-V-O < w:verb.participle active/o (1) | 350010130121 |
| SRC.SE5.HAB.2.6-20 | S1 HAB 2:6 | 12 | phrase pp:PrepNp < w:ptcl.interrogative/ (1), phrase cl:PP2CL < pp:PrepNp/pp (2), group cl:ClCl < cl:Np2CL/ (10), group cl:ClCl < cl:PP2CL/ (2) | 350020060121, 350020060122, 350020060131, 350020060141, 350020060142, 350020060171, 350020060172, 350020060181, 350020060182, 350020060191, 350020060151, 350020060161 |
| SRC.SE5.HAB.2.6-20 | S14 HAB 2:19 | 1 | fragment cl:O-PP < w:verb.imperative/o (1) | 350020190051 |
| SRC.SE5.HAB.2.6-20 | S15 HAB 2:20 | 3 | group cl:ClCl < cl:Np2CL/ (3) | 350020200061, 350020200071, 350020200072 |
| SRC.SE5.HAB.2.6-20 | S9 HAB 2:14 | 1 | group cl:ppCL < w:prep/ (1) | 350020140081 |
| SRC.SE5.HAG.2.10-19 | S10 HAG 2:19 | 1 | clause cl:ADV-S-ADV-V < w:prep/adv (1) | 370020190042 |
| SRC.SE5.HAG.2.10-19 | S3 HAG 2:12 | 1 | clause cl:V-O < w:adv.negative/o (1) | 370020120251 |
| SRC.SE5.HAG.2.10-19 | S4 HAG 2:13 | 1 | clause cl:V-O < w:verb.yiqtol/o (1) | 370020130131 |
| SRC.SE5.HOS.10.12-13 | S1 HOS 10:12 | 1 | group cl:ppCL < w:prep/ (1) | 280100120141 |
| SRC.SE5.HOS.14.1-9 | S9 HOS 14:10 | 1 | clause cl:S-V-PP < w:verb.participle active/s (1) | 280140100142 |
| SRC.SE5.JOEL.1.1-14 | S2 JOL 1:2 | 5 | group cl:PtclCL < w:ptcl.interrogative/ (1), note clause without a predicate (4) | 290010020081, 290010020121, 290010020122, 290010020131, 290010020132 |
| SRC.SE5.JOEL.2.18-27 | S10 JOL 2:27 | 1 | clause cl:P-S < w:adv/s (1) | 290020270101 |
| SRC.SE5.JOEL.2.18-27 | S3 JOL 2:20 | 15 | note clause without a predicate (8), note clause without a predicate (7) | 290020200101, 290020200111, 290020200112, 290020200121, 290020200131, 290020200132, 290020200141, 290020200142, 290020200152, 290020200153, 290020200161, 290020200171, 290020200172, 290020200181, 290020200182 |
| SRC.SE5.JOEL.2.18-27 | S9 JOL 2:26 | 3 | clause cl:V-ADV < w:verb.infinitive absolute/adv (3) | 290020260021, 290020260031, 290020260032 |
| SRC.SE5.JON.1.4-16 | S12 JON 1:15 | 1 | phrase np:NPofNP < w:verb.infinitive construct/ (1) | 320010150092 |
| SRC.SE5.JON.1.4-16 | S3 JON 1:6 | 1 | group cl:PtclCL < w:adv/ (1) | 320010060141 |
| SRC.SE5.JON.1.4-16 | S5 JON 1:8 | 1 | group cl:PtclCL < w:ptcl.interrogative/ (1) | 320010080172 |
| SRC.SE5.JON.4.1-9 | S4 JON 4:4 | 1 | group cl:PtclCL < w:ptcl.interrogative/ (1) | 320040040031 |
| SRC.SE5.JON.4.1-9 | S5 JON 4:5 | 1 | group cl:ppCL < w:prep/ (1) | 320040050151 |
| SRC.SE5.JON.4.1-9 | S9 JON 4:9 | 1 | group cl:PtclCL < w:ptcl.interrogative/ (1) | 320040090051 |
| SRC.SE5.MAL.1.6-14 | S9 MAL 1:14 | 2 | clause cl:V-S < w:verb.participle active/s (1), clause cl:V-O-PP < w:verb.participle passive/o (1) | 390010140021, 390010140081 |
| SRC.SE5.MAL.2.10-16 | S5 MAL 2:14 | 1 | group cl:ppCL < w:prep/ (1) | 390020140041 |
| SRC.SE5.MAL.2.10-16 | S7 MAL 2:16 | 1 | clause cl:V-O < w:verb.infinitive construct/o (1) | 390020160031 |
| SRC.SE5.MIC.2.1-5 | S1 MIC 2:1 | 8 | group cl:ClCl < cl:Np2CL/ (8) | 330020010021, 330020010031, 330020010041, 330020010042, 330020010051, 330020010061, 330020010071, 330020010072 |
| SRC.SE5.MIC.2.1-5 | S4 MIC 2:4 | 1 | clause cl:ADV-V-PP < w:ij.interrogative/adv (1) | 330020040151 |
| SRC.SE5.MIC.4.1-5 | S4 MIC 4:4 | 1 | clause cl:P-S < w:verb.participle active/s (1) | 330040040081 |
| SRC.SE5.MIC.5.2-5 | S1 MIC 5:1 | 1 | clause cl:V-O-PP < w:verb.participle active/o (1) | 330050010131 |
| SRC.SE5.MIC.5.2-5 | S2 MIC 5:2 | 1 | clause cl:S-V < w:verb.participle active/s (1) | 330050020051 |
| SRC.SE5.NAH.2.11-13 | S1 NAM 2:12 | 1 | clause cl:P-S < w:verb.participle active/s (1) | 340020120151 |
| SRC.SE5.NAH.3.1-7.18-19 | S1 NAM 3:1 | 2 | group cl:ClCl < cl:Np2CL/ (2) | 340030010021, 340030010031 |
| SRC.SE5.NAH.3.1-7.18-19 | S1 NAM 3:18 | 1 | clause cl:P-S < w:verb.participle active/s (1) | 340030180121 |
| SRC.SE5.NAH.3.1-7.18-19 | S7 NAM 3:7 | 1 | clause cl:PP-V-O-PP < w:verb.participle active/o (1) | 340030070141 |
| SRC.SE5.ZECH.1.1-6 | S5 ZEC 1:5 | 1 | group cl:PtclCL < w:ptcl.interrogative/ (1) | 380010050051 |
| SRC.SE5.ZECH.3.1-10 | S3 ZEC 3:3 | 9 | clause cl:S-V-O < adjp:CL2Adjp/o (9) | 380030030031, 380030030041, 380030030051, 380030030061, 380030030062, 380030030071, 380030030072, 380030030081, 380030030082 |
| SRC.SE5.ZECH.4.6-10 | S1 ZEC 4:6 | 7 | note clause without a predicate (2), note clause without a predicate (2), note clause without a predicate (3) | 380040060121, 380040060122, 380040060141, 380040060142, 380040060171, 380040060172, 380040060173 |
| SRC.SE5.ZECH.4.6-10 | S2 ZEC 4:7 | 4 | phrase np:NPofNP < np:CL2NP/ (4) | 380040070131, 380040070141, 380040070151, 380040070152 |
| SRC.SE5.ZEPH.2.1-3 | S3 ZEP 2:3 | 1 | group cl:PtclCL < w:adv/ (1) | 360020030141 |
| SRC.SE5.ZEPH.3.1-8 | S1 ZEP 3:1 | 7 | group cl:ClCl < cl:Np2CL/ (7) | 360030010021, 360030010031, 360030010032, 360030010041, 360030010042, 360030010051, 360030010052 |
| SRC.SE5.ZEPH.3.1-8 | S6 ZEP 3:6 | 2 | clause cl:P-S < w:verb.participle active/s (1), clause cl:P-S < w:verb.participle active/s (1) | 360030060081, 360030060141 |
| SRC.SE5.ZEPH.3.1-8 | S8 ZEP 3:8 | 17 | clause cl:S-P < pp:PpPpPp/p (17) | 360030080111, 360030080112, 360030080121, 360030080131, 360030080132, 360030080133, 360030080141, 360030080151, 360030080152, 360030080161, 360030080162, 360030080171, 360030080172, 360030080181, 360030080191, 360030080201, 360030080202 |
| SRC.SE5.ZEPH.3.9-13 | S5 ZEP 3:13 | 1 | clause cl:P-S < w:verb.participle active/s (1) | 360030130191 |
| SRC.SE6.LUKE.10.38-42 | S6 LUK 10:41 LUK 10:42 | 3 | phrase : < w:verb/ (1), group cl:CLaCL < :/ (2) | 42010041011, 42010042005, 42010042006 |
| SRC.SE6.LUKE.11.37-54 | S15 LUK 11:49 LUK 11:50 LUK 11:51 | 1 | phrase : < w:verb/ (1) | 42011049020 |
| SRC.SE6.LUKE.11.37-54 | S16 LUK 11:51 | 1 | clause cl:ClCl2 < w:ptcl/aux (1) | 42011051015 |
| SRC.SE6.LUKE.11.37-54 | S18 LUK 11:53 LUK 11:54 | 1 | clause cl:ADV-V-S < w:conj/adv (1) | 42011053001 |
| SRC.SE6.LUKE.14.7-24 | S1 LUK 14:7 LUK 14:8 LUK 14:9 | 1 | clause cl:ADV-O-V < w:conj/adv (1) | 42014007008 |
| SRC.SE6.LUKE.16.1-15 | S18 LUK 16:13 | 2 | group cl:CLaCL < :/ (2) | 42016013027, 42016013028 |
| SRC.SE6.LUKE.22.35-38 | S4 LUK 22:37 | 5 | phrase np:Np-Appos < np:NP-CL/ (5) | 42022037012, 42022037013, 42022037014, 42022037015, 42022037016 |
| SRC.SE6.LUKE.6.20-26 | S10 LUK 6:26 | 1 | group cl:ClCl < w:ptcl/aux (1) | 42006026001 |
| SRC.SE6.LUKE.6.20-26 | S9 LUK 6:25 | 1 | group cl:ClCl < w:intj/aux (1) | 42006025008 |
| SRC.SE6.LUKE.7.36-50 | S11 LUK 7:44 | 4 | note clause without a predicate (4) | 42007044018, 42007044019, 42007044020, 42007044021 |
| SRC.SE6.MARK.1.40-45 | S1 MRK 1:40 | 2 | group cl:CLaCL < :/ (2) | 41001040008, 41001040009 |
| SRC.SE6.MARK.10.17-31 | S4 MRK 10:21 | 1 | group :ClCl2 < w:adv/v (1) | 41010021028 |
| SRC.SE6.MARK.11.12-25 | S13 MRK 11:24 | 1 | phrase : < w:verb/ (1) | 41011024009 |
| SRC.SE6.MARK.11.12-25 | S2 MRK 11:13 | 2 | group cl:PtclCL < w:ptcl/ (1), group cl:PtclCL < w:ptcl/ (1) | 41011013010, 41011013009 |
| SRC.SE6.MARK.15.33-41 | S2 MRK 15:34 | 17 | clause cl:ClCl < np:ClCl/o (17) | 41015034010, 41015034011, 41015034012, 41015034013, 41015034014, 41015034015, 41015034016, 41015034017, 41015034018, 41015034019, 41015034020, 41015034021, 41015034022, 41015034023, 41015034024, 41015034025, 41015034026 |
| SRC.SE6.MARK.15.33-41 | S4 MRK 15:36 | 1 | group cl:PtclCL < w:ptcl/ (1) | 41015036015 |
| SRC.SE6.MARK.5.1-20 | S15 MRK 5:15 | 2 | clause cl:CLaCL < :/ (2) | 41005015012, 41005015013 |
| SRC.SE6.MARK.5.1-20 | S16 MRK 5:16 | 4 | group cl:CLaCL < :/ (4) | 41005016010, 41005016011, 41005016012, 41005016013 |
| SRC.SE6.MARK.5.25-34 | S7 MRK 5:33 | 3 | clause cl:S-ADV-ADV-V < vp:Conj2VP/adv (3) | 41005033004, 41005033005, 41005033006 |
| SRC.SE6.MARK.9.14-29 | S11 MRK 9:21 MRK 9:22 | 3 | group cl:ClCl < :/ (3) | 41009022008, 41009022009, 41009022010 |
| SRC.SE6.MARK.9.14-29 | S5 MRK 9:18 | 1 | clause cl:ADV-O-V < w:conj/adv (1) | 41009018002 |
| SRC.SE6.MARK.9.33-42 | S5 MRK 9:36 MRK 9:37 | 4 | group cl:CLaCL < :/ (4) | 41009037022, 41009037023, 41009037024, 41009037025 |
| SRC.SE6.MATT.11.2-19 | S17 MAT 11:18 | 4 | clause cl:V-S-ADV < vp:EitherOrVp/adv (4) | 40011018004, 40011018005, 40011018006, 40011018007 |
| SRC.SE6.MATT.11.2-19 | S18 MAT 11:19 | 2 | clause cl:CLaCL < :/ (2) | 40011019007, 40011019008 |
| SRC.SE6.MATT.11.2-19 | S2 MAT 11:4 | 1 | phrase : < w:verb/ (1) | 40011004013 |
| SRC.SE6.MATT.11.2-19 | S9 MAT 11:9 MAT 11:10 | 1 | clause cl:ClCl2 < w:ptcl/aux (1) | 40011009006 |
| SRC.SE6.MATT.12.1-14 | S11 MAT 12:10 | 1 | group cl:PtclCL < w:ptcl/ (1) | 40012010011 |
| SRC.SE6.MATT.12.1-14 | S4 MAT 12:3 MAT 12:4 | 11 | clause cl:CLaCL < :/ (4), group cl:ClCl < :/ (4), note clause without a predicate (3) | 40012003012, 40012003013, 40012003014, 40012003015, 40012004020, 40012004021, 40012004022, 40012004023, 40012004026, 40012004027, 40012004028 |
| SRC.SE6.MATT.13.1-23 | S12 MAT 13:16 | 6 | article-clause cl:ClCl < np:NPofNP/ (2), group cl:CLaCL < :/ (6) | 40013016008, 40013016009, 40013016010, 40013016011, 40013016012, 40013016013 |
| SRC.SE6.MATT.13.1-23 | S20 MAT 13:23 | 6 | group cl:CLaCL < :/ (2), group cl:aCLaCLaCL < :/ (4) | 40013023014, 40013023015, 40013023022, 40013023020, 40013023021, 40013023023 |
| SRC.SE6.MATT.13.1-23 | S4 MAT 13:4 MAT 13:5 MAT 13:6 MAT 13:7 MAT 13:8 | 12 | group cl:ClCl2 < :/ (12) | 40013004007, 40013004006, 40013004008, 40013004009, 40013004010, 40013004011, 40013004012, 40013004013, 40013004014, 40013004015, 40013004016, 40013004017 |
| SRC.SE6.MATT.13.1-23 | S9 MAT 13:13 | 1 | phrase : < w:verb/ (1) | 40013013016 |
| SRC.SE6.MATT.13.44-50 | S4 MAT 13:47 MAT 13:48 | 2 | group cl:CLaCL < :/ (2) | 40013048008, 40013048009 |
| SRC.SE6.MATT.15.21-28 | S8 MAT 15:27 | 1 | group cl:ClCl < w:ptcl/aux (1) | 40015027004 |
| SRC.SE6.MATT.21.12-17 | S4 MAT 21:16 | 1 | clause cl:ClCl2 < w:ptcl/aux (1) | 40021016013 |
| SRC.SE6.MATT.23.13-39 | S21 MAT 23:34 MAT 23:35 | 1 | phrase : < w:verb/ (1) | 40023034017 |
| SRC.SE6.MATT.23.13-39 | S4 MAT 23:17 | 7 | fragment cl:CLaCL < :/ (7) | 40023017010, 40023017011, 40023017012, 40023017013, 40023017014, 40023017015, 40023017016 |
| SRC.SE6.MATT.23.13-39 | S6 MAT 23:19 | 7 | fragment cl:CLaCL < :/ (7) | 40023019007, 40023019008, 40023019009, 40023019010, 40023019011, 40023019012, 40023019013 |
| SRC.SE6.MATT.28.1-10 | S14 MAT 28:10 | 1 | clause cl:ADV-O-V < w:conj/adv (1) | 40028010018 |
| SRC.SE6.MATT.28.1-10 | S3 MAT 28:2 | 2 | group cl:CLaCL < :/ (2) | 40028002012, 40028002013 |
| SRC.SE6.MATT.28.1-10 | S8 MAT 28:6 | 1 | group :ClCl2 < w:adv/v (1) | 40028006008 |
| SRC.SE6.MATT.6.1-8.19-34 | S1 MAT 6:19 | 1 | phrase : < w:verb/ (1) | 40006019018 |
| SRC.SE6.MATT.6.1-8.19-34 | S19 MAT 6:30 | 3 | note clause without a predicate (3) | 40006030019, 40006030020, 40006030021 |
| SRC.SE6.MATT.6.1-8.19-34 | S2 MAT 6:20 | 1 | phrase : < w:verb/ (1) | 40006020019 |
| SRC.SE6.MATT.6.1-8.19-34 | S3 MAT 6:21 | 1 | clause cl:P-VC-S < w:conj/p (1) | 40006021001 |
| SRC.SE6.MATT.6.1-8.19-34 | S9 MAT 6:24 | 2 | group cl:CLaCL < :/ (2) | 40006024026, 40006024027 |
| SRC.SE7.ACTS.1.6-14 | S1 ACT 1:6 | 1 | group cl:ClCl2 < w:ptcl/ (1) | 44001006009 |
| SRC.SE7.ACTS.10.1-33 | S1 ACT 10:1 ACT 10:2 ACT 10:3 | 11 | phrase np:NpAdjp < adjp:AdjpaAdjp/ (11) | 44010002011, 44010002012, 44010002013, 44010002014, 44010002015, 44010002016, 44010002017, 44010002018, 44010002019, 44010002020, 44010002021 |
| SRC.SE7.ACTS.10.1-33 | S10 ACT 10:13 | 1 | phrase : < w:verb/ (1) | 44010013010 |
| SRC.SE7.ACTS.10.1-33 | S11 ACT 10:14 | 1 | group cl:ClCl < w:adv/adv (1) | 44010014005 |
| SRC.SE7.ACTS.10.1-33 | S14 ACT 10:17 ACT 10:18 | 1 | group cl:PtclCL < w:ptcl/ (1) | 44010018004 |
| SRC.SE7.ACTS.10.1-33 | S19 ACT 10:23 | 2 | clause cl:ADV-ADV-V-ADV < w:det/adv (2) | 44010023005, 44010023007 |
| SRC.SE7.ACTS.10.1-33 | S20 ACT 10:24 | 2 | clause cl:ADV-V-ADV < w:det/adv (2) | 44010024001, 44010024003 |
| SRC.SE7.ACTS.10.1-33 | S24 ACT 10:27 ACT 10:28 | 1 | phrase : < w:verb/ (1) | 44010028014 |
| SRC.SE7.ACTS.10.1-33 | S7 ACT 10:9 | 2 | clause cl:ADV-ADV-V-S-ADV-ADV-ADV < w:det/adv (2) | 44010009001, 44010009003 |
| SRC.SE7.ACTS.12.1-24 | S32 ACT 12:24 | 1 | phrase : < w:verb/ (1) | 44012024008 |
| SRC.SE7.ACTS.13.1-12 | S10 ACT 13:11 | 1 | group cl:ClCl2 < w:adv/adv (1) | 44013011002 |
| SRC.SE7.ACTS.13.1-12 | S2 ACT 13:2 | 2 | group cl:CLaCL < :/ (2) | 44013002006, 44013002007 |
| SRC.SE7.ACTS.13.1-12 | S3 ACT 13:3 | 2 | clause cl:Conj3CL < :/ (2) | 44013003003, 44013003004 |
| SRC.SE7.ACTS.13.26-48 | S2 ACT 13:27 ACT 13:28 | 10 | group cl:CLaCL < :/ (10) | 44013027012, 44013027013, 44013027014, 44013027015, 44013027016, 44013027017, 44013027018, 44013027019, 44013027020, 44013027021 |
| SRC.SE7.ACTS.14.8-14.18-23 | S4 ACT 14:20 | 2 | clause cl:ADV-V-ADV-ADV < w:det/adv (2) | 44014020012, 44014020013 |
| SRC.SE7.ACTS.16.16-40 | S18 ACT 16:37 | 1 | group cl:CLaCL < w:ptcl/adv (1) | 44016037022 |
| SRC.SE7.ACTS.16.16-40 | S6 ACT 16:19 ACT 16:20 ACT 16:21 | 1 | phrase : < w:verb/ (1) | 44016021010 |
| SRC.SE7.ACTS.17.1-10 | S2 ACT 17:2 ACT 17:3 | 3 | group cl:ClCl < w:verb/ (1), group cl:ClCl < :/ (2) | 44017003001, 44017003002, 44017003003 |
| SRC.SE7.ACTS.17.1-10 | S4 ACT 17:5 | 2 | group cl:CLaCL < :/ (2) | 44017005012, 44017005013 |
| SRC.SE7.ACTS.18.1-17 | S5 ACT 18:6 | 2 | group cl:CLaCL < :/ (2) | 44018006004, 44018006005 |
| SRC.SE7.ACTS.19.1-20 | S1 ACT 19:1 ACT 19:2 | 1 | group cl:PtclCL < w:ptcl/ (1) | 44019002005 |
| SRC.SE7.ACTS.19.1-20 | S10 ACT 19:9 | 1 | phrase : < w:verb/ (1) | 44019009006 |
| SRC.SE7.ACTS.19.1-20 | S2 ACT 19:2 | 1 | group cl:PtclCL < w:ptcl/ (1) | 44019002016 |
| SRC.SE7.ACTS.19.1-20 | S21 ACT 19:20 | 1 | phrase : < w:verb/ (1) | 44019020010 |
| SRC.SE7.ACTS.19.23-41 | S2 ACT 19:24 ACT 19:25 ACT 19:26 | 3 | phrase : < w:verb/ (1), group cl:ClCl < w:verb/ (1), group cl:ClCl < :/ (2) | 44019026002, 44019026003, 44019026004 |
| SRC.SE7.ACTS.21.27-40 | S10 ACT 21:37 | 1 | group cl:PtclCL < w:ptcl/ (1) | 44021037012 |
| SRC.SE7.ACTS.22.1-29 | S11 ACT 22:12 ACT 22:13 | 2 | group cl:CLaCL < :/ (2) | 44022013004, 44022013005 |
| SRC.SE7.ACTS.22.1-29 | S13 ACT 22:14 ACT 22:15 | 1 | phrase : < w:verb/ (1) | 44022015011 |
| SRC.SE7.ACTS.22.1-29 | S18 ACT 22:20 | 2 | clause cl:Conj3CL < :/ (2) | 44022020014, 44022020015 |
| SRC.SE7.ACTS.22.1-29 | S22 ACT 22:25 | 1 | group cl:PtclCL < w:ptcl/ (1) | 44022025014 |
| SRC.SE7.ACTS.22.1-29 | S25 ACT 22:27 | 1 | clause cl:ClCl < w:ptcl/aux (1) | 44022027015 |
| SRC.SE7.ACTS.22.1-29 | S9 ACT 22:10 | 1 | clause cl:ADV-IO-V-ADV < w:conj/adv (1) | 44022010016 |
| SRC.SE7.ACTS.23.1-11 | S8 ACT 23:9 | 2 | group cl:CLaCL < :/ (2) | 44023009028, 44023009029 |
| SRC.SE7.ACTS.25.6-12 | S1 ACT 25:6 | 2 | clause cl:ADV-V-ADV < w:det/adv (2) | 44025006014, 44025006015 |
| SRC.SE7.ACTS.27.21-44 | S17 ACT 27:39 | 1 | clause cl:ClCl2 < w:ptcl/ (1) | 44027039018 |
| SRC.SE7.ACTS.27.21-44 | S2 ACT 27:22 | 2 | clause cl:ClCl < w:det/adv (2) | 44027022002, 44027022003 |
| SRC.SE7.ACTS.28.17-31 | S11 ACT 28:28 | 1 | clause cl:S-ADV-V < w:conj/adv (1) | 44028028015 |
| SRC.SE7.ACTS.28.17-31 | S5 ACT 28:21 | 1 | phrase : < w:verb/ (1) | 44028021022 |
| SRC.SE7.ACTS.3.1-16 | S13 ACT 3:16 | 1 | phrase : < w:verb/ (1) | 44003016012 |
| SRC.SE7.ACTS.3.1-16 | S7 ACT 3:7 ACT 3:8 | 2 | clause cl:Conj3CL < :/ (2) | 44003008014, 44003008015 |
| SRC.SE7.ACTS.5.1-11 | S10 ACT 5:8 | 1 | group cl:PtclCL < w:ptcl/ (1) | 44005008008 |
| SRC.SE7.ACTS.5.1-11 | S11 ACT 5:8 | 1 | fragment cl:ClCl2 < w:ptcl/aux (1) | 44005008016 |
| SRC.SE7.ACTS.5.33-42 | S5 ACT 5:38 ACT 5:39 | 2 | clause cl:ClCl < w:det/adv (2) | 44005038002, 44005038003 |
| SRC.SE7.ACTS.7.1-16.57-60 | S1 ACT 7:1 | 1 | group cl:PtclCL < w:ptcl/ (1) | 44007001005 |
| SRC.SE7.ACTS.7.1-16.57-60 | S12 ACT 7:11 | 3 | group cl:CLaCL < :/ (3) | 44007011010, 44007011011, 44007011012 |
| SRC.SE7.ACTS.7.1-16.57-60 | S5 ACT 7:4 ACT 7:5 | 10 | clause cl:ADV-ADV-V-O-ADV < w:conj/adv (1), group cl:CLaCL < :/ (3), group cl:CLaCL < :/ (6) | 44007004009, 44007005008, 44007005009, 44007005010, 44007005018, 44007005019, 44007005020, 44007005021, 44007005022, 44007005023 |
| SRC.SE7.ACTS.7.1-16.57-60 | S6 ACT 7:6 | 1 | phrase : < w:verb/ (1) | 44007006019 |
| SRC.SE7.ACTS.8.9-24 | S11 ACT 8:22 | 2 | group cl:PtclCL < w:ptcl/ (1), group cl:PtclCL < w:ptcl/ (1) | 44008022012, 44008022013 |
| SRC.SE7.JOHN.1.35-51 | S15 JHN 1:45 | 10 | group cl:CLaCL < :/ (3), group cl:ClCl < np:Np-Appos/ (4), group cl:ClCl < np:NpPp/ (3) | 43001045014, 43001045015, 43001045016, 43001045018, 43001045019, 43001045020, 43001045021, 43001045022, 43001045023, 43001045024 |
| SRC.SE7.JOHN.10.1-9 | S1 JHN 10:1 | 2 | group cl:ClCl2 < :/ (2) | 43010001022, 43010001023 |
| SRC.SE7.JOHN.10.1-9 | S9 JHN 10:8 | 2 | group cl:CLaCL < :/ (2) | 43010008008, 43010008009 |
| SRC.SE7.JOHN.11.1-24 | S4 JHN 11:4 | 6 | group cl:ClCl < :/ (6) | 43011004013, 43011004014, 43011004015, 43011004016, 43011004017, 43011004018 |
| SRC.SE7.JOHN.12.20-31 | S16 JHN 12:29 | 2 | clause cl:CLaCL < :/ (2) | 43012029006, 43012029007 |
| SRC.SE7.JOHN.12.20-31 | S8 JHN 12:26 | 1 | clause cl:P-VC-S < w:conj/p (1) | 43012026008 |
| SRC.SE7.JOHN.14.1-5 | S4 JHN 14:2 | 2 | group cl:ClCl2 < cl:sub-CL/adv (2) | 43014002010, 43014002012 |
| SRC.SE7.JOHN.14.1-5 | S5 JHN 14:3 | 1 | clause cl:P-VC-S < w:conj/p (1) | 43014003016 |
| SRC.SE7.JOHN.14.1-5 | S6 JHN 14:4 | 1 | clause cl:ADV-S-V < w:conj/adv (1) | 43014004002 |
| SRC.SE7.JOHN.15.18-27 | S12 JHN 15:24 | 2 | phrase : < w:verb/ (1), phrase : < w:verb/ (1) | 43015024018, 43015024020 |
| SRC.SE7.JOHN.19.17-29 | S1 JHN 19:17 JHN 19:18 | 10 | note clause without a predicate (7), note clause without a predicate (3) | 43019018005, 43019018006, 43019018007, 43019018008, 43019018009, 43019018010, 43019018011, 43019018012, 43019018014, 43019018015 |
| SRC.SE7.JOHN.19.17-29 | S3 JHN 19:19 | 1 | phrase cl:ClCl < w:verb/ (1) | 43019019012 |
| SRC.SE7.JOHN.19.17-29 | S7 JHN 19:23 | 3 | group cl:ClCl2 < :/ (3) | 43019023019, 43019023020, 43019023021 |
| SRC.SE7.JOHN.19.17-29 | S8 JHN 19:23 | 3 | clause cl:ADV-P-ADV < pp:PrepNp/adv (3) | 43019023027, 43019023028, 43019023029 |
| SRC.SE7.JOHN.2.13-18 | S3 JHN 2:17 | 2 | group cl:ClCl < w:verb/ (1), group cl:ClCl < w:verb/ (1) | 43002017006, 43002017007 |
| SRC.SE7.JOHN.21.1-14 | S16 JHN 21:9 | 2 | group cl:Conj3CL < :/ (2) | 43021009013, 43021009014 |
| SRC.SE7.JOHN.21.1-14 | S20 JHN 21:12 | 1 | phrase :ClCl2 < w:verb/v (1) | 43021012006 |
| SRC.SE7.JOHN.3.22-36 | S15 JHN 3:32 | 1 | phrase : < w:verb/ (1) | 43003032004 |
| SRC.SE7.JOHN.4.1-20.25-42 | S1 JHN 4:1 JHN 4:2 JHN 4:3 | 7 | phrase : < w:verb/ (1), group cl:CLaCL < :/ (4), group cl:ClCl < :/ (2) | 43004001016, 43004002006, 43004002007, 43004002008, 43004002009, 43004001017, 43004001018 |
| SRC.SE7.JOHN.4.1-20.25-42 | S13 JHN 4:12 | 8 | group cl:CLaCL < :/ (8) | 43004012019, 43004012020, 43004012021, 43004012022, 43004012023, 43004012024, 43004012025, 43004012026 |
| SRC.SE7.JOHN.4.1-20.25-42 | S5 JHN 4:28 JHN 4:29 | 2 | group :ClCl2 < w:adv/v (1), group cl:PtclCL < w:ptcl/ (1) | 43004029001, 43004029010 |
| SRC.SE7.JOHN.6.1-15 | S12 JHN 6:11 | 4 | note clause without a predicate (4) | 43006011013, 43006011014, 43006011015, 43006011016 |
| SRC.SE7.JOHN.6.25-36 | S7 JHN 6:31 | 2 | group cl:ClCl < w:verb/ (1), group cl:ClCl < w:verb/ (1) | 43006031011, 43006031012 |
| SRC.SE7.JOHN.6.60-71 | S3 JHN 6:62 | 1 | clause cl:P-VC-ADV < w:conj/p (1) | 43006062009 |
| SRC.SE7.JOHN.7.53-8.11 | S13 JHN 8:11 | 1 | note clause without a predicate (1) | 43008011004 |
| SRC.SE7.JOHN.8.33-47 | S18 JHN 8:44 | 4 | group cl:CLaCL < :/ (4) | 43008044044, 43008044045, 43008044046, 43008044047 |
| SRC.SE7.JOHN.9.8-41 | S1 JHN 9:8 | 2 | clause cl:CLaCL < :/ (2) | 43009008019, 43009008020 |
| SRC.SE7.JOHN.9.8-41 | S25 JHN 9:25 | 1 | group cl:PtclCL < w:ptcl/ (1) | 43009025004 |
| SRC.SE7.JOHN.9.8-41 | S3 JHN 9:9 | 1 | group cl:CLaCL < w:adv/adv (1) | 43009009008 |
| SRC.SE7.JOHN.9.8-41 | S6 JHN 9:11 | 2 | clause cl:CLaCL < :/ (2) | 43009011027, 43009011028 |
| SRC.SE7.JOHN.9.8-41 | S9 JHN 9:13 | 1 | phrase adjp:AdvpAdjp < w:ptcl/ (1) | 43009013007 |
| SRC.SE8.1COR.11.2-16 | S17 1CO 11:16 | 5 | group cl:ClCl2 < :/ (5) | 46011016012, 46011016013, 46011016014, 46011016015, 46011016016 |
| SRC.SE8.1COR.11.2-16 | S7 1CO 11:6 | 1 | phrase : < w:verb/ (1) | 46011006015 |
| SRC.SE8.1COR.6.1-8 | S12 1CO 6:8 | 1 | phrase : < w:verb/ (1) | 46006008005 |
| SRC.SE8.1COR.6.1-8 | S4 1CO 6:3 | 1 | fragment cl:PtclCL < w:adv/ (1) | 46006003006 |
| SRC.SE8.1COR.7.1-16.20-24 | S1 1CO 7:1 | 3 | clause cl:ClCl < pp:PrepNp/ (3) | 46007001001, 46007001003, 46007001004 |
| SRC.SE8.1COR.7.1-16.20-24 | S21 1CO 7:16 | 1 | group cl:PtclCL < w:ptcl/ (1) | 46007016005 |
| SRC.SE8.1COR.7.1-16.20-24 | S22 1CO 7:16 | 1 | group cl:PtclCL < w:ptcl/ (1) | 46007016013 |
| SRC.SE8.1COR.7.1-16.20-24 | S4 1CO 7:4 | 3 | group cl:CLaCL < :/ (3) | 46007004008, 46007004009, 46007004010 |
| SRC.SE8.1COR.7.1-16.20-24 | S5 1CO 7:22 | 1 | group cl:AdvpCL < w:adv/ (1) | 46007022010 |
| SRC.SE8.1COR.7.1-16.20-24 | S5 1CO 7:4 | 4 | group cl:CLaCL < :/ (3), group cl:AdvpCL < w:adv/ (1) | 46007004021, 46007004022, 46007004023, 46007004011 |
| SRC.SE8.1COR.7.1-16.20-24 | S6 1CO 7:5 | 5 | group cl:PtclCL < w:ptcl/ (1), note clause without a predicate (4) | 46007005005, 46007005007, 46007005008, 46007005009, 46007005010 |
| SRC.SE8.1COR.7.1-16.20-24 | S9 1CO 7:7 | 2 | note clause without a predicate (1), note clause without a predicate (1) | 46007007016, 46007007019 |
| SRC.SE8.1COR.9.19-27 | S11 1CO 9:27 | 1 | group cl:PtclCL < w:adv/ (1) | 46009027009 |
| SRC.SE8.1COR.9.19-27 | S9 1CO 9:25 | 3 | group cl:aCLaCL < :/ (3) | 46009025015, 46009025014, 46009025016 |
| SRC.SE8.1PET.2.18-20 | S3 1PE 2:20 | 6 | clause cl:ADV-V < vp:Conj2VP/adv (3), clause cl:ADV-V < vp:Conj2VP/adv (3) | 60002020005, 60002020006, 60002020007, 60002020011, 60002020012, 60002020013 |
| SRC.SE8.1THESS.1.2-10 | S4 1TH 1:9 1TH 1:10 | 1 | clause cl:ADV-V-ADV-ADV-ADV < w:conj/adv (1) | 52001009012 |
| SRC.SE8.1THESS.2.1-12 | S3 1TH 2:5 1TH 2:6 1TH 2:7 | 3 | note clause without a predicate (3) | 52002005011, 52002005012, 52002005013 |
| SRC.SE8.1THESS.2.1-12 | S7 1TH 2:10 1TH 2:11 1TH 2:12 | 3 | note clause without a predicate (3) | 52002011004, 52002011005, 52002011006 |
| SRC.SE8.1TIM.2.8-15 | S1 1TI 2:8 1TI 2:9 1TI 2:10 | 1 | group cl:AdvpCL < w:adv/ (1) | 54002009001 |
| SRC.SE8.1TIM.6.1-2 | S4 1TI 6:2 | 1 | phrase : < w:verb/ (1) | 54006002026 |
| SRC.SE8.2COR.2.5-11 | S2 2CO 2:6 2CO 2:7 | 2 | phrase : < w:verb/ (1), group cl:PtclCL < w:adv/ (1) | 47002007007, 47002007009 |
| SRC.SE8.2COR.2.5-11 | S5 2CO 2:10 | 3 | fragment cl:ClCl2 < cl:IO-O-V/adv (3) | 47002010001, 47002010003, 47002010004 |
| SRC.SE8.2COR.5.17 | S1 2CO 5:17 | 2 | group cl:ClCl2 < w:adj/ (1), group cl:ClCl2 < w:noun.common/ (1) | 47005017006, 47005017007 |
| SRC.SE8.2COR.7.8-11 | S1 2CO 7:7 2CO 7:8 2CO 7:9 | 17 | note clause without a predicate (15), note clause without a predicate (2) | 47007007001, 47007007002, 47007007004, 47007007005, 47007007006, 47007007007, 47007007008, 47007007009, 47007007010, 47007007011, 47007007012, 47007007013, 47007007014, 47007007015, 47007007016, 47007008021, 47007008022 |
| SRC.SE8.2COR.9.6-15 | S2 2CO 9:7 | 5 | note clause without a predicate (5) | 47009007007, 47009007008, 47009007009, 47009007010, 47009007011 |
| SRC.SE8.2COR.9.6-15 | S4 2CO 9:10 | 1 | phrase : < w:verb/ (1) | 47009010013 |
| SRC.SE8.2THESS.2.1-12 | S1 2TH 2:1 2TH 2:2 | 1 | phrase : < w:verb/ (1) | 53002002011 |
| SRC.SE8.2THESS.3.6-15 | S2 2TH 3:7 2TH 3:8 | 1 | clause cl:ADV-V-S < w:conj/adv (1) | 53003007004 |
| SRC.SE8.2THESS.3.6-15 | S6 2TH 3:12 | 1 | phrase : < w:verb/ (1) | 53003012006 |
| SRC.SE8.2TIM.1.6-14 | S4 2TI 1:12 | 1 | group cl:AdjpCL < w:adj/ (1) | 55001012017 |
| SRC.SE8.3JOHN.1-8 | S2 3JN 1:2 | 1 | phrase : < w:verb/ (1) | 64001002008 |
| SRC.SE8.AG.EXOD.10 | S3 EXO 10:3 | 2 | phrase pp:PrepNp < w:ptcl.interrogative/ (1), clause cl:PP-V-PP < pp:PrepNp/pp (2) | 020100030131, 020100030141 |
| SRC.SE8.AG.EXOD.10 | S7 EXO 10:7 | 2 | phrase pp:PrepNp < w:ptcl.interrogative/ (1), clause cl:PP-V-S-PP-PP < pp:PrepNp/pp (2) | 020100070051, 020100070061 |
| SRC.SE8.AG.JOSH.24 | S1 JOS 24:16 | 2 | phrase ijp:IjpX < w:ij.interjection/ (1), clause cl:P-PP-PP < ijp:IjpX/p (2) | 060240160041, 060240160042 |
| SRC.SE8.AG.ROM.6 | S11 ROM 6:22 | 5 | group cl:CLaCL < :/ (5) | 45006022018, 45006022017, 45006022019, 45006022020, 45006022021 |
| SRC.SE8.COL.3.18-4.1 | S5 COL 3:22 | 6 | group cl:ClCl < w:prep/ (1), group cl:ClCl < w:noun.common/ (1), note clause without a predicate (1), note clause without a predicate (3) | 51003022011, 51003022012, 51003022014, 51003022016, 51003022017, 51003022018 |
| SRC.SE8.GAL.4.21-31 | S6 GAL 4:27 | 5 | group cl:CLaCL < :/ (5) | 48004027021, 48004027022, 48004027023, 48004027024, 48004027025 |
| SRC.SE8.GAL.4.21-31 | S8 GAL 4:29 | 2 | group cl:ClCl2 < w:adv/adv (1), group cl:ClCl2 < w:adv/adv (1) | 48004029012, 48004029014 |
| SRC.SE8.HEB.1.5-14 | S2 HEB 1:5 | 1 | group cl:ClCl < w:adv/adv (1) | 58001005016 |
| SRC.SE8.HEB.1.5-14 | S4 HEB 1:7 HEB 1:8 | 3 | note clause without a predicate (3) | 58001008001, 58001008003, 58001008004 |
| SRC.SE8.HEB.10.15-18 | S2 HEB 10:15 HEB 10:16 HEB 10:17 HEB 10:18 | 1 | clause cl:P-S < w:conj/p (1) | 58010018001 |
| SRC.SE8.HEB.8.6-13 | S1 HEB 8:4 HEB 8:5 HEB 8:6 | 16 | group cl:aCLaCL < :/ (16) | 58008006002, 58008006001, 58008006003, 58008006005, 58008006004, 58008006006, 58008006007, 58008006009, 58008006011, 58008006008, 58008006010, 58008006012, 58008006013, 58008006014, 58008006015, 58008006016 |
| SRC.SE8.JAS.4.1-12 | S22 JAS 4:12 | 3 | phrase : < w:verb/ (1), clause cl:V-O < vp:Conj2VP/o (3) | 59004012008, 59004012009, 59004012010 |
| SRC.SE8.JUDE.17-21.24-25 | S1 JUD 1:24 JUD 1:25 | 14 | phrase np:Np-Appos < np:DetNP/ (14) | 65001024001, 65001024003, 65001024004, 65001024005, 65001024006, 65001024007, 65001024008, 65001024009, 65001024010, 65001024011, 65001024012, 65001024013, 65001024014, 65001024015 |
| SRC.SE8.JUDE.17-21.24-25 | S3 JUD 1:19 | 1 | group :NpNpNp < w:adj.substantive/ (1) | 65001019005 |
| SRC.SE8.PHIL.1.12-20 | S6 PHP 1:18 PHP 1:19 PHP 1:20 | 2 | clause cl:ADV-ADV-ADV-ADV-V-S-ADV-ADV < w:conj/adv (2) | 50001020015, 50001020016 |
| SRC.SE8.PHIL.2.1-4.12-16 | S1 PHP 2:1 PHP 2:2 PHP 2:3 PHP 2:4 | 16 | note clause without a predicate (6), note clause without a predicate (3), note clause without a predicate (3), note clause without a predicate (4) | 50002003001, 50002003002, 50002003003, 50002003004, 50002003005, 50002003006, 50002001008, 50002001009, 50002001010, 50002001012, 50002001013, 50002001014, 50002001016, 50002001017, 50002001018, 50002001019 |
| SRC.SE8.ROM.15.1-13 | S10 ROM 15:11 | 1 | group :ClCl < w:adv/adv (1) | 45015011002 |
| SRC.SE8.ROM.3.9-20 | S2 ROM 3:9 ROM 3:10 ROM 3:11 | 2 | group cl:ClCl < w:adv/adv (1), group cl:ClCl < w:adv/adv (1) | 45003009004, 45003009005 |
| SRC.SE8.TITUS.1.5-16 | S1 TIT 1:5 TIT 1:6 | 4 | group :NpNpNp < w:adj.substantive/ (1), group :NpNpNp < np:ofNPNP/ (3) | 56001006004, 56001006005, 56001006006, 56001006007 |
| SRC.SE8.TITUS.1.5-16 | S2 TIT 1:7 TIT 1:8 TIT 1:9 | 9 | group :AdjpAdjpAdjpAdjpAdjp < adjp:AdvpAdjp/ (2), group :AdjpAdjpAdjpAdjpAdjp < adjp:AdvpAdjp/ (2), group :AdjpAdjpAdjpAdjpAdjp < adjp:AdvpAdjp/ (2), group :AdjpAdjpAdjpAdjpAdjp < adjp:AdvpAdjp/ (2), group cl:AdjpCL < w:adj/ (1) | 56001007010, 56001007011, 56001007012, 56001007013, 56001007014, 56001007015, 56001007018, 56001007019, 56001009009 |
| SRC.SE8.TITUS.2.1-10 | S2 TIT 2:2 | 3 | group :AdjpAdjpAdjpAdjp < w:adj/ (1), group :AdjpAdjpAdjpAdjp < w:adj/ (1), group :AdjpAdjpAdjpAdjp < w:adj/ (1) | 56002002002, 56002002004, 56002002005 |
| SRC.SE8.TITUS.2.1-10 | S3 TIT 2:3 TIT 2:4 TIT 2:5 | 10 | group :AdjpAdjpAdjpAdjp < w:adj/ (1), group :AdjpAdjpAdjpAdjp < adjp:AdvpAdjp/ (2), group :AdjpAdjpAdjpAdjp < w:adj/ (1), group :AdjpAdjpAdjpAdjpAdjpAdjpAdjp < w:adj/ (1), group :AdjpAdjpAdjpAdjpAdjpAdjpAdjp < w:adj/ (1), group :AdjpAdjpAdjpAdjpAdjpAdjpAdjp < w:adj/ (1), group :AdjpAdjpAdjpAdjpAdjpAdjpAdjp < w:adj/ (1), group :AdjpAdjpAdjpAdjpAdjpAdjpAdjp < w:adj/ (1), group :AdjpAdjpAdjpAdjpAdjpAdjpAdjp < w:adj/ (1) | 56002003005, 56002003006, 56002003007, 56002003012, 56002004005, 56002004007, 56002005001, 56002005002, 56002005003, 56002005004 |
| SRC.SE8.TITUS.3.1-8 | S2 TIT 3:3 | 4 | group :AdjpAdjpAdjpAdjpAdjpAdjpAdjp < w:adj/ (1), group :AdjpAdjpAdjpAdjpAdjpAdjpAdjp < w:adj/ (1), group :AdjpAdjpAdjpAdjpAdjpAdjpAdjp < w:verb/v (1), group :AdjpAdjpAdjpAdjpAdjpAdjpAdjp < w:adj/ (1) | 56003003006, 56003003007, 56003003008, 56003003019 |
