import DDF.Kernel.ForwardPremiseCompiler
import DDF.Kernel.LogosOneRealityBridge
import DDF.Sources

/-!
# Expanded 53-Passage Textual Corpus Synthesis and Exact Pair-Deletion Robustness

This module expands the 26-passage core corpus (`canonicalSemanticCorpus`) by 27
additional canonical Old and New Testament passages (`additionalCanonicalClauses`)
to form a 53-passage machine-verified semantic corpus
(`expandedCanonicalSemanticCorpus`), and proves what stays forced, what stays
open, and how robust the synthesis is under passage deletions and scope filters.

## Key Concepts Explained in Plain English
1. **The 53-Passage Corpus and 16-Atom Vocabulary:**
   Every passage records its Hebrew, Aramaic, or Greek morphology, textual
   witnesses, speech act, discourse frame, and admissible interpretive branches
   over 16 propositional atoms (`SemanticAtom`). A branch with formula `.top`
   makes no commitment in the 16-atom vocabulary (for example, a local sanction,
   a national-restoration metaphor, or an unspecified final outcome). Under
   `.strictScoped` synthesis, the 53 passages yield:
   - `8` `.forcedTrue` invariants (`creationHasOrigin`, `divineSelfExistence`,
     `humanImageBearing`, `universalLoveAndJustice`,
     `forbidSlaveTradeAndAbduction`, `impartialWitnessAndLeaderAccountability`,
     `innocentSufferPresently`, `bodilyResurrection`);
   - `2` `.forcedFalse` refutations (`strictPresentRetribution`,
     `permitChattelSlaveryUniversally`);
   - `5` `.openHinge` atoms (`mediatorUncreated`, `eternalConsciousTorment`,
     `conditionalDestruction`, `universalRestoration`, `divineCouncilNations`);
   - `1` `.unconstrained` atom (`forbidExtraditingEscapedSlave`).
2. **Literal Addressee Scope vs. Theological (`statedClaimReach`) Scope:**
   - `literalAddressee` is checked directly against the source registry's
     historical audience classifier (`registeredAudience`, proved exact for all
     27 newly added passages in `expandedCorpus_exact_counts_and_unique_ids`).
   - `statedClaimReach` records the theological scope argued by the clause's
     explicit `reachGround` (for example, a local covenant congregation hearing
     a cosmic creation claim).
   - Comparing `.strictScoped` against `.strictLiteralAddresseeOnly`
     (`expandedCorpus_literal_addressee_audit`) transparently exposes how much
     depends on literal audience vs. stated scope.
3. **Why `Isa 26:19` (`SRC.OT.ISA.26.19`) Was Tightened:**
   `Isa 26:19` is addressed literally to Judah (`.covenantIsraelLocal`) rather
   than to universal humanity, while its `statedClaimReach` is
   `.eschatologicalHorizon` and its single retained branch encodes the
   eschatological awakening of dust-dwellers. Because
   its literal addressee is kept honestly at `.covenantIsraelLocal`, it does NOT
   pass `.strictLiteralAddresseeOnly`; `bodilyResurrection` is instead carried
   under literal audience filtering by passages whose registered audience itself
   is eschatological (such as `Rom 8:18-25`).
4. **Exact 1,326-Pair Deletion Robustness via O(53) Pigeonhole Witnesses:**
   Testing all `C(52, 2) = 1,326` unordered passage pairs (excluding
   `SRC.SE1.DEUT.32.8-9`, the sole witness for the open `divineCouncilNations`
   atom) by naive brute-force SAT would be huge. Instead,
   `expandedCorpus_all_1326_pair_deletions` uses an O(53) pigeonhole proof:
   - Any atom backed by `>= 3` distinct forcing/occurring passages automatically
     retains a surviving witness after ANY 2 deletions (`pick_from_three`).
   - The two forced invariants backed by exactly `2` strict witnesses survive
     every pair EXCEPT their unique 2-passage critical pair
     (`pick_from_two_distinct`), identifying the EXACT 2 critical pairs out of
     `1,326`:
     1. `Exod 3:14 + Acts 17:22-31` (drops `divineSelfExistence` to `.openHinge`),
     2. `1 Tim 1:8-11 + Rev 18:1-24` (drops `forbidSlaveTradeAndAbduction` to
        `.openHinge`, and `permitChattelSlaveryUniversally` via its bridge).
-/

namespace DDF.Kernel.ExpandedTextualCorpusSynthesis

open DDF.Sources
open DDF.Kernel.MeaningExtraction
open DDF.Kernel.ForwardPremiseCompiler
open DDF.Kernel.LogosOneRealityBridge
open DDF.UnifiedReality.CrossLayerSpine.GrandUnifiedRealityTheorem
open DDF.Reality.JusticeRedressAndFinality

/-- Twenty-seven additional canonical Old and New Testament passages ordered
canonically within each testament. Together with the 26 passages of
`canonicalSemanticCorpus`, they form the 53-passage expanded corpus. Every
entry's `sourceId` resolves inside `DDF.Sources` and every entry's
`literalAddressee` matches `registeredAudience` exactly. -/
def additionalCanonicalClauses : List ParsedSemanticClause :=
  [ { sourceId := "SRC.SE1.EXOD.21.16"
      language := .hebrew
      morphologyTag := "גֹנֵב is a Qal active participle with אִישׁ as object. וּמְכָרוֹ adds the sale of the captive."
      speechAct := .conditionalStatute
      speaker := .divineSpeech
      discourseFrame := .directAuthorAssertion
      literalAddressee := .covenantIsraelLocal
      statedClaimReach := .universalCreaturely
      reachGround := "The Sinai court receives the penalty. The MT names a person as the victim, which grounds the wider prohibition on trafficking. The Greek specifies an Israelite victim and leaves the universal proposition undecided."
      textualCertainty := .majorVariantChangesSense
      branches :=
        [ ⟨"Stealing a person for sale or retention", "MT, Exodus 21:16",
            .atom .forbidSlaveTradeAndAbduction⟩
        , ⟨"The Greek law protects a son of Israel", "Old Greek, τινα τῶν υἱῶν Ισραηλ",
            .top⟩ ] }
  , { sourceId := "SRC.OT.TH.LEV.19.33-36"
      language := .hebrew
      morphologyTag := "וְאָהַבְתָּ לוֹ כָּמוֹךָ directs love toward the resident foreigner. צֶדֶק qualifies the measures used in exchange."
      speechAct := .imperativeCommand
      speaker := .divineSpeech
      discourseFrame := .directAuthorAssertion
      literalAddressee := .congregationLocal
      statedClaimReach := .universalCreaturely
      reachGround := "The congregation remembers being foreigners in Egypt. The comparison with oneself extends the neighbor duty across the boundary of belonging and applies it to ordinary trade."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Love of the stranger and just measures", "MT, Leviticus 19:34, 36",
            .atom .universalLoveAndJustice⟩ ] }
  , { sourceId := "SRC.OT.TH.DEUT.17.14-20"
      language := .hebrew
      morphologyTag := "וְכָתַב לוֹ requires the king to write a copy. לְבִלְתִּי רוּם־לְבָבוֹ gives the purpose of preventing self-exaltation."
      speechAct := .conditionalStatute
      speaker := .propheticMessenger
      discourseFrame := .directAuthorAssertion
      literalAddressee := .covenantIsraelLocal
      statedClaimReach := .universalCreaturely
      reachGround := "The office and its written Torah belong to Israel. The accountability reading takes the king's subjection to a standard shared with his kin as a principle for judging rulers."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"The ruler is answerable to the law he reads", "MT, Deuteronomy 17:18, 20",
            .atom .impartialWitnessAndLeaderAccountability⟩ ] }
  , { sourceId := "SRC.OT.WP.JOB.28.12-28"
      language := .hebrew
      morphologyTag := "חָכְמָה is the subject of the refrain. In verses 25 to 27 God weighs the wind and measures the waters before the address to humanity."
      speechAct := .wisdomObservation
      speaker := .narrator
      discourseFrame := .directAuthorAssertion
      literalAddressee := .universalCreaturely
      statedClaimReach := .universalCreaturely
      reachGround := "The poem addresses humankind about the limits of wisdom. Assigning measure to wind, rain and sea supplies an instance of the compiler's cosmic ordering sense of origin."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"God orders wind and water in wisdom", "MT, Job 28:25-28. LXX, Job 28:28, preserves the closing human response.",
            .atom .creationHasOrigin⟩ ] }
  , { sourceId := "SRC.OT.WP.PS.8.3-8"
      language := .hebrew
      morphologyTag := "אֱנוֹשׁ names frail humanity. תְּעַטְּרֵהוּ is a Piel imperfect with the human recipient as its object."
      speechAct := .doxologyHymn
      speaker := .narrator
      discourseFrame := .directAuthorAssertion
      literalAddressee := .universalCreaturely
      statedClaimReach := .universalCreaturely
      reachGround := "The singer addresses YHWH about mortals as a class. Crowning them with glory and entrusting them with creatures supplies the royal stewardship sense of image-bearing."
      textualCertainty := .minorVariantSameSense
      branches :=
        [ ⟨"Human dignity through delegated rule below God", "MT, Psalm 8, אֱלֹהִים",
            .atom .humanImageBearing⟩
        , ⟨"Humanity crowned below the angels", "LXX, Psalm 8:6, ἀγγέλους",
            .atom .humanImageBearing⟩ ] }
  , { sourceId := "SRC.OT.PS.33.6-9"
      language := .hebrew
      morphologyTag := "שָׁמַיִם נַעֲשׂוּ pairs the heavens with a Niphal perfect plural. בִּדְבַר יְהוָה names the means."
      speechAct := .doxologyHymn
      speaker := .narrator
      discourseFrame := .directAuthorAssertion
      literalAddressee := .ambiguousScope
      statedClaimReach := .universalCreaturely
      reachGround := "The registry describes a summons to the righteous widening to the entire earth. Its wording yields an ambiguous audience tag. The heavens and their host give the assertion cosmic reach."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"The heavens come to be by divine speech", "MT, Psalm 33:6, 9",
            .atom .creationHasOrigin⟩ ] }
  , { sourceId := "SRC.OT.WP.PS.73.1-28"
      language := .hebrew
      morphologyTag := "אָבִינָה לְאַחֲרִיתָם marks the turn toward their end. The speaker contrasts present affliction with the prosperity of violent people."
      speechAct := .wisdomObservation
      speaker := .narrator
      discourseFrame := .directAuthorAssertion
      literalAddressee := .covenantIsraelLocal
      statedClaimReach := .universalCreaturely
      reachGround := "Asaph reports to Israel that he kept his hands clean yet suffered blows every day. This first-person counterexample bears on a rule about everyone, whatever the timing of the wicked's end."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"The sufferer's present distress coexists with integrity", "MT, Psalm 73:13-17. LXX, Psalm 72:17, preserves the turn.",
            .atom .innocentSufferPresently⟩ ] }
  , { sourceId := "SRC.SE3.PS.146.3-9"
      language := .hebrew
      morphologyTag := "עֹשֶׂה מִשְׁפָּט לָעֲשׁוּקִים predicates justice for those wronged. The same maker participle in verse 6 governs heaven and earth."
      speechAct := .doxologyHymn
      speaker := .narrator
      discourseFrame := .directAuthorAssertion
      literalAddressee := .universalCreaturely
      statedClaimReach := .universalCreaturely
      reachGround := "The audience description mentions mortal princes. The singer identifies the Maker of heaven and earth by his care for people who actually suffer oppression. Innocence here concerns the injury inflicted on them."
      textualCertainty := .minorVariantSameSense
      branches :=
        [ ⟨"The Maker executes justice for victims of oppression", "MT, Psalm 146:6-9. LXX, Psalm 145. 11Q5 overlaps verse 9.",
            .conj (.atom .creationHasOrigin) (.atom .innocentSufferPresently)⟩ ] }
  -- Tightened scope on Isa 26:19: literalAddressee stays `.covenantIsraelLocal`
  -- (matching Judah's song in the source registry) rather than claiming a
  -- universal literal audience, while `statedClaimReach` records the
  -- eschatological horizon matching the single retained awakening branch.
  , { sourceId := "SRC.OT.ISA.26.19"
      language := .hebrew
      morphologyTag := "הָקִיצוּ is a plural imperative to שֹׁכְנֵי עָפָר. The Isaiah scroll reads a third-person verb of waking."
      speechAct := .propheticOracle
      speaker := .propheticMessenger
      discourseFrame := .directAuthorAssertion
      literalAddressee := .covenantIsraelLocal
      statedClaimReach := .eschatologicalHorizon
      reachGround := "The song addresses Judah, and its call to dust-dwellers looks ahead to an eschatological awakening of the dead to renewed life."
      textualCertainty := .minorVariantSameSense
      branches :=
        [ ⟨"The dead live and dwellers in dust awaken to renewed life", "MT, הָקִיצוּ. 1QIsaᵃ, יקיצו.",
            .atom .bodilyResurrection⟩ ] }
  , { sourceId := "SRC.OT.ISA.44.6"
      language := .hebrew
      morphologyTag := "אֲנִי רִאשׁוֹן וַאֲנִי אַחֲרוֹן repeats the first-person pronoun with the ordinals first and last."
      speechAct := .propheticOracle
      speaker := .divineSpeech
      discourseFrame := .directAuthorAssertion
      literalAddressee := .covenantIsraelLocal
      statedClaimReach := .universalCreaturely
      reachGround := "Israel hears its redeemer deny any divine rival. Reading first and last as absolute priority supports divine independence. A reading confined to the oracle's challenge of rival gods leaves causal dependence unspecified."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Absolute priority of the divine speaker", "MT, Isaiah 44:6, paired ordinals",
            .atom .divineSelfExistence⟩
        , ⟨"Sole divine sovereignty in the dispute", "MT, Isaiah 44:6-8, challenge to other gods",
            .top⟩ ] }
  , { sourceId := "SRC.OT.WP.ISA.66.22-24"
      language := .hebrew
      morphologyTag := "פִגְרֵי is the construct plural for corpses. The negated verbs take the worm and the fire as their subjects."
      speechAct := .propheticOracle
      speaker := .divineSpeech
      discourseFrame := .parableOrSymbolicApocalyptic
      literalAddressee := .universalCreaturely
      statedClaimReach := .eschatologicalHorizon
      reachGround := "All flesh is in the registered audience. The concluding vision shows worshippers looking at dead rebels. Its two readings are preserved at the level of the image. The symbolic frame keeps both out of direct-assertion synthesis."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"The agents consume corpses in irreversible ruin", "MT and 1QIsaᵃ, פִגְרֵי. LXX, τὰ κῶλα.",
            .atom .conditionalDestruction⟩
        , ⟨"The unceasing agents signify perpetual punishment", "MT and 1QIsaᵃ, Isaiah 66:24, worm and fire",
            .atom .eternalConsciousTorment⟩ ] }
  , { sourceId := "SRC.SE4.DAN.4.24-34"
      language := .aramaic
      morphologyTag := "פְרֻק is a singular imperative. בְּצִדְקָה and בְּמִחַן עֲנָיִן pair righteousness with showing mercy to the poor."
      speechAct := .imperativeCommand
      speaker := .propheticMessenger
      discourseFrame := .directAuthorAssertion
      literalAddressee := .universalCreaturely
      statedClaimReach := .universalCreaturely
      reachGround := "The royal letter addresses all peoples. Within it Daniel directly exhorts one Gentile king to break with injustice by caring for the poor. The ethical reading takes that royal duty as an instance of the wider obligation to practice justice and mercy."
      textualCertainty := .majorVariantChangesSense
      branches :=
        [ ⟨"Daniel calls the king to righteousness and mercy", "MT Aramaic, Daniel 4:24 (English 4:27). The Old Greek has a different narrative frame.",
            .atom .universalLoveAndJustice⟩ ] }
  , { sourceId := "SRC.NT.LUKE.10.25-37"
      language := .greek
      morphologyTag := "ὁ ποιήσας τὸ ἔλεος singles out the one who acted mercifully. Jesus concludes with a singular imperative to do likewise."
      speechAct := .imperativeCommand
      speaker := .divineSpeech
      discourseFrame := .directAuthorAssertion
      literalAddressee := .ambiguousScope
      statedClaimReach := .universalCreaturely
      reachGround := "The addressee is a legal expert. The selected clause is Jesus' instruction after the parable. The Samaritan's care for a stranger supplies the content of the command to act as a neighbor."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Care for the injured stranger who needs a neighbor", "NA28 and P75, Luke 10:36-37",
            .atom .universalLoveAndJustice⟩ ] }
  , { sourceId := "SRC.NT.SYN.LUKE.13.1-5"
      language := .greek
      morphologyTag := "ἁμαρτωλοὶ παρὰ πάντας compares the victims with their peers. οὐχί rejects the comparison in Jesus' answer."
      speechAct := .indicativeReport
      speaker := .divineSpeech
      discourseFrame := .directAuthorAssertion
      literalAddressee := .ambiguousScope
      statedClaimReach := .universalCreaturely
      reachGround := "The Galileans and the people killed by the tower are particular victims. Jesus rejects the inference from their deaths to exceptional guilt. The retribution atom concerns blame for the harm suffered."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Violent death does not identify the victim as deserving that loss", "NA28, P75 and Vaticanus (03), Luke 13:2-5",
            .neg (.atom .strictPresentRetribution)⟩ ] }
  , { sourceId := "SRC.NT.JA.JOHN.11.25-26"
      language := .greek
      morphologyTag := "ἡ ἀνάστασις is a predicate nominative. κἂν ἀποθάνῃ ζήσεται couples a concessive subjunctive with a future indicative."
      speechAct := .indicativeReport
      speaker := .divineSpeech
      discourseFrame := .directAuthorAssertion
      literalAddressee := .ambiguousScope
      statedClaimReach := .eschatologicalHorizon
      reachGround := "Jesus speaks to Martha about life beyond bodily death, in answer to her expectation of resurrection on the last day. The promise extends to the one who believes."
      textualCertainty := .minorVariantSameSense
      branches :=
        [ ⟨"Resurrection and life outlast physical death", "P66, P75, Sinaiticus (01) and Vaticanus (03), paired predicates",
            .atom .bodilyResurrection⟩
        , ⟨"The shorter title retains the resurrection promise", "P45, omission of καὶ ἡ ζωή in verse 25",
            .atom .bodilyResurrection⟩ ] }
  , { sourceId := "SRC.NT.ACTS.17.22-31"
      language := .greek
      morphologyTag := "ποιήσας in verse 24 identifies the maker of the world. προσδεόμενός in verse 25 describes needing something. In verse 31 ἀναστήσας grounds assurance for all."
      speechAct := .indicativeReport
      speaker := .propheticMessenger
      discourseFrame := .directAuthorAssertion
      literalAddressee := .ambiguousScope
      statedClaimReach := .universalCreaturely
      reachGround := "Paul speaks to Athenians at the Areopagus. Verses 24 and 25 identify the maker of the whole world as the giver of life who needs nothing from human hands. The independence reading extends this giver's sufficiency to creation."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"The world's giver is independent of what creatures supply", "NA28, Acts 17:24-25. Sinaiticus also preserves the closing participles in verse 31.",
            .conj (.atom .creationHasOrigin) (.atom .divineSelfExistence)⟩ ] }
  , { sourceId := "SRC.NT.ROM.8.18-25"
      language := .greek
      morphologyTag := "τὰ παθήματα τοῦ νῦν καιροῦ names present sufferings. οὐχ ἑκοῦσα qualifies creation's subjection. Verse 23 names the redemption of our body."
      speechAct := .indicativeReport
      speaker := .apostolicLetter
      discourseFrame := .directAuthorAssertion
      literalAddressee := .eschatologicalHorizon
      statedClaimReach := .eschatologicalHorizon
      reachGround := "The description of the Roman hearers explicitly mentions eschatological liberation. Their suffering shares in involuntary decay, and their hope concerns their bodies. The identity of the one who subjected creation is immaterial to these two predicates."
      textualCertainty := .minorVariantSameSense
      branches :=
        [ ⟨"Present undeserved suffering and future bodily redemption", "P46, Sinaiticus (01) and Vaticanus (03). P46 omits the adoption term in verse 23.",
            .conj (.atom .innocentSufferPresently) (.atom .bodilyResurrection)⟩ ] }
  , { sourceId := "SRC.NT.1COR.8.6"
      language := .greek
      morphologyTag := "ἐξ οὗ and δι᾽ οὗ both govern the genitive and relate τὰ πάντα to the Father and to the one Lord respectively."
      speechAct := .indicativeReport
      speaker := .apostolicLetter
      discourseFrame := .directAuthorAssertion
      literalAddressee := .congregationLocal
      statedClaimReach := .universalCreaturely
      reachGround := "The Corinthians' dispute concerns idol food. The confession speaks of the origin and mediation of all things. Whether the one Lord belongs on the Creator side of that relation is the contested inference."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"The one Lord shares the Creator's identity", "P46, 01, 02 and 03, εἷς κύριος alongside εἷς θεός",
            .atom .mediatorUncreated⟩
        , ⟨"The one God works through a distinct contingent agent", "P46, 01, 02 and 03, instrumental δι᾽ οὗ",
            .neg (.atom .mediatorUncreated)⟩ ] }
  , { sourceId := "SRC.NT.PAUL.1THESS.4.13-18"
      language := .greek
      morphologyTag := "οἱ νεκροὶ ἐν Χριστῷ is the subject of the future ἀναστήσονται. πρῶτον orders their rising before reunion."
      speechAct := .indicativeReport
      speaker := .apostolicLetter
      discourseFrame := .directAuthorAssertion
      literalAddressee := .congregationLocal
      statedClaimReach := .eschatologicalHorizon
      reachGround := "Grieving Thessalonians ask about those already dead. Paul's account of the coming of the Lord includes the dead in the gathering with the living."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"The dead rise before the living join them", "NA28, 1 Thessalonians 4:16-17",
            .atom .bodilyResurrection⟩ ] }
  , { sourceId := "SRC.NT.2THESS.1.7-10"
      language := .greek
      morphologyTag := "ὄλεθρον αἰώνιον specifies the penalty. ἀπὸ προσώπου relates it to the Lord's presence."
      speechAct := .propheticOracle
      speaker := .apostolicLetter
      discourseFrame := .directAuthorAssertion
      literalAddressee := .congregationLocal
      statedClaimReach := .eschatologicalHorizon
      reachGround := "The letter promises relief to the afflicted at the Lord's appearing. The branches differ over what persists after the judgment and whether ruin ends the life or the hostility of the judged."
      textualCertainty := .minorVariantSameSense
      branches :=
        [ ⟨"Perpetual conscious exclusion from the Lord's favor", "01, 03 and 06, ruin understood as enduring exclusion",
            .atom .eternalConsciousTorment⟩
        , ⟨"Destruction with irreversible effect", "01, 03 and 06, resultative reading of ὄλεθρον αἰώνιον",
            .atom .conditionalDestruction⟩
        , ⟨"Age-to-come judgment destroys hostility and ends in reconciliation", "01, 03 and 06, corrective reading of ruin",
            .atom .universalRestoration⟩ ] }
  , { sourceId := "SRC.NT.1TIM.2.3-6"
      language := .greek
      morphologyTag := "πάντας ἀνθρώπους is the accusative subject of σωθῆναι after θέλει. ὑπὲρ πάντων qualifies the ransom."
      speechAct := .indicativeReport
      speaker := .apostolicLetter
      discourseFrame := .directAuthorAssertion
      literalAddressee := .congregationLocal
      statedClaimReach := .eschatologicalHorizon
      reachGround := "The directive to Timothy grounds intercession in God's saving will. Final restoration follows on the reading that this will succeeds for each person. The other readings leave the final distribution open."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Effective saving will for every person", "01, 02, 04 and 06, universal object of θέλει",
            .atom .universalRestoration⟩
        , ⟨"Universal offer with possible refusal", "01, 02, 04 and 06, volitional θέλει",
            .top⟩
        , ⟨"All social ranks are included in the saving purpose", "01, 02, 04 and 06, context of prayer for rulers",
            .top⟩ ] }
  , { sourceId := "SRC.NT.PAUL.PHLM.8-21"
      language := .greek
      morphologyTag := "οὐκέτι ὡς δοῦλον changes the terms of reception. προσλαβοῦ is an aorist middle imperative addressed to Philemon."
      speechAct := .imperativeCommand
      speaker := .apostolicLetter
      discourseFrame := .directAuthorAssertion
      literalAddressee := .congregationLocal
      statedClaimReach := .specificEpisode
      reachGround := "Paul asks a named master to receive Onesimus as a beloved brother. Neither branch determines a universal rule of ownership or a law governing the return of fugitives."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Voluntary manumission implicit in the requested welcome", "NA28 and Alexandrinus (02), Philemon 14, 16-17",
            .top⟩
        , ⟨"Fraternal reception with legal status unspecified", "NA28 and Alexandrinus (02), comparative ὡς",
            .top⟩ ] }
  , { sourceId := "SRC.NT.HEB.1.1-4"
      language := .greek
      morphologyTag := "δι᾽ οὗ introduces the making of the ages. ἀπαύγασμα and χαρακτήρ describe the Son in relation to divine glory and being."
      speechAct := .indicativeReport
      speaker := .apostolicLetter
      discourseFrame := .directAuthorAssertion
      literalAddressee := .covenantIsraelLocal
      statedClaimReach := .universalCreaturely
      reachGround := "The reference to Levitical priesthood in the audience description determines the literal tag. The predicate about the ages ranges over creation. Radiance and appointed heirship support different accounts of the mediator's standing."
      textualCertainty := .minorVariantSameSense
      branches :=
        [ ⟨"Radiance and imprint express an uncreated mediator", "NA28, 01 and 03, Hebrews 1:2-3",
            .atom .mediatorUncreated⟩
        , ⟨"The appointed heir mediates creation as God's agent", "P46, 01 and 03, ἔθηκεν κληρονόμον and δι᾽ οὗ",
            .neg (.atom .mediatorUncreated)⟩ ] }
  , { sourceId := "SRC.NT.JAS.2.1-13"
      language := .greek
      morphologyTag := "μὴ ἐν προσωπολημψίαις prohibits favoritism. ἀγαπήσεις τὸν πλησίον names the royal law that favoritism breaches."
      speechAct := .prohibition
      speaker := .apostolicLetter
      discourseFrame := .directAuthorAssertion
      literalAddressee := .ambiguousScope
      statedClaimReach := .universalCreaturely
      reachGround := "James addresses favoritism toward rich patrons in the assembly. The royal law supplies the general neighbor duty, and its application here makes wealth an impermissible basis for judgment."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Neighbor love requires impartial judgment of rich and poor", "NA28, 01, 02, 03 and 04, James 2:1, 8-9",
            .conj (.atom .universalLoveAndJustice) (.atom .impartialWitnessAndLeaderAccountability)⟩ ] }
  , { sourceId := "SRC.NT.CR.JAS.3.1-18"
      language := .greek
      morphologyTag := "τοὺς ἀνθρώπους is qualified by the perfect participle γεγονότας and καθ᾽ ὁμοίωσιν θεοῦ."
      speechAct := .indicativeReport
      speaker := .apostolicLetter
      discourseFrame := .directAuthorAssertion
      literalAddressee := .ambiguousScope
      statedClaimReach := .universalCreaturely
      reachGround := "The warning addresses teachers and rival factions. The reason it is wrong to curse a human being is a description of humans generally as made in God's likeness."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"The likeness of God belongs to those whom the tongue curses", "NA28, Sinaiticus (01) and Vaticanus (03), James 3:9",
            .atom .humanImageBearing⟩ ] }
  , { sourceId := "SRC.NT.REV.21.1-8"
      language := .greek
      morphologyTag := "καινὰ ποιῶ πάντα makes all things the object of renewal. τὸ μέρος αὐτῶν assigns a share in what the speaker calls the second death."
      speechAct := .propheticOracle
      speaker := .divineSpeech
      discourseFrame := .directAuthorAssertion
      literalAddressee := .congregationLocal
      statedClaimReach := .eschatologicalHorizon
      reachGround := "The churches hear the enthroned speaker's verdict in verses 5 to 8. Construals of second death and of the extent of renewal determine the finality reading. Each goes beyond naming the lake itself."
      textualCertainty := .minorVariantSameSense
      branches :=
        [ ⟨"The excluded endure the judgment of the lake", "01 and 02, the assigned share in verse 8 read as continuing punishment",
            .atom .eternalConsciousTorment⟩
        , ⟨"Second death ends the lives of those assigned to it", "01 and 02, ὁ θάνατος ὁ δεύτερος in verse 8",
            .atom .conditionalDestruction⟩
        , ⟨"All things made new includes the persons after judgment", "01 and 02, πάντα in verse 5 given unrestricted personal reach",
            .atom .universalRestoration⟩ ] }
  , { sourceId := "SRC.NT.CR.REV.18.1-24"
      language := .greek
      morphologyTag := "σωμάτων, καὶ ψυχὰς ἀνθρώπων shifts from genitive cargo items to accusative human souls under Babylon's judgment; ἵνα μὴ συγκοινωνήσητε commands non-complicity in her sins."
      speechAct := .propheticOracle
      speaker := .divineSpeech
      discourseFrame := .directAuthorAssertion
      literalAddressee := .congregationLocal
      statedClaimReach := .universalCreaturely
      reachGround := "A heavenly voice summons the churches out of Babylon's commercial network and condemns trafficking in human bodies and souls across all nations on earth."
      textualCertainty := .secureAcrossTraditions
      branches :=
        [ ⟨"Condemning Babylon's trade in bodies and human souls forbids slave-trading and rejects universal chattel-slavery permission",
            "NA28, Sinaiticus (01), Alexandrinus (02) and Ephraemi (04), Rev 18:4, 13",
            .conj (.atom .forbidSlaveTradeAndAbduction) (.neg (.atom .permitChattelSlaveryUniversally))⟩ ] } ]

/-- Complete 53-passage expanded corpus concatenating the 26 core passages in
`canonicalSemanticCorpus` with the 27 newly added passages in
`additionalCanonicalClauses`, preserving textual provenance and editorial order. -/
def expandedCanonicalSemanticCorpus : List ParsedSemanticClause :=
  canonicalSemanticCorpus ++ additionalCanonicalClauses

set_option maxRecDepth 65536

/-- Ordered source-bucket dispatch table matching the integer bucket indices
returned by `DDF.Sources.deepSourceBucket` for fast O(bucket) provenance lookup. -/
private def sourceBuckets : List (List SourceRecord) :=
  [ otScriptureSources, otTorahHistorySources, otWisdomProphetsSources,
    gospelsActsSources, synopticsExtendedSources, johnActsExtendedSources,
    epistlesRevSources, paulineExtendedSources, catholicRevExtendedSources,
    empiricalSources, empiricalExtendedSources, historicalSources,
    historicalExtendedSources, premiseSources, premiseExtendedSources,
    canonicalCompletionSources, historicalComparativeSources, se1TorahSources,
    se2OTHistorySources, se3WisdomPsalmsSources, se4MajorProphetsSources,
    se5MinorProphetsSources, se6SynopticsSources, se7JohnActsSources,
    se8EpistlesRevSources, empiricalPublishedSources, empiricalHingeCalibrationSources ]

/-- Infer a passage's literal audience (`ScopeHorizon`) directly from its
`DDF.Sources` registry `addresseeScope` description, used to audit literal vs.
theological scope honesty. -/
private def registeredAudience (sourceId : String) : Option ScopeHorizon := do
  let bucket := sourceBuckets.getD (deepSourceBucket sourceId) []
  let record ← bucket.find? (fun r => r.id == sourceId)
  match record.payload with
  | .scripture anchor => some (inferScopeFromAddressee anchor.addresseeScope)
  | _ => none

/-- True iff `sourceId` resolves to a `.scripture` record inside the deep source
buckets (ensuring zero ungrounded or misspelled biblical citations). -/
private def hasDeepSourceId (sourceId : String) : Bool :=
  let bucket := sourceBuckets.getD (deepSourceBucket sourceId) []
  match bucket.find? (fun r => r.id == sourceId) with
  | some r =>
    match r.payload with
    | .scripture _ => true
    | _ => false
  | none => false

/-- Structural sanity check: 53 total passages (27 newly added), zero duplicate
source IDs, and every passage resolves to a registered scripture source. -/
private theorem expandedCorpus_basic_checks :
    expandedCanonicalSemanticCorpus.length = 53 ∧
    additionalCanonicalClauses.length = 27 ∧
    listNoDups (expandedCanonicalSemanticCorpus.map (·.sourceId)) = true ∧
    expandedCanonicalSemanticCorpus.all (fun c => hasDeepSourceId c.sourceId) = true := by
  exact ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

/-- Expected `.strictScoped` synthesis status across all 16 semantic atoms:
8 `.forcedTrue` positive invariants, 2 `.forcedFalse` refutations, 5 `.openHinge`
live debates, and 1 `.unconstrained` absent atom (`forbidExtraditingEscapedSlave`). -/
def strictStatus : SemanticAtom → SynthesizedStatus
  | .creationHasOrigin | .divineSelfExistence | .humanImageBearing | .universalLoveAndJustice
  | .forbidSlaveTradeAndAbduction | .impartialWitnessAndLeaderAccountability
  | .innocentSufferPresently | .bodilyResurrection => .forcedTrue
  | .strictPresentRetribution | .permitChattelSlaveryUniversally => .forcedFalse
  | .mediatorUncreated | .eternalConsciousTorment | .conditionalDestruction
  | .universalRestoration | .divineCouncilNations => .openHinge
  | .forbidExtraditingEscapedSlave => .unconstrained

/-! ## Fast Certificate-Based SAT Soundness Machinery

Rather than running exponential brute-force truth-table enumeration inside the
Lean kernel for every deletion audit, the helpers below check lightweight
polynomial witnesses (`witnessModel` for satisfiability and `listForcesLit` for
implication-based forcing) and prove them 100% sound with respect to the exact
`synthesizeAtomStatus` specification.
-/

/-- Syntactic checker verifying that a single formula `φ` logically forces
`M a = val` in every satisfying valuation `M` (handling positive/negative
literals, conjunctions where either conjunct forces, and disjunctions where both
disjuncts force). -/
private def forcesLit (a : SemanticAtom) (val : Bool) : LinguisticFormula → Bool
  | .atom x => (x == a) && val
  | .neg (.atom x) => (x == a) && !val
  | .conj φ ψ => forcesLit a val φ || forcesLit a val ψ
  | .disj φ ψ => forcesLit a val φ && forcesLit a val ψ
  | _ => false

/-- Soundness of `forcesLit`: whenever `forcesLit a val φ = true`, any model `M`
satisfying `φ` must assign `M a = val`. -/
private theorem forcesLit_sound {a : SemanticAtom} {val : Bool} {M : SemanticAtom → Bool} :
    ∀ {φ : LinguisticFormula}, forcesLit a val φ = true → evalFormula M φ = true → M a = val
  | .atom x, hf, he => by
    simp only [forcesLit, Bool.and_eq_true, beq_iff_eq] at hf
    rcases hf with ⟨rfl, rfl⟩
    exact he
  | .neg (.atom x), hf, he => by
    simp only [forcesLit, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hf
    rcases hf with ⟨rfl, rfl⟩
    simp only [evalFormula, Bool.not_eq_true'] at he
    exact he
  | .conj φ ψ, hf, he => by
    simp only [forcesLit, Bool.or_eq_true] at hf
    simp only [evalFormula, Bool.and_eq_true] at he
    rcases hf with h1 | h2
    · exact forcesLit_sound h1 he.1
    · exact forcesLit_sound h2 he.2
  | .disj φ ψ, hf, he => by
    simp only [forcesLit, Bool.and_eq_true] at hf
    simp only [evalFormula, Bool.or_eq_true] at he
    rcases he with h1 | h2
    · exact forcesLit_sound hf.1 h1
    · exact forcesLit_sound hf.2 h2
  | .top, hf, _ => by simp [forcesLit] at hf
  | .bot, hf, _ => by simp [forcesLit] at hf
  | .neg .top, hf, _ => by simp [forcesLit] at hf
  | .neg .bot, hf, _ => by simp [forcesLit] at hf
  | .neg (.neg _), hf, _ => by simp [forcesLit] at hf
  | .neg (.conj _ _), hf, _ => by simp [forcesLit] at hf
  | .neg (.disj _ _), hf, _ => by simp [forcesLit] at hf
  | .neg (.impl _ _), hf, _ => by simp [forcesLit] at hf
  | .impl _ _, hf, _ => by simp [forcesLit] at hf

/-- Formula-list forcing checker: succeeds if some formula directly forces
`M a = val`, or (when `val = false`) if a compatibility bridge implication
`x -> ¬y` or `x -> y` combines with an already-forced literal to force `M a = false`. -/
private def listForcesLit (fs : List LinguisticFormula) (a : SemanticAtom) (val : Bool) : Bool :=
  fs.any (forcesLit a val) ||
  (!val && fs.any fun f =>
    match f with
    | .impl (.atom x) (.neg (.atom y)) =>
      ((x == a) && fs.any (forcesLit y true)) || ((y == a) && fs.any (forcesLit x true))
    | .impl (.atom x) (.atom y) => (x == a) && fs.any (forcesLit y false)
    | _ => false)

/-- Soundness of `listForcesLit`: any valuation satisfying every formula in `fs`
must satisfy `M a = val`. -/
private theorem listForcesLit_sound {fs : List LinguisticFormula} {a : SemanticAtom} {val : Bool}
    {M : SemanticAtom → Bool} (hf : listForcesLit fs a val = true) (hSat : satisfiesAll fs M) :
    M a = val := by
  simp only [listForcesLit, Bool.or_eq_true] at hf
  rcases hf with hDir | hImpl
  · obtain ⟨φ, hMem, hF⟩ := List.any_eq_true.mp hDir
    exact forcesLit_sound hF (hSat φ hMem)
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hImpl
    rcases hImpl with ⟨rfl, hAny⟩
    obtain ⟨φ, hMem, hF⟩ := List.any_eq_true.mp hAny
    cases φ with
    | impl lhs rhs =>
      cases lhs with
      | atom x =>
        cases rhs with
        | neg inner =>
          cases inner with
          | atom y =>
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hF
            rcases hF with ⟨rfl, hY⟩ | ⟨rfl, hX⟩
            · obtain ⟨ψ, hψMem, hψF⟩ := List.any_eq_true.mp hY
              have hy : M y = true := forcesLit_sound hψF (hSat ψ hψMem)
              have himp := hSat (.impl (.atom x) (.neg (.atom y))) hMem
              cases hx : M x with
              | false => rfl
              | true => simp [evalFormula, hx, hy] at himp
            · obtain ⟨ψ, hψMem, hψF⟩ := List.any_eq_true.mp hX
              have hx : M x = true := forcesLit_sound hψF (hSat ψ hψMem)
              have himp := hSat (.impl (.atom x) (.neg (.atom y))) hMem
              cases hy : M y with
              | false => rfl
              | true => simp [evalFormula, hx, hy] at himp
          | _ => simp at hF
        | atom y =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hF
          rcases hF with ⟨rfl, hY⟩
          obtain ⟨ψ, hψMem, hψF⟩ := List.any_eq_true.mp hY
          have hy : M y = false := forcesLit_sound hψF (hSat ψ hψMem)
          have himp := hSat (.impl (.atom x) (.atom y)) hMem
          cases hx : M x with
          | false => rfl
          | true => simp [evalFormula, hx, hy] at himp
        | _ => simp at hF
      | _ => simp at hF
    | _ => simp at hF

/-- Explicit satisfying valuation witness parameterized by `(target, val)`:
fixes the 8 forced-true invariants to `true`, the 2 forced-false refutations to
`false`, and sets the mutually exclusive eschatological hinge atoms consistently
so `target` takes value `val` without breaking compatibility constraints. -/
private def witnessModel (target : SemanticAtom) (val : Bool) : SemanticAtom → Bool
  | .creationHasOrigin => true
  | .divineSelfExistence => true
  | .humanImageBearing => true
  | .universalLoveAndJustice => true
  | .forbidSlaveTradeAndAbduction => true
  | .impartialWitnessAndLeaderAccountability => true
  | .innocentSufferPresently => true
  | .bodilyResurrection => true
  | .strictPresentRetribution => false
  | .permitChattelSlaveryUniversally => false
  | .eternalConsciousTorment =>
      if target == .eternalConsciousTorment then val
      else if target == .universalRestoration then !val
      else false
  | .conditionalDestruction =>
      if target == .conditionalDestruction then val else false
  | .universalRestoration =>
      if target == .universalRestoration then val
      else !(target == .eternalConsciousTorment && val) && !(target == .conditionalDestruction && val)
  | a => if a == target then val else true

/-- Checking one explicit model `M` against `fs` proves `isSatisfiable fs = true`. -/
private theorem isSatisfiable_of_witness {fs : List LinguisticFormula} (M : SemanticAtom → Bool)
    (h : fs.all (evalFormula M) = true) : isSatisfiable fs = true :=
  (isSatisfiable_iff fs).mpr ⟨M, fun f hf => List.all_eq_true.mp h f hf⟩

/-- Whenever `listForcesLit fs a val = true`, adjoining the negated literal to
`fs` makes the resulting formula list unsatisfiable. -/
private theorem isSatisfiable_false_of_forces {fs : List LinguisticFormula} {a : SemanticAtom} {val : Bool}
    (hf : listForcesLit fs a val = true) :
    isSatisfiable ((if val then .neg (.atom a) else .atom a) :: fs) = false := by
  cases hs : isSatisfiable ((if val then .neg (.atom a) else .atom a) :: fs) with
  | false => rfl
  | true =>
    obtain ⟨M, hM⟩ := (isSatisfiable_iff _).mp hs
    have hHead := hM _ List.mem_cons_self
    have hTail : satisfiesAll fs M := fun f hmem => hM f (List.mem_cons_of_mem _ hmem)
    have hEq := listForcesLit_sound hf hTail
    cases val <;> simp [evalFormula, hEq] at hHead

/-- Fast certificate lemma for `.forcedTrue`. -/
private theorem synthesizeAtomStatus_fast_forcedTrue {fs : List LinguisticFormula} {a : SemanticAtom}
    (hOcc : atomOccursInFormulas a fs = true)
    (hMod : fs.all (evalFormula (witnessModel a true)) = true)
    (hForce : listForcesLit fs a true = true) :
    synthesizeAtomStatus fs a = .forcedTrue := by
  unfold synthesizeAtomStatus
  have hT : isSatisfiable (.atom a :: fs) = true :=
    isSatisfiable_of_witness (witnessModel a true) (by
      simp only [List.all_cons, Bool.and_eq_true, hMod, and_true]
      have hSat : satisfiesAll fs (witnessModel a true) := fun f hf => List.all_eq_true.mp hMod f hf
      exact listForcesLit_sound hForce hSat)
  have hF : isSatisfiable (.neg (.atom a) :: fs) = false :=
    isSatisfiable_false_of_forces hForce
  simp [hOcc, hT, hF]

/-- Fast certificate lemma for `.forcedFalse`. -/
private theorem synthesizeAtomStatus_fast_forcedFalse {fs : List LinguisticFormula} {a : SemanticAtom}
    (hOcc : atomOccursInFormulas a fs = true)
    (hMod : fs.all (evalFormula (witnessModel a false)) = true)
    (hForce : listForcesLit fs a false = true) :
    synthesizeAtomStatus fs a = .forcedFalse := by
  unfold synthesizeAtomStatus
  have hT : isSatisfiable (.atom a :: fs) = false :=
    isSatisfiable_false_of_forces hForce
  have hF : isSatisfiable (.neg (.atom a) :: fs) = true :=
    isSatisfiable_of_witness (witnessModel a false) (by
      simp only [List.all_cons, Bool.and_eq_true, hMod, and_true]
      have hSat : satisfiesAll fs (witnessModel a false) := fun f hf => List.all_eq_true.mp hMod f hf
      simp [evalFormula, listForcesLit_sound hForce hSat])
  simp [hOcc, hT, hF]

/-- Fast certificate lemma for `.openHinge` (requires both a `true` and `false` witness model). -/
private theorem synthesizeAtomStatus_fast_openHinge {fs : List LinguisticFormula} {a : SemanticAtom}
    (hOcc : atomOccursInFormulas a fs = true)
    (hTMod : (.atom a :: fs).all (evalFormula (witnessModel a true)) = true)
    (hFMod : (.neg (.atom a) :: fs).all (evalFormula (witnessModel a false)) = true) :
    synthesizeAtomStatus fs a = .openHinge := by
  unfold synthesizeAtomStatus
  simp [hOcc, isSatisfiable_of_witness _ hTMod, isSatisfiable_of_witness _ hFMod]

/-- Fast certificate lemma for `.unconstrained` (atom absent and corpus satisfiable). -/
private theorem synthesizeAtomStatus_fast_unconstrained {fs : List LinguisticFormula} {a : SemanticAtom}
    (hOcc : atomOccursInFormulas a fs = false)
    (hMod : fs.all (evalFormula (witnessModel a true)) = true) :
    synthesizeAtomStatus fs a = .unconstrained := by
  unfold synthesizeAtomStatus
  simp [hOcc, isSatisfiable_of_witness _ hMod]

/-- Combined linear-time Boolean certificate checker verifying that `fs` assigns
atom `a` the exact status `target`. -/
private def statusCert (fs : List LinguisticFormula) (a : SemanticAtom)
    (target : SynthesizedStatus) : Bool :=
  match target with
  | .forcedTrue =>
      atomOccursInFormulas a fs && fs.all (evalFormula (witnessModel a true)) && listForcesLit fs a true
  | .forcedFalse =>
      atomOccursInFormulas a fs && fs.all (evalFormula (witnessModel a false)) && listForcesLit fs a false
  | .openHinge =>
      atomOccursInFormulas a fs &&
      (.atom a :: fs).all (evalFormula (witnessModel a true)) &&
      (.neg (.atom a) :: fs).all (evalFormula (witnessModel a false))
  | .unconstrained =>
      !atomOccursInFormulas a fs && fs.all (evalFormula (witnessModel a true))
  | .corpusInconsistent => false

/-- Master soundness bridge: whenever `statusCert fs a target = true`, the full
SAT-based `synthesizeAtomStatus fs a` equals `target`. -/
private theorem synthesizeAtomStatus_eq_of_cert (fs : List LinguisticFormula) (a : SemanticAtom)
    (target : SynthesizedStatus)
    (hCert : statusCert fs a target = true) :
    synthesizeAtomStatus fs a = target := by
  unfold statusCert at hCert
  cases target with
  | forcedTrue =>
    simp only [Bool.and_eq_true] at hCert
    exact synthesizeAtomStatus_fast_forcedTrue hCert.1.1 hCert.1.2 hCert.2
  | forcedFalse =>
    simp only [Bool.and_eq_true] at hCert
    exact synthesizeAtomStatus_fast_forcedFalse hCert.1.1 hCert.1.2 hCert.2
  | openHinge =>
    simp only [Bool.and_eq_true] at hCert
    exact synthesizeAtomStatus_fast_openHinge hCert.1.1 hCert.1.2 hCert.2
  | unconstrained =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCert
    exact synthesizeAtomStatus_fast_unconstrained hCert.1 hCert.2
  | corpusInconsistent => cases hCert

/-- Certifies that the full 53-passage expanded corpus preserves every single
one of the 16 strict-scoped atom statuses (`strictStatus a`). -/
theorem expandedCorpus_preserves_strict_synthesis_invariants (a : SemanticAtom) :
    synthesizeAtomStatus (compileCorpusFormulas .strictScoped [] expandedCanonicalSemanticCorpus) a =
      strictStatus a := by
  apply synthesizeAtomStatus_eq_of_cert
  cases a <;> decide +kernel

/-- Deleting any passage other than `SRC.SE1.DEUT.32.8-9` (the sole witness for
the open `divineCouncilNations` atom) preserves every strict-scoped status across
all 16 semantic atoms in the 53-passage corpus. In particular, deleting
`SRC.NT.1TIM.1.8-11` no longer drops the anti-slave-trade prohibition because
`SRC.NT.CR.REV.18.1-24` provides a second independent canonical witness. -/
theorem expandedCorpus_full_53_passage_deletion_robustness :
    ∀ c ∈ expandedCanonicalSemanticCorpus,
      c.sourceId ≠ "SRC.SE1.DEUT.32.8-9" →
      ∀ a : SemanticAtom,
        synthesizeAtomStatus
          (compileCorpusFormulas .strictScoped []
            (expandedCanonicalSemanticCorpus.filter (fun x => x.sourceId != c.sourceId))) a =
          strictStatus a := by
  have cert :
      (expandedCanonicalSemanticCorpus.all fun c =>
        c.sourceId == "SRC.SE1.DEUT.32.8-9" ||
        allSemanticAtoms.all fun a =>
          statusCert
            (compileCorpusFormulas .strictScoped []
              (expandedCanonicalSemanticCorpus.filter (fun x => x.sourceId != c.sourceId)))
            a (strictStatus a)) = true := by
    decide +kernel
  intro c hc hNe a
  have hRow := List.all_eq_true.mp cert c hc
  simp only [Bool.or_eq_true, beq_iff_eq, hNe, false_or] at hRow
  exact synthesizeAtomStatus_eq_of_cert _ _ _ (List.all_eq_true.mp hRow a (mem_allSemanticAtoms a))

/-! ## O(53) Pigeonhole Pair-Deletion Robustness Across All C(52, 2) = 1,326 Pairs

Instead of brute-forcing 1,326 separate SAT runs, the lemmas below prove exact
pair-deletion robustness in O(53) time by counting distinct strict witnesses:
- `pick_from_three`: if an atom has `>= 3` distinct active witnesses, deleting
  ANY two passages (`id1`, `id2`) leaves at least one surviving witness.
- `pick_from_two_distinct`: if an atom has exactly `2` strict witnesses (`w1`,
  `w2`), deleting ANY pair other than `{w1, w2}` leaves one surviving witness.
- `pair_subset_all_sat`: any model satisfying the full 53-passage corpus
  automatically satisfies every deleted subcorpus.
-/

/-- Unordered pairs of distinct elements drawn in list order (`C(n, 2)`). -/
def unorderedPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ unorderedPairs xs

/-- The 52 passages in `expandedCanonicalSemanticCorpus` excluding the sole
`divineCouncilNations` witness `SRC.SE1.DEUT.32.8-9`. -/
def nonDeut32SourceIds : List String :=
  (expandedCanonicalSemanticCorpus.filter fun c => c.sourceId != "SRC.SE1.DEUT.32.8-9").map (·.sourceId)

/-- Exact unordered pair predicate matching the two minimal two-witness critical
pairs (`Exod 3:14 + Acts 17:22-31` for `divineSelfExistence`, and
`1 Tim 1:8-11 + Rev 18:1-24` for `forbidSlaveTradeAndAbduction` and its bridge
to `permitChattelSlaveryUniversally`). -/
def isCriticalCorpusPair (id1 id2 : String) : Bool :=
  (id1 == "SRC.OT.EXOD.3.14" && id2 == "SRC.NT.ACTS.17.22-31") ||
  (id1 == "SRC.NT.ACTS.17.22-31" && id2 == "SRC.OT.EXOD.3.14") ||
  (id1 == "SRC.CC.1TIM.1.8-11" && id2 == "SRC.NT.CR.REV.18.1-24") ||
  (id1 == "SRC.NT.CR.REV.18.1-24" && id2 == "SRC.CC.1TIM.1.8-11")

/-- Any strict-active corpus clause whose `sourceId` is neither `id1` nor `id2`
survives into the compiled formula list of the pair-deleted subcorpus. -/
private theorem mem_activeFs_of_clause {id1 id2 : String} {c : ParsedSemanticClause}
    (hcMem : c ∈ expandedCanonicalSemanticCorpus)
    (hAct : clauseActiveInMode .strictScoped c = true)
    (hNe1 : c.sourceId ≠ id1) (hNe2 : c.sourceId ≠ id2) :
    compileClauseFormula [] c ∈
      ((expandedCanonicalSemanticCorpus.filter fun x => x.sourceId != id1 && x.sourceId != id2).filter
        (clauseActiveInMode .strictScoped)).map (compileClauseFormula []) := by
  apply List.mem_map.mpr
  refine ⟨c, ?_, rfl⟩
  rw [List.mem_filter, List.mem_filter]
  exact ⟨⟨hcMem, by simp [hNe1, hNe2]⟩, hAct⟩

/-- Monotonicity of satisfiability under deletion: if valuation `M` satisfies all
compatibility bridges and all strict-active clauses of the full 53-passage
corpus, `M` satisfies any subcorpus obtained by removing `id1` and `id2`. -/
private theorem pair_subset_all_sat {id1 id2 : String} {M : SemanticAtom → Bool}
    (hCompat : compatibilityAndBridgeConstraints.all (evalFormula M) = true)
    (hFull : ((expandedCanonicalSemanticCorpus.filter (clauseActiveInMode .strictScoped)).map
      (compileClauseFormula [])).all (evalFormula M) = true) :
    (compileCorpusFormulas .strictScoped []
      (expandedCanonicalSemanticCorpus.filter fun x => x.sourceId != id1 && x.sourceId != id2)).all
        (evalFormula M) = true := by
  unfold compileCorpusFormulas
  rw [List.all_append]
  refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
  · apply List.all_eq_true.mpr
    intro f hf
    unfold activeCompatibilityConstraints at hf
    exact List.all_eq_true.mp hCompat f (List.mem_filter.mp hf).1
  · apply List.all_eq_true.mpr
    intro f hf
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
    rw [List.mem_filter, List.mem_filter] at hc
    exact List.all_eq_true.mp hFull _ (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc.1.1, hc.2⟩, rfl⟩)

/-- Whenever atom `b` still occurs in `activeFs`, any bridge implication
`b -> ¬a` in `compatibilityAndBridgeConstraints` remains active. -/
private theorem mem_activeCompat_of_bridge {activeFs : List LinguisticFormula}
    {b a : SemanticAtom}
    (hBridge : (.impl (.atom b) (.neg (.atom a))) ∈ compatibilityAndBridgeConstraints)
    (hOccB : atomOccursInFormulas b activeFs = true) :
    (.impl (.atom b) (.neg (.atom a))) ∈ activeCompatibilityConstraints activeFs := by
  unfold activeCompatibilityConstraints
  apply List.mem_filter.mpr
  refine ⟨hBridge, ?_⟩
  apply List.any_eq_true.mpr
  exact ⟨b, mem_allSemanticAtoms b, by simp [atomOccursInFormula, hOccB]⟩

/-- Lift atom occurrence from a single formula `f ∈ fs` to `fs`. -/
private theorem atomOccurs_of_mem {a : SemanticAtom} {f : LinguisticFormula} {fs : List LinguisticFormula}
    (hf : f ∈ fs) (hOcc : atomOccursInFormula a f = true) :
    atomOccursInFormulas a fs = true := by
  unfold atomOccursInFormulas
  exact List.any_eq_true.mpr ⟨f, hf, hOcc⟩

/-- Lift literal forcing from a single formula `f ∈ fs` to `listForcesLit fs`. -/
private theorem forcesLit_mem_listForcesLit {a : SemanticAtom} {val : Bool}
    {f : LinguisticFormula} {fs : List LinguisticFormula}
    (hf : f ∈ fs) (hF : forcesLit a val f = true) :
    listForcesLit fs a val = true := by
  unfold listForcesLit
  exact Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨f, hf, hF⟩))

/-- Derive `listForcesLit fs a false` from an active bridge `b -> ¬a` and a
formula forcing `b = true`. -/
private theorem listForcesLit_impl_neg {b a : SemanticAtom} {fs : List LinguisticFormula}
    (hImp : (.impl (.atom b) (.neg (.atom a))) ∈ fs)
    (hB : fs.any (forcesLit b true) = true) :
    listForcesLit fs a false = true := by
  unfold listForcesLit
  apply Bool.or_eq_true_iff.mpr
  apply Or.inr
  apply List.any_eq_true.mpr
  refine ⟨.impl (.atom b) (.neg (.atom a)), hImp, ?_⟩
  simp [hB]

/-- All strict-active passages in the 53-passage corpus that directly force `a = true`. -/
private def strictForcingWitnesses (a : SemanticAtom) : List ParsedSemanticClause :=
  (expandedCanonicalSemanticCorpus.filter (clauseActiveInMode .strictScoped)).filter fun c =>
    forcesLit a true (compileClauseFormula [] c)

/-- All strict-active passages in the 53-passage corpus in which atom `a` occurs. -/
private def strictOccurringWitnesses (a : SemanticAtom) : List ParsedSemanticClause :=
  (expandedCanonicalSemanticCorpus.filter (clauseActiveInMode .strictScoped)).filter fun c =>
    atomOccursInFormula a (compileClauseFormula [] c)

/-- Pigeonhole lemma (3 witnesses vs. 2 deletions): any duplicate-free list of
at least `3` witness passages must contain a passage different from both `id1`
and `id2`. -/
private theorem pick_from_three {id1 id2 : String} {xs : List ParsedSemanticClause}
    (hNodup : (xs.map (·.sourceId)).Nodup) (hLen : 3 ≤ xs.length) :
    ∃ c ∈ xs, c.sourceId ≠ id1 ∧ c.sourceId ≠ id2 := by
  match xs, hNodup, hLen with
  | c1 :: c2 :: c3 :: _, hnd, _ =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
    by_cases h1 : c1.sourceId ≠ id1 ∧ c1.sourceId ≠ id2
    · exact ⟨c1, List.mem_cons_self, h1⟩
    · by_cases h2 : c2.sourceId ≠ id1 ∧ c2.sourceId ≠ id2
      · exact ⟨c2, List.mem_cons_of_mem _ List.mem_cons_self, h2⟩
      · refine ⟨c3, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
        by_contra h3
        push Not at h1 h2 h3
        have h12 : c1.sourceId ≠ c2.sourceId := hnd.1.1
        have h13 : c1.sourceId ≠ c3.sourceId := hnd.1.2.1
        have h23 : c2.sourceId ≠ c3.sourceId := hnd.2.1.1
        by_cases e1 : c1.sourceId = id1
        · by_cases e2 : c2.sourceId = id1
          · exact h12 (e1.trans e2.symm)
          · have e2' : c2.sourceId = id2 := h2 e2
            by_cases e3 : c3.sourceId = id1
            · exact h13 (e1.trans e3.symm)
            · exact h23 (e2'.trans (h3 e3).symm)
        · have e1' : c1.sourceId = id2 := h1 e1
          by_cases e2 : c2.sourceId = id1
          · by_cases e3 : c3.sourceId = id1
            · exact h23 (e2.trans e3.symm)
            · exact h13 (e1'.trans (h3 e3).symm)
          · exact h12 (e1'.trans (h2 e2).symm)

/-- Pigeonhole lemma (2 critical witnesses): given two distinct witnesses `w1 ≠ w2`,
any deleted pair `(id1, id2)` other than `{w1, w2}` leaves at least one of them intact. -/
private theorem pick_from_two_distinct {id1 id2 w1 w2 : String}
    (hDistinctW : w1 ≠ w2)
    (hNotCrit : ¬ ((id1 = w1 ∧ id2 = w2) ∨ (id1 = w2 ∧ id2 = w1)))
    {xs : List ParsedSemanticClause}
    (h1 : ∃ c ∈ xs, c.sourceId = w1)
    (h2 : ∃ c ∈ xs, c.sourceId = w2) :
    ∃ c ∈ xs, c.sourceId ≠ id1 ∧ c.sourceId ≠ id2 := by
  obtain ⟨c1, hc1, rfl⟩ := h1
  obtain ⟨c2, hc2, rfl⟩ := h2
  by_cases a1 : c1.sourceId ≠ id1 ∧ c1.sourceId ≠ id2
  · exact ⟨c1, hc1, a1⟩
  · by_cases a2 : c2.sourceId ≠ id1 ∧ c2.sourceId ≠ id2
    · exact ⟨c2, hc2, a2⟩
    · exfalso
      push Not at a1 a2
      by_cases e1 : c1.sourceId = id1
      · by_cases e2 : c2.sourceId = id1
        · exact hDistinctW (e1.trans e2.symm)
        · exact hNotCrit (Or.inl ⟨e1.symm, (a2 e2).symm⟩)
      · have e1' : c1.sourceId = id2 := a1 e1
        by_cases e2 : c2.sourceId = id1
        · exact hNotCrit (Or.inr ⟨e2.symm, e1'.symm⟩)
        · exact hDistinctW (e1'.trans (a2 e2).symm)

/-- Any formula that forces `a = true` necessarily mentions `a`. -/
private theorem forcesLit_true_implies_occurs {a : SemanticAtom} :
    ∀ {f : LinguisticFormula}, forcesLit a true f = true → atomOccursInFormula a f = true
  | .atom x, hf => by
    simp only [forcesLit, Bool.and_true, beq_iff_eq] at hf
    simp [atomOccursInFormula, hf]
  | .neg (.atom _), hf => by simp [forcesLit] at hf
  | .neg .top, hf | .neg .bot, hf | .neg (.neg _), hf | .neg (.conj _ _), hf
  | .neg (.disj _ _), hf | .neg (.impl _ _), hf => by simp [forcesLit] at hf
  | .conj _ _, hf => by
    simp only [forcesLit, Bool.or_eq_true] at hf
    simp only [atomOccursInFormula, Bool.or_eq_true]
    exact hf.imp forcesLit_true_implies_occurs forcesLit_true_implies_occurs
  | .disj _ _, hf => by
    simp only [forcesLit, Bool.and_eq_true] at hf
    simp only [atomOccursInFormula, Bool.or_eq_true]
    exact Or.inl (forcesLit_true_implies_occurs hf.1)
  | .top, hf | .bot, hf | .impl _ _, hf => by simp [forcesLit] at hf

/-- Surviving-witness transfer for `.forcedTrue`: one surviving forcing passage
keeps atom `a` strictly `.forcedTrue` after deleting `id1` and `id2`. -/
private theorem pair_surviving_forcedTrue {id1 id2 : String} {a : SemanticAtom}
    (hSatC : compatibilityAndBridgeConstraints.all (evalFormula (witnessModel a true)) = true)
    (hSatF : ((expandedCanonicalSemanticCorpus.filter (clauseActiveInMode .strictScoped)).map
      (compileClauseFormula [])).all (evalFormula (witnessModel a true)) = true)
    (hW : ∃ c ∈ strictForcingWitnesses a, c.sourceId ≠ id1 ∧ c.sourceId ≠ id2) :
    synthesizeAtomStatus
      (compileCorpusFormulas .strictScoped []
        (expandedCanonicalSemanticCorpus.filter fun x => x.sourceId != id1 && x.sourceId != id2)) a =
      .forcedTrue := by
  obtain ⟨c, hcW, hNe1, hNe2⟩ := hW
  unfold strictForcingWitnesses at hcW
  rw [List.mem_filter, List.mem_filter] at hcW
  obtain ⟨⟨hcMem, hAct⟩, hForc⟩ := hcW
  have hMemA := mem_activeFs_of_clause hcMem hAct hNe1 hNe2
  have hMemFull : compileClauseFormula [] c ∈
      compileCorpusFormulas .strictScoped []
        (expandedCanonicalSemanticCorpus.filter fun x => x.sourceId != id1 && x.sourceId != id2) :=
    List.mem_append_right _ hMemA
  have hOccC : atomOccursInFormula a (compileClauseFormula [] c) = true :=
    forcesLit_true_implies_occurs hForc
  apply synthesizeAtomStatus_eq_of_cert
  unfold statusCert
  simp only [Bool.and_eq_true]
  exact ⟨⟨atomOccurs_of_mem hMemFull hOccC, pair_subset_all_sat hSatC hSatF⟩,
    forcesLit_mem_listForcesLit hMemFull hForc⟩

/-- Surviving-witness transfer for `.forcedFalse` via a bridge `b -> ¬a`: one
surviving forcing passage for `b` keeps `a` strictly `.forcedFalse`. -/
private theorem pair_surviving_forcedFalse_via_bridge {id1 id2 : String} {a b : SemanticAtom}
    (hBridge : (.impl (.atom b) (.neg (.atom a))) ∈ compatibilityAndBridgeConstraints)
    (hSatC : compatibilityAndBridgeConstraints.all (evalFormula (witnessModel a false)) = true)
    (hSatF : ((expandedCanonicalSemanticCorpus.filter (clauseActiveInMode .strictScoped)).map
      (compileClauseFormula [])).all (evalFormula (witnessModel a false)) = true)
    (hW : ∃ c ∈ strictForcingWitnesses b, c.sourceId ≠ id1 ∧ c.sourceId ≠ id2) :
    synthesizeAtomStatus
      (compileCorpusFormulas .strictScoped []
        (expandedCanonicalSemanticCorpus.filter fun x => x.sourceId != id1 && x.sourceId != id2)) a =
      .forcedFalse := by
  obtain ⟨c, hcW, hNe1, hNe2⟩ := hW
  unfold strictForcingWitnesses at hcW
  rw [List.mem_filter, List.mem_filter] at hcW
  obtain ⟨⟨hcMem, hAct⟩, hForcB⟩ := hcW
  have hMemA := mem_activeFs_of_clause hcMem hAct hNe1 hNe2
  have hOccB : atomOccursInFormula b (compileClauseFormula [] c) = true :=
    forcesLit_true_implies_occurs hForcB
  have hBridgeAct : (.impl (.atom b) (.neg (.atom a))) ∈
      activeCompatibilityConstraints
        (((expandedCanonicalSemanticCorpus.filter fun x => x.sourceId != id1 && x.sourceId != id2).filter
          (clauseActiveInMode .strictScoped)).map (compileClauseFormula [])) :=
    mem_activeCompat_of_bridge hBridge (atomOccurs_of_mem hMemA hOccB)
  have hBridgeFull : (.impl (.atom b) (.neg (.atom a))) ∈
      compileCorpusFormulas .strictScoped []
        (expandedCanonicalSemanticCorpus.filter fun x => x.sourceId != id1 && x.sourceId != id2) :=
    List.mem_append_left _ hBridgeAct
  have hMemFull : compileClauseFormula [] c ∈
      compileCorpusFormulas .strictScoped []
        (expandedCanonicalSemanticCorpus.filter fun x => x.sourceId != id1 && x.sourceId != id2) :=
    List.mem_append_right _ hMemA
  apply synthesizeAtomStatus_eq_of_cert
  unfold statusCert
  simp only [Bool.and_eq_true]
  refine ⟨⟨atomOccurs_of_mem hBridgeFull (by simp [atomOccursInFormula]), pair_subset_all_sat hSatC hSatF⟩, ?_⟩
  exact listForcesLit_impl_neg hBridgeFull (List.any_eq_true.mpr ⟨_, hMemFull, hForcB⟩)

/-- Surviving-witness transfer for `.openHinge`: one surviving passage mentioning
`a`, paired with the full-corpus `true` and `false` models, keeps `a` `.openHinge`. -/
private theorem pair_surviving_openHinge {id1 id2 : String} {a : SemanticAtom}
    (hEvalT : evalFormula (witnessModel a true) (.atom a) = true)
    (hEvalF : evalFormula (witnessModel a false) (.neg (.atom a)) = true)
    (hSatCT : compatibilityAndBridgeConstraints.all (evalFormula (witnessModel a true)) = true)
    (hSatFT : ((expandedCanonicalSemanticCorpus.filter (clauseActiveInMode .strictScoped)).map
      (compileClauseFormula [])).all (evalFormula (witnessModel a true)) = true)
    (hSatCF : compatibilityAndBridgeConstraints.all (evalFormula (witnessModel a false)) = true)
    (hSatFF : ((expandedCanonicalSemanticCorpus.filter (clauseActiveInMode .strictScoped)).map
      (compileClauseFormula [])).all (evalFormula (witnessModel a false)) = true)
    (hW : ∃ c ∈ strictOccurringWitnesses a, c.sourceId ≠ id1 ∧ c.sourceId ≠ id2) :
    synthesizeAtomStatus
      (compileCorpusFormulas .strictScoped []
        (expandedCanonicalSemanticCorpus.filter fun x => x.sourceId != id1 && x.sourceId != id2)) a =
      .openHinge := by
  obtain ⟨c, hcW, hNe1, hNe2⟩ := hW
  unfold strictOccurringWitnesses at hcW
  rw [List.mem_filter, List.mem_filter] at hcW
  obtain ⟨⟨hcMem, hAct⟩, hOcc⟩ := hcW
  have hMemFull : compileClauseFormula [] c ∈
      compileCorpusFormulas .strictScoped []
        (expandedCanonicalSemanticCorpus.filter fun x => x.sourceId != id1 && x.sourceId != id2) :=
    List.mem_append_right _ (mem_activeFs_of_clause hcMem hAct hNe1 hNe2)
  apply synthesizeAtomStatus_eq_of_cert
  unfold statusCert
  simp only [Bool.and_eq_true, List.all_cons]
  exact ⟨⟨atomOccurs_of_mem hMemFull hOcc, ⟨hEvalT, pair_subset_all_sat hSatCT hSatFT⟩⟩,
    ⟨hEvalF, pair_subset_all_sat hSatCF hSatFF⟩⟩

/-- Deletion preserves `.unconstrained` for `forbidExtraditingEscapedSlave`
because removing passages can never introduce an absent atom. -/
private theorem pair_surviving_unconstrained {id1 id2 : String}
    (hSatC : compatibilityAndBridgeConstraints.all (evalFormula (witnessModel .forbidExtraditingEscapedSlave true)) = true)
    (hSatF : ((expandedCanonicalSemanticCorpus.filter (clauseActiveInMode .strictScoped)).map
      (compileClauseFormula [])).all (evalFormula (witnessModel .forbidExtraditingEscapedSlave true)) = true)
    (hNoCompat : compatibilityAndBridgeConstraints.all (fun f => !atomOccursInFormula .forbidExtraditingEscapedSlave f) = true)
    (hNoFull : ((expandedCanonicalSemanticCorpus.filter (clauseActiveInMode .strictScoped)).map
      (compileClauseFormula [])).all (fun f => !atomOccursInFormula .forbidExtraditingEscapedSlave f) = true) :
    synthesizeAtomStatus
      (compileCorpusFormulas .strictScoped []
        (expandedCanonicalSemanticCorpus.filter fun x => x.sourceId != id1 && x.sourceId != id2))
        .forbidExtraditingEscapedSlave = .unconstrained := by
  apply synthesizeAtomStatus_eq_of_cert
  unfold statusCert
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨?_, pair_subset_all_sat hSatC hSatF⟩
  unfold atomOccursInFormulas
  rw [List.any_eq_false]
  intro f hf
  unfold compileCorpusFormulas at hf
  rcases List.mem_append.mp hf with hC | hA
  · unfold activeCompatibilityConstraints at hC
    have hF := List.all_eq_true.mp hNoCompat f (List.mem_filter.mp hC).1
    simpa using hF
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hA
    rw [List.mem_filter, List.mem_filter] at hc
    have hF := List.all_eq_true.mp hNoFull _ (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc.1.1, hc.2⟩, rfl⟩)
    simpa using hF

/-- Direct two-model witness lemma proving `.openHinge` on the two exact critical
pair deletions without invoking brute-force SAT. -/
private theorem synthesizeAtomStatus_openHinge_of_models {fs : List LinguisticFormula}
    {a : SemanticAtom} (mT mF : SemanticAtom → Bool)
    (hOcc : atomOccursInFormulas a fs = true)
    (hT : (.atom a :: fs).all (evalFormula mT) = true)
    (hF : (.neg (.atom a) :: fs).all (evalFormula mF) = true) :
    synthesizeAtomStatus fs a = .openHinge := by
  unfold synthesizeAtomStatus
  simp [hOcc, isSatisfiable_of_witness mT hT, isSatisfiable_of_witness mF hF]

set_option maxRecDepth 65536 in
/-- Exact 1,326-pair deletion robustness theorem across all `C(52, 2) = 1,326`
unordered pairs of non-`Deut 32:8-9` passages in `expandedCanonicalSemanticCorpus`,
proved in O(53) time via pigeonhole witnesses with zero heuristic shortcuts:
1. `nonDeut32SourceIds.length = 52`, `(unorderedPairs nonDeut32SourceIds).length = 1326`,
   and exactly `2` of those `1,326` pairs satisfy `isCriticalCorpusPair`.
2. Removing ANY non-critical pair `(id1, id2)` (all `1,324` of the `1,326` pairs)
   preserves ALL 16 strict-scoped atom statuses identically!
3. Removing EITHER of the exact two critical pairs drops a forced invariant to `.openHinge`:
   - `("SRC.OT.EXOD.3.14", "SRC.NT.ACTS.17.22-31")` drops `divineSelfExistence`
     from `.forcedTrue` to `.openHinge` (leaving `Isa 44:6`'s open disjunction);
   - `("SRC.CC.1TIM.1.8-11", "SRC.NT.CR.REV.18.1-24")` drops `forbidSlaveTradeAndAbduction`
     from `.forcedTrue` to `.openHinge` (leaving `Exod 21:16`'s open MT/LXX branch). -/
theorem expandedCorpus_all_1326_pair_deletions :
    nonDeut32SourceIds.length = 52 ∧
    (unorderedPairs nonDeut32SourceIds).length = 1326 ∧
    ((unorderedPairs nonDeut32SourceIds).countP fun p => isCriticalCorpusPair p.1 p.2) = 2 ∧
    (∀ id1 id2 : String,
      id1 ≠ "SRC.SE1.DEUT.32.8-9" →
      id2 ≠ "SRC.SE1.DEUT.32.8-9" →
      isCriticalCorpusPair id1 id2 = false →
      ∀ a : SemanticAtom,
        synthesizeAtomStatus
          (compileCorpusFormulas .strictScoped []
            (expandedCanonicalSemanticCorpus.filter fun x => x.sourceId != id1 && x.sourceId != id2)) a =
          strictStatus a) ∧
    synthesizeAtomStatus
      (compileCorpusFormulas .strictScoped []
        (expandedCanonicalSemanticCorpus.filter fun x =>
          x.sourceId != "SRC.OT.EXOD.3.14" && x.sourceId != "SRC.NT.ACTS.17.22-31"))
      .divineSelfExistence = .openHinge ∧
    synthesizeAtomStatus
      (compileCorpusFormulas .strictScoped []
        (expandedCanonicalSemanticCorpus.filter fun x =>
          x.sourceId != "SRC.CC.1TIM.1.8-11" && x.sourceId != "SRC.NT.CR.REV.18.1-24"))
      .forbidSlaveTradeAndAbduction = .openHinge := by
  have hCounts :
      nonDeut32SourceIds.length = 52 ∧
      (unorderedPairs nonDeut32SourceIds).length = 1326 ∧
      ((unorderedPairs nonDeut32SourceIds).countP fun p => isCriticalCorpusPair p.1 p.2) = 2 := by
    decide +kernel
  have hDrop1 :
      synthesizeAtomStatus
        (compileCorpusFormulas .strictScoped []
          (expandedCanonicalSemanticCorpus.filter fun x =>
            x.sourceId != "SRC.OT.EXOD.3.14" && x.sourceId != "SRC.NT.ACTS.17.22-31"))
        .divineSelfExistence = .openHinge := by
    let mT := witnessModel .divineSelfExistence true
    let mF : SemanticAtom → Bool := fun x => if x == .divineSelfExistence then false else mT x
    exact synthesizeAtomStatus_openHinge_of_models mT mF (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hDrop2 :
      synthesizeAtomStatus
        (compileCorpusFormulas .strictScoped []
          (expandedCanonicalSemanticCorpus.filter fun x =>
            x.sourceId != "SRC.CC.1TIM.1.8-11" && x.sourceId != "SRC.NT.CR.REV.18.1-24"))
        .forbidSlaveTradeAndAbduction = .openHinge := by
    let mT := witnessModel .forbidSlaveTradeAndAbduction true
    let mF : SemanticAtom → Bool := fun x => if x == .forbidSlaveTradeAndAbduction then false else mT x
    exact synthesizeAtomStatus_openHinge_of_models mT mF (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨hCounts.1, hCounts.2.1, hCounts.2.2, ?_, hDrop1, hDrop2⟩
  intro id1 id2 hNe1 hNe2 hNotCrit a
  have hNotExodActs : ¬ ((id1 = "SRC.OT.EXOD.3.14" ∧ id2 = "SRC.NT.ACTS.17.22-31") ∨
      (id1 = "SRC.NT.ACTS.17.22-31" ∧ id2 = "SRC.OT.EXOD.3.14")) := by
    intro h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [isCriticalCorpusPair] at hNotCrit
  have hNotTimRev : ¬ ((id1 = "SRC.CC.1TIM.1.8-11" ∧ id2 = "SRC.NT.CR.REV.18.1-24") ∨
      (id1 = "SRC.NT.CR.REV.18.1-24" ∧ id2 = "SRC.CC.1TIM.1.8-11")) := by
    intro h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [isCriticalCorpusPair] at hNotCrit
  cases a with
  | creationHasOrigin =>
    exact pair_surviving_forcedTrue (by decide +kernel) (by decide +kernel)
      (pick_from_three (by decide +kernel) (by decide +kernel))
  | divineSelfExistence =>
    have hW : ∃ c ∈ strictForcingWitnesses .divineSelfExistence, c.sourceId ≠ id1 ∧ c.sourceId ≠ id2 :=
      pick_from_two_distinct (by decide) hNotExodActs
        (by have h : (strictForcingWitnesses .divineSelfExistence).any (fun c => c.sourceId == "SRC.OT.EXOD.3.14") = true := by decide +kernel
            obtain ⟨c, hc, heq⟩ := List.any_eq_true.mp h; exact ⟨c, hc, beq_iff_eq.mp heq⟩)
        (by have h : (strictForcingWitnesses .divineSelfExistence).any (fun c => c.sourceId == "SRC.NT.ACTS.17.22-31") = true := by decide +kernel
            obtain ⟨c, hc, heq⟩ := List.any_eq_true.mp h; exact ⟨c, hc, beq_iff_eq.mp heq⟩)
    exact pair_surviving_forcedTrue (by decide +kernel) (by decide +kernel) hW
  | humanImageBearing =>
    exact pair_surviving_forcedTrue (by decide +kernel) (by decide +kernel)
      (pick_from_three (by decide +kernel) (by decide +kernel))
  | universalLoveAndJustice =>
    exact pair_surviving_forcedTrue (by decide +kernel) (by decide +kernel)
      (pick_from_three (by decide +kernel) (by decide +kernel))
  | forbidSlaveTradeAndAbduction =>
    have hW : ∃ c ∈ strictForcingWitnesses .forbidSlaveTradeAndAbduction, c.sourceId ≠ id1 ∧ c.sourceId ≠ id2 :=
      pick_from_two_distinct (by decide) hNotTimRev
        (by have h : (strictForcingWitnesses .forbidSlaveTradeAndAbduction).any (fun c => c.sourceId == "SRC.CC.1TIM.1.8-11") = true := by decide +kernel
            obtain ⟨c, hc, heq⟩ := List.any_eq_true.mp h; exact ⟨c, hc, beq_iff_eq.mp heq⟩)
        (by have h : (strictForcingWitnesses .forbidSlaveTradeAndAbduction).any (fun c => c.sourceId == "SRC.NT.CR.REV.18.1-24") = true := by decide +kernel
            obtain ⟨c, hc, heq⟩ := List.any_eq_true.mp h; exact ⟨c, hc, beq_iff_eq.mp heq⟩)
    exact pair_surviving_forcedTrue (by decide +kernel) (by decide +kernel) hW
  | permitChattelSlaveryUniversally =>
    have hW : ∃ c ∈ strictForcingWitnesses .forbidSlaveTradeAndAbduction, c.sourceId ≠ id1 ∧ c.sourceId ≠ id2 :=
      pick_from_two_distinct (by decide) hNotTimRev
        (by have h : (strictForcingWitnesses .forbidSlaveTradeAndAbduction).any (fun c => c.sourceId == "SRC.CC.1TIM.1.8-11") = true := by decide +kernel
            obtain ⟨c, hc, heq⟩ := List.any_eq_true.mp h; exact ⟨c, hc, beq_iff_eq.mp heq⟩)
        (by have h : (strictForcingWitnesses .forbidSlaveTradeAndAbduction).any (fun c => c.sourceId == "SRC.NT.CR.REV.18.1-24") = true := by decide +kernel
            obtain ⟨c, hc, heq⟩ := List.any_eq_true.mp h; exact ⟨c, hc, beq_iff_eq.mp heq⟩)
    exact pair_surviving_forcedFalse_via_bridge (b := .forbidSlaveTradeAndAbduction) (by decide) (by decide +kernel) (by decide +kernel) hW
  | forbidExtraditingEscapedSlave =>
    exact pair_surviving_unconstrained (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | impartialWitnessAndLeaderAccountability =>
    exact pair_surviving_forcedTrue (by decide +kernel) (by decide +kernel)
      (pick_from_three (by decide +kernel) (by decide +kernel))
  | innocentSufferPresently =>
    exact pair_surviving_forcedTrue (by decide +kernel) (by decide +kernel)
      (pick_from_three (by decide +kernel) (by decide +kernel))
  | strictPresentRetribution =>
    exact pair_surviving_forcedFalse_via_bridge (b := .innocentSufferPresently) (by decide) (by decide +kernel) (by decide +kernel)
      (pick_from_three (by decide +kernel) (by decide +kernel))
  | bodilyResurrection =>
    exact pair_surviving_forcedTrue (by decide +kernel) (by decide +kernel)
      (pick_from_three (by decide +kernel) (by decide +kernel))
  | mediatorUncreated =>
    exact pair_surviving_openHinge (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (pick_from_three (by decide +kernel) (by decide +kernel))
  | eternalConsciousTorment =>
    exact pair_surviving_openHinge (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (pick_from_three (by decide +kernel) (by decide +kernel))
  | conditionalDestruction =>
    exact pair_surviving_openHinge (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (pick_from_three (by decide +kernel) (by decide +kernel))
  | universalRestoration =>
    exact pair_surviving_openHinge (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (pick_from_three (by decide +kernel) (by decide +kernel))
  | divineCouncilNations =>
    have hW : ∃ c ∈ strictOccurringWitnesses .divineCouncilNations, c.sourceId ≠ id1 ∧ c.sourceId ≠ id2 := by
      have h : (strictOccurringWitnesses .divineCouncilNations).any (fun c => c.sourceId == "SRC.SE1.DEUT.32.8-9") = true := by decide +kernel
      obtain ⟨c, hc, heq⟩ := List.any_eq_true.mp h
      have hId : c.sourceId = "SRC.SE1.DEUT.32.8-9" := beq_iff_eq.mp heq
      exact ⟨c, hc, by rw [hId]; exact hNe1.symm, by rw [hId]; exact hNe2.symm⟩
    exact pair_surviving_openHinge (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hW

/-- Columns give origin, love and justice, innocent suffering, and strict present
retribution. Filtering happens before compilation so compatibility is recomputed. -/
private def deletionStatuses (mode : ExtractionMode) (id : String) : List SynthesizedStatus :=
  let remaining := expandedCanonicalSemanticCorpus.filter (fun c => c.sourceId != id)
  let fs := compileCorpusFormulas mode [] remaining
  let atoms : List SemanticAtom := [.creationHasOrigin, .universalLoveAndJustice,
    .innocentSufferPresently, .strictPresentRetribution]
  atoms.map (synthesizeAtomStatus fs)

private theorem deletionStatuses_eq_expected (mode : ExtractionMode) (id : String)
    (h1 : synthesizeAtomStatus (compileCorpusFormulas mode [] (expandedCanonicalSemanticCorpus.filter (fun c => c.sourceId != id))) .creationHasOrigin = .forcedTrue)
    (h2 : synthesizeAtomStatus (compileCorpusFormulas mode [] (expandedCanonicalSemanticCorpus.filter (fun c => c.sourceId != id))) .universalLoveAndJustice = .forcedTrue)
    (h3 : synthesizeAtomStatus (compileCorpusFormulas mode [] (expandedCanonicalSemanticCorpus.filter (fun c => c.sourceId != id))) .innocentSufferPresently = .forcedTrue)
    (h4 : synthesizeAtomStatus (compileCorpusFormulas mode [] (expandedCanonicalSemanticCorpus.filter (fun c => c.sourceId != id))) .strictPresentRetribution = .forcedFalse) :
    deletionStatuses mode id = [.forcedTrue, .forcedTrue, .forcedTrue, .forcedFalse] := by
  simp [deletionStatuses, h1, h2, h3, h4]

/-- Removes each of the three named anchors under both filters and verifies full
single-passage deletion robustness across all 52 non-Deut-32 passages in strict-scoped mode. -/
theorem expandedCorpus_eliminates_single_passage_brittleness :
    let expected : List SynthesizedStatus := [.forcedTrue, .forcedTrue, .forcedTrue, .forcedFalse]
    let survives := fun id =>
      deletionStatuses .strictScoped id = expected ∧
      deletionStatuses .strictLiteralAddresseeOnly id = expected
    survives "SRC.OT.GEN.1.1-3" ∧ survives "SRC.OT.MIC.6.8" ∧
      survives "SRC.CC.ECCL.9.11-12" ∧
      (∀ c ∈ expandedCanonicalSemanticCorpus,
        c.sourceId ≠ "SRC.SE1.DEUT.32.8-9" →
        ∀ a : SemanticAtom,
          synthesizeAtomStatus
            (compileCorpusFormulas .strictScoped []
              (expandedCanonicalSemanticCorpus.filter (fun x => x.sourceId != c.sourceId))) a =
            strictStatus a) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, expandedCorpus_full_53_passage_deletion_robustness⟩ <;>
    apply deletionStatuses_eq_expected <;>
    apply synthesizeAtomStatus_eq_of_cert <;>
    decide +kernel

/-- Each pair gives the literal-audience result on the original and expanded corpora. -/
def literalAudienceStatuses : SemanticAtom → SynthesizedStatus × SynthesizedStatus
  | .creationHasOrigin | .bodilyResurrection => (.unconstrained, .forcedTrue)
  | .humanImageBearing | .universalLoveAndJustice | .innocentSufferPresently =>
      (.forcedTrue, .forcedTrue)
  | .strictPresentRetribution => (.forcedFalse, .forcedFalse)
  | .divineSelfExistence | .forbidSlaveTradeAndAbduction | .permitChattelSlaveryUniversally
  | .forbidExtraditingEscapedSlave | .impartialWitnessAndLeaderAccountability
  | .mediatorUncreated | .eternalConsciousTorment | .conditionalDestruction
  | .universalRestoration | .divineCouncilNations => (.unconstrained, .unconstrained)

/-- For each inherited exception, report the editorial tag, the inferred tag,
and whether replacing the former with the latter changes literal inclusion. -/
private def audienceDifferences : List (String × ScopeHorizon × ScopeHorizon × Bool) :=
  expandedCanonicalSemanticCorpus.filterMap fun c => do
    let inferred ← registeredAudience c.sourceId
    if inferred == c.literalAddressee then none else
      let corrected := { c with literalAddressee := inferred }
      let active := clauseActiveInMode .strictLiteralAddresseeOnly
      some (c.sourceId, c.literalAddressee, inferred, active c != active corrected)

private theorem audienceDifferences_exact :
    audienceDifferences =
      [ ("SRC.SE1.DEUT.32.8-9", .covenantIsraelLocal, .congregationLocal, false)
      , ("SRC.SE3.PS.137.1-9", .specificEpisode, .covenantIsraelLocal, false)
      , ("SRC.OT.DAN.12.2-3", .covenantIsraelLocal, .ambiguousScope, false)
      , ("SRC.OT.MIC.6.8", .universalCreaturely, .covenantIsraelLocal, true)
      , ("SRC.NT.MATT.10.28", .specificEpisode, .ambiguousScope, false)
      , ("SRC.NT.SYN.MATT.22.34-40", .specificEpisode, .covenantIsraelLocal, false)
      , ("SRC.NT.MATT.25.41-46", .specificEpisode, .ambiguousScope, false)
      , ("SRC.NT.JA.JOHN.9.1-7", .specificEpisode, .covenantIsraelLocal, false) ] := by
  decide +kernel

private theorem registeredAudience_isSome_of_hasDeepSourceId {sid : String}
    (h : hasDeepSourceId sid = true) : (registeredAudience sid).isSome = true := by
  unfold hasDeepSourceId at h
  unfold registeredAudience
  dsimp only [List.getD] at h ⊢
  cases hFind : (sourceBuckets[deepSourceBucket sid]?.getD []).find? (fun r => r.id == sid) with
  | none =>
    rw [hFind] at h
    exact nomatch h
  | some rec =>
    rw [hFind] at h
    dsimp only at h
    cases hPay : rec.payload with
    | scripture _ =>
      simp [Option.bind, hPay]
    | _ =>
      rw [hPay] at h
      exact nomatch h

/-- All IDs resolve, and every new audience agrees with the registered wording. -/
theorem expandedCorpus_exact_counts_and_unique_ids :
    expandedCanonicalSemanticCorpus.length = 53 ∧
    additionalCanonicalClauses.length = 27 ∧
    listNoDups (expandedCanonicalSemanticCorpus.map (·.sourceId)) = true ∧
    expandedCanonicalSemanticCorpus.all (fun c => hasDeepSourceId c.sourceId) = true ∧
    additionalCanonicalClauses.all (fun c =>
      registeredAudience c.sourceId == some c.literalAddressee) = true := by
  refine ⟨expandedCorpus_basic_checks.1, expandedCorpus_basic_checks.2.1,
    expandedCorpus_basic_checks.2.2.1, expandedCorpus_basic_checks.2.2.2, ?_⟩
  have hDisj : additionalCanonicalClauses.all (fun c =>
      !(audienceDifferences.map (·.1)).contains c.sourceId) = true := by
    rw [audienceDifferences_exact]
    decide
  apply List.all_eq_true.mpr
  intro c hc
  have hcExp : c ∈ expandedCanonicalSemanticCorpus :=
    List.mem_append_right canonicalSemanticCorpus hc
  have hHas : hasDeepSourceId c.sourceId = true :=
    List.all_eq_true.mp expandedCorpus_basic_checks.2.2.2 c hcExp
  have hSome := registeredAudience_isSome_of_hasDeepSourceId hHas
  cases hAud : registeredAudience c.sourceId with
  | none => simp [hAud] at hSome
  | some inferred =>
    by_cases hEq : inferred = c.literalAddressee
    · simp [hEq]
    · exfalso
      have hNotIn := List.all_eq_true.mp hDisj c hc
      simp only [Bool.not_eq_true'] at hNotIn
      have hMemDiff : (c.sourceId, c.literalAddressee, inferred,
          clauseActiveInMode .strictLiteralAddresseeOnly c !=
          clauseActiveInMode .strictLiteralAddresseeOnly { c with literalAddressee := inferred }) ∈
          audienceDifferences := by
        unfold audienceDifferences
        apply List.mem_filterMap.mpr
        refine ⟨c, hcExp, ?_⟩
        simp [Option.bind, hAud, hEq]
      have hMemMap : c.sourceId ∈ audienceDifferences.map (·.1) :=
        List.mem_map.mpr ⟨_, hMemDiff, rfl⟩
      have hCont : (audienceDifferences.map (·.1)).contains c.sourceId = true :=
        List.contains_iff_mem.mpr hMemMap
      rw [hNotIn] at hCont
      exact nomatch hCont

/-- The inherited reach grounds describe the Song's Israelite assembly, the
exiles addressing Babylon, Daniel's own people, Micah's singular mortal, the
Twelve, the legal expert, the disciples hearing the judgment discourse, and the
disciples in Jerusalem. Only Micah's vocative changes inclusion. The public
royal letter in Daniel supplies an independent witness after that correction. -/
theorem expandedCorpus_literal_addressee_audit :
    (∀ a : SemanticAtom,
      (synthesizeAtomStatus (compileCorpusFormulas .strictLiteralAddresseeOnly [] canonicalSemanticCorpus) a,
       synthesizeAtomStatus (compileCorpusFormulas .strictLiteralAddresseeOnly [] expandedCanonicalSemanticCorpus) a) =
        literalAudienceStatuses a) ∧
    audienceDifferences =
      [ ("SRC.SE1.DEUT.32.8-9", .covenantIsraelLocal, .congregationLocal, false)
      , ("SRC.SE3.PS.137.1-9", .specificEpisode, .covenantIsraelLocal, false)
      , ("SRC.OT.DAN.12.2-3", .covenantIsraelLocal, .ambiguousScope, false)
      , ("SRC.OT.MIC.6.8", .universalCreaturely, .covenantIsraelLocal, true)
      , ("SRC.NT.MATT.10.28", .specificEpisode, .ambiguousScope, false)
      , ("SRC.NT.SYN.MATT.22.34-40", .specificEpisode, .covenantIsraelLocal, false)
      , ("SRC.NT.MATT.25.41-46", .specificEpisode, .ambiguousScope, false)
      , ("SRC.NT.JA.JOHN.9.1-7", .specificEpisode, .covenantIsraelLocal, false) ] ∧
    (let afterCorrection := fun corpus =>
       synthesizeAtomStatus (compileCorpusFormulas .strictLiteralAddresseeOnly []
         (retagClauseAddressee "SRC.OT.MIC.6.8" .covenantIsraelLocal corpus)) .universalLoveAndJustice
     (afterCorrection canonicalSemanticCorpus, afterCorrection expandedCanonicalSemanticCorpus) =
       (.unconstrained, .forcedTrue)) := by
  refine ⟨?_, audienceDifferences_exact, ?_⟩
  · intro a
    cases a <;> (
      apply Prod.ext
      · dsimp only [literalAudienceStatuses]; apply synthesizeAtomStatus_eq_of_cert; decide +kernel
      · dsimp only [literalAudienceStatuses]; apply synthesizeAtomStatus_eq_of_cert; decide +kernel)
  · apply Prod.ext
    · dsimp only; apply synthesizeAtomStatus_eq_of_cert; decide +kernel
    · dsimp only; apply synthesizeAtomStatus_eq_of_cert; decide +kernel

/-! ## Literal Addressee Audit and Ten-Stratum Model Conservativity -/

/-- Flatten nested disjunctions into a list of disjuncts for syntactic
entailment checking between the 26-passage and 53-passage corpora. -/
private def disjuncts : LinguisticFormula → List LinguisticFormula
  | .disj φ ψ => disjuncts φ ++ disjuncts ψ
  | f => [f]

/-- Semantics of `disjuncts`: a formula evaluates to `true` iff at least one
flattened disjunct evaluates to `true`. -/
private theorem evalFormula_eq_true_iff_disjuncts {M : SemanticAtom → Bool} :
    ∀ {f : LinguisticFormula}, evalFormula M f = true ↔ ∃ d ∈ disjuncts f, evalFormula M d = true
  | .disj φ ψ => by
    simp only [evalFormula, Bool.or_eq_true, disjuncts, List.mem_append]
    rw [evalFormula_eq_true_iff_disjuncts (f := φ), evalFormula_eq_true_iff_disjuncts (f := ψ)]
    constructor
    · rintro (⟨d, hd, h⟩ | ⟨d, hd, h⟩)
      · exact ⟨d, Or.inl hd, h⟩
      · exact ⟨d, Or.inr hd, h⟩
    · rintro ⟨d, hd | hd, h⟩
      · exact Or.inl ⟨d, hd, h⟩
      · exact Or.inr ⟨d, hd, h⟩
  | .top => by simp [evalFormula, disjuncts]
  | .bot => by simp [evalFormula, disjuncts]
  | .atom _ => by simp [evalFormula, disjuncts]
  | .neg _ => by simp [evalFormula, disjuncts]
  | .conj _ _ => by simp [evalFormula, disjuncts]
  | .impl _ _ => by simp [evalFormula, disjuncts]

/-- Detect tautological disjunctions containing both `a` and `¬a` (such as
two-branch Christological passages covering Creator and Agent readings). -/
private def hasComplementaryPair (ds : List LinguisticFormula) : Bool :=
  ds.any fun d =>
    match d with
    | .atom x => ds.contains (.neg (.atom x))
    | _ => false

/-- Check whether disjunction `f` is entailed by `original` (either because it
is a tautology via complementary literals / `.top`, or because its disjuncts are
a superset of an already-present disjunction `g ∈ original`). -/
private def disjEntailed (original : List LinguisticFormula) (f : LinguisticFormula) : Bool :=
  let ds := disjuncts f
  hasComplementaryPair ds ||
  ds.any (fun d => d == .top) ||
  original.any (fun g => (disjuncts g).all (fun d => ds.contains d))

/-- Soundness of `disjEntailed`: every model satisfying `original` satisfies `f`. -/
private theorem disjEntailed_sound {original : List LinguisticFormula} {M : SemanticAtom → Bool}
    (hOrig : satisfiesAll original M) {f : LinguisticFormula}
    (h : disjEntailed original f = true) : evalFormula M f = true := by
  unfold disjEntailed at h
  simp only [Bool.or_eq_true] at h
  rw [evalFormula_eq_true_iff_disjuncts]
  rcases h with (hComp | hTop) | hSub
  · unfold hasComplementaryPair at hComp
    obtain ⟨d, hdMem, hdComp⟩ := List.any_eq_true.mp hComp
    cases d with
    | atom x =>
      have hNegMem : (.neg (.atom x)) ∈ disjuncts f := List.contains_iff_mem.mp hdComp
      cases hMx : M x with
      | true => exact ⟨.atom x, hdMem, hMx⟩
      | false => exact ⟨.neg (.atom x), hNegMem, by simp [evalFormula, hMx]⟩
    | _ => simp at hdComp
  · obtain ⟨d, hdMem, hdTop⟩ := List.any_eq_true.mp hTop
    have hEq : d = .top := beq_iff_eq.mp hdTop
    exact ⟨d, hdMem, by rw [hEq]; rfl⟩
  · obtain ⟨g, hgMem, hgSub⟩ := List.any_eq_true.mp hSub
    have hgEval : evalFormula M g = true := hOrig g hgMem
    obtain ⟨d, hdMem, hdEval⟩ := (evalFormula_eq_true_iff_disjuncts (f := g)).mp hgEval
    have hdInF : d ∈ disjuncts f :=
      List.contains_iff_mem.mp (List.all_eq_true.mp hgSub d hdMem)
    exact ⟨d, hdInF, hdEval⟩

/-- Syntactic conservativity checker proving that every newly added formula in
the 53-passage corpus is logically entailed by the 26-passage base corpus (so
expanding the corpus eliminates single-passage brittleness without silently
narrowing the open-hinge model family). -/
private def entailedByForced (original : List LinguisticFormula) : LinguisticFormula → Bool
  | .top => true
  | .atom a => listForcesLit original a true
  | .neg (.atom a) => listForcesLit original a false
  | .conj φ ψ => entailedByForced original φ && entailedByForced original ψ
  | .disj φ ψ =>
    entailedByForced original φ || entailedByForced original ψ || disjEntailed original (.disj φ ψ)
  | _ => false

/-- Soundness of `entailedByForced`: any model satisfying `original` also
satisfies every formula certified by `entailedByForced original`. -/
private theorem entailedByForced_sound {original : List LinguisticFormula} {M : SemanticAtom → Bool}
    (hOrig : satisfiesAll original M) :
    ∀ {f : LinguisticFormula}, entailedByForced original f = true → evalFormula M f = true
  | .top, _ => rfl
  | .atom a, h => listForcesLit_sound h hOrig
  | .neg (.atom a), h => by
    have ha := listForcesLit_sound h hOrig
    simp [evalFormula, ha]
  | .conj φ ψ, h => by
    simp only [entailedByForced, Bool.and_eq_true] at h
    simp [evalFormula, entailedByForced_sound hOrig h.1, entailedByForced_sound hOrig h.2]
  | .disj φ ψ, h => by
    simp only [entailedByForced, Bool.or_eq_true] at h
    rcases h with (h1 | h2) | h3
    · simp [evalFormula, entailedByForced_sound hOrig h1]
    · simp [evalFormula, entailedByForced_sound hOrig h2]
    · exact disjEntailed_sound hOrig h3
  | .bot, h => by simp [entailedByForced] at h
  | .neg .top, h => by simp [entailedByForced] at h
  | .neg .bot, h => by simp [entailedByForced] at h
  | .neg (.neg _), h => by simp [entailedByForced] at h
  | .neg (.conj _ _), h => by simp [entailedByForced] at h
  | .neg (.disj _ _), h => by simp [entailedByForced] at h
  | .neg (.impl _ _), h => by simp [entailedByForced] at h
  | .impl _ _, h => by simp [entailedByForced] at h

/-- Joint ten-stratum realization theorem: one `GrandUnifiedRealityModel` base
supports all six `(mediatorUncreated ∈ {true, false}) x (PersonalState ∈
{communion, ceased, excluded})` branches simultaneously, and EVERY branch
satisfies BOTH the 26-passage core corpus and the 53-passage expanded corpus
under the exact same reality interpretation `interpretReality m`. -/
theorem expandedCorpus_realized_by_five_ten_stratum_reality_models :
    ∃ (g : GrandUnifiedRealityModel) (family : Bool → PersonalState → RealityModel),
      ∀ (ground : Bool) (s : PersonalState),
        let m := family ground s
        m.toGrandUnifiedRealityModel = g ∧
        satisfiesAll (compileCorpusFormulas .strictScoped [] canonicalSemanticCorpus) (interpretReality m) ∧
        satisfiesAll (compileCorpusFormulas .strictScoped [] expandedCanonicalSemanticCorpus) (interpretReality m) ∧
        interpretReality m .mediatorUncreated = ground ∧
        interpretReality m .eternalConsciousTorment = decide (s = .excluded) ∧
        interpretReality m .conditionalDestruction = decide (s = .ceased) ∧
        interpretReality m .universalRestoration = decide (s = .communion) := by
  let original := compileCorpusFormulas .strictScoped [] canonicalSemanticCorpus
  let expanded := compileCorpusFormulas .strictScoped [] expandedCanonicalSemanticCorpus
  have certificate : expanded.all (fun f =>
      original.contains f || entailedByForced original f) = true := by
    dsimp only [expanded, original]
    decide +kernel
  have extendModel (M : SemanticAtom → Bool) (holds : satisfiesAll original M) :
      satisfiesAll expanded M := by
    intro f hf
    have checked := List.all_eq_true.mp certificate f hf
    simp only [Bool.or_eq_true] at checked
    rcases checked with hIn | hEnt
    · exact holds f (List.contains_iff_mem.mp hIn)
    · exact entailedByForced_sound holds hEnt
  obtain ⟨g⟩ := grand_unified_reality_jointly_consistent
  let family := fun (b : Bool) (s : PersonalState) =>
    Classical.choose (realizes_canonical_corpus_branch g s b)
  refine ⟨g, family, ?_⟩
  intro b s
  obtain ⟨sameBase, originalHolds, branchValues⟩ :=
    Classical.choose_spec (realizes_canonical_corpus_branch g s b)
  exact ⟨sameBase, originalHolds, extendModel _ originalHolds, branchValues⟩

end DDF.Kernel.ExpandedTextualCorpusSynthesis
