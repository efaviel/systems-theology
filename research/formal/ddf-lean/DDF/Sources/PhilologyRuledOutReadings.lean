import DDF.Sources.Schema

/-!
# Philologically Ruled-Out Interpretive Reading Targets

This list supplies 117 `R.PHIL.*` targets. Together with
`R.GA.LUKE17.3-4.UNCONDITIONAL_TRUST_RESTORATION_MISREADING` and
`R.ER.ROM8.15.INFANTILE_DADDY_GLOSS`, they account for 119 ruled-out
verdicts across 161 philological dossiers.

`compileProfileFromReadings` blocks selections ruled out by the philology
gate. Some of these targets also occur in conclusion `sourceBindings` and
`flipsUnderReadings`.

Every reading ID uses the `R.PHIL.*` prefix (disjoint from all 25 primary
source reading buckets `0..24`, mapped to bucket `25`), resolves to the exact
matching Deep Tier-1 `SourceRecord` for the passage or inscription its verdict
concerns, and carries clean original-language grammatical basis text free of
modern interpretive commentary terms.
-/

namespace DDF.Sources

private def mkPhilRuledOut (readingId sourceId label originalBasis formalParameterTag : String) :
    ReadingOption :=
  { readingId := readingId
    sourceId := sourceId
    label := label
    originalBasis := originalBasis
    formalParameterTag := formalParameterTag
    isContested := true }

/-- The 117 philology-gate rejection targets in the `R.PHIL.*` bucket. -/
def philologyRuledOutReadings : List ReadingOption :=
  [ /- Christology, Creation, and Ground (PHIL.CG.*) -/
    mkPhilRuledOut
      "R.PHIL.CG001.R1"
      "SRC.OT.GEN.1.1-3"
      "בָּרָא itself is pointed as an infinitive construct"
      "The Tiberian form is finite. Genesis 5:1 supplies the contrasting infinitive form בְּרֹא. The temporal analysis of 1:1 can retain its finite verb."
      "philology.ruled_out.cg001.r1"
  , mkPhilRuledOut
      "R.PHIL.CG005.R1"
      "SRC.NT.JOHN.1.1-18"
      "John 1:1c explicitly asserts a reversible personal equation with the one named in 1:1b"
      "The articular λόγος is the subject and θεός is its predicate. In 1:1b and v. 2 πρός relates the Word to a personal referent. These clauses give no explicit convertible equation. Anarthrous predicates can be definite, and article placement alone settles neither definiteness nor personal identity."
      "philology.ruled_out.cg005.r1"
  , mkPhilRuledOut
      "R.PHIL.CG005.R2"
      "SRC.NT.JOHN.1.1-18"
      "A crude indefinite ‘a god’ supplied by the missing article itself"
      "Greek has no indefinite article. A bare predicate before the copula also occurs in qualitative and definite predications. Article counting cannot insert a numeral or make the Word one more god in a class."
      "philology.ruled_out.cg005.r2"
  , mkPhilRuledOut
      "R.PHIL.CG006.R1"
      "SRC.NT.JOHN.1.1-18"
      "μονογενής itself asserts begetting or creation at a point in time"
      "The word is an adjective, distinct from a finite form of γεννάω. Wisdom 7:22 even applies it to the spirit in Wisdom. Supplying an event and dating it would add two pieces of information absent from the word."
      "philology.ruled_out.cg006.r1"
  , mkPhilRuledOut
      "R.PHIL.CG009.R1"
      "SRC.NT.COL.1.15-20"
      "‘First-created’ is the expressed lexical title in v. 15"
      "The transmitted adjective is πρωτότοκος. The distinct adjective πρωτόκτιστος would expressly say ‘first-created’. A creature reading has to argue from the genitive and the context for that interpretation."
      "philology.ruled_out.cg009.r1"
  , mkPhilRuledOut
      "R.PHIL.CG011.R1"
      "SRC.NT.SYN.MARK.13.32"
      "Mark's verb literally means that the Son knows and merely withholds disclosure"
      "The single predicate οἶδεν concerns knowledge throughout the series. A claim about permission to announce the day would supply a different predicate for the Son and change what the Father's exception singles out."
      "philology.ruled_out.cg011.r1"
  , mkPhilRuledOut
      "R.PHIL.CG034.R1"
      "SRC.SE8.HEB.1.5-14"
      "Hebrews 1:10-12 turns from the Son to address Psalm 102:25-27 to the Father"
      "The καί of v. 10 coordinates the citation of LXX Psalm 101:26-28 under πρὸς δὲ τὸν υἱόν in v. 8. The second person continues with the vocative κύριε and the verb ἐθεμελίωσας. Verse 13 introduces the next quotation by asking which angel ever received it."
      "philology.ruled_out.cg034.r1"
  , mkPhilRuledOut
      "R.PHIL.CG035.R1"
      "SRC.OT.ISA.44.6"
      "Isaiah 43-45 demands tribal allegiance while conceding other uncreated gods beside YHWH"
      "Isaiah 43:10 reads לְפָנַי לֹא־נוֹצַר אֵל וְאַחֲרַי לֹא יִהְיֶה. Isaiah 44:6 denies any god besides the speaker, and אֵין עוֹד אֱלֹהִים in 45:21 expressly denies another. The Great Isaiah Scroll (1QIsa^a) attests these denials."
      "philology.ruled_out.cg035.r1"

    /- Finality, Judgment, and Suffering (PHIL.FS.*) -/
  , mkPhilRuledOut
      "R.PHIL.FS001.R1"
      "SRC.OT.DAN.12.2-3"
      "The adjective by itself gives endless activity to both groups"
      "Neither adjective supplies a verb of experiencing. The modified nouns supply the kind of thing that endures."
      "philology.ruled_out.fs001.r1"
  , mkPhilRuledOut
      "R.PHIL.FS001.R2"
      "SRC.NT.MATT.25.41-46"
      "The second occurrence means forever and the first means temporarily solely by position"
      "Identical inflection and parallel εἰς phrases give no signal for switching lexical senses between the two clauses."
      "philology.ruled_out.fs001.r2"
  , mkPhilRuledOut
      "R.PHIL.FS002.R1"
      "SRC.NT.CR.HEB.5.7-9"
      "Eternal redemption and eternal judgment require acts that are never complete"
      "Heb 9:12 presents redemption as obtained through one entry. This counterexample defeats a rule extending the duration of every action named by a noun."
      "philology.ruled_out.fs002.r1"
  , mkPhilRuledOut
      "R.PHIL.FS003.R1"
      "SRC.NT.MATT.25.41-46"
      "Every κόλασις is remedial pruning that heals its recipient"
      "The deserved execution in 2 Macc 4:38 uses the noun for a lethal sanction. Etymology cannot supply Matthew with a promised recovery."
      "philology.ruled_out.fs003.r1"
  , mkPhilRuledOut
      "R.PHIL.FS003.R2"
      "SRC.NT.MATT.25.41-46"
      "κόλασις can only mean retribution and excludes correction"
      "Aristotle explicitly considers the sufferer's interest, and Philo still specifies correction as a purpose in Jewish Greek."
      "philology.ruled_out.fs003.r2"
  , mkPhilRuledOut
      "R.PHIL.FS004.R1"
      "SRC.NT.MATT.10.28"
      "The warning exempts ψυχή from the divine ability named by ἀπολέσαι"
      "The one infinitive takes the coordinated objects ψυχήν and σῶμα. The stated power reaches both, whether destruction is understood as ruin or loss of life."
      "philology.ruled_out.fs004.r1"
  , mkPhilRuledOut
      "R.PHIL.FS004.R2"
      "SRC.OT.WP.ISA.66.22-24"
      "Isaiah's word for the objects on view literally denotes conscious, tormented souls"
      "The Hebrew construct names corpses. The possessive suffix on their worm identifies whose bodies are in view and assigns sensation to no one."
      "philology.ruled_out.fs004.r2"
  , mkPhilRuledOut
      "R.PHIL.FS005.R1"
      "SRC.NT.1COR.15.12-28"
      "The verb of subjection itself guarantees the willing conversion of every enemy"
      "Underfoot imagery applies even to death, an enemy to be abolished. Subordination expresses an order of authority. The disposition of a personal subject needs its own evidence."
      "philology.ruled_out.fs005.r1"
  , mkPhilRuledOut
      "R.PHIL.FS006.R1"
      "SRC.NT.REV.21.24-27"
      "Open gates give unqualified entry while defilement persists"
      "The emphatic exclusion in 21:27 is as explicit as the open gates in 21:25, and 22:15 still names those outside."
      "philology.ruled_out.fs006.r1"
  , mkPhilRuledOut
      "R.PHIL.FS007.R1"
      "SRC.NT.CR.HEB.9.27-28"
      "Once in Heb 9:27 grammatically limits the opportunities for hearing"
      "The infinitive governed here is ἀποθανεῖν, to die. The matching ἅπαξ in v. 28 qualifies Christ's offering."
      "philology.ruled_out.fs007.r1"
  , mkPhilRuledOut
      "R.PHIL.FS008.R1"
      "SRC.NT.1COR.3.11-15"
      "Every person whose work burns in 1 Cor 3:15 is consumed with it"
      "σωθήσεται is future passive singular. Its emphatically named subject survives the very case in which the work burns up."
      "philology.ruled_out.fs008.r1"
  , mkPhilRuledOut
      "R.PHIL.FS009.R1"
      "SRC.OT.TH.GEN.1.31"
      "Very good lexically requires an unchanging world free of all predation"
      "טוֹב evaluates what God surveys, and מְאֹד marks degree. Neither word specifies a diet, an immunity from injury, or a first death."
      "philology.ruled_out.fs009.r1"
  , mkPhilRuledOut
      "R.PHIL.FS010.R1"
      "SRC.OT.PS.104.24-30"
      "The psalm places the lion's hunting outside God's provision"
      "The two halves of v. 21 describe the same lions roaring for prey and seeking their food from God. The hymn includes both actions in its praise."
      "philology.ruled_out.fs010.r1"
  , mkPhilRuledOut
      "R.PHIL.FS011.R1"
      "SRC.NT.ROM.8.18-25"
      "The two verbs describe only sterile decay with no promised outcome"
      "συνωδίνει evokes labor pains. The future ἐλευθερωθήσεται explicitly directs hope toward liberation of creation itself."
      "philology.ruled_out.fs011.r1"
  , mkPhilRuledOut
      "R.PHIL.FS012.R1"
      "SRC.NT.SYN.LUKE.13.1-5"
      "These deaths prove greater guilt, or this blindness proves the sin of the man or his parents"
      "Luke rejects the comparative inference for both murder and a falling tower. John rejects the two explanations offered for this blindness, and Job exposes the friends' error."
      "philology.ruled_out.fs012.r1"

    /- Personhood, Law, and Historical Witness (PHIL.PLW.*) -/
  , mkPhilRuledOut
      "R.PHIL.PLW001.R1"
      "SRC.OT.GEN.1.26-28"
      "Only rulers, elites or one sex bear the divine image"
      "The plural אֹתָם includes male and female within the collective humanity created in the image. The ruling verb and the blessing address them together."
      "philology.ruled_out.plw001.r1"
  , mkPhilRuledOut
      "R.PHIL.PLW002.R1"
      "SRC.OT.GEN.2.7"
      "The result clause says that the human received an immortal soul"
      "The human is the subject of ‘became’, and לְ introduces the resulting state. Translating this as ‘received an immortal soul’ changes the predicate to receipt of an object and adds immortality."
      "philology.ruled_out.plw002.r1"
  , mkPhilRuledOut
      "R.PHIL.PLW004.R1"
      "SRC.OT.DEUT.24.16"
      "Collective or hereditary penal culpability justifying kin execution, blood-line scapegoating, or assigning another actor's guilt to an innocent bearer"
      "The chiastic Hophal ban לֹא־יוּמְתוּ ... עַל, distributive אִישׁ בְּחֶטְאוֹ, emphatic resumptive הִיא in Ezek 18:4,20, and forensic לֹא־יִשָּׂא בַּעֲוֹן explicitly rule out transferring judicial culpability to anyone other than the offending subject."
      "philology.ruled_out.plw004.r1"
  , mkPhilRuledOut
      "R.PHIL.PLW008.R1"
      "SRC.NT.CR.3JOHN.9-11"
      "The writer approves the described slander, obstruction and expulsion"
      "The writer calls the words malicious, promises to recall Diotrephes's deeds and warns the recipient in v. 11 against imitating evil. Approval reverses that evaluation."
      "philology.ruled_out.plw008.r1"
  , mkPhilRuledOut
      "R.PHIL.PLW009.R1"
      "SRC.NT.1COR.15.3-8"
      "The resurrection proclamation attested in Paul's letter first arose after 70 CE"
      "The letter already transmits the core in the mid-50s and presents the material as received before delivery to Corinth. A first invention after 70 CE is chronologically incompatible with that attestation."
      "philology.ruled_out.plw009.r1"
  , mkPhilRuledOut
      "R.PHIL.PLW009.R2"
      "SRC.NT.1COR.15.3-8"
      "Lexical overclaim asserting that the bare verb ophthe by itself proves tactile physical contact"
      "Ὤφθη with a dative identifies someone to whom an appearance occurred. A claim about physical contact draws on additional language, such as the invitation to touch in Luke 24:39."
      "philology.ruled_out.plw009.r2"
  , mkPhilRuledOut
      "R.PHIL.PLW010.R1"
      "SRC.NT.1COR.15.35-54"
      "The state called σῶμα here has no body of any kind"
      "Both the sown and the raised condition take σῶμα as their head noun. Literal bodilessness removes the referent that πνευματικόν qualifies. A body constituted of pneuma is a different proposal."
      "philology.ruled_out.plw010.r1"
  , mkPhilRuledOut
      "R.PHIL.PLW011.R1"
      "SRC.NT.LUKE.1.1-4"
      "The preface explicitly claims firsthand Galilean authorship of the whole account or guarantees independent Synoptic witnesses"
      "Παρέδοσαν ἡμῖν identifies a role in receiving tradition, and πολλοί acknowledges predecessors. The writer makes neither express claim. The preface leaves open personal observation of particular events and the source of any particular parallel."
      "philology.ruled_out.plw011.r1"
  , mkPhilRuledOut
      "R.PHIL.PLW011.R2"
      "SRC.NT.LUKE.1.1-4"
      "The preface professes indifference to the reliability of the account"
      "Ἀκριβῶς describes care and ἵνα ἐπιγνῷς … τὴν ἀσφάλειαν states a concern for reliability. That is the writer's stated purpose. Historical accuracy and the presence of elements of a particular genre require other evidence."
      "philology.ruled_out.plw011.r2"

    /- Soteriology, Grace, and Covenant (PHIL.SC.*) -/
  , mkPhilRuledOut
      "R.PHIL.SC001.R1"
      "SRC.OT.GEN.3.1-19"
      "Genesis 3:16 issues a moral imperative commanding husbands to dominate wives"
      "יִמְשָׁל־בָּךְ is a declarative Qal yiqtol announcing post-transgression relational aftermath alongside pain, thorns, and toil. Neither an imperative nor a prescriptive jussive appears, so reading an announced distortion as a normative duty reverses the oracle's mood and genre."
      "philology.ruled_out.sc001.r1"
  , mkPhilRuledOut
      "R.PHIL.SC001.R2"
      "SRC.OT.GEN.3.1-19"
      "Genesis 3:17-19 pronounces a direct divine curse (ʾārûr) upon the woman or the man as persons"
      "The passive participle of ארר predicates a curse only of the serpent (v. 14) and the ground (v. 17). בַּעֲבוּרֶךָ names the occasion for the ground's curse without applying ʾārûr to the human beings themselves."
      "philology.ruled_out.sc001.r2"
  , mkPhilRuledOut
      "R.PHIL.SC002.R1"
      "SRC.OT.TH.GEN.15.1-6"
      "Hebrew heʾĕmin and wayyaḥšəbehā describe a commercial wage earned by prior achievement"
      "Hiphil אָמַן with בְּ names relational reliance upon an unfulfilled divine promise when Abram lacks an heir, and חָשַׁב evaluates that trust as right standing rather than paying off a commercial obligation for prior labor."
      "philology.ruled_out.sc002.r1"
  , mkPhilRuledOut
      "R.PHIL.SC003.R1"
      "SRC.OT.TH.EXOD.34.6-7"
      "Exodus 34:7 authorizes human courts to impose vicarious judicial liability or execution on children for ancestral crimes"
      "The subject of פֹּקֵד is YHWH. Deuteronomy 24:16 expressly forbids putting children to death for their parents. Unconditional divine intergenerational imputation is a separate, linguistically constrained reading."
      "philology.ruled_out.sc003.r1"
  , mkPhilRuledOut
      "R.PHIL.SC003.R2"
      "SRC.OT.TH.EXOD.34.6-7"
      "Exodus 34:6-7 presents divine mercy and generational judgment as symmetrical in scope"
      "The Hebrew syntax sharply opposes לָאֲלָפִים (‘to thousands’) for חֶסֶד against שִׁלֵּשִׁים וְרִבֵּעִים (‘third and fourth’) for visitation, foregrounding compassion, grace, patience, and forgiveness prior to any qualification."
      "philology.ruled_out.sc003.r2"
  , mkPhilRuledOut
      "R.PHIL.SC004.R1"
      "SRC.OT.ISA.53.3-12"
      "Isaiah 53:10-12 terminates in permanent defeat with no vindication or post-suffering life for the servant"
      "Both MT and 1QIsaᵃ explicitly declare that after his life is made an ʾāšām the servant will see offspring and prolong days (v. 10), see [light] and be satisfied (v. 11), and share a portion with the many (v. 12)."
      "philology.ruled_out.sc004.r1"
  , mkPhilRuledOut
      "R.PHIL.SC004.R2"
      "SRC.OT.ISA.53.3-12"
      "Hebrew ʾāšām (v. 10) and emphatic הוּא with sābal/nāśāʾ (vv. 11-12) express only private sympathy without representative burden-bearing"
      "אָשָׁם is the technical priestly reparation offering, and the repeated pronoun contrast between our offenses and emphatic הוּא carrying the iniquities of the many encodes genuine representative burden-bearing."
      "philology.ruled_out.sc004.r2"
  , mkPhilRuledOut
      "R.PHIL.SC005.R1"
      "SRC.NT.PAUL.ROM.3.21-26"
      "Romans 3:25 depicts an unwilling or hostile God appeased from outside by an independent third party"
      "In ὃν προέθετο ὁ θεὸς ἱλαστήριον, ὁ θεός is the explicit active subject of the aorist middle verb προέθετο. God himself initiates and sets Christ forward in grace (v. 24) and righteousness (v. 26)."
      "philology.ruled_out.sc005.r1"
  , mkPhilRuledOut
      "R.PHIL.SC005.R2"
      "SRC.NT.PAUL.ROM.3.21-26"
      "Romans 3:24 permits justification to be earned as compensation rather than received gratis"
      "The adverb δωρεάν (‘freely, without payment’) paired with instrumental dative τῇ αὐτοῦ χάριτι explicitly excludes commercial compensation."
      "philology.ruled_out.sc005.r2"
  , mkPhilRuledOut
      "R.PHIL.SC006.R1"
      "SRC.NT.ROM.5.18-19"
      "Greek ἐφ᾽ ᾧ in Romans 5:12 literally means local ‘in whom’ referring back to Adam"
      "ἐπί plus dative is not local ἐν, ἑνὸς ἀνθρώπου stands across two intervening clauses behind closer masculine nouns, and Paul's own parallel clauses in 2 Cor 5:4 and Phil 3:12, 4:10 establish ἐφ᾽ ᾧ as the neuter conjunction ‘because / inasmuch as’. The ‘in whom’ parse derived from Latin in quo."
      "philology.ruled_out.sc006.r1"
  , mkPhilRuledOut
      "R.PHIL.SC007.R1"
      "SRC.NT.PAUL.ROM.6.23"
      "Romans 6:23 presents eternal life as earned compensation (ὀψώνια) paid out for human service"
      "Paul intentionally breaks his own parallelism in the second clause, replacing ὀψώνια (‘wages’) with χάρισμα (‘free gift’), explicitly ruling out a wage economy for eternal life."
      "philology.ruled_out.sc007.r1"
  , mkPhilRuledOut
      "R.PHIL.SC007.R2"
      "SRC.NT.PAUL.ROM.6.23"
      "Romans 6:23 explicitly attaches the modifier αἰώνιος to θάνατος to assert endless conscious dying"
      "The transmitted Greek writes unmodified θάνατος in the first clause and restricts αἰώνιος exclusively to ζωή in the second. Asserting unending conscious death adds both a modifier and a persistence premise absent from the text."
      "philology.ruled_out.sc007.r2"
  , mkPhilRuledOut
      "R.PHIL.SC008.R1"
      "SRC.NT.PAUL.ROM.9.14-24"
      "Romans 9:22-23 uses parallel active divine verbs to state that God pre-prepared vessels of wrath just as he pre-prepared vessels of mercy"
      "Verse 22 employs the agentless perfect middle/passive participle κατηρτισμένα without προ- and assigns God the active verb ἤνεγκεν ἐν πολλῇ μακροθυμίᾳ (‘endured with much patience’), contrasting directly with the active προητοίμασεν reserved exclusively for σκεύη ἐλέους in v. 23."
      "philology.ruled_out.sc008.r1"
  , mkPhilRuledOut
      "R.PHIL.SC008.R2"
      "SRC.NT.PAUL.ROM.9.14-24"
      "Paul's potter analogy in Romans 9:21 abolishes meaningful human accountability or response"
      "Immediately in Rom 9:30-10:21 Paul charges Israel with refusal to submit and cites Isa 65:2 (God holding out his hands all day to a contrary people), and in Rom 11:23 explicitly conditions re-grafting on not persisting in unbelief."
      "philology.ruled_out.sc008.r2"
  , mkPhilRuledOut
      "R.PHIL.SC009.R1"
      "SRC.NT.PAUL.EPH.2.1-22"
      "Neuter τοῦτο in Ephesians 2:8 agrees grammatically in gender with feminine πίστις as its sole direct lexical antecedent"
      "τοῦτο is nominative neuter singular, whereas both χάρις and πίστις are feminine nouns. Greek grammatical concord bars treating πίστις alone as the gendered lexical antecedent; neuter τοῦτο instead resumes the whole preceding proposition of salvation by grace through faith."
      "philology.ruled_out.sc009.r1"
  , mkPhilRuledOut
      "R.PHIL.SC010.R1"
      "SRC.NT.1TIM.2.3-6"
      "1 Timothy 2:4-6 asserts as an already-completed indicative fact that every human is presently saved without coming to truth"
      "θέλει expresses divine desire governing prospective infinitives (σωθῆναι, ἐλθεῖν) within an exhortation to ongoing intercession and witness, not a completed past indicative asserting present universal reception."
      "philology.ruled_out.sc010.r1"
  , mkPhilRuledOut
      "R.PHIL.SC011.R1"
      "SRC.NT.CR.HEB.6.4-8"
      "Hebrews 6:4-6 and 10:26 pronounce irrevocable doom upon any believer who commits a single past sin or stumbles and repents"
      "Fronted ἑκουσίως with present participle ἁμαρτανόντων (10:26), defined in v. 29 as trampling the Son and profaning covenant blood, echoes Num 15:30's high-handed apostasy, and 6:6's present participles depict ongoing public repudiation rather than an isolated lapse."
      "philology.ruled_out.sc011.r1"
  , mkPhilRuledOut
      "R.PHIL.SC012.R1"
      "SRC.NT.CR.JAS.2.14-26"
      "James 2:14 denies that genuine living faith saves or demands Mosaic ἔργα νόμου to purchase covenant entry"
      "Anaphoric ἡ πίστις refers specifically to a bare verbal claim lacking works (λέγῃ τις ἔχειν … ἔργα δὲ μὴ ἔχῃ), and James never writes ἔργα νόμου, defining ἔργα concretely through mercy to needy siblings, Abraham's fidelity, and Rahab's hospitality."
      "philology.ruled_out.sc012.r1"
  , mkPhilRuledOut
      "R.PHIL.SC012.R2"
      "SRC.NT.CR.JAS.2.14-26"
      "James 2:14-26 allows bare verbal assent without embodied mercy to suffice for salvation"
      "The μή-question in v. 14 expects a flat denial, v. 17 pronounces workless faith νεκρά … καθ᾽ ἑαυτήν, v. 19 likens bare creedal assent to shuddering demons, and v. 24 explicitly rejects ἐκ πίστεως μόνον."
      "philology.ruled_out.sc012.r2"
  , mkPhilRuledOut
      "R.PHIL.SC013.R1"
      "SRC.NT.JA.JOHN.6.51-58"
      "Greek τρώγων in John 6:54-58 lexically forces literal cannibalistic ingestion or overrides v. 63 on Spirit and flesh"
      "In Hellenistic Greek τρώγω serves as an ordinary present-stem verb for eating (John 13:18; Matt 24:38), and John 6:63 explicitly excludes a flesh-only literalism (τὸ πνεῦμά ἐστιν τὸ ζῳοποιοῦν, ἡ σὰρξ οὐκ ὠφελεῖ οὐδέν)."
      "philology.ruled_out.sc013.r1"
  , mkPhilRuledOut
      "R.PHIL.SC013.R2"
      "SRC.NT.JOHN.6.37-44"
      "The verb ἕλκω in John 6:44 lexically requires coercive dragging against human understanding rather than illuminating instruction"
      "John 6:45 immediately explains the Father's drawing through Isa 54:13 as being ‘taught by God’ and ‘hearing and learning from the Father’, echoing relational drawing in LXX Jer 38:3."
      "philology.ruled_out.sc013.r2"
  , mkPhilRuledOut
      "R.PHIL.SC014.R1"
      "SRC.NT.CR.1JOHN.4.7-21"
      "Greek ὁ θεὸς ἀγάπη ἐστίν in 1 John 4:8, 16 is grammatically convertible to ‘love is God’, reducing God to an impersonal quality"
      "Articular ὁ θεός is the definite subject and anarthrous ἀγάπη is a qualitative, non-convertible predicate nominative. Verses 9-10 immediately attribute personal agency to ὁ θεός (‘he loved us and sent his Son’)."
      "philology.ruled_out.sc014.r1"
  , mkPhilRuledOut
      "R.PHIL.SC015.R1"
      "SRC.NT.ROM.11.25-36"
      "Romans 11:25-29 teaches that God has permanently revoked his covenant promises to ethnic Israel and replaced Israel with Gentiles"
      "Verse 25 restricts Israel's hardening to ἀπὸ μέρους (‘in part’) and ἄχρι οὗ (‘until’), v. 28 calls them beloved on account of the patriarchs, and fronted ἀμεταμέλητα in v. 29 explicitly declares God's gifts and calling irrevocable."
      "philology.ruled_out.sc015.r1"
  , mkPhilRuledOut
      "R.PHIL.SC015.R2"
      "SRC.NT.ROM.11.25-36"
      "Greek καὶ οὕτως in Romans 11:26 is a purely chronological adverb meaning ‘and only afterwards’ (τότε)"
      "οὕτως is a modal adverb of manner (‘in this way, thus’), tying Israel's restoration to the reciprocal Gentile-and-Israel mercy sequence of vv. 11-25 even while the preceding ἄχρι οὗ clause supplies temporal progression."
      "philology.ruled_out.sc015.r2"

    /- Ecclesiology, Creation, and Ethics (PHIL.ECE.*) -/
  , mkPhilRuledOut
      "R.PHIL.ECE001.R1"
      "SRC.OT.TH.GEN.2.15-25"
      "The noun עֵזֶר lexically denotes a lower-ranking or inherently inferior assistant"
      "Biblical Hebrew predominantly applies עֵזֶר to YHWH as saving ally and to military allies, never as a lexical rank marker of inferiority; כְּנֶגְדּוֹ explicitly denotes a matching counterpart."
      "philology.ruled_out.ece001.r1"
  , mkPhilRuledOut
      "R.PHIL.ECE001.R2"
      "SRC.OT.TH.GEN.2.15-25"
      "Genesis 2:15 grants unrestricted extractive domination over the garden"
      "לְעָבְדָהּ וּלְשָׁמְרָהּ pairs tilling/serving with guarding/preserving; ignoring protective keeping contradicts the second coordinated infinitive."
      "philology.ruled_out.ece001.r2"
  , mkPhilRuledOut
      "R.PHIL.ECE002.R1"
      "SRC.OT.TH.LEV.25.8-55"
      "Leviticus 25:23 permits permanent household dispossession and perpetual alienation of ancestral holdings"
      "The Niphal ban לֹא תִמָּכֵר לִצְמִתֻת and the ground כִּי־לִי הָאָרֶץ explicitly forbid permanent alienation of rural Israelite family holdings and restrict prices to remaining harvest years (25:15-16)."
      "philology.ruled_out.ece002.r1"
  , mkPhilRuledOut
      "R.PHIL.ECE002.R2"
      "SRC.OT.TH.LEV.25.8-55"
      "Leviticus 25:8-55 statutorily abolishes chattel slavery for all peoples without ethnic distinction"
      "Verses 39-43 prohibit chattel servitude for impoverished Israelite kin while 25:44-46 expressly authorizes permanent, inheritable ownership of non-Israelite slaves; universal abolition relies on ethical grounds beyond this statutory partition."
      "philology.ruled_out.ece002.r2"
  , mkPhilRuledOut
      "R.PHIL.ECE003.R1"
      "SRC.OT.TH.DEUT.30.11-20"
      "Deuteronomy 30:11-14 teaches that moral command is secret, esoteric, or beyond ordinary human grasp"
      "The double negation לֹא־נִפְלֵאת ... וְלֹא רְחֹקָה and the affirmative קָרוֹב ... בְּפִיךָ וּבִלְבָבְךָ לַעֲשֹׂתוֹ explicitly assert intelligible and practical accessibility."
      "philology.ruled_out.ece003.r1"
  , mkPhilRuledOut
      "R.PHIL.ECE003.R2"
      "SRC.OT.TH.DEUT.30.11-20"
      "Deuteronomy 30:19 depicts mechanical agency-bypassing compulsion rather than deliberate response"
      "The directive וּבָחַרְתָּ בַּחַיִּים framed by explicit witnesses and stated consequences addresses reasoned deliberation rather than externally imposed bypass."
      "philology.ruled_out.ece003.r2"
  , mkPhilRuledOut
      "R.PHIL.ECE004.R1"
      "SRC.OT.PS.82.1-8"
      "Psalm 82 endorses deference to corrupt rulers on the strength of their exalted titles"
      "The prosecutorial question עַד־מָתַי, the four rescue imperatives in vv. 3-4, and the verdict in vv. 6-7 strip officeholders of standing precisely for partiality toward the wicked and neglect of the vulnerable."
      "philology.ruled_out.ece004.r1"
  , mkPhilRuledOut
      "R.PHIL.ECE004.R2"
      "SRC.OT.PS.82.1-8"
      "Psalm 82 affirms metaphysical polytheism of co-equal sovereign deities"
      "One presiding God unilaterally convenes the court, condemns the accused אֱלֹהִים to mortal death (v. 7), and claims universal inheritance over all nations (v. 8, תִנְחַל בְּכָל־הַגּוֹיִם)."
      "philology.ruled_out.ece004.r2"
  , mkPhilRuledOut
      "R.PHIL.ECE005.R1"
      "SRC.OT.WP.PS.110.1-4"
      "MT Psalm 110:1 vocalizes the second title as the exclusively divine title אֲדֹנָי"
      "Codex Leningradensis explicitly vocalizes v. 1 with chireq as לַאדֹנִי ('to my lord'), contrasting directly with divine אֲדֹנָי in v. 5; attributing אֲדֹנָי to MT v. 1 misstates the pointed Hebrew text."
      "philology.ruled_out.ece005.r1"
  , mkPhilRuledOut
      "R.PHIL.ECE005.R2"
      "SRC.OT.WP.PS.110.1-4"
      "The Masoretic pointing la-adoni is a late anti-Christian alteration of an original divine adonai"
      "Pre-Christian LXX Ps 109:1 already translates with the possessive τῷ κυρίῳ μου ('to my lord'), independently confirming suffixal אֲדֹנִי centuries before Masoretic vocalization and matching standard Hebrew court address."
      "philology.ruled_out.ece005.r2"
  , mkPhilRuledOut
      "R.PHIL.ECE006.R1"
      "SRC.OT.WP.ISA.9.6-7"
      "The Masoretic title אֵל גִּבּוֹר is a post-Christian Hebrew interpolation"
      "1QIsaᵃ (late second century BCE) preserves אל גבור verbatim inside the full four-title sequence, refuting any hypothesis of post-Christian insertion."
      "philology.ruled_out.ece006.r1"
  , mkPhilRuledOut
      "R.PHIL.ECE006.R2"
      "SRC.OT.WP.ISA.9.6-7"
      "The title אֲבִיעַד grammatically collapses the promised child into God the Father (modalism)"
      "Construct אֲבִי in Hebrew royal/honorific idiom (cf. Isa 22:21) denotes enduring protective patronage ('father/guardian forever'), not an identity equation between Trinitarian hypostases."
      "philology.ruled_out.ece006.r2"
  , mkPhilRuledOut
      "R.PHIL.ECE007.R1"
      "SRC.OT.WP.JOB.19.25-27"
      "The preposition מִן in מִבְּשָׂרִי grammatically forces only one sense and excludes the other"
      "Hebrew מִן genuinely supports both vantage-point ('from/in my flesh') and privative ('apart from my flesh', as elsewhere in Job 11:15; 21:9); morphology alone cannot rule out either construal."
      "philology.ruled_out.ece007.r1"
  , mkPhilRuledOut
      "R.PHIL.ECE007.R2"
      "SRC.OT.WP.JOB.19.25-27"
      "Job 19:27 is satisfied if a posthumous replacement or later descendants receive vindication in Job's place"
      "The emphatic pronoun אֲנִי, reflexive לִּי, explicit וְעֵינַי רָאוּ, and negation וְלֹא־זָר ('and not a stranger/another') demand numerical identity of the vindicated sufferer himself."
      "philology.ruled_out.ece007.r2"
  , mkPhilRuledOut
      "R.PHIL.ECE008.R1"
      "SRC.OT.WP.LAM.3.21-33"
      "Lamentations 3:33 and Hosea 11:9 portray God as delighting in affliction or acting with human-like vindictive fury"
      "לֹא עִנָּה מִלִּבּוֹ explicitly denies willing delight in human suffering, and כִּי אֵל אָנֹכִי וְלֹא־אִישׁ explicitly defines divine holiness as rejecting mortal destructive vengefulness."
      "philology.ruled_out.ece008.r1"
  , mkPhilRuledOut
      "R.PHIL.ECE008.R2"
      "SRC.OT.WP.HOS.11.8-9"
      "Hosea 11:8-9 depicts moral capriciousness that cancels covenant accountability"
      "Divine restraint is grounded in God's stable identity as אֵל ... קָדוֹשׁ rather than arbitrary whim, and the chapter retains real moral accountability for Israel's rebellion (11:5-7)."
      "philology.ruled_out.ece008.r2"
  , mkPhilRuledOut
      "R.PHIL.ECE009.R1"
      "SRC.NT.MATT.5.3-48"
      "Matthew 5:39 commands passive moral complicity with abuse or forbids protecting endangered third parties"
      "All four concrete illustrations in 5:39b-42 address personal slights, lawsuits, or demands directed at the disciple himself, and ἀγαπᾶτε plus Lukan οἰκτίρμονες demands active love rather than abandoning vulnerable neighbors to harm."
      "philology.ruled_out.ece009.r1"
  , mkPhilRuledOut
      "R.PHIL.ECE009.R2"
      "SRC.NT.MATT.5.3-48"
      "Matthew 5:48's τέλειοι denotes detached moralistic sinlessness unrelated to inclusive mercy"
      "Inferential οὖν binds τέλειοι directly to the Father's indiscriminate sun and rain in 5:44-47, and the parallel in Luke 6:36 explicitly renders the exact same maxim with οἰκτίρμονες ('merciful')."
      "philology.ruled_out.ece009.r2"
  , mkPhilRuledOut
      "R.PHIL.ECE010.R1"
      "SRC.NT.SYN.MATT.16.13-20"
      "The shift from Πέτρος to πέτρᾳ lexically proves Jesus mocked Peter as a tiny pebble contrasted with a boulder"
      "Greek masculine inflection is grammatically required for a male proper name, and the underlying Aramaic כֵּיפָא (preserved in John 1:42, Paul, and Syriac) uses the exact same noun in both clauses."
      "philology.ruled_out.ece010.r1"
  , mkPhilRuledOut
      "R.PHIL.ECE010.R2"
      "SRC.NT.SYN.MATT.16.13-20"
      "πύλαι ᾅδου denotes an offensive demonic army assaulting a fortress rather than death's confining realm"
      "Across LXX Isa 38:10, Job 38:17, Ps 107:18, and Wis 16:13, πύλαι ᾅδου uniformly names the locked domain and power of death/Sheol; gates confine rather than march on offense."
      "philology.ruled_out.ece010.r2"
  , mkPhilRuledOut
      "R.PHIL.ECE011.R1"
      "SRC.NT.SYN.LUKE.23.34-43"
      "Luke 23:34a is unanimously attested across all earliest Greek manuscripts without textual doubt"
      "P75, B, D*, W, Θ, and syˢ all omit 23:34a, which is why NA28 prints the saying in double square brackets despite early attestation in א*, A, C, and second-century Fathers."
      "philology.ruled_out.ece011.r1"
  , mkPhilRuledOut
      "R.PHIL.ECE011.R2"
      "SRC.NT.SYN.LUKE.23.34-43"
      "Unpunctuated Greek scriptio continua in Luke 23:43 grammatically forbids attaching σήμερον to ἔσῃ"
      "Connecting σήμερον to μετ᾽ ἐμοῦ ἔσῃ is the most natural Koine parse, matching all other Gospel ἀμήν λέγω formulas and Luke's thematic present-realization σήμερον."
      "philology.ruled_out.ece011.r2"
  , mkPhilRuledOut
      "R.PHIL.ECE012.R1"
      "SRC.NT.ROM.13.1-7"
      "Romans 13:1-7 grants rulers unconditional divine authorization to coerce conscience or persecute good conduct"
      "Rom 13:3-5 defines civic authority teleologically as θεοῦ διάκονος ... εἰς τὸ ἀγαθόν answering to συνείδησιν, ruling out unlimited license to invert good and evil or demand idolatrous worship (barred by Acts 5:29 and Rev 13)."
      "philology.ruled_out.ece012.r1"
  , mkPhilRuledOut
      "R.PHIL.ECE012.R2"
      "SRC.NT.CR.REV.13.1-18"
      "Revelation 13:18's number 666 is unanimously transmitted without any ancient variant linked to imperial naming"
      "P115 and Codex Ephraemi (C) attest the ancient variant 616 (noted by Irenaeus), matching the Hebrew gematria shift between Neron Kaisar (666) and Nero Caesar (616)."
      "philology.ruled_out.ece012.r2"
  , mkPhilRuledOut
      "R.PHIL.ECE013.R1"
      "SRC.NT.EPH.5.21-6.9"
      "Ephesians 5:22 contains an independent imperative verb in the earliest manuscripts (P46, B) detached from v. 21"
      "Both P46 and B (followed by NA28, Clement, and Jerome) omit any verb in 5:22, binding the clause syntactically to mutual ὑποτασσόμενοι ἀλλήλοις in 5:21; explicit imperatives in א, A, and D are secondary scribal smoothings."
      "philology.ruled_out.ece013.r1"
  , mkPhilRuledOut
      "R.PHIL.ECE013.R2"
      "SRC.NT.EPH.5.21-6.9"
      "Ephesians 5:21-6:9 authorizes husbands, fathers, or masters to use threats or coercive control to enforce submission"
      "Husbands are commanded Christ-like self-giving (5:25), fathers are barred from provoking children (μὴ παροργίζετε, 6:4), and masters are explicitly ordered to abandon threats (ἀνιέντες τὴν ἀπειλήν, 6:9) under an impartial Lord."
      "philology.ruled_out.ece013.r2"
  , mkPhilRuledOut
      "R.PHIL.ECE014.R1"
      "SRC.NT.CR.1PET.5.1-4"
      "1 Peter 5:2-3 authorizes autocratic, coercive, or profit-driven control by elders over congregations"
      "All three unanimous antitheses (μὴ ἀναγκαστῶς, μηδὲ αἰσχροκερδῶς, μηδ᾽ ὡς κατακυριεύοντες τῶν κλήρων), the collegial self-title ὁ συμπρεσβύτερος, and Mark 10:42 directly forbid domineering or exploitative rule."
      "philology.ruled_out.ece014.r1"
  , mkPhilRuledOut
      "R.PHIL.ECE014.R2"
      "SRC.NT.1COR.5.1-13"
      "1 Corinthians 5:1-13 permits institutional coverup or tolerating unrepentant grave abuse inside the church"
      "Paul explicitly indicts complacency (πεφυσιωμένοι, οὐ καλὸν τὸ καύχημα ὑμῶν), warns that unchecked abuse leavens the whole body, and commands decisive cleansing and removal (ἐκκαθάρατε, ἐξάρατε)."
      "philology.ruled_out.ece014.r2"
  , mkPhilRuledOut
      "R.PHIL.ECE015.R1"
      "SRC.NT.PAUL.2TIM.3.14-17"
      "2 Timothy 3:16's θεόπνευστος dictates a mechanical verbal-dictation theory or makes every statute a timeless civil blueprint"
      "θεόπνευστος predicates divine origination/breathing without specifying a dictation mechanism, and vv. 16-17 state formative equipment for good works without flattening distinct covenantal jurisdictions or literary genres."
      "philology.ruled_out.ece015.r1"
  , mkPhilRuledOut
      "R.PHIL.ECE015.R2"
      "SRC.NT.CR.2PET.1.3-8"
      "2 Peter 1:4's θείας κοινωνοὶ φύσεως teaches pantheistic absorption dissolving personal creaturely identity"
      "κοινωνοί lexically denotes partners/sharers who remain distinct subjects, syntactically linked to escaping mortal/moral φθορά and practicing cumulative personal virtues in vv. 5-8 (ἐπιχορηγήσατε)."
      "philology.ruled_out.ece015.r2"

    /- Hard Texts, Qumran, and Epigraphy (PHIL.HTQ.*) -/
  , mkPhilRuledOut
      "R.PHIL.HTQ001.R1"
      "SRC.HISC.4QDEUTJ.32.8"
      "4QDeut^q (4Q44) is the Qumran manuscript that attests 'sons of God' in Deuteronomy 32:8"
      "4QDeut^q (4Q44) preserves only Deuteronomy 32:37-43 and does not contain verse 8; Deuteronomy 32:8's בני אלוהים is attested by 4QDeut^j (4Q37) alongside Old Greek papyrus Rahlfs 848."
      "philology.ruled_out.htq001.r1"
  , mkPhilRuledOut
      "R.PHIL.HTQ001.R2"
      "SRC.HISC.4QDEUTQ.32.43"
      "The heavenly-worship colon of LXX Deuteronomy 32:43 cited in Hebrews 1:6 was a Christian Greek invention with no Hebrew basis"
      "Pre-Christian Qumran Hebrew manuscript 4QDeut^q (4Q44, frag. 5 ii line 7) explicitly preserves והשתחוו לו כל אלהים ('and bow down to him, all divine beings'), providing a pre-Christian Hebrew Vorlage behind LXX 32:43 and Hebrews 1:6."
      "philology.ruled_out.htq001.r2"
  , mkPhilRuledOut
      "R.PHIL.HTQ002.R1"
      "SRC.CC.DEUT.23.15-16"
      "Deuteronomy 23:15-16 mandates returning runaway slaves to their masters or permits exploiting them once sheltered"
      "Directly contradicts both apodictic imperatives לֹא־תַסְגִּיר ('you shall not hand over') and לֹא תוֹנֶנּוּ ('you shall not oppress him') as well as the affirmative grant of self-chosen town residence (בַּמָּקוֹם אֲשֶׁר־יִבְחַר)."
      "philology.ruled_out.htq002.r1"
  , mkPhilRuledOut
      "R.PHIL.HTQ002.R2"
      "SRC.CC.DEUT.23.15-16"
      "Deuteronomy 23:15-16 merely reproduces standard Ancient Near Eastern fugitive-slave legislation such as Hammurabi §§15-20"
      "Hammurabi §§15-20 impose capital punishment for harboring escaped slaves and reward extradition; Deuteronomy 23:15-16 reverses that Ancient Near Eastern property regime diametrically."
      "philology.ruled_out.htq002.r2"
  , mkPhilRuledOut
      "R.PHIL.HTQ003.R1"
      "SRC.CC.1TIM.1.8-11"
      "1 Timothy 1:10's ἀνδραποδισταῖς permits chattel slave-trading as morally compatible with the gospel"
      "ἀνδραποδισταῖς explicitly names enslavers and human traffickers in the Decalogue vice catalogue and is expressly declared contrary (ἀντίκειται) to sound teaching and the gospel of the blessed God."
      "philology.ruled_out.htq003.r1"
  , mkPhilRuledOut
      "R.PHIL.HTQ003.R2"
      "SRC.NT.PAUL.PHLM.8-21"
      "Philemon 14-17 endorses coercive ownership and directs Philemon to reassert punitive mastery over Onesimus"
      "Paul explicitly rejects compulsion (μὴ ὡς κατὰ ἀνάγκην ἀλλὰ κατὰ ἑκούσιον) and urges Philemon to welcome Onesimus οὐκέτι ὡς δοῦλον ἀλλ᾽ ὑπὲρ δοῦλον, ἀδελφὸν ἀγαπητόν and ὡς ἐμέ."
      "philology.ruled_out.htq003.r2"
  , mkPhilRuledOut
      "R.PHIL.HTQ004.R1"
      "SRC.CC.DEUT.7.1-6"
      "Deuteronomy 7:1-6 issues an ongoing, timeless authorization for religious warfare or ethnic cleansing against modern peoples"
      "Verse 1 expressly delimits the addressee and scope to Israel's one-time entry against seven named Canaanite polities; extracting a perpetual or trans-historical mandate violates the explicit textual boundary."
      "philology.ruled_out.htq004.r1"
  , mkPhilRuledOut
      "R.PHIL.HTQ004.R2"
      "SRC.CC.DEUT.7.1-6"
      "Hebrew הַחֲרֵם תַּחֲרִים lexically means mere polite social distancing with no connotation of destruction or sacred ban"
      "Biblical Hebrew Hiphil חָרַם paired with לֹא תְחָנֵּם, LXX ἀφανισμῷ ἀφανιεῖς, and Moabite hḥrmth (KAI 181) carry unmistakable lethal/irrevocable ban force; any hyperbolic or rhetorical reading must argue from genre and vv. 3-5,22 rather than erasing the lexeme."
      "philology.ruled_out.htq004.r2"
  , mkPhilRuledOut
      "R.PHIL.HTQ005.R1"
      "SRC.OT.TH.DEUT.17.14-20"
      "Deuteronomy 17:14-20 and 1 Samuel 8:6-18 establish unconstrained divine-right absolutism placing the king above written law"
      "Deuteronomy 17:16-20 imposes triple לֹא־יַרְבֶּה־לּוֹ caps, mandates daily adherence to an externally custodied Torah copy, and forbids elevating the monarch above his kin, while 1 Samuel 8:9-18 explicitly warns against royal extraction."
      "philology.ruled_out.htq005.r1"
  , mkPhilRuledOut
      "R.PHIL.HTQ005.R2"
      "SRC.OT.TH.1SAM.8.6-18"
      "In 1 Samuel 8:9-11, מִשְׁפַּט הַמֶּלֶךְ confers divine moral approval for the king to confiscate fields and enslave citizens"
      "Verse 9 commands Samuel הָעֵד תָּעִיד בָּהֶם ('solemnly warn them') and v. 18 predicts bitter cries of distress because of the chosen king; מִשְׁפַּט here denotes predictable autocratic custom, not normative sanction."
      "philology.ruled_out.htq005.r2"
  , mkPhilRuledOut
      "R.PHIL.HTQ006.R1"
      "SRC.OT.TH.2SAM.12.1-14"
      "2 Samuel 12:9 absolves King David of Uriah's death because Ammonite soldiers physically delivered the fatal blow"
      "Nathan indicts David with direct Hiphil 2ms causation (אֵת אוּרִיָּה הַחִתִּי הִכִּיתָ בַחֶרֶב) and explicitly names killing him 'by the sword of the Ammonites' as David's own guilty act, rejecting proxy-delegation evasion."
      "philology.ruled_out.htq006.r1"
  , mkPhilRuledOut
      "R.PHIL.HTQ006.R2"
      "SRC.CC.2KGS.22.8-13"
      "2 Kings 22:8-13 portrays King Josiah concealing the temple scroll or unilaterally suppressing prophetic verification"
      "Josiah responds to public reading of סֵפֶר הַתּוֹרָה by tearing his royal robes (v. 11) and commanding plural delegation לְכוּ דִרְשׁוּ אֶת־יְהוָה, executed via the independent prophetess Huldah (vv. 14-20)."
      "philology.ruled_out.htq006.r2"
  , mkPhilRuledOut
      "R.PHIL.HTQ007.R1"
      "SRC.OT.TH.EXOD.21.22-25"
      "Exodus 21:23-25 authorizes escalating private blood-vengeance rather than a judicial proportionality ceiling"
      "The equivalence preposition תַּחַת inside the court-adjudicated מִשְׁפָּטִים code caps redress strictly at parity, outlawing disproportionate vendetta and status-graded retaliation."
      "philology.ruled_out.htq007.r1"
  , mkPhilRuledOut
      "R.PHIL.HTQ007.R2"
      "SRC.HISC.KETEF.HINNOM"
      "No pre-exilic Hebrew inscription preserves wording matching the Priestly Blessing before the Babylonian exile"
      "Ketef Hinnom silver plaques KH1 and KH2, dated palaeographically and archaeologically to ca. 600 BCE, directly preserve YHWH and verbatim clauses of Numbers 6:24-26 in pre-exilic Paleo-Hebrew."
      "philology.ruled_out.htq007.r2"
  , mkPhilRuledOut
      "R.PHIL.HTQ007.R3"
      "SRC.HISC.KETEF.HINNOM"
      "Ketef Hinnom silver plaques KH1 and KH2 preserve a complete verbatim manuscript of the entire Book of Numbers"
      "KH1 and KH2 are tiny rolled protective plaques preserving condensed liturgical blessing clauses (and an echo of Deuteronomy 7:9 in KH1), not a full Pentateuchal book scroll."
      "philology.ruled_out.htq007.r3"
  , mkPhilRuledOut
      "R.PHIL.HTQ008.R1"
      "SRC.CC.JOEL.2.28-32"
      "Joel 2:28-29 confines prophetic Spirit endowment to free elite males while excluding daughters and enslaved persons"
      "The Hebrew text explicitly coordinates וּבְנוֹתֵיכֶם ('and your daughters') with בְּנֵיכֶם under וְנִבְּאוּ and adds emphatic וְגַם extending the Spirit directly to הָעֲבָדִים and הַשְּׁפָחוֹת."
      "philology.ruled_out.htq008.r1"
  , mkPhilRuledOut
      "R.PHIL.HTQ008.R2"
      "SRC.NT.ACTS.2.22-36"
      "Acts 2:32 omits God as the raising agent or lacks a named collective witness assertion"
      "Transitive aorist ἀνέστησεν takes nominative ὁ θεός as subject and τοῦτον τὸν Ἰησοῦν as direct object, immediately followed by emphatic plural predicate πάντες ἡμεῖς ἐσμεν μάρτυρες."
      "philology.ruled_out.htq008.r2"
  , mkPhilRuledOut
      "R.PHIL.HTQ009.R1"
      "SRC.CC.ECCL.9.11-12"
      "Ecclesiastes 9:11-12 teaches mechanical prosperity retribution guaranteeing wealth and bread to the wise and righteous"
      "Qoheleth explicitly negates five merit-outcome pairings with fivefold לֹא and states that unpredictable timing and chance (עֵת וָפֶגַע) overtake all alike under the sun."
      "philology.ruled_out.htq009.r1"
  , mkPhilRuledOut
      "R.PHIL.HTQ009.R2"
      "SRC.CC.PS.73.1-17"
      "Psalm 73:1-17 denies that wrongdoers visibly flourish or forbids honest lament over empirical injustice"
      "Asaph canonically voices שְׁלוֹם רְשָׁעִים אֶרְאֶה and אַךְ־רִיק זִכִּיתִי לְבָבִי inside Israel's liturgical psalter without retracting the observable fact of wicked prosperity."
      "philology.ruled_out.htq009.r2"
  , mkPhilRuledOut
      "R.PHIL.HTQ010.R1"
      "SRC.NT.JA.ACTS.5.29"
      "Acts 5:29 enjoins unconditional obedience to human authorities even when rulers forbid truthful testimony or command disobedience to God"
      "Comparative πειθαρχεῖν δεῖ θεῷ μᾶλλον ἢ ἀνθρώποις states the exact reverse: divine duty overrides human decrees whenever rulers contradict moral or truthful obligation."
      "philology.ruled_out.htq010.r1"
  , mkPhilRuledOut
      "R.PHIL.HTQ010.R2"
      "SRC.HISC.GALLIO.DELPHI"
      "The Gallio Delphi Inscription explicitly names the apostle Paul and records his Corinthian judicial hearing"
      "FD III 4, 286 is Claudius's imperial letter regarding Delphic depopulation naming Lucius Junius Gallio as proconsul during Claudius's 26th acclamation in 52 CE; it anchors Pauline chronology externally without naming Paul."
      "philology.ruled_out.htq010.r2"
  , mkPhilRuledOut
      "R.PHIL.HTQ011.R1"
      "SRC.NT.PAUL.1COR.14.26-40"
      "Extant Greek manuscripts either omit 1 Corinthians 14:34-35 completely or place them uniformly with zero displacement variation"
      "Both extremes contradict the manuscript record: every extant Greek manuscript includes vv. 34-35, yet the entire Western tradition (D, F, G, Old Latin, 88*) transposes them after v. 40 against P46, א, A, and B after v. 33."
      "philology.ruled_out.htq011.r1"
  , mkPhilRuledOut
      "R.PHIL.HTQ011.R2"
      "SRC.NT.PAUL.1COR.11.17-34"
      "Earliest manuscripts of 1 Corinthians 11:29 (P46, א*, A, B) add the genitive τοῦ κυρίου to sever 'the body' from socio-economic solidarity"
      "P46, א*, A, B, and C* end v. 29 at unqualified τὸ σῶμα (τοῦ κυρίου is a secondary scribal expansion), preserving direct syntactic linkage to καταισχύνετε τοὺς μὴ ἔχοντας (v. 22) and ἀλλήλους ἐκδέχεσθε (v. 33)."
      "philology.ruled_out.htq011.r2"
  , mkPhilRuledOut
      "R.PHIL.HTQ012.R1"
      "SRC.CC.2JOHN.7-11"
      "2 John 7-11 licenses status-seeking local leaders to slander and expel faithful church members"
      "2 John 7-11 strictly scopes refusal of missionary hosting to itinerant teachers denying Jesus Christ coming ἐν σαρκί, while its companion epistle 3 John 9-11 expressly condemns Diotrephes' φιλοπρωτεύων slander, obstruction, and expulsion as evil."
      "philology.ruled_out.htq012.r1"
  , mkPhilRuledOut
      "R.PHIL.HTQ012.R2"
      "SRC.HISC.MELITO.PERIPASCHA"
      "Liturgical identification of the crucified Christ with the Creator of heaven and earth originated only at the fourth-century Council of Nicaea"
      "Melito of Sardis's Peri Pascha §§96 and 104 (ca. 160-170 CE, preserved in Greek papyri P.Bodmer XIII and P.Chester Beatty XII) explicitly predicates creating heaven and earth of the crucified Lord over 150 years before Nicaea."
      "philology.ruled_out.htq012.r2"
  , mkPhilRuledOut
      "R.PHIL.HTQ016.R1"
      "SRC.SE1.EXOD.6.2-8"
      "El Shaddai was coined only after the Babylonian exile with no pre-exilic West Semitic background"
      "The Iron Age II Deir 'Alla plaster text (ca. 825-800 BCE) already uses plural šdyn of a divine assembly. This supplies a pre-exilic cognate for שַׁדַּי in אֵל שַׁדַּי. The inscription attests the plural and leaves the date of the full Hebrew title open."
      "philology.ruled_out.htq016.r1"
  , mkPhilRuledOut
      "R.PHIL.HTQ016.R2"
      "SRC.HISC.SOLEB.SHASU.YHW"
      "The Soleb ring documents an Israelite monarchy in Canaan around 1400 BCE"
      "The topographical ring t3 š3św yhw3 names a land of the nomadic Shasu. Its text contains neither the name Israel nor a king or kingdom. A proposed link between yhw3 and YHWH supplies no such political identification."
      "philology.ruled_out.htq016.r2"
  , mkPhilRuledOut
      "R.PHIL.HTQ017.R1"
      "SRC.OT.TH.EXOD.20.1-17"
      "The Decalogue opens with a bare legal threat divorced from prior deliverance"
      "Exodus 20:2 opens with the indicative declaration אָנֹכִי יְהוָה אֱלֹהֶיךָ אֲשֶׁר הוֹצֵאתִיךָ מֵאֶרֶץ מִצְרַיִם. The first-person verb recalls a completed liberation before the prohibition in v. 3."
      "philology.ruled_out.htq017.r1"
  , mkPhilRuledOut
      "R.PHIL.HTQ018.R1"
      "SRC.NT.PAUL.GAL.1.18-24"
      "Galatians places Paul's first Jerusalem visit with Cephas and James after the fall of Jerusalem in 70 CE"
      "Paul writes in the 50s CE on the usual dating of Galatians. He looks back on a fifteen-day stay with Cephas in Jerusalem μετὰ ἔτη τρία, three years after his conversion, and says that he saw James there (1:18-19). The visit already lay in the past when he wrote."
      "philology.ruled_out.htq018.r1"
  , mkPhilRuledOut
      "R.PHIL.HTQ019.R1"
      "SRC.HIS.JOSEPHUS.ANT.20.200"
      "Josephus gives Jesus the same Christian confessional acclaim in Antiquities 20.200 as in the interpolated praise of 18.63-64"
      "In Antiquities 20.200 the participial phrase τοῦ λεγομένου Χριστοῦ, 'who was called Christ', identifies Jesus so the reader can place his brother James. Josephus attributes a designation in the course of naming the defendant."
      "philology.ruled_out.htq019.r1"
  , mkPhilRuledOut
      "R.PHIL.HTQ020.R1"
      "SRC.HISC.ATHANASIUS.FESTAL39"
      "Athanasius's Festal Letter 39 reproduces the modern 66-book Protestant canon in both Testaments"
      "In 367 CE Athanasius lists the same 27 New Testament books. His Old Testament groups Baruch and the Letter of Jeremiah with Jeremiah. Esther occurs outside that list among the books appointed for instruction."
      "philology.ruled_out.htq020.r1"
  , mkPhilRuledOut
      "R.PHIL.CG036.R1"
      "SRC.SE1.GEN.1.11-14"
      "Genesis 1:11-12 narrates God creating plants solely by direct instantaneous placement with no commanded agency for the earth"
      "Genesis 1:11 addresses the earth directly as subject of the Hiphil jussive תַּדְשֵׁא הָאָרֶץ ('let the earth bring forth vegetation'), and v. 12 explicitly narrates the earth carrying out that command (וַתּוֹצֵא הָאָרֶץ)."
      "philology.ruled_out.cg036.r1"
  , mkPhilRuledOut
      "R.PHIL.CG037.R1"
      "SRC.SE4.EZEK.46.14"
      "Unattested defective חֻקֹּת עוֹלָם or Pentateuchal cultic חֻקַּת עוֹלָם is the Hebrew Bible's generic formula for physical laws of nature"
      "WLC never attests defective חֻקֹּת עוֹלָם; the 32 Pentateuchal occurrences (22 feminine singular חֻקַּת עוֹלָם and 10 masculine singular חָק־עוֹלָם) and Ezekiel 46:14's sole plural חֻקּוֹת עוֹלָם denote ritual statutes, while cosmic order uses חֻקּוֹת שָׁמַיִם וָאָרֶץ (Jer 33:25), חֻקּוֹת שָׁמָיִם (Job 38:33), חֻקֹּת יָרֵחַ וְכוֹכָבִים (Jer 31:35), and shoreline חָק־עוֹלָם (Jer 5:22)."
      "philology.ruled_out.cg037.r1"
  , mkPhilRuledOut
      "R.PHIL.CG038.R1"
      "SRC.NT.HEB.11.1-3"
      "The Greek words μὴ ἐκ φαινομένων in Hebrews 11:3 lexically equate 'unseen' with strict philosophical nonexistence by grammar alone"
      "Both syntactically permissible construals of εἰς τὸ μὴ ἐκ φαινομένων τὸ βλεπόμενον γεγονέναι ('not from things that appear' or 'from things unseen', Vulgate ex invisibilibus) speak of visibility rather than using ἐξ οὐκ ὄντων; explicit creation from nothing draws on wider canonical and patristic statements such as Athanasius De Incarnatione §3 and Irenaeus Against Heresies II.10.2."
      "philology.ruled_out.cg038.r1"
  , mkPhilRuledOut
      "R.PHIL.CG039.R1"
      "SRC.HISC.ATHANASIUS.DEINC17"
      "Athanasius in De Incarnatione §17 teaches that the Word is not outside creation or is spatially identical with the cosmos"
      "De Incarnatione §17.1 explicitly states ἐκτὸς μέν ἐστι τοῦ παντὸς κατ’ οὐσίαν, ἐν πᾶσι δέ ἐστι ταῖς ἑαυτοῦ δυνάμεσι ('outside the whole in respect of essence, and in all things by his own powers'), pairing essential transcendence with universal sustaining activity."
      "philology.ruled_out.cg039.r1"
  , mkPhilRuledOut
      "R.PHIL.PLW028.R1"
      "SRC.OT.GEN.1.26-28"
      "The commission itself requires exhausting the creatures under human rule"
      "רדה assigns authority without prescribing depletion. Genesis 2:15 gives the cultivator an express charge of custody."
      "philology.ruled_out.plw028.r1"
  , mkPhilRuledOut
      "R.PHIL.PLW029.R1"
      "SRC.NT.ROM.2.14-16"
      "Conscience is a self-sufficient oracle incapable of error"
      "The judge is distinguished from the co-witness. Weakness and searing are predicated of conscience elsewhere."
      "philology.ruled_out.plw029.r1"
  , mkPhilRuledOut
      "R.PHIL.PLW029.R2"
      "SRC.NT.ROM.2.14-16"
      "Everyone outside possession of the Sinai law lacks all moral awareness"
      "The Gentiles described lack the law yet exhibit its work, and their conscience bears witness."
      "philology.ruled_out.plw029.r2"
  , mkPhilRuledOut
      "R.PHIL.ECE034.R1"
      "SRC.NT.CR.HEB.12.1-11"
      "Filial discipline makes suffering for its own sake the Father's aim"
      "Hebrews specifies benefit, sharing holiness, and peaceful fruit as ends in vv. 10-11."
      "philology.ruled_out.ece034.r1"
  , mkPhilRuledOut
      "R.PHIL.ECE034.R2"
      "SRC.OT.WP.PROV.22.6"
      "The proverb guarantees the later conduct of every individual pupil"
      "The imperative and conventional maxim describe training and its characteristic course. There is no oath, universal quantifier, or promise to each teacher."
      "philology.ruled_out.ece034.r2"
  , mkPhilRuledOut
      "R.PHIL.ECE035.R1"
      "SRC.NT.PAUL.COL.3.1-17"
      "The texts describe an already finished static perfection that excludes ongoing renewal"
      "The participle and the progression from glory to glory both present change within the life of those already addressed."
      "philology.ruled_out.ece035.r1"
  , mkPhilRuledOut
      "R.PHIL.ECE035.R2"
      "SRC.HIS.ATHANASIUS.DEINC"
      "Deification makes the created recipient identical in essence with the uncreated giver"
      "The giver and the recipients have different grammatical roles. Gregory explicitly locates their difference in created and uncreated being."
      "philology.ruled_out.ece035.r2"
  , mkPhilRuledOut
      "R.PHIL.SC032.R1"
      "SRC.SE8.2COR.7.8-11"
      "Moral conviction necessarily means crushing judicial condemnation"
      "The grief described produces repentance leading to salvation. Romans 8:1 declares freedom from κατάκριμα for those in Christ."
      "philology.ruled_out.sc032.r1"
  , mkPhilRuledOut
      "R.PHIL.SC032.R2"
      "SRC.NT.1JOHN.4.1-6"
      "Subjective prophetic confidence authenticates its own claim to speak by the Spirit"
      "The prohibition on believing every spirit and the imperative to test both presuppose that a confident speaker can be mistaken."
      "philology.ruled_out.sc032.r2"
  ]

set_option maxRecDepth 32768 in
/-- All 130 `R.PHIL.*` reading IDs are distinct within the list. -/
theorem philologyRuledOutReadings_ids_nodup :
    listNoDups (philologyRuledOutReadings.map ReadingOption.readingId) = true := by
  decide +kernel

/-- Exact count of newly registered philologically ruled-out reading targets. -/
theorem philologyRuledOutReadings_len :
    philologyRuledOutReadings.length = 130 := by
  decide +kernel

/-- Every reading in `philologyRuledOutReadings` carries the `R.PHIL.` bucket-25 prefix. -/
theorem philologyRuledOutReadings_prefix_ok :
    philologyRuledOutReadings.all (fun r => r.readingId.startsWith "R.PHIL.") = true := by
  decide +kernel

end DDF.Sources
