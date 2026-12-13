import DDF.Sources.Schema

/-!
# Empirical calibration for the five hinges

H1 concerns personal fidelity and an impersonal ordering of outcomes. The
wording and textual transmission measures constrain how many distinct reports
of an undertaking can be counted. Restorative conferences supply an observable
analogue for an undertaking addressed to an injured person. H2 concerns redress
for that person, H3 the creator and the commissioned agent, H4 persistent
refusal and change, and H5 animal suffering before humans and hiddenness.

The first three records reproduce the output of
`python tools/ingest_empirical_hinge_corpora.py --check`. Each raw overlap
retains its intersection count and reference inventory size. The historical
matrix counts explicit editorial decisions over named passages. The remaining
records use the reporting precision of their publications. Each reading states
the additional inference needed to apply its source to a hinge.
-/

namespace DDF.Sources

private def exactBound (key : String) (value : Rat) (unit : String) :
    String × RationalInterval :=
  (key, { lower := value, point := some value, upper := value, unit := unit })

private def reportedInterval (key : String) (lower point upper : Rat) (unit : String) :
    String × RationalInterval :=
  (key, { lower := lower, point := some point, upper := upper, unit := unit })

/-!
Each feature is counted once per row. Title includes an expressly divine name,
Son of God or an elohim designation. Prior heavenly existence includes an agent
already active in heaven before a narrated encounter or intervention. This
broad definition permits both primordial Wisdom and the translated Enoch.
Throne includes delegated judgment. Obeisance includes a commanded or accepted
bow in the selected passages, including the stars in Moses' dream. Strict cult
requires a comparable sustained corporate practice. The sensitivity
reading allows visionary or angelic collective homage. Text transfer records
explicit application of an exclusive biblical divine-name or divine-court text
(such as Psalm 82 in 11Q13) to the mediator in the selected passages. Dependence
records agency, creation, appointment or a rule bounded by the Most High.

The witnesses differ in date and genre. The speaker of the hymn, the referent
of 4Q246 and the dating of the Adam traditions are disputed. The Metatron row
samples later reception. A missing feature means the selected passages give
this coding no positive instance. Counts describe this selection.
-/
private inductive MediatorFeature where
  | title | prior | instrument | soleCreator | throne | obeisance | cult | broad
  | textTransfer | dependent
  deriving BEq

private def mediatorRows : List (String × List MediatorFeature) :=
  [ ("Wisdom (Prov 8:22-31, Wis 7:22-27, 9:1-2, 9:9)", [.prior, .instrument, .dependent])
  , ("Philo's Logos (Conf. 146, Somn. 1.229-230, Cher. 125-127)",
      [.title, .prior, .instrument, .dependent])
  , ("Son of Man (1 En. 37-71, especially 48:2-6, 62:2-9)",
      [.prior, .throne, .obeisance, .broad, .dependent])
  , ("Melchizedek (11Q13 II 9-14, Ps 82 applied to the heavenly judge)",
      [.title, .prior, .throne, .textTransfer, .dependent])
  , ("Yahoel (Apoc. Abr. 10-11, the divine Name authorizes the guide)",
      [.title, .prior, .dependent])
  , ("Exalted Moses (Ezekiel the Tragedian, Exagoge 68-89)",
      [.throne, .obeisance, .broad, .dependent])
  , ("Son of God (4Q246 I 9 to II 9, title and limits of rule)", [.title, .dependent])
  , ("Self-Glorification speaker (4Q491c fr. 1, lines 5-11)", [.throne, .dependent])
  , ("Archangel Michael (Dan 10:13, 10:21, 12:1)", [.prior, .dependent])
  , ("Archangel Raphael (Tob 12:12-22)", [.prior, .dependent])
  , ("Exalted Adam (Latin Life of Adam and Eve 12-16)", [.obeisance, .broad, .dependent])
  , ("Metatron (3 En. 4:1-3, 12:5, 16:1-5)", [.title, .prior, .throne, .dependent]) ]

private def mediatorTally (feature : MediatorFeature) : Nat :=
  (mediatorRows.filter (fun row => row.2.contains feature)).length

private theorem mediatorCodingCounts :
    ([.title, .prior, .instrument, .soleCreator, .throne, .obeisance, .cult, .broad,
      .textTransfer, .dependent] : List MediatorFeature).map mediatorTally =
      [5, 8, 2, 0, 5, 3, 0, 3, 1, 12] := by
  decide

/-- Six practice categories in Hurtado's devotional-pattern comparison. -/
private def devotionalFeatures : List String :=
  ["hymns", "prayer", "ritual use of the name", "common meal", "confession", "prophecy"]

/-- Six selected passages in the refusal tradition discussed by Stuckenbruck,
pp. 75-103 and 245-257. Two works each supply two passages. -/
private def refusalTexts : List String :=
  ["Tob 12:16-22", "Apoc. Zeph. 6:11-15", "Asc. Isa. 7:21", "Asc. Isa. 8:4-5",
   "Rev 19:10", "Rev 22:8-9"]

/-- Corpus measurements, historical coding and published empirical estimates. -/
def empiricalHingeCalibrationSources : List SourceRecord :=
  [ { id := "SRC.EMPH.SBLGNT.INTRA_STREAM_OVERLAP"
      title := "Shared Greek wording within NT streams"
      payload := .empirical
        { citation := "J. K. Tauber, ed. (2017), MorphGNT: SBLGNT Edition, v6.12, lemma and morphology annotations (CC BY-SA 3.0)."
          identifier := "DOI:10.5281/zenodo.376200"
          studyDesign := "Within each book, form sets of contiguous lemma strings of lengths three, four and five. Form bigrams after removing the ingestion script's fixed stoplist. Share is the intersection divided by the smaller set. Repeated occurrences count once."
          sampleOrScope := "Eight designated pairs in the 27-book cache. Mk is Mark, Mt Matthew, Lk Luke, Jn John, Ro Romans, Ga Galatians, 1Co First Corinthians and Php Philippians. Windows may cross verse boundaries. Agreement with a shorter inventory measures containment."
          quantitativeBounds :=
            [ exactBound "nt_books" (27 / 1) "MorphGNT books"
            , exactBound "nt_tokens" (137554 / 1) "MorphGNT word rows"
            , exactBound "nt_intra_mk_mt_content_2gram" (1542 / 4789) "shared types / smaller type inventory"
            , exactBound "nt_intra_mk_mt_lemma_3gram" (2553 / 9433) "shared types / smaller type inventory"
            , exactBound "nt_intra_mk_mt_4gram" (1725 / 10720) "shared types / smaller type inventory"
            , exactBound "nt_intra_mk_mt_5gram" (1190 / 11114) "shared types / smaller type inventory"
            , exactBound "nt_intra_mk_lk_content_2gram" (1030 / 4789) "shared types / smaller type inventory"
            , exactBound "nt_intra_mk_lk_lemma_3gram" (1859 / 9433) "shared types / smaller type inventory"
            , exactBound "nt_intra_mk_lk_4gram" (1070 / 10720) "shared types / smaller type inventory"
            , exactBound "nt_intra_mk_lk_5gram" (670 / 11114) "shared types / smaller type inventory"
            , exactBound "nt_intra_mt_lk_content_2gram" (1521 / 7396) "shared types / smaller type inventory"
            , exactBound "nt_intra_mt_lk_lemma_3gram" (2659 / 14633) "shared types / smaller type inventory"
            , exactBound "nt_intra_mt_lk_4gram" (1652 / 16857) "shared types / smaller type inventory"
            , exactBound "nt_intra_mt_lk_5gram" (1126 / 17572) "shared types / smaller type inventory"
            , exactBound "nt_intra_jn_1jn_content_2gram" (147 / 686) "shared types / smaller type inventory"
            , exactBound "nt_intra_jn_1jn_lemma_3gram" (364 / 1703) "shared types / smaller type inventory"
            , exactBound "nt_intra_jn_1jn_4gram" (108 / 1988) "shared types / smaller type inventory"
            , exactBound "nt_intra_jn_1jn_5gram" (31 / 2087) "shared types / smaller type inventory"
            , exactBound "nt_intra_eph_col_content_2gram" (98 / 707) "shared types / smaller type inventory"
            , exactBound "nt_intra_eph_col_lemma_3gram" (212 / 1505) "shared types / smaller type inventory"
            , exactBound "nt_intra_eph_col_4gram" (103 / 1563) "shared types / smaller type inventory"
            , exactBound "nt_intra_eph_col_5gram" (62 / 1573) "shared types / smaller type inventory"
            , exactBound "nt_intra_ro_ga_content_2gram" (116 / 1057) "shared types / smaller type inventory"
            , exactBound "nt_intra_ro_ga_lemma_3gram" (185 / 2139) "shared types / smaller type inventory"
            , exactBound "nt_intra_ro_ga_4gram" (56 / 2213) "shared types / smaller type inventory"
            , exactBound "nt_intra_ro_ga_5gram" (26 / 2221) "shared types / smaller type inventory"
            , exactBound "nt_intra_ro_1co_content_2gram" (171 / 3025) "shared types / smaller type inventory"
            , exactBound "nt_intra_ro_1co_lemma_3gram" (284 / 6254) "shared types / smaller type inventory"
            , exactBound "nt_intra_ro_1co_4gram" (64 / 6638) "shared types / smaller type inventory"
            , exactBound "nt_intra_ro_1co_5gram" (21 / 6733) "shared types / smaller type inventory"
            , exactBound "nt_intra_php_col_content_2gram" (26 / 707) "shared types / smaller type inventory"
            , exactBound "nt_intra_php_col_lemma_3gram" (51 / 1505) "shared types / smaller type inventory"
            , exactBound "nt_intra_php_col_4gram" (11 / 1563) "shared types / smaller type inventory"
            , exactBound "nt_intra_php_col_5gram" (4 / 1573) "shared types / smaller type inventory" ] } }

  , { id := "SRC.EMPH.SBLGNT.CROSS_STREAM_OVERLAP"
      title := "NT stream overlap against a four-book Jewish Greek control"
      payload := .empirical
        { citation := "Tauber (2017), MorphGNT v6.12. CenterBLC, Text-Fabric Rahlfs 1935, based on CATSS and Eliran Wong, CC BY-NC 4.0."
          identifier := "DOI:10.5281/zenodo.376200 and DOI:10.5281/zenodo.5807147"
          studyDesign := "Pool book inventories by union within each stratum. For each unordered NT pair subtract the average of the two streams' overlaps with the pooled Greek control. Preserve negative differences. Give each of the ten pairs equal weight in the means."
          sampleOrScope := "Synoptic includes Acts with Luke. Johannine includes the Gospel and three letters. Pauline includes the thirteen attributed letters. Hebrews and the remaining catholic letters form one group. Revelation stands alone. Wis, Sir, TobBA and Jdt supply the control. Colossians versus Hebrews is a separate book-level comparison."
          quantitativeBounds :=
            [ exactBound "lxx_control_tokens" (40278 / 1) "word slots"
            , exactBound "nt_control_synoptic_4gram" (466 / 38985) "shared types / smaller type inventory"
            , exactBound "nt_control_synoptic_5gram" (68 / 39923) "shared types / smaller type inventory"
            , exactBound "nt_control_synoptic_content_2gram" (1048 / 19708) "shared types / smaller type inventory"
            , exactBound "nt_control_johannine_4gram" (116 / 16541) "shared types / smaller type inventory"
            , exactBound "nt_control_johannine_5gram" (11 / 17512) "shared types / smaller type inventory"
            , exactBound "nt_control_johannine_content_2gram" (366 / 5963) "shared types / smaller type inventory"
            , exactBound "nt_control_pauline_4gram" (146 / 30835) "shared types / smaller type inventory"
            , exactBound "nt_control_pauline_5gram" (10 / 31660) "shared types / smaller type inventory"
            , exactBound "nt_control_pauline_content_2gram" (621 / 13091) "shared types / smaller type inventory"
            , exactBound "nt_control_hebrews_catholic_4gram" (63 / 9713) "shared types / smaller type inventory"
            , exactBound "nt_control_hebrews_catholic_5gram" (4 / 9807) "shared types / smaller type inventory"
            , exactBound "nt_control_hebrews_catholic_content_2gram" (305 / 5019) "shared types / smaller type inventory"
            , exactBound "nt_control_revelation_4gram" (184 / 8636) "shared types / smaller type inventory"
            , exactBound "nt_control_revelation_5gram" (40 / 9256) "shared types / smaller type inventory"
            , exactBound "nt_control_revelation_content_2gram" (267 / 3778) "shared types / smaller type inventory"
            , exactBound "nt_cross_synoptic_johannine_4gram" (718 / 16541) "shared types / smaller type inventory"
            , exactBound "nt_cross_synoptic_johannine_4gram_excess" (21876047 / 644850885) "signed difference in overlap proportions"
            , exactBound "nt_cross_synoptic_johannine_5gram" (201 / 17512) "shared types / smaller type inventory"
            , exactBound "nt_cross_synoptic_johannine_5gram_excess" (14419077 / 1398263152) "signed difference in overlap proportions"
            , exactBound "nt_cross_synoptic_johannine_content_2gram" (1248 / 5963) "shared types / smaller type inventory"
            , exactBound "nt_cross_synoptic_pauline_4gram" (382 / 30835) "shared types / smaller type inventory"
            , exactBound "nt_cross_synoptic_pauline_4gram_excess" (972362 / 240420495) "signed difference in overlap proportions"
            , exactBound "nt_cross_synoptic_pauline_5gram" (76 / 31660) "shared types / smaller type inventory"
            , exactBound "nt_cross_synoptic_pauline_5gram_excess" (1758093 / 1263962180) "signed difference in overlap proportions"
            , exactBound "nt_cross_synoptic_pauline_content_2gram" (1126 / 13091) "shared types / smaller type inventory"
            , exactBound "nt_cross_synoptic_hebrews_catholic_4gram" (146 / 9713) "shared types / smaller type inventory"
            , exactBound "nt_cross_synoptic_hebrews_catholic_4gram_excess" (4401307 / 757322610) "signed difference in overlap proportions"
            , exactBound "nt_cross_synoptic_hebrews_catholic_5gram" (35 / 9807) "shared types / smaller type inventory"
            , exactBound "nt_cross_synoptic_hebrews_catholic_5gram_excess" (328007 / 130508287) "signed difference in overlap proportions"
            , exactBound "nt_cross_synoptic_hebrews_catholic_content_2gram" (498 / 5019) "shared types / smaller type inventory"
            , exactBound "nt_cross_synoptic_revelation_4gram" (310 / 8636) "shared types / smaller type inventory"
            , exactBound "nt_cross_synoptic_revelation_4gram_excess" (3243271 / 168337230) "signed difference in overlap proportions"
            , exactBound "nt_cross_synoptic_revelation_5gram" (68 / 9256) "shared types / smaller type inventory"
            , exactBound "nt_cross_synoptic_revelation_5gram_excess" (15400 / 3553147) "signed difference in overlap proportions"
            , exactBound "nt_cross_synoptic_revelation_content_2gram" (547 / 3778) "shared types / smaller type inventory"
            , exactBound "nt_cross_johannine_pauline_4gram" (157 / 16541) "shared types / smaller type inventory"
            , exactBound "nt_cross_johannine_pauline_4gram_excess" (263596 / 72863105) "signed difference in overlap proportions"
            , exactBound "nt_cross_johannine_pauline_5gram" (15 / 17512) "shared types / smaller type inventory"
            , exactBound "nt_cross_johannine_pauline_5gram_excess" (21321 / 55442992) "signed difference in overlap proportions"
            , exactBound "nt_cross_johannine_pauline_content_2gram" (549 / 5963) "shared types / smaller type inventory"
            , exactBound "nt_cross_johannine_hebrews_catholic_4gram" (44 / 9713) "shared types / smaller type inventory"
            , exactBound "nt_cross_johannine_hebrews_catholic_4gram_excess" (-713183 / 321325466) "signed difference in overlap proportions"
            , exactBound "nt_cross_johannine_hebrews_catholic_5gram" (1 / 9807) "shared types / smaller type inventory"
            , exactBound "nt_cross_johannine_hebrews_catholic_5gram_excess" (-12991 / 31225488) "signed difference in overlap proportions"
            , exactBound "nt_cross_johannine_hebrews_catholic_content_2gram" (233 / 5019) "shared types / smaller type inventory"
            , exactBound "nt_cross_johannine_revelation_4gram" (108 / 8636) "shared types / smaller type inventory"
            , exactBound "nt_cross_johannine_revelation_4gram_excess" (-3474 / 2100707) "signed difference in overlap proportions"
            , exactBound "nt_cross_johannine_revelation_5gram" (9 / 9256) "shared types / smaller type inventory"
            , exactBound "nt_cross_johannine_revelation_5gram_excess" (-5535 / 3683888) "signed difference in overlap proportions"
            , exactBound "nt_cross_johannine_revelation_content_2gram" (234 / 3778) "shared types / smaller type inventory"
            , exactBound "nt_cross_pauline_hebrews_catholic_4gram" (179 / 9713) "shared types / smaller type inventory"
            , exactBound "nt_cross_pauline_hebrews_catholic_4gram_excess" (7678227 / 599000710) "signed difference in overlap proportions"
            , exactBound "nt_cross_pauline_hebrews_catholic_5gram" (60 / 9807) "shared types / smaller type inventory"
            , exactBound "nt_cross_pauline_hebrews_catholic_5gram_excess" (357449 / 62097924) "signed difference in overlap proportions"
            , exactBound "nt_cross_pauline_hebrews_catholic_content_2gram" (441 / 5019) "shared types / smaller type inventory"
            , exactBound "nt_cross_pauline_revelation_4gram" (121 / 8636) "shared types / smaller type inventory"
            , exactBound "nt_cross_pauline_revelation_4gram_excess" (263787 / 266291060) "signed difference in overlap proportions"
            , exactBound "nt_cross_pauline_revelation_5gram" (21 / 9256) "shared types / smaller type inventory"
            , exactBound "nt_cross_pauline_revelation_5gram_excess" (-731 / 14652248) "signed difference in overlap proportions"
            , exactBound "nt_cross_pauline_revelation_content_2gram" (248 / 3778) "shared types / smaller type inventory"
            , exactBound "nt_cross_hebrews_catholic_revelation_4gram" (60 / 8636) "shared types / smaller type inventory"
            , exactBound "nt_cross_hebrews_catholic_revelation_4gram_excess" (-291425 / 41940734) "signed difference in overlap proportions"
            , exactBound "nt_cross_hebrews_catholic_revelation_5gram" (13 / 9256) "shared types / smaller type inventory"
            , exactBound "nt_cross_hebrews_catholic_revelation_5gram_excess" (-87161 / 90773592) "signed difference in overlap proportions"
            , exactBound "nt_cross_hebrews_catholic_revelation_content_2gram" (130 / 3778) "shared types / smaller type inventory"
            , exactBound "nt_cross_4gram_excess_mean" (195246974651116547 / 28031885440462457400) "signed difference in overlap proportions"
            , exactBound "nt_cross_5gram_excess_mean" (105111223935810847 / 48298764163098649200) "signed difference in overlap proportions"
            , exactBound "nt_cross_content_2gram_mean" (1373111472096251 / 14801876675100060) "mean of ten raw overlap proportions"
            , exactBound "nt_cross_4gram_min_john_heb" (44 / 9713) "shared types / smaller type inventory"
            , exactBound "nt_cross_4gram_max_syn_john" (718 / 16541) "shared types / smaller type inventory"
            , exactBound "nt_cross_col_heb_5gram" (0 / 1573) "shared types / smaller type inventory" ] } }

  , { id := "SRC.EMPH.LXX_MT.DIVINE_PREDICATES"
      title := "Greek and Hebrew distributions of divine predicates"
      payload := .empirical
        { citation := "CenterBLC, Rahlfs 1935 LXX (Text-Fabric), and Open Scriptures Hebrew Bible Project, MorphHB, WLC 4.20, OSIS lemma and morphology (CC BY 4.0)."
          identifier := "DOI:10.5281/zenodo.5807147 and https://github.com/openscriptures/morphhb"
          studyDesign := "Count each Greek focal token once. Search up to six word slots on either side within its book. Kyrios or theos qualifies once even if both occur. Invocation requires onoma and a divine lemma in the same window. Hebrew counts include all OSIS word elements, including recorded variants."
          sampleOrScope := "All Rahlfs book nodes, including parallel recensions. Greek lemmas cover service, bowing, calling, creation, throne and savior. Hebrew H1254a Qal and Niphal carry the creation count, Piel denotes cutting or clearing, and H1254b Hiphil denotes fattening. H3068 is YHWH, H430 Elohim, H4397 malak, H5647 abad and H7812 shachah."
          quantitativeBounds :=
            [ exactBound "lxx_books" (57 / 1) "TF book nodes"
            , exactBound "lxx_tokens" (623693 / 1) "TF word slots"
            , exactBound "lxx_latreuo" (109 / 1) "focal lemma tokens"
            , exactBound "lxx_latreuo_kyrios_theos" (87 / 1) "focal lemma tokens"
            , exactBound "lxx_latreuo_aggelos" (0 / 1) "focal lemma tokens"
            , exactBound "lxx_proskuneo" (227 / 1) "focal lemma tokens"
            , exactBound "lxx_proskuneo_aggelos" (5 / 1) "focal lemma tokens"
            , exactBound "lxx_epikaleo" (189 / 1) "focal lemma tokens"
            , exactBound "lxx_epikaleo_onoma_kyrios_theos" (44 / 1) "focal lemma tokens"
            , exactBound "lxx_ktizo" (68 / 1) "focal lemma tokens"
            , exactBound "lxx_thronos" (165 / 1) "focal lemma tokens"
            , exactBound "lxx_soter" (41 / 1) "focal lemma tokens"
            , exactBound "mt_books" (39 / 1) "OSIS books"
            , exactBound "mt_tokens" (306785 / 1) "OSIS word elements including variant readings"
            , exactBound "mt_h3068" (6521 / 1) "OSIS word elements"
            , exactBound "mt_h430" (2600 / 1) "OSIS word elements"
            , exactBound "mt_h4397" (213 / 1) "OSIS word elements"
            , exactBound "mt_h5647" (289 / 1) "OSIS word elements"
            , exactBound "mt_h7812" (175 / 1) "OSIS word elements"
            , exactBound "mt_h1254a_niphal" (10 / 1) "stem-coded word elements"
            , exactBound "mt_h1254a_piel" (5 / 1) "stem-coded word elements"
            , exactBound "mt_h1254a_qal" (38 / 1) "stem-coded word elements"
            , exactBound "mt_h1254b_hiphil" (1 / 1) "stem-coded word elements"
            , exactBound "mt_h1254_creation" (48 / 1) "Qal and Niphal word elements" ] } }

  , { id := "SRC.EMPH.SECOND_TEMPLE.MEDIATOR_MATRIX"
      title := "Jewish mediator traditions and later reception"
      payload := .empirical
        { citation := "Hurtado, One God, One Lord (1988) and Lord Jesus Christ (2003). Bauckham, The Worship of Jesus in Apocalyptic Christianity (1981), The Climax of Prophecy (1993), and Jesus and the God of Israel (2008). Stuckenbruck, Angel Veneration and Christology (1995). Segal, Two Powers in Heaven (1977). Boyarin, The Jewish Gospels (2012). Fletcher-Louis, Jesus Monotheism, vol. 1 (2015)."
          identifier := "Bauckham DOI:10.1017/S0028688500006718. Stuckenbruck, WUNT II/70, pp. 75-103, 245-257. Primary passages in each row."
          studyDesign := "Editorial coding of selected passages. The narrow comparison follows Hurtado, Bauckham and Stuckenbruck on cult and divine identity. The broad comparison draws on Segal and Boyarin on divine plurality and Fletcher-Louis on exalted humanity. Both are applied to the same rows. The tallies belong to this registry."
          sampleOrScope := "Selected witnesses: " ++ String.intercalate ", " (mediatorRows.map Prod.fst)
          quantitativeBounds :=
            [ exactBound "mediator_corpus_n" mediatorRows.length "selected traditions"
            , exactBound "f1_divine_title_count" (mediatorTally .title) "selected traditions"
            , exactBound "f2_preexistence_count" (mediatorTally .prior) "selected traditions"
            , exactBound "f3_instrumental_creation_count" (mediatorTally .instrument) "selected traditions"
            , exactBound "f4_sole_creator_count" (mediatorTally .soleCreator) "selected traditions"
            , exactBound "f5_throne_judge_count" (mediatorTally .throne) "selected traditions"
            , exactBound "f6_proskynesis_count" (mediatorTally .obeisance) "selected traditions"
            , exactBound "f7_corporate_cultic_latreia_hurtado_count" (mediatorTally .cult) "selected traditions"
            , exactBound "f7_maximal_veneration_segal_boyarin_sensitivity_count" (mediatorTally .broad) "selected traditions"
            , exactBound "f8_yhwh_text_transfer_count" (mediatorTally .textTransfer) "selected traditions"
            , exactBound "s1_subordination_conferred_count" (mediatorTally .dependent) "selected traditions"
            , exactBound "hurtado_devotional_features_count" devotionalFeatures.length "practice categories"
            , exactBound "stuckenbruck_refusal_core_texts_count" refusalTexts.length "selected refusal passages" ] } }

  , { id := "SRC.EMPH.CARLSTON_NORLIN.1971"
      title := "Matthew and Luke in the double tradition"
      payload := .empirical
        { citation := "C. E. Carlston and D. Norlin (1971), Once More: Statistics and Q, Harvard Theological Review 64(1), 59-78, table on p. 71."
          identifier := "DOI:10.1017/S0017816000018034"
          studyDesign := "Genre-stratified comparison of verbal agreement under the authors' word-matching rules. Their calculation pools the matched words on both sides of a parallel."
          sampleOrScope := "Double-tradition words attributed to Jesus. Matthew contributes 1538 agreements among 2212 words and Luke 1543 among 2096. The bound represents the reported percentage rounded to one decimal place. The denominator 200 expresses that percentage."
          quantitativeBounds :=
            [ exactBound "double_tradition_sayings_agreement" (143 / 200) "reported word agreement in sayings of Jesus" ] } }

  , { id := "SRC.EMPH.INTF.CBGM.ECM"
      title := "Coherence and editorial decisions in the Catholic Epistles and Acts"
      payload := .empirical
        { citation := "G. Mink, Contamination, Coherence, and Coincidence in Textual Transmission (2011), pp. 147, 157 n. 25. P. J. Gurry, JETS 59 (2016), p. 681. T. Wasserman and P. J. Gurry, A New Approach to Textual Criticism (2017). INTF, Editio Critica Maior III/1, pp. 28*-30*."
          identifier := "ISBN:9781628371994 and https://ntg.uni-muenster.de/"
          studyDesign := "Pre-genealogical coherence is the share of agreements among jointly extant variation units. The interval pairs the mean with the observed extremes. For Acts the editorial team counted open local decisions after each phase."
          sampleOrScope := "The Catholic Epistles summary covers consistently collated witnesses. The 01/03 comparison uses only units extant in both manuscripts. The Acts counts describe three successive passes over one edition."
          quantitativeBounds :=
            [ exactBound "catholic_variation_units" 3046 "variation units"
            , exactBound "catholic_witnesses" 123 "witnesses"
            , reportedInterval "catholic_pre_genealogical_coherence" (779 / 1000) (876 / 1000) (991 / 1000) "pairwise proportion, observed range and mean"
            , exactBound "vaticanus_sinaiticus_agreement" (2613 / 2999) "agreeing / jointly extant variation units"
            , exactBound "acts_variation_units" 7446 "variation units"
            , exactBound "acts_witnesses" 183 "witnesses"
            , exactBound "acts_phase_1_open" 423 "open variation units"
            , exactBound "acts_phase_2_open" 196 "open variation units"
            , exactBound "acts_phase_3_open" 155 "open variation units" ] } }

  , { id := "SRC.EMPH.GALATZER_LEVY.2018"
      title := "Trajectories after exposure to potentially traumatic events"
      payload := .empirical
        { citation := "I. R. Galatzer-Levy, S. H. Huang and G. A. Bonanno (2018), Trajectories of resilience and dysfunction following potential trauma, Clinical Psychology Review 63, 41-55, section 3.1."
          identifier := "DOI:10.1016/j.cpr.2018.05.008"
          studyDesign := "Review of trajectory studies with random-effects pooled estimates of prevalence and 95% confidence intervals."
          sampleOrScope := "A case is a distinct trajectory analysis. Different analyses identified different trajectory classes, so each pooled estimate has its own contributing cases."
          quantitativeBounds :=
            [ exactBound "studies" 54 "studies"
            , exactBound "cases" 67 "trajectory analyses"
            , reportedInterval "resilience" (616 / 1000) (657 / 1000) (698 / 1000) "pooled prevalence, 95% CI"
            , reportedInterval "recovery" (162 / 1000) (208 / 1000) (258 / 1000) "pooled prevalence, 95% CI"
            , reportedInterval "chronic" (86 / 1000) (106 / 1000) (127 / 1000) "pooled prevalence, 95% CI"
            , reportedInterval "delayed" (53 / 1000) (89 / 1000) (133 / 1000) "pooled prevalence, 95% CI" ] } }

  , { id := "SRC.EMPH.STRANG.2013"
      title := "Restorative conferencing and the cost of repeat crime"
      payload := .empirical
        { citation := "H. Strang, L. W. Sherman, E. Mayo-Wilson, D. Woods and B. Ariel (2013), Restorative Justice Conferencing Using Face-to-Face Meetings of Offenders and Victims, Campbell Systematic Reviews 9(1), 1-59, table 2 and economic evaluation."
          identifier := "DOI:10.4073/csr.2013.12"
          studyDesign := "Systematic review of randomized comparisons of an offer of face-to-face conferencing and usual justice. The UK economic evaluation compares the estimated cost of crimes prevented with delivery costs."
          sampleOrScope := "Offender sample across ten trials. The benefit-to-cost range applies to the seven UK experiments. The midpoint is the arithmetic center calculated here."
          quantitativeBounds :=
            [ exactBound "rcts" 10 "randomized trials"
            , exactBound "offenders" 1880 "offenders"
            , reportedInterval "uk_benefit_to_cost" (37 / 10) (59 / 10) (81 / 10) "benefit / delivery cost, range with calculated midpoint" ] } }

  , { id := "SRC.EMPH.WADE.2014"
      title := "Psychotherapy directed toward forgiveness of a specific injury"
      payload := .empirical
        { citation := "N. G. Wade, W. T. Hoyt, J. E. M. Kidwell and E. L. Worthington Jr. (2014), Efficacy of psychotherapeutic interventions to promote forgiveness, Journal of Consulting and Clinical Psychology 82(1), 154-170."
          identifier := "DOI:10.1037/a0035268"
          studyDesign := "Random-effects meta-analysis of explicit forgiveness interventions, with no-treatment and alternative-treatment comparisons. The effects are standardized changes in forgiveness."
          sampleOrScope := "Reports contribute effect sizes and participants at posttreatment and follow-up. A person's reported forgiveness of a particular offense is the outcome."
          quantitativeBounds :=
            [ exactBound "reports" 54 "research reports"
            , exactBound "posttreatment_k" 53 "effect sizes"
            , exactBound "posttreatment_n" 2323 "participants"
            , exactBound "followup_k" 41 "effect sizes"
            , exactBound "followup_n" 1716 "participants"
            , reportedInterval "no_treatment_effect" (43 / 100) (56 / 100) (68 / 100) "standardized effect, 95% CI"
            , reportedInterval "alternative_treatment_effect" (21 / 100) (45 / 100) (69 / 100) "standardized effect, 95% CI" ] } }

  , { id := "SRC.EMPH.SAMPSON_LAUB.2003"
      title := "Offending trajectories over the life course"
      payload := .empirical
        { citation := "R. J. Sampson and J. H. Laub (2003), Life-course desisters? Trajectories of crime among delinquent boys followed to age 70, Criminology 41(3), 555-592, figure 11."
          identifier := "DOI:10.1111/j.1745-9125.2003.tb00997.x"
          studyDesign := "Longitudinal follow-up of the Glueck cohort with group-based models of recorded offending. Figure 11 reports six estimated trajectory shares for total crime."
          sampleOrScope := "Five hundred men from a historical cohort of adjudicated boys. Modeled age range 7 to 70 years. Labels describe arrest-rate curves over the observed life course."
          quantitativeBounds :=
            [ exactBound "cohort_n" 500 "men"
            , exactBound "trajectories_n" 6 "fitted groups"
            , exactBound "moderate_rate_desister" (261 / 1000) "estimated group share"
            , exactBound "low_rate_chronic_i" (244 / 1000) "estimated group share"
            , exactBound "classic_desister" (199 / 1000) "estimated group share"
            , exactBound "moderate_rate_chronic" (184 / 1000) "estimated group share"
            , exactBound "low_rate_chronic_ii" (80 / 1000) "estimated group share"
            , exactBound "high_rate_chronic" (32 / 1000) "estimated group share" ] } }

  , { id := "SRC.EMPH.LALLY.2010"
      title := "Time to automaticity in everyday routines"
      payload := .empirical
        { citation := "P. Lally, C. H. M. van Jaarsveld, H. W. W. Potts and J. Wardle (2010), How are habits formed? Modelling habit formation in the real world, European Journal of Social Psychology 40(6), 998-1009, table 2."
          identifier := "DOI:10.1002/ejsp.674"
          studyDesign := "Volunteers repeated a chosen eating, drinking or activity behavior in a consistent daily context. An asymptotic curve was fitted to self-reported automaticity."
          sampleOrScope := "Of 96 volunteers, 39 provided curves classified as a good fit. The timing interval gives the minimum, median and maximum estimated days for those 39. Some times extend beyond the 84-day observation period."
          quantitativeBounds :=
            [ exactBound "automaticity_threshold" (95 / 100) "fraction of individual fitted asymptote"
            , reportedInterval "time_to_threshold_days" 18 66 254 "modeled days, observed range of estimates and median" ] } }

  , { id := "SRC.EMPH.HUNTLEY_KOWALEWSKI.2007"
      title := "Predation traces and marine diversity through geologic time"
      payload := .empirical
        { citation := "J. W. Huntley and M. Kowalewski (2007), Strong coupling of predation intensity and diversity in the Phanerozoic fossil record, PNAS 104(38), 15006-15010, results and figures 1-2."
          identifier := "DOI:10.1073/pnas.0704960104"
          studyDesign := "Literature compilation of species-level drill-hole and repair-scar frequencies. Filtered bulk samples form a time series compared with marine diversity, both in levels and after first differencing."
          sampleOrScope := "Sample frequencies span the Ediacaran through Holocene. The Silurian peak is reported as nearly forty percent. The two peak markers retain the rounded precision of the prose."
          quantitativeBounds :=
            [ exactBound "filtered_species_estimates" 904 "species-level estimates"
            , exactBound "trace_occurrences" 2292 "compiled occurrences"
            , exactBound "publications" 196 "publications"
            , exactBound "ediacaran_max" (22 / 100) "reported peak sample proportion"
            , exactBound "paleozoic_silurian_max" (40 / 100) "approximate Silurian peak proportion"
            , exactBound "diversity_correlation_raw" (93 / 100) "correlation coefficient"
            , exactBound "diversity_correlation_first_differenced" (74 / 100) "correlation coefficient" ] } }

  , { id := "SRC.EMPH.BAR_ON.2018"
      title := "Carbon biomass in animals and the biosphere"
      payload := .empirical
        { citation := "Y. M. Bar-On, R. Phillips and R. Milo (2018), The biomass distribution on Earth, PNAS 115(25), 6506-6511, table 1 and figure 1B."
          identifier := "DOI:10.1073/pnas.1711842115"
          studyDesign := "Global inventory assembled from abundance, biovolume and carbon conversions. The animal shares are arithmetic ratios of rounded mass estimates."
          sampleOrScope := "Contemporary standing stocks. A gigaton of carbon measures carbon mass across organisms with different body sizes, lifespans and sensory capacities."
          quantitativeBounds :=
            [ exactBound "biosphere_gt_c" 550 "estimated Gt C"
            , exactBound "animals_gt_c" 2 "estimated Gt C"
            , exactBound "arthropods_gt_c" 1 "estimated Gt C"
            , exactBound "arthropod_share_of_animals" (50 / 100) "share of rounded animal carbon mass"
            , exactBound "fish_gt_c" (7 / 10) "estimated Gt C"
            , exactBound "fish_share_of_animals" (35 / 100) "share of rounded animal carbon mass" ] } } ]

/-- Both interpretations of each record are contestable transfers to a hinge. -/
def empiricalHingeCalibrationReadings : List ReadingOption :=
  [ { readingId := "R.EMPH.SBLGNT.INTRA_STREAM_OVERLAP.COMPARABLE_WORDING"
      sourceId := "SRC.EMPH.SBLGNT.INTRA_STREAM_OVERLAP"
      label := "H1: Mark and Matthew provide a measured case of shared wording"
      originalBasis := "A substantial four-gram intersection survives even when each phrase counts only once. That gives a textual comparison for discounting reports of the same promise that repeat a common source."
      formalParameterTag := "h1.witness_weight.allow_dependence"
      isContested := true }

  , { readingId := "R.EMPH.SBLGNT.INTRA_STREAM_OVERLAP.DIRECTION_OPEN"
      sourceId := "SRC.EMPH.SBLGNT.INTRA_STREAM_OVERLAP"
      label := "H1: Shared words leave the path of transmission open"
      originalBasis := "Containment is symmetric. A common source, direct reuse and shared expressions can each contribute to the observed intersection. The rate alone gives no direction or probability of copying."
      formalParameterTag := "h1.witness_weight.direction_unidentified"
      isContested := true }

  , { readingId := "R.EMPH.SBLGNT.CROSS_STREAM_OVERLAP.CONTROLLED_COMPARISON"
      sourceId := "SRC.EMPH.SBLGNT.CROSS_STREAM_OVERLAP"
      label := "H1: Cross-stream wording can be compared with a Jewish Greek baseline"
      originalBasis := "The mean signed excess is positive for both four- and five-grams under the specified control. This gives a measured starting point for varying dependence among reports of an undertaking."
      formalParameterTag := "h1.witness_weight.control_adjusted"
      isContested := true }

  , { readingId := "R.EMPH.SBLGNT.CROSS_STREAM_OVERLAP.CONTROL_SENSITIVITY"
      sourceId := "SRC.EMPH.SBLGNT.CROSS_STREAM_OVERLAP"
      label := "H1: The control leaves genre and event-level dependence unresolved"
      originalBasis := "Wisdom literature and narrative are represented unevenly. Colossians and Hebrews share zero five-gram types here, yet two accounts can convey the same tradition with entirely different wording."
      formalParameterTag := "h1.witness_weight.control_sensitivity"
      isContested := true }

  , { readingId := "R.EMPH.LXX_MT.DIVINE_PREDICATES.PREDICATE_SPECIFICITY"
      sourceId := "SRC.EMPH.LXX_MT.DIVINE_PREDICATES"
      label := "H3: Cultic service and creation can receive distinct evidential weights"
      originalBasis := "The service lemma often has a divine term nearby. Bowing also occurs near angel language. The creation count separately identifies the Qal and Niphal uses of bara. These observations support testing predicate-specific coding."
      formalParameterTag := "h3.creator.predicate_specificity"
      isContested := true }

  , { readingId := "R.EMPH.LXX_MT.DIVINE_PREDICATES.ADDRESSEE_OPEN"
      sourceId := "SRC.EMPH.LXX_MT.DIVINE_PREDICATES"
      label := "H3: Word proximity leaves the recipient and agent open"
      originalBasis := "A nearby divine name may occur in a quotation or another clause. Identifying the object of service or the agent of creation requires a reading of the syntax and the speaker."
      formalParameterTag := "h3.agent.syntactic_scope"
      isContested := true }

  , { readingId := "R.EMPH.SECOND_TEMPLE.MEDIATOR_MATRIX.CULT_DISTINCTION"
      sourceId := "SRC.EMPH.SECOND_TEMPLE.MEDIATOR_MATRIX"
      label := "H3: Corporate cult and delegated authority can be tested separately"
      originalBasis := "Two selected traditions assign an instrumental part in creation. None codes a sole creator or the strict corporate cult feature. That distinction gives the creator reading a specific comparison with mediated agency."
      formalParameterTag := "h3.creator.strict_cult"
      isContested := true }

  , { readingId := "R.EMPH.SECOND_TEMPLE.MEDIATOR_MATRIX.VENERATION_CONTINUITY"
      sourceId := "SRC.EMPH.SECOND_TEMPLE.MEDIATOR_MATRIX"
      label := "H3: A broader criterion puts exalted agents closer to the disputed case"
      originalBasis := "The Son of Man, Moses and Adam receive or are offered collective homage in the selected scenes. Counting such honors raises the sensitivity tally to three. Conferral of a role and elevated veneration can coexist."
      formalParameterTag := "h3.agent.broad_veneration"
      isContested := true }

  , { readingId := "R.EMPH.CARLSTON_NORLIN.1971.REUSE_BENCHMARK"
      sourceId := "SRC.EMPH.CARLSTON_NORLIN.1971"
      label := "H1: The sayings parallels supply a high-agreement comparison"
      originalBasis := "The authors' reported agreement supplies a textual benchmark for two reports that may pass on a shared saying. Counting every verbal parallel as fresh testimony would ignore this relationship."
      formalParameterTag := "h1.witness_weight.double_tradition"
      isContested := true }

  , { readingId := "R.EMPH.CARLSTON_NORLIN.1971.SOURCE_HYPOTHESES"
      sourceId := "SRC.EMPH.CARLSTON_NORLIN.1971"
      label := "H1: Different literary histories can explain the same agreement"
      originalBasis := "The score depends on the rules for matching words and on restricting the table to sayings. Direct use of another Gospel and use of a common document both predict agreement."
      formalParameterTag := "h1.witness_weight.source_ambiguous"
      isContested := true }

  , { readingId := "R.EMPH.INTF.CBGM.ECM.TRANSMISSION_STABILITY"
      sourceId := "SRC.EMPH.INTF.CBGM.ECM"
      label := "H1: Manuscript collation measures how far wording recurs"
      originalBasis := "Agreement at jointly extant variation units makes one component of textual stability observable. The successive Acts decisions also document which textual choices remained open at publication."
      formalParameterTag := "h1.transmission.observable_agreement"
      isContested := true }

  , { readingId := "R.EMPH.INTF.CBGM.ECM.GENEALOGY_LIMIT"
      sourceId := "SRC.EMPH.INTF.CBGM.ECM"
      label := "H1: Agreement in transmission leaves the original event open"
      originalBasis := "Manuscripts can agree because they descend from a shared exemplar. A precisely transmitted report still leaves open who made the undertaking and whether the person will fulfill it."
      formalParameterTag := "h1.transmission.common_ancestry"
      isContested := true }

  , { readingId := "R.EMPH.GALATZER_LEVY.2018.RECOVERY_VARIATION"
      sourceId := "SRC.EMPH.GALATZER_LEVY.2018"
      label := "H2: Accounts of redress must accommodate recovery trajectories"
      originalBasis := "The review repeatedly identifies stable and recovering groups after adversity. Individual symptom courses therefore provide empirical grounds for allowing recovery to vary across bearers."
      formalParameterTag := "h2.redress.recovery_possible"
      isContested := true }

  , { readingId := "R.EMPH.GALATZER_LEVY.2018.RESIDUAL_HARM"
      sourceId := "SRC.EMPH.GALATZER_LEVY.2018"
      label := "H2: A favorable pooled trajectory leaves particular injuries unresolved"
      originalBasis := "Chronic and delayed courses persist in different subsets of analyses. Symptom scores follow surviving participants. The fate of a person who dies with an unresolved injury lies outside that measurement."
      formalParameterTag := "h2.redress.unresolved_individual_harm"
      isContested := true }

  , { readingId := "R.EMPH.STRANG.2013.DIRECTED_REPAIR"
      sourceId := "SRC.EMPH.STRANG.2013"
      label := "H1 and H2: Addressing the person harmed can form part of an effective intervention"
      originalBasis := "The randomized offer brought consenting parties into a structured encounter. Reduced repeat offending and the UK cost estimates give an observable setting in which to test a practice of directed repair."
      formalParameterTag := "h1.h2.redress.participant_address"
      isContested := true }

  , { readingId := "R.EMPH.STRANG.2013.OUTCOME_SCOPE"
      sourceId := "SRC.EMPH.STRANG.2013"
      label := "H1 and H2: The trials leave personal fidelity and full redress unresolved"
      originalBasis := "A crime-cost estimate aggregates benefits across people. It can improve even when a particular victim receives little repair. Random assignment evaluates the package and leaves the effect of a promise itself open."
      formalParameterTag := "h1.h2.redress.bearer_outcome_open"
      isContested := true }

  , { readingId := "R.EMPH.WADE.2014.FORGIVENESS_RESPONSE"
      sourceId := "SRC.EMPH.WADE.2014"
      label := "H2: Some injured people report change under structured support"
      originalBasis := "Forgiveness-focused treatment improves the measured outcome even against an active alternative. The positive interval supplies a bounded example of a response that can change with support."
      formalParameterTag := "h2.redress.supported_change"
      isContested := true }

  , { readingId := "R.EMPH.WADE.2014.VICTIM_AGENCY"
      sourceId := "SRC.EMPH.WADE.2014"
      label := "H2: A change in forgiveness leaves restitution and safety to be established"
      originalBasis := "The studies measure a participant's response to a specific injury. They do not establish that the offender repaired it, that contact is safe or that any injured person owes forgiveness."
      formalParameterTag := "h2.redress.forgiveness_scope"
      isContested := true }

  , { readingId := "R.EMPH.SAMPSON_LAUB.2003.DESISTANCE_OVER_TIME"
      sourceId := "SRC.EMPH.SAMPSON_LAUB.2003"
      label := "H4: A history of offending allows later desistance"
      originalBasis := "The cohort includes both moderate-rate and classic desister groups. Models of persistent refusal can therefore test how much weight they give to a person's earlier conduct."
      formalParameterTag := "h4.refusal.desistance_possible"
      isContested := true }

  , { readingId := "R.EMPH.SAMPSON_LAUB.2003.PERSISTENCE_AND_SCOPE"
      sourceId := "SRC.EMPH.SAMPSON_LAUB.2003"
      label := "H4: A long observation window still leaves final consent open"
      originalBasis := "The fitted groups include chronic trajectories. Recorded arrests depend on opportunity, policing and survival, and an arrest history gives no direct observation of a final inward choice."
      formalParameterTag := "h4.refusal.final_consent_open"
      isContested := true }

  , { readingId := "R.EMPH.LALLY.2010.GRADUAL_CHANGE"
      sourceId := "SRC.EMPH.LALLY.2010"
      label := "H4: Repetition can change behavior on different timescales"
      originalBasis := "The good-fit participants reached the same relative threshold on widely varying fitted schedules. The range gives a sensitivity check for models that infer a fixed disposition from a short observation."
      formalParameterTag := "h4.formation.variable_timescale"
      isContested := true }

  , { readingId := "R.EMPH.LALLY.2010.TRANSFER_LIMIT"
      sourceId := "SRC.EMPH.LALLY.2010"
      label := "H4: A fitted habit curve leaves deliberate refusal unsettled"
      originalBasis := "Volunteers chose ordinary routines themselves. The good-fit subset and extrapolation beyond follow-up limit the inference from automaticity to contested moral choices or eventual conversion."
      formalParameterTag := "h4.formation.voluntary_routine_scope"
      isContested := true }

  , { readingId := "R.EMPH.HUNTLEY_KOWALEWSKI.2007.TRACE_CALIBRATION"
      sourceId := "SRC.EMPH.HUNTLEY_KOWALEWSKI.2007"
      label := "H5: Predation before humans is a measurable constraint on any account of repair"
      originalBasis := "Repair scars and drill holes document attacks at dated horizons. A model can include the measured range of trace frequencies and test the effect of uncertainty about sentience separately."
      formalParameterTag := "h5.redress.dated_exposure"
      isContested := true }

  , { readingId := "R.EMPH.HUNTLEY_KOWALEWSKI.2007.DEEP_TIME_BURDEN"
      sourceId := "SRC.EMPH.HUNTLEY_KOWALEWSKI.2007"
      label := "H5: Ancient predation places a burden on accounts that appeal to human agency"
      originalBasis := "The fossil sequence extends far beyond human history. Preservation affects which attacks leave traces, and a trace gives neither the duration of distress nor evidence of redress for the individual animal."
      formalParameterTag := "h5.hiddenness.prehuman_burden"
      isContested := true }

  , { readingId := "R.EMPH.BAR_ON.2018.TAXON_SCALE"
      sourceId := "SRC.EMPH.BAR_ON.2018"
      label := "H5: Biomass makes the taxonomic scope of animal exposure explicit"
      originalBasis := "Arthropods and fish together account for most of the rounded modern animal carbon inventory. This gives an empirical reason to model exposure outside the familiar mammalian cases."
      formalParameterTag := "h5.redress.taxon_coverage"
      isContested := true }

  , { readingId := "R.EMPH.BAR_ON.2018.SENTIENCE_AND_TIME"
      sourceId := "SRC.EMPH.BAR_ON.2018"
      label := "H5: Carbon shares leave the distribution of suffering unidentified"
      originalBasis := "A standing stock weights bodies by carbon mass. Translating it into bearer counts or experienced pain requires evidence about body size, turnover and sentience. Ancient populations require independent evidence."
      formalParameterTag := "h5.hiddenness.mass_to_experience_open"
      isContested := true } ]

/-! The schema checks both endpoints and every populated point. -/

theorem empiricalHingeCalibrationSources_ids_nodup :
    sourceIdsValid empiricalHingeCalibrationSources = true := by
  decide

theorem empiricalHingeCalibrationReadings_ids_nodup :
    listNoDups (empiricalHingeCalibrationReadings.map ReadingOption.readingId) = true := by
  decide

theorem empiricalHingeCalibrationReadings_sources_valid :
    readingsValid empiricalHingeCalibrationSources empiricalHingeCalibrationReadings = true := by
  decide

set_option maxRecDepth 16384 in
theorem empiricalHingeCalibrationSources_bounds_ordered :
    allIntervalsValid empiricalHingeCalibrationSources = true := by
  decide +kernel

private def hingeBoundCount (source : SourceRecord) : Nat :=
  match source.payload with
  | .empirical anchor => anchor.quantitativeBounds.length
  | _ => 0

theorem empiricalHingeCalibration_exact_counts :
    empiricalHingeCalibrationSources.length = 13 ∧
    empiricalHingeCalibrationReadings.length = 26 ∧
    (empiricalHingeCalibrationSources.map hingeBoundCount).sum = 192 := by
  decide

end DDF.Sources
